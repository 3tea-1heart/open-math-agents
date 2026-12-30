import OMAStatements.S_mo_514683
import Mathlib

namespace FiberProof

open Set Filter Topology
noncomputable section

abbrev E := EuclideanSpace ℂ (Fin 2)
abbrev X := ↥(Metric.sphere (0 : E) 1)
abbrev P := ℝ × ℝ

structure Motion where
  T : ℝ → X → X
  cont : Continuous (Function.uncurry T)
  zero : ∀ z, T 0 z = z
  add : ∀ s t z, T (s + t) z = T s (T t z)
  avoid : ∀ t z (a : ℂ), t ≠ 0 → ‖a‖ = 1 → (T t z : E) ≠ a • (z : E)

def Regular (f : Motion) : Prop :=
  ∃ V : E → E, AnalyticOnNhd ℝ V (Metric.sphere (0 : E) 1) ∧
    ∀ t z, HasDerivAt (fun s => (f.T s z : E)) (V (f.T t z)) t

def orbit (f : Motion) (z : X) := range fun t => f.T t z

def ends (f : Motion) (z : X) (d : ℝ) :=
  ⋂ b : ℝ, closure ((fun t => f.T t z) '' {t | b ≤ d * t})

def invariantSet (f : Motion) (M : Set X) : Prop :=
  M.Nonempty ∧ IsClosed M ∧ ∀ z ∈ M, orbit f z ⊆ M

def minimalSet (f : Motion) (M : Set X) := Minimal (invariantSet f) M

def commonEnds (f : Motion) : Prop :=
  ∀ z, minimalSet f (ends f z 1) ∧ ends f z (-1) = ends f z 1

def family (f : Motion) (z : X) := {w | ends f w 1 = ends f z 1}

def closedRelation (f : Motion) : Prop :=
  IsClosed {p : X × X | p.1 ∈ family f p.2}

def innerDisk := Metric.ball (0 : P) 1
def plate := Metric.closedBall (0 : P) 1
def largeDisk := Metric.ball (0 : P) 2

structure Disc (f : Motion) where
  point : P → X
  coord : X → P
  cont : ContinuousOn point largeDisk
  retr : ∀ q ∈ largeDisk, coord (point q) = q
  width : ℝ
  pos : 0 < width
  tube : OpenPartialHomeomorph (ℝ × P) X
  src : tube.source = Ioo (-width) width ×ˢ largeDisk
  fig : ∀ t q, tube (t, q) = f.T t (point q)
  order : ∀ u ∈ largeDisk, ∀ v ∈ largeDisk, ∀ t : ℝ, f.T t (point u) = point v →
    t ≠ 0 → u.1 ≠ v.1

def bilateral {f : Motion} (D : Disc f) (M : Set X) : Prop :=
  D.point 0 ∈ M ∧ ∀ ε : ℝ, 0 < ε →
    ∃ u v : P, ‖u‖ < ε ∧ ‖v‖ < ε ∧ u.1 < 0 ∧ 0 < v.1 ∧
      D.point u ∈ M ∧ D.point v ∈ M

def cuts {f : Motion} (D : Disc f) (M : Set X) : Prop :=
  ∀ u ∈ plate, D.point u ∈ M → ∀ v ∈ plate, u.1 = v.1 → v ≠ u →
    ∃ A ∈ 𝓝 (D.point u), ∃ B ∈ 𝓝 (D.point v),
      ∀ z ∈ A, Disjoint (orbit f z) B

def good {f : Motion} (D : Disc f) (M : Set X) := bilateral D M ∧ cuts D M

def rich (f : Motion) : Prop :=
  ∀ M, minimalSet f M → ∀ U : Set X, IsOpen U → (U ∩ M).Nonempty →
    ∃ D : Disc f, good D M ∧ D.point '' plate ⊆ U

theorem sphereFacts : ConnectedSpace X ∧ LocallyConnectedSpace X := by
  have dim : Module.finrank ℝ E = 3 + 1 := by
    rw [← Module.finrank_mul_finrank ℝ ℂ E, Complex.finrank_real_complex,
      finrank_euclideanSpace_fin]
  have h : 1 < Module.rank ℝ E :=
    Module.one_lt_rank_of_one_lt_finrank (by rw [dim]; norm_num)
  have : Fact (Module.finrank ℝ E = 3 + 1) := ⟨dim⟩
  exact ⟨isConnected_iff_connectedSpace.mp (isConnected_sphere h (0 : E) zero_le_one),
    ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 3)) X⟩

variable {f : Motion}

def hits (D : Disc f) (z : X) (l r : ℝ) :=
  {t : ℝ | ∃ q ∈ innerDisk, f.T t z = D.point q ∧ l < q.1 ∧ q.1 < r}

def posHit (D : Disc f) (z : X) (t : ℝ) := (D.coord (f.T t z)).1

structure Marks (D : Disc f) (U : Set X) where
  a : X → ℝ
  b : X → ℝ
  ca : ContinuousOn a U
  cb : ContinuousOn b U
  ha : ∀ z ∈ U, f.T (a z) z ∈ D.point '' innerDisk
  hb : ∀ z ∈ U, f.T (b z) z ∈ D.point '' innerDisk
  lt : ∀ z ∈ U, posHit D z (a z) < posHit D z (b z)
  bound : ∀ z ∈ U, ∀ q ∈ plate, D.point q ∈ orbit f z →
    posHit D z (a z) ≤ q.1 → q.1 ≤ posHit D z (b z) → q ∈ innerDisk

def record {D : Disc f} {U : Set X} (m : Marks D U) (z : X) :=
  hits D z (posHit D z (m.a z)) (posHit D z (m.b z))

def stable {D : Disc f} {U : Set X} (m : Marks D U) : Prop :=
  ∀ z ∈ U, ∀ t ∈ record m z, ∃ τ : X → ℝ, ContinuousOn τ U ∧ τ z = t ∧
    ∀ w ∈ U, τ w ∈ record m w

def continued (f : Motion) : Prop :=
  ∀ (D : Disc f) (U : Set X) (m : Marks D U), IsOpen U → IsPathConnected U → stable m

def recurrentMarks (f : Motion) : Prop :=
  ∀ (z : X) (d : ℝ), d = 1 ∨ d = -1 → ∀ C : Set X, IsClosed C →
    (∀ w : X, ∃ s : ℝ, f.T s w ∉ C) →
    ∃ (D : Disc f) (U : Set X) (m : Marks D U), U ∈ 𝓝 z ∧
      Disjoint (D.point '' plate) C ∧ ∀ b : ℝ, ∃ t ∈ record m z, b < d*t

def controlled (A B : Set ℝ) (n : ℕ) : Prop :=
  ∀ a b : ℝ, (A ∩ Icc a b).ncard ≤ n * (1 + (B ∩ Icc a b).ncard)

def visits (f : Motion) (C : Set X) (z : X) := {t : ℝ | f.T t z ∈ C}

def window (f : Motion) (U C : Set X) : Prop :=
  ∃ D : Disc f, ∃ i o : Marks D U, IsOpen U ∧ IsPathConnected U ∧
    C ⊆ D.point '' innerDisk ∧
    (∃ B : ℝ, ∀ z ∈ U, ∃ t ∈ visits f C z, |t| ≤ B) ∧
    ∀ z ∈ U, record i z ⊆ visits f C z ∧ visits f C z ⊆ record o z ∧
      ∃ B : ℝ, ∀ s : ℝ, ∃ t ∈ record i z, |s - t| ≤ B

def localWindows (f : Motion) : Prop :=
  ∀ z : X, ∀ A : Set X, IsOpen A → (A ∩ ends f z 1).Nonempty →
    ∃ U C, z ∈ U ∧ C ⊆ A ∧ window f U C

def overlap (f : Motion) : Prop :=
  ∀ U C V D, window f U C → window f V D → ∀ z ∈ U ∩ V,
    ∃ n : ℕ, ∀ᶠ w in 𝓝 z, controlled (visits f C w) (visits f D w) n

def uniformVisits (f : Motion) : Prop :=
  ∀ z : X, ∀ A : Set X, IsOpen A → (A ∩ ends f z 1).Nonempty →
    ∃ B : ℝ, ∀ᶠ w in 𝓝 z, ∀ s : ℝ, ∃ t ∈ visits f A w, |s - t| ≤ B

def extendsTimes (D : Disc f) (A B : Set P) : Prop :=
  ∀ u ∈ A, ∀ v ∈ A, ∀ t : ℝ, f.T t (D.point u) = D.point v →
    ∃ τ : P → ℝ, ContinuousOn τ A ∧ τ u = t ∧
      ∀ q ∈ A, f.T (τ q) (D.point q) ∈ D.point '' B

def smallReturns (D : Disc f) : Prop :=
  ∀ B ∈ 𝓝 (0 : P), ∃ A ∈ 𝓝 (0 : P), IsOpen A ∧ IsPreconnected A ∧ A ⊆ B ∧
    extendsTimes D A B

def orderedMaps (D : Disc f) (d : ℝ) : Prop :=
  ∃ A ∈ 𝓝 (0 : P), IsOpen A ∧ A ⊆ innerDisk ∧
    ∃ H : ℕ → P → P, (∀ n, ContinuousOn (H n) A ∧
      (∀ O ⊆ A, IsOpen O → IsOpen (H n '' O)) ∧
      ∀ q ∈ A, H n q ∈ plate ∧ D.point (H n q) ∈ orbit f (D.point q) ∧
        d*q.1 < d*(H (n+1) q).1 ∧ d*(H (n+1) q).1 < d*(H n q).1) ∧
      Tendsto (fun n => (H n 0).1) atTop (𝓝 0)

def rect (a b : ℝ) := Icc (-a) a ×ˢ Icc (-b) b

def spans (D : Disc f) : Prop :=
  ∀ W ∈ 𝓝 (0 : P), ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ rect a b ⊆ W ∧
    ∀ᶠ z in 𝓝 (0 : P), ∃ C : Set P, IsCompact C ∧ IsConnected C ∧ z ∈ C ∧
      C ⊆ rect a b ∧ (∀ q ∈ C, D.point q ∈ family f (D.point z) ∧ |q.2| < b) ∧
      (∃ q ∈ C, q.1 = -a) ∧ ∃ q ∈ C, q.1 = a

def sides (D : Disc f) (F : Set X) : Prop :=
  ∃ B ∈ 𝓝 (0 : P), IsOpen B ∧ B ⊆ innerDisk ∧ ∃ σ : P → Bool,
    ContinuousOn σ (B \ D.point ⁻¹' F) ∧
    (∀ W ∈ 𝓝 (0 : P), ∀ i, ∃ q ∈ W \ D.point ⁻¹' F, σ q = i) ∧
    ∀ U ∈ 𝓝 (0 : P), U ⊆ B → ∃ V ∈ 𝓝 (0 : P),
      ∀ q ∈ V \ D.point ⁻¹' F, ∀ r ∈ V \ D.point ⁻¹' F, σ q = σ r →
        ∃ K ⊆ U \ D.point ⁻¹' F, q ∈ K ∧ r ∈ K ∧ IsPreconnected K

structure Signs where
  I : Type
  U : I → Set X
  op : ∀ i, IsOpen (U i)
  cover : ∀ x, ∃ i, x ∈ U i
  g : I → I → X → Equiv.Perm Bool
  loc : ∀ i j x, x ∈ U i → x ∈ U j → ∀ᶠ y in 𝓝 x, g i j y = g i j x
  coc : ∀ i j k x, x ∈ U i → x ∈ U j → x ∈ U k →
    ∀ b, g j k x (g i j x b) = g i k x b

def trivialSigns (s : Signs) : Prop :=
  ∃ a : s.I → X → Bool, (∀ i, ContinuousOn (a i) (s.U i)) ∧
    ∀ i j x, x ∈ s.U i → x ∈ s.U j → s.g i j x (a i x) = a j x

theorem ends_subset_orbitClosure (z : X) (d : ℝ) :
    ends f z d ⊆ closure (orbit f z) := by
  intro x hx
  apply closure_mono (t := orbit f z) (s := (fun t => f.T t z) '' {t | (0:ℝ) ≤ d * t})
  · rintro _ ⟨t,_,rfl⟩
    exact ⟨t,rfl⟩
  exact mem_iInter.mp hx 0

theorem ends_shift_le (s : ℝ) (z : X) :
    ends f (f.T s z) 1 ⊆ ends f z 1 := by
  intro x hx
  apply mem_iInter.mpr
  intro b
  refine closure_mono ?_ (mem_iInter.mp hx (b-s))
  rintro _ ⟨t,ht,rfl⟩
  change b - s ≤ 1 * t at ht
  exact ⟨t+s,show b ≤ 1 * (t+s) by linarith, f.add t s z⟩

theorem ends_shift (s : ℝ) (z : X) :
    ends f (f.T s z) 1 = ends f z 1 := by
  refine (ends_shift_le s z).antisymm ?_
  have h := ends_shift_le (f := f) (-s) (f.T s z)
  rw [← f.add, show -s+s = 0 by ring, f.zero] at h
  exact h

theorem family_shift (z w : X) (t : ℝ) :
    f.T t w ∈ family f z ↔ w ∈ family f z := by
  change ends f (f.T t w) 1 = ends f z 1 ↔ ends f w 1 = ends f z 1
  rw [ends_shift]

theorem family_closed (hr : closedRelation f) (z : X) : IsClosed (family f z) :=
  IsClosed.preimage (continuous_id'.prodMk (continuous_const (y := z))) hr

theorem familyProperties (he : commonEnds f) (hr : closedRelation f) (z : X) :
    IsClosed (family f z) ∧ IsPreconnected (family f z) ∧
    ∀ t w, f.T t w ∈ family f z ↔ w ∈ family f z := by
  refine ⟨family_closed hr z,?_,fun t w => family_shift z w t⟩
  obtain ⟨x,hx⟩ := (he z).1.1.1
  refine isPreconnected_of_forall x ?_
  intro w hw
  change ends f w 1 = ends f z 1 at hw
  refine ⟨closure (orbit f w),closure_minimal ?_ (family_closed hr z),
    ends_subset_orbitClosure w 1 (hw.symm ▸ hx),subset_closure ⟨0,f.zero w⟩,?_⟩
  · rintro _ ⟨t,rfl⟩
    exact (family_shift z w t).mpr hw
  · apply IsPreconnected.closure
    exact isPreconnected_range (f.cont.comp (continuous_id'.prodMk continuous_const))

def sweep (f : Motion) (A : Set X) (B : ℝ) :=
  Function.uncurry f.T '' (Icc (-B) B ×ˢ closure A)

theorem sweep_closed (f : Motion) (A : Set X) (B : ℝ) :
    IsClosed (sweep f A B) :=
  ((isCompact_Icc.prod isClosed_closure.isCompact).image f.cont).isClosed

theorem ends_in_sweep {A : Set X} {w : X} {B : ℝ}
    (h : ∀ s : ℝ, ∃ t ∈ visits f A w, |s-t| ≤ B) :
    ends f w 1 ⊆ sweep f A B := by
  refine (ends_subset_orbitClosure w 1).trans (closure_minimal ?_ (sweep_closed f A B))
  rintro _ ⟨s,rfl⟩
  obtain ⟨t,ht,hs⟩ := h s
  refine ⟨(s-t,f.T t w),⟨abs_le.mp hs,subset_closure ht⟩,?_⟩
  change f.T (s-t) (f.T t w) = f.T s w
  rw [← f.add,show s-t+t = s by ring]

theorem meets_of_sweep {A M : Set X} {y : X} {B : ℝ} (hm : invariantSet f M)
    (hy : y ∈ M) (hs : y ∈ sweep f A B) : (closure A ∩ M).Nonempty := by
  obtain ⟨⟨t,u⟩,⟨_,hu⟩,rfl⟩ := hs
  refine ⟨u,hu,hm.2.2 _ hy ⟨-t,?_⟩⟩
  change f.T (-t) (f.T t u) = u
  rw [← f.add,show -t+t = 0 by ring,f.zero]

theorem closedFromVisits (he : commonEnds f) (hu : uniformVisits f) :
    closedRelation f := by
  apply isClosed_iff_frequently.mpr
  rintro ⟨z,w⟩ h
  change ends f z 1 = ends f w 1
  suffices le : ends f z 1 ⊆ ends f w 1 from le.antisymm ((he w).1.2 (he z).1.1 le)
  intro x hx
  by_contra hn
  obtain ⟨A,ha,hxa,hcl⟩ := normal_exists_closure_subset isClosed_singleton
    (he w).1.1.2.1.isOpen_compl (singleton_subset_iff.mpr hn)
  obtain ⟨B,hB⟩ := hu z A ha ⟨x,singleton_subset_iff.mp hxa,hx⟩
  obtain ⟨y,hy⟩ := (he w).1.1.1
  have hy' : y ∈ (sweep f A B)ᶜ := by
    intro hs
    obtain ⟨u,hua,hum⟩ := meets_of_sweep (he w).1.1 hy hs
    exact hcl hua hum
  obtain ⟨V,hv,hyv,hvl⟩ := normal_exists_closure_subset isClosed_singleton
    (sweep_closed f A B).isOpen_compl (singleton_subset_iff.mpr hy')
  obtain ⟨L,hL⟩ := hu w V hv ⟨y,singleton_subset_iff.mp hyv,hy⟩
  obtain ⟨⟨p,q⟩,hpq,hp,hq⟩ := (h.and_eventually
    (((continuous_fst.continuousAt).eventually hB).and
      ((continuous_snd.continuousAt).eventually hL))).exists
  change ends f p 1 = ends f q 1 at hpq
  obtain ⟨u,hu'⟩ := (he q).1.1.1
  obtain ⟨a,hav,haq⟩ := meets_of_sweep (he q).1.1 hu' (ends_in_sweep hq hu')
  rw [← hpq] at haq
  exact hvl hav (ends_in_sweep hp haq)

def tailSet (f : Motion) (z : X) (d b : ℝ) :=
  closure ((fun t => f.T t z) '' {t | b ≤ d * t})

theorem tails_directed (f : Motion) (z : X) (d : ℝ) :
    Directed (· ⊇ ·) (tailSet f z d) := by
  intro i j
  refine ⟨max i j,closure_mono ?_,closure_mono ?_⟩
  · rintro _ ⟨t,ht,rfl⟩
    change max i j ≤ d*t at ht
    exact ⟨t,(max_le_iff.mp ht).1,rfl⟩
  · rintro _ ⟨t,ht,rfl⟩
    change max i j ≤ d*t at ht
    exact ⟨t,(max_le_iff.mp ht).2,rfl⟩

theorem tails_inside {U : Set X} (hu : IsOpen U) {z : X} {d : ℝ}
    (h : ends f z d ⊆ U) : ∃ b, tailSet f z d b ⊆ U :=
  exists_subset_nhds_of_compactSpace (tails_directed f z d) (fun _ => isClosed_closure)
    fun _ hx => hu.mem_nhds (h hx)

theorem ends_invariant (f : Motion) (z : X) {d : ℝ} (hd : d = 1 ∨ d = -1) :
    invariantSet f (ends f z d) := by
  refine ⟨?_,isClosed_iInter (fun _ => isClosed_closure),?_⟩
  · refine IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
      _ (tails_directed f z d) ?_ (fun _ => isClosed_closure.isCompact)
      (fun _ => isClosed_closure)
    intro b
    exact ⟨_,subset_closure ⟨d*b,show b ≤ d * (d*b) by rcases hd with rfl | rfl <;> linarith,rfl⟩⟩
  intro x hx y hy
  obtain ⟨s,rfl⟩ := hy
  apply mem_iInter.mpr
  intro b
  have co : Continuous (f.T s) := f.cont.comp (continuous_const.prodMk continuous_id')
  have incl : tailSet f z d (b-d*s) ⊆ f.T s ⁻¹' tailSet f z d b := by
    apply closure_minimal _ (isClosed_closure.preimage co)
    rintro _ ⟨t,ht,rfl⟩
    change b-d*s ≤ d*t at ht
    exact subset_closure ⟨s+t,show b ≤ d*(s+t) by linarith,f.add _ _ _⟩
  exact incl (mem_iInter.mp hx _)

theorem ends_connected (f : Motion) (z : X) {d : ℝ} (hd : d = 1 ∨ d = -1) :
    IsPreconnected (ends f z d) := by
  have cl := (ends_invariant f z hd).2.1
  apply isPreconnected_closed_iff.mpr
  rintro U V hu hv cov ⟨x,hx⟩ ⟨y,hy⟩
  by_contra hn
  have dis : Disjoint (ends f z d ∩ U) (ends f z d ∩ V) :=
    Set.disjoint_left.mpr fun a ha hb => hn ⟨a,ha.1,ha.2,hb.2⟩
  obtain ⟨R,S,ho,hp,ur,vs,rs⟩ := normal_separation (cl.inter hu) (cl.inter hv) dis
  have cover : ends f z d ⊆ R ∪ S := by
    intro a ha
    rcases cov ha with h | h
    · exact Or.inl (ur ⟨ha,h⟩)
    · exact Or.inr (vs ⟨ha,h⟩)
  obtain ⟨b,hb⟩ := tails_inside (ho.union hp) cover
  have pre : IsPreconnected {t : ℝ | b ≤ d*t} := by
    rcases hd with rfl | rfl
    · simp only [one_mul]
      exact isPreconnected_Ici
    · have eq : {t : ℝ | b ≤ -1*t} = Iic (-b) := by
        ext t
        change b ≤ -1*t ↔ t ≤ -b
        constructor <;> intro <;> linarith
      rw [eq]
      exact isPreconnected_Iic
  have co : Continuous (fun t => f.T t z) := f.cont.comp (continuous_id'.prodMk continuous_const)
  have tc : IsPreconnected (tailSet f z d b) := (pre.image _ co.continuousOn).closure
  obtain ⟨a,_,ar,as'⟩ := tc R S ho hp hb ⟨x,mem_iInter.mp hx.1 b,ur hx⟩
    ⟨y,mem_iInter.mp hy.1 b,vs hy⟩
  exact Set.disjoint_left.mp rs ar as'

theorem minimal_inside {K : Set X} (h : invariantSet f K) :
    ∃ M ⊆ K, minimalSet f M := by
  apply zorn_superset_nonempty {M | invariantSet f M} _ K h
  intro c hc ord ne
  have : Nonempty c := ⟨⟨ne.choose,ne.choose_spec⟩⟩
  have cl : ∀ U ∈ c, IsClosed U := fun U hU => (hc hU).2.1
  refine ⟨⋂₀ c,⟨?_,isClosed_sInter cl,?_⟩,fun _ hU => sInter_subset_of_mem hU⟩
  · have dc : DirectedOn (· ⊇ ·) c := by
      intro A hA B hB
      rcases ord.total hA hB with h | h
      · exact ⟨A,hA,Subset.rfl,h⟩
      · exact ⟨B,hB,h,Subset.rfl⟩
    exact IsCompact.nonempty_sInter_of_directed_nonempty_isCompact_isClosed dc
      (fun _ hU => (hc hU).1) (fun _ hU => (cl _ hU).isCompact) cl
  · intro x hx y hy
    exact mem_sInter.mpr fun U hU => (hc hU).2.2 x (mem_sInter.mp hx U hU) hy

theorem minimal_recurrence {M : Set X} (h : minimalSet f M) {x : X} (hx : x ∈ M)
    {d : ℝ} (hd : d = 1 ∨ d = -1) : ends f x d = M := by
  have sub := (ends_subset_orbitClosure x d).trans
    (closure_minimal (h.1.2.2 x hx) h.1.2.1)
  exact sub.antisymm (h.2 (ends_invariant f x hd) sub)

theorem near_late {z x : X} {d : ℝ} (hx : x ∈ ends f z d) {U : Set X} (hU : U ∈ 𝓝 x)
    (b : ℝ) : ∃ t : ℝ, b < d*t ∧ f.T t z ∈ U := by
  obtain ⟨_,hy,t,ht,rfl⟩ := mem_closure_iff_nhds.mp (mem_iInter.mp hx (b+1)) U hU
  change b+1 ≤ d*t at ht
  exact ⟨t,by linarith,hy⟩

theorem inner_plate : innerDisk ⊆ plate :=
  Metric.ball_subset_closedBall

theorem plate_large : plate ⊆ largeDisk :=
  Metric.closedBall_subset_ball (by norm_num : (1:ℝ) < 2)

structure Track (D : Disc f) (A B : Set P) where
  time : P → ℝ
  map : P → P
  ct : ContinuousOn time A
  cm : ContinuousOn map A
  into : MapsTo map A B
  eq : ∀ x ∈ A, f.T (time x) (D.point x) = D.point (map x)

theorem Disc.spacing (D : Disc f) {x : X} {u v : P} (hu : u ∈ largeDisk)
    (hv : v ∈ largeDisk) {s t : ℝ} (h : f.T s x = D.point u) (k : f.T t x = D.point v)
    (small : |s-t| < D.width) : s = t ∧ u = v := by
  have e : D.tube (s-t,v) = D.tube (0,u) := by
    rw [D.fig,D.fig,f.zero,← k,← f.add,show s-t+t = s by ring,h]
  have e' := D.tube.injOn
    (by rw [D.src]; exact ⟨abs_lt.mp small,hv⟩)
    (by rw [D.src]; exact ⟨abs_lt.mp (by simpa using D.pos),hu⟩) e
  exact ⟨sub_eq_zero.mp (congrArg Prod.fst e'),(congrArg Prod.snd e').symm⟩

theorem Disc.hitInv (D : Disc f) (q : P) (hq : q ∈ largeDisk) :
    D.point q ∈ D.tube.target ∧ D.tube.symm (D.point q) = (0,q) := by
  have h : ((0:ℝ),q) ∈ D.tube.source := by
    rw [D.src]
    exact ⟨abs_lt.mp (by simpa using D.pos),hq⟩
  have e : D.tube (0,q) = D.point q := by rw [D.fig,f.zero]
  rw [← e]
  exact ⟨D.tube.map_source h,D.tube.left_inv h⟩

theorem track_exists {D : Disc f} {A B : Set P} (a : A ⊆ largeDisk) (b : B ⊆ largeDisk)
    (ex : extendsTimes D A B) {u v : P} {t : ℝ} (hu : u ∈ A) (hv : v ∈ A)
    (hit : f.T t (D.point u) = D.point v) :
    ∃ R : Track D A B, R.time u = t := by
  obtain ⟨τ,ct,tu,into⟩ := ex u hu v hv t hit
  let p := fun x => f.T (τ x) (D.point x)
  let m := fun x => (D.tube.symm (p x)).2
  have cp : ContinuousOn p A :=
    f.cont.comp_continuousOn' (ct.prodMk (D.cont.mono a))
  have sub : MapsTo p A D.tube.target := by
    intro x hx
    obtain ⟨y,hy,e⟩ := into x hx
    change D.point y = p x at e
    exact e ▸ (D.hitInv y (b hy)).1
  have cm : ContinuousOn m A := (D.tube.continuousOn_symm.comp cp sub).snd
  have he : ∀ x ∈ A, m x ∈ B ∧ p x = D.point (m x) := by
    intro x hx
    obtain ⟨y,hy,e⟩ := into x hx
    change D.point y = p x at e
    have me : m x = y := by
      unfold m
      rw [← e,(D.hitInv y (b hy)).2]
    rw [me]
    exact ⟨hy,e.symm⟩
  exact ⟨⟨τ,m,ct,cm,fun x hx => (he x hx).1,fun x hx => (he x hx).2⟩,tu⟩

theorem track_unique {D : Disc f} {A B C : Set P} (b : B ⊆ largeDisk)
    (c : C ⊆ largeDisk) (pc : IsPreconnected A) (R : Track D A B) (S : Track D A C)
    {p : P} (hp : p ∈ A) (he : R.time p = S.time p) :
    ∀ q ∈ A, R.time q = S.time q ∧ R.map q = S.map q := by
  intro q hq
  apply D.spacing (b (R.into hq)) (c (S.into hq)) (R.eq q hq) (S.eq q hq)
  by_contra! hn
  have v := D.pos
  obtain ⟨y,hy,ey⟩ := pc.intermediate_value hp hq (R.ct.sub S.ct).abs
    (show D.width / 2 ∈ Icc |R.time p - S.time p| |R.time q - S.time q| from
      ⟨by rw [he,sub_self,abs_zero]; linarith,by linarith⟩)
  change |R.time y - S.time y| = D.width / 2 at ey
  have e := (D.spacing (b (R.into hy)) (c (S.into hy)) (R.eq y hy) (S.eq y hy)
    (by linarith)).1
  rw [e,sub_self,abs_zero] at ey
  linarith

theorem Disc.shift (f : Motion) (t : ℝ) : Continuous (f.T t) :=
  f.cont.comp (continuous_const.prodMk continuous_id')

theorem Disc.confine_zero {D : Disc f} {M : Set X} (h : good D M)
    {W : Set P} (wo : IsOpen W) (w0 : 0 ∈ W) :
    ∃ e : ℝ, 0 < e ∧ ∀ᶠ z in 𝓝 (D.point 0), ∀ q ∈ plate, D.point q ∈ orbit f z →
      |q.1| < e → q ∈ W := by
  let R := {p : X × P | D.point p.2 ∈ orbit f p.1}
  let K := (univ ×ˢ (plate \ W)) ∩ closure R
  let g := fun p : X × P => (p.1,p.2.1)
  have ck : IsCompact K :=
    (isCompact_univ.prod ((show IsCompact plate from isCompact_closedBall _ _).inter_right
      wo.isClosed_compl)).inter_right isClosed_closure
  have cg : Continuous g := continuous_fst.prodMk continuous_snd.fst
  have out : (D.point 0,(0:ℝ)) ∉ g '' K := by
    rintro ⟨⟨y,q⟩,⟨⟨_,hq,nq⟩,hr⟩,eq⟩
    change (y,q.1) = (D.point 0,(0:ℝ)) at eq
    obtain ⟨rfl,hx⟩ := Prod.mk.inj eq
    have ne : q ≠ 0 := fun e => nq (e.symm ▸ w0)
    obtain ⟨A,ha,B,hb,dis⟩ := h.2 0 (inner_plate (Metric.mem_ball_self one_pos))
      h.1.1 q hq hx.symm ne
    have cb := D.cont.continuousAt (Metric.isOpen_ball.mem_nhds (plate_large hq))
    obtain ⟨⟨w,u⟩,⟨hw,hu⟩,hit⟩ := mem_closure_iff_nhds.mp hr _
      (prod_mem_nhds ha (cb.preimage_mem_nhds hb))
    exact Set.disjoint_left.mp (dis w hw) (show D.point u ∈ orbit f w from hit) hu
  obtain ⟨A,ha,B,hb,sub⟩ := mem_nhds_prod_iff.mp
    ((ck.image cg).isClosed.isOpen_compl.mem_nhds out)
  obtain ⟨e,he,eb⟩ := Metric.mem_nhds_iff.mp hb
  refine ⟨e,he,?_⟩
  filter_upwards [ha] with z hz
  intro q hq hhit hsmall
  by_contra n
  have inB : q.1 ∈ B := eb (by simpa [Metric.mem_ball,Real.norm_eq_abs] using hsmall)
  exact sub (show (z,q.1) ∈ A ×ˢ B from ⟨hz,inB⟩)
    ⟨(z,q),⟨⟨trivial,hq,n⟩,subset_closure hhit⟩,rfl⟩

theorem Disc.confine {D : Disc f} {M : Set X} (h : good D M)
    {W : Set P} (wo : IsOpen W) (w0 : 0 ∈ W) {z : X} {d : ℝ}
    (hz : D.point 0 ∈ ends f z d) :
    ∃ e : ℝ, 0 < e ∧ ∀ᶠ w in 𝓝 z, ∀ q ∈ plate, D.point q ∈ orbit f w →
      |q.1| < e → q ∈ W := by
  obtain ⟨e,he,H⟩ := Disc.confine_zero h wo w0
  obtain ⟨A,sa,oa,ha⟩ := mem_nhds_iff.mp H
  obtain ⟨s,_,hs⟩ := near_late hz (oa.mem_nhds ha) 0
  refine ⟨e,he,?_⟩
  filter_upwards [(Disc.shift f s).continuousAt.preimage_mem_nhds (oa.mem_nhds hs)] with w hw
  rintro q hq ⟨t,ht⟩
  apply sa (show f.T s w ∈ A from hw) q hq
  exact ⟨t-s,by dsimp only; rw [← f.add,sub_add_cancel]; exact ht⟩

theorem Disc.late {D : Disc f} {z : X} {d : ℝ} (hd : d = 1 ∨ d = -1)
    {q : P} (hq : D.point q ∈ ends f z d) {W : Set P}
    (wo : IsOpen W) (sub : W ⊆ largeDisk) (wq : q ∈ W) (b : ℝ) :
    ∃ t : ℝ, b < d*t ∧ ∃ u ∈ W, f.T t z = D.point u := by
  let A := Ioo (-D.width) D.width ×ˢ W
  have sa : A ⊆ D.tube.source := by rw [D.src]; exact fun _ h => ⟨h.1,sub h.2⟩
  have oa := (D.tube.isOpen_image_iff_of_subset_source sa).mpr (isOpen_Ioo.prod wo)
  have ha : D.point q ∈ D.tube '' A :=
    ⟨(0,q),⟨abs_lt.mp (by simpa using D.pos),wq⟩,(D.fig 0 q).trans (f.zero _)⟩
  obtain ⟨t,ht,⟨s,u⟩,⟨hs,hu⟩,eq⟩ := near_late hq (oa.mem_nhds ha) (b+D.width)
  change -D.width < s ∧ s < D.width at hs
  refine ⟨t-s,by rcases hd with rfl | rfl <;> linarith,u,hu,?_⟩
  rw [D.fig] at eq
  rw [show t-s = -s+t by ring,f.add,← eq,← f.add,show -s+s = 0 by ring,f.zero]

theorem Disc.follow {D : Disc f} {z : X} {q : P} {t : ℝ}
    (h : f.T t z = D.point q) {W : Set P} (wo : IsOpen W) (sub : W ⊆ largeDisk)
    (wq : q ∈ W) :
    ∃ a : X → ℝ, a z = t ∧ ∀ᶠ w in 𝓝 z,
      ContinuousAt a w ∧ ∃ r ∈ W, f.T (a w) w = D.point r := by
  let g := fun w => D.tube.symm (f.T t w)
  have ev : ∀ᶠ w in 𝓝 z, f.T t w ∈ D.tube.target :=
    (Disc.shift f t).continuousAt.eventually_mem
      (D.tube.open_target.mem_nhds (by rw [h]; exact (D.hitInv q (sub wq)).1))
  have cg : ∀ w, f.T t w ∈ D.tube.target → ContinuousAt g w := fun w hw =>
    (D.tube.continuousAt_symm hw).comp (Disc.shift f t).continuousAt
  have gz : g z = (0,q) := by unfold g; rw [h,(D.hitInv q (sub wq)).2]
  refine ⟨fun w => t - (g w).1,by dsimp only; rw [gz]; exact sub_zero _,?_⟩
  filter_upwards [ev,(cg z ev.self_of_nhds).snd.eventually_mem
    (wo.mem_nhds (show (g z).2 ∈ W by rw [gz]; exact wq))] with w hw hr
  refine ⟨continuousAt_const.sub (cg w hw).fst,(g w).2,hr,?_⟩
  have e : D.tube ((g w).1,(g w).2) = f.T t w := D.tube.right_inv hw
  rw [D.fig] at e
  rw [show t - (g w).1 = -(g w).1+t by ring,f.add,← e,← f.add,
    show -(g w).1+(g w).1 = 0 by ring,f.zero]

def strip (l r : ℝ) : Set P := innerDisk ∩ Prod.fst ⁻¹' Ioo l r

theorem strip_open (l r : ℝ) : IsOpen (strip l r) :=
  Metric.isOpen_ball.inter (isOpen_Ioo.preimage continuous_fst)

theorem strip_large (l r : ℝ) : strip l r ⊆ largeDisk :=
  inter_subset_left.trans (inner_plate.trans plate_large)

theorem bilateral.between {D : Disc f} {M : Set X} (h : bilateral D M)
    {e : ℝ} (he : 0 < e) :
    (∃ q ∈ strip (-e) 0, D.point q ∈ M) ∧ (∃ q ∈ strip 0 e, D.point q ∈ M) := by
  obtain ⟨u,v,hu,hv,nu,pv,mu,mv⟩ := h.2 (min 1 e) (lt_min one_pos he)
  have aux : ∀ q : P, ‖q‖ < min 1 e → q ∈ innerDisk ∧ -e < q.1 ∧ q.1 < e := by
    intro q hq
    obtain ⟨a,b⟩ := lt_min_iff.mp hq
    exact ⟨by simpa [innerDisk, Metric.mem_ball] using a,
      abs_lt.mp (by simpa [Real.norm_eq_abs] using (norm_fst_le q).trans_lt b)⟩
  exact ⟨⟨u,⟨(aux u hu).1,(aux u hu).2.1,nu⟩,mu⟩,
    ⟨v,⟨(aux v hv).1,pv,(aux v hv).2.2⟩,mv⟩⟩

theorem Disc.late_mark {D : Disc f} {z : X} {d l r : ℝ}
    (hd : d = 1 ∨ d = -1) (h : ∃ q ∈ strip l r, D.point q ∈ ends f z d) :
    ∃ a : X → ℝ, ∀ᶠ w in 𝓝 z, ContinuousAt a w ∧ f.T (a w) w ∈ D.point '' innerDisk ∧
      posHit D w (a w) ∈ Ioo l r := by
  obtain ⟨q,hq,hm⟩ := h
  obtain ⟨t,_,u,hu,hit⟩ := Disc.late hd hm (strip_open l r) (strip_large l r) hq 0
  obtain ⟨a,_,ha⟩ := Disc.follow hit (strip_open l r) (strip_large l r) hu
  refine ⟨a,?_⟩
  filter_upwards [ha] with w hw
  obtain ⟨ca,v,hv,hv'⟩ := hw
  refine ⟨ca,⟨v,hv.1,hv'.symm⟩,?_⟩
  unfold posHit
  rw [hv',D.retr v (strip_large l r hv)]
  exact hv.2

theorem Disc.tight_marks {D : Disc f} {M : Set X} (h : good D M)
    {z : X} {d : ℝ} (hd : d = 1 ∨ d = -1) (hm : M ⊆ ends f z d)
    {W : Set P} (wo : IsOpen W) (w0 : 0 ∈ W) (wi : W ⊆ innerDisk) :
    ∃ (U : Set X) (m : Marks D U), U ∈ 𝓝 z ∧
      ∀ w ∈ U, posHit D w (m.a w) < 0 ∧ 0 < posHit D w (m.b w) ∧
        ∀ q ∈ plate, D.point q ∈ orbit f w → posHit D w (m.a w) ≤ q.1 →
          q.1 ≤ posHit D w (m.b w) → q ∈ W := by
  obtain ⟨e,he,conf⟩ := Disc.confine h wo w0 (hm h.1.1)
  obtain ⟨⟨u,hu,mu⟩,⟨v,hv,mv⟩⟩ := h.1.between he
  obtain ⟨a,ha⟩ := Disc.late_mark (D := D) hd ⟨u,hu,hm mu⟩
  obtain ⟨b,hb⟩ := Disc.late_mark (D := D) hd ⟨v,hv,hm mv⟩
  obtain ⟨U,sub,op,hz⟩ := mem_nhds_iff.mp (ha.and (hb.and conf))
  have al : ∀ w ∈ U, posHit D w (a w) < 0 :=
    fun _ hw => (sub hw).1.2.2.2
  have br : ∀ w ∈ U, 0 < posHit D w (b w) :=
    fun _ hw => (sub hw).2.1.2.2.1
  have bd : ∀ w ∈ U, ∀ q ∈ plate, D.point q ∈ orbit f w → posHit D w (a w) ≤ q.1 →
          q.1 ≤ posHit D w (b w) → q ∈ W := by
    intro w hw q hq hit low high
    exact (sub hw).2.2 q hq hit (abs_lt.mpr
      ⟨lt_of_lt_of_le (sub hw).1.2.2.1 low,lt_of_le_of_lt high (sub hw).2.1.2.2.2⟩)
  let m : Marks D U := ⟨a,b,
    continuousOn_of_forall_continuousAt fun _ hw => (sub hw).1.1,
    continuousOn_of_forall_continuousAt fun _ hw => (sub hw).2.1.1,
    fun _ hw => (sub hw).1.2.1,fun _ hw => (sub hw).2.1.2.1,
    fun w hw => lt_trans (al w hw) (br w hw),
    fun w hw q hq hit l r => wi (bd w hw q hq hit l r)⟩
  exact ⟨U,m,op.mem_nhds hz,fun w hw => ⟨al w hw,br w hw,bd w hw⟩⟩

theorem auxiliaryMarks (h : rich f) : recurrentMarks f := by
  intro z d hd C hc escape
  obtain ⟨M,sub,hm⟩ := minimal_inside (ends_invariant f z hd)
  obtain ⟨x,hx⟩ := hm.1.1
  obtain ⟨s,hs⟩ := escape x
  obtain ⟨D,hD,dc⟩ := h M hm _ hc.isOpen_compl ⟨f.T s x,hs,hm.1.2.2 x hx ⟨s,rfl⟩⟩
  obtain ⟨U,m,nu,bd⟩ := Disc.tight_marks hD hd sub (W := innerDisk)
    Metric.isOpen_ball (Metric.mem_ball_self one_pos) Subset.rfl
  refine ⟨D,U,m,nu,Set.disjoint_left.mpr (fun _ ha => dc ha),?_⟩
  intro b
  obtain ⟨hl,hr,_⟩ := bd z (mem_of_mem_nhds nu)
  let l := posHit D z (m.a z)
  let r := posHit D z (m.b z)
  have h0 : (0:P) ∈ strip l r := ⟨Metric.mem_ball_self one_pos,hl,hr⟩
  obtain ⟨t,ht,q,hq,eq⟩ := Disc.late hd (sub hD.1.1) (strip_open l r) (strip_large l r) h0 b
  exact ⟨t,⟨q,hq.1,eq,hq.2⟩,ht⟩

theorem path_patch {x : X} {U : Set X} (h : U ∈ 𝓝 x) :
    ∃ V ∈ 𝓝 x, IsOpen V ∧ IsPathConnected V ∧ V ⊆ U := by
  have : Fact (Module.finrank ℝ E = 3 + 1) := ⟨by
    rw [← Module.finrank_mul_finrank ℝ ℂ E, Complex.finrank_real_complex,
      finrank_euclideanSpace_fin]⟩
  have : LocallyPathConnectedSpace X :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) X
  obtain ⟨O,sub,op,hx⟩ := mem_nhds_iff.mp h
  exact ⟨pathComponentIn O x,pathComponentIn_mem_nhds (op.mem_nhds hx),
    op.pathComponentIn x,isPathConnected_pathComponentIn hx,pathComponentIn_subset.trans sub⟩

def Marks.restrict {D : Disc f} {U V : Set X} (m : Marks D U) (h : V ⊆ U) :
    Marks D V :=
  ⟨m.a,m.b,m.ca.mono h,m.cb.mono h,fun x hx => m.ha x (h hx),fun x hx => m.hb x (h hx),
    fun x hx => m.lt x (h hx),fun x hx => m.bound x (h hx)⟩

theorem pos_cont {D : Disc f} {U : Set X} {a : X → ℝ} (ca : ContinuousOn a U)
    (ha : ∀ x ∈ U, f.T (a x) x ∈ D.point '' innerDisk) :
    ContinuousOn (fun x => posHit D x (a x)) U := by
  let g := fun x => f.T (a x) x
  have cg : ContinuousOn g U := f.cont.comp_continuousOn' (ca.prodMk continuousOn_id)
  have c : MapsTo g U D.tube.target := by
    intro x hx
    obtain ⟨q,hq,he⟩ := ha x hx
    change f.T (a x) x ∈ D.tube.target
    exact he ▸ (D.hitInv q (plate_large (inner_plate hq))).1
  apply (D.tube.continuousOn_symm.comp cg c).snd.fst.congr
  intro x hx
  obtain ⟨q,hq,he⟩ := ha x hx
  change (D.coord (f.T (a x) x)).1 = (D.tube.symm (f.T (a x) x)).2.1
  have h := plate_large (inner_plate hq)
  rw [← he,D.retr _ h,(D.hitInv q h).2]

theorem small_of_stable (hc : continued f) {M : Set X} (hm : minimalSet f M)
    (D : Disc f) (hd : good D M) : smallReturns D := by
  intro B nb
  obtain ⟨W,wb,ow,zw⟩ := mem_nhds_iff.mp (inter_mem nb
    (show innerDisk ∈ 𝓝 0 from Metric.ball_mem_nhds _ one_pos))
  have em := minimal_recurrence hm hd.1.1 (Or.inl rfl : (1:ℝ) = 1 ∨ (1:ℝ) = -1)
  obtain ⟨U,m,nu,bd⟩ := Disc.tight_marks hd (Or.inl rfl) em.ge ow zw
    (wb.trans inter_subset_right)
  obtain ⟨V,nv,ov,pv,sv⟩ := path_patch nu
  have st := hc D V (m.restrict sv) ov pv
  have p0 : ContinuousAt D.point 0 :=
    D.cont.continuousAt (Metric.ball_mem_nhds _ (by norm_num))
  obtain ⟨l,r,_⟩ := bd (D.point 0) (mem_of_mem_nhds nu)
  obtain ⟨a,la,ra⟩ := exists_between l
  obtain ⟨b,lb,rb⟩ := exists_between r
  have ev : ∀ᶠ q in 𝓝 (0:P), q ∈ W ∧ D.point q ∈ V ∧ a < q.1 ∧ q.1 < b ∧
      posHit D (D.point q) (m.a (D.point q)) < a ∧ b < posHit D (D.point q) (m.b (D.point q)) := by
    have cl := (pos_cont m.ca m.ha).continuousAt nu
    have cr := (pos_cont m.cb m.hb).continuousAt nu
    filter_upwards [ow.mem_nhds zw,p0.eventually_mem nv,
      continuous_fst.continuousAt.eventually_mem (Ioo_mem_nhds ra lb),
      p0.eventually (cl.eventually_lt continuousAt_const la),
      p0.eventually (continuousAt_const.eventually_lt cr rb)] with q hq hv hab hl hr
    exact ⟨hq,hv,hab.1,hab.2,hl,hr⟩
  obtain ⟨e,he,sub⟩ := Metric.mem_nhds_iff.mp ev
  let A := Metric.ball (0:P) e
  have ai : A ⊆ innerDisk := fun _ h => (wb (sub h).1).2
  have av : MapsTo D.point A V := fun _ h => (sub h).2.1
  refine ⟨A,Metric.ball_mem_nhds _ he,Metric.isOpen_ball,(convex_ball _ _).isPreconnected,
    fun _ h => (wb (sub h).1).1,?_⟩
  intro u hu v hv t hit
  have recordHit : t ∈ record (m.restrict sv) (D.point u) :=
    ⟨v,ai hv,hit,lt_trans (sub hu).2.2.2.2.1 (sub hv).2.2.1,
      lt_trans (sub hv).2.2.2.1 (sub hu).2.2.2.2.2⟩
  obtain ⟨τ,ct,eq,into⟩ := st _ (av hu) t recordHit
  refine ⟨τ ∘ D.point,ct.comp (D.cont.mono (ai.trans (inner_plate.trans plate_large))) av,eq,?_⟩
  intro q hq
  obtain ⟨w,hw,hw',lw,rw'⟩ := into _ (av hq)
  have hwB := (bd _ (sv (av hq))).2.2 w (inner_plate hw) ⟨τ (D.point q),hw'⟩ lw.le rw'.le
  exact ⟨w,(wb hwB).1,hw'.symm⟩

theorem Track.open_map {D : Disc f} {A : Set P} (sa : A ⊆ innerDisk)
    (R : Track D A innerDisk) (O : Set P) (so : O ⊆ A) (op : IsOpen O) :
    IsOpen (R.map '' O) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨x,hx,rfl⟩
  let y := R.map x
  let t := R.time x
  let p := fun v => f.T (-t) (D.point v)
  let g := fun v => D.tube.symm (p v)
  have hy : y ∈ largeDisk := plate_large (inner_plate (R.into (so hx)))
  have cp : ContinuousAt p y := (Disc.shift f (-t)).continuousAt.comp
    (D.cont.continuousAt (Metric.isOpen_ball.mem_nhds hy))
  have e : p y = D.point x := by
    unfold p t y
    rw [← R.eq _ (so hx),← f.add,neg_add_cancel,f.zero]
  have he := D.hitInv x (plate_large (inner_plate (sa (so hx))))
  have target : p y ∈ D.tube.target := e.symm ▸ he.1
  have gy : g y = (0,x) := by unfold g; rw [e,he.2]
  have cg : ContinuousAt g y := (D.tube.continuousAt_symm target).comp cp
  have ng : O ∈ 𝓝 (g y).2 := by rw [gy]; exact op.mem_nhds hx
  have ct := (R.ct.continuousAt (mem_of_superset ng so)).comp (f := fun v => (g v).2) cg.snd
  have nb : ∀ᶠ v in 𝓝 y, |R.time (g v).2 - (g v).1 - t| < D.width := by
    have cc := ((ct.sub cg.fst).sub (continuousAt_const (y := t))).abs
    apply cc.eventually_lt continuousAt_const
    change |R.time (g y).2 - (g y).1 - t| < D.width
    rw [gy]
    simpa [t] using D.pos
  change R.map '' O ∈ 𝓝 y
  filter_upwards [nb,cg.snd.eventually_mem ng,cp.eventually_mem (D.tube.open_target.mem_nhds target),
    Metric.isOpen_ball.mem_nhds hy] with v hv hq ht hl
  have eq : D.tube ((g v).1,(g v).2) = p v := D.tube.right_inv ht
  rw [D.fig] at eq
  have a : f.T (R.time (g v).2 - (g v).1) (p v) = D.point (R.map (g v).2) := by
    rw [← eq,← f.add,sub_add_cancel,R.eq _ (so hq)]
  have b : f.T t (p v) = D.point v := by
    unfold p
    rw [← f.add,add_neg_cancel,f.zero]
  exact ⟨(g v).2,hq,(D.spacing (plate_large (inner_plate (R.into (so hq)))) hl a b hv).2⟩

theorem Track.ordered {D : Disc f} {A : Set P} (pc : IsPreconnected A)
    (R S : Track D A innerDisk) {x : P} (hx : x ∈ A) {d : ℝ} (hd : d ≠ 0)
    (lt : d * (R.map x).1 < d * (S.map x).1) :
    ∀ y ∈ A, d * (R.map y).1 < d * (S.map y).1 := by
  intro y hy
  by_contra! hn
  obtain ⟨z,hz,eq⟩ := pc.intermediate_value₂ hx hy (continuousOn_const.mul R.cm.fst)
    (continuousOn_const.mul S.cm.fst) lt.le hn
  have b := inner_plate.trans plate_large
  have h : f.T (R.time z - S.time z) (D.point (S.map z)) = D.point (R.map z) := by
    rw [← S.eq _ hz,← f.add,sub_add_cancel,R.eq _ hz]
  have e : R.time z = S.time z := by
    by_contra ne
    exact D.order _ (b (S.into hz)) _ (b (R.into hz)) _ h (sub_ne_zero.mpr ne)
      (mul_left_cancel₀ hd eq).symm
  have same := (track_unique b b pc R S hz e x hx).2
  rw [same] at lt
  exact (lt_irrefl _ lt)

theorem bilateral.side {D : Disc f} {M : Set X} (h : bilateral D M)
    {A : Set P} (na : A ∈ 𝓝 0) {d : ℝ} (hd : d = 1 ∨ d = -1)
    {e : ℝ} (he : 0 < e) :
    ∃ q ∈ A, D.point q ∈ M ∧ 0 < d * q.1 ∧ d * q.1 < e := by
  obtain ⟨r,hr,ar⟩ := Metric.mem_nhds_iff.mp na
  obtain ⟨u,v,hu,hv,lu,lv,mu,mv⟩ := h.2 _ (lt_min hr he)
  have est : ∀ q : P, ‖q‖ < min r e → q ∈ A ∧ -e < q.1 ∧ q.1 < e := by
    intro q hq
    obtain ⟨a,b⟩ := lt_min_iff.mp hq
    exact ⟨ar (by simpa [Metric.mem_ball] using a),
      abs_lt.mp (by simpa [Real.norm_eq_abs] using (norm_fst_le q).trans_lt b)⟩
  rcases hd with rfl | rfl
  · exact ⟨v,(est v hv).1,mv,by simpa using lv,by simpa using (est v hv).2.2⟩
  · exact ⟨u,(est u hu).1,mu,by linarith,by linarith [(est u hu).2.1]⟩

theorem Track.arbitrarily_small {M : Set X} (hm : minimalSet f M)
    {D : Disc f} (hg : good D M) {A : Set P} (na : A ∈ 𝓝 0)
    (oa : IsOpen A) (sa : A ⊆ innerDisk) (ex : extendsTimes D A innerDisk)
    {d : ℝ} (hd : d = 1 ∨ d = -1) {e : ℝ} (he : 0 < e) :
    ∃ R : Track D A innerDisk, 0 < d*(R.map 0).1 ∧ d*(R.map 0).1 < e := by
  obtain ⟨q,hq,mq,pq,lq⟩ := hg.1.side na hd he
  have b := inner_plate.trans plate_large
  have mq' : D.point q ∈ ends f (D.point 0) 1 := by
    rw [minimal_recurrence hm hg.1.1 (Or.inl rfl)]
    exact mq
  let W := A ∩ (fun x : P => d*x.1) ⁻¹' Ioo 0 e
  have wo : IsOpen W := oa.inter (isOpen_Ioo.preimage (continuous_const.mul continuous_fst))
  have ws : W ⊆ largeDisk := inter_subset_left.trans (sa.trans b)
  obtain ⟨t,_,u,hu,hit⟩ := Disc.late (Or.inl rfl) mq' wo ws ⟨hq,pq,lq⟩ 0
  have za := mem_of_mem_nhds na
  obtain ⟨R,eq⟩ := track_exists (sa.trans b) b ex za hu.1 hit
  have same := R.eq _ za
  rw [eq,hit] at same
  have em := congrArg D.coord same
  rw [D.retr _ (ws hu),D.retr _ (b (R.into za))] at em
  exact ⟨R,by rw [← em]; exact hu.2⟩

theorem make_order {M : Set X} (hm : minimalSet f M) {D : Disc f} (hg : good D M)
    (hs : smallReturns D) {d : ℝ} (hd : d = 1 ∨ d = -1) : orderedMaps D d := by
  obtain ⟨A,na,oa,pc,sa,ex⟩ := hs innerDisk (Metric.ball_mem_nhds _ one_pos)
  have za := mem_of_mem_nhds na
  let S := {r : ℝ | 0 < r ∧ ∃ R : Track D A innerDisk, d * (R.map 0).1 = r}
  have low : ∀ e : ℝ, 0 < e → ∃ r ∈ S, r < e := by
    intro e he
    obtain ⟨R,hp,hr⟩ := Track.arbitrarily_small hm hg na oa sa ex hd he
    exact ⟨_,⟨hp,R,rfl⟩,hr⟩
  have glb : IsGLB S 0 := by
    refine ⟨fun _ h => h.1.le,?_⟩
    intro e he
    by_contra! hn
    obtain ⟨r,hr,h⟩ := low e hn
    exact h.not_ge (he hr)
  obtain ⟨r,hr,_⟩ := low 1 one_pos
  obtain ⟨u,anti,pu,tu,hu⟩ := glb.exists_seq_strictAnti_tendsto_of_notMem
    (fun h => lt_irrefl 0 h.1) ⟨r,hr⟩
  choose R eq using fun n => (hu n).2
  let I : Track D A innerDisk := ⟨fun _ => 0,id,continuousOn_const,continuousOn_id,
    fun _ h => sa h,fun _ _ => f.zero _⟩
  have nd : d ≠ 0 := by rcases hd with rfl | rfl <;> norm_num
  refine ⟨A,na,oa,sa,fun n => (R n).map,?_,?_⟩
  · intro n
    refine ⟨(R n).cm,(R n).open_map sa,?_⟩
    intro q hq
    refine ⟨inner_plate ((R n).into hq),⟨_,(R n).eq _ hq⟩,
      Track.ordered pc I (R (n+1)) za nd ?_ q hq,
      Track.ordered pc (R (n+1)) (R n) za nd ?_ q hq⟩
    · change d * 0 < _
      rw [mul_zero,eq]
      exact pu _
    · rw [eq,eq]
      exact anti (Nat.lt_succ_self n)
  · have val : (fun n => ((R n).map 0).1) = fun n => d * u n := by
      funext n
      rw [← eq]
      rcases hd with rfl | rfl <;> ring
    rw [val]
    simpa using tu.const_mul d

theorem returnControl (hc : continued f) {M : Set X} (hm : minimalSet f M)
    (D : Disc f) (hd : good D M) :
    smallReturns D ∧ orderedMaps D 1 ∧ orderedMaps D (-1) := by
  have hs := small_of_stable hc hm D hd
  exact ⟨hs,make_order hm hd hs (Or.inl rfl),make_order hm hd hs (Or.inr rfl)⟩

theorem Disc.gap {D : Disc f} {z : X} {t a : ℝ} {q : P} (hq : q ∈ innerDisk)
    (hit : f.T t z = D.point q) (ma : f.T a z ∈ D.point '' innerDisk)
    (ne : q.1 ≠ posHit D z a) : D.width ≤ |t-a| := by
  obtain ⟨u,hu,mu⟩ := ma
  by_contra! small
  have eq := (D.spacing (plate_large (inner_plate hq)) (plate_large (inner_plate hu))
    hit mu.symm small).1
  apply ne
  unfold posHit
  rw [← eq,hit,D.retr q (plate_large (inner_plate hq))]

theorem Disc.ne_x {D : Disc f} {z : X} {t a : ℝ} {q : P} (hq : q ∈ plate)
    (hit : f.T t z = D.point q) (ma : f.T a z ∈ D.point '' innerDisk)
    (far : D.width ≤ |t-a|) : q.1 ≠ posHit D z a := by
  obtain ⟨u,hu,mu⟩ := ma
  have h : f.T (t-a) (D.point u) = D.point q := by
    rw [mu,← f.add,sub_add_cancel,hit]
  have ne : t-a ≠ 0 := by
    intro e
    rw [e,abs_zero] at far
    exact D.pos.not_ge far
  unfold posHit
  rw [← mu,D.retr u (plate_large (inner_plate hu))]
  exact (D.order u (plate_large (inner_plate hu)) q (plate_large hq) _ h ne).symm

theorem Marks.graph_closed {D : Disc f} {U : Set X} (m : Marks D U) :
    IsClosed {p : U × ℝ | p.2 ∈ record m p.1.val} := by
  have : CompactSpace plate :=
    isCompact_iff_compactSpace.mp (show IsCompact plate from isCompact_closedBall _ _)
  let Z := (U × ℝ) × ↥plate
  let w := fun p : Z => p.1.1.val
  let t := fun p : Z => p.1.2
  let q := fun p : Z => p.2.val
  let B := {p : Z | f.T (t p) (w p) = D.point (q p) ∧
    posHit D (w p) (m.a (w p)) ≤ (q p).1 ∧ (q p).1 ≤ posHit D (w p) (m.b (w p)) ∧
    D.width ≤ |t p - m.a (w p)| ∧ D.width ≤ |t p - m.b (w p)|}
  have cw : Continuous w := continuous_subtype_val.comp continuous_fst.fst
  have ct : Continuous t := continuous_fst.snd
  have cq : Continuous q := continuous_subtype_val.comp continuous_snd
  have cp : Continuous (fun p => D.point (q p)) :=
    (D.cont.mono plate_large).domRestrict.comp continuous_snd
  have cl : Continuous (fun p => posHit D (w p) (m.a (w p))) :=
    (pos_cont m.ca m.ha).domRestrict.comp continuous_fst.fst
  have cr : Continuous (fun p => posHit D (w p) (m.b (w p))) :=
    (pos_cont m.cb m.hb).domRestrict.comp continuous_fst.fst
  have ca : Continuous (fun p => m.a (w p)) := m.ca.domRestrict.comp continuous_fst.fst
  have cb : Continuous (fun p => m.b (w p)) := m.cb.domRestrict.comp continuous_fst.fst
  have cg : Continuous (fun p => f.T (t p) (w p)) := f.cont.comp (ct.prodMk cw)
  have ck : IsClosed B := (isClosed_eq cg cp).inter ((isClosed_le cl cq.fst).inter
    ((isClosed_le cq.fst cr).inter ((isClosed_le continuous_const (ct.sub ca).abs).inter
      (isClosed_le continuous_const (ct.sub cb).abs))))
  have eq : {p : U × ℝ | p.2 ∈ record m p.1.val} = Prod.fst '' B := by
    ext p
    constructor
    · rintro ⟨v,hv,hit,l,r⟩
      exact ⟨(p,⟨v,inner_plate hv⟩),⟨hit,l.le,r.le,
        Disc.gap hv hit (m.ha _ p.1.property) l.ne',
        Disc.gap hv hit (m.hb _ p.1.property) r.ne⟩,rfl⟩
    · rintro ⟨⟨p,v⟩,⟨hit,l,r,a,b⟩,rfl⟩
      exact ⟨v.val,m.bound _ p.1.property _ v.property ⟨p.2,hit⟩ l r,hit,
        lt_of_le_of_ne l (Disc.ne_x v.property hit (m.ha _ p.1.property) a).symm,
        lt_of_le_of_ne r (Disc.ne_x v.property hit (m.hb _ p.1.property) b)⟩
  rw [eq]
  exact isClosedMap_fst_of_compactSpace _ ck

theorem Marks.local_hit {D : Disc f} {U : Set X} (m : Marks D U) (op : IsOpen U)
    {z : X} (hz : z ∈ U) {t : ℝ} (ht : t ∈ record m z) :
    ∃ a : X → ℝ, a z = t ∧ ∀ᶠ w in 𝓝 z, ContinuousAt a w ∧ a w ∈ record m w := by
  obtain ⟨q,hq,eq,l,r⟩ := ht
  obtain ⟨i,hi,iq⟩ := exists_between l
  obtain ⟨j,qj,hj⟩ := exists_between r
  obtain ⟨a,ea,ha⟩ := Disc.follow eq (strip_open i j) (strip_large i j) ⟨hq,iq,qj⟩
  have cl := (pos_cont m.ca m.ha).continuousAt (op.mem_nhds hz)
  have cr := (pos_cont m.cb m.hb).continuousAt (op.mem_nhds hz)
  refine ⟨a,ea,?_⟩
  filter_upwards [ha,cl.eventually_lt continuousAt_const hi,
    continuousAt_const.eventually_lt cr hj] with w hw li jr
  obtain ⟨ca,v,hv,hit⟩ := hw
  exact ⟨ca,v,hv.1,hit,lt_trans li hv.2.1,lt_trans hv.2.2 jr⟩

theorem spaced_finite {S : Set ℝ} {e : ℝ} (he : 0 < e)
    (sep : ∀ s ∈ S, ∀ t ∈ S, |s-t| < e → s = t) (a b : ℝ) :
    (S ∩ Icc a b).Finite := by
  have cl : IsClosed S := by
    apply Metric.isClosed_of_pairwise_le_dist he
    intro x hx y hy ne
    rw [Real.dist_eq]
    exact le_of_not_gt fun h => ne (sep _ hx _ hy h)
  apply (isCompact_Icc.inter_left cl).finite
  rw [isDiscrete_iff_forall_mem_exists_isOpen]
  intro t ht
  refine ⟨Metric.ball t e,Metric.isOpen_ball,?_⟩
  ext s
  constructor
  · rintro ⟨h,hs⟩
    rw [Metric.mem_ball,Real.dist_eq] at h
    exact sep _ hs.1 _ ht.1 h
  · rintro (rfl : s = t)
    exact ⟨Metric.mem_ball_self he,ht⟩

section
variable {D : Disc f} {U : Set X} (m : Marks D U)

theorem Marks.in_disk {z : X} {t : ℝ} (h : t ∈ record m z) :
    f.T t z ∈ D.point '' innerDisk := by
  obtain ⟨u,hu,eq,_⟩ := h
  exact ⟨u,hu,eq.symm⟩

theorem Disc.time_eq (D : Disc f) {z : X} {a b : ℝ}
    (ha : f.T a z ∈ D.point '' innerDisk) (hb : f.T b z ∈ D.point '' innerDisk)
    (h : |a-b| < D.width) : a = b := by
  obtain ⟨u,hu,eu⟩ := ha
  obtain ⟨v,hv,ev⟩ := hb
  exact (D.spacing (plate_large (inner_plate hu)) (plate_large (inner_plate hv))
    eu.symm ev.symm h).1

theorem Marks.separated (z : X) :
    ∀ s ∈ record m z, ∀ t ∈ record m z, |s-t| < D.width → s = t :=
  fun _ hs _ ht => D.time_eq (m.in_disk hs) (m.in_disk ht)

theorem Marks.finite (z : X) (a b : ℝ) : (record m z ∩ Icc a b).Finite :=
  spaced_finite D.pos (m.separated z) a b

def cutTimes (d a b : ℝ) (z : X) :=
  {t ∈ record m z | a < d*t ∧ d*t < b}

theorem cut_bound {d a b t : ℝ} (hd : d = 1 ∨ d = -1)
    (l : a ≤ d*t) (r : d*t ≤ b) : t ∈ Icc (min a (-b)) (max b (-a)) := by
  rcases hd with rfl | rfl
  · simpa using And.intro ((min_le_left a (-b)).trans l) (r.trans (le_max_left b (-a)))
  · exact ⟨(min_le_right _ _).trans (by linarith),le_trans (by linarith) (le_max_right _ _)⟩

theorem Marks.cut_finite {d : ℝ} (hd : d = 1 ∨ d = -1) (a b : ℝ) (z : X) :
    (cutTimes m d a b z).Finite :=
  (m.finite z (min a (-b)) (max b (-a))).subset fun _ h =>
    ⟨h.1,cut_bound hd h.2.1.le h.2.2.le⟩

theorem Marks.miss (op : IsOpen U) {z : X} (hz : z ∈ U) {t : ℝ}
    (h : t ∉ record m z) : ∀ᶠ p : X × ℝ in 𝓝 (z,t), p.2 ∉ record m p.1 := by
  have e := (op.isOpenMap_subtype_val.prodMap (IsOpenMap.id : IsOpenMap (@id ℝ)))
    _ m.graph_closed.isOpen_compl
  have ht : (z,t) ∈ Prod.map (Subtype.val : U → X) (@id ℝ) ''
      {p : U × ℝ | p.2 ∈ record m p.1.val}ᶜ := ⟨(⟨z,hz⟩,t),h,rfl⟩
  filter_upwards [e.mem_nhds ht] with p hp
  obtain ⟨q,hq,rfl⟩ := hp
  exact hq

theorem Marks.cut_near (op : IsOpen U) {z : X} (hz : z ∈ U) {d : ℝ}
    (hd : d = 1 ∨ d = -1) {a b : X → ℝ} (ca : ContinuousAt a z) (cb : ContinuousAt b z)
    (na : ∀ t ∈ record m z, d*t ≠ a z) (nb : ∀ t ∈ record m z, d*t ≠ b z)
    {e : ℝ} (he : 0 < e) :
    ∀ᶠ w in 𝓝 z, ∀ s ∈ cutTimes m d (a w) (b w) w,
      ∃ t ∈ cutTimes m d (a z) (b z) z, |s-t| < e := by
  let l := a z - 1
  let r := b z + 1
  let K := Icc (min l (-r)) (max r (-l))
  have hk : IsCompact K := isCompact_Icc
  have ev : ∀ᶠ w in 𝓝 z, ∀ s ∈ K, s ∈ cutTimes m d (a w) (b w) w →
      ∃ t ∈ cutTimes m d (a z) (b z) z, |s-t| < e := by
    apply hk.eventually_forall_of_forall_eventually
    intro t _
    have ct : ContinuousAt (fun p : X × ℝ => d*p.2) (z,t) :=
      continuousAt_const.mul continuous_snd.continuousAt
    by_cases ht : t ∈ record m z
    · rcases lt_or_gt_of_ne (na t ht) with lt | gt
      · filter_upwards [ct.eventually_lt (ca.comp continuous_fst.continuousAt) lt] with p hp h
        exact (not_lt_of_ge hp.le h.2.1).elim
      rcases lt_or_gt_of_ne (nb t ht) with lt | hi
      · filter_upwards [continuous_snd.continuousAt.eventually_mem
          (Metric.ball_mem_nhds t he)] with p hp _
        exact ⟨t,⟨ht,gt,lt⟩,by simpa [Metric.mem_ball,Real.dist_eq] using hp⟩
      · filter_upwards [(cb.comp continuous_fst.continuousAt).eventually_lt ct hi] with p hp h
        exact (not_lt_of_ge hp.le h.2.2).elim
    · filter_upwards [m.miss op hz ht] with p hp h
      exact (hp h.1).elim
  filter_upwards [ev,continuousAt_const.eventually_lt ca (show l < a z by unfold l; linarith),
    cb.eventually_lt continuousAt_const (show b z < r by unfold r; linarith)] with w hw hl hr s hs
  exact hw s (cut_bound hd (hl.trans hs.2.1).le (hs.2.2.trans hr).le) hs

end

section
variable {D : Disc f} {U : Set X} (m : Marks D U)

theorem Marks.cut_count (op : IsOpen U) {z : X} (hz : z ∈ U) {d : ℝ}
    (hd : d = 1 ∨ d = -1) {a b : X → ℝ} (ca : ContinuousAt a z) (cb : ContinuousAt b z)
    (na : ∀ t ∈ record m z, d*t ≠ a z) (nb : ∀ t ∈ record m z, d*t ≠ b z) :
    ∀ᶠ w in 𝓝 z, (cutTimes m d (a w) (b w) w).ncard =
      (cutTimes m d (a z) (b z) z).ncard := by
  let S := cutTimes m d (a z) (b z) z
  let e := D.width / 2
  have he : 0 < e := half_pos D.pos
  have chooseHit : ∀ t ∈ S, ∀ᶠ w in 𝓝 z, ∃ s ∈ cutTimes m d (a w) (b w) w,
      |s-t| < e := by
    intro t ht
    obtain ⟨g,eg,hg⟩ := m.local_hit op hz ht.1
    have cg := hg.self_of_nhds.1
    have dc : ContinuousAt (fun w => d*g w) z := continuousAt_const.mul cg
    filter_upwards [hg,ca.eventually_lt dc (by rw [eg]; exact ht.2.1),
      dc.eventually_lt cb (by rw [eg]; exact ht.2.2),
      cg.eventually_mem (show Metric.ball t e ∈ 𝓝 (g z) by rw [eg]; exact Metric.ball_mem_nhds _ he)]
      with w hw hl hr hp
    exact ⟨g w,⟨hw.2,hl,hr⟩,by simpa [Metric.mem_ball,Real.dist_eq] using hp⟩
  have fs : S.Finite := m.cut_finite hd _ _ _
  filter_upwards [m.cut_near op hz hd ca cb na nb he,
    (eventually_all_finite fs).mpr chooseHit] with w h1 h2
  choose! g hg dist using h2
  symm
  refine Set.ncard_congr (s := S) (fun t _ => g t) hg ?_ ?_
  · intro s t hs ht eq
    apply m.separated z s hs.1 t ht.1
    have ds := abs_lt.mp (dist s hs)
    have dt := abs_lt.mp (dist t ht)
    rw [eq] at ds
    unfold e at ds dt
    rw [abs_lt]
    constructor <;> linarith
  · intro s hs
    obtain ⟨t,ht,hst⟩ := h1 s hs
    refine ⟨t,ht,m.separated w _ (hg _ ht).1 _ hs.1 ?_⟩
    have dt := abs_lt.mp (dist t ht)
    have ds := abs_lt.mp hst
    unfold e at ds dt
    rw [abs_lt]
    constructor <;> linarith

end

theorem dir_ne {d : ℝ} (hd : d = 1 ∨ d = -1) : d ≠ 0 := by
  rcases hd with rfl | rfl <;> norm_num

theorem dir_dist {d : ℝ} (hd : d = 1 ∨ d = -1) (s t : ℝ) :
    |d*s-d*t| = |s-t| := by
  rw [← mul_sub,abs_mul]
  rcases hd with rfl | rfl <;> simp

section
variable {D : Disc f} {U : Set X} (m : Marks D U)

theorem Marks.not_a {z : X} (hz : z ∈ U) {t : ℝ} (ht : t ∈ record m z) :
    t ≠ m.a z := by
  obtain ⟨q,hq,hit,l,_⟩ := ht
  have far := Disc.gap hq hit (m.ha _ hz) l.ne'
  rintro rfl
  rw [sub_self,abs_zero] at far
  exact D.pos.not_ge far

def indexed (d : ℝ) (n : ℕ) (z : X) (t : ℝ) : Prop :=
  t ∈ record m z ∧ d*m.a z < d*t ∧ (cutTimes m d (d*m.a z) (d*t) z).ncard = n

theorem Marks.index_unique {d : ℝ} (hd : d = 1 ∨ d = -1)
    {n : ℕ} {z : X} {s t : ℝ} (hs : indexed m d n z s) (ht : indexed m d n z t) : s = t := by
  have aux : ∀ a b, indexed m d n z a → indexed m d n z b → ¬ d*a < d*b := by
    intro a b ha hb lt
    have sub : cutTimes m d (d*m.a z) (d*a) z ⊂ cutTimes m d (d*m.a z) (d*b) z := by
      refine ⟨fun _ h => ⟨h.1,h.2.1,h.2.2.trans lt⟩,?_⟩
      intro h
      exact lt_irrefl _ (h (show a ∈ cutTimes m d (d*m.a z) (d*b) z from
        ⟨ha.1,ha.2.1,lt⟩)).2.2
    have bad := Set.ncard_lt_ncard sub (m.cut_finite hd _ _ _)
    rw [ha.2.2,hb.2.2] at bad
    exact lt_irrefl _ bad
  exact mul_left_cancel₀ (dir_ne hd)
    (le_antisymm (not_lt.mp (aux _ _ ht hs)) (not_lt.mp (aux _ _ hs ht)))

theorem Marks.offset {d : ℝ} (hd : d = 1 ∨ d = -1) {z : X} {t : ℝ}
    (ht : t ∈ record m z) (a : ℝ) :
    (∀ s ∈ record m z, d*s ≠ d*t-D.width/2) ∧
    cutTimes m d a (d*t-D.width/2) z = cutTimes m d a (d*t) z := by
  have aux : ∀ s ∈ record m z, d*s < d*t → d*s < d*t-D.width/2 := by
    intro s hs lt
    have ge : D.width ≤ |d*s-d*t| := by
      rw [dir_dist hd]
      exact le_of_not_gt fun h => lt.ne (congrArg (d * ·) (m.separated z _ hs _ ht h))
    rw [abs_of_neg (sub_neg.mpr lt)] at ge
    linarith [D.pos]
  constructor
  · intro s hs eq
    exact (aux s hs (by linarith [D.pos])).ne eq
  · ext s
    exact ⟨fun h => ⟨h.1,h.2.1,h.2.2.trans (by linarith [D.pos])⟩,
      fun h => ⟨h.1,h.2.1,aux _ h.1 h.2.2⟩⟩

theorem Marks.local_index (op : IsOpen U) {z : X} (hz : z ∈ U) {d : ℝ}
    (hd : d = 1 ∨ d = -1) {t : ℝ} (ht : t ∈ record m z) :
    ∃ g : X → ℝ, g z = t ∧ ContinuousAt g z ∧
      ∀ᶠ w in 𝓝 z, g w ∈ record m w ∧ ∀ n, indexed m d n w (g w) ↔ indexed m d n z t := by
  obtain ⟨g,eg,hg⟩ := m.local_hit op hz ht
  have cg := hg.self_of_nhds.1
  have ca := (continuousAt_const (y := d)).mul (m.ca.continuousAt (op.mem_nhds hz))
  have cb : ContinuousAt (fun w => d*g w) z := continuousAt_const.mul cg
  have na : ∀ s ∈ record m z, d*s ≠ d*m.a z :=
    fun _ hs e => m.not_a hz hs (mul_left_cancel₀ (dir_ne hd) e)
  have hc := m.cut_count op hz hd ca (cb.sub (continuousAt_const (y := D.width/2))) na
    (m.offset hd hg.self_of_nhds.2 0).1
  have e : ∀ᶠ w in 𝓝 z, d*m.a w < d*g w ↔ d*m.a z < d*t := by
    rcases lt_or_gt_of_ne (na t ht) with h|h
    · filter_upwards [cb.eventually_lt ca (by rw [eg]; exact h)] with w hw
      exact iff_of_false (not_lt.mpr hw.le) (not_lt.mpr h.le)
    · filter_upwards [ca.eventually_lt cb (by rw [eg]; exact h)] with w hw
      exact iff_of_true hw h
  refine ⟨g,eg,cg,?_⟩
  filter_upwards [hg,hc,e] with w hw count he
  refine ⟨hw.2,?_⟩
  intro n
  simp only [Pi.mul_apply, Pi.sub_apply] at count
  rw [(m.offset hd hw.2 _).2,eg,(m.offset hd ht _).2] at count
  simp only [indexed,hw.2,ht,he,count]

end

section
variable {D : Disc f} {U : Set X} (m : Marks D U)

theorem Marks.index_miss (op : IsOpen U) {z : X} (hz : z ∈ U) {d : ℝ}
    (hd : d = 1 ∨ d = -1) {n : ℕ} {t : ℝ} (bad : ¬indexed m d n z t) :
    ∀ᶠ p : X × ℝ in 𝓝 (z,t), ¬indexed m d n p.1 p.2 := by
  by_cases ht : t ∈ record m z
  · obtain ⟨g,eg,cg,hg⟩ := m.local_index op hz hd ht
    have near : ∀ᶠ p : X × ℝ in 𝓝 (z,t), |p.2 - g p.1| < D.width := by
      apply (continuous_snd.continuousAt.sub (cg.comp continuousAt_fst)).abs.eventually_lt
        continuousAt_const
      change |t-g z| < D.width
      simpa [eg] using D.pos
    filter_upwards [near,continuousAt_fst.eventually hg] with p hp h hit
    have eq := m.separated _ _ hit.1 _ h.1 hp
    exact bad ((h.2 n).mp (by rw [← eq]; exact hit))
  · filter_upwards [m.miss op hz ht] with p hp h
    exact hp h.1

end

section
variable {D : Disc f} {U : Set X} (m : Marks D U)

theorem Marks.escape_index (op : IsOpen U) {z : X} (hz : z ∈ U) {d : ℝ}
    (hd : d = 1 ∨ d = -1) {n : ℕ} (bad : ∀ t, ¬ indexed m d n z t) (b : ℝ) :
    ∀ᶠ w in 𝓝 z, ∀ t, indexed m d n w t → b < d*t := by
  let l := d*m.a z - 1
  let K := Icc (min l (-b)) (max b (-l))
  have hk : IsCompact K := isCompact_Icc
  have ev : ∀ᶠ w in 𝓝 z, ∀ s ∈ K, ¬ indexed m d n w s :=
    hk.eventually_forall_of_forall_eventually (fun t _ => m.index_miss op hz hd (bad t))
  have ca : ContinuousAt (fun w => d*m.a w) z :=
    continuousAt_const.mul (m.ca.continuousAt (op.mem_nhds hz))
  filter_upwards [ev,continuousAt_const.eventually_lt ca (show l < d*m.a z by unfold l; linarith)]
    with w hw hl t hit
  exact lt_of_not_ge fun h => hw _ (cut_bound hd (hl.trans hit.2.1).le h) hit

end

theorem boundary_arc {U A : Set X} (pc : IsPathConnected U) (op : IsOpen A)
    {x y : X} (hx : x ∈ U) (hy : y ∈ U) (ha : x ∈ A) (hb : y ∉ A) :
    ∃ z ∈ U, z ∉ A ∧ ∀ V ∈ 𝓝 z, ∃ B ⊆ A ∩ V, IsPreconnected B ∧ z ∈ closure B := by
  obtain ⟨p,hp⟩ := pc.joinedIn x hx y hy
  let g := p.extend
  have cg : Continuous g := p.continuous_extend
  let K := Icc (0:ℝ) 1 ∩ g ⁻¹' Aᶜ
  have ck : IsCompact K := isCompact_Icc.inter_right (op.isClosed_compl.preimage cg)
  have h1 : (1:ℝ) ∈ K :=
    ⟨⟨zero_le_one,le_rfl⟩,show g 1 ∉ A by rw [show g 1 = y from p.extend_one]; exact hb⟩
  obtain ⟨r,hr,low⟩ := ck.exists_isMinOn ⟨1,h1⟩ continuous_id.continuousOn
  have pos : 0 < r := by
    refine lt_of_le_of_ne hr.1.1 ?_
    rintro rfl
    exact hr.2 (show g 0 ∈ A by rw [show g 0 = x from p.extend_zero]; exact ha)
  have gu : g r ∈ U := by
    have h : g r ∈ range p := by rw [← p.extend_range]; exact ⟨r,rfl⟩
    obtain ⟨t,eq⟩ := h
    exact eq ▸ hp t
  refine ⟨g r,gu,hr.2,?_⟩
  intro V nv
  obtain ⟨l,hl,sub⟩ := exists_Ioc_subset_of_mem_nhds' (cg.continuousAt.preimage_mem_nhds nv) pos
  refine ⟨g '' Ioo l r,?_,isPreconnected_Ioo.image _ cg.continuousOn,
    mem_closure_image cg.continuousAt (by rw [closure_Ioo hl.2.ne]; exact ⟨hl.2.le,le_rfl⟩)⟩
  rintro _ ⟨s,hs,rfl⟩
  refine ⟨?_,sub ⟨hs.1,hs.2.le⟩⟩
  by_contra h
  exact hs.2.not_ge (isMinOn_iff.mp low s
    ⟨⟨hl.1.trans hs.1.le,hs.2.le.trans hr.1.2⟩,h⟩)

theorem Disc.escape (D : Disc f) (w : X) : ∃ t, f.T t w ∉ D.point '' plate := by
  by_contra! h
  obtain ⟨p,hp,ep⟩ := h (D.width/2)
  obtain ⟨q,hq,eq⟩ := h 0
  have pos := D.pos
  have bad := (D.spacing (plate_large hp) (plate_large hq) ep.symm eq.symm
    (by rw [abs_lt]; constructor <;> linarith)).1
  linarith

theorem Disc.closed_plate (D : Disc f) : IsClosed (D.point '' plate) :=
  ((show IsCompact plate from isCompact_closedBall _ _).image_of_continuousOn
    (D.cont.mono plate_large)).isClosed

section
variable {D : Disc f} {U : Set X} (m : Marks D U)

theorem Marks.many {z : X} {d : ℝ} (hd : d = 1 ∨ d = -1)
    (late : ∀ b, ∃ t ∈ record m z, b < d*t) (a : ℝ) (N : ℕ) :
    ∃ b, (∀ t ∈ record m z, d*t ≠ b) ∧ N ≤ (cutTimes m d a b z).ncard := by
  induction N with
  | zero =>
    obtain ⟨t,ht,_⟩ := late a
    exact ⟨_,(m.offset hd ht a).1,Nat.zero_le _⟩
  | succ N ih =>
    obtain ⟨b,_,hb⟩ := ih
    obtain ⟨s,hs,ls⟩ := late (max a b)
    obtain ⟨t,ht,lt⟩ := late (d*s)
    have sub : cutTimes m d a b z ⊂ cutTimes m d a (d*t) z := by
      obtain ⟨l,r⟩ := max_lt_iff.mp ls
      refine ⟨fun _ h => ⟨h.1,h.2.1,h.2.2.trans (r.trans lt)⟩,?_⟩
      intro h
      exact r.not_ge (h (show s ∈ cutTimes m d a (d*t) z from ⟨hs,l,lt⟩)).2.2.le
    refine ⟨_,(m.offset hd ht a).1,?_⟩
    rw [(m.offset hd ht a).2]
    exact lt_of_le_of_lt hb (Set.ncard_lt_ncard sub (m.cut_finite hd _ _ _))

theorem Marks.index_branch (op : IsOpen U) {d : ℝ} (hd : d = 1 ∨ d = -1) (n : ℕ) :
    ∃ (A : Set X) (g : X → ℝ), IsOpen A ∧
      (∀ z, z ∈ A ↔ z ∈ U ∧ ∃ t, indexed m d n z t) ∧
      ∀ z ∈ A, ContinuousAt g z ∧ indexed m d n z (g z) := by
  let A := {z ∈ U | ∃ t, indexed m d n z t}
  choose! g hg using (fun z (hz : z ∈ A) => hz.2)
  have ev : ∀ z ∈ A, A ∈ 𝓝 z ∧ ContinuousAt g z := by
    intro z hz
    obtain ⟨b,_,cb,hb⟩ := m.local_index op hz.1 hd (hg z hz).1
    have both : ∀ᶠ w in 𝓝 z, w ∈ A ∧ g w = b w := by
      filter_upwards [op.mem_nhds hz.1,hb] with w hw h
      have hbw := (h.2 n).mpr (hg z hz)
      have ha : w ∈ A := ⟨hw,b w,hbw⟩
      exact ⟨ha,m.index_unique hd (hg _ ha) hbw⟩
    exact ⟨both.mono (fun _ h => h.1),cb.congr_of_eventuallyEq (both.mono fun _ h => h.2)⟩
  exact ⟨A,g,isOpen_iff_mem_nhds.mpr (fun z hz => (ev z hz).1),fun _ => Iff.rfl,
    fun z hz => ⟨(ev z hz).2,hg z hz⟩⟩

theorem Marks.no_escape (op : IsOpen U) {z : X} (hz : z ∈ U) {d : ℝ}
    (hd : d = 1 ∨ d = -1) (late : ∀ b, ∃ t ∈ record m z, b < d*t)
    {B : Set X} (bu : B ⊆ U) (pc : IsPreconnected B) (cl : z ∈ closure B)
    {a b : X → ℝ} (ca : ContinuousAt a z) (na : ∀ t ∈ record m z, d*t ≠ a z)
    (goodB : ∀ w ∈ B, ContinuousAt a w ∧ ContinuousAt b w ∧
      (∀ t ∈ record m w, d*t ≠ a w) ∧ (∀ t ∈ record m w, d*t ≠ b w))
    (div : ∀ r, ∀ᶠ w in 𝓝 z, w ∈ B → r < b w) : False := by
  let c := fun w => (cutTimes m d (a w) (b w) w).ncard
  have cc : ContinuousOn c B := by
    apply continuousOn_of_forall_continuousAt
    intro w hw
    obtain ⟨h1,h2,h3,h4⟩ := goodB w hw
    exact (continuousAt_const (y := c w)).congr_of_eventuallyEq
      (m.cut_count op (bu hw) hd h1 h2 h3 h4)
  obtain ⟨x,hx⟩ := closure_nonempty_iff.mp (show (closure B).Nonempty from ⟨z,cl⟩)
  obtain ⟨r,nr,hr⟩ := m.many hd late (a z) (c x + 1)
  have ev := m.cut_count op hz hd ca (continuousAt_const (y := r)) na nr
  obtain ⟨w,⟨h,eq⟩,hw⟩ := mem_closure_iff_nhds.mp cl _ ((div r).and ev)
  have sub : cutTimes m d (a w) r w ⊆ cutTimes m d (a w) (b w) w :=
    fun _ p => ⟨p.1,p.2.1,p.2.2.trans (h hw)⟩
  have le : c x + 1 ≤ c w :=
    hr.trans (eq ▸ Set.ncard_le_ncard sub (m.cut_finite hd _ _ _))
  exact Nat.not_succ_le_self _ (le.trans (pc.constant cc hw hx).le)

end

theorem continueTimes (h : recurrentMarks f) : continued f := by
  intro D U m op pc x hx t ht
  obtain ⟨d,hd,lt⟩ : ∃ d : ℝ, (d = 1 ∨ d = -1) ∧ d*m.a x < d*t := by
    rcases lt_or_gt_of_ne (m.not_a hx ht) with lt|lt
    · exact ⟨-1,Or.inr rfl,by linarith⟩
    · exact ⟨1,Or.inl rfl,by linarith⟩
  let n := (cutTimes m d (d*m.a x) (d*t) x).ncard
  have ini : indexed m d n x t := ⟨ht,lt,rfl⟩
  obtain ⟨A,g,oa,iffA,ga⟩ := m.index_branch op hd n
  have xa := (iffA x).mpr ⟨hx,t,ini⟩
  suffices sub : U ⊆ A from
    ⟨g,continuousOn_of_forall_continuousAt (fun _ hw => (ga _ (sub hw)).1),
      m.index_unique hd (ga _ xa).2 ini,fun _ hw => (ga _ (sub hw)).2.1⟩
  intro y hy
  by_contra hny
  obtain ⟨z,hz,out,arc⟩ := boundary_arc pc oa hx hy xa hny
  have bad : ∀ s, ¬ indexed m d n z s := fun s e => out ((iffA z).mpr ⟨hz,s,e⟩)
  obtain ⟨D',V,k,nv,dis,late⟩ := h z d hd _ D.closed_plate D.escape
  let j := k.restrict (interior_subset : interior V ⊆ V)
  obtain ⟨B,sub,pre,cl⟩ := arc (interior V) (interior_mem_nhds.mpr nv)
  have sep : ∀ w s, f.T s w ∈ D.point '' innerDisk →
      ∀ u ∈ record j w, d*u ≠ d*s := by
    intro w s hs u hu eq
    have same := mul_left_cancel₀ (dir_ne hd) eq
    subst u
    exact Set.disjoint_left.mp dis (image_mono inner_plate (j.in_disk hu))
      (image_mono inner_plate hs)
  have ca : ∀ w ∈ U, ContinuousAt (fun w => d*m.a w) w :=
    fun _ hw => continuousAt_const.mul (m.ca.continuousAt (op.mem_nhds hw))
  apply j.no_escape isOpen_interior (mem_interior_iff_mem_nhds.mpr nv) hd late
    (sub.trans inter_subset_right) pre cl (b := fun w => d*g w)
    (ca z hz) (sep z _ (m.ha _ hz))
  · intro w hw
    have ha := (sub hw).1
    have hu := ((iffA w).mp ha).1
    exact ⟨ca w hu,continuousAt_const.mul (ga w ha).1,sep _ _ (m.ha _ hu),
      sep _ _ (m.in_disk (ga w ha).2.1)⟩
  · intro r
    filter_upwards [m.escape_index op hz hd bad r] with w esc hw
    exact esc _ (ga w (sub hw).1).2

section
variable {D : Disc f} {U : Set X} {m : Marks D U}

def branch (m : Marks D U) (g : X → ℝ) : Prop :=
  ContinuousOn g U ∧ ∀ w ∈ U, g w ∈ record m w

theorem stable.get (st : stable m) {z : X} (hz : z ∈ U) {t : ℝ} (ht : t ∈ record m z) :
    ∃ g, branch m g ∧ g z = t := by
  obtain ⟨g,c,e,h⟩ := st _ hz _ ht
  exact ⟨g,⟨c,h⟩,e⟩

theorem hit_iff {z : X} {t l r : ℝ} :
    t ∈ hits D z l r ↔ f.T t z ∈ D.point '' innerDisk ∧ posHit D z t ∈ Ioo l r := by
  constructor
  · rintro ⟨q,hq,e,h⟩
    refine ⟨⟨q,hq,e.symm⟩,?_⟩
    unfold posHit
    rw [e,D.retr _ (plate_large (inner_plate hq))]
    exact h
  · rintro ⟨⟨q,hq,e⟩,h⟩
    unfold posHit at h
    rw [← e,D.retr _ (plate_large (inner_plate hq))] at h
    exact ⟨q,hq,e.symm,h⟩

theorem Disc.same_time (D : Disc f) {z : X} {s t : ℝ}
    (hs : f.T s z ∈ D.point '' innerDisk) (ht : f.T t z ∈ D.point '' innerDisk)
    (e : posHit D z s = posHit D z t) : s = t := by
  apply D.time_eq hs ht
  by_contra! far
  obtain ⟨q,hq,h⟩ := hs
  have ne := Disc.ne_x (inner_plate hq) h.symm ht far
  apply ne
  rw [← e]
  unfold posHit
  rw [← h,D.retr _ (plate_large (inner_plate hq))]

variable {a b : X → ℝ}

theorem branch.same (ha : branch m a) (hb : branch m b) (pc : IsPreconnected U)
    {x y : X} (hx : x ∈ U) (hy : y ∈ U) (h : a x = b x) : a y = b y := by
  apply m.separated _ _ (ha.2 _ hy) _ (hb.2 _ hy)
  by_contra! hn
  have pos := D.pos
  obtain ⟨z,hz,eq⟩ := pc.intermediate_value hx hy (ha.1.sub hb.1).abs
    (show D.width/2 ∈ Icc |a x-b x| |a y-b y| from
      ⟨by rw [h,sub_self,abs_zero]; linarith,by linarith⟩)
  change |a z-b z| = D.width/2 at eq
  have e := m.separated _ _ (ha.2 _ hz) _ (hb.2 _ hz) (by linarith)
  rw [e,sub_self,abs_zero] at eq
  linarith

theorem branch.time_lt (ha : branch m a) (hb : branch m b) (pc : IsPreconnected U)
    {x y : X} (hx : x ∈ U) (hy : y ∈ U) (h : a x < b x) : a y < b y := by
  by_contra! hn
  obtain ⟨z,hz,e⟩ := pc.intermediate_value₂ hx hy ha.1 hb.1 h.le hn
  exact h.ne (ha.same hb pc hz hx e)

theorem branch.dir_lt (ha : branch m a) (hb : branch m b) (pc : IsPreconnected U)
    {x y : X} (hx : x ∈ U) (hy : y ∈ U) {d : ℝ} (hd : d = 1 ∨ d = -1)
    (h : d*a x < d*b x) : d*a y < d*b y := by
  rcases hd with rfl|rfl
  · simpa using ha.time_lt hb pc hx hy (by simpa using h)
  · linarith [hb.time_lt ha pc hx hy (by linarith)]

def xpos (D : Disc f) (a : X → ℝ) (z : X) := posHit D z (a z)

theorem branch.pos (ha : branch m a) : ContinuousOn (xpos D a) U :=
  pos_cont ha.1 fun _ hw => m.in_disk (ha.2 _ hw)

theorem branch.x_lt (ha : branch m a) (hb : branch m b) (pc : IsPreconnected U)
    {x y : X} (hx : x ∈ U) (hy : y ∈ U) (h : xpos D a x < xpos D b x) :
    xpos D a y < xpos D b y := by
  by_contra! hn
  obtain ⟨z,hz,e⟩ := pc.intermediate_value₂ hx hy ha.pos hb.pos h.le hn
  have eq := D.same_time (m.in_disk (ha.2 _ hz)) (m.in_disk (hb.2 _ hz)) e
  exact h.ne (congrArg (posHit D x) (ha.same hb pc hz hx eq))

theorem branch.between (ha : branch m a) (hb : branch m b)
    {z : X} (hz : z ∈ U) {t : ℝ} (ht : t ∈ hits D z (xpos D a z) (xpos D b z)) :
    t ∈ record m z := by
  obtain ⟨h,l,r⟩ := hit_iff.mp ht
  exact hit_iff.mpr ⟨h,lt_trans (hit_iff.mp (ha.2 _ hz)).2.1 l,
    lt_trans r (hit_iff.mp (hb.2 _ hz)).2.2⟩

theorem branch.late (ha : branch m a) (hb : branch m b) (pc : IsPreconnected U)
    (st : stable m) {x y : X} (hx : x ∈ U) (hy : y ∈ U) {d : ℝ} (hd : d = 1 ∨ d = -1)
    (late : ∀ r, ∃ t ∈ hits D x (xpos D a x) (xpos D b x), r < d*t) :
    ∀ r, ∃ t ∈ hits D y (xpos D a y) (xpos D b y), r < d*t := by
  intro r
  by_contra! bad
  obtain ⟨s,hs,_⟩ := late 0
  obtain ⟨k,hk,ek⟩ := st.get hx (ha.between hb hx hs)
  have aux : ∀ g, branch m g → g x ∈ hits D x (xpos D a x) (xpos D b x) →
      g y ∈ hits D y (xpos D a y) (xpos D b y) := by
    intro g hg ht
    exact hit_iff.mpr ⟨m.in_disk (hg.2 _ hy),ha.x_lt hg pc hx hy (hit_iff.mp ht).2.1,
      hg.x_lt hb pc hx hy (hit_iff.mp ht).2.2⟩
  let S := {t ∈ hits D y (xpos D a y) (xpos D b y) | d*k y ≤ d*t}
  have fs : S.Finite := (m.finite y (min (d*k y) (-r)) (max r (-(d*k y)))).subset
    (fun _ h => ⟨ha.between hb hy h.1,cut_bound hd h.2 (bad _ h.1)⟩)
  obtain ⟨u,hu,high⟩ := Set.exists_max_image S (fun t => d*t) fs
    ⟨k y,aux k hk (by rw [ek]; exact hs),le_rfl⟩
  obtain ⟨g,hg,eg⟩ := st.get hy (ha.between hb hy hu.1)
  obtain ⟨v,hv,hgt⟩ := late (d*g x)
  obtain ⟨j,hj,ej⟩ := st.get hx (ha.between hb hx hv)
  have lt : d*u < d*j y := by
    rw [← eg]
    exact hg.dir_lt hj pc hx hy hd (by rw [ej]; exact hgt)
  exact lt.not_ge (high (j y) ⟨aux j hj (by rw [ej]; exact hv),hu.2.trans lt.le⟩)

end

def frequentTimes (A : Set ℝ) : Prop :=
  ∃ B : ℝ, ∀ s : ℝ, ∃ t ∈ A, |s-t| ≤ B

def fewBetween (R A : Set ℝ) (n : ℕ) : Prop :=
  ∀ S ⊆ R, (∀ s ∈ S, ∀ t ∈ S, ∀ u ∈ A, s < u → u < t → False) → S.ncard ≤ n

section
variable {D : Disc f} {U : Set X} {m : Marks D U}

theorem stable.transfer (st : stable m) (pc : IsPreconnected U) {x : X} (hx : x ∈ U)
    {A : Set ℝ} (fa : frequentTimes A) :
    ∃ n : ℕ, ∀ y ∈ U, ∀ B : Set ℝ, (∀ a b, branch m a → branch m b →
      ∀ u ∈ A, a x < u → u < b x → ∃ v ∈ B, a y < v ∧ v < b y) →
      fewBetween (record m y) B n := by
  obtain ⟨L,hl⟩ := fa
  obtain ⟨C,_,fc,cover⟩ := (isCompact_Icc (a := -(2*L)) (b := 2*L)).finite_cover_balls
    (half_pos D.pos)
  refine ⟨C.ncard,?_⟩
  intro y hy B tr S sub no
  rcases S.eq_empty_or_nonempty with h|⟨o,ho⟩
  · simp [h]
  choose! g hg eg using fun t (ht : t ∈ S) => st.get hy (sub ht)
  have short : ∀ s ∈ S, ∀ t ∈ S, g t x - g s x ≤ 2*L := by
    intro s hs t ht
    by_contra! big
    obtain ⟨u,hu,near⟩ := hl ((g t x + g s x)/2)
    obtain ⟨l,r⟩ := abs_le.mp near
    obtain ⟨v,hv,sv,vt⟩ := tr _ _ (hg _ hs) (hg _ ht) _ hu (by linarith) (by linarith)
    rw [eg _ hs] at sv
    rw [eg _ ht] at vt
    exact no _ hs _ ht _ hv sv vt
  have aux : ∀ t ∈ S, ∃ c ∈ C, |g t x - g o x - c| < D.width/2 := by
    intro t ht
    obtain ⟨c,hc,h⟩ := mem_iUnion₂.mp (cover (show g t x - g o x ∈ Icc (-(2*L)) (2*L)
      from ⟨by linarith [short t ht o ho],short o ho t ht⟩))
    exact ⟨c,hc,by simpa only [Metric.mem_ball,Real.dist_eq] using h⟩
  choose! c hc dist using aux
  apply Set.ncard_le_ncard_of_injOn c hc _ fc
  intro s hs t ht eq
  have es := abs_lt.mp (dist _ hs)
  have et := abs_lt.mp (dist _ ht)
  rw [eq] at es
  have same := m.separated x _ ((hg _ hs).2 x hx) _ ((hg _ ht).2 x hx)
    (by rw [abs_lt]; constructor <;> linarith)
  exact (eg _ hs).symm.trans (((hg _ hs).same (hg _ ht) pc hx hy same).trans (eg _ ht))

theorem stable.strip_bound (st : stable m) (pc : IsPreconnected U) {x y : X}
    (hx : x ∈ U) (hy : y ∈ U) {a b : X → ℝ} (ha : branch m a) (hb : branch m b)
    (freq : frequentTimes (hits D x (xpos D a x) (xpos D b x))) :
    ∃ n, fewBetween (record m y) (hits D y (xpos D a y) (xpos D b y)) n := by
  obtain ⟨n,h⟩ := st.transfer pc hx freq
  refine ⟨n,h _ hy _ ?_⟩
  intro g k hg hk u hu l r
  obtain ⟨j,hj,ej⟩ := st.get hx (ha.between hb hx hu)
  subst u
  exact ⟨j y,hit_iff.mpr ⟨m.in_disk (hj.2 _ hy),ha.x_lt hj pc hx hy (hit_iff.mp hu).2.1,
    hj.x_lt hb pc hx hy (hit_iff.mp hu).2.2⟩,
    hg.time_lt hj pc hx hy l,hj.time_lt hk pc hx hy r⟩

theorem Disc.hits_open (D : Disc f) (l r B : ℝ) :
    IsOpen {x | ∃ t ∈ hits D x l r, |t| < B} := by
  apply isOpen_iff_mem_nhds.mpr
  rintro z ⟨t,⟨q,hq,eq,h⟩,ht⟩
  obtain ⟨a,ea,ha⟩ := Disc.follow eq (strip_open l r) (strip_large l r) ⟨hq,h⟩
  have ca := ha.self_of_nhds.1
  filter_upwards [ha,ca.abs.eventually_lt continuousAt_const
    (show |a z| < B by rw [ea]; exact ht)] with w hw near
  obtain ⟨_,u,hu,e⟩ := hw
  exact ⟨a w,⟨u,hu.1,e,hu.2⟩,near⟩

theorem Disc.frequent {z : X} {M : Set X} (hm : minimalSet f M)
    (hp : ends f z 1 = M) (hn : ends f z (-1) = M)
    {l r : ℝ} {q : P} (hq : q ∈ strip l r) (mq : D.point q ∈ M) :
    frequentTimes (hits D z l r) := by
  let A := fun B : ℝ => {x | ∃ t ∈ hits D x l r, |t| < B}
  have oa : ∀ B, IsOpen (A B) := D.hits_open l r
  have am : Monotone A := by
    rintro a b le x ⟨t,ht,lt⟩
    exact ⟨t,ht,lt.trans_le le⟩
  have aux : ∀ x, D.point q ∈ ends f x 1 → x ∈ ⋃ B, A B := by
    intro x hx
    obtain ⟨t,_,u,hu,e⟩ := Disc.late (Or.inl rfl) hx (strip_open l r) (strip_large l r) hq 0
    exact mem_iUnion.mpr ⟨|t|+1,t,⟨u,hu.1,e,hu.2⟩,by linarith⟩
  have cover : M ⊆ ⋃ B, A B := by
    intro x hx
    apply aux
    rw [minimal_recurrence hm hx (Or.inl rfl)]
    exact mq
  obtain ⟨B,b⟩ := hm.1.2.1.isCompact.elim_directed_cover A oa cover am.directed_le
  obtain ⟨i,hi⟩ := tails_inside (oa _) (hp.symm ▸ b : ends f z 1 ⊆ A B)
  obtain ⟨j,hj⟩ := tails_inside (oa _) (hn.symm ▸ b : ends f z (-1) ⊆ A B)
  have ct : Continuous (fun s => f.T s z) := f.cont.comp (continuous_id'.prodMk continuous_const)
  have cm := isCompact_Icc.image (s := Icc (-j) i) ct
  have cov : (fun s => f.T s z) '' Icc (-j) i ⊆ ⋃ B, A B := by
    rintro _ ⟨s,_,rfl⟩
    apply aux
    rw [ends_shift,hp]
    exact mq
  obtain ⟨C,c⟩ := cm.elim_directed_cover A oa cov am.directed_le
  refine ⟨max B C,?_⟩
  intro s
  have mem : f.T s z ∈ A (max B C) := by
    rcases le_total i s with h|h
    · exact am (le_max_left _ _) (hi (subset_closure ⟨s,show i ≤ 1*s by linarith,rfl⟩))
    rcases le_total s (-j) with k|k
    · exact am (le_max_left _ _) (hj (subset_closure ⟨s,show j ≤ -1*s by linarith,rfl⟩))
    exact am (le_max_right _ _) (c ⟨s,⟨k,h⟩,rfl⟩)
  obtain ⟨t,⟨u,hu,e,h⟩,lt⟩ := mem
  exact ⟨t+s,⟨u,hu,(f.add _ _ _).trans e,h⟩,by rw [show s-(t+s) = -t by ring,abs_neg]; exact lt.le⟩

end

section
variable {D : Disc f} {M : Set X}

theorem Disc.long_block (hm : minimalSet f M) (p : D.point 0 ∈ M)
    {l r : ℝ} (hl : l < 0) (hr : 0 < r) (n : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ w in 𝓝 (D.point 0),
      n ≤ (hits D w l r ∩ Icc 0 B).ncard := by
  induction n with
  | zero => exact ⟨0,le_rfl,Eventually.of_forall fun _ => Nat.zero_le _⟩
  | succ n ih =>
    obtain ⟨b,pos,ev⟩ := ih
    have rec0 : D.point 0 ∈ ends f (D.point 0) 1 := by
      rw [minimal_recurrence hm p (Or.inl rfl)]
      exact p
    have h0 : (0:P) ∈ strip l r := ⟨Metric.mem_ball_self one_pos,hl,hr⟩
    obtain ⟨t,lt,q,hq,e⟩ := Disc.late (Or.inl rfl) rec0 (strip_open l r) (strip_large l r) h0 b
    rw [one_mul] at lt
    obtain ⟨a,ea,ha⟩ := Disc.follow e (strip_open l r) (strip_large l r) hq
    have ca := ha.self_of_nhds.1
    refine ⟨t+1,by linarith,?_⟩
    filter_upwards [ev,ha,ca.eventually_mem (show Ioo b (t+1) ∈ 𝓝 (a (D.point 0)) by
      rw [ea]; exact Ioo_mem_nhds lt (by linarith))] with w hw h ht
    obtain ⟨_,v,hv,hv'⟩ := h
    have sub : hits D w l r ∩ Icc 0 b ⊂ hits D w l r ∩ Icc 0 (t+1) := by
      refine ⟨fun _ h => ⟨h.1,h.2.1,h.2.2.trans (by linarith)⟩,?_⟩
      intro h
      exact ht.1.not_ge (h (show a w ∈ hits D w l r ∩ Icc 0 (t+1) from
        ⟨⟨v,hv.1,hv',hv.2⟩,pos.trans ht.1.le,ht.2.le⟩)).2.2
    exact lt_of_le_of_lt hw (Set.ncard_lt_ncard sub (spaced_finite D.pos
      (fun _ hs _ hu => D.time_eq (hit_iff.mp hs).1 (hit_iff.mp hu).1) _ _))

def slab (l r : ℝ) := plate ∩ Prod.fst ⁻¹' Icc l r

theorem Disc.no_gap (hm : minimalSet f M) (p : D.point 0 ∈ M)
    {z : X} (cl : D.point 0 ∈ closure (orbit f z)) {l r : ℝ} (hl : l < 0) (hr : 0 < r)
    {a b : ℝ} {n : ℕ} (bound : fewBetween (hits D z l r) (hits D z a b) n) :
    ∃ q ∈ slab a b, D.point q ∈ M := by
  by_contra! miss
  obtain ⟨B,_,ev⟩ := Disc.long_block hm p hl hr (n+1)
  have ks : IsCompact (slab a b) :=
    (show IsCompact plate from isCompact_closedBall _ _).inter_right
      (isClosed_Icc.preimage continuous_fst)
  have cs := (ks.image_of_continuousOn (D.cont.mono
    (inter_subset_left.trans plate_large))).isClosed
  have avoid : ∀ᶠ w in 𝓝 (D.point 0), ∀ t ∈ Icc 0 B, f.T t w ∉ D.point '' slab a b := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro t _
    have ct : Continuous (fun u : X × ℝ => f.T u.2 u.1) :=
      f.cont.comp (continuous_snd.prodMk continuous_fst)
    apply ct.continuousAt.eventually_mem (cs.isOpen_compl.mem_nhds _)
    rintro ⟨q,hq,e⟩
    exact miss q hq (hm.1.2.2 _ p ⟨t,e.symm⟩)
  obtain ⟨_,⟨many,absent⟩,s,rfl⟩ := mem_closure_iff_nhds.mp cl _ (ev.and avoid)
  let S := hits D (f.T s z) l r ∩ Icc 0 B
  let g := fun t : ℝ => t+s
  have sub : g '' S ⊆ hits D z l r := by
    rintro _ ⟨t,⟨⟨q,hq,h,h'⟩,_⟩,rfl⟩
    exact ⟨q,hq,(f.add _ _ _).trans h,h'⟩
  have small : (g '' S).ncard ≤ n := by
    apply bound _ sub
    rintro _ ⟨u,hu,rfl⟩ _ ⟨v,hv,rfl⟩ t ⟨q,hq,e,h1,h2⟩ lo hi
    change u+s < t at lo
    change t < v+s at hi
    apply absent (t-s) ⟨by linarith [hu.2.1],by linarith [hv.2.2]⟩
    exact ⟨q,⟨inner_plate hq,h1.le,h2.le⟩,by rw [← f.add,sub_add_cancel,e]⟩
  have inj : Function.Injective g := fun _ _ e => add_right_cancel e
  rw [Set.ncard_image_of_injective S inj] at small
  exact Nat.not_succ_le_self _ (many.trans small)

theorem sort_three {S : Set ℝ} {g : ℝ → ℝ} {a b c : ℝ}
    (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (ab : g a ≠ g b) (bc : g b ≠ g c)
    (ac : g a ≠ g c) : ∃ i ∈ S, ∃ j ∈ S, ∃ k ∈ S, g i < g j ∧ g j < g k := by
  rcases lt_or_gt_of_ne ab with h|h <;> rcases lt_or_gt_of_ne bc with l|l
  · exact ⟨a,ha,b,hb,c,hc,h,l⟩
  · rcases lt_or_gt_of_ne ac with r|r
    · exact ⟨a,ha,c,hc,b,hb,r,l⟩
    · exact ⟨c,hc,a,ha,b,hb,r,h⟩
  · rcases lt_or_gt_of_ne ac with r|r
    · exact ⟨b,hb,a,ha,c,hc,h,r⟩
    · exact ⟨b,hb,c,hc,a,ha,l,r⟩
  · exact ⟨c,hc,b,hb,a,ha,l,h⟩

theorem Disc.three {z : X} {d : ℝ} (hd : d = 1 ∨ d = -1)
    {q : P} (hq : D.point q ∈ ends f z d) {l r : ℝ} (sq : q ∈ strip l r) :
    ∃ i ∈ hits D z l r, ∃ j ∈ hits D z l r, ∃ k ∈ hits D z l r,
      posHit D z i < posHit D z j ∧ posHit D z j < posHit D z k := by
  have ex : ∀ b : ℝ, ∃ t ∈ hits D z l r, b < d*t := by
    intro b
    obtain ⟨t,h,u,hu,e⟩ := Disc.late hd hq (strip_open l r) (strip_large l r) sq b
    exact ⟨t,⟨u,hu.1,e,hu.2⟩,h⟩
  obtain ⟨a,ha,_⟩ := ex 0
  obtain ⟨b,hb,ab⟩ := ex (d*a)
  obtain ⟨c,hc,bc⟩ := ex (d*b)
  have ne : ∀ x ∈ hits D z l r, ∀ y ∈ hits D z l r, d*x < d*y →
      posHit D z x ≠ posHit D z y :=
    fun _ hx _ hy lt e => lt.ne (congrArg (d * ·)
      (D.same_time (hit_iff.mp hx).1 (hit_iff.mp hy).1 e))
  exact sort_three ha hb hc (ne _ ha _ hb ab) (ne _ hb _ hc bc) (ne _ ha _ hc (ab.trans bc))

end

section
variable {D : Disc f} {U : Set X} {m : Marks D U} {M : Set X}

theorem stable.projects (st : stable m) (pc : IsPreconnected U)
    (hm : minimalSet f M) (p : D.point 0 ∈ M) (pu : D.point 0 ∈ U)
    {z : X} (hz : z ∈ U) (cl : M ⊆ closure (orbit f z))
    (l : xpos D m.a z < 0) (r : 0 < xpos D m.b z)
    {d : ℝ} (hd : d = 1 ∨ d = -1) {q : P} (hq : D.point q ∈ ends f z d)
    (sq : q ∈ strip (xpos D m.a z) (xpos D m.b z)) :
    ∃ u ∈ plate, D.point u ∈ M ∧ u.1 = q.1 := by
  let K := plate ∩ D.point ⁻¹' M
  have kp : IsCompact plate := isCompact_closedBall _ _
  have kk : IsCompact K := kp.of_isClosed_subset
    ((D.cont.mono plate_large).preimage_isClosed_of_isClosed kp.isClosed hm.1.2.1)
    inter_subset_left
  by_contra! bad
  have miss : q.1 ∉ Prod.fst '' K := by
    rintro ⟨u,⟨hu,mu⟩,e⟩
    exact bad u hu mu e
  obtain ⟨a,b,qab,sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (inter_mem (isOpen_Ioo.mem_nhds sq.2) ((kk.image continuous_fst).isClosed.isOpen_compl.mem_nhds miss))
  obtain ⟨i,hi,j,hj,k,hk,ij,jk⟩ := Disc.three hd hq (show q ∈ strip a b from ⟨sq.1,qab⟩)
  have inside : hits D z a b ⊆ record m z :=
    fun _ h => hit_iff.mpr ⟨(hit_iff.mp h).1,(sub (hit_iff.mp h).2).1⟩
  obtain ⟨g,hg,eg⟩ := st.get hz (inside hi)
  obtain ⟨u,hu,eu⟩ := st.get hz (inside hj)
  obtain ⟨v,hv,ev⟩ := st.get hz (inside hk)
  subst i j k
  let x := D.point 0
  obtain ⟨w,hw,e⟩ := m.in_disk (hu.2 _ pu)
  have xw : xpos D u x = w.1 := by
    unfold xpos posHit x
    rw [← e,D.retr _ (plate_large (inner_plate hw))]
  have sw : w ∈ strip (xpos D g x) (xpos D v x) := by
    refine ⟨hw,?_⟩
    change xpos D g x < w.1 ∧ w.1 < xpos D v x
    rw [← xw]
    exact ⟨hg.x_lt hu pc hz pu ij,hu.x_lt hv pc hz pu jk⟩
  have wm : D.point w ∈ M := hm.1.2.2 _ p ⟨_,e.symm⟩
  have freq := Disc.frequent hm (minimal_recurrence hm p (Or.inl rfl))
    (minimal_recurrence hm p (Or.inr rfl)) sw wm
  obtain ⟨n,bound⟩ := st.strip_bound pc pu hz hg hv freq
  obtain ⟨y,hy,my⟩ := Disc.no_gap hm p (cl p) l r bound
  have inab : y.1 ∈ Ioo a b :=
    ⟨lt_of_lt_of_le (hit_iff.mp hi).2.1 hy.2.1,lt_of_le_of_lt hy.2.2 (hit_iff.mp hk).2.2⟩
  exact (sub inab).2 ⟨y,⟨hy.1,my⟩,rfl⟩

theorem stable.local_minimal (st : stable m) (pc : IsPreconnected U)
    (hm : minimalSet f M) (hd : good D M) (pu : D.point 0 ∈ U)
    {z : X} (hz : z ∈ U) (cl : M ⊆ closure (orbit f z))
    (l : xpos D m.a z < 0) (r : 0 < xpos D m.b z)
    {d : ℝ} (dir : d = 1 ∨ d = -1) {q : P} (hq : D.point q ∈ ends f z d)
    (sq : q ∈ strip (xpos D m.a z) (xpos D m.b z)) : D.point q ∈ M := by
  obtain ⟨u,hu,mu,e⟩ := st.projects pc hm hd.1.1 pu hz cl l r dir hq sq
  by_cases eq : q = u
  · exact eq.symm ▸ mu
  obtain ⟨A,ha,B,hb,dis⟩ := hd.2 u hu mu q (inner_plate sq.1) e eq
  obtain ⟨_,hp,t,rfl⟩ := mem_closure_iff_nhds.mp (cl mu) A ha
  obtain ⟨_,hw,s,rfl⟩ := mem_closure_iff_nhds.mp (ends_subset_orbitClosure _ _ hq) B hb
  exact (Set.disjoint_left.mp (dis _ hp) ⟨s-t,by
    change f.T (s-t) (f.T t z) = f.T s z
    rw [← f.add,sub_add_cancel]⟩ hw).elim

end

section
variable {D : Disc f} {U : Set X} {m : Marks D U} {M : Set X}

theorem Disc.inside_hit {d : ℝ} (dir : d = 1 ∨ d = -1) {z : X}
    {l r : ℝ} (ex : ∃ q ∈ strip l r, D.point q ∈ ends f z d) :
    ∃ t ∈ hits D z l r, 0 < d*t := by
  obtain ⟨q,hq,e⟩ := ex
  obtain ⟨t,ht,u,hu,eq⟩ := Disc.late dir e (strip_open l r) (strip_large l r) hq 0
  exact ⟨t,⟨u,hu.1,eq,hu.2⟩,ht⟩

theorem stable.spare (st : stable m) {z : X} (hz : z ∈ U)
    (l : xpos D m.a z < 0) (r : 0 < xpos D m.b z)
    (h : bilateral D M) {d : ℝ} (dir : d = 1 ∨ d = -1) (sub : M ⊆ ends f z d) :
    ∃ a b, branch m a ∧ branch m b ∧ xpos D a z < 0 ∧ 0 < xpos D b z := by
  obtain ⟨⟨u,hu,mu⟩,⟨v,hv,mv⟩⟩ := h.between (lt_min (neg_pos.mpr l) r)
  obtain ⟨s,hs,_⟩ := Disc.inside_hit (D := D) (z := z) (l := xpos D m.a z) (r := 0)
    dir ⟨u,⟨hu.1,by linarith [hu.2.1,min_le_left (-(xpos D m.a z)) (xpos D m.b z)],
      hu.2.2⟩,sub mu⟩
  obtain ⟨t,ht,_⟩ := Disc.inside_hit (D := D) (z := z) (l := 0) (r := xpos D m.b z)
    dir ⟨v,⟨hv.1,hv.2.1,hv.2.2.trans_le (min_le_right _ _)⟩,sub mv⟩
  obtain ⟨hs1,hs2,hs3⟩ := hit_iff.mp hs
  obtain ⟨ht1,ht2,ht3⟩ := hit_iff.mp ht
  obtain ⟨a,ha,ea⟩ := st.get hz (hit_iff.mpr ⟨hs1,hs2,hs3.trans r⟩)
  obtain ⟨b,hb,eb⟩ := st.get hz (hit_iff.mpr ⟨ht1,l.trans ht2,ht3⟩)
  subst s t
  exact ⟨a,b,ha,hb,hs3,ht2⟩

def narrow (m : Marks D U) :=
  ∀ w ∈ U, ∀ t ∈ record m w, f.T t w ∈ D.point '' Metric.closedBall (0:P) (1/2)

theorem stable.end_hit (st : stable m) (hnar : narrow m) (pc : IsPreconnected U)
    {z w : X} (hz : z ∈ U) (hw : w ∈ U) (l : xpos D m.a z < 0) (r : 0 < xpos D m.b z)
    (h : bilateral D M) {d : ℝ} (dir : d = 1 ∨ d = -1) (sub : M ⊆ ends f z d) :
    ∃ q ∈ strip (xpos D m.a w) (xpos D m.b w), D.point q ∈ ends f w d := by
  obtain ⟨a,b,ha,hb,la,rb⟩ := st.spare hz l r h dir sub
  have late : ∀ c, ∃ t ∈ hits D w (xpos D a w) (xpos D b w), c < d*t := by
    apply ha.late hb pc st hz hw dir
    intro c
    obtain ⟨t,lt,q,hq,e⟩ := Disc.late dir (sub h.1) (strip_open _ _) (strip_large _ _)
      (show (0:P) ∈ strip (xpos D a z) (xpos D b z) from
        ⟨Metric.mem_ball_self one_pos,la,rb⟩) c
    exact ⟨t,⟨q,hq.1,e,hq.2⟩,lt⟩
  let S := Metric.closedBall (0:P) (1/2) ∩ Prod.fst ⁻¹' Icc (xpos D a w) (xpos D b w)
  have isub : S ⊆ innerDisk := inter_subset_left.trans (Metric.closedBall_subset_ball (by norm_num))
  have ks : IsCompact S :=
    (isCompact_closedBall _ _).inter_right
      (isClosed_Icc.preimage continuous_fst)
  have cl := (ks.image_of_continuousOn
    (D.cont.mono (isub.trans (inner_plate.trans plate_large)))).isClosed
  have ex : (ends f w d ∩ D.point '' S).Nonempty := by
    by_contra hn
    obtain ⟨c,hc⟩ := tails_inside cl.isOpen_compl
      (show ends f w d ⊆ (D.point '' S)ᶜ from fun x hx ht => hn ⟨x,hx,ht⟩)
    obtain ⟨t,ht,lt⟩ := late c
    obtain ⟨q,hq,eq⟩ := hnar w hw t (ha.between hb hw ht)
    have li := (hit_iff.mp ht).2
    have qi : q ∈ innerDisk := Metric.closedBall_subset_ball (by norm_num : (1:ℝ)/2 < 1) hq
    unfold posHit at li
    rw [← eq,D.retr _ (plate_large (inner_plate qi))] at li
    exact hc (subset_closure ⟨t,lt.le,rfl⟩) ⟨q,⟨hq,li.1.le,li.2.le⟩,eq⟩
  obtain ⟨_,e,q,hq,rfl⟩ := ex
  have ll := lt_of_lt_of_le (hit_iff.mp (ha.2 _ hw)).2.1 hq.2.1
  have rr := lt_of_le_of_lt hq.2.2 (hit_iff.mp (hb.2 _ hw)).2.2
  exact ⟨q,⟨isub hq,ll,rr⟩,e⟩

end

section
variable {D : Disc f} {U : Set X} {m : Marks D U} {M : Set X}

theorem Disc.around (h : good D M) {z : X} (sub : M ⊆ ends f z 1)
    {W : Set P} (wo : IsOpen W) (w0 : 0 ∈ W) :
    ∃ (V : Set X) (k : Marks D V), V ∈ 𝓝 z ∧ IsOpen V ∧ IsPathConnected V ∧
      narrow k ∧ ∀ w ∈ V, xpos D k.a w < 0 ∧ 0 < xpos D k.b w ∧
      D.coord (f.T (k.a w) w) ∈ W ∧ D.coord (f.T (k.b w) w) ∈ W := by
  let S := W ∩ Metric.ball (0:P) (1/2)
  have si : S ⊆ innerDisk :=
    inter_subset_right.trans (Metric.ball_subset_ball (by norm_num : (1:ℝ)/2 ≤ 1))
  obtain ⟨A,j,na,bd⟩ := Disc.tight_marks h (Or.inl rfl) sub (wo.inter Metric.isOpen_ball)
    ⟨w0,Metric.mem_ball_self (by norm_num)⟩ si
  obtain ⟨V,nv,ov,pv,sv⟩ := path_patch na
  refine ⟨V,j.restrict sv,nv,ov,pv,?_,?_⟩
  · rintro w hw t ⟨q,hq,e,l,r⟩
    have qs := (bd w (sv hw)).2.2 _ (inner_plate hq) ⟨_,e⟩ l.le r.le
    exact ⟨q,Metric.ball_subset_closedBall qs.2,e.symm⟩
  intro w hw
  obtain ⟨l,r,b⟩ := bd w (sv hw)
  have aux : ∀ t, f.T t w ∈ D.point '' innerDisk →
      posHit D w (j.a w) ≤ posHit D w t → posHit D w t ≤ posHit D w (j.b w) →
      D.coord (f.T t w) ∈ W := by
    rintro t ⟨q,hq,e⟩ hl hr
    unfold posHit at hl hr
    have eq : D.coord (f.T t w) = q := by rw [← e,D.retr _ (plate_large (inner_plate hq))]
    rw [eq] at hl hr ⊢
    exact (b q (inner_plate hq) ⟨t,e.symm⟩ hl hr).1
  exact ⟨l,r,aux _ (j.ha _ (sv hw)) le_rfl (j.lt _ (sv hw)).le,
    aux _ (j.hb _ (sv hw)) (j.lt _ (sv hw)).le le_rfl⟩

theorem Disc.fill_end (hm : minimalSet f M) (p : D.point 0 ∈ M)
    {z : X} {d : ℝ} (dir : d = 1 ∨ d = -1) {l r : ℝ}
    (hl : l < 0) (hr : 0 < r)
    (loc : ∀ q ∈ strip l r, D.point q ∈ ends f z d → D.point q ∈ M)
    (someHit : ∃ q ∈ strip l r, D.point q ∈ ends f z d) :
    ends f z d = M := by
  let A := {x | ∃ t ∈ hits D x l r, |t| < |t| + 1}
  have oa : IsOpen A := by
    have e : A = ⋃ B, {x | ∃ t ∈ hits D x l r, |t| < B} := by
      ext x
      constructor
      · rintro ⟨t,ht,h⟩
        exact mem_iUnion.mpr ⟨_,t,ht,h⟩
      · intro h
        obtain ⟨b,t,ht,_⟩ := mem_iUnion.mp h
        exact ⟨t,ht,by linarith⟩
    rw [e]
    exact isOpen_iUnion (D.hits_open l r)
  have ma : M ⊆ A := by
    intro x hx
    have pe : D.point 0 ∈ ends f x 1 := by
      rw [minimal_recurrence hm hx (Or.inl rfl)]
      exact p
    obtain ⟨t,ht,_⟩ := Disc.inside_hit (D := D) (l := l) (r := r) (Or.inl rfl)
      ⟨0,⟨Metric.mem_ball_self one_pos,hl,hr⟩,pe⟩
    exact ⟨t,ht,by linarith⟩
  have inv := ends_invariant f z dir
  have sub : ends f z d ∩ A ⊆ M := by
    rintro x ⟨hx,t,⟨q,hq,e,h⟩,_⟩
    have mq := loc q ⟨hq,h⟩ (inv.2.2 _ hx ⟨t,e⟩)
    exact hm.1.2.2 _ mq ⟨-t,by
      change f.T (-t) (D.point q) = x
      rw [← e,← f.add,neg_add_cancel,f.zero]⟩
  obtain ⟨q,hq,eq⟩ := someHit
  have ea : ends f z d ⊆ A := by
    by_contra bad
    obtain ⟨x,hx,ha⟩ := Set.not_subset.mp bad
    have cov : ends f z d ⊆ A ∪ Mᶜ := by
      intro y _
      by_cases h : y ∈ M
      · exact Or.inl (ma h)
      · exact Or.inr h
    obtain ⟨y,hy,ay,ny⟩ := ends_connected f z dir A Mᶜ oa hm.1.2.1.isOpen_compl cov
      ⟨_,eq,ma (loc _ hq eq)⟩ ⟨x,hx,fun h => ha (ma h)⟩
    exact ny (sub ⟨hy,ay⟩)
  have sm : ends f z d ⊆ M := fun _ h => sub ⟨h,ea h⟩
  exact sm.antisymm (hm.2 inv sm)

end

theorem uniqueEnds (h : rich f) (hc : continued f) : commonEnds f := by
  intro z
  obtain ⟨M,sub,hm⟩ := minimal_inside (ends_invariant f z (Or.inl rfl))
  obtain ⟨x,hx⟩ := hm.1.1
  obtain ⟨D,hd,_⟩ := h _ hm univ isOpen_univ ⟨x,mem_univ _,hx⟩
  let p := D.point 0
  have hp : p ∈ M := hd.1.1
  have ep := minimal_recurrence hm hp (Or.inl rfl)
  obtain ⟨U,m,nu,op,pc,nar,bd⟩ := Disc.around hd ep.ge isOpen_univ (mem_univ _)
  have pu := mem_of_mem_nhds nu
  obtain ⟨s,_,hw⟩ := near_late (sub hp) nu 0
  let w := f.T s z
  have mw : M ⊆ ends f w 1 := by unfold w; rw [ends_shift]; exact sub
  have cl := mw.trans (ends_subset_orbitClosure w 1)
  have st := hc D U m op pc
  have loc := fun {d : ℝ} (dir : d = 1 ∨ d = -1) (q : P)
      (hq : q ∈ strip (xpos D m.a w) (xpos D m.b w)) (e : D.point q ∈ ends f w d) =>
    st.local_minimal pc.isConnected.2 hm hd pu hw cl (bd _ hw).1 (bd _ hw).2.1 dir e hq
  have plus := Disc.fill_end hm hp (Or.inl rfl) (bd _ hw).1 (bd _ hw).2.1
    (loc (Or.inl rfl)) ⟨0,⟨Metric.mem_ball_self one_pos,(bd _ hw).1,(bd _ hw).2.1⟩,mw hp⟩
  have minus := Disc.fill_end hm hp (Or.inr rfl) (bd _ hw).1 (bd _ hw).2.1
    (loc (Or.inr rfl)) (st.end_hit nar pc.isConnected.2 pu hw (bd _ pu).1 (bd _ pu).2.1 hd.1
      (Or.inr rfl) (minimal_recurrence hm hp (Or.inr rfl)).ge)
  have shift : ∀ (t : ℝ) (u : X), ends f (f.T t u) (-1) ⊆ ends f u (-1) := by
    intro t u v hv
    apply mem_iInter.mpr
    intro b
    refine closure_mono ?_ (mem_iInter.mp hv (b+t))
    rintro _ ⟨k,hk,rfl⟩
    change b+t ≤ -1*k at hk
    exact ⟨k+t,show b ≤ -1*(k+t) by linarith,f.add k t u⟩
  have rev := shift (-s) w
  unfold w at plus minus rev
  rw [← f.add,neg_add_cancel,f.zero] at rev
  rw [ends_shift] at plus
  rw [plus]
  rw [← minus] at hm ⊢
  exact ⟨hm,rev.antisymm (shift s z)⟩

theorem window_at (hc : continued f) (he : commonEnds f) {z : X}
    {D : Disc f} (hd : good D (ends f z 1)) :
    ∃ U C, z ∈ U ∧ C ⊆ D.point '' innerDisk ∧ window f U C := by
  have hm := (he z).1
  obtain ⟨V,o,nv,_,_,_,bd⟩ := Disc.around hd Subset.rfl isOpen_univ (mem_univ _)
  obtain ⟨l,r,_⟩ := bd z (mem_of_mem_nhds nv)
  obtain ⟨a,la,ha⟩ := exists_between l
  obtain ⟨b,hb,rb⟩ := exists_between r
  obtain ⟨U,i,nu,ou,pu,ni,bi⟩ := Disc.around hd Subset.rfl (strip_open a b)
    ⟨Metric.mem_ball_self one_pos,ha,hb⟩
  have hz := mem_of_mem_nhds nu
  have st := hc D U i ou pu
  have gap : ∀ w ∈ U, frequentTimes (record i w) := by
    intro w hw
    obtain ⟨q,hq,e⟩ := st.end_hit ni pu.isConnected.2 hz hw (bi _ hz).1 (bi _ hz).2.1 hd.1
      (Or.inl rfl) Subset.rfl
    exact Disc.frequent (he w).1 rfl (he w).2 hq e
  let B := |i.a z| + 1
  have ev : ∀ᶠ w in 𝓝 z, w ∈ U ∧ w ∈ V ∧ xpos D o.a w < a ∧ b < xpos D o.b w ∧
      |i.a w| < B := by
    exact (show ∀ᶠ w in 𝓝 z, w ∈ U from nu).and
      ((show ∀ᶠ w in 𝓝 z, w ∈ V from nv).and
        (((pos_cont o.ca o.ha).continuousAt nv).eventually_lt continuousAt_const la |>.and
          ((continuousAt_const.eventually_lt ((pos_cont o.cb o.hb).continuousAt nv) rb).and
            ((i.ca.continuousAt nu).abs.eventually_lt continuousAt_const
              (show |i.a z| < B by unfold B; linarith)))))
  obtain ⟨W,nw,ow,pw,sub⟩ := path_patch ev
  have wu : W ⊆ U := fun _ h => (sub h).1
  have wv : W ⊆ V := fun _ h => (sub h).2.1
  let C := D.point '' strip a b
  have ci : C ⊆ D.point '' innerDisk := image_mono inter_subset_left
  refine ⟨W,C,mem_of_mem_nhds nw,ci,D,i.restrict wu,o.restrict wv,ow,pw,ci,⟨B,?_⟩,?_⟩
  · intro w hw
    obtain ⟨q,hq,e⟩ := i.ha _ (wu hw)
    have qa := (bi _ (wu hw)).2.2.1
    rw [← e,D.retr _ (plate_large (inner_plate hq))] at qa
    exact ⟨i.a w,⟨q,qa,e⟩,(sub hw).2.2.2.2.le⟩
  · intro w hw
    refine ⟨?_,?_,gap _ (wu hw)⟩
    · rintro t ⟨q,hq,e,lq,rq⟩
      obtain ⟨_,_,ai,ib⟩ := bi w (wu hw)
      exact ⟨q,⟨hq,lt_trans ai.2.1 lq,lt_trans rq ib.2.2⟩,e.symm⟩
    · rintro t ⟨q,hq,e⟩
      exact ⟨q,hq.1,e.symm,lt_trans (sub hw).2.2.1 hq.2.1,lt_trans hq.2.2 (sub hw).2.2.2.1⟩

theorem makeWindows (h : rich f) (hc : continued f) (he : commonEnds f) :
    localWindows f := by
  intro z A oa ex
  obtain ⟨D,hd,sub⟩ := h _ (he z).1 A oa ex
  obtain ⟨U,C,hz,ci,w⟩ := window_at hc he hd
  exact ⟨U,C,hz,ci.trans ((image_mono inner_plate).trans sub),w⟩

theorem fewBetween.control {R A : Set ℝ} {n : ℕ} (h : fewBetween R A n)
    (fr : ∀ a b, (R ∩ Icc a b).Finite) (fa : ∀ a b, (A ∩ Icc a b).Finite) :
    controlled R A n := by
  classical
  intro a b
  let S := R ∩ Icc a b
  let T := A ∩ Icc a b
  let g := fun s => (T ∩ Iic s).ncard
  let F := (fr a b).toFinset
  let G := Finset.range (1+T.ncard)
  have mem : ∀ s, s ∈ F ↔ s ∈ S := fun _ => Set.Finite.mem_toFinset _
  have toG : ∀ s ∈ F, g s ∈ G := by
    intro s _
    have le : g s ≤ T.ncard := Set.ncard_le_ncard inter_subset_left (fa a b)
    exact Finset.mem_range.mpr (by omega)
  have hn : ∀ k ∈ G, (F.filter fun s => g s = k).card ≤ n := by
    intro k _
    let H := F.filter fun s => g s = k
    have spec : ∀ s ∈ H, s ∈ S ∧ g s = k := by
      intro s hs
      obtain ⟨hs1,hs2⟩ := Finset.mem_filter.mp hs
      exact ⟨(mem s).mp hs1,hs2⟩
    rw [← Set.ncard_coe_finset]
    apply h _ (fun s hs => (spec s hs).1.1)
    intro s hs t ht u hu su ut
    have sub : T ∩ Iic s ⊂ T ∩ Iic t := by
      refine ⟨fun _ e => ⟨e.1,le_trans e.2 (su.trans ut).le⟩,?_⟩
      intro he
      have hu' : u ∈ T ∩ Iic t := ⟨⟨hu,((spec s hs).1.2.1.trans su.le),
        ut.le.trans (spec t ht).1.2.2⟩,ut.le⟩
      exact su.not_ge (he hu').2
    have lt : g s < g t := Set.ncard_lt_ncard sub ((fa a b).subset inter_subset_left)
    exact lt.ne ((spec _ hs).2.trans (spec _ ht).2.symm)
  have bound := Finset.card_le_mul_card_image_of_maps_to toG n hn
  rw [Set.ncard_eq_toFinset_card _ (fr a b)]
  simpa only [G,Finset.card_range] using bound

theorem controlled.trans {A B C : Set ℝ} {n k : ℕ} (h : controlled A B n)
    (g : controlled B C k) : controlled A C (n*(1+k)) := by
  intro a b
  refine (h _ _).trans ?_
  rw [mul_assoc]
  apply Nat.mul_le_mul_left
  rw [add_mul,one_mul]
  exact Nat.add_le_add (by omega) (g a b)

theorem controlled.mono {A B C D : Set ℝ} {n : ℕ} (h : controlled A B n)
    (ca : C ⊆ A) (bd : B ⊆ D) (fa : ∀ a b, (A ∩ Icc a b).Finite)
    (fd : ∀ a b, (D ∩ Icc a b).Finite) : controlled C D n := by
  intro a b
  refine (Set.ncard_le_ncard (inter_subset_inter_left _ ca) (fa _ _)).trans ?_
  exact (h _ _).trans (Nat.mul_le_mul_left _ (Nat.add_le_add_left
    (Set.ncard_le_ncard (inter_subset_inter_left _ bd) (fd _ _)) _))

section
variable {D E' : Disc f} {U V : Set X} {m : Marks D U} {k : Marks E' V}

theorem branch.cross_lt {a b : X → ℝ} (ha : branch m a) (hb : branch k b)
    (dis : Disjoint (D.point '' plate) (E'.point '' plate))
    {W : Set X} (pc : IsPreconnected W) (sub : W ⊆ U ∩ V)
    {x y : X} (hx : x ∈ W) (hy : y ∈ W) (lt : a x < b x) : a y < b y := by
  by_contra! hn
  obtain ⟨z,hz,e⟩ := pc.intermediate_value₂ hx hy
    (ha.1.mono (sub.trans inter_subset_left)) (hb.1.mono (sub.trans inter_subset_right)) lt.le hn
  have hit := m.in_disk (ha.2 z (sub hz).1)
  rw [e] at hit
  exact Set.disjoint_left.mp dis (image_mono inner_plate hit)
    (image_mono inner_plate (k.in_disk (hb.2 z (sub hz).2)))

theorem compare_disjoint (hc : continued f) (m : Marks D U) (k : Marks E' V)
    (ou : IsOpen U) (pu : IsPathConnected U) (ov : IsOpen V) (pv : IsPathConnected V)
    (dis : Disjoint (D.point '' plate) (E'.point '' plate))
    {x : X} (hx : x ∈ U ∩ V) (freq : frequentTimes (record k x)) :
    ∃ n, ∀ᶠ w in 𝓝 x, controlled (record m w) (record k w) n := by
  obtain ⟨W,nw,_,pw,sub⟩ := path_patch ((ou.inter ov).mem_nhds hx)
  have xw := mem_of_mem_nhds nw
  obtain ⟨n,h⟩ := (hc D U m ou pu).transfer pu.isConnected.2 hx.1 freq
  refine ⟨n,?_⟩
  filter_upwards [nw] with y hy
  refine fewBetween.control (h _ (sub hy).1 _ ?_) (m.finite y) (k.finite y)
  intro a b ha hb u hu l r
  obtain ⟨g,hg,eg⟩ := (hc E' V k ov pv).get hx.2 hu
  subst u
  exact ⟨g y,hg.2 _ (sub hy).2,ha.cross_lt hg dis pw.isConnected.2 sub xw hy l,
    hg.cross_lt hb dis.symm pw.isConnected.2 (fun _ h => ⟨(sub h).2,(sub h).1⟩) xw hy r⟩

theorem Disc.finite_visits (D : Disc f) (x : X) (a b : ℝ) :
    (visits f (D.point '' plate) x ∩ Icc a b).Finite := by
  apply spaced_finite D.pos
  rintro _ ⟨u,hu,e⟩ _ ⟨v,hv,h⟩ lt
  exact (D.spacing (plate_large hu) (plate_large hv) e.symm h.symm lt).1

end

theorem compareWindows (h : rich f) (hc : continued f) (he : commonEnds f) :
    overlap f := by
  rintro U C V L ⟨D,i,o,ou,pu,_,_,cu⟩ ⟨G,j,p,ov,pv,_,_,lv⟩ z hz
  have hm := (he z).1
  let A := (D.point '' plate ∪ G.point '' plate)ᶜ
  have ex : (A ∩ ends f z 1).Nonempty := by
    obtain ⟨x,hx⟩ := hm.1.1
    by_contra no
    apply Set.Icc_infinite (zero_lt_one : (0:ℝ) < 1)
    apply ((D.finite_visits x 0 1).union (G.finite_visits x 0 1)).subset
    intro t ht
    have out : f.T t x ∈ D.point '' plate ∪ G.point '' plate :=
      of_not_not fun ha => no ⟨f.T t x,ha,hm.1.2.2 _ hx ⟨t,rfl⟩⟩
    rcases out with a|b
    · exact Or.inl ⟨a,ht⟩
    · exact Or.inr ⟨b,ht⟩
  obtain ⟨H,hd,sub⟩ := h _ hm A (D.closed_plate.union G.closed_plate).isOpen_compl ex
  have dis1 : Disjoint (D.point '' plate) (H.point '' plate) :=
    Set.disjoint_left.mpr fun _ a b => sub b (Or.inl a)
  have dis2 : Disjoint (H.point '' plate) (G.point '' plate) :=
    Set.disjoint_left.mpr fun _ a b => sub a (Or.inr b)
  obtain ⟨W,k,nw,ow,pw,_,bd⟩ := Disc.around hd Subset.rfl isOpen_univ (mem_univ _)
  have zw := mem_of_mem_nhds nw
  have freq : frequentTimes (record k z) :=
    Disc.frequent hm rfl (he z).2 (q := 0)
      ⟨Metric.mem_ball_self one_pos,(bd _ zw).1,(bd _ zw).2.1⟩ hd.1.1
  obtain ⟨n,hn⟩ := compare_disjoint hc o k ou pu ow pw dis1 ⟨hz.1,zw⟩ freq
  obtain ⟨m,hk⟩ := compare_disjoint hc k j ow pw ov pv dis2 ⟨zw,hz.2⟩ (lv z hz.2).2.2
  refine ⟨n*(1+m),?_⟩
  filter_upwards [hn,hk,(ou.inter ov).mem_nhds hz] with w hw hw' hit
  apply (hw.trans hw').mono (cu w hit.1).2.1 (lv w hit.2).1 (o.finite w)
  exact fun a b => (p.finite w a b).subset (inter_subset_inter_left _ (lv w hit.2).2.1)

theorem controlled.enlarge {A B : Set ℝ} {n k : ℕ} (h : controlled A B n)
    (le : n ≤ k) : controlled A B k :=
  fun a b => (h a b).trans (Nat.mul_le_mul_right _ le)

theorem visits_shift_card (f : Motion) (C : Set X) (x : X) (t a b : ℝ) :
    (visits f C (f.T t x) ∩ Icc (a-t) (b-t)).ncard = (visits f C x ∩ Icc a b).ncard := by
  let g := fun u : ℝ => u+t
  have eq : g '' (visits f C (f.T t x) ∩ Icc (a-t) (b-t)) = visits f C x ∩ Icc a b := by
    ext u
    constructor
    · rintro ⟨s,⟨hs,l,r⟩,rfl⟩
      refine ⟨?_,by unfold g; linarith,by unfold g; linarith⟩
      change f.T (s+t) x ∈ C
      rw [f.add]
      exact hs
    · rintro ⟨h,l,r⟩
      refine ⟨u-t,⟨?_,by linarith,by linarith⟩,sub_add_cancel _ _⟩
      change f.T (u-t) (f.T t x) ∈ C
      rw [← f.add,sub_add_cancel]
      exact h
  rw [← eq,Set.ncard_image_of_injective _ (show Function.Injective g from
    fun _ _ e => add_right_cancel e)]

theorem cover_bounds (ho : overlap f) {U C V L : Set X} (hu : window f U C)
    (hv : window f V L) {K : Set X} (ck : IsCompact K) (sub : K ⊆ U ∩ V) :
    ∃ n, ∀ y ∈ K, controlled (visits f C y) (visits f L y) n := by
  let A := fun n => interior {y | controlled (visits f C y) (visits f L y) n}
  have cov : K ⊆ ⋃ n, A n := by
    intro y hy
    obtain ⟨n,hn⟩ := ho _ _ _ _ hu hv _ (sub hy)
    exact mem_iUnion.mpr ⟨n,mem_interior_iff_mem_nhds.mpr hn⟩
  have mon : Monotone A := fun _ _ le => interior_mono (fun _ h => controlled.enlarge h le)
  obtain ⟨n,hn⟩ := ck.elim_directed_cover A (fun _ => isOpen_interior) cov mon.directed_le
  exact ⟨n,fun y hy => interior_subset (hn hy)⟩

def levels (k : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => levels k n + k*(1+levels k n) + 1

theorem levels_mono (k : ℕ) : StrictMono (levels k) := by
  apply strictMono_nat_of_lt_succ
  intro n
  rw [levels]
  omega

theorem empty_level {ι : Type} (I : Finset ι) (k : ℕ) (g : ι → ℕ) :
    ∃ n ≤ I.card, ∀ i ∈ I, levels k n < g i → levels k (n+1) < g i := by
  classical
  by_contra! bad
  have : Nonempty ι := ⟨(bad 0 (Nat.zero_le _)).choose⟩
  choose! j hj lo hi using bad
  let S := (Finset.range (I.card+1) : Set ℕ)
  have le : ∀ n ∈ S, n ≤ I.card := fun _ h => Nat.le_of_lt_succ (Finset.mem_range.mp h)
  have aux : ∀ a ∈ S, ∀ b ∈ S, a < b → j a ≠ j b := by
    intro a ha b hb lt e
    have h := hi a (le _ ha)
    rw [e] at h
    exact (lo b (le _ hb)).not_ge (h.trans ((levels_mono k).monotone lt))
  have inj : InjOn j S := by
    intro a ha b hb e
    rcases lt_trichotomy a b with lt|eq|gt
    · exact (aux a ha b hb lt e).elim
    · exact eq
    · exact (aux b hb a ha gt e.symm).elim
  have h := Set.ncard_le_ncard_of_injOn j (s := S) (t := (I : Set ι))
    (fun _ hn => hj _ (le _ hn)) inj I.finite_toSet
  simp [S] at h

theorem chain_bound {ι : Type} (I : Finset ι) (k : ℕ) (g : ι → ℕ)
    (V : ι → Set ℝ) (op : ∀ i, IsOpen (V i))
    (cov : ∀ s, ∃ i ∈ I, s ∈ V i) {z : ι} (iz : z ∈ I) (vz : 0 ∈ V z) (gz : g z = 0)
    (step : ∀ i ∈ I, ∀ j ∈ I, ∀ t ∈ V i ∩ V j, g i ≤ k*(1+g j)) :
    ∀ i ∈ I, ∀ t ∈ V i, g i ≤ levels k I.card := by
  obtain ⟨n,le,gap⟩ := empty_level I k g
  let L := {t | ∃ i ∈ I, t ∈ V i ∧ g i ≤ levels k n}
  let H := {t | ∃ i ∈ I, t ∈ V i ∧ levels k n < g i}
  have ol : IsOpen L := by
    apply isOpen_iff_mem_nhds.mpr
    rintro t ⟨i,hi,ht,hg⟩
    exact mem_of_superset ((op i).mem_nhds ht) (fun _ h => ⟨i,hi,h,hg⟩)
  have oh : IsOpen H := by
    apply isOpen_iff_mem_nhds.mpr
    rintro t ⟨i,hi,ht,hg⟩
    exact mem_of_superset ((op i).mem_nhds ht) (fun _ h => ⟨i,hi,h,hg⟩)
  have all : (univ : Set ℝ) ⊆ L ∪ H := by
    intro s _
    obtain ⟨i,hi,hs⟩ := cov s
    rcases le_or_gt (g i) (levels k n) with h|h
    · exact Or.inl ⟨i,hi,hs,h⟩
    · exact Or.inr ⟨i,hi,hs,h⟩
  intro i hi t ht
  by_contra! big
  have lo : (univ ∩ L).Nonempty := ⟨0,trivial,z,iz,vz,by rw [gz]; exact Nat.zero_le _⟩
  have high : (univ ∩ H).Nonempty :=
    ⟨t,trivial,i,hi,ht,lt_of_le_of_lt ((levels_mono k).monotone le) big⟩
  obtain ⟨s,_,⟨a,ha,sa,ga⟩,b,hb,sb,gb⟩ := isPreconnected_univ L H ol oh all lo high
  have ge := gap b hb gb
  have lb := (step b hb a ha s ⟨sb,sa⟩).trans
    (Nat.mul_le_mul_left k (Nat.add_le_add_left ga 1))
  rw [levels] at ge
  omega

def spanTime (B : ℝ) (N : ℕ) := N * (2*B+1) + B

theorem count_cover {ι : Type} (I : Finset ι) (V A : ι → Set ℝ)
    (fi : ∀ i ∈ I, ∀ a b, (A i ∩ Icc a b).Finite)
    {B : ℝ} (pos : 0 ≤ B)
    (near : ∀ s, ∃ i ∈ I, s ∈ V i ∧ ∃ t ∈ A i, |s-t| ≤ B)
    (s : ℝ) (m : ℕ) (N : ℕ)
    (low : ∀ i ∈ I, ∀ t ∈ V i, (A i ∩ Icc (s-B) (s+spanTime B N)).ncard ≤ m) :
    N ≤ m*I.card := by
  classical
  let p := fun n : ℕ => s + n*(2*B+1)
  choose g hg hv t ht dist using fun n => near (p n)
  have inc : StrictMono t := by
    apply strictMono_nat_of_lt_succ
    intro n
    have hn := abs_le.mp (dist n)
    have hn' := abs_le.mp (dist (n+1))
    unfold p at hn hn'
    rw [Nat.cast_succ] at hn'
    linarith
  let J := Finset.range N
  let K := Icc (s-B) (s+spanTime B N)
  have tk : ∀ n ∈ J, t n ∈ K := by
    intro n hn
    have hle : (n:ℝ) ≤ N := by exact_mod_cast (Finset.mem_range.mp hn).le
    have h1 := abs_le.mp (dist n)
    unfold p at h1
    have h2 := mul_le_mul_of_nonneg_right hle (by linarith : 0 ≤ 2*B+1)
    have h3 : 0 ≤ (n:ℝ)*(2*B+1) := by positivity
    unfold K spanTime
    constructor <;> linarith
  have bound : ∀ i ∈ I, (J.filter fun n => g n = i).card ≤ m := by
    intro i hi
    let F := J.filter fun n => g n = i
    by_cases ne : F.Nonempty
    · obtain ⟨n,hn⟩ := ne
      have vi : p n ∈ V i := (Finset.mem_filter.mp hn).2 ▸ hv n
      rw [← Set.ncard_coe_finset]
      refine le_trans (Set.ncard_le_ncard_of_injOn (t := A i ∩ K) t ?_ inc.injective.injOn
        (fi i hi _ _)) (low i hi _ vi)
      intro j hj
      obtain ⟨jmem,eq⟩ := Finset.mem_filter.mp hj
      exact ⟨eq ▸ ht j,tk j jmem⟩
    · change F.card ≤ m
      simp [Finset.not_nonempty_iff_eq_empty.mp ne]
  have le := Finset.card_le_mul_card_image_of_maps_to (s := J) (f := g)
    (fun n _ => hg n) m bound
  simpa only [J,Finset.card_range] using le

theorem uniform_cover {ι : Type} (I : Finset ι) (V A : ι → Set ℝ)
    (op : ∀ i, IsOpen (V i)) (fi : ∀ i ∈ I, ∀ a b, (A i ∩ Icc a b).Finite)
    {B : ℝ} (pos : 0 ≤ B)
    (near : ∀ s, ∃ i ∈ I, s ∈ V i ∧ ∃ t ∈ A i, |s-t| ≤ B)
    {z : ι} (iz : z ∈ I) (vz : 0 ∈ V z) {k : ℕ}
    (step : ∀ i ∈ I, ∀ j ∈ I, ∀ t ∈ V i ∩ V j, controlled (A i) (A j) k)
    (s : ℝ) : ∃ t ∈ A z, |s-t| ≤ spanTime B (levels k I.card * I.card + 1) := by
  let m := levels k I.card
  let N := m * I.card + 1
  let K := Icc (s-B) (s+spanTime B N)
  let g := fun i => (A i ∩ K).ncard
  by_contra! bad
  have gz : g z = 0 := by
    apply (Set.ncard_eq_zero (fi z iz _ _)).mpr
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro t ⟨h,l,r⟩
    have b : B ≤ spanTime B N := by
      unfold spanTime
      exact le_add_of_nonneg_left (by positivity)
    exact (bad t h).not_ge (abs_le.mpr ⟨by linarith,by linarith⟩)
  have cov : ∀ s, ∃ i ∈ I, s ∈ V i := by
    intro t
    obtain ⟨i,hi,ht,_⟩ := near t
    exact ⟨i,hi,ht⟩
  have low := chain_bound I k g V op cov iz vz gz
    (fun i hi j hj t ht => step i hi j hj t ht _ _)
  exact Nat.not_succ_le_self _ (count_cover I V A fi pos near s m N low)

theorem window.bounds {U C : Set X} (h : window f U C) :
    IsOpen U ∧ (∃ B, ∀ w ∈ U, ∃ t ∈ visits f C w, |t| ≤ B) ∧
    ∀ w a b, (visits f C w ∩ Icc a b).Finite := by
  obtain ⟨D,_,_,op,_,sub,bd,_⟩ := h
  refine ⟨op,bd,?_⟩
  intro w a b
  apply (D.finite_visits w a b).subset
  exact fun _ h => ⟨image_mono inner_plate (sub h.1),h.2⟩

theorem window_cover (hw : localWindows f) {z : X} {A : Set X} (oa : IsOpen A)
    (meet : (A ∩ ends f z 1).Nonempty) :
    ∃ (U V C : X → Set X) (I : Finset X), z ∈ I ∧ z ∈ V z ∧ C z ⊆ A ∧
      (∀ i, window f (U i) (C i)) ∧ (∀ i, IsOpen (V i)) ∧
      (∀ i, closure (V i) ⊆ U i) ∧ ∀ x, ∃ i ∈ I, x ∈ V i := by
  classical
  have one : ∀ x : X, ∃ U C, x ∈ U ∧ window f U C ∧ (x = z → C ⊆ A) := by
    intro x
    by_cases h : x = z
    · subst x
      obtain ⟨U,C,hz,sub,win⟩ := hw z A oa meet
      exact ⟨U,C,hz,win,fun _ => sub⟩
    obtain ⟨y,hy⟩ := (ends_invariant f x (Or.inl rfl)).1
    obtain ⟨U,C,hx,_,win⟩ := hw x univ isOpen_univ ⟨y,trivial,hy⟩
    exact ⟨U,C,hx,win,fun e => (h e).elim⟩
  choose U C hu win sub using one
  choose V ov xv vu using fun x => normal_exists_closure_subset isClosed_singleton
    (win x).bounds.1 (singleton_subset_iff.mpr (hu x))
  have cov : (univ : Set X) ⊆ ⋃ i, V i :=
    fun x _ => mem_iUnion.mpr ⟨x,singleton_subset_iff.mp (xv x)⟩
  obtain ⟨J,hj⟩ := isCompact_univ.elim_finite_subcover V ov cov
  refine ⟨U,V,C,insert z J,Finset.mem_insert_self _ _,singleton_subset_iff.mp (xv z),
    sub z rfl,win,ov,vu,?_⟩
  intro x
  obtain ⟨i,hi,hx⟩ := mem_iUnion₂.mp (hj (mem_univ x))
  exact ⟨i,Finset.mem_insert_of_mem hi,hx⟩

theorem uniformFromWindows (hw : localWindows f) (ho : overlap f) :
    uniformVisits f := by
  classical
  intro z A oa meet
  obtain ⟨U,V,C,I,iz,vz,cz,win,ov,vu,cov⟩ := window_cover hw oa meet
  choose b hb using fun i => (win i).bounds.2.1
  obtain ⟨L,hl⟩ := (I.finite_toSet.image b).bddAbove
  let B := max 0 L
  have pos : 0 ≤ B := le_max_left _ _
  have iv : ∀ i, V i ⊆ U i := fun i => subset_closure.trans (vu i)
  have pair : ∀ p : X × X, ∃ k, ∀ y ∈ closure (V p.1) ∩ closure (V p.2),
      controlled (visits f (C p.1) y) (visits f (C p.2) y) k := by
    intro p
    exact cover_bounds ho (win _) (win _) (isClosed_closure.inter isClosed_closure).isCompact
      (fun _ h => ⟨vu _ h.1,vu _ h.2⟩)
  choose k hk using pair
  obtain ⟨K,hK⟩ := ((I ×ˢ I).finite_toSet.image k).bddAbove
  refine ⟨spanTime B (levels K I.card * I.card + 1),?_⟩
  filter_upwards [(ov z).mem_nhds vz] with w hw s
  let R := fun i => (fun t => f.T t w) ⁻¹' V i
  let T := fun i => visits f (C i) w
  have ct : Continuous (fun t => f.T t w) := f.cont.comp (continuous_id'.prodMk continuous_const)
  have op : ∀ i, IsOpen (R i) := fun i => (ov i).preimage ct
  have fi : ∀ i ∈ I, ∀ a b, (T i ∩ Icc a b).Finite :=
    fun i _ => (win i).bounds.2.2 w
  have near : ∀ t, ∃ i ∈ I, t ∈ R i ∧ ∃ u ∈ T i, |t-u| ≤ B := by
    intro t
    obtain ⟨i,hi,hit⟩ := cov (f.T t w)
    obtain ⟨u,hu,bu⟩ := hb i _ (iv _ hit)
    refine ⟨i,hi,hit,u+t,?_,?_⟩
    · change f.T (u+t) w ∈ C i
      rw [f.add]
      exact hu
    · rw [show t-(u+t) = -u by ring,abs_neg]
      exact bu.trans (le_trans (hl ⟨i,hi,rfl⟩) (le_max_right _ _))
  have step : ∀ i ∈ I, ∀ j ∈ I, ∀ t ∈ R i ∩ R j, controlled (T i) (T j) K := by
    intro i hi j hj t ht a b
    have le : k (i,j) ≤ K := hK ⟨(i,j),Finset.mk_mem_product hi hj,rfl⟩
    have ctrl := (hk (i,j) (f.T t w) ⟨subset_closure ht.1,subset_closure ht.2⟩).enlarge le
    have h := ctrl (a-t) (b-t)
    rw [visits_shift_card,visits_shift_card] at h
    exact h
  have rz : 0 ∈ R z := by
    change f.T 0 w ∈ V z
    rwa [f.zero]
  obtain ⟨t,ht,dist⟩ := uniform_cover I R T op fi pos near iz rz step s
  exact ⟨t,cz ht,dist⟩

theorem noMovingMinimum {K O G L B : Set P} {u : P → ℝ} {c : ℝ}
    (ku : Continuous u) (kl : IsCompact L) (kk : IsCompact K) (_ko : IsOpen O) (ok : O ⊆ K)
    (ga : IsCompact (K ∩ G)) (cb : IsClosed B) (dis : ∀ x ∈ L, x ∉ B)
    (H : ℕ → P → P) (hc : ∀ n, ContinuousOn (H n) K)
    (hop : ∀ n, IsOpen (H n '' O))
    (stay : ∀ n, ∀ x ∈ K, H n x ∈ G ↔ x ∈ G)
    (fall : ∀ n, ∀ x ∈ K, u (H (n+1) x) < u (H n x))
    (trap : ∀ n, ∀ x ∈ K ∩ G, u (H n x) < c → H n x ∈ L ∧ x ∈ O)
    (wall : ∀ n, ∀ x ∈ K, x ∉ O → u (H n x) < c → H n x ∈ B)
    (start : ∃ x ∈ K ∩ G, u (H 0 x) < c) : False := by
  obtain ⟨z,hz,h0⟩ := start
  choose x hx hmin using fun n =>
    ga.exists_isMinOn ⟨z,hz⟩ (ku.comp_continuousOn' ((hc n).mono inter_subset_left))
  let y := fun n => H n (x n)
  have sd : StrictAnti (fun n => u (y n)) := by
    apply strictAnti_nat_of_succ_lt
    intro n
    exact lt_of_le_of_lt ((isMinOn_iff.mp (hmin (n+1))) _ (hx n)) (fall n _ (hx n).1)
  have hz0 : u (y 0) < c :=
    lt_of_le_of_lt (isMinOn_iff.mp (hmin 0) _ hz) h0
  have lo : ∀ n, u (y n) < c :=
    fun n => lt_of_le_of_lt (sd.antitone (Nat.zero_le n)) hz0
  obtain ⟨w,hw,φ,hφ,hlim⟩ := kl.tendsto_subseq
    (x := y) (fun n => (trap n _ (hx n) (lo n)).1)
  have nb : Bᶜ ∈ 𝓝 w := cb.isOpen_compl.mem_nhds (dis w hw)
  have uw : u w ≤ u (y 0) := le_of_tendsto' (ku.continuousAt.tendsto.comp hlim)
    (fun n => sd.antitone (Nat.zero_le (φ n)))
  have uc : {a | u a < c} ∈ 𝓝 w :=
    (isOpen_lt ku continuous_const).mem_nhds (lt_of_le_of_lt uw hz0)
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp (inter_mem nb uc)
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hlim.eventually (Metric.ball_mem_nhds w hr))
  have hy : y (φ N) ∈ H (φ N) '' O :=
    ⟨_,(trap _ _ (hx (φ N)) (lo _)).2,rfl⟩
  have pre := (convex_ball w r).isPreconnected
  have hs : Metric.ball w r ⊆ H (φ N) '' O := by
    apply pre.subset_of_closure_inter_subset (hop _) ⟨_, hN N le_rfl, hy⟩
    rintro a ⟨ha,hb⟩
    have hk : closure (H (φ N) '' O) ⊆ H (φ N) '' K :=
      closure_minimal (image_mono ok) (kk.image_of_continuousOn (hc _)).isClosed
    obtain ⟨q,hq,rfl⟩ := hk ha
    refine ⟨q,?_,rfl⟩
    exact of_not_not (fun ho => (hball hb).1 (wall _ _ hq ho (hball hb).2))
  have hn := hN (N+1) (Nat.le_succ N)
  obtain ⟨a,ha,eq⟩ := hs hn
  have ag : a ∈ G := (stay _ a (ok ha)).mp (by
    rw [eq]
    exact (stay _ _ (hx _).1).mpr (hx _).2)
  have hle : u (y (φ N)) ≤ u (H (φ N) a) :=
    isMinOn_iff.mp (hmin _) _ ⟨ok ha,ag⟩
  rw [eq] at hle
  exact (not_le.mpr (sd (hφ (Nat.lt_succ_self N)))) hle

theorem compactClopenPiece {S U : Set P} (hs : IsCompact S) (hu : IsOpen U)
    {x : S} (h : ∀ y ∈ connectedComponent x, y.val ∈ U) :
    ∃ A : Set P, IsCompact A ∧ IsCompact (S \ A) ∧ x.val ∈ A ∧ A ⊆ S ∧ A ⊆ U := by
  have : CompactSpace S := isCompact_iff_compactSpace.mp hs
  let I := {V : Set S // IsClopen V ∧ x ∈ V}
  have : Nonempty I := ⟨⟨univ,isClopen_univ,mem_univ x⟩⟩
  have dr : Directed (· ⊇ ·) (fun i : I => i.val) := by
    intro a b
    exact ⟨⟨a.val ∩ b.val,a.property.1.inter b.property.1,a.property.2,b.property.2⟩,
      inter_subset_left, inter_subset_right⟩
  have nb : ∀ y ∈ ⋂ i : I, i.val, (Subtype.val ⁻¹' U : Set S) ∈ 𝓝 y := by
    intro y hy
    apply (hu.preimage continuous_subtype_val).mem_nhds
    apply h
    rw [connectedComponent_eq_iInter_isClopen]
    exact hy
  obtain ⟨i,hi⟩ := exists_subset_nhds_of_compactSpace dr (fun i => i.property.1.1) nb
  refine ⟨Subtype.val '' i.val, i.property.1.1.isCompact.image continuous_subtype_val,
    ?_,⟨x,i.property.2,rfl⟩,?_,?_⟩
  · have eq : S \ (Subtype.val '' i.val) = Subtype.val '' (i.valᶜ) := by
      ext a
      constructor
      · rintro ⟨ha,hb⟩
        exact ⟨⟨a,ha⟩,fun hc => hb ⟨⟨a,ha⟩,hc,rfl⟩,rfl⟩
      · rintro ⟨b,hb,rfl⟩
        refine ⟨b.property,?_⟩
        rintro ⟨c,hc,he⟩
        exact hb (Subtype.ext he ▸ hc)
    rw [eq]
    exact i.property.1.compl.1.isCompact.image continuous_subtype_val
  · rintro _ ⟨y,_,rfl⟩
    exact y.property
  · rintro _ ⟨y,hy,rfl⟩
    exact hi hy

def sat (f : Motion) (C : Set X) :=
  Prod.snd '' {p : X × X | p.1 ∈ C ∧ p.1 ∈ family f p.2}

theorem sat_closed (hr : closedRelation f) {C : Set X} (h : IsClosed C) :
    IsClosed (sat f C) :=
  isClosedMap_snd_of_compactSpace _ ((h.preimage continuous_fst).inter hr)

theorem sat_iff {C : Set X} {x : X} : x ∈ sat f C ↔ ∃ y ∈ C, y ∈ family f x := by
  constructor
  · rintro ⟨⟨y,z⟩,⟨hy,hz⟩,rfl⟩
    exact ⟨y,hy,hz⟩
  · rintro ⟨y,hy,hz⟩
    exact ⟨(y,x),⟨hy,hz⟩,rfl⟩

theorem compact_slice (D : Disc f) {Q : Set P} {C : Set X} (hQ : IsCompact Q)
    (sub : Q ⊆ plate) (hc : IsClosed C) : IsCompact (Q ∩ D.point ⁻¹' C) :=
  hQ.of_isClosed_subset ((D.cont.mono (sub.trans plate_large)).preimage_isClosed_of_isClosed
    hQ.isClosed hc) inter_subset_left

theorem motion_edge (hr : closedRelation f) (D : Disc f) {Q : Set P} (hq : IsCompact Q)
    (sq : Q ⊆ plate) (z : P) (hz : z ∈ Q) {u : P → ℝ} (ku : Continuous u)
    {b c : ℝ} (bd : ∀ x ∈ Q, D.point x ∈ family f (D.point z) → b < u x →
      u x ≤ c → x ∈ interior Q)
    (H : ℕ → P → P) (hc : ∀ n, ContinuousOn (H n) Q)
    (hop : ∀ n, ∀ O ⊆ Q, IsOpen O → IsOpen (H n '' O))
    (stay : ∀ n, ∀ x ∈ Q, H n x ∈ plate ∧ D.point (H n x) ∈ orbit f (D.point x))
    (fall : ∀ n, ∀ x ∈ Q, u x < u (H (n+1) x) ∧ u (H (n+1) x) < u (H n x))
    (start : u (H 0 z) < c) :
    ∃ q ∈ connectedComponentIn (Q ∩ D.point ⁻¹' family f (D.point z)) z, u q ≤ b := by
  classical
  let G := D.point ⁻¹' family f (D.point z)
  have cs := compact_slice D hq sq (family_closed hr (D.point z))
  have zs : z ∈ Q ∩ G := ⟨hz,rfl⟩
  by_contra! hn
  have small : ∀ y ∈ connectedComponent (⟨z,zs⟩ : ↥(Q ∩ G)), y.val ∈ {x | b < u x} := by
    intro y hy
    apply hn
    rw [connectedComponentIn_eq_image zs]
    exact ⟨y,hy,rfl⟩
  obtain ⟨A,ka,kd,za,sa,la⟩ := compactClopenPiece cs (isOpen_lt continuous_const ku) small
  let J := A ∩ {x | u x ≤ c}
  have kj : IsCompact J := ka.inter_right (isClosed_le ku continuous_const)
  have jsub : J ⊆ interior Q \ ((Q ∩ G) \ A) := by
    rintro x ⟨hx,hl⟩
    exact ⟨bd x (sa hx).1 (sa hx).2 (la hx) hl,fun h => h.2 hx⟩
  obtain ⟨O,ko,jo,so⟩ := normal_exists_closure_subset kj.isClosed
    (isOpen_interior.sdiff kd.isClosed) jsub
  have cq : closure O ⊆ Q := fun _ h => interior_subset (so h).1
  have ck := hq.of_isClosed_subset isClosed_closure cq
  let T := (closure O \ O) ∩ {x | u x ≤ c}
  have kt : IsCompact T :=
    (ck.inter_right ko.isClosed_compl).inter_right (isClosed_le ku continuous_const)
  have st : T ⊆ plate := fun _ h => sq (cq h.1.1)
  have kimage := kt.image_of_continuousOn (D.cont.mono (st.trans plate_large))
  let B := plate ∩ D.point ⁻¹' sat f (D.point '' T)
  have pl : IsCompact plate := isCompact_closedBall _ _
  have bc : IsClosed B :=
    (compact_slice D pl (fun _ h => h) (sat_closed hr kimage.isClosed)).isClosed
  have lp : ∀ n, ∀ x ∈ Q, u x < u (H n x) :=
    fun n x h => lt_trans (fall n x h).1 (fall n x h).2
  have leq : ∀ n, ∀ x ∈ Q, ends f (D.point (H n x)) 1 = ends f (D.point x) 1 := by
    intro n x hx
    obtain ⟨t,ht⟩ := (stay n x hx).2
    change f.T t (D.point x) = _ at ht
    rw [← ht, ends_shift]
  have gem : ∀ x ∈ closure O, x ∈ G → u x ≤ c → x ∈ O := by
    intro x h hx hu
    exact jo ⟨Classical.byContradiction (fun h' => (so h).2 ⟨⟨cq h,hx⟩,h'⟩),hu⟩
  have gs : ∀ n, ∀ x ∈ closure O, H n x ∈ G ↔ x ∈ G := by
    intro n x hx
    change ends f (D.point (H n x)) 1 = _ ↔ ends f (D.point x) 1 = _
    rw [leq n x (cq hx)]
  have zc : z ∈ closure O :=
    subset_closure (jo ⟨za,(lt_trans (lp 0 z hz) start).le⟩)
  refine noMovingMinimum (G := G) (c := c) ku
    (compact_slice D pl (fun _ h => h) (family_closed hr (D.point z))) ck ko
    subset_closure (compact_slice D ck (cq.trans sq) (family_closed hr (D.point z)))
    bc ?_ H (fun n => (hc n).mono cq) (fun n => hop n O (subset_closure.trans cq) ko)
    gs (fun n x h => (fall n x (cq h)).2) ?_ ?_ ⟨z,⟨zc,rfl⟩,start⟩
  · rintro y ⟨_,hy⟩ ⟨_,hb⟩
    obtain ⟨_,⟨x,hx,rfl⟩,hxy⟩ := sat_iff.mp hb
    exact hx.1.2 (gem _ hx.1.1 (Eq.trans hxy hy) hx.2)
  · rintro n x ⟨hx,hg⟩ hl
    exact ⟨⟨(stay n x (cq hx)).1,(gs n x hx).mpr hg⟩,
      gem _ hx hg (lt_trans (lp n x (cq hx)) hl).le⟩
  · intro n x hx ho hl
    refine ⟨(stay n x (cq hx)).1,sat_iff.mpr ⟨D.point x,?_,(leq n x (cq hx)).symm⟩⟩
    exact ⟨x,⟨⟨hx,ho⟩,(lt_trans (lp n x (cq hx)) hl).le⟩,rfl⟩

theorem minimal_end (he : commonEnds f) {M : Set X} (hm : minimalSet f M)
    {z : X} (hz : z ∈ M) : ends f z 1 = M := by
  have h := (ends_subset_orbitClosure z 1).trans
    (closure_minimal (hm.1.2.2 z hz) hm.1.2.1)
  exact h.antisymm (hm.2 (he z).1.1 h)

theorem single_vertical {D : Disc f} {M : Set X} (hd : good D M)
    {u v : P} (hu : u ∈ plate) (hv : v ∈ plate) (hm : D.point u ∈ M)
    (hx : u.1 = v.1) (h : M ⊆ closure (orbit f (D.point v))) : v = u := by
  by_contra hn
  obtain ⟨A,ha,B,hb,dis⟩ := hd.2 u hu hm v hv hx hn
  obtain ⟨_,hp,t,rfl⟩ := mem_closure_iff_nhds.mp (h hm) A ha
  apply Set.disjoint_left.mp (dis _ hp) _ (mem_of_mem_nhds hb)
  exact ⟨-t,by change f.T (-t) (f.T t (D.point v)) = D.point v; rw [← f.add,show -t+t = 0 by ring,f.zero]⟩

theorem symmetric_interval {A : Set ℝ} (ha : A ∈ 𝓝 (0 : ℝ)) :
    ∃ a : ℝ, 0 < a ∧ Icc (-a) a ⊆ A := by
  obtain ⟨r,hr,h⟩ := Metric.mem_nhds_iff.mp ha
  refine ⟨r/2,by linarith,fun x hx => h ?_⟩
  rw [Metric.mem_ball,Real.dist_eq,sub_zero]
  exact lt_of_le_of_lt (abs_le.mpr hx) (by linarith)

theorem rect_mem {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    rect a b ∈ 𝓝 (0 : P) :=
  prod_mem_nhds (Icc_mem_nhds (by linarith : -a < 0) ha)
    (Icc_mem_nhds (by linarith : -b < 0) hb)

theorem rect_int {x : P} {a b : ℝ} (hl : -a < x.1) (hr : x.1 < a) (hy : |x.2| < b) :
    x ∈ interior (rect a b) :=
  mem_interior_iff_mem_nhds.mpr (prod_mem_nhds (Icc_mem_nhds hl hr)
    (Icc_mem_nhds (abs_lt.mp hy).1 (abs_lt.mp hy).2))

theorem thin_rect (he : commonEnds f) (hr : closedRelation f) {M : Set X}
    (hm : minimalSet f M) {D : Disc f} (hd : good D M)
    {W : Set P} (hw : W ∈ 𝓝 (0 : P)) (sw : W ⊆ plate) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ rect a b ⊆ W ∧
      ∀ᶠ z in 𝓝 (0 : P), ∀ q ∈ rect a b, D.point q ∈ family f (D.point z) → |q.2| < b := by
  obtain ⟨U,hu,V,hv,hs⟩ := mem_nhds_prod_iff.mp hw
  obtain ⟨b,hb,sb⟩ := symmetric_interval hv
  let L := (plate ∩ D.point ⁻¹' family f (D.point 0)) ∩ {x : P | b ≤ |x.2|}
  have kl : IsCompact L :=
    (compact_slice D (isCompact_closedBall _ _) (fun _ h => h)
      (family_closed hr (D.point 0))).inter_right (isClosed_le continuous_const continuous_snd.abs)
  have miss : (0 : ℝ) ∉ Prod.fst '' L := by
    rintro ⟨q,⟨⟨hq,hq'⟩,hy⟩,eq⟩
    change ends f (D.point q) 1 = ends f (D.point 0) 1 at hq'
    rw [minimal_end he hm hd.1.1] at hq'
    have eq0 := single_vertical hd (Metric.mem_closedBall_self zero_le_one) hq hd.1.1
      eq.symm (hq' ▸ ends_subset_orbitClosure (f := f) (D.point q) 1)
    rw [eq0] at hy
    exact (not_le.mpr hb) (by simpa using hy)
  obtain ⟨a,ha,sa⟩ := symmetric_interval
    (inter_mem hu ((kl.image continuous_fst).isClosed.isOpen_compl.mem_nhds miss))
  have sq : rect a b ⊆ W := fun _ h => hs ⟨(sa h.1).1,sb h.2⟩
  refine ⟨a,b,ha,hb,sq,?_⟩
  let C := rect a b ∩ {x : P | b ≤ |x.2|}
  have kc : IsCompact C := (isCompact_Icc.prod isCompact_Icc).inter_right
    (isClosed_le continuous_const continuous_snd.abs)
  have sub : C ⊆ largeDisk := fun _ h => plate_large (sw (sq h.1))
  have cc := sat_closed hr (kc.image_of_continuousOn (D.cont.mono sub)).isClosed
  have out : D.point 0 ∈ (sat f (D.point '' C))ᶜ := by
    intro hx
    obtain ⟨_,⟨q,⟨hq,hy⟩,rfl⟩,h'⟩ := sat_iff.mp hx
    exact (sa hq.1).2 ⟨q,⟨⟨sw (sq hq),h'⟩,hy⟩,rfl⟩
  have ct := D.cont.continuousAt (Metric.ball_mem_nhds 0 (by norm_num : (0:ℝ) < 2))
  filter_upwards [ct.eventually (cc.isOpen_compl.mem_nhds out)] with z hz
  intro q hq hg
  exact lt_of_not_ge (fun h => hz (sat_iff.mpr ⟨_,⟨q,⟨hq,h⟩,rfl⟩,hg⟩))

theorem reaches (hr : closedRelation f) {D : Disc f} {d : ℝ} (hd : d = 1 ∨ d = -1)
    (hm : orderedMaps D d) :
    ∃ A ∈ 𝓝 (0 : P), A ⊆ plate ∧ ∀ a b : ℝ, 0 < a → 0 < b → rect a b ⊆ A →
      ∀ᶠ z in 𝓝 (0 : P), (∀ q ∈ rect a b, D.point q ∈ family f (D.point z) → |q.2| < b) →
        ∃ q ∈ connectedComponentIn (rect a b ∩ D.point ⁻¹' family f (D.point z)) z,
          d*q.1 ≤ -a := by
  obtain ⟨A,ha,_,sa,H,hH,lim⟩ := hm
  refine ⟨A,ha,sa.trans inner_plate,?_⟩
  intro a b pa pb sub
  have pos : d * 0 < a/2 := by rw [mul_zero]; linarith
  obtain ⟨N,hN⟩ := ((lim.const_mul d).eventually_lt_const pos).exists
  have near : ∀ᶠ z in 𝓝 (0:P), d * (H N z).1 < a/2 := by
    have hc := (hH N).1.continuousAt ha
    exact ((continuous_const.continuousAt.mul
      (continuous_fst.continuousAt.comp hc))).eventually_lt continuous_const.continuousAt hN
  filter_upwards [near,rect_mem pa pb] with z hz hq
  intro hv
  refine motion_edge hr D (Q := rect a b) (isCompact_Icc.prod isCompact_Icc)
    (sub.trans (sa.trans inner_plate)) z hq (u := fun x => d*x.1)
    (continuous_const.mul continuous_fst) (b := -a) (c := a/2) ?_
    (fun n => H (N+n)) (fun n => (hH _).1.mono sub)
    (fun n O hO => (hH _).2.1 O (hO.trans sub))
    (fun n q h => ⟨((hH _).2.2 q (sub h)).1, ((hH _).2.2 q (sub h)).2.1⟩)
    (fun n q h => ((hH (N+n)).2.2 q (sub h)).2.2) hz
  intro x hx hg hl hu
  apply rect_int _ _ (hv _ hx hg)
  · rcases hd with rfl | rfl <;> linarith
  · rcases hd with rfl | rfl <;> linarith

theorem horizontal (he : commonEnds f) (hr : closedRelation f) {M : Set X}
    (hm : minimalSet f M) (D : Disc f) (hd : good D M)
    (hp : orderedMaps D 1) (hn : orderedMaps D (-1)) : spans D := by
  intro W hw
  obtain ⟨A,ha,sa,lp⟩ := reaches hr (Or.inl rfl) hp
  obtain ⟨B,hb,_,ln⟩ := reaches hr (Or.inr rfl) hn
  obtain ⟨a,b,pa,pb,sub,vert⟩ := thin_rect he hr hm hd
    (inter_mem (inter_mem hw ha) hb) (fun _ h => sa h.1.2)
  have qa : rect a b ⊆ A := fun _ h => (sub h).1.2
  have qb : rect a b ⊆ B := fun _ h => (sub h).2
  refine ⟨a,b,pa,pb,fun _ h => (sub h).1.1,?_⟩
  filter_upwards [vert,lp a b pa pb qa,ln a b pa pb qb,rect_mem pa pb] with z hz h1 h2 hq
  let S := rect a b ∩ D.point ⁻¹' family f (D.point z)
  have zs : z ∈ S := ⟨hq,rfl⟩
  have ks : IsCompact S := compact_slice D (isCompact_Icc.prod isCompact_Icc)
    (qa.trans sa) (family_closed hr _)
  have kc : IsCompact (connectedComponentIn S z) := by
    have : CompactSpace S := isCompact_iff_compactSpace.mp ks
    rw [connectedComponentIn_eq_image zs]
    exact isClosed_connectedComponent.isCompact.image continuous_subtype_val
  have inc := connectedComponentIn_subset S z
  refine ⟨_,kc,isConnected_connectedComponentIn_iff.mpr zs, mem_connectedComponentIn zs,
    fun q h => (inc h).1, fun q h => ⟨(inc h).2,hz _ (inc h).1 (inc h).2⟩,?_,?_⟩
  · obtain ⟨q,hq',hl⟩ := h1 hz
    exact ⟨q,hq',le_antisymm (by linarith) (inc hq').1.1.1⟩
  · obtain ⟨q,hq',hl⟩ := h2 hz
    exact ⟨q,hq',le_antisymm (inc hq').1.1.2 (by linarith)⟩

section

open scoped unitInterval

theorem logAgreement {Y : Type} [TopologicalSpace Y] [PreconnectedSpace Y]
    {u v : Y → ℂ} (hu : Continuous u) (hv : Continuous v)
    (h : ∀ x, Complex.exp (u x) = Complex.exp (v x))
    (x : Y) (he : u x = v x) : u = v :=
  Complex.isCoveringMap_exp.eq_of_comp_eq hu hv (funext fun a => Subtype.ext (h a)) x he

theorem logCross {Y : Type} [TopologicalSpace Y] [PreconnectedSpace Y]
    (g : I × Y → ℂ) (hg : Continuous g) (hn : ∀ p, g p ≠ 0)
    (l r : Y) (hl : ∀ t, 0 < (g (t,l)).re) (hr : ∀ t, (g (t,r)).re < 0)
    (hb : ∀ y, (g (0,y)).im < 0) (ht : ∀ y, 0 < (g (1,y)).im) : False := by
  let H : C(I × Y, {z : ℂ // z ≠ 0}) := ⟨_,hg.subtype_mk hn⟩
  let L : C(Y,ℂ) := ⟨_,(hg.comp (Continuous.prodMk_right (0:I))).clog
    (fun y => Or.inr (hb y).ne)⟩
  have h0 : ∀ y, H (0,y) = ⟨(L y).exp, (L y).exp_ne_zero⟩ :=
    fun y => Subtype.ext (Complex.exp_log (hn (0,y))).symm
  let F := Complex.isCoveringMap_exp.liftHomotopy H L h0
  have ef : ∀ p, (F p).exp = g p := fun p => congrArg Subtype.val
    (congrFun (Complex.isCoveringMap_exp.liftHomotopy_lifts H L h0) p)
  have f0 : ∀ y, F (0,y) = Complex.log (g (0,y)) :=
    Complex.isCoveringMap_exp.liftHomotopy_zero H L h0
  have left : (fun t => F (t,l)) = fun t => Complex.log (g (t,l)) :=
    logAgreement (F.continuous.comp (Continuous.prodMk_left l))
      ((hg.comp (Continuous.prodMk_left l)).clog (fun t => Or.inl (hl t)))
      (fun t => (ef (t,l)).trans (Complex.exp_log (hn (t,l))).symm) 0 (f0 l)
  have top : (fun y => F (1,y)) = fun y => Complex.log (g (1,y)) :=
    logAgreement (F.continuous.comp (Continuous.prodMk_right (1:I)))
      ((hg.comp (Continuous.prodMk_right (1:I))).clog (fun y => Or.inr (ht y).ne'))
      (fun y => (ef (1,y)).trans (Complex.exp_log (hn (1,y))).symm) l (congrFun left 1)
  have lo : (F (0,r)).im ≤ 0 := by
    rw [f0,Complex.log_im]
    exact (Complex.arg_neg_iff.mpr (hb r)).le
  have hi : 0 ≤ (F (1,r)).im := by
    rw [show F (1,r) = _ from congrFun top r,Complex.log_im]
    exact Complex.arg_nonneg_iff.mpr (ht r).le
  obtain ⟨t,he⟩ := intermediate_value_univ (0:I) 1
    (Complex.continuous_im.comp (F.continuous.comp (Continuous.prodMk_left r))) ⟨lo,hi⟩
  change (F (t,r)).im = 0 at he
  have neg := hr t
  rw [← ef,Complex.exp_re,he,Real.cos_zero,mul_one] at neg
  exact (Real.exp_pos _).not_gt neg

def asComplex (p : P) : ℂ := ⟨p.1,p.2⟩

theorem asComplex_cont : Continuous asComplex := by
  have h : asComplex = fun p : P => (p.1 : ℂ) + p.2 * Complex.I := by
    funext p
    exact Complex.mk_eq_add_mul_I _ _
  rw [h]
  fun_prop

theorem noCrossing {a b : ℝ} {C : Set P} (conn : IsPreconnected C)
    (hy : ∀ q ∈ C, |q.2| < b)
    (left : ∃ q ∈ C, q.1 = -a) (right : ∃ q ∈ C, q.1 = a)
    (j : JoinedIn ({q : P | |q.1| < a} \ C) (0,-b) (0,b)) : False := by
  obtain ⟨u,hu,le⟩ := left
  obtain ⟨v,hv,ri⟩ := right
  obtain ⟨γ,hγ⟩ := j
  have : PreconnectedSpace C := isPreconnected_iff_preconnectedSpace.mp conn
  let g := fun x : I × C => asComplex (γ x.1) - asComplex x.2.val
  have cg : Continuous g := (asComplex_cont.comp (γ.continuous.comp continuous_fst)).sub
    (asComplex_cont.comp (continuous_subtype_val.comp continuous_snd))
  refine logCross g cg ?_ ⟨u,hu⟩ ⟨v,hv⟩ ?_ ?_ ?_ ?_
  · rintro ⟨t,x⟩ h
    have e : asComplex (γ t) = asComplex x.val := sub_eq_zero.mp h
    have eq : γ t = x.val := Prod.ext (congrArg Complex.re e) (congrArg Complex.im e)
    exact (hγ t).2 (eq.symm ▸ x.property)
  · intro t
    change 0 < (γ t).1 - u.1
    rw [le]
    exact sub_pos.mpr (abs_lt.mp (hγ t).1).1
  · intro t
    change (γ t).1 - v.1 < 0
    rw [ri]
    exact sub_neg.mpr (abs_lt.mp (hγ t).1).2
  · intro x
    change (γ 0).2 - x.val.2 < 0
    rw [γ.source]
    exact sub_neg.mpr (abs_lt.mp (hy _ x.property)).1
  · intro x
    change 0 < (γ 1).2 - x.val.2
    rw [γ.target]
    exact sub_pos.mpr (abs_lt.mp (hy _ x.property)).2
end

open scoped Classical

def axis (t : ℝ) : P := (0,t)

def color (S : Set P) (x y : P) : Bool :=
  if x ∈ connectedComponentIn S y then true else false

theorem color_same {S K : Set P} (x : P) {y z : P}
    (sub : K ⊆ S) (hy : y ∈ K) (hz : z ∈ K) (hk : IsPreconnected K) :
    color S x y = color S x z := by
  unfold color
  rw [connectedComponentIn_eq (hk.subset_connectedComponentIn hy sub hz)]

theorem color_cont {S : Set P} (op : IsOpen S) (x : P) : ContinuousOn (color S x) S := by
  intro y hy
  apply ContinuousAt.continuousWithinAt
  apply (continuous_const (y := color S x y)).continuousAt.congr_of_eventuallyEq
  filter_upwards [op.connectedComponentIn.mem_nhds (mem_connectedComponentIn hy)] with z hz
  exact color_same _ (connectedComponentIn_subset _ _) hz (mem_connectedComponentIn hy)
    isPreconnected_connectedComponentIn

theorem vertical_connect {S : Set P} {b y t : ℝ}
    (h : ∀ r : ℝ, |r| ≤ b → r ≠ 0 → axis r ∈ S)
    (hy : |y| ≤ b) (ht : |t| ≤ b) (pos : 0 < y ∧ 0 < t ∨ y < 0 ∧ t < 0) :
    ∃ K ⊆ S, axis y ∈ K ∧ axis t ∈ K ∧ IsPreconnected K := by
  have hc : Continuous axis := continuous_const.prodMk continuous_id'
  rcases pos with ⟨py,pt⟩ | ⟨py,pt⟩
  · refine ⟨axis '' Ioc 0 b,?_,⟨y,⟨py,(abs_le.mp hy).2⟩,rfl⟩,
      ⟨t,⟨pt,(abs_le.mp ht).2⟩,rfl⟩,isPreconnected_Ioc.image _ hc.continuousOn⟩
    rintro _ ⟨r,⟨pr,br⟩,rfl⟩
    exact h r (by rwa [abs_of_pos pr]) pr.ne'
  · refine ⟨axis '' Ico (-b) 0,?_,⟨y,⟨(abs_le.mp hy).1,py⟩,rfl⟩,
      ⟨t,⟨(abs_le.mp ht).1,pt⟩,rfl⟩,isPreconnected_Ico.image _ hc.continuousOn⟩
    rintro _ ⟨r,⟨br,pr⟩,rfl⟩
    exact h r (abs_le.mpr ⟨br,by linarith⟩) pr.ne

theorem nearAxis (D : Disc f) (hs : spans D) {F : Set X}
    (h0 : D.point 0 ∈ F)
    (satF : ∀ x y, y ∈ family f x → y ∈ F → x ∈ F)
    {U : Set P} (hu : U ∈ 𝓝 (0:P)) :
    ∃ b : ℝ, 0 < b ∧ (∀ r : ℝ, |r| ≤ b → axis r ∈ U) ∧
      ∀ᶠ z in 𝓝 (0:P), D.point z ∉ F →
        ∃ t : ℝ, |t| < b ∧ t ≠ 0 ∧ ∃ C ⊆ U \ D.point ⁻¹' F,
          z ∈ C ∧ axis t ∈ C ∧ IsPreconnected C := by
  obtain ⟨a,b,pa,pb,sub,hit⟩ := hs U hu
  refine ⟨b,pb,fun r hr => sub ⟨⟨by change -a ≤ 0; linarith,pa.le⟩,abs_le.mp hr⟩,?_⟩
  filter_upwards [hit] with z hz
  intro h
  obtain ⟨C,_,hc,zc,inc,g,⟨l,hl,xl⟩,⟨r,hr,xr⟩⟩ := hz
  obtain ⟨⟨x,t⟩,ht,xt⟩ := hc.2.intermediate_value hl hr continuous_fst.continuousOn
    (show (0:ℝ) ∈ Icc l.1 r.1 from ⟨by linarith,by linarith⟩)
  change x = 0 at xt
  subst x
  have sc : C ⊆ U \ D.point ⁻¹' F :=
    fun q hq => ⟨sub (inc hq),fun hh => h (satF _ _ (g q hq).1 hh)⟩
  refine ⟨t,(g _ ht).2,?_,C,sc,zc,ht,hc.2⟩
  rintro rfl
  exact (sc ht).2 h0

theorem localColors (D : Disc f) (hs : spans D) {F : Set X}
    (h0 : D.point 0 ∈ F) (satF : ∀ x y, y ∈ family f x → y ∈ F → x ∈ F)
    (B : Set P) (nb : B ∈ 𝓝 (0:P)) (op : IsOpen B) (bi : B ⊆ innerDisk)
    (unique : ∀ r, axis r ∈ B → D.point (axis r) ∈ F → r = 0)
    (σ : P → Bool) (cs : ContinuousOn σ (B \ D.point ⁻¹' F))
    (same : ∀ K ⊆ B \ D.point ⁻¹' F, ∀ q ∈ K, ∀ r ∈ K,
      IsPreconnected K → σ q = σ r)
    (sg : ∃ b : ℝ, 0 < b ∧ ∀ t : ℝ, |t| ≤ b → t ≠ 0 →
      σ (axis t) = if 0 < t then true else false) :
    sides D F := by
  obtain ⟨b,pb,sb⟩ := sg
  refine ⟨B,nb,op,bi,σ,cs,?_,?_⟩
  · intro W hw i
    obtain ⟨a,pa,ha⟩ := symmetric_interval
      ((show Continuous axis from continuous_const.prodMk continuous_id').continuousAt
        (x := 0) |>.preimage_mem_nhds (inter_mem hw nb))
    obtain ⟨t,pt,ht⟩ := exists_between (lt_min pa pb)
    have ta := (lt_min_iff.mp ht).1
    have tb := (lt_min_iff.mp ht).2
    have hall : ∀ r : ℝ, |r| ≤ a → r ≠ 0 → axis r ∈ W \ D.point ⁻¹' F := by
      intro r hr pr
      have h := ha (abs_le.mp hr)
      exact ⟨h.1, fun e => pr (unique r h.2 e)⟩
    cases i
    · have hnt : -t ≠ 0 := by linarith
      exact ⟨_,hall (-t) (by simpa [abs_of_pos pt] using ta.le) hnt,
        (sb (-t) (by simpa [abs_of_pos pt] using tb.le) hnt).trans (if_neg (by linarith))⟩
    · exact ⟨_,hall t (by simpa [abs_of_pos pt] using ta.le) pt.ne',
        (sb t (by simpa [abs_of_pos pt] using tb.le) pt.ne').trans (if_pos pt)⟩
  intro U hu sub
  let W := U ∩ {q : P | |q.2| < b}
  have hw : W ∈ 𝓝 (0:P) := inter_mem hu
    ((isOpen_lt continuous_snd.abs continuous_const).mem_nhds (by simpa using pb))
  have subW : W \ D.point ⁻¹' F ⊆ B \ D.point ⁻¹' F := fun _ h => ⟨sub h.1.1,h.2⟩
  obtain ⟨a,_,ax,hit⟩ := nearAxis D hs h0 satF hw
  obtain ⟨V,hv,hV⟩ := hit.exists_mem
  refine ⟨V,hv,?_⟩
  intro q hq r hr eq
  obtain ⟨t,ta,pt,C,sc,qc,tc,hc⟩ := hV q hq.1 hq.2
  obtain ⟨s,sa,ps,K,sk,rk,ss,hk⟩ := hV r hr.1 hr.2
  have cmp := (same _ (sc.trans subW) _ tc _ qc hc).trans
    (eq.trans (same _ (sk.trans subW) _ rk _ ss hk))
  rw [sb t (sc tc).1.2.le pt,sb s (sk ss).1.2.le ps] at cmp
  have sign : 0 < t ∧ 0 < s ∨ t < 0 ∧ s < 0 := by
    by_cases tpos : 0 < t
    · by_cases spos : 0 < s
      · exact Or.inl ⟨tpos,spos⟩
      · simp [tpos,spos] at cmp
    · by_cases spos : 0 < s
      · simp [tpos,spos] at cmp
      · exact Or.inr ⟨lt_of_le_of_ne (le_of_not_gt tpos) pt,lt_of_le_of_ne (le_of_not_gt spos) ps⟩
  have vert : ∀ y, |y| ≤ a → y ≠ 0 → axis y ∈ W \ D.point ⁻¹' F :=
    fun y hy ny => ⟨ax y hy,fun e => ny (unique y (sub (ax y hy).1) e)⟩
  obtain ⟨J,sj,tj,js,hj⟩ := vertical_connect vert ta.le sa.le sign
  have hj' := hc.union _ tc tj hj
  have sj' : axis s ∈ C ∪ J := Or.inr js
  refine ⟨(C ∪ J) ∪ K,?_,Or.inl (Or.inl qc),Or.inr rk,hj'.union _ sj' ss hk⟩
  intro x hx
  have hh : x ∈ W \ D.point ⁻¹' F :=
    hx.elim (fun h => h.elim (fun t => sc t) (fun t => sj t)) (fun h => sk h)
  exact ⟨hh.1.1,hh.2⟩

theorem twoSides (he : commonEnds f) (hr : closedRelation f) (z : X)
    (D : Disc f) (hd : good D (ends f z 1)) (hs : spans D) : sides D (family f z) := by
  have z0 := minimal_end he (he z).1 hd.1.1
  have h0 : D.point 0 ∈ family f z := z0
  have hi : innerDisk ∈ 𝓝 (0:P) := Metric.ball_mem_nhds 0 zero_lt_one
  obtain ⟨a,b,pa,pb,sub,hit⟩ := hs innerDisk hi
  obtain ⟨C,_,cc,_,_,cin,cl,cr⟩ := hit.self_of_nhds
  let B := innerDisk ∩ {x : P | |x.1| < a}
  let S := B \ D.point ⁻¹' family f z
  have ob : IsOpen B := Metric.isOpen_ball.inter (isOpen_lt continuous_fst.abs continuous_const)
  have sb : B ⊆ innerDisk := inter_subset_left
  have hb : B ∈ 𝓝 (0:P) := ob.mem_nhds ⟨mem_of_mem_nhds hi,by simpa using pa⟩
  have os : IsOpen S :=
    (continuousOn_open_iff ob).mp (D.cont.mono (sb.trans (inner_plate.trans plate_large)))
      _ (family_closed hr z).isOpen_compl
  have only : ∀ r, axis r ∈ B → D.point (axis r) ∈ family f z → r = 0 := by
    intro r hr' hg
    have h : ends f z 1 ⊆ closure (orbit f (D.point (axis r))) := by
      change ends f (D.point (axis r)) 1 = ends f z 1 at hg
      rw [← hg]
      exact ends_subset_orbitClosure _ _
    have e := single_vertical hd (inner_plate (sb (mem_of_mem_nhds hb)))
      (inner_plate (sb hr')) hd.1.1 rfl h
    exact congrArg Prod.snd e
  have half : ∀ r, |r| ≤ b → r ≠ 0 → axis r ∈ S := by
    intro r hr' hn
    have hrb : axis r ∈ B := ⟨sub ⟨⟨by change -a ≤ 0; linarith,pa.le⟩,abs_le.mp hr'⟩,
      by simpa [axis] using pa⟩
    exact ⟨hrb,fun e => hn (only r hrb e)⟩
  have top := half b (by simp [abs_of_pos pb]) pb.ne'
  have bot := half (-b) (by simp [abs_of_pos pb]) (by linarith)
  have diff : axis b ∉ connectedComponentIn S (axis (-b)) := by
    intro hh
    have path := os.connectedComponentIn.isConnected_iff_isPathConnected.mp
      (isConnected_connectedComponentIn_iff.mpr bot)
    refine noCrossing cc.2 (fun q h => (cin q h).2) cl cr
      ((path.joinedIn _ (mem_connectedComponentIn bot) _ hh).mono ?_)
    intro q hq
    have mem := connectedComponentIn_subset _ _ hq
    refine ⟨mem.1.2,fun hc => mem.2 ?_⟩
    exact Eq.trans (cin q hc).1 z0
  refine localColors D hs h0 ?_ B hb ob sb only (color S (axis b)) (color_cont os _)
    (fun _ h _ hq _ hr' => color_same _ h hq hr') ⟨b,pb,?_⟩
  · intro x y hxy hy
    exact Eq.trans (Eq.symm hxy) hy
  intro t ht hn
  split_ifs with pt
  · obtain ⟨K,hk,kt,kb,hp⟩ := vertical_connect half ht
      (show |b| ≤ b by simp [abs_of_pos pb]) (Or.inl ⟨pt,pb⟩)
    exact if_pos (hp.subset_connectedComponentIn kt hk kb)
  · obtain ⟨K,hk,kt,kb,hp⟩ := vertical_connect half ht
      (show |-b| ≤ b by simp [abs_of_pos pb]) (Or.inr ⟨lt_of_le_of_ne (le_of_not_gt pt) hn,by linarith⟩)
    rw [color_same (axis b) hk kt kb hp]
    exact if_neg diff

def Track.restrict {D : Disc f} {A B C : Set P} (R : Track D A B) (h : C ⊆ A) :
    Track D C B :=
  ⟨R.time,R.map,R.ct.mono h,R.cm.mono h,fun _ hx => R.into (h hx),fun x hx => R.eq x (h hx)⟩

def Track.follow {D : Disc f} {A B C L : Set P} (R : Track D A B) (S : Track D C B)
    (a : L ⊆ A) (b : MapsTo R.map L C) : Track D L B where
  time x := S.time (R.map x) + R.time x
  map x := S.map (R.map x)
  ct := (S.ct.comp' (R.cm.mono a) b).add (R.ct.mono a)
  cm := S.cm.comp' (R.cm.mono a) b
  into := fun _ hx => S.into (b hx)
  eq x hx := by rw [f.add,R.eq x (a hx),S.eq _ (b hx)]

structure Lens (D : Disc f) (z : X) where
  L : Set P
  B : Set P
  A : Set P
  W : Set P
  nb : L ∈ 𝓝 (0:P)
  op : IsOpen L
  pc : IsPreconnected L
  lb : L ⊆ B
  ba : B ⊆ A
  aw : A ⊆ W
  wi : W ⊆ largeDisk
  sign : P → Bool
  cs : ContinuousOn sign (W \ D.point ⁻¹' family f z)
  witness : Bool → P
  hw : ∀ b, witness b ∈ L ∧ D.point (witness b) ∉ family f z ∧ sign (witness b) = b
  bridge : ∀ q ∈ B \ D.point ⁻¹' family f z, ∀ r ∈ B \ D.point ⁻¹' family f z,
    sign q = sign r → ∃ K ⊆ A \ D.point ⁻¹' family f z, q ∈ K ∧ r ∈ K ∧ IsPreconnected K
  extend : ∀ u ∈ L, ∀ v ∈ L, ∀ t, f.T t (D.point u) = D.point v →
    ∃ R : Track D A W, R.time u = t ∧ MapsTo R.map L B

theorem makeLens {D : Disc f} {z : X} (ht : smallReturns D)
    (hs : sides D (family f z)) : Nonempty (Lens D z) := by
  obtain ⟨W,hw,_,sw,sign,cs,wit,h⟩ := hs
  obtain ⟨A,ha,_,_,aw,ret⟩ := ht W hw
  obtain ⟨V,hv,bridge⟩ := h A ha aw
  let B := V ∩ A
  obtain ⟨L,hl,op,pc,lb,ext⟩ := ht B (inter_mem hv ha)
  have ba : B ⊆ A := inter_subset_right
  have la := lb.trans ba
  have wi := sw.trans (inner_plate.trans plate_large)
  have ai := aw.trans wi
  choose w hwit using wit L hl
  refine ⟨⟨L,B,A,W,hl,op,pc,lb,ba,aw,wi,sign,cs,w,
    fun i => ⟨(hwit i).1.1,(hwit i).1.2,(hwit i).2⟩,?_,?_⟩⟩
  · exact fun q hq r hr => bridge q ⟨hq.1.1,hq.2⟩ r ⟨hr.1.1,hr.2⟩
  intro u hu v hv t e
  obtain ⟨R,hR⟩ := track_exists ai wi ret (la hu) (la hv) e
  obtain ⟨S,hS⟩ := track_exists (la.trans ai) (ba.trans ai) ext hu hv e
  refine ⟨R,hR,fun q hq => ?_⟩
  have eq : R.map q = S.map q :=
    (track_unique wi (ba.trans ai) pc (R.restrict la) S hu (hR.trans hS.symm) q hq).2
  rw [eq]
  exact S.into hq

namespace Lens

variable {D : Disc f} {z : X} (l : Lens D z)

theorem la : l.L ⊆ l.A := l.lb.trans l.ba

theorem li : l.L ⊆ largeDisk := l.la.trans (l.aw.trans l.wi)

def chooseTrack (u : P) (t : ℝ) : Track D l.A l.W := by
  classical
  exact if h : ∃ R : Track D l.A l.W, R.time u = t ∧ MapsTo R.map l.L l.B then
    h.choose else ⟨fun _ => 0,id,continuousOn_const,continuousOn_id,fun _ hx => l.aw hx,
      fun _ _ => f.zero _⟩

theorem chosen {u v : P} {t : ℝ} (hu : u ∈ l.L) (hv : v ∈ l.L)
    (e : f.T t (D.point u) = D.point v) :
    (l.chooseTrack u t).time u = t ∧ MapsTo (l.chooseTrack u t).map l.L l.B ∧
      (l.chooseTrack u t).map u = v := by
  have h := l.extend _ hu _ hv t e
  have hh : (l.chooseTrack u t).time u = t ∧ MapsTo (l.chooseTrack u t).map l.L l.B := by
    unfold chooseTrack
    rw [dif_pos h]
    exact h.choose_spec
  refine ⟨hh.1,hh.2,?_⟩
  have he := (l.chooseTrack u t).eq u (l.la hu)
  rw [hh.1] at he
  exact (D.spacing (l.wi ((l.chooseTrack u t).into (l.la hu))) (l.li hv) he e
    (by simpa using D.pos)).2

def act (u : P) (t : ℝ) (i : Bool) :=
  l.sign ((l.chooseTrack u t).map (l.witness i))

theorem transport (R : Track D l.A l.W) {q : P} (hq : q ∈ l.B)
    (ho : D.point q ∉ family f z) :
    l.sign (R.map (l.witness (l.sign q))) = l.sign (R.map q) := by
  obtain ⟨a,b,c⟩ := l.hw (l.sign q)
  obtain ⟨K,sub,hk,hq',pc⟩ := l.bridge _ ⟨l.lb a,b⟩ q ⟨hq,ho⟩ c
  have sa : K ⊆ l.A := fun _ h => (sub h).1
  have incl : MapsTo R.map K (l.W \ D.point ⁻¹' family f z) := by
    intro x hx
    refine ⟨R.into (sa hx),fun hy => (sub hx).2 ?_⟩
    apply (family_shift z _ (R.time x)).mp
    rw [R.eq x (sa hx)]
    exact hy
  exact pc.constant (l.cs.comp (R.cm.mono sa) incl) hk hq'

theorem act_sign {u v : P} {t : ℝ} (hu : u ∈ l.L) (hv : v ∈ l.L)
    (e : f.T t (D.point u) = D.point v) (ho : D.point u ∉ family f z) :
    l.act u t (l.sign u) = l.sign v := by
  unfold act
  rw [l.transport _ (l.lb hu) ho,(l.chosen hu hv e).2.2]

theorem act_zero {u : P} (hu : u ∈ l.L) (i : Bool) : l.act u 0 i = i := by
  let I : Track D l.L l.W := ⟨fun _ => 0,id,continuousOn_const,continuousOn_id,
    fun _ hx => l.aw (l.la hx),fun _ _ => f.zero _⟩
  have eq := track_unique l.wi l.wi l.pc ((l.chooseTrack u 0).restrict l.la) I hu
    (l.chosen hu hu (f.zero _)).1 _ (l.hw i).1
  exact (congrArg l.sign eq.2).trans (l.hw i).2.2

theorem act_comp {u v w : P} {t s : ℝ} (hu : u ∈ l.L) (hv : v ∈ l.L) (hw : w ∈ l.L)
    (e : f.T t (D.point u) = D.point v) (k : f.T s (D.point v) = D.point w)
    (i : Bool) : l.act v s (l.act u t i) = l.act u (s+t) i := by
  let R := l.chooseTrack u t
  let S := l.chooseTrack v s
  let J := l.chooseTrack u (s+t)
  obtain ⟨tr,sr,r⟩ := l.chosen hu hv e
  have ts := (l.chosen hv hw k).1
  have tj := (l.chosen hu hw (show f.T (s+t) (D.point u) = D.point w by rw [f.add,e,k])).1
  let K := R.follow S l.la (fun _ hx => l.ba (sr hx))
  have tau : K.time u = (J.restrict l.la).time u := by
    change (l.chooseTrack v s).time ((l.chooseTrack u t).map u) +
      (l.chooseTrack u t).time u = (l.chooseTrack u (s+t)).time u
    rw [tr,r,ts,tj]
  have eq := track_unique l.wi l.wi l.pc K (J.restrict l.la) hu tau _ (l.hw i).1
  have out : D.point (R.map (l.witness i)) ∉ family f z := by
    rw [← R.eq _ (l.la (l.hw i).1),family_shift]
    exact (l.hw i).2.1
  exact (l.transport S (sr (l.hw i).1) out).trans (congrArg l.sign eq.2)

theorem act_ne {u v : P} {t : ℝ} (hu : u ∈ l.L) (hv : v ∈ l.L)
    (e : f.T t (D.point u) = D.point v) :
    l.act u t false ≠ l.act u t true := by
  have back : f.T (-t) (D.point v) = D.point u := by
    rw [← e,← f.add,show -t+t = 0 by ring,f.zero]
  intro h
  have a := congrArg (l.act v (-t)) h
  rw [l.act_comp hu hv hu e back,l.act_comp hu hv hu e back,
    show -t+t = 0 by ring,l.act_zero hu,l.act_zero hu] at a
  contradiction

def perm (u : P) (t : ℝ) : Equiv.Perm Bool := Equiv.swap false (l.act u t false)

theorem perm_apply {u v : P} {t : ℝ} (hu : u ∈ l.L) (hv : v ∈ l.L)
    (e : f.T t (D.point u) = D.point v) (i : Bool) : l.perm u t i = l.act u t i := by
  have ne := l.act_ne hu hv e
  unfold perm
  cases i
  · exact Equiv.swap_apply_left _ _
  · rw [Equiv.swap_apply_def]
    cases x : l.act u t false <;> cases y : l.act u t true <;> simp [x,y] at ne ⊢

theorem perm_loc {x : X} {p : X → P} {τ : X → ℝ}
    (cp : ContinuousAt p x) (ct : ContinuousAt τ x)
    (hit : ∀ᶠ y in 𝓝 x, p y ∈ l.L ∧ f.T (τ y) (D.point (p y)) ∈ D.point '' l.L) :
    ∀ᶠ y in 𝓝 x, l.perm (p y) (τ y) = l.perm (p x) (τ x) := by
  obtain ⟨hu,v,hv,e⟩ := hit.self_of_nhds
  let R := l.chooseTrack (p x) (τ x)
  have hR : R.time (p x) = τ x := (l.chosen hu hv e.symm).1
  have ca : ContinuousAt (fun y => R.time (p y)) x :=
    (R.ct.continuousAt (mem_of_superset (l.op.mem_nhds hu) l.la)).comp cp
  have sm : ∀ᶠ y in 𝓝 x, |R.time (p y) - τ y| < D.width :=
    (ca.sub ct).abs.eventually_lt continuous_const.continuousAt (by
      change |R.time (p x) - τ x| < D.width
      rw [hR,sub_self,abs_zero]
      exact D.pos)
  filter_upwards [hit,sm] with y hy hs
  obtain ⟨hpy,w,hw,ew⟩ := hy
  have eq := (D.spacing (l.wi (R.into (l.la hpy))) (l.li hw)
    (R.eq _ (l.la hpy)) ew.symm hs).1
  let S := l.chooseTrack (p y) (τ y)
  have eq' : R.time (p y) = S.time (p y) := eq.trans (l.chosen hpy hw ew.symm).1.symm
  have c := track_unique l.wi l.wi l.pc (R.restrict l.la) (S.restrict l.la) hpy eq'
    _ (l.hw false).1
  exact congrArg (fun q => Equiv.swap false (l.sign q)) c.2.symm

end Lens

namespace Lens

variable {D : Disc f} {z : X} (l : Lens D z)

def band := Ioo (-D.width) D.width ×ˢ l.L

def patch (s : ℝ) := f.T s ⁻¹' (D.tube '' l.band)

def coordAt (s : ℝ) (x : X) := (D.tube.symm (f.T s x)).2

def delay (s : ℝ) (x : X) := s - (D.tube.symm (f.T s x)).1

theorem shift_cont (f : Motion) (s : ℝ) : Continuous (f.T s) :=
  f.cont.comp (continuous_const.prodMk continuous_id')

theorem band_sub : l.band ⊆ D.tube.source := by
  rw [D.src]
  exact fun _ h => ⟨h.1,l.li h.2⟩

theorem band_open : IsOpen (D.tube '' l.band) :=
  (D.tube.isOpen_image_iff_of_subset_source l.band_sub).mpr (isOpen_Ioo.prod l.op)

theorem patch_open (s : ℝ) : IsOpen (l.patch s) :=
  l.band_open.preimage (shift_cont f s)

theorem patch_zero : l.patch 0 = D.tube '' l.band := by
  ext x
  change f.T 0 x ∈ D.tube '' l.band ↔ x ∈ D.tube '' l.band
  rw [f.zero]

theorem patch_connected : IsPreconnected (l.patch 0) := by
  rw [l.patch_zero]
  exact (isPreconnected_Ioo.prod l.pc).image _ (D.tube.continuousOn.mono l.band_sub)

theorem patch_point {u : P} (hu : u ∈ l.L) : D.point u ∈ l.patch 0 := by
  rw [l.patch_zero]
  exact ⟨(0,u),⟨abs_lt.mp (by simpa using D.pos),hu⟩,
    (D.fig 0 u).trans (f.zero _)⟩

theorem patch_proj {u : P} (hu : u ∈ l.L) : coordAt (D := D) 0 (D.point u) = u := by
  unfold coordAt
  rw [f.zero,(D.hitInv u (l.li hu)).2]

theorem patch_info {s : ℝ} {x : X} (hx : x ∈ l.patch s) :
    coordAt (D := D) s x ∈ l.L ∧ f.T (delay (D := D) s x) x = D.point (coordAt (D := D) s x) ∧
    ContinuousAt (coordAt (D := D) s) x ∧ ContinuousAt (delay (D := D) s) x := by
  obtain ⟨⟨t,q⟩,hq,e⟩ := hx
  have cp := (D.tube.continuousAt_symm (e ▸ D.tube.map_source (l.band_sub hq) :
    f.T s x ∈ D.tube.target)).comp (shift_cont f s).continuousAt
  have eq : D.tube.symm (f.T s x) = (t,q) := by rw [← e,D.tube.left_inv (l.band_sub hq)]
  refine ⟨by unfold coordAt; rw [eq]; exact hq.2,?_,cp.snd,continuous_const.continuousAt.sub cp.fst⟩
  unfold delay coordAt
  rw [eq]
  change f.T (s-t) x = D.point q
  rw [D.fig] at e
  rw [show s-t = -t+s by ring,f.add,← e,← f.add,show -t+t = 0 by ring,f.zero]

theorem link {s t : ℝ} {x : X} (hx : x ∈ l.patch s) (hy : x ∈ l.patch t) :
    f.T (delay (D := D) t x - delay (D := D) s x) (D.point (coordAt (D := D) s x)) =
      D.point (coordAt (D := D) t x) := by
  rw [← (l.patch_info hx).2.1, ← f.add, sub_add_cancel,(l.patch_info hy).2.1]

theorem patch_cover (hd : good D (ends f z 1)) {x : X} (hx : x ∈ family f z) :
    ∃ t, x ∈ l.patch t := by
  have hm : D.point 0 ∈ ends f x 1 := by
    change ends f x 1 = ends f z 1 at hx
    rw [hx]
    exact hd.1.1
  have hz := l.patch_point (mem_of_mem_nhds l.nb)
  rw [l.patch_zero] at hz
  obtain ⟨_,ht,t,rfl⟩ := mem_closure_iff_nhds.mp (ends_subset_orbitClosure x 1 hm)
    _ (l.band_open.mem_nhds hz)
  exact ⟨t,ht⟩

def coverSet : Option ℝ → Set X
  | none => (family f z)ᶜ
  | some s => l.patch s

def label : Option ℝ → X → Bool
  | none, _ => false
  | some s, x => l.sign (coordAt (D := D) s x)

def trans : Option ℝ → Option ℝ → X → Equiv.Perm Bool
  | some s, some t, x => l.perm (coordAt (D := D) s x)
      (delay (D := D) t x - delay (D := D) s x)
  | i, j, x => Equiv.swap (l.label i x) (l.label j x)

theorem coverOpen (hr : closedRelation f) : ∀ i, IsOpen (l.coverSet i)
  | none => (family_closed hr z).isOpen_compl
  | some s => l.patch_open s

theorem label_near (hr : closedRelation f) {x : X} (hx : x ∉ family f z) (i : Option ℝ)
    (hi : x ∈ l.coverSet i) : ∀ᶠ y in 𝓝 x, l.label i y = l.label i x := by
  cases i with
  | none => exact Eventually.of_forall fun _ => rfl
  | some s =>
    obtain ⟨hu,e,cp,_⟩ := l.patch_info (s := s) hi
    have hv : D.point (coordAt (D := D) s x) ∉ family f z := by
      rw [← e,family_shift]
      exact hx
    have openPart : l.L \ D.point ⁻¹' family f z ∈ 𝓝 (coordAt (D := D) s x) := by
      exact inter_mem (l.op.mem_nhds hu)
        ((D.cont.continuousAt (Metric.isOpen_ball.mem_nhds (l.li hu))).preimage_mem_nhds
          ((family_closed hr z).isOpen_compl.mem_nhds hv))
    have sc := l.cs.continuousAt (mem_of_superset openPart
      (show l.L \ D.point ⁻¹' family f z ⊆ l.W \ D.point ⁻¹' family f z from
        fun _ h => ⟨l.aw (l.la h.1),h.2⟩))
    exact (sc.comp cp).preimage_mem_nhds
      ((isOpen_discrete {l.sign (coordAt (D := D) s x)}).mem_nhds (by rfl))

theorem label_trans {x : X} (hx : x ∉ family f z) (i j : Option ℝ)
    (hi : x ∈ l.coverSet i) (hj : x ∈ l.coverSet j) :
    l.trans i j x (l.label i x) = l.label j x := by
  cases i with
  | none => exact Equiv.swap_apply_left _ _
  | some s =>
    cases j with
    | none => exact Equiv.swap_apply_left _ _
    | some t =>
      have a := (l.patch_info (s := s) hi)
      have b := (l.patch_info (s := t) hj)
      have e := l.link (s := s) (t := t) hi hj
      have hv : D.point (coordAt (D := D) s x) ∉ family f z := by
        rw [← a.2.1,family_shift]
        exact hx
      exact (l.perm_apply a.1 b.1 e _).trans (l.act_sign a.1 b.1 e hv)

theorem bool_perm_eq (a b : Equiv.Perm Bool) (i : Bool) (h : a i = b i) : a = b := by
  apply Equiv.ext
  intro j
  by_cases e : i = j
  · exact e ▸ h
  have x : a i ≠ a j := fun t => e (a.injective t)
  have y : a i ≠ b j := fun t => e (b.injective (h.symm.trans t))
  revert x y
  cases a i <;> cases a j <;> cases b j <;> decide +kernel

theorem trans_loc (hr : closedRelation f) (i j : Option ℝ) (x : X)
    (hi : x ∈ l.coverSet i) (hj : x ∈ l.coverSet j) :
    ∀ᶠ y in 𝓝 x, l.trans i j y = l.trans i j x := by
  by_cases hx : x ∈ family f z
  · cases i with
    | none => exact False.elim (hi hx)
    | some s =>
      cases j with
      | none => exact False.elim (hj hx)
      | some t =>
        have a := l.patch_info (s := s) hi
        have b := l.patch_info (s := t) hj
        apply l.perm_loc a.2.2.1 (b.2.2.2.sub a.2.2.2)
        filter_upwards [(l.patch_open s).mem_nhds hi,(l.patch_open t).mem_nhds hj]
          with y sy ty
        exact ⟨(l.patch_info sy).1,_,(l.patch_info ty).1,(l.link sy ty).symm⟩
  filter_upwards [(l.coverOpen hr i).mem_nhds hi,(l.coverOpen hr j).mem_nhds hj,
    (family_closed hr z).isOpen_compl.mem_nhds hx,
    l.label_near hr hx i hi,l.label_near hr hx j hj] with y hyi hyj hy ei ej
  apply bool_perm_eq _ _ (l.label i x)
  calc
    _ = l.trans i j y (l.label i y) := congrArg _ ei.symm
    _ = l.label j y := l.label_trans hy i j hyi hyj
    _ = _ := ej.trans (l.label_trans hx i j hi hj).symm

theorem trans_coc (i j k : Option ℝ) (x : X)
    (hi : x ∈ l.coverSet i) (hj : x ∈ l.coverSet j) (hk : x ∈ l.coverSet k) (b : Bool) :
    l.trans j k x (l.trans i j x b) = l.trans i k x b := by
  by_cases hx : x ∈ family f z
  · cases i with
    | none => exact False.elim (hi hx)
    | some s =>
      cases j with
      | none => exact False.elim (hj hx)
      | some t =>
        cases k with
        | none => exact False.elim (hk hx)
        | some u =>
          have h1 := (l.patch_info (s := s) hi).1
          have h2 := (l.patch_info (s := t) hj).1
          have h3 := (l.patch_info (s := u) hk).1
          have p := l.link (s := s) (t := t) hi hj
          have q := l.link (s := t) (t := u) hj hk
          have r := l.link (s := s) (t := u) hi hk
          simp only [trans,l.perm_apply h1 h2 p,l.perm_apply h2 h3 q,l.perm_apply h1 h3 r,
            l.act_comp h1 h2 h3 p q]
          congr 1
          ring
  have eq : (l.trans i j x).trans (l.trans j k x) = l.trans i k x := by
    apply bool_perm_eq _ _ (l.label i x)
    rw [Equiv.trans_apply,l.label_trans hx i j hi hj,l.label_trans hx j k hj hk,
      l.label_trans hx i k hi hk]
  exact DFunLike.congr_fun eq b

def signCover (hr : closedRelation f) (hd : good D (ends f z 1)) : Signs where
  I := Option ℝ
  U := l.coverSet
  op := l.coverOpen hr
  cover x := by
    by_cases h : x ∈ family f z
    · obtain ⟨t,ht⟩ := l.patch_cover hd h
      exact ⟨some t,ht⟩
    exact ⟨none,h⟩
  g := l.trans
  loc := l.trans_loc hr
  coc := l.trans_coc

end Lens

theorem obstruction (_he : commonEnds f) (hr : closedRelation f) (z : X)
    (D : Disc f) (hd : good D (ends f z 1)) (ht : smallReturns D)
    (hs : sides D (family f z)) (hp : IsPreconnected (family f z)ᶜ) :
    ∃ s : Signs, ¬trivialSigns s := by
  obtain ⟨l⟩ := makeLens ht hs
  refine ⟨l.signCover hr hd,?_⟩
  rintro ⟨a,ca,gl⟩
  let x := fun i => D.point (l.witness i)
  have mem : ∀ i, x i ∈ l.patch 0 := fun i => l.patch_point (l.hw i).1
  have out : ∀ i, x i ∈ (family f z)ᶜ := fun i => (l.hw i).2.1
  have link : ∀ i, Equiv.swap i false (a (some 0) (x i)) = a none (x i) := by
    intro i
    have e := gl (some 0) none (x i) (mem i) (out i)
    change Equiv.swap (l.sign (Lens.coordAt (D := D) 0 (D.point (l.witness i)))) false
      (a (some 0) (x i)) = a none (x i) at e
    rwa [l.patch_proj (l.hw i).1,(l.hw i).2.2] at e
  have h := link true
  rw [l.patch_connected.constant (ca (some 0)) (mem true) (mem false),
    hp.constant (ca none) (out true) (out false),← link false] at h
  revert h
  cases a (some 0) (x false) <;> simp

abbrev Space3 := EuclideanSpace ℝ (Fin 3)

theorem chartLift {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z] {p : Y → Z}
    (h : IsCoveringMap p) (G : X → Z) (cG : Continuous G) (e : OpenPartialHomeomorph X Space3) (he : e.target = univ)
    (a : X) (ha : a ∈ e.source) (y : Y) (hy : p y = G a) :
    ∃ F : X → Y, ContinuousOn F e.source ∧ F a = y ∧ ∀ x ∈ e.source, p (F x) = G x := by
  have ci : Continuous e.symm := continuousOn_univ.mp (he ▸ e.continuousOn_symm)
  let g : C(Space3,Z) := ⟨_,cG.comp ci⟩
  have hw : p y = g (e a) := hy.trans (congrArg G (e.left_inv ha).symm)
  obtain ⟨L,⟨ly,eq⟩,_⟩ := h.existsUnique_continuousMap_lifts g (e a) y hw
  exact ⟨L ∘ e,L.continuous.comp_continuousOn e.continuousOn,ly,
    fun x hx => (congrFun eq (e x)).trans (congrArg G (e.left_inv hx))⟩

theorem sphereLiftMap {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z] {p : Y → Z}
    (h : IsCoveringMap p) (G : X → Z) (cG : Continuous G) (hp : Function.Surjective p) :
    ∃ F : X → Y, Continuous F ∧ ∀ x, p (F x) = G x := by
  classical
  have : Fact (Module.finrank ℝ E = 3 + 1) := ⟨by
    rw [← Module.finrank_mul_finrank ℝ ℂ E, Complex.finrank_real_complex,
      finrank_euclideanSpace_fin]⟩
  have : ConnectedSpace X := sphereFacts.1
  obtain ⟨v⟩ := (inferInstance : Nonempty X)
  let e := stereographic' 3 v
  let d := stereographic' 3 (-v)
  have es : e.source = {v}ᶜ := stereographic'_source v
  have ds : d.source = {-v}ᶜ := stereographic'_source (-v)
  have et : e.target = univ := stereographic'_target v
  have dt : d.target = univ := stereographic'_target (-v)
  have vn : v ≠ -v := ne_neg_of_mem_unit_sphere ℝ v
  have cov : e.source ∪ d.source = univ := by
    rw [es,ds]
    ext x
    change (x ≠ v ∨ x ≠ -v) ↔ True
    exact iff_true_intro (or_iff_not_imp_left.mpr (fun hx h => vn ((not_not.mp hx).symm.trans h)))
  let S := ({e (-v)}ᶜ : Set Space3)
  have con : IsConnected S := isConnected_compl_singleton_of_one_lt_rank
    (Module.one_lt_rank_of_one_lt_finrank (by rw [finrank_euclideanSpace_fin]; norm_num)) _
  have : PreconnectedSpace S := isPreconnected_iff_preconnectedSpace.mp con.2
  have ee : -v ∈ e.source := by rw [es]; exact vn.symm
  have dom : ∀ a : S, e.symm a.val ∈ e.source ∩ d.source := by
    intro a
    have tar : a.val ∈ e.target := by rw [et]; trivial
    refine ⟨e.map_target tar,?_⟩
    rw [ds]
    intro eq
    change e.symm a.val = -v at eq
    exact a.property ((e.right_inv tar).symm.trans (congrArg e eq))
  obtain ⟨x,hx⟩ := con.1
  let b : S := ⟨x,hx⟩
  obtain ⟨y,hy⟩ := hp (G (e.symm b.val))
  obtain ⟨L,cl,ly,lp⟩ := chartLift h G cG e et _ (dom b).1 y hy
  obtain ⟨R,cr,ry,rp⟩ := chartLift h G cG d dt _ (dom b).2 y hy
  let g := fun a : S => e.symm a.val
  have cg : Continuous g :=
    (continuousOn_univ.mp (et ▸ e.continuousOn_symm)).comp continuous_subtype_val
  have eq : L ∘ g = R ∘ g := h.eq_of_comp_eq
    (cl.comp_continuous cg (fun a => (dom a).1))
    (cr.comp_continuous cg (fun a => (dom a).2))
    (funext fun a => (lp _ (dom a).1).trans (rp _ (dom a).2).symm) b (ly.trans ry.symm)
  have agree : ∀ x ∈ e.source, x ∈ d.source → L x = R x := by
    intro w hw hd
    have hneq : e w ∈ S := by
      rw [ds] at hd
      exact fun a => hd (e.injOn hw ee a)
    have same : L (e.symm (e w)) = R (e.symm (e w)) := congrFun eq ⟨e w,hneq⟩
    rwa [e.left_inv hw] at same
  let F := fun w => if w ∈ e.source then L w else R w
  have cf : ContinuousOn F e.source := cl.congr (fun _ hw => if_pos hw)
  have rf : ContinuousOn F d.source := by
    apply cr.congr
    intro w hw
    unfold F
    split_ifs with he
    · exact agree w he hw
    · rfl
  refine ⟨F,continuousOn_univ.mp (cov ▸ cf.union_of_isOpen rf e.open_source d.open_source),?_⟩
  intro w
  have uw : w ∈ e.source ∪ d.source := by rw [cov]; trivial
  unfold F
  split_ifs with he
  · exact lp _ he
  · exact rp _ (uw.resolve_left he)

theorem sphereLift {Y : Type} [TopologicalSpace Y] {p : Y → X}
    (h : IsCoveringMap p) (hp : Function.Surjective p) :
    ∃ F : X → Y, Continuous F ∧ ∀ x, p (F x) = x :=
  sphereLiftMap h id continuous_id hp

def Signs.bundle (s : Signs) : FiberBundleCore s.I X Bool where
  baseSet := s.U
  isOpen_baseSet := s.op
  indexAt x := (s.cover x).choose
  mem_baseSet_at x := (s.cover x).choose_spec
  coordChange i j x := s.g i j x
  coordChange_self i x hx b := (s.g i i x).injective (s.coc i i i x hx hx hx b)
  continuousOn_coordChange := by
    intro i j a ha
    apply ContinuousAt.continuousWithinAt
    apply ((continuous_const (y := s.g i j a.1 a.2)).continuousAt).congr_of_eventuallyEq
    filter_upwards [continuous_fst.continuousAt.eventually (s.loc i j a.1 ha.1.1 ha.1.2),
      continuous_snd.continuousAt.preimage_mem_nhds
        ((isOpen_discrete {a.2}).mem_nhds (by rfl))] with y he hy
    change y.2 = a.2 at hy
    change s.g i j y.1 = _ at he
    rw [he,hy]
  coordChange_comp i j k x hx b := s.coc i j k x hx.1.1 hx.1.2 hx.2 b

theorem signsTrivial (s : Signs) : trivialSigns s := by
  let Z := s.bundle
  have cov : IsCoveringMap Z.proj :=
    IsCoveringMap.mk Z.proj (fun _ => Bool) Z.localTrivAt Z.mem_localTrivAt_baseSet
  have sur : Function.Surjective Z.proj := fun x => ⟨⟨x,false⟩,rfl⟩
  obtain ⟨L,cl,pl⟩ := sphereLift cov sur
  refine ⟨fun i x => (Z.localTriv i (L x)).2,?_,?_⟩
  · intro i
    apply ContinuousOn.snd
    refine (Z.localTriv i).continuousOn.comp cl.continuousOn ?_
    intro x hx
    apply (Z.mem_localTriv_source i _).mpr
    change Z.proj (L x) ∈ s.U i
    rwa [pl]
  · intro i j x hi hj
    have e : (L x).1 = x := pl x
    dsimp only
    rw [Z.localTriv_apply,Z.localTriv_apply]
    change s.g i j x (s.g (Z.indexAt (L x).1) i (L x).1 (L x).2) =
      s.g (Z.indexAt (L x).1) j (L x).1 (L x).2
    generalize hb : (show Bool from (L x).2) = b
    rw [e]
    exact s.coc _ _ _ _ (Z.mem_baseSet_at x) hi hj _

section

open scoped ComplexConjugate

def phase (t : ℝ) := Complex.exp (t * Complex.I)

theorem phase_norm (t : ℝ) : ‖phase t‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

theorem phase_ne (t : ℝ) : phase t ≠ 0 := Complex.exp_ne_zero _

theorem phase_add (s t : ℝ) : phase (s+t) = phase s * phase t := by
  unfold phase
  rw [Complex.ofReal_add,add_mul,Complex.exp_add]

theorem phase_zero : phase 0 = 1 := by simp [phase]

theorem phase_cont : Continuous phase := by unfold phase; fun_prop

theorem unit_norm (x : X) : ‖x.val‖ = 1 := by
  simpa only [Metric.mem_sphere,dist_zero_right] using x.property

def rot (t : ℝ) (x : X) : X :=
  ⟨phase t • x.val,by rw [Metric.mem_sphere,dist_zero_right,norm_smul,unit_norm,phase_norm,one_mul]⟩

theorem rot_zero (x : X) : rot 0 x = x := by
  apply Subtype.ext
  change phase 0 • x.val = x.val
  rw [phase_zero,one_smul]

theorem rot_add (s t : ℝ) (x : X) : rot (s+t) x = rot s (rot t x) := by
  apply Subtype.ext
  change phase (s+t) • x.val = phase s • phase t • x.val
  rw [phase_add,mul_smul]

theorem rot_period (x : X) : rot (2*Real.pi) x = x := by
  apply Subtype.ext
  change phase (2*Real.pi) • x.val = x.val
  unfold phase
  rw [Complex.ofReal_mul,Complex.ofReal_ofNat,Complex.exp_two_pi_mul_I,one_smul]

theorem rot_cont (s : ℝ) : Continuous (rot s) :=
  ((continuous_const (y := phase s)).smul (show Continuous (fun x : X => x.val) from continuous_subtype_val)).subtype_mk _

theorem rot_path (x : X) : Continuous (fun t => rot t x) :=
  (phase_cont.smul continuous_const).subtype_mk _

theorem no_weight_four (g : X → ℂ) (cg : Continuous g) (ng : ∀ x, g x ≠ 0)
    (eq : ∀ s x, g (rot s x) = phase (4*s) * g x) : False := by
  let G := fun x => (⟨g x,ng x⟩ : {z : ℂ // z ≠ 0})
  obtain ⟨L,cl,el⟩ := sphereLiftMap Complex.isCoveringMap_exp G (cg.subtype_mk ng)
    (fun z => ⟨Complex.log z.val,Subtype.ext (Complex.exp_log z.property)⟩)
  have e : ∀ x, Complex.exp (L x) = g x := fun x => congrArg Subtype.val (el x)
  have : ConnectedSpace X := sphereFacts.1
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  let a := fun s => L (rot s x)
  let b := fun s : ℝ => (↑(4*s : ℝ) : ℂ) * Complex.I + L x
  have same : a = b := by
    apply logAgreement (show Continuous a from cl.comp (rot_path x)) (show Continuous b by unfold b; fun_prop) _ 0
    · simp [a,b,rot_zero]
    · intro s
      unfold a b
      rw [e,eq,Complex.exp_add,e]
      rfl
  have bad := congrFun same (2*Real.pi)
  unfold a b at bad
  rw [rot_period] at bad
  have ne : (↑(4*(2*Real.pi) : ℝ) : ℂ) * Complex.I ≠ 0 := by
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity)) Complex.I_ne_zero
  exact ne (add_right_cancel (bad.symm.trans (zero_add _).symm))

def straight (d : X → ℂ) (x : X) :=
  ∀ s t : ℝ, phase (-4*s) * d (rot s x) * conj (d (rot t x)) =
    phase (-4*t) * d (rot t x) * conj (d (rot s x))

theorem varies (d : X → ℂ) (cd : Continuous d)
    (reg : ∀ x, ∃ t, d (rot t x) ≠ 0) : ∃ x, ¬straight d x := by
  by_contra! allStraight
  choose t ht using reg
  let u := fun s x => phase (-4*s) * d (rot s x) / conj (d (rot s x))
  let g := fun x => u (t x) x
  have aux : ∀ x s, d (rot s x) ≠ 0 → g x = u s x := by
    intro x s hs
    apply (div_eq_div_iff (by simpa using ht x : conj (d (rot (t x) x)) ≠ 0)
      (by simpa using hs : conj (d (rot s x)) ≠ 0)).mpr
    exact allStraight x _ _
  have cg : Continuous g := by
    apply continuous_iff_continuousAt.mpr
    intro x
    have h := (cd.comp (rot_cont (t x))).continuousAt (x := x)
    have cu : ContinuousAt (u (t x)) x :=
      (continuousAt_const.mul h).div (Complex.continuous_conj.continuousAt.comp h)
        (by simpa using ht x : conj (d (rot (t x) x)) ≠ 0)
    apply cu.congr_of_eventuallyEq
    filter_upwards [h.eventually_ne (ht x)] with y hy
    exact aux _ _ hy
  have ng : ∀ x, g x ≠ 0 := fun x =>
    div_ne_zero (mul_ne_zero (phase_ne _) (ht x)) (by simpa using ht x)
  apply no_weight_four g cg ng
  intro s x
  have e : rot (t x - s) (rot s x) = rot (t x) x := by rw [← rot_add,sub_add_cancel]
  rw [aux (rot s x) (t x - s) (by rw [e]; exact ht x)]
  change u (t x - s) (rot s x) = phase (4*s) * u (t x) x
  unfold u
  rw [e,show -4*(t x-s) = 4*s + -4*t x by ring,phase_add]
  ring

end

section

open scoped ComplexConjugate

def wedge (x y : E) : ℂ := x 0 * y 1 - x 1 * y 0

def speed (V : E → E) (p : X) := wedge p.val (V p.val)

theorem wedge_zero {p : X} {y : E} (hz : wedge p.val y = 0) :
    ∃ c : ℂ, y = c • p.val := by
  have eq := sub_eq_zero.mp hz
  by_cases h : p.val 0 = 0
  · have h1 : p.val 1 ≠ 0 := by
      intro hn
      have e : p.val = 0 := by
        apply PiLp.ext
        intro i
        fin_cases i
        · exact h
        · exact hn
      have n := unit_norm p
      rw [e,norm_zero] at n
      exact zero_ne_one n
    refine ⟨y 1 / p.val 1,?_⟩
    apply PiLp.ext
    intro i
    change y i = y 1 / p.val 1 * p.val i
    fin_cases i
    · change y 0 = _ * p.val 0
      rw [h,mul_zero]
      change p.val 0 * y 1 = p.val 1 * y 0 at eq
      rw [h,zero_mul] at eq
      exact (mul_eq_zero.mp eq.symm).resolve_left h1
    · exact (div_mul_cancel₀ _ h1).symm
  refine ⟨y 0 / p.val 0,?_⟩
  apply PiLp.ext
  intro i
  change y i = y 0 / p.val 0 * p.val i
  fin_cases i
  · exact (div_mul_cancel₀ _ h).symm
  · change y 1 = _ * p.val 1
    change p.val 0 * y 1 = p.val 1 * y 0 at eq
    field_simp
    linear_combination eq

theorem wedge_avoid (f : Motion) (x : X) {t : ℝ} (ht : t ≠ 0) :
    wedge x.val (f.T t x).val ≠ 0 := by
  intro h
  obtain ⟨c,hc⟩ := wedge_zero h
  have n := unit_norm (f.T t x)
  rw [hc,norm_smul,unit_norm,mul_one] at n
  exact f.avoid _ _ c ht n hc

theorem tangent_of_motion {V : E → E}
    (der : ∀ t z, HasDerivAt (fun s => (f.T s z : E)) (V (f.T t z)) t) (x : X) :
    (inner ℂ x.val (V x.val)).re = 0 := by
  have e : ∀ p : X, inner ℂ p.val p.val = 1 := by
    intro p
    rw [inner_self_eq_norm_sq_to_K,unit_norm]
    norm_num
  have h := HasDerivAt.inner ℂ (der 0 x) (der 0 x)
  simp only [e,f.zero] at h
  have d := h.unique (hasDerivAt_const _ _)
  rw [← inner_conj_symm (V x.val) x.val] at d
  have r := congrArg Complex.re d
  simp only [Complex.add_re,Complex.conj_re,Complex.zero_re] at r
  linarith

theorem vertical_formula {V : E → E} {x : X}
    (h : speed V x = 0) (hr : (inner ℂ x.val (V x.val)).re = 0) :
    V x.val = ((inner ℂ x.val (V x.val)).im * Complex.I) • x.val := by
  obtain ⟨c,hc⟩ := wedge_zero h
  have e : inner ℂ x.val (V x.val) = c := by
    rw [hc,inner_smul_right,inner_self_eq_norm_sq_to_K,unit_norm]
    norm_num
  have eq := Complex.re_add_im (inner ℂ x.val (V x.val))
  rw [hr,Complex.ofReal_zero,zero_add] at eq
  rw [eq,e]
  exact hc

theorem unique_curve {V : E → E} {x : X}
    (cv : ContDiffAt ℝ 1 V x.val)
    (der : ∀ t z, HasDerivAt (fun s => (f.T s z : E)) (V (f.T t z)) t)
    {g : ℝ → E} (g0 : g 0 = x.val)
    (dg : ∀ᶠ t in 𝓝 (0:ℝ), HasDerivAt g (V (g t)) t) :
    ∀ᶠ t in 𝓝 (0:ℝ), (f.T t x).val = g t := by
  obtain ⟨K,S,ns,lip⟩ := cv.exists_lipschitzOnWith
  have ga := dg.self_of_nhds.continuousAt
  have fa := (der 0 x).continuousAt
  apply ODE_solution_unique_of_eventually (v := fun _ => V) (s := fun _ => S)
    (Eventually.of_forall fun _ => lip)
  · filter_upwards [fa.eventually_mem (by rw [f.zero]; exact ns : S ∈ 𝓝 (f.T 0 x).val)]
      with t ht
    exact ⟨der t x,ht⟩
  · exact dg.and (ga.eventually_mem (by rw [g0]; exact ns))
  · rw [f.zero,g0]

theorem no_vertical {V : E → E} (hv : AnalyticOnNhd ℝ V (Metric.sphere (0:E) 1))
    (der : ∀ t z, HasDerivAt (fun s => (f.T s z : E)) (V (f.T t z)) t)
    (x : X) : ∃ t, speed V (rot t x) ≠ 0 := by
  by_contra! vert
  let p := fun t => (rot t x).val
  let a := fun t => (inner ℂ (p t) (V (p t))).im
  have p0 : p 0 = x.val := congrArg Subtype.val (rot_zero x)
  have cv : ContDiffAt ℝ 1 V x.val := (hv _ x.property).contDiffAt
  have cp : ContDiffAt ℝ 1 p 0 := by
    change ContDiffAt ℝ 1 (fun t : ℝ => Complex.exp (t * Complex.I) • x.val) 0
    exact (Complex.ofRealCLM.contDiff.contDiffAt.mul contDiffAt_const).cexp.smul contDiffAt_const
  have ca : ContDiffAt ℝ 1 a 0 :=
    Complex.imCLM.contDiff.contDiffAt.comp 0 (cp.inner ℂ
      ((show ContDiffAt ℝ 1 V (p 0) by rw [p0]; exact cv).comp 0 cp))
  obtain ⟨b,b0,r,hr,db⟩ := ca.exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀ 0
  let g := fun t => p (b t)
  have g0 : g 0 = x.val := by unfold g; rw [b0,p0]
  have dg : ∀ᶠ t in 𝓝 (0:ℝ), HasDerivAt g (V (g t)) t := by
    filter_upwards [Ioo_mem_nhds (show 0-r < 0 by linarith) (show 0 < 0+r by linarith)] with t ht
    have d := (((db t ht).ofReal_comp.mul_const Complex.I).cexp).smul_const x.val
    have e : V (g t) = (phase (b t) * ((a (b t) : ℂ)*Complex.I)) • x.val := by
      rw [mul_comm,mul_smul]
      exact vertical_formula (vert _) (tangent_of_motion der _)
    rw [e]
    exact d
  have ev := unique_curve cv der g0 dg
  obtain ⟨t,ht,lt⟩ := (ev.filter_mono nhdsWithin_le_nhds |>.and
    (self_mem_nhdsWithin : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t)).exists
  exact f.avoid t x _ lt.ne' (phase_norm (b t)) ht

end

section
open scoped ContDiff ComplexConjugate

def pr (i : Fin 2) : E →L[ℝ] ℂ := PiLp.proj 2 (fun _ : Fin 2 => ℂ) i

def base (c : ℂ) (x : X) := c * (x.val 1 / x.val 0)

def velocity (V : E → E) (c : ℂ) (x : X) :=
  c * (speed V x / (x.val 0)^2)

theorem base_cont (c : ℂ) {x : X} (hx : x.val 0 ≠ 0) : ContinuousAt (base c) x :=
  continuousAt_const.mul ((((pr 1).continuous.comp continuous_subtype_val).continuousAt).div
    ((pr 0).continuous.comp continuous_subtype_val).continuousAt hx)

theorem smooth_speed {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {V : E → E} (hv : AnalyticOnNhd ℝ V (Metric.sphere (0:E) 1))
    {g : Y → X} {y : Y} (h : ContDiffAt ℝ ω (fun t => (g t).val) y) :
    ContDiffAt ℝ ω (fun t => speed V (g t)) y := by
  have v := ((hv _ (g y).property).contDiffAt (n := ω)).comp y h
  exact (((pr 0).contDiff.contDiffAt.comp y h).mul ((pr 1).contDiff.contDiffAt.comp y v)).sub
    (((pr 1).contDiff.contDiffAt.comp y h).mul ((pr 0).contDiff.contDiffAt.comp y v))

theorem speed_cont {V : E → E} (hv : AnalyticOnNhd ℝ V (Metric.sphere (0:E) 1)) :
    Continuous (speed V) := by
  have v : Continuous (fun x : X => V x.val) := hv.continuousOn.domRestrict
  have p : Continuous (fun x : X => x.val) := continuous_subtype_val
  exact (((pr 0).continuous.comp p).mul ((pr 1).continuous.comp v)).sub
    (((pr 1).continuous.comp p).mul ((pr 0).continuous.comp v))

theorem velocity_cont {V : E → E} (hv : AnalyticOnNhd ℝ V (Metric.sphere (0:E) 1))
    (c : ℂ) {x : X} (hx : x.val 0 ≠ 0) : ContinuousAt (velocity V c) x :=
  continuousAt_const.mul ((speed_cont hv).continuousAt.div
    (((pr 0).continuous.comp continuous_subtype_val).continuousAt.pow 2) (pow_ne_zero _ hx))

theorem base_deriv {V : E → E}
    (der : ∀ t z, HasDerivAt (fun s => (f.T s z : E)) (V (f.T t z)) t)
    (c : ℂ) {t : ℝ} {z : X} (hx : (f.T t z).val 0 ≠ 0) :
    HasDerivAt (fun s => base c (f.T s z)) (velocity V c (f.T t z)) t := by
  have d := fun i => (pr i).hasFDerivAt.comp_hasDerivAt t (der t z)
  have e : speed V (f.T t z) =
      pr 1 (V (f.T t z)) * pr 0 (f.T t z).val - pr 1 (f.T t z).val * pr 0 (V (f.T t z)) := by
    unfold speed wedge
    rw [mul_comm ((f.T t z).val 0)]
    rfl
  unfold velocity
  rw [e]
  exact ((d 1).div (d 0) hx).const_mul c

theorem base_wedge {c : ℂ} (hc : c ≠ 0) {x y : X} (hx : x.val 0 ≠ 0)
    (hy : y.val 0 ≠ 0) (e : base c x = base c y) : wedge x.val y.val = 0 := by
  have h := (div_eq_div_iff hx hy).mp (mul_left_cancel₀ hc e)
  unfold wedge
  rw [h,mul_comm]
  exact sub_self _

theorem base_inj {c : ℂ} (hc : c ≠ 0) {s t : ℝ} {z : X}
    (hs : (f.T s z).val 0 ≠ 0) (ht : (f.T t z).val 0 ≠ 0)
    (e : base c (f.T s z) = base c (f.T t z)) : s = t := by
  by_contra ne
  apply wedge_avoid f (f.T s z) (sub_ne_zero.mpr (Ne.symm ne))
  rw [← f.add,sub_add_cancel]
  exact base_wedge hc hs ht e

def ray (w : ℂ) : E := !₂[(1:ℂ),0] + w • !₂[(0:ℂ),1]

theorem ray_zero (w : ℂ) : ray w 0 = 1 := by
  change (1:ℂ) + w * 0 = 1
  ring

theorem ray_one (w : ℂ) : ray w 1 = w := by
  change (0:ℂ) + w * 1 = w
  ring

theorem ray_ne (w : ℂ) : ray w ≠ 0 := by
  intro h
  have e := ray_zero w
  rw [h] at e
  exact zero_ne_one e

def liftBase (w : ℂ) : X :=
  ⟨NormedSpace.normalize (ray w),by
    rw [Metric.mem_sphere,dist_zero_right,NormedSpace.norm_normalize (ray_ne w)]⟩

theorem lift_coord (w : ℂ) (i : Fin 2) :
    (liftBase w).val i = (↑(‖ray w‖⁻¹) : ℂ) * ray w i := Complex.real_smul

theorem lift_ne (w : ℂ) : (liftBase w).val 0 ≠ 0 := by
  rw [lift_coord,ray_zero,mul_one]
  exact Complex.ofReal_ne_zero.mpr (inv_ne_zero (norm_ne_zero_iff.mpr (ray_ne _)))

theorem base_lift (c w : ℂ) : base c (liftBase w) = c*w := by
  have h := lift_ne w
  rw [lift_coord,ray_zero,mul_one] at h
  unfold base
  rw [lift_coord,lift_coord,ray_zero,ray_one,mul_one]
  rw [mul_div_cancel_left₀ _ h]

theorem rot_coord (t : ℝ) (x : X) (i : Fin 2) :
    (rot t x).val i = phase t * x.val i := rfl

theorem rot_ne (t : ℝ) {x : X} (hx : x.val 0 ≠ 0) : (rot t x).val 0 ≠ 0 :=
  mul_ne_zero (phase_ne t) hx

theorem base_rot (c : ℂ) (t : ℝ) (x : X) : base c (rot t x) = base c x := by
  unfold base
  rw [rot_coord,rot_coord,mul_div_mul_left _ _ (phase_ne _)]

theorem same_base {c : ℂ} (hc : c ≠ 0) {x y : X} (hx : x.val 0 ≠ 0) (hy : y.val 0 ≠ 0)
    (e : base c x = base c y) : ∃ t, rot t x = y := by
  obtain ⟨a,ha⟩ := wedge_zero (base_wedge hc hx hy e)
  have n := unit_norm y
  rw [ha,norm_smul,unit_norm,mul_one] at n
  have h : a ∈ range phase := by
    unfold phase
    rw [Complex.range_exp_mul_I,Metric.mem_sphere,dist_zero_right,n]
  obtain ⟨t,rfl⟩ := h
  exact ⟨t,Subtype.ext ha.symm⟩

theorem lift_smooth (w : ℂ) : ContDiffAt ℝ ω (fun z => (liftBase z).val) w := by
  have h : ContDiffAt ℝ ω ray w := contDiffAt_const.add (contDiffAt_id.smul contDiffAt_const)
  exact ((h.norm ℂ (ray_ne _)).inv (norm_ne_zero_iff.mpr (ray_ne _))).smul h

theorem straight_rot {d : X → ℂ} {x : X} (h : straight d x) (u : ℝ) :
    straight d (rot u x) := by
  intro s t
  have e := congrArg (fun z => phase (4*u) * z) (h (s+u) (t+u))
  rw [← rot_add,← rot_add]
  rw [← mul_assoc,← mul_assoc,← phase_add,show 4*u + -4*(s+u) = -4*s by ring,
    ← mul_assoc (phase (4*u)),← mul_assoc (phase (4*u)),← phase_add,
    show 4*u + -4*(t+u) = -4*t by ring] at e
  exact e

end

section
open scoped ContDiff ComplexConjugate

def sectionPt (c : ℂ) (u v : ℝ) : X := liftBase ((u + v * Complex.I) / c)

theorem section_ne (c : ℂ) (u v : ℝ) : (sectionPt c u v).val 0 ≠ 0 := lift_ne _

theorem section_base {c : ℂ} (hc : c ≠ 0) (u v : ℝ) :
    base c (sectionPt c u v) = (u:ℂ) + v * Complex.I := by
  unfold sectionPt
  rw [base_lift,mul_div_cancel₀ _ hc]

theorem section_smooth {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (c : ℂ) {u v : Y → ℝ} {y : Y} (hu : ContDiffAt ℝ ω u y) (hv : ContDiffAt ℝ ω v y) :
    ContDiffAt ℝ ω (fun t => (sectionPt c (u t) (v t)).val) y := by
  have cu := Complex.ofRealCLM.contDiff.contDiffAt.comp y hu
  have cv := Complex.ofRealCLM.contDiff.contDiffAt.comp y hv
  have cw : ContDiffAt ℝ ω (fun t => ((u t:ℂ) + v t * Complex.I) / c) y := by
    simp only [div_eq_mul_inv]
    exact (cu.add (cv.mul contDiffAt_const)).mul contDiffAt_const
  exact (lift_smooth _).comp y cw

def testDir (d : X → ℂ) (s t : ℝ) (x : X) :=
  phase (-4*s) * d (rot s x) * conj (d (rot t x))

theorem straight_closed {d : X → ℂ} (cd : Continuous d) : IsClosed {x | straight d x} := by
  have ct : ∀ s t, Continuous (testDir d s t) := fun s t =>
    (continuous_const.mul (cd.comp (rot_cont s))).mul
      (Complex.continuous_conj.comp (cd.comp (rot_cont t)))
  have eq : {x | straight d x} = ⋂ s, ⋂ t, {x | testDir d s t x = testDir d t s x} := by
    ext x
    simp only [mem_ofPred_eq,mem_iInter,straight,testDir]
  rw [eq]
  exact isClosed_iInter fun s => isClosed_iInter fun t => isClosed_eq (ct s t) (ct t s)

theorem test_analytic {V : E → E} (hv : AnalyticOnNhd ℝ V (Metric.sphere (0:E) 1))
    (g : ℝ → X) (hg : ∀ y, ContDiffAt ℝ ω (fun t => (g t).val) y) (s t : ℝ) :
    AnalyticOnNhd ℝ (fun r => testDir (speed V) s t (g r)) univ := by
  intro y _
  have a : ∀ u, ContDiffAt ℝ ω (fun r => speed V (rot u (g r))) y :=
    fun u => smooth_speed hv (g := fun r => rot u (g r)) ((hg y).const_smul (phase u))
  exact ((contDiffAt_const.mul (a s)).mul
    (Complex.conjCLE.contDiff.contDiffAt.comp y (a t))).analyticAt

theorem straight_plane {V : E → E} (hv : AnalyticOnNhd ℝ V (Metric.sphere (0:E) 1))
    {c : ℂ} (hc : c ≠ 0) {l r : ℝ} (lt : l < r)
    (slices : ∀ u ∈ Ioo l r, ∃ v, ∃ᶠ w in 𝓝[≠] v,
      straight (speed V) (sectionPt c u w)) :
    ∀ x : X, x.val 0 ≠ 0 → straight (speed V) x := by
  have rows : ∀ u ∈ Ioo l r, ∀ v, straight (speed V) (sectionPt c u v) := by
    intro u hu v s t
    obtain ⟨a,fre⟩ := slices u hu
    have an := test_analytic hv (sectionPt c u)
      (fun _ => section_smooth c contDiffAt_const contDiffAt_id)
    exact congrFun ((an s t).eq_of_frequently_eq (an t s)
      (fre.mono fun _ h => h s t)) v
  have plane : ∀ u v, straight (speed V) (sectionPt c u v) := by
    intro u v s t
    obtain ⟨a,la,ar⟩ := exists_between lt
    have an := test_analytic hv (fun b => sectionPt c b v)
      (fun _ => section_smooth c contDiffAt_id contDiffAt_const)
    exact congrFun ((an s t).eq_of_eventuallyEq (an t s) (z₀ := a)
      (Eventually.mono (Ioo_mem_nhds la ar) fun b hb => rows b hb v s t)) u
  intro x hx
  obtain ⟨t,ht⟩ := same_base hc (section_ne c (base c x).re (base c x).im) hx
    (by rw [section_base hc,Complex.re_add_im])
  rw [← ht]
  exact straight_rot (plane _ _) _

end

theorem visit_chart {z : X} {A : Set X} (na : A ∈ 𝓝 z) (f : Motion) :
    ∃ s, f.T s z ∈ A ∧ (f.T s z).val 0 ≠ 0 := by
  by_cases h : z.val 0 = 0
  · have ct : Continuous (fun t => f.T t z) := f.cont.comp (continuous_id'.prodMk continuous_const)
    have ev := ct.continuousAt.eventually_mem (show A ∈ 𝓝 (f.T 0 z) by rw [f.zero]; exact na)
    obtain ⟨s,hs,lt⟩ := (ev.filter_mono nhdsWithin_le_nhds |>.and
      (self_mem_nhdsWithin : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t)).exists
    refine ⟨s,hs,fun e => wedge_avoid f z lt.ne' ?_⟩
    simp [wedge,h,e]
  · exact ⟨0,by rw [f.zero]; exact mem_of_mem_nhds na,by rwa [f.zero]⟩

theorem not_straight {V : E → E} (hv : AnalyticOnNhd ℝ V (Metric.sphere (0:E) 1))
    (der : ∀ t z, HasDerivAt (fun s => (f.T s z : E)) (V (f.T t z)) t) :
    ∃ x : X, x.val 0 ≠ 0 ∧ ¬ straight (speed V) x := by
  have cd := speed_cont hv
  obtain ⟨x,hx⟩ := varies _ cd (no_vertical hv der)
  obtain ⟨t,ht,ne⟩ := visit_chart ((straight_closed cd).isOpen_compl.mem_nhds hx) f
  exact ⟨_,ne,ht⟩

def chartSet := {x : X | x.val 0 ≠ 0}

theorem chart_open : IsOpen chartSet :=
  isOpen_ne_fun ((pr 0).continuous.comp continuous_subtype_val) continuous_const

theorem Motion.continuous_time (f : Motion) (x : X) : Continuous (fun t => f.T t x) :=
  f.cont.comp (continuous_id'.prodMk continuous_const)

theorem around_segment {A : Set X} (oa : IsOpen A) {p : X} (hp : p ∈ A) (f : Motion) :
    ∃ b : ℝ, 0 < b ∧ ∀ᶠ x in 𝓝 p, ∀ t ∈ Icc 0 b, f.T t x ∈ A := by
  obtain ⟨S,ns,W,nw,sub⟩ := mem_nhds_prod_iff.mp
    (f.cont.continuousAt.preimage_mem_nhds (x := ((0:ℝ),p))
      (oa.mem_nhds (show f.T 0 p ∈ A by rw [f.zero]; exact hp)))
  obtain ⟨l,r,h,ss⟩ := mem_nhds_iff_exists_Ioo_subset.mp ns
  obtain ⟨b,hb,br⟩ := exists_between h.2
  refine ⟨b,hb,?_⟩
  filter_upwards [nw] with x hx t ht
  exact sub (show (t,x) ∈ S ×ˢ W from ⟨ss ⟨h.1.trans_le ht.1,ht.2.trans_lt br⟩,hx⟩)

theorem section_direction {x y : X} (hx : x ∈ chartSet) (hy : y ∈ chartSet)
    (ne : wedge x.val y.val ≠ 0) :
    ∃ c : ℂ, c ≠ 0 ∧ (base c x).re < (base c y).re := by
  let a := fun x : X => x.val 1 / x.val 0
  have d : a y - a x ≠ 0 := by
    intro h
    exact ne (base_wedge one_ne_zero hx hy (congrArg ((1:ℂ) * ·) (sub_eq_zero.mp h).symm))
  let c := (a y - a x)⁻¹
  have e : base c y - base c x = 1 := by
    change c*a y - c*a x = 1
    rw [← mul_sub]
    exact inv_mul_cancel₀ d
  have eq := congrArg Complex.re e
  rw [Complex.sub_re,Complex.one_re] at eq
  exact ⟨c,inv_ne_zero d,by linarith⟩

theorem late_slice {M : Set X} (hm : minimalSet f M) {p : X} (hp : p ∈ M)
    {A : Set X} (ch : A ⊆ chartSet) {b : ℝ} (pos : 0 < b)
    (seg : ∀ᶠ x in 𝓝 p, ∀ t ∈ Icc 0 b, f.T t x ∈ A)
    {c : ℂ} {u : ℝ} (l : (base c p).re < u) (r : u < (base c (f.T b p)).re) :
    ∀ a : ℝ, ∃ t, a < t ∧ f.T t p ∈ A ∧ (base c (f.T t p)).re = u := by
  intro a
  have h0 : p ∈ A := by simpa only [f.zero] using seg.self_of_nhds 0 ⟨le_rfl,pos.le⟩
  have h1 := seg.self_of_nhds b ⟨pos.le,le_rfl⟩
  have ca := Complex.continuous_re.continuousAt.comp (base_cont c (ch h0))
  have cb := Complex.continuous_re.continuousAt.comp
    ((base_cont c (ch h1)).comp (Disc.shift f b).continuousAt)
  have ev := seg.and ((ca.eventually_lt continuousAt_const l).and
    (continuousAt_const.eventually_lt cb r))
  have recp : p ∈ ends f p 1 := by rw [minimal_recurrence hm hp (Or.inl rfl)]; exact hp
  obtain ⟨s,hs,hx,ll,rr⟩ := near_late recp ev a
  let x := f.T s p
  let g := fun t => (base c (f.T t x)).re
  have cg : ContinuousOn g (Icc 0 b) := by
    apply continuousOn_of_forall_continuousAt
    intro t ht
    exact Complex.continuous_re.continuousAt.comp ((base_cont c (ch (hx _ ht))).comp (f := fun t => f.T t x)
      (f.continuous_time x).continuousAt)
  have gu : u ∈ Icc (g 0) (g b) := ⟨by unfold g; rw [f.zero]; exact ll.le,rr.le⟩
  obtain ⟨t,ht,eq⟩ := intermediate_value_Icc pos.le cg gu
  refine ⟨t+s,by linarith [ht.1],?_⟩
  rw [f.add]
  exact ⟨hx t ht,eq⟩

theorem recurrent_slice {M : Set X} (hm : minimalSet f M) {p : X} (hp : p ∈ M)
    {A : Set X} (ch : closure A ⊆ chartSet) {b : ℝ} (pos : 0 < b)
    (seg : ∀ᶠ x in 𝓝 p, ∀ t ∈ Icc 0 b, f.T t x ∈ A)
    {c : ℂ} (hc : c ≠ 0) {u : ℝ} (l : (base c p).re < u) (r : u < (base c (f.T b p)).re)
    {d : X → ℂ} (h : ∀ x ∈ A, x ∈ M → straight d x) :
    ∃ v, ∃ᶠ w in 𝓝[≠] v, straight d (sectionPt c u w) := by
  let S := {t | f.T t p ∈ A ∧ (base c (f.T t p)).re = u}
  have inf : S.Infinite := by
    intro fin
    obtain ⟨a,ha⟩ := fin.bddAbove
    obtain ⟨t,ht,e⟩ := late_slice hm hp (subset_closure.trans ch) pos seg l r a
    exact ht.not_ge (ha (show t ∈ S from e))
  let v := fun x => (base c x).im
  let g := fun t => v (f.T t p)
  have inj : InjOn g S := by
    intro s hs t ht e
    exact base_inj hc (ch (subset_closure hs.1)) (ch (subset_closure ht.1))
      (Complex.ext (hs.2.trans ht.2.symm) e)
  have cv : ContinuousOn v (closure A) := continuousOn_of_forall_continuousAt
    (fun _ hx => Complex.continuous_im.continuousAt.comp (base_cont c (ch hx)))
  have ks := isClosed_closure.isCompact.image_of_continuousOn cv
  have sub : g '' S ⊆ v '' closure A := by
    rintro _ ⟨t,ht,rfl⟩
    exact ⟨_,subset_closure ht.1,rfl⟩
  obtain ⟨w,_,acc⟩ := ((infinite_image_iff inj).mpr inf).exists_accPt_of_subset_isCompact ks sub
  refine ⟨w,(accPt_iff_frequently_nhdsNE.mp acc).mono ?_⟩
  rintro _ ⟨t,ht,rfl⟩
  have straightT := h _ ht.1 (hm.1.2.2 p hp ⟨t,rfl⟩)
  have eq : base c (f.T t p) = base c (sectionPt c u (g t)) := by
    rw [section_base hc,← ht.2]
    exact (Complex.re_add_im _).symm
  obtain ⟨a,ha⟩ := same_base hc (ch (subset_closure ht.1)) (section_ne _ _ _) eq
  rw [← ha]
  exact straight_rot straightT a

theorem variation_near {M : Set X} (hm : minimalSet f M)
    {V : E → E} (hv : AnalyticOnNhd ℝ V (Metric.sphere (0:E) 1))
    (der : ∀ t z, HasDerivAt (fun s => (f.T s z : E)) (V (f.T t z)) t)
    {U : Set X} (ou : IsOpen U) (meet : (U ∩ M).Nonempty) :
    ∃ x ∈ U ∩ M, x ∈ chartSet ∧ ¬straight (speed V) x := by
  obtain ⟨x,hx,mx⟩ := meet
  obtain ⟨s,hs,ns⟩ := visit_chart (ou.mem_nhds hx) f
  let p := f.T s x
  have mp : p ∈ M := hm.1.2.2 _ mx ⟨s,rfl⟩
  obtain ⟨A,oa,ap,sub⟩ := normal_exists_closure_subset isClosed_singleton (ou.inter chart_open)
    (singleton_subset_iff.mpr (show p ∈ U ∩ chartSet from ⟨hs,ns⟩))
  obtain ⟨b,pos,seg⟩ := around_segment oa (singleton_subset_iff.mp ap) f
  have ch : closure A ⊆ chartSet := sub.trans inter_subset_right
  obtain ⟨c,hc,lt⟩ := section_direction ns
    (ch (subset_closure (seg.self_of_nhds b ⟨pos.le,le_rfl⟩))) (wedge_avoid f p pos.ne')
  by_contra! bad
  obtain ⟨y,hy,ny⟩ := not_straight hv der
  apply ny
  refine straight_plane hv hc lt ?_ y hy
  intro u hu
  apply recurrent_slice hm mp ch pos seg hc hu.1 hu.2
  intro w hw mw
  have h := sub (subset_closure hw)
  exact bad w ⟨h.1,mw⟩ h.2

theorem regular_near {M : Set X} (hm : minimalSet f M)
    {V : E → E} (hv : AnalyticOnNhd ℝ V (Metric.sphere (0:E) 1))
    (der : ∀ t z, HasDerivAt (fun s => (f.T s z : E)) (V (f.T t z)) t)
    {U : Set X} (ou : IsOpen U) (meet : (U ∩ M).Nonempty) :
    ∃ x ∈ U ∩ M, x ∈ chartSet ∧ ¬ straight (speed V) x ∧ speed V x ≠ 0 := by
  obtain ⟨x,⟨ux,mx⟩,nx,ns⟩ := variation_near hm hv der ou meet
  let A := U ∩ chartSet ∩ {y | straight (speed V) y}ᶜ
  have oa : IsOpen A := (ou.inter chart_open).inter (straight_closed (speed_cont hv)).isOpen_compl
  have hx : x ∈ A := ⟨⟨ux,nx⟩,ns⟩
  obtain ⟨l,r,h,sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    ((f.continuous_time x).continuousAt.preimage_mem_nhds
      (oa.mem_nhds (show f.T 0 x ∈ A by rw [f.zero]; exact hx)))
  by_contra! bad
  let g := fun t => base 1 (f.T t x)
  have dz : ∀ t ∈ Ioo l r, HasDerivAt g 0 t := by
    intro t ht
    have a : f.T t x ∈ A := sub ht
    have d := base_deriv der 1 (t := t) (z := x) a.1.2
    have e := bad _ ⟨a.1.1,hm.1.2.2 _ mx ⟨t,rfl⟩⟩ a.1.2 a.2
    simpa [velocity,e,g] using d
  obtain ⟨s,hs,sr⟩ := exists_between h.2
  have si : s ∈ Ioo l r := ⟨h.1.trans hs,sr⟩
  have eq := isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
    (show DifferentiableOn ℝ g (Ioo l r) from
      fun _ ht => (dz _ ht).differentiableAt.differentiableWithinAt)
    (fun _ ht => (dz _ ht).deriv) h si
  exact hs.ne (base_inj one_ne_zero (z := x) (s := 0) (t := s) (sub h).1.2 (sub si).1.2 eq)

section

open scoped ContDiff ComplexConjugate

def vel (V : E → E) (c : ℂ) (x : E) := c * (wedge x (V x) / (x 0)^2)

def slope (V : E → E) (c : ℂ) (x : E) := (vel V c x).im / (vel V c x).re

def region (V : E → E) (c : ℂ) := {x : X | x ∈ chartSet ∧ 0 < (vel V c x.val).re}

theorem region_open {V : E → E} (hv : AnalyticOnNhd ℝ V (Metric.sphere (0:E) 1)) (c : ℂ) :
    IsOpen (region V c) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro x ⟨hx,hv'⟩
  have h : ContinuousAt (fun p : X => (vel V c p.val).re) x :=
    Complex.continuous_re.continuousAt.comp (velocity_cont hv c hx)
  filter_upwards [chart_open.mem_nhds hx,continuousAt_const.eventually_lt h hv'] with y hy lt
  exact ⟨hy,lt⟩

theorem vel_smooth {V : E → E} (hv : AnalyticOnNhd ℝ V (Metric.sphere (0:E) 1))
    (c : ℂ) {x : X} (hx : x ∈ chartSet) : ContDiffAt ℝ ω (vel V c) x.val := by
  have v := (hv _ x.property).contDiffAt (n := ω)
  have a : ContDiffAt ℝ ω (fun p => wedge p (V p)) x.val :=
    ((pr 0).contDiff.contDiffAt.mul ((pr 1).contDiff.contDiffAt.comp _ v)).sub
      ((pr 1).contDiff.contDiffAt.mul ((pr 0).contDiff.contDiffAt.comp _ v))
  have b : ContDiffAt ℝ ω (fun p : E => (p 0)^2) x.val := (pr 0).contDiff.contDiffAt.pow 2
  unfold vel
  simp only [div_eq_mul_inv]
  exact contDiffAt_const.mul (a.mul (b.inv (pow_ne_zero _ hx)))

theorem slope_smooth {V : E → E} (hv : AnalyticOnNhd ℝ V (Metric.sphere (0:E) 1))
    {c : ℂ} {x : X} (hx : x ∈ region V c) : ContDiffAt ℝ ω (slope V c) x.val := by
  have h := vel_smooth hv c hx.1
  exact (Complex.imCLM.contDiff.contDiffAt.comp _ h).div
    (Complex.reCLM.contDiff.contDiffAt.comp _ h) hx.2.ne'

theorem phase_smooth (t : ℝ) : ContDiffAt ℝ ω phase t :=
  (Complex.ofRealCLM.contDiff.contDiffAt.mul contDiffAt_const).cexp

theorem phase_cancel (s : ℝ) : phase (-4*s) * (phase s)^2 = (conj (phase s))^2 := by
  have e : conj (phase s) = phase (-s) := by
    unfold phase
    rw [← Complex.exp_conj,map_mul,Complex.conj_ofReal,Complex.conj_I,Complex.ofReal_neg,
      neg_mul,mul_neg]
  rw [e,sq,sq,← phase_add s s,← phase_add,← phase_add]
  congr 1
  ring

theorem straight_of_form {x : X} {d : X → ℂ} (k : ℂ) (r : ℝ → ℝ)
    (h : ∀ t, d (rot t x) = (phase t)^2 * (r t:ℂ) * k) : straight d x := by
  intro s t
  rw [h,h,map_mul,map_mul,map_pow,Complex.conj_ofReal,map_mul,map_mul,map_pow,Complex.conj_ofReal]
  calc
    _ = (phase (-4*s)*phase s^2) * (r s:ℂ) * k *
        ((conj (phase t))^2 * r t * conj k) := by ring
    _ = (phase (-4*t)*phase t^2) * (r t:ℂ) * k *
        ((conj (phase s))^2 * r s * conj k) := by rw [phase_cancel,phase_cancel]; ring
    _ = _ := by ring

theorem slope_not_constant {V : E → E} (hv : AnalyticOnNhd ℝ V (Metric.sphere (0:E) 1))
    {c : ℂ} (hc : c ≠ 0) {x : X} (hx : x ∈ region V c) (ns : ¬straight (speed V) x) :
    ¬ ∀ᶠ t in 𝓝 (0:ℝ), slope V c (rot t x).val = slope V c x.val := by
  intro fixed
  let v := fun t => vel V c (rot t x).val
  let m := slope V c x.val
  have smooth : ∀ t, ContDiffAt ℝ ω v t := fun t =>
    (vel_smooth hv c (x := rot t x) (rot_ne t hx.1)).comp t (f := fun t => (rot t x).val)
      ((phase_smooth t).smul contDiffAt_const)
  have a1 : AnalyticOnNhd ℝ (fun t => (v t).im) univ :=
    fun t _ => (Complex.imCLM.contDiff.contDiffAt.comp t (smooth t)).analyticAt
  have a2 : AnalyticOnNhd ℝ (fun t => m*(v t).re) univ :=
    fun t _ => (contDiffAt_const.mul
      (Complex.reCLM.contDiff.contDiffAt.comp t (smooth t))).analyticAt
  have eq : (fun t => (v t).im) = fun t => m*(v t).re := by
    apply a1.eq_of_eventuallyEq a2 (z₀ := 0)
    filter_upwards [fixed,(rot_path x).continuousAt.eventually_mem
      ((region_open hv c).mem_nhds (show rot 0 x ∈ region V c by rw [rot_zero]; exact hx))]
      with t ht hr
    exact (div_eq_iff hr.2.ne').mp ht
  apply ns
  let k := (1+(m:ℂ)*Complex.I) * (x.val 0)^2 / c
  apply straight_of_form k (fun t => (v t).re)
  intro t
  have e : v t = ((v t).re : ℂ) * (1+(m:ℂ)*Complex.I) := by
    calc
      _ = ((v t).re : ℂ) + (v t).im * Complex.I := (Complex.re_add_im _).symm
      _ = _ := by rw [show (v t).im = m*(v t).re from congrFun eq t,Complex.ofReal_mul]; ring
  have nz : (rot t x).val 0 ≠ 0 := rot_ne t hx.1
  have h : speed V (rot t x) = v t * ((rot t x).val 0)^2 / c := by
    change speed V (rot t x) = c * (speed V (rot t x) / ((rot t x).val 0)^2) *
      ((rot t x).val 0)^2 / c
    field_simp
  rw [h,rot_coord]
  unfold k
  nth_rw 1 [e]
  ring

theorem nonzero_jet {g : ℝ → ℝ} (hg : AnalyticAt ℝ g 0)
    (ne : ¬ ∀ᶠ t in 𝓝 (0:ℝ), g t = g 0) :
    ∃ n : ℕ, 0 < n ∧ iteratedDeriv n g 0 ≠ 0 := by
  let h := fun t => g t - g 0
  have ah : AnalyticAt ℝ h 0 := hg.sub analyticAt_const
  have nh : analyticOrderAt h 0 ≠ ⊤ := by
    intro e
    exact ne ((analyticOrderAt_eq_top.mp e).mono fun _ he => sub_eq_zero.mp he)
  obtain ⟨n,hn⟩ := ENat.ne_top_iff_exists.mp nh
  have high := ((analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero ah).mp hn.symm).2
  cases n with
  | zero => exact (high (by simp [h])).elim
  | succ n =>
    rw [iteratedDeriv_succ',show deriv h = deriv g from deriv_sub_const_fun (f := g) _] at high
    exact ⟨n+1,Nat.succ_pos _,by rw [iteratedDeriv_succ']; exact high⟩

end

section
open scoped ContDiff

def jet (g : E → ℝ) (n : ℕ) (x : E) :=
  iteratedDeriv n (fun t => g (phase t • x)) 0

theorem jet_shift (g : E → ℝ) (n : ℕ) (x : E) (s : ℝ) :
    jet g n (phase s • x) = iteratedDeriv n (fun t => g (phase t • x)) s := by
  have e : (fun t => g (phase t • phase s • x)) = fun t => g (phase (t+s) • x) := by
    funext t
    rw [phase_add,mul_smul]
  unfold jet
  rw [e,iteratedDeriv_comp_add_const n (fun t => g (phase t • x)) s]
  simp only [zero_add]

theorem jet_succ (g : E → ℝ) (n : ℕ) :
    jet g (n+1) = fun x => deriv (fun t => jet g n (phase t • x)) 0 := by
  funext x
  simp only [jet_shift]
  unfold jet; rw [iteratedDeriv_succ]

theorem jet_smooth {g : E → ℝ} {x : E} (h : ContDiffAt ℝ ω g x) (n : ℕ) :
    ContDiffAt ℝ ω (jet g n) x := by
  induction n with
  | zero =>
    have eq : jet g 0 = g := by funext y; simp [jet,phase_zero]
    rwa [eq]
  | succ n ih =>
    let F := fun y : E => fun t : ℝ => jet g n (phase t • y)
    have cp : ContDiffAt ℝ ω (fun p : E × ℝ => phase p.2 • p.1) (x,0) :=
      ((phase_smooth 0).comp (x,0) (f := Prod.snd) contDiffAt_snd).smul contDiffAt_fst
    have hf : ContDiffAt ℝ ω (Function.uncurry F) (x,0) :=
      (show ContDiffAt ℝ ω (jet g n) (phase 0 • x) by rw [phase_zero,one_smul]; exact ih).comp (x,0) (f := fun p : E × ℝ => phase p.2 • p.1) cp
    have hd : ContDiffAt ℝ ω (fun y => fderiv ℝ (F y) 0) x :=
      ContDiffAt.fderiv (f := F) (g := fun _ => 0) hf contDiffAt_const le_top
    rw [jet_succ]
    exact hd.clm_apply (contDiffAt_const (c := (1:ℝ)))

theorem rolle_step {a b : ℝ} (ha : a < 0) (hb : 0 < b)
    {g : ℝ → ℝ} (cg : ContinuousOn g (Ioo a b))
    {t : ℝ} (ht : t ∈ Ioo a b) (nt : t ≠ 0) (eq : g t = g 0) :
    ∃ s ∈ Ioo a b, s ≠ 0 ∧ deriv g s = 0 := by
  rcases lt_or_gt_of_ne nt with lt|lt
  · have sub : Icc t 0 ⊆ Ioo a b := fun _ h => ⟨ht.1.trans_le h.1,h.2.trans_lt hb⟩
    obtain ⟨s,hs,e⟩ := exists_deriv_eq_zero lt (cg.mono sub) eq
    exact ⟨s,sub ⟨hs.1.le,hs.2.le⟩,hs.2.ne,e⟩
  · have sub : Icc 0 t ⊆ Ioo a b := fun _ h => ⟨ha.trans_le h.1,h.2.trans_lt ht.2⟩
    obtain ⟨s,hs,e⟩ := exists_deriv_eq_zero lt (cg.mono sub) eq.symm
    exact ⟨s,sub ⟨hs.1.le,hs.2.le⟩,hs.1.ne',e⟩

theorem repeated_rolle {a b : ℝ} (ha : a < 0) (hb : 0 < b)
    {g : ℝ → ℝ} (cg : ∀ n, ContinuousOn (iteratedDeriv n g) (Ioo a b))
    {t : ℝ} (ht : t ∈ Ioo a b) (nt : t ≠ 0) (eq : g t = g 0)
    {n : ℕ} (pos : 0 < n) (van : ∀ i, 0 < i → i < n → iteratedDeriv i g 0 = 0) :
    ∃ s ∈ Ioo a b, s ≠ 0 ∧ iteratedDeriv n g s = 0 := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [iteratedDeriv_succ]
    by_cases h : n = 0
    · subst n
      rw [iteratedDeriv_zero]
      exact rolle_step ha hb (by simpa only [iteratedDeriv_zero] using cg 0) ht nt eq
    have pn : 0 < n := Nat.pos_of_ne_zero h
    obtain ⟨s,hs,ns,e⟩ := ih pn (fun i pi hi => van i pi (Nat.lt_succ_of_lt hi))
    exact rolle_step ha hb (cg n) hs ns (e.trans (van _ pn (Nat.lt_succ_self _)).symm)

end

section

open scoped ContDiff

theorem rot_joint : Continuous (fun q : X × ℝ => rot q.2 q.1) :=
  ((phase_cont.comp continuous_snd).smul
    (continuous_subtype_val.comp continuous_fst)).subtype_mk _

theorem jet_varies {V : E → E} (hv : AnalyticOnNhd ℝ V (Metric.sphere (0:E) 1))
    {c : ℂ} (hc : c ≠ 0) {x : X} (hx : x ∈ region V c) (ns : ¬straight (speed V) x) :
    ∃ n, 0 < n ∧ jet (slope V c) n x.val ≠ 0 := by
  let g := fun t => slope V c (rot t x).val
  have cg : ContDiffAt ℝ ω g 0 := by
    have h : ContDiffAt ℝ ω (slope V c) (rot 0 x).val := by
      rw [rot_zero]
      exact slope_smooth hv hx
    exact h.comp 0 (f := fun t => (rot t x).val)
      ((phase_smooth _).smul (contDiffAt_const (c := x.val)))
  apply nonzero_jet (g := g) cg.analyticAt
  unfold g
  rw [rot_zero]
  exact slope_not_constant hv hc hx ns

theorem slope_patch {M : Set X} (hm : minimalSet f M)
    {V : E → E} (hv : AnalyticOnNhd ℝ V (Metric.sphere (0:E) 1))
    (der : ∀ t z, HasDerivAt (fun s => (f.T s z : E)) (V (f.T t z)) t)
    {U : Set X} (ou : IsOpen U) (meet : (U ∩ M).Nonempty) :
    ∃ (c : ℂ) (A : Set X) (e : ℝ), c ≠ 0 ∧ IsOpen A ∧ (A ∩ M).Nonempty ∧
      A ⊆ U ∩ region V c ∧ 0 < e ∧
      ∀ x ∈ A ∩ M, ∀ t : ℝ, t ≠ 0 → |t| < e →
        slope V c (rot t x).val ≠ slope V c x.val := by
  classical
  obtain ⟨p,⟨pu,pm⟩,np,ns,sp⟩ := regular_near hm hv der ou meet
  let c := (speed V p / (p.val 0)^2)⁻¹
  have ne := div_ne_zero sp (pow_ne_zero 2 np)
  have hc : c ≠ 0 := inv_ne_zero ne
  have prg : p ∈ region V c := by
    refine ⟨np,?_⟩
    change (c * (speed V p / (p.val 0)^2)).re > 0
    rw [show c * _ = 1 from inv_mul_cancel₀ ne,Complex.one_re]
    exact one_pos
  let R := U ∩ region V c
  let g := slope V c
  let pred := fun n => 0 < n ∧ ∃ x ∈ R ∩ M, jet g n x.val ≠ 0
  obtain ⟨m,pos,non⟩ := jet_varies hv hc prg ns
  have has : ∃ n, pred n := ⟨m,pos,p,⟨⟨pu,prg⟩,pm⟩,non⟩
  let n := Nat.find has
  obtain ⟨pn,x,⟨rx,mx⟩,nonzero⟩ := Nat.find_spec has
  have cj : ContinuousAt (fun z : X => jet g n z.val) x :=
    (jet_smooth (slope_smooth hv rx.2) n).continuousAt.comp continuous_subtype_val.continuousAt
  have ev : ∀ᶠ q : X × ℝ in 𝓝 (x,0),
      rot q.2 q.1 ∈ R ∧ jet g n (rot q.2 q.1).val ≠ 0 := by
    have near : ∀ᶠ y in 𝓝 (rot 0 x), y ∈ R ∧ jet g n y.val ≠ 0 := by
      rw [rot_zero]
      exact (show ∀ᶠ y in 𝓝 x, y ∈ R from (ou.inter (region_open hv c)).mem_nhds rx).and
        (cj.eventually_ne nonzero)
    exact (rot_joint.continuousAt (x := (x,0))).eventually near
  obtain ⟨A,na,S,ns',sub⟩ := mem_nhds_prod_iff.mp ev
  obtain ⟨e,pe,es⟩ := Metric.mem_nhds_iff.mp ns'
  have ar : A ⊆ R := by
    intro y hy
    have h := (sub (show (y,0) ∈ A ×ˢ S from ⟨hy,mem_of_mem_nhds ns'⟩)).1
    simpa only [rot_zero] using h
  refine ⟨c,interior A,e,hc,isOpen_interior,⟨x,mem_interior_iff_mem_nhds.mpr na,mx⟩,
    interior_subset.trans ar,pe,?_⟩
  rintro y ⟨hy,my⟩ t nt lt eq
  let b := fun s => g (phase s • y.val)
  have all : ∀ s ∈ Ioo (-e) e, rot s y ∈ R ∧ jet g n (rot s y).val ≠ 0 := by
    intro s hs
    exact sub (show (y,s) ∈ A ×ˢ S from ⟨interior_subset hy,
      es (by simpa only [Metric.mem_ball,Real.dist_eq,sub_zero] using abs_lt.mpr hs)⟩)
  have cb : ∀ i, ContinuousOn (iteratedDeriv i b) (Ioo (-e) e) := by
    intro i
    have e' : iteratedDeriv i b = fun s => jet g i (rot s y).val :=
      funext fun s => (jet_shift g i y.val s).symm
    rw [e']
    apply continuousOn_of_forall_continuousAt
    intro s hs
    exact (jet_smooth (slope_smooth hv (all s hs).1.2) i).continuousAt.comp
      (f := fun s => (rot s y).val) (continuous_subtype_val.comp (rot_path y)).continuousAt
  have van : ∀ i, 0 < i → i < n → iteratedDeriv i b 0 = 0 := by
    intro i pi il
    by_contra hn
    exact Nat.find_min has il ⟨pi,y,⟨ar (interior_subset hy),my⟩,hn⟩
  have be : b t = b 0 := by
    change slope V c (rot t y).val = slope V c (rot 0 y).val
    rwa [rot_zero]
  obtain ⟨s,hs,_,zero⟩ := repeated_rolle (neg_neg_of_pos pe) pe cb (abs_lt.mp lt) nt be pn van
  exact (all s hs).2 ((jet_shift g n y.val s).trans zero)

end

def horiz (c : ℂ) (z : X) := (base c z).re
def height (c : ℂ) (z : X) := (base c z).im

theorem horiz_cont (c : ℂ) {x : X} (hx : x ∈ chartSet) : ContinuousAt (horiz c) x :=
  Complex.continuous_re.continuousAt.comp (base_cont c hx)

theorem height_cont (c : ℂ) {x : X} (hx : x ∈ chartSet) : ContinuousAt (height c) x :=
  Complex.continuous_im.continuousAt.comp (base_cont c hx)

structure Run (f : Motion) (c : ℂ) (p : X) (A : Set X) where
  U : Set X
  op : IsOpen U
  here : p ∈ U
  δ : ℝ
  pos : 0 < δ
  l : ℝ
  r : ℝ
  mid : horiz c p ∈ Ioo l r
  stay : ∀ z ∈ U, ∀ t ∈ Icc (-δ) δ, f.T t z ∈ A ∩ chartSet
  mono : ∀ z ∈ U, StrictMonoOn (fun t => horiz c (f.T t z)) (Icc (-δ) δ)
  left : ∀ z ∈ U, horiz c (f.T (-δ) z) < l
  right : ∀ z ∈ U, r < horiz c (f.T δ z)

theorem make_run {V : E → E}
    (der : ∀ t z, HasDerivAt (fun s => (f.T s z : E)) (V (f.T t z)) t)
    {c : ℂ} {A : Set X} (op : IsOpen A) (sub : A ⊆ region V c)
    {p : X} (hp : p ∈ A) : Nonempty (Run f c p A) := by
  obtain ⟨S,ns,W,nw,prod⟩ := mem_nhds_prod_iff.mp
    (f.cont.continuousAt.preimage_mem_nhds (x := ((0:ℝ),p))
      (op.mem_nhds (show f.T 0 p ∈ A by rw [f.zero]; exact hp)))
  obtain ⟨e,he,es⟩ := Metric.mem_nhds_iff.mp ns
  let d := e/2
  have pd : 0 < d := half_pos he
  have st : ∀ z ∈ W, ∀ t ∈ Icc (-d) d, f.T t z ∈ A ∩ chartSet := by
    intro z hz t ht
    have ts : t ∈ S := es (by
      rw [Metric.mem_ball,Real.dist_eq,sub_zero]
      exact (abs_le.mpr ht).trans_lt (by unfold d; linarith))
    have h : f.T t z ∈ A := prod (show (t,z) ∈ S ×ˢ W from ⟨ts,hz⟩)
    exact ⟨h,(sub h).1⟩
  have mo : ∀ z ∈ W, StrictMonoOn (fun t => horiz c (f.T t z)) (Icc (-d) d) := by
    intro z hz
    have diff : ∀ t ∈ Icc (-d) d, HasDerivAt (fun s => horiz c (f.T s z))
        (vel V c (f.T t z).val).re t := fun t ht =>
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt t
        (base_deriv der c (t := t) (z := z) (st z hz t ht).2)
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (continuousOn_of_forall_continuousAt fun t ht => (diff _ ht).continuousAt)
    intro t ht
    have h := interior_subset ht
    rw [(diff _ h).deriv]
    exact (sub (st _ hz _ h).1).2
  have pw := mem_of_mem_nhds nw
  have dl : -d ∈ Icc (-d) d := ⟨le_rfl,by linarith⟩
  have dr : d ∈ Icc (-d) d := ⟨by linarith,le_rfl⟩
  have dz : (0:ℝ) ∈ Icc (-d) d := ⟨by linarith,pd.le⟩
  have hl : horiz c (f.T (-d) p) < horiz c p := by
    simpa only [f.zero] using mo p pw dl dz (by linarith)
  have hr : horiz c p < horiz c (f.T d p) := by
    simpa only [f.zero] using mo p pw dz dr pd
  obtain ⟨l,ll,lp⟩ := exists_between hl
  obtain ⟨r,rp,rr⟩ := exists_between hr
  have cl := (horiz_cont c (st p pw (-d) dl).2).comp (Disc.shift f (-d)).continuousAt
  have cr := (horiz_cont c (st p pw d dr).2).comp (Disc.shift f d).continuousAt
  have ev : ∀ᶠ z in 𝓝 p, z ∈ W ∧ horiz c (f.T (-d) z) < l ∧ r < horiz c (f.T d z) :=
    (show ∀ᶠ z in 𝓝 p, z ∈ W from nw).and
      ((cl.eventually_lt continuousAt_const ll).and (continuousAt_const.eventually_lt cr rr))
  obtain ⟨U,su,ou,pu⟩ := mem_nhds_iff.mp ev
  exact ⟨⟨U,ou,pu,d,pd,l,r,⟨lp,rp⟩,fun z hz => st z (su hz).1,
    fun z hz => mo z (su hz).1,fun z hz => (su hz).2.1,fun z hz => (su hz).2.2⟩⟩

namespace Run

variable {c : ℂ} {p : X} {A : Set X} (R : Run f c p A)

def valid := R.U ×ˢ Ioo R.l R.r

theorem valid_open : IsOpen R.valid := R.op.prod isOpen_Ioo

theorem choice : ∃ τ : X × ℝ → ℝ, ∀ q ∈ R.valid, τ q ∈ Icc (-R.δ) R.δ ∧
    horiz c (f.T (τ q) q.1) = q.2 := by
  have ex : ∀ q ∈ R.valid, ∃ t ∈ Icc (-R.δ) R.δ, horiz c (f.T t q.1) = q.2 := by
    rintro ⟨z,u⟩ ⟨hz,hu⟩
    have a : ContinuousOn (fun t => horiz c (f.T t z)) (Icc (-R.δ) R.δ) := by
      apply continuousOn_of_forall_continuousAt
      intro t ht
      exact (horiz_cont c (R.stay z hz t ht).2).comp (f := fun t => f.T t z)
        (f.continuous_time z).continuousAt
    exact intermediate_value_Icc (by linarith [R.pos]) a
      (show u ∈ Icc (horiz c (f.T (-R.δ) z)) (horiz c (f.T R.δ z)) from
        ⟨((R.left _ hz).trans hu.1).le,(hu.2.trans (R.right _ hz)).le⟩)
  choose! τ h using ex
  exact ⟨τ,h⟩

def time := R.choice.choose

theorem spec {q : X × ℝ} (hq : q ∈ R.valid) :
    R.time q ∈ Icc (-R.δ) R.δ ∧ horiz c (f.T (R.time q) q.1) = q.2 :=
  R.choice.choose_spec q hq

theorem unique {q : X × ℝ} (hq : q ∈ R.valid) {t : ℝ} (ht : t ∈ Icc (-R.δ) R.δ)
    (eq : horiz c (f.T t q.1) = q.2) : R.time q = t :=
  (R.mono q.1 hq.1).injOn (R.spec hq).1 ht ((R.spec hq).2.trans eq.symm)

theorem time_cont {q : X × ℝ} (hq : q ∈ R.valid) : ContinuousAt R.time q := by
  apply tendsto_nhds.mpr
  intro S os hs
  have ev : ∀ᶠ w in 𝓝 q, ∀ t ∈ Icc (-R.δ) R.δ, horiz c (f.T t w.1) = w.2 → t ∈ S := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro t ht
    by_cases e : horiz c (f.T t q.1) = q.2
    · have ts := R.unique hq ht e ▸ hs
      filter_upwards [continuous_snd.continuousAt.eventually_mem (os.mem_nhds ts)] with w hw _
      exact hw
    · have ct : Continuous (fun p : (X × ℝ) × ℝ => f.T p.2 p.1.1) :=
        f.cont.comp (continuous_snd.prodMk continuous_fst.fst)
      have ch : ContinuousAt (fun p : (X × ℝ) × ℝ => horiz c (f.T p.2 p.1.1)) (q,t) :=
        (horiz_cont c (R.stay _ hq.1 _ ht).2).comp (x := (q,t)) (f := fun p : (X × ℝ) × ℝ => f.T p.2 p.1.1)
          ct.continuousAt
      filter_upwards [ch.ne_iff_eventually_ne continuous_fst.snd.continuousAt |>.mp e]
        with w hw h
      exact (hw h).elim
  filter_upwards [ev,R.valid_open.mem_nhds hq] with w hw h
  exact hw _ (R.spec h).1 (R.spec h).2

def land (q : X × ℝ) := f.T (R.time q) q.1

theorem land_in {q : X × ℝ} (hq : q ∈ R.valid) : R.land q ∈ A ∩ chartSet :=
  R.stay _ hq.1 _ (R.spec hq).1

theorem land_cont {q : X × ℝ} (hq : q ∈ R.valid) : ContinuousAt R.land q :=
  f.cont.continuousAt.comp (f := fun w => (R.time w,w.1))
    ((R.time_cont hq).prodMk continuous_fst.continuousAt)

theorem land_self {x : X} {u : ℝ} (hx : (x,u) ∈ R.valid) (he : horiz c x = u) :
    R.land (x,u) = x := by
  have h : R.time (x,u) = 0 := R.unique hx
    ⟨by linarith [R.pos],R.pos.le⟩ (by rw [f.zero]; exact he)
  unfold land
  rw [h,f.zero]

def graph (q : X × ℝ) := height c (R.land q)

theorem graph_cont {q : X × ℝ} (hq : q ∈ R.valid) : ContinuousAt R.graph q :=
  (height_cont c (R.land_in hq).2).comp (R.land_cont hq)

end Run

section

def tilted (V : E → E) (c : ℂ) (m d : ℝ) :=
  {x ∈ region V c | 0 < d * ((vel V c x.val).im - m*(vel V c x.val).re)}

theorem tilted_open {V : E → E} (hv : AnalyticOnNhd ℝ V (Metric.sphere (0:E) 1))
    (c : ℂ) (m d : ℝ) : IsOpen (tilted V c m d) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro x ⟨hx,h⟩
  have cv : ContinuousAt (fun y : X => vel V c y.val) x := velocity_cont hv c hx.1
  have ct : ContinuousAt (fun y : X => d * ((vel V c y.val).im - m*(vel V c y.val).re)) x :=
    continuousAt_const.mul ((Complex.continuous_im.continuousAt.comp cv).sub
      (continuousAt_const.mul (Complex.continuous_re.continuousAt.comp cv)))
  filter_upwards [(region_open hv c).mem_nhds hx,continuousAt_const.eventually_lt ct h]
    with y hy ht
  exact ⟨hy,ht⟩

variable {c : ℂ} {V : E → E} {m d : ℝ} {p q : X}

theorem Run.tilted_order
    (der : ∀ t z, HasDerivAt (fun s => (f.T s z : E)) (V (f.T t z)) t)
    (R : Run f c p (tilted V c m d)) :
    StrictMonoOn (fun u => d * (R.graph (p,u) - m*u)) (Ioo R.l R.r) := by
  let g := fun t => d * (height c (f.T t p) - m*horiz c (f.T t p))
  have mon : StrictMonoOn g (Icc (-R.δ) R.δ) := by
    have dg : ∀ t ∈ Icc (-R.δ) R.δ, HasDerivAt g
        (d*((vel V c (f.T t p).val).im - m*(vel V c (f.T t p).val).re)) t := by
      intro t ht
      have dv := base_deriv der c (z := p) (t := t) (R.stay p R.here t ht).2
      exact ((Complex.imCLM.hasFDerivAt.comp_hasDerivAt t dv).sub
        ((Complex.reCLM.hasFDerivAt.comp_hasDerivAt t dv).const_mul m)).const_mul d
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (continuousOn_of_forall_continuousAt fun _ h => (dg _ h).continuousAt)
    intro t ht
    have h := interior_subset ht
    rw [(dg t h).deriv]
    exact (R.stay p R.here _ h).1.2
  have spec : ∀ u ∈ Ioo R.l R.r, g (R.time (p,u)) = d*(R.graph (p,u)-m*u) := by
    intro u hu
    have h : horiz c (f.T (R.time (p,u)) p) = u :=
      (R.spec (show (p,u) ∈ R.valid from ⟨R.here,hu⟩)).2
    unfold g
    rw [h]
    rfl
  intro u hu v hv lt
  dsimp only
  rw [← spec u hu,← spec v hv]
  obtain ⟨ut,ue⟩ := R.spec (show (p,u) ∈ R.valid from ⟨R.here,hu⟩)
  obtain ⟨vt,ve⟩ := R.spec (show (p,v) ∈ R.valid from ⟨R.here,hv⟩)
  apply mon ut vt
  apply ((R.mono p R.here).lt_iff_lt ut vt).mp
  exact lt_of_eq_of_lt ue (lt_of_lt_of_eq lt ve.symm)

def separate (f : Motion) (p q : X) :=
  ∃ A ∈ 𝓝 p, ∃ B ∈ 𝓝 q, ∀ z ∈ A, Disjoint (orbit f z) B

theorem separate.symm (h : separate f p q) : separate f q p := by
  obtain ⟨A,na,B,nb,dis⟩ := h
  refine ⟨B,nb,A,na,?_⟩
  intro z hz
  apply Set.disjoint_left.mpr
  rintro _ ⟨t,rfl⟩ ht
  exact Set.disjoint_left.mp (dis _ ht) ⟨-t,by
    change f.T (-t) (f.T t z) = z
    rw [← f.add,neg_add_cancel,f.zero]⟩ hz

theorem Run.no_intersection {A B : Set X} (R : Run f c p A) (S : Run f c q B)
    (hc : c ≠ 0) (dis : Disjoint A B) {z : X} {t u : ℝ}
    (hr : (z,u) ∈ R.valid) (hs : (f.T t z,u) ∈ S.valid) :
    R.graph (z,u) ≠ S.graph (f.T t z,u) := by
  intro e
  have b : base c (R.land (z,u)) = base c (S.land (f.T t z,u)) :=
    Complex.ext ((R.spec hr).2.trans (S.spec hs).2.symm) e
  obtain ⟨ar,nr⟩ := R.land_in hr
  obtain ⟨bs,ns⟩ := S.land_in hs
  let v := S.time (f.T t z,u)
  have eq : S.land (f.T t z,u) = f.T (v+t) z := (f.add _ _ _).symm
  rw [eq] at b bs ns
  have same := base_inj hc (z := z) (s := R.time (z,u)) (t := v+t) nr ns b
  rw [← same] at bs
  exact Set.disjoint_left.mp dis ar bs

theorem Run.crossing {A B : Set X} (R : Run f c p A) (S : Run f c q B)
    (hc : c ≠ 0) (dis : Disjoint A B)
    {l r : ℝ} (lt : l < r) (ri : Icc l r ⊆ Ioo R.l R.r) (si : Icc l r ⊆ Ioo S.l S.r)
    (left : S.graph (q,l) < R.graph (p,l)) (right : R.graph (p,r) < S.graph (q,r)) :
    separate f p q := by
  have near : ∀ᶠ w : X × X in 𝓝 (p,q), w.1 ∈ R.U ∧ w.2 ∈ S.U ∧
      S.graph (w.2,l) < R.graph (w.1,l) ∧ R.graph (w.1,r) < S.graph (w.2,r) := by
    have cr : ∀ u ∈ Icc l r, ContinuousAt (fun w : X × X => R.graph (w.1,u)) (p,q) :=
      fun u hu => (R.graph_cont (q := (p,u)) ⟨R.here,ri hu⟩).comp
        (x := (p,q)) (f := fun w : X × X => (w.1,u)) (continuous_fst.prodMk continuous_const).continuousAt
    have cs : ∀ u ∈ Icc l r, ContinuousAt (fun w : X × X => S.graph (w.2,u)) (p,q) :=
      fun u hu => (S.graph_cont (q := (q,u)) ⟨S.here,si hu⟩).comp
        (x := (p,q)) (f := fun w : X × X => (w.2,u)) (continuous_snd.prodMk continuous_const).continuousAt
    have il : l ∈ Icc l r := ⟨le_rfl,lt.le⟩
    have ir : r ∈ Icc l r := ⟨lt.le,le_rfl⟩
    filter_upwards [prod_mem_nhds (R.op.mem_nhds R.here) (S.op.mem_nhds S.here),
      (cs l il).eventually_lt (cr l il) left,(cr r ir).eventually_lt (cs r ir) right]
      with w hw hl hr
    exact ⟨hw.1,hw.2,hl,hr⟩
  obtain ⟨U,nu,W,nw,sub⟩ := mem_nhds_prod_iff.mp near
  refine ⟨U,nu,W,nw,?_⟩
  intro z hz
  apply Set.disjoint_left.mpr
  rintro _ ⟨t,rfl⟩ ht
  obtain ⟨rz,sz,hl,hr⟩ := sub (show (z,f.T t z) ∈ U ×ˢ W from ⟨hz,ht⟩)
  have cr : ContinuousOn (fun u => R.graph (z,u)) (Icc l r) :=
    continuousOn_of_forall_continuousAt fun u hu =>
      (R.graph_cont (q := (z,u)) ⟨rz,ri hu⟩).comp (f := fun x => (z,x))
        (continuous_const.prodMk continuous_id').continuousAt
  have cs : ContinuousOn (fun u => S.graph (f.T t z,u)) (Icc l r) :=
    continuousOn_of_forall_continuousAt fun u hu =>
      (S.graph_cont (q := (f.T t z,u)) ⟨sz,si hu⟩).comp (f := fun x => (f.T t z,x))
        (continuous_const.prodMk continuous_id').continuousAt
  obtain ⟨u,hu,e⟩ := isPreconnected_Icc.intermediate_value₂
    (show l ∈ Icc l r from ⟨le_rfl,lt.le⟩) ⟨lt.le,le_rfl⟩ cs cr hl.le hr.le
  exact R.no_intersection S hc dis (z := z) (t := t) (u := u) ⟨rz,ri hu⟩ ⟨sz,si hu⟩ e.symm

end

theorem slope_separate_lt {V : E → E} (hv : AnalyticOnNhd ℝ V (Metric.sphere (0:E) 1))
    (der : ∀ t z, HasDerivAt (fun s => (f.T s z : E)) (V (f.T t z)) t)
    {c : ℂ} (hc : c ≠ 0) {p q : X} (hp : p ∈ region V c) (hq : q ∈ region V c)
    (e : base c p = base c q) (lt : slope V c p.val < slope V c q.val) :
    separate f p q := by
  obtain ⟨m,hm,hn⟩ := exists_between lt
  have a : p ∈ tilted V c m (-1) := by
    refine ⟨hp,?_⟩
    have h : (vel V c p.val).im < m*(vel V c p.val).re := (div_lt_iff₀ hp.2).mp hm
    linarith
  have b : q ∈ tilted V c m 1 := by
    refine ⟨hq,?_⟩
    have h : m*(vel V c q.val).re < (vel V c q.val).im := (lt_div_iff₀ hq.2).mp hn
    linarith
  have dis : Disjoint (tilted V c m (-1)) (tilted V c m 1) := by
    apply Set.disjoint_left.mpr
    intro z hz gz
    linarith [hz.2,gz.2]
  obtain ⟨R⟩ := make_run der (tilted_open hv _ _ _) (fun _ h => h.1) a
  obtain ⟨S⟩ := make_run der (tilted_open hv _ _ _) (fun _ h => h.1) b
  let u := horiz c p
  have he : horiz c q = u := congrArg Complex.re e.symm
  have ru : u ∈ Ioo R.l R.r := R.mid
  have su : u ∈ Ioo S.l S.r := he ▸ S.mid
  have eq : R.graph (p,u) = S.graph (q,u) := by
    unfold Run.graph
    rw [R.land_self (u := u) ⟨R.here,ru⟩ rfl,S.land_self (u := u) ⟨S.here,su⟩ he]
    exact congrArg Complex.im e
  obtain ⟨l,ll,lu⟩ := exists_between (max_lt ru.1 su.1)
  obtain ⟨r,ur,rr⟩ := exists_between (lt_min ru.2 su.2)
  have ri : Icc l r ⊆ Ioo R.l R.r := fun _ h =>
    ⟨(max_lt_iff.mp ll).1.trans_le h.1,h.2.trans_lt (lt_min_iff.mp rr).1⟩
  have si : Icc l r ⊆ Ioo S.l S.r := fun _ h =>
    ⟨(max_lt_iff.mp ll).2.trans_le h.1,h.2.trans_lt (lt_min_iff.mp rr).2⟩
  have il : l ∈ Icc l r := ⟨le_rfl,(lu.trans ur).le⟩
  have ir : r ∈ Icc l r := ⟨(lu.trans ur).le,le_rfl⟩
  refine R.crossing S hc dis (lu.trans ur) ri si ?_ ?_
  · linarith [R.tilted_order der (ri il) ru lu,S.tilted_order der (si il) su lu]
  · linarith [R.tilted_order der ru (ri ir) ur,S.tilted_order der su (si ir) ur]

theorem slope_separate {V : E → E} (hv : AnalyticOnNhd ℝ V (Metric.sphere (0:E) 1))
    (der : ∀ t z, HasDerivAt (fun s => (f.T s z : E)) (V (f.T t z)) t)
    {c : ℂ} (hc : c ≠ 0) {p q : X} (hp : p ∈ region V c) (hq : q ∈ region V c)
    (e : base c p = base c q) (ne : slope V c p.val ≠ slope V c q.val) :
    separate f p q := by
  rcases lt_or_gt_of_ne ne with h|h
  · exact slope_separate_lt hv der hc hp hq e h
  · exact (slope_separate_lt hv der hc hq hp e.symm h).symm

structure Panel (f : Motion) (M A : Set X) where
  F : P → X
  G : X → ℝ × P
  V : Set P
  W : Set X
  δ : ℝ
  pos : 0 < δ
  ov : IsOpen V
  ow : IsOpen W
  cf : Continuous F
  cg : ContinuousOn G W
  forward : ∀ t ∈ Ioo (-δ) δ, ∀ q ∈ V, f.T t (F q) ∈ W ∧ G (f.T t (F q)) = (t,q)
  back : ∀ z ∈ W, f.T (G z).1 (F (G z).2) = z
  center : ∃ q ∈ V, F q ∈ M
  into : MapsTo F V A
  order : ∀ u ∈ V, ∀ v ∈ V, ∀ t, f.T t (F u) = F v → t ≠ 0 → u.1 ≠ v.1
  cut : ∀ u ∈ V, F u ∈ M → ∀ v ∈ V, u.1 = v.1 → v ≠ u → separate f (F u) (F v)

section

variable {M A : Set X} (D : Panel f M A)

def Panel.core := D.V ∩ D.F ⁻¹' M

theorem Panel.retr {q : P} (hq : q ∈ D.V) : D.F q ∈ D.W ∧ D.G (D.F q) = (0,q) := by
  have h := D.forward 0 ⟨neg_neg_of_pos D.pos,D.pos⟩ q hq
  rwa [f.zero] at h

theorem Panel.fresh (hm : minimalSet f M) (q : D.core) (O : Set D.core)
    (ho : O ∈ 𝓝 q) : ∃ u ∈ O, u.val.1 ≠ q.val.1 := by
  obtain ⟨B,nb,sub⟩ := (mem_nhds_subtype _ _ _).mp ho
  have qv := q.property.1
  have qm : D.F q.val ∈ M := q.property.2
  obtain ⟨qw,gq⟩ := D.retr qv
  have n := D.ow.mem_nhds qw
  have c := D.cg.continuousAt n
  have nb' : B ∩ D.V ∈ 𝓝 (D.G (D.F q.val)).2 := by rw [gq]; exact inter_mem nb (D.ov.mem_nhds qv)
  have nl : ∀ᶠ z in 𝓝 (D.F q.val), (D.G z).1 < 1 :=
    c.fst.eventually_lt continuousAt_const (by rw [gq]; exact zero_lt_one)
  have ev := (show ∀ᶠ z in 𝓝 (D.F q.val), z ∈ D.W from n).and
    ((c.snd.eventually_mem nb').and nl)
  have recq : D.F q.val ∈ ends f (D.F q.val) 1 := by
    rw [minimal_recurrence hm qm (Or.inl rfl)]
    exact qm
  obtain ⟨t,ht,hw,⟨hb,hv⟩,lt⟩ := near_late recq ev 1
  let z := f.T t (D.F q.val)
  let s := (D.G z).1
  let u := (D.G z).2
  have e : f.T (t-s) (D.F q.val) = D.F u := by
    have be : f.T s (D.F u) = z := D.back z hw
    rw [show t-s = -s+t by ring,f.add]
    change f.T (-s) z = _
    rw [← be,← f.add,neg_add_cancel,f.zero]
  have mu := hm.1.2.2 _ qm (show D.F u ∈ orbit f (D.F q.val) from ⟨_,e⟩)
  change s < 1 at lt
  exact ⟨⟨u,hv,mu⟩,sub hb,(D.order _ qv _ hv _ e (by linarith)).symm⟩

theorem Panel.side_dense (hm : minimalSet f M) {r : ℝ} (hr : 0 < r)
    {d : ℝ} (hd : d ≠ 0) :
    IsOpen {x : D.core | ∃ y : D.core, dist x y < r ∧ d*x.val.1 < d*y.val.1} ∧
    Dense {x : D.core | ∃ y : D.core, dist x y < r ∧ d*x.val.1 < d*y.val.1} := by
  constructor
  · apply isOpen_iff_mem_nhds.mpr
    rintro x ⟨y,hxy,lt⟩
    have c : Continuous (fun x : D.core => d*x.val.1) :=
      continuous_const.mul (continuous_fst.comp continuous_subtype_val)
    filter_upwards [Metric.isOpen_ball.mem_nhds (show x ∈ Metric.ball y r from
      Metric.mem_ball.mpr hxy),c.continuousAt.eventually_lt continuousAt_const lt] with z hz h
    exact ⟨y,Metric.mem_ball.mp hz,h⟩
  · apply dense_iff_inter_open.mpr
    rintro O ho ⟨q,hq⟩
    obtain ⟨u,⟨hu,ub⟩,ne⟩ := D.fresh hm q _ (inter_mem (ho.mem_nhds hq)
      (Metric.ball_mem_nhds q hr))
    rcases lt_or_gt_of_ne (show d*u.val.1 ≠ d*q.val.1 from
      fun e => ne (mul_left_cancel₀ hd e)) with h|h
    · exact ⟨u,hu,q,Metric.mem_ball.mp ub,h⟩
    · exact ⟨q,hq,u,by rw [dist_comm]; exact Metric.mem_ball.mp ub,h⟩

theorem Panel.two_sided (hm : minimalSet f M) :
    ∃ x ∈ D.core, ∀ r : ℝ, 0 < r →
      ∃ u ∈ D.core, ∃ v ∈ D.core, dist u x < r ∧ dist v x < r ∧ u.1 < x.1 ∧ x.1 < v.1 := by
  have : LocallyCompactSpace D.core :=
    (D.ov.isLocallyClosed.inter (hm.1.2.1.preimage D.cf).isLocallyClosed).locallyCompactSpace
  obtain ⟨q,hq,mq⟩ := D.center
  have : Nonempty D.core := ⟨⟨q,hq,mq⟩⟩
  let goodAt := fun (d : ℝ) (n : ℕ) =>
    {x : D.core | ∃ y : D.core, dist x y < 1/(n+1:ℝ) ∧ d*x.val.1 < d*y.val.1}
  have good : ∀ d : ℝ, d ≠ 0 → ∀ n, IsOpen (goodAt d n) ∧ Dense (goodAt d n) :=
    fun _ hd _ => D.side_dense hm (by positivity) hd
  have de : Dense (⋂ n, goodAt (-1) n ∩ goodAt 1 n) := by
    apply dense_iInter_of_isOpen_nat
    · intro n
      exact (good _ (by norm_num : (-1:ℝ) ≠ 0) n).1.inter (good _ one_ne_zero n).1
    · intro n
      exact (good _ (by norm_num : (-1:ℝ) ≠ 0) n).2.inter_of_isOpen_right
        (good _ one_ne_zero n).2 (good _ one_ne_zero n).1
  obtain ⟨x,hx⟩ := de.nonempty
  refine ⟨x.val,x.property,?_⟩
  intro r hr
  obtain ⟨n,hn⟩ := exists_nat_one_div_lt hr
  obtain ⟨⟨u,du,lu⟩,v,dv,lv⟩ := mem_iInter.mp hx n
  rw [dist_comm] at du dv
  exact ⟨u.val,u.property,v.val,v.property,du.trans hn,dv.trans hn,by linarith,by linarith⟩

end

def zoom (x : P) (a : ℝ) (q : P) := x + a • q

def unzoom (x : P) (a : ℝ) (q : P) := a⁻¹ • (q-x)

theorem zoom_undo (x : P) {a : ℝ} (ha : 0 < a) (q : P) :
    zoom x a (unzoom x a q) = q := by
  unfold zoom unzoom
  rw [smul_smul,mul_inv_cancel₀ ha.ne',one_smul]; abel

theorem unzoom_undo (x : P) {a : ℝ} (ha : 0 < a) (q : P) :
    unzoom x a (zoom x a q) = q := by
  unfold zoom unzoom
  rw [add_sub_cancel_left,smul_smul,inv_mul_cancel₀ ha.ne',one_smul]

theorem zoom_first (x : P) (a : ℝ) (q : P) : (zoom x a q).1 = x.1 + a*q.1 := rfl

theorem unzoom_first (x : P) (a : ℝ) (q : P) :
    (unzoom x a q).1 = a⁻¹ * (q.1-x.1) := rfl

theorem unzoom_small {x q : P} {a r : ℝ} (ha : 0 < a) (h : dist q x < a*r) :
    ‖unzoom x a q‖ < r := by
  unfold unzoom
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr ha),inv_mul_lt_iff₀ ha]
  rwa [dist_eq_norm] at h

section

variable {M A : Set X} (D : Panel f M A)

theorem Panel.shrink {x : P} {a : ℝ} (ha : 0 < a) (sub : MapsTo (zoom x a) largeDisk D.V) :
    ∃ d : Disc f, d.point = D.F ∘ zoom x a := by
  let face := D.F ∘ zoom x a
  let g := fun z => ((D.G z).1, unzoom x a (D.G z).2)
  let h := fun q : ℝ × P => f.T q.1 (face q.2)
  let S := Ioo (-D.δ) D.δ ×ˢ largeDisk
  have os : IsOpen S := isOpen_Ioo.prod Metric.isOpen_ball
  have cg : ContinuousOn g D.W :=
    D.cg.fst.prodMk ((show Continuous (unzoom x a) by unfold unzoom; fun_prop).comp_continuousOn D.cg.snd)
  have cf : Continuous face := D.cf.comp (by unfold zoom; fun_prop)
  have ch : Continuous h := f.cont.comp (continuous_fst.prodMk (cf.comp continuous_snd))
  have left : ∀ q ∈ S, h q ∈ D.W ∧ g (h q) = q := by
    rintro ⟨t,u⟩ ⟨ht,hu⟩
    obtain ⟨w,e⟩ := D.forward t ht _ (sub hu)
    refine ⟨w,?_⟩
    change D.G (h (t,u)) = (t,zoom x a u) at e
    unfold g
    rw [e]
    exact Prod.ext rfl (unzoom_undo x ha u)
  have right : ∀ z ∈ D.W, h (g z) = z := by
    intro z hz
    change f.T (D.G z).1 (D.F (zoom x a (unzoom x a (D.G z).2))) = z
    rw [zoom_undo x ha]
    exact D.back _ hz
  let T := D.W ∩ g ⁻¹' S
  let tube : OpenPartialHomeomorph (ℝ × P) X :=
    { toFun := h
      invFun := g
      source := S
      target := T
      map_source' := fun q hq => ⟨(left _ hq).1,show g (h q) ∈ S by rw [(left _ hq).2]; exact hq⟩
      map_target' := fun _ hz => hz.2
      left_inv' := fun _ hq => (left _ hq).2
      right_inv' := fun _ hz => right _ hz.1
      open_source := os
      open_target := cg.isOpen_inter_preimage D.ow os
      continuousOn_toFun := ch.continuousOn
      continuousOn_invFun := cg.mono inter_subset_left }
  have retr : ∀ q ∈ largeDisk, (g (face q)).2 = q := by
    intro q hq
    change unzoom x a (D.G (D.F (zoom x a q))).2 = q
    rw [(D.retr (sub hq)).2]
    exact unzoom_undo x ha q
  have ord : ∀ u ∈ largeDisk, ∀ v ∈ largeDisk, ∀ t, f.T t (face u) = face v →
      t ≠ 0 → u.1 ≠ v.1 := by
    intro u hu v hv t e nt eq
    apply D.order _ (sub hu) _ (sub hv) t e nt
    rw [zoom_first,zoom_first,eq]
  exact ⟨⟨face,fun z => (g z).2,cf.continuousOn,retr,D.δ,D.pos,tube,rfl,fun _ _ => rfl,ord⟩,rfl⟩

include D in
theorem Panel.disc (hm : minimalSet f M) :
    ∃ d : Disc f, good d M ∧ d.point '' plate ⊆ A := by
  obtain ⟨x,hx,both⟩ := D.two_sided hm
  obtain ⟨r,hr,sub⟩ := Metric.mem_nhds_iff.mp (D.ov.mem_nhds hx.1)
  let a := r/2
  have ha : 0 < a := half_pos hr
  have into : MapsTo (zoom x a) largeDisk D.V := by
    intro q hq
    apply sub
    rw [Metric.mem_ball,dist_eq_norm]
    unfold zoom
    rw [add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos ha]
    rw [show r = a*2 by unfold a; ring]
    exact mul_lt_mul_of_pos_left (by simpa [largeDisk,Metric.mem_ball] using hq) ha
  obtain ⟨d,eq⟩ := D.shrink ha into
  refine ⟨d,⟨⟨?_,?_⟩,?_⟩,?_⟩
  · rw [eq,Function.comp_apply]
    simpa only [zoom,smul_zero,add_zero] using (show D.F x ∈ M from hx.2)
  · intro ε hε
    obtain ⟨u,hu,v,hv,du,dv,l,r⟩ := both _ (mul_pos ha hε)
    refine ⟨unzoom x a u,unzoom x a v,unzoom_small ha du,unzoom_small ha dv,?_,?_,?_,?_⟩
    · rw [unzoom_first]
      exact mul_neg_of_pos_of_neg (inv_pos.mpr ha) (sub_neg.mpr l)
    · rw [unzoom_first]
      exact mul_pos (inv_pos.mpr ha) (sub_pos.mpr r)
    · rw [eq,Function.comp_apply,zoom_undo x ha]
      exact hu.2
    · rw [eq,Function.comp_apply,zoom_undo x ha]
      exact hv.2
  · intro u hu mu v hv e ne
    rw [eq] at mu ⊢
    apply D.cut _ (into (plate_large hu)) mu _ (into (plate_large hv))
    · rw [zoom_first,zoom_first,e]
    · intro h
      apply ne
      simpa only [unzoom_undo x ha] using congrArg (unzoom x a) h
  · rintro _ ⟨q,hq,rfl⟩
    rw [eq]
    exact D.into (into (plate_large hq))

end

section
open scoped ContDiff

def anchor (c : ℂ) (u θ v : ℝ) := rot θ (sectionPt c u v)

def face (c : ℂ) (u θ : ℝ) (q : P) := rot q.2 (anchor c u θ q.1)

def relPhase (c : ℂ) (u θ : ℝ) (z : X) :=
  z.val 0 / (anchor c u θ (height c z)).val 0

def addr (c : ℂ) (u θ : ℝ) (z : X) := (height c z,Complex.arg (relPhase c u θ z))

theorem anchor_ne (c : ℂ) (u θ v : ℝ) : (anchor c u θ v).val 0 ≠ 0 :=
  rot_ne θ (section_ne _ _ _)

theorem anchor_cont (c : ℂ) (u θ : ℝ) : Continuous (anchor c u θ) := by
  have cs : Continuous (sectionPt c u) := by
    have h : Continuous (fun v => (sectionPt c u v).val) := continuous_iff_continuousAt.mpr
      fun v => (section_smooth c (y := v) (u := fun _ : ℝ => u) (v := id)
        contDiffAt_const contDiffAt_id).continuousAt
    exact h.subtype_mk _
  exact (rot_cont θ).comp cs

theorem face_cont (c : ℂ) (u θ : ℝ) : Continuous (face c u θ) :=
  rot_joint.comp (((anchor_cont c u θ).comp continuous_fst).prodMk continuous_snd)

theorem face_chart (c : ℂ) (u θ : ℝ) (q : P) : face c u θ q ∈ chartSet :=
  rot_ne _ (anchor_ne _ _ _ _)

theorem relPhase_cont (c : ℂ) (u θ : ℝ) {z : X} (hz : z ∈ chartSet) :
    ContinuousAt (relPhase c u θ) z := by
  have cp : Continuous (fun x : X => x.val 0) := (pr 0).continuous.comp continuous_subtype_val
  exact cp.continuousAt.div ((cp.comp (anchor_cont c u θ)).continuousAt.comp (height_cont c hz))
    (anchor_ne _ _ _ _)

theorem addr_cont (c : ℂ) (u θ : ℝ) {z : X} (hz : z ∈ chartSet)
    (h : relPhase c u θ z ∈ Complex.slitPlane) : ContinuousAt (addr c u θ) z :=
  (height_cont c hz).prodMk ((Complex.continuousAt_arg h).comp (relPhase_cont c u θ hz))

variable {c : ℂ}

theorem anchor_base (hc : c ≠ 0) (u θ v : ℝ) :
    base c (anchor c u θ v) = (u:ℂ) + v * Complex.I := by
  unfold anchor
  rw [base_rot,section_base hc]

theorem face_base (hc : c ≠ 0) (u θ : ℝ) (q : P) :
    base c (face c u θ q) = (u:ℂ) + q.1 * Complex.I := by
  unfold face
  rw [base_rot,anchor_base hc]

theorem face_horiz (hc : c ≠ 0) (u θ : ℝ) (q : P) : horiz c (face c u θ q) = u := by
  simp [horiz,face_base hc]

theorem face_height (hc : c ≠ 0) (u θ : ℝ) (q : P) : height c (face c u θ q) = q.1 := by
  simp [height,face_base hc]

theorem face_phase (hc : c ≠ 0) (u θ : ℝ) (q : P) :
    relPhase c u θ (face c u θ q) = phase q.2 := by
  unfold relPhase
  rw [face_height hc]
  unfold face
  rw [rot_coord,mul_div_cancel_right₀ _ (anchor_ne _ _ _ _)]

theorem addr_face (hc : c ≠ 0) (u θ : ℝ) {q : P} (hq : |q.2| < Real.pi) :
    addr c u θ (face c u θ q) = q := by
  apply Prod.ext (face_height hc _ _ _)
  change Complex.arg (relPhase c u θ (face c u θ q)) = q.2
  rw [face_phase hc]
  unfold phase
  rw [Complex.arg_exp_mul_I,toIocMod_eq_self]
  exact ⟨(abs_lt.mp hq).1,by linarith [(abs_lt.mp hq).2]⟩

theorem face_addr (hc : c ≠ 0) (u θ : ℝ) {z : X} (hz : z ∈ chartSet)
    (e : horiz c z = u) : face c u θ (addr c u θ z) = z := by
  have eq : base c (anchor c u θ (height c z)) = base c z := by
    rw [anchor_base hc,← e]
    exact Complex.re_add_im _
  obtain ⟨s,es⟩ := same_base hc (anchor_ne _ _ _ _) hz eq
  have h : relPhase c u θ z = phase s := by
    unfold relPhase
    have t : z.val 0 = phase s * (anchor c u θ (height c z)).val 0 :=
      congrArg (fun w : X => w.val 0) es.symm
    rw [t,mul_div_cancel_right₀ _ (anchor_ne _ _ _ _)]
  have a : phase (phase s).arg = phase s := by
    have e' := Complex.norm_mul_exp_arg_mul_I (phase s)
    rw [phase_norm,Complex.ofReal_one,one_mul] at e'
    exact e'
  change rot (relPhase c u θ z).arg (anchor c u θ (height c z)) = z
  rw [h]
  refine Eq.trans ?_ es
  apply Subtype.ext
  change phase (phase s).arg • _ = phase s • _
  rw [a]

theorem face_center (hc : c ≠ 0) {p : X} (hp : p ∈ chartSet) :
    ∃ θ : ℝ, face c (horiz c p) θ (height c p,0) = p := by
  obtain ⟨θ,hθ⟩ := same_base hc (section_ne c (horiz c p) (height c p)) hp
    (by rw [section_base hc]; exact Complex.re_add_im _)
  exact ⟨θ,(rot_zero _).trans hθ⟩

end

namespace Run
variable {c : ℂ} {p : X} {A : Set X} (R : Run f c p A)

def foot (z : X) := R.land (z,horiz c p)

def inverseAt (θ : ℝ) (z : X) :=
  (-R.time (z,horiz c p), addr c (horiz c p) θ (R.foot z))

def box (θ : ℝ) :=
  {z ∈ R.U | relPhase c (horiz c p) θ (R.foot z) ∈ Complex.slitPlane}

theorem foot_in {z : X} (hz : z ∈ R.U) : R.foot z ∈ chartSet :=
  (R.land_in (q := (z,horiz c p)) ⟨hz,R.mid⟩).2

theorem foot_cont {z : X} (hz : z ∈ R.U) : ContinuousAt R.foot z :=
  (R.land_cont (q := (z,horiz c p)) ⟨hz,R.mid⟩).comp (f := fun w => (w,horiz c p))
    (continuous_id'.prodMk continuous_const).continuousAt

theorem box_open (θ : ℝ) : IsOpen (R.box θ) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro z ⟨hz,h⟩
  have cr := (relPhase_cont c (horiz c p) θ (R.foot_in hz)).comp (R.foot_cont hz)
  filter_upwards [R.op.mem_nhds hz,cr.eventually_mem (Complex.isOpen_slitPlane.mem_nhds h)]
    with w hw hw'
  exact ⟨hw,hw'⟩

theorem inverse_cont (θ : ℝ) : ContinuousOn (R.inverseAt θ) (R.box θ) := by
  apply continuousOn_of_forall_continuousAt
  rintro z ⟨hz,h⟩
  have ct := (R.time_cont (q := (z,horiz c p)) ⟨hz,R.mid⟩).comp
    (f := fun w => (w,horiz c p)) (continuous_id'.prodMk continuous_const).continuousAt
  exact ct.neg.prodMk ((addr_cont _ _ _ (R.foot_in hz) h).comp (R.foot_cont hz))

theorem inverse_back (hc : c ≠ 0) (θ : ℝ) {z : X} (hz : z ∈ R.box θ) :
    f.T (R.inverseAt θ z).1 (face c (horiz c p) θ (R.inverseAt θ z).2) = z := by
  have e : horiz c (R.foot z) = horiz c p :=
    (R.spec (q := (z,horiz c p)) ⟨hz.1,R.mid⟩).2
  change f.T (-R.time (z,horiz c p)) (face c (horiz c p) θ
    (addr c (horiz c p) θ (R.foot z))) = z
  rw [face_addr hc _ _ (R.foot_in hz.1) e]
  unfold foot land
  dsimp only
  rw [← f.add,neg_add_cancel,f.zero]

theorem inverse_forward (hc : c ≠ 0) (θ : ℝ) {t : ℝ} (ht : |t| < R.δ)
    {q : P} (hq : |q.2| < Real.pi) (hz : f.T t (face c (horiz c p) θ q) ∈ R.box θ) :
    R.inverseAt θ (f.T t (face c (horiz c p) θ q)) = (t,q) := by
  let z := f.T t (face c (horiz c p) θ q)
  have ez : f.T (-t) z = face c (horiz c p) θ q := by
    unfold z
    rw [← f.add,neg_add_cancel,f.zero]
  have tz : R.time (z,horiz c p) = -t := by
    apply R.unique (q := (z,horiz c p)) ⟨hz.1,R.mid⟩
    · exact abs_le.mp (by rw [abs_neg]; exact ht.le)
    · change horiz c (f.T (-t) z) = horiz c p
      rw [ez,face_horiz hc]
  change R.inverseAt θ z = _
  have e : R.foot z = face c (horiz c p) θ q := by
    change f.T (R.time (z,horiz c p)) z = _
    rw [tz,ez]
  unfold inverseAt
  rw [tz,neg_neg,e,addr_face hc _ _ hq]

theorem box_here (hc : c ≠ 0) {θ : ℝ}
    (cent : face c (horiz c p) θ (height c p,0) = p) : p ∈ R.box θ := by
  refine ⟨R.here,?_⟩
  have land : R.foot p = p :=
    R.land_self (u := horiz c p) ⟨R.here,R.mid⟩ rfl
  have h := face_phase hc (horiz c p) θ (height c p,0)
  rw [cent] at h
  rw [land,h,phase_zero]
  exact Complex.one_mem_slitPlane

theorem local_source (hc : c ≠ 0) {θ : ℝ}
    (cent : face c (horiz c p) θ (height c p,0) = p)
    {O : Set P} (no : O ∈ 𝓝 (height c p, (0:ℝ))) :
    ∃ (V : Set P) (d : ℝ), IsOpen V ∧ (height c p, (0:ℝ)) ∈ V ∧ V ⊆ O ∧ 0 < d ∧
      ∀ t ∈ Ioo (-d) d, ∀ q ∈ V, f.T t (face c (horiz c p) θ q) ∈ R.box θ ∧
        R.inverseAt θ (f.T t (face c (horiz c p) θ q)) = (t,q) := by
  let q₀ : P := (height c p,0)
  let F := face c (horiz c p) θ
  have cf : Continuous (fun q : ℝ × P => f.T q.1 (F q.2)) :=
    f.cont.comp (continuous_fst.prodMk ((face_cont _ _ _).comp continuous_snd))
  have e : f.T 0 (F q₀) = p := (f.zero _).trans cent
  have nb := cf.continuousAt.preimage_mem_nhds (x := ((0:ℝ),q₀))
    ((R.box_open θ).mem_nhds (show f.T 0 (F q₀) ∈ R.box θ by rw [e]; exact R.box_here hc cent))
  obtain ⟨S,ns,W,nw,sw⟩ := mem_nhds_prod_iff.mp nb
  obtain ⟨r,hr,rs⟩ := Metric.mem_nhds_iff.mp ns
  have angle : ∀ᶠ q : P in 𝓝 q₀, |q.2| < Real.pi :=
    continuous_snd.continuousAt.abs.eventually_lt continuousAt_const
      (by change |(0:ℝ)| < Real.pi; simpa using Real.pi_pos)
  obtain ⟨V,sub,op,hv⟩ := mem_nhds_iff.mp (inter_mem no (inter_mem nw angle))
  refine ⟨V,min r R.δ,op,hv,sub.trans inter_subset_left,lt_min hr R.pos,?_⟩
  intro t ht q hq
  obtain ⟨a,b⟩ := lt_min_iff.mp (abs_lt.mpr ht)
  have ts : t ∈ S := rs (by simpa [Metric.mem_ball,Real.dist_eq] using a)
  have hz : f.T t (F q) ∈ R.box θ :=
    sw (show (t,q) ∈ S ×ˢ W from ⟨ts,(sub hq).2.1⟩)
  exact ⟨hz,R.inverse_forward hc θ b (sub hq).2.2 hz⟩

end Run

theorem face_order (f : Motion) {c : ℂ} (hc : c ≠ 0) (u θ : ℝ)
    {a b : P} {t : ℝ} (e : f.T t (face c u θ a) = face c u θ b) (nt : t ≠ 0) :
    a.1 ≠ b.1 := by
  intro eq
  apply wedge_avoid f (face c u θ a) nt
  rw [e]
  apply base_wedge hc (face_chart _ _ _ _) (face_chart _ _ _ _)
  rw [face_base hc,face_base hc,eq]

theorem face_rotate (c : ℂ) (u θ : ℝ) {a b : P} (e : a.1 = b.1) :
    rot (b.2-a.2) (face c u θ a) = face c u θ b := by
  unfold face
  rw [← rot_add,sub_add_cancel,e]

theorem richOfRegular (h : Regular f) : rich f := by
  obtain ⟨V,hv,der⟩ := h
  intro M hm U ou meet
  obtain ⟨c,A,e,hc,oa,⟨p,hp,mp⟩,sub,pe,distinct⟩ := slope_patch hm hv der ou meet
  have reg : A ⊆ region V c := sub.trans inter_subset_right
  obtain ⟨R⟩ := make_run der oa reg hp
  obtain ⟨θ,cent⟩ := face_center hc (reg hp).1
  let u := horiz c p
  let F := face c u θ
  let q₀ : P := (height c p,0)
  have near : ∀ᶠ q in 𝓝 q₀, F q ∈ A ∧ |q.2| < e/2 := by
    have a : F q₀ ∈ A := by rw [show F q₀ = p from cent]; exact hp
    exact ((face_cont c u θ).continuousAt.eventually_mem (oa.mem_nhds a)).and
      (continuous_snd.continuousAt.abs.eventually_lt continuousAt_const
        (by change |(0:ℝ)| < e/2; simpa using half_pos pe))
  obtain ⟨W,d,ow,qw,sw,pd,fw⟩ := R.local_source hc cent near
  have into : MapsTo F W A := fun _ h => (sw h).1
  have cut : ∀ a ∈ W, F a ∈ M → ∀ b ∈ W, a.1 = b.1 → b ≠ a → separate f (F a) (F b) := by
    intro a ha ma b hb first ne
    have n : b.2 - a.2 ≠ 0 := sub_ne_zero.mpr (fun h => ne (Prod.ext first.symm h))
    have l : |b.2 - a.2| < e := by
      have da := abs_lt.mp (sw ha).2
      have db := abs_lt.mp (sw hb).2
      rw [abs_lt]
      constructor <;> linarith
    have diff := distinct (F a) ⟨into ha,ma⟩ _ n l
    change slope V c (rot (b.2-a.2) (face c u θ a)).val ≠ _ at diff
    rw [face_rotate c u θ first] at diff
    apply slope_separate hv der hc (reg (into ha)) (reg (into hb)) _ diff.symm
    unfold F
    rw [face_base hc,face_base hc,first]
  let D : Panel f M U :=
    ⟨F,R.inverseAt θ,W,R.box θ,d,pd,ow,R.box_open θ,face_cont _ _ _,R.inverse_cont θ,fw,
      fun _ hz => R.inverse_back hc θ hz,⟨q₀,qw,show F q₀ ∈ M by rw [show F q₀ = p from cent]; exact mp⟩,
      fun _ h => (sub (into h)).1,fun _ _ _ _ _ h => face_order f hc u θ h,cut⟩
  exact D.disc hm

theorem partitionImpossible {Y : Type} [TopologicalSpace Y] [CompactSpace Y]
    [ConnectedSpace Y] [LocallyConnectedSpace Y] (F : Y → Set Y)
    (self : ∀ y, y ∈ F y) (same : ∀ x y, y ∈ F x → F y = F x)
    (closed : ∀ x, IsClosed (F x)) (conn : ∀ x, IsPreconnected (F x))
    (sep : ∀ x, ¬ IsPreconnected (F x)ᶜ) : False := by
  classical
  obtain ⟨r⟩ := (inferInstance : Nonempty Y)
  let S : Set (Set Y) := {U | ∃ x, r ∉ F x ∧ U = connectedComponentIn (F x)ᶜ r}
  have sat : ∀ U ∈ S, ∀ y ∈ U, F y ⊆ U := by
    rintro U ⟨x,hx,rfl⟩ y hy
    have dis : F y ⊆ (F x)ᶜ := by
      intro z hz hz'
      have eq : F y = F x := (same y z hz).symm.trans (same x z hz')
      exact connectedComponentIn_subset (F x)ᶜ r hy (eq ▸ self y)
    rw [connectedComponentIn_eq hy]
    exact (conn y).subset_connectedComponentIn (self y) dis
  have op : ∀ U ∈ S, IsOpen U := by
    rintro _ ⟨x,_,rfl⟩
    exact (closed x).isOpen_compl.connectedComponentIn
  have sub : ∀ U ∈ S, ¬ univ ⊆ U := by
    rintro _ ⟨x,_,rfl⟩ h
    exact connectedComponentIn_subset (F x)ᶜ r (h (mem_univ x)) (self x)
  have chain : ∀ c ⊆ S, IsChain (· ⊆ ·) c → c.Nonempty →
      ∃ ub ∈ S, ∀ s ∈ c, s ⊆ ub := by
    intro c hcs hc hn
    have : Nonempty c := ⟨⟨hn.choose,hn.choose_spec⟩⟩
    obtain ⟨x,hx⟩ : ∃ x, x ∉ ⋃₀ c := by
      by_contra! h
      have cov : univ ⊆ ⋃ u : c, (u : Set Y) := by
        rw [← sUnion_eq_iUnion]
        exact fun x _ => h x
      obtain ⟨i,hi⟩ := isCompact_univ.elim_directed_cover _
        (fun u : c => op u (hcs u.property)) cov hc.directedOn.directed_val
      exact sub _ (hcs i.property) hi
    have dis : ⋃₀ c ⊆ (F x)ᶜ := by
      rintro y ⟨U,hU,hy⟩ hxy
      have h' : x ∈ F y := by rw [same x y hxy]; exact self x
      exact hx ⟨U,hU,sat U (hcs hU) y hy h'⟩
    have hr : r ∈ ⋃₀ c := by
      obtain ⟨U,hU⟩ := hn
      obtain ⟨y,hy,rfl⟩ := hcs hU
      exact ⟨_,hU,mem_connectedComponentIn hy⟩
    have pre : IsPreconnected (⋃₀ c) := by
      apply IsPreconnected.sUnion_directed hc.directedOn
      intro U hU
      obtain ⟨_,_,rfl⟩ := hcs hU
      exact isPreconnected_connectedComponentIn
    exact ⟨_,⟨x,dis hr,rfl⟩,fun U hU y hy =>
      pre.subset_connectedComponentIn hr dis ⟨U,hU,hy⟩⟩
  obtain ⟨b,hb⟩ : ∃ b, b ∈ (F r)ᶜ := by
    by_contra! hn
    apply sep r
    have hh : (F r)ᶜ = ∅ := by ext y; simp [hn y]
    rw [hh]
    exact isPreconnected_empty
  have hrb : r ∉ F b := by
    intro hr
    exact hb (by rw [same b r hr]; exact self b)
  obtain ⟨U,_,hu,hmax⟩ := zorn_subset_nonempty S chain _ ⟨b,hrb,rfl⟩
  have ro : r ∈ U := by
    obtain ⟨_,h,rfl⟩ := hu
    exact mem_connectedComponentIn h
  have pu : IsPreconnected U := by
    obtain ⟨_,_,rfl⟩ := hu
    exact isPreconnected_connectedComponentIn
  obtain ⟨x,hx,hout⟩ : ∃ x ∈ closure U, x ∉ U := by
    by_contra! h
    exact sub U hu (isPreconnected_univ.subset_of_closure_inter_subset
      (op U hu) ⟨r,mem_univ r,ro⟩ (fun y hy => h y hy.1))
  have dis : U ⊆ (F x)ᶜ := by
    intro y hy hxy
    exact hout (sat U hu y hy (by rw [same x y hxy]; exact self x))
  obtain ⟨w,hw,hw'⟩ : ∃ w ∈ (F x)ᶜ, w ∉ U := by
    by_contra! h
    exact sep x (dis.antisymm h ▸ pu)
  have extU := pu.subset_closure (subset_insert x U)
    (insert_subset_iff.mpr ⟨hx,subset_closure⟩)
  have together := extU.union x (mem_insert x U) (self x) (conn x)
  have rw0 : r ∈ insert x U ∪ F x := Or.inl (mem_insert_of_mem x ro)
  have away : insert x U ∪ F x ⊆ (F w)ᶜ := by
    have hxy : ∀ y ∈ F x, y ∉ F w := by
      intro y hy hyw
      exact hw (by rw [← same x y hy, same w y hyw]; exact self w)
    rintro y ((rfl | hy) | hy)
    · exact hxy _ (self _)
    · intro hyw
      exact hw' (sat U hu y hy (by rw [same w y hyw]; exact self w))
    · exact hxy _ hy
  have inc := together.subset_connectedComponentIn rw0 away
  have back : connectedComponentIn (F w)ᶜ r ⊆ U :=
    hmax ⟨w,away rw0,rfl⟩ (fun y hy => inc (Or.inl (mem_insert_of_mem x hy)))
  exact hout (back (inc (Or.inr (self x))))

theorem impossible (h : Regular f) : False := by
  obtain ⟨hX,hL⟩ := sphereFacts
  let : ConnectedSpace X := hX
  let : LocallyConnectedSpace X := hL
  have hd := richOfRegular h
  have hc := continueTimes (auxiliaryMarks hd)
  have he := uniqueEnds hd hc
  have hr := closedFromVisits he
    (uniformFromWindows (makeWindows hd hc he) (compareWindows hd hc he))
  refine partitionImpossible (family f) (fun _ => rfl) ?_
    (fun x => (familyProperties he hr x).1)
    (fun x => (familyProperties he hr x).2.1) ?_
  · intro x y hy
    change ends f y 1 = ends f x 1 at hy
    unfold family
    rw [hy]
  intro x hp
  have hm := (he x).1
  obtain ⟨a,ha⟩ := hm.1.1
  obtain ⟨D,hg,_⟩ := hd _ hm univ isOpen_univ ⟨a, mem_univ a, ha⟩
  obtain ⟨ht,h1,h2⟩ := returnControl hc hm D hg
  have hs := horizontal he hr hm D hg h1 h2
  obtain ⟨s,hn⟩ := obstruction he hr x D hg ht (twoSides he hr x D hg hs) hp
  exact hn (signsTrivial s)

end
end FiberProof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_514683.main) := by
  rintro ⟨V,T,hV,_,hc,h0,ha,hd,hn⟩
  exact FiberProof.impossible (f := ⟨T,hc,h0,ha,hn⟩) ⟨V,hV,hd⟩
