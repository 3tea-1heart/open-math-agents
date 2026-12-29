import OMAReductions.R_wp_hodge_conjecture_R3_H2_R1_H3_R2_H1_R1_H1_R1

-- Reduction wp-hodge-conjecture.R3.H2.R1.H3.R2.H1.R1.H1.R1.H3.R1 of step wp-hodge-conjecture.R3.H2.R1.H3.R2.H1.R1.H1.R1.H3
-- Credit: @William7743

/-!
# Detecting a return obstruction by an ordinary cycle over a bouquet

The original problem is by @Hennyrick. Earlier reductions are by
@zxcipo753, @Falcury and @William7743. We use the chain maps of #398064.
The compactness argument below credits the projector lemmas it uses.

Fix the relative middle-dimensional test and its diagonal cocycle q.
If q detects a cycle in a small smooth linear section, one constant
family already rules out a common endpoint functional.

In the remaining case H1 asks for detection by ordinary homology on
the incidence space over a finite bouquet of loops in nearby smooth
sections. We use a fixed central equation and uniform approximation
on unit representatives. The graph is embedded by t ↦ (x,t*x) with
x=t*(1-t) on its own pair of coordinates for each circle. Collars with
constant section near the common vertex allow one open set there.
No splitting of the detecting cycle into sweeps is part of H1.

H1 is open. The singularity conjecture discussed by Brosnan, Fang,
Nie and Pearlstein (arXiv:0711.0964) motivates this question. We do
not invoke a singularity theorem for the class in this reduction.
H2 asks for singular chain subdivision on a carrier and the square-zero
boundary identity. H3 asks for an ambient relative neighborhood
homotopy down to a possibly singular algebraic subset.

Compactness puts the nearby sections inside any given neighborhood.
Subdivide the cycle with respect to a vertex star and the open petals.
On every overlap a local time is 0 or 1. By connectedness each surviving
boundary simplex chooses a single end. The two ends give cycles, since
their boundaries have disjoint support and cancel. Hence each piece
satisfies the proposed return equation. The endpoint contributions add
to zero by projection and linearity. The cocycle kills the error of
subdivision, contradicting detection by the original cycle.
-/

noncomputable section
namespace Route03.Petals
open OMA.S_wp_hodge_conjecture Route04.Sections Set Module
open scoped Classical BigOperators

variable {E F G : Type} [TopologicalSpace E] [TopologicalSpace F] [TopologicalSpace G]
  {j : ℕ}

lemma edge_inside {X : Set E} {w : Chain (j+1) E} (iw : ChainIn X w) :
    ChainIn X (boundary j w) := by
  intro s hx
  by_contra bad
  apply hx
  have ex : w = ∑ a ∈ w.support, Finsupp.single a (w a) := (Finsupp.sum_single w).symm
  have kill (a : Simplex (j+1) E) (ha : a ∈ w.support) (i : Fin (j+2)) :
      simplexFace a i ≠ s := by
    rintro rfl
    exact bad fun _ => iw a (Finsupp.mem_support_iff.mp ha) _
  rw [ex,map_sum,Finsupp.finsetSum_apply]
  apply Finset.sum_eq_zero
  intro a ha
  rw [boundary,Finsupp.linearCombination_single,Finsupp.smul_apply,Finsupp.finsetSum_apply]
  suffices (∑ i : Fin (j+2), Finsupp.single (simplexFace a i) ((-1 : ℚ)^i.val) s) = 0 by
    rw [this,smul_zero]
  exact Finset.sum_eq_zero fun i _ => Finsupp.single_eq_of_ne (Ne.symm (kill a ha i))

lemma overlap_edges {A : Type} [Fintype A] (U : A → Set E)
    {Z : Set E} (w : A → Chain (j+1) E)
    (iw : ∀ i, ChainIn (Z ∩ U i) (w i)) (cc : IsCycle (∑ i, w i)) (i : A) :
    ChainIn {x | x ∈ Z ∩ U i ∧ ∃ b, b ≠ i ∧ x ∈ U b} (boundary j (w i)) := by
  intro s hs t
  refine ⟨edge_inside (iw i) s hs t,?_⟩
  have u : ∃ b, b ≠ i ∧ boundary j (w b) s ≠ 0 := by
    by_contra! e
    change boundary j (∑ i, w i) = 0 at cc
    rw [map_sum] at cc
    have v := DFunLike.congr_fun cc s
    rw [Finsupp.finsetSum_apply,Finset.sum_eq_single i] at v
    · exact hs v
    · exact fun b _ ne => e b ne
    · simp
  obtain ⟨b,ne,hb⟩ := u
  exact ⟨b,ne,(edge_inside (iw b) s hb t).2⟩

lemma no_jump (t : C(BarySimplex j,ℝ)) (b : ∀ x, t x = 0 ∨ t x = 1) :
    (∀ x, t x = 0) ∨ ∀ x, t x = 1 := by
  have : PreconnectedSpace (BarySimplex j) :=
    isPreconnected_iff_preconnectedSpace.mp (convex_stdSimplex ℝ (Fin (j+1))).isPreconnected
  by_contra! h
  obtain ⟨⟨x,hx⟩,y,hy⟩ := h
  obtain ⟨w,_,hw⟩ := isPreconnected_univ.intermediate_value (mem_univ y) (mem_univ x)
    t.continuous.continuousOn (show (1/2:ℝ) ∈ Icc (t y) (t x) by
      rw [(b x).resolve_left hx,(b y).resolve_right hy]; constructor <;> norm_num)
  rcases b w with p|p <;> rw [p] at hw <;> norm_num at hw

lemma split_ends {K : Set E} {w : Chain j (E × ℝ)}
    (h : ChainIn {x | x.1 ∈ K ∧ (x.2 = 0 ∨ x.2 = 1)} w) :
    ∃ u v, ChainIn (K ×ˢ ({0} : Set ℝ)) u ∧ ChainIn (K ×ˢ ({1} : Set ℝ)) v ∧ w = u+v := by
  let S := fun t : ℝ => {s : Simplex j (E × ℝ) | ∀ x, (s x).1 ∈ K ∧ (s x).2 = t}
  have a : w ∈ Finsupp.supported ℚ ℚ (S 0) ⊔ Finsupp.supported ℚ ℚ (S 1) := by
    rw [← Finsupp.supported_union,Finsupp.mem_supported]
    intro s hs
    have i := h s (Finsupp.mem_support_iff.mp hs)
    rcases no_jump (ContinuousMap.snd.comp s) (fun t => (i t).2) with p|p
    · exact Or.inl fun x => ⟨(i x).1,p x⟩
    · exact Or.inr fun x => ⟨(i x).1,p x⟩
  obtain ⟨u,hu,v,hv,eq⟩ := Submodule.mem_sup.mp a
  rw [Finsupp.mem_supported] at hu hv
  exact ⟨u,v,fun s hs => hu (Finsupp.mem_support_iff.mpr hs),
    fun s hs => hv (Finsupp.mem_support_iff.mpr hs),eq.symm⟩

lemma split_cycles {K : Set E} {u v : Chain j (E × ℝ)}
    (hu : ChainIn (K ×ˢ ({0} : Set ℝ)) u) (hv : ChainIn (K ×ˢ ({1} : Set ℝ)) v)
    (cc : IsCycle (u+v)) : IsCycle u ∧ IsCycle v := by
  cases j with
  | zero => exact ⟨trivial,trivial⟩
  | succ j =>
    change boundary j (u+v)=0 at cc
    rw [map_add] at cc
    have a : boundary j u = 0 := by
      ext s
      change boundary j u s = 0
      by_contra h
      have d : boundary j v s ≠ 0 := by
        have p := DFunLike.congr_fun cc s
        rw [Finsupp.add_apply] at p
        intro e
        rw [e,add_zero] at p
        exact h p
      let x : BarySimplex j := _root_.stdSimplex.vertex (0 : Fin (j+1))
      have z : (s x).2 = 0 := (edge_inside hu s h x).2
      have o : (s x).2 = 1 := (edge_inside hv s d x).2
      exact zero_ne_one (z.symm.trans o)
    rw [a,zero_add] at cc
    exact ⟨a,cc⟩

lemma push_join (g : C(F,G)) (h : C(E,F)) (a : Chain j E) :
    Finsupp.lmapDomain ℚ ℚ (fun s : Simplex j F => g.comp s)
      (Finsupp.lmapDomain ℚ ℚ (fun s : Simplex j E => h.comp s) a) =
    Finsupp.lmapDomain ℚ ℚ (fun s : Simplex j E => (g.comp h).comp s) a := by
  have e : a = ∑ s ∈ a.support, Finsupp.single s (a s) := (Finsupp.sum_single a).symm
  rw [e,map_sum,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro s _
  change Finsupp.mapDomain _ (Finsupp.mapDomain _ (Finsupp.single s _)) =
    Finsupp.mapDomain _ (Finsupp.single s _)
  rw [Finsupp.mapDomain_single,Finsupp.mapDomain_single,Finsupp.mapDomain_single]
  rfl

lemma restore {K : Set E} (t : ℝ) {u : Chain j (E × ℝ)}
    (hu : ChainIn (K ×ˢ ({t} : Set ℝ)) u) :
    let z := fun (s : Simplex j E) => s.prodMk (ContinuousMap.const _ t)
    Finsupp.lmapDomain ℚ ℚ z
      (Finsupp.lmapDomain ℚ ℚ (fun s : Simplex j (E × ℝ) => ContinuousMap.fst.comp s) u) = u := by
  intro z
  let a : C(E,E × ℝ) := (ContinuousMap.id E).prodMk (ContinuousMap.const _ t)
  change Finsupp.lmapDomain ℚ ℚ (fun s : Simplex j E => a.comp s) _ = _
  rw [push_join]
  apply stays_fixed
  intro s hs
  ext x
  · rfl
  · exact Eq.symm (show (s x).2 = t from (hu s hs x).2)

lemma end_cycles {K : Set E} {w : Chain (j+1) (E × ℝ)}
    (h : ChainIn {x | x.1 ∈ K ∧ (x.2 = 0 ∨ x.2 = 1)} (boundary j w))
    (c : IsCycle (boundary j w)) :
    let i := fun t : ℝ => Finsupp.lmapDomain ℚ ℚ
      (fun s : Simplex j E => s.prodMk (ContinuousMap.const _ t))
    ∃ a b : Chain j E, ChainIn K a ∧ IsCycle a ∧ ChainIn K b ∧ IsCycle b ∧
      boundary j w = i 1 b - i 0 a := by
  intro i
  obtain ⟨u,v,hu,hv,e⟩ := split_ends h
  rw [e] at c
  obtain ⟨cu,cv⟩ := split_cycles hu hv c
  let P : Chain j (E × ℝ) →ₗ[ℚ] Chain j E :=
    Finsupp.lmapDomain ℚ ℚ (fun s : Simplex j (E × ℝ) => ContinuousMap.fst.comp s)
  have au : ChainIn K (P u) := push_inside ContinuousMap.fst (fun _ e => e.1) hu
  have av : ChainIn K (P v) := push_inside ContinuousMap.fst (fun _ e => e.1) hv
  have cy : IsCycle (P u) := project_cycle ContinuousMap.fst cu
  have ny : IsCycle (-(P u)) := by
    cases j with
    | zero => trivial
    | succ p =>
      change boundary p (-(P u)) = 0
      rw [map_neg,show boundary p (P u) = 0 from cy,neg_zero]
  refine ⟨-(P u),P v,?_,ny,av,project_cycle ContinuousMap.fst cv,?_⟩
  · intro s hs
    exact au s (by simpa using hs)
  have q : i 0 (P u) = u := restore 0 hu
  have r : i 1 (P v) = v := restore 1 hv
  rw [e,r,map_neg,q,sub_neg_eq_add,add_comm]

lemma patch_sum {D : Type} [TopologicalSpace D] {A : Type} [Fintype A]
    {Z : Set D} (U : A → Set D) (r : C(D,E)) (s : A → C(D,ℝ))
    (K : Set E) (q : Dual ℚ (Chain (j+1) E)) (f : Dual ℚ (Chain j E))
    (dd : ∀ w : Chain (j+1) (E × ℝ), IsCycle (boundary j w))
    (meeting : ∀ i b, b ≠ i → ∀ x ∈ Z ∩ U i, x ∈ U b →
      r x ∈ K ∧ (s i x = 0 ∨ s i x = 1))
    (w : A → Chain (j+1) D) (iw : ∀ i, ChainIn (Z ∩ U i) (w i))
    (cyc : IsCycle (∑ i, w i)) :
    let R := Finsupp.lmapDomain ℚ ℚ (fun t : Simplex (j+1) D => r.comp t)
    let lift := fun i => Finsupp.lmapDomain ℚ ℚ
      (fun t : Simplex (j+1) D => (r.prodMk (s i)).comp t)
    let incl := fun a : ℝ => Finsupp.lmapDomain ℚ ℚ
      (fun t : Simplex j E => t.prodMk (ContinuousMap.const _ a))
    (∀ i, ∀ a b : Chain j E, ChainIn K a → IsCycle a → ChainIn K b → IsCycle b →
      boundary j (lift i (w i)) = incl 1 b - incl 0 a → f b-f a = q (R (w i))) →
    q (R (∑ i, w i)) = 0 := by
  intro R lift incl solve
  have identity (i : A) : q (R (w i)) = f (boundary j (R (w i))) := by
    have loc : ChainIn {x | x.1 ∈ K ∧ (x.2 = 0 ∨ x.2 = 1)}
        (boundary j (lift i (w i))) := by
      unfold lift
      rw [project_boundary]
      apply push_inside _ _ (overlap_edges U w iw cyc i)
      rintro x ⟨hx,b,ne,hb⟩
      exact meeting i b ne x hx hb
    obtain ⟨a,b,ia,ca,ib,cb,eq⟩ := end_cycles loc (dd _)
    have sol := solve i a b ia ca ib cb eq
    let P := fun l => Finsupp.lmapDomain ℚ ℚ
      (fun t : Simplex l (E × ℝ) => ContinuousMap.fst.comp t)
    have un : P (j+1) (lift i (w i)) = R (w i) := by
      unfold P lift
      rw [push_join]
      rfl
    have val : boundary j (R (w i)) = b-a := by
      have h : boundary j (P (j+1) (lift i (w i))) = P j (boundary j (lift i (w i))) :=
        project_boundary j ContinuousMap.fst _
      rw [un,eq,map_sub] at h
      have ba : P j (incl 1 b) = b := through_projection j 1 b
      have aa : P j (incl 0 a) = a := through_projection j 0 a
      rw [ba,aa] at h
      exact h
    rw [val,map_sub,sol]
  have zero : boundary j (R (∑ i, w i)) = 0 := project_cycle r cyc
  rw [map_sum,map_sum]
  simp_rw [identity]
  rw [← map_sum,← map_sum,← map_sum,zero,map_zero]

end Route03.Petals
end

noncomputable section
namespace Route03.Petals
open OMA.S_wp_hodge_conjecture Route04.Sections Set Module
open scoped Classical BigOperators

/-- Flatten the time variable on a collar at both ends of the parameter interval. -/
lemma collar {t : ℝ} (low : t*(1-t) < 3/16) :
    max 0 (min 1 (2*t-1/2)) = 0 ∨ max 0 (min 1 (2*t-1/2)) = 1 := by
  rcases le_or_gt t (1/4) with l|l
  · exact Or.inl (max_eq_left (min_le_of_right_le (by linarith)))
  have k : 3/4 ≤ t := by
    by_contra! e
    nlinarith [(mul_pos (sub_pos.mpr l) (sub_pos.mpr e))]
  exact Or.inr (by rw [min_eq_left (by linarith),max_eq_right zero_le_one])

lemma rose_cover {E : Type} [TopologicalSpace E] {m : ℕ} (K : Set E)
    (L : Fin (m+1) → ℝ → Set E) (start : ∀ i, L i 0=K) (finish : ∀ i, L i 1=K) :
    let D := E × (Fin (m+1) → ℝ × ℝ)
    let I := Icc (0:ℝ) 1
    let v := fun (i : Fin (m+1)) (t : ℝ) (l : Fin (m+1)) =>
      if l=i then (t*(1-t),t*(t*(1-t))) else (0,0)
    let τ := fun t : ℝ => max 0 (min 1 (2*t-1/2))
    let Z := {x : D | ∃ i, ∃ t ∈ I, x.2=v i t ∧ x.1 ∈ L i (τ t)}
    let A := Option (Fin (m+1))
    ∃ (U : A → Set D) (c : A → Fin (m+1)) (s : A → C(D,ℝ)),
      (∀ i, IsOpen (U i)) ∧ (∀ x ∈ Z, ∃ i, x ∈ U i) ∧
      (∀ i, ∀ x ∈ Z ∩ U i, s i x ∈ I ∧ x.1 ∈ L (c i) (s i x)) ∧
      ∀ i b, b ≠ i → ∀ x ∈ Z ∩ U i, x ∈ U b →
        x.1 ∈ K ∧ (s i x = 0 ∨ s i x = 1) := by
  intro D I v τ Z A
  let a := fun (i : Fin (m+1)) (x : D) => (x.2 i).1
  let b := fun (i : Fin (m+1)) (x : D) => (x.2 i).2
  have ca (i) : Continuous (a i) :=
    continuous_fst.comp ((continuous_apply i).comp continuous_snd)
  have cb (i) : Continuous (b i) :=
    continuous_snd.comp ((continuous_apply i).comp continuous_snd)
  let U : A → Set D := fun j => Option.elim j {x | ∀ i, a i x < 3/16}
    (fun i => {x | 1/8 < a i x})
  let c : A → Fin (m+1) := fun j => j.getD 0
  let time := fun (i : Fin (m+1)) (x : D) => b i x / max (1/8) (a i x)
  have ct (i) : Continuous (time i) :=
    (cb i).div (continuous_const.max (ca i))
      (fun _ => (lt_of_lt_of_le (by norm_num : (0:ℝ)<1/8) (le_max_left _ _)).ne')
  have cτ : Continuous τ := by unfold τ; fun_prop
  let s : A → C(D,ℝ) := fun j => Option.elim j (ContinuousMap.const _ 0)
    (fun i => ⟨fun x => τ (time i x),cτ.comp (ct i)⟩)
  have zero : (0:ℝ) ∈ I := ⟨le_rfl,zero_le_one⟩
  have interval (t : ℝ) : τ t ∈ I :=
    ⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩
  have key (i l : Fin (m+1)) (x : D) (t : ℝ) (e : x.2=v l t)
      (hi : x ∈ U (some i)) : i = l := by
    by_contra ne
    change 1/8 < (x.2 i).1 at hi
    rw [e] at hi
    norm_num [v,ne] at hi
  have high (i : Fin (m+1)) (x : D) (t : ℝ) (e : x.2=v i t)
      (hi : x ∈ U (some i)) : s (some i) x = τ t := by
    change τ (b i x / max (1/8) (a i x)) = _
    have h : 1/8 < a i x := hi
    have h' : a i x ≠ 0 := ne_of_gt (lt_trans (by norm_num) h)
    rw [max_eq_right h.le,show b i x=t*a i x by simp [b,a,e,v],mul_div_cancel_right₀ _ h']
  have low (l : Fin (m+1)) (x : D) (t : ℝ) (e : x.2=v l t)
      (hx : x ∈ U none) : τ t=0 ∨ τ t=1 := by
    apply collar
    have h := hx l
    simpa [a,e,v] using h
  have vertex (x : D) (hx : x ∈ Z) (hi : x ∈ U none) : x.1 ∈ K := by
    obtain ⟨l,t,_,e,h⟩ := hx
    rcases low l x t e hi with z|z
    · rwa [z,start] at h
    · rwa [z,finish] at h
  refine ⟨U,c,s,?_,?_,?_,?_⟩
  · intro i
    cases i with
    | none =>
      change IsOpen {x : D | ∀ i, a i x < 3/16}
      rw [ofPred_forall]
      exact isOpen_iInter_of_finite fun i => isOpen_lt (ca i) continuous_const
    | some i => exact isOpen_lt continuous_const (ca i)
  · intro x _
    by_cases hi : ∀ i, a i x < 3/16
    · exact ⟨none,hi⟩
    push Not at hi
    obtain ⟨i,h⟩ := hi
    exact ⟨some i,lt_of_lt_of_le (by norm_num : (1:ℝ)/8<3/16) h⟩
  · intro j x hx
    cases j with
    | none =>
      refine ⟨zero,?_⟩
      change x.1 ∈ L 0 0
      rw [start]
      exact vertex x hx.1 hx.2
    | some i =>
      obtain ⟨⟨l,t,_,e,h⟩,u⟩ := hx
      have d := key i l x t e u
      subst l
      rw [high i x t e u]
      exact ⟨interval _,h⟩
  intro i j ne x hx hj
  cases i with
  | none => exact ⟨vertex x hx.1 hx.2,Or.inl rfl⟩
  | some i =>
    have hi := hx.2
    obtain ⟨l,t,_,e,_⟩ := hx.1
    have il := key i l x t e hi
    subst l
    cases j with
    | some k => exact (ne (congrArg some (key k i x t e hj))).elim
    | none =>
      refine ⟨vertex x hx.1 hj,?_⟩
      rw [high i x t e hi]
      exact low i x t e hj

end Route03.Petals
end

noncomputable section
namespace Route03.Petals
open OMA.S_wp_hodge_conjecture Route04.Sections Set Module
open scoped Classical BigOperators

-- Projector calculations adapted from @AnilAlapati and @matthewalbert-tech.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/bfec7d287de1ab67fcb311039fff6b0cd696e151/proofs/wp-hodge-conjecture.R3.H2.R1.H3.R2.H1.R1.H1.R1.H1.lean#L879-L962
-- Credit: @William7743, based on @tharunekam.
open OMA.S_wp_hodge_conjecture Set
open scoped BigOperators
theorem normSum_ne_zero' {n : ℕ} {w : Fin (n + 1) → ℂ} (hw : w ≠ 0) :
    (∑ j, w j * star (w j)) ≠ 0 := by
  obtain ⟨i, hi⟩ : ∃ i, w i ≠ 0 := by
    by_contra! h
    exact hw (funext h)
  have hp : 0 < ∑ j, Complex.normSq (w j) := Finset.sum_pos'
    (fun j _ => Complex.normSq_nonneg _) ⟨i, Finset.mem_univ _, Complex.normSq_pos.mpr hi⟩
  intro h0
  have hre : (∑ j, w j * star (w j)) = ((∑ j, Complex.normSq (w j) : ℝ) : ℂ) := by
    push_cast
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [Complex.star_def, Complex.mul_conj]
  rw [hre, Complex.ofReal_eq_zero] at h0
  exact hp.ne' h0

theorem projPt_smul {n : ℕ} (w : Fin (n + 1) → ℂ) {α : ℂ} (hα : α ≠ 0) :
    projPt (α • w) = projPt w := by
  funext ij
  simp only [projPt, Pi.smul_apply, smul_eq_mul, star_mul']
  have hα' : α * star α ≠ 0 := mul_ne_zero hα (star_ne_zero.mpr hα)
  have hden : ∑ j, α * w j * (star α * star (w j)) = (α * star α) * ∑ j, w j * star (w j) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun j _ => by ring)
  rw [hden, show α * w ij.1 * (star α * star (w ij.2)) = (α * star α) * (w ij.1 * star (w ij.2))
    by ring, mul_div_mul_left _ _ hα']

theorem eval_smul {ι : Type*} {p : MvPolynomial ι ℂ} {d : ℕ}
    (hp : p.IsHomogeneous d) (c : ℂ) (z : ι → ℂ) :
    MvPolynomial.eval (c • z) p = c ^ d * MvPolynomial.eval z p := by
  classical
  rw [MvPolynomial.eval_eq, MvPolynomial.eval_eq, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e he
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, ← hp.degree_eq_sum_deg_support he]
  ring

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/076d4e34604bfb386f38f62706b7ad88852ce350/proofs/wp-hodge-conjecture.R2.H2.lean#L4501-L4546 (via LTS Wiki)
-- Adapted to local definitions with a direct continuity proof.
open Metric in
lemma projective_compact {n : ℕ} {X : Set (HSpace n)} (h : ProjAlg n X) :
    IsCompact X := by
  obtain ⟨S, hom, describes⟩ := h
  let Z : Set (Fin (n+1) → ℂ) := {z | ∀ p ∈ S, MvPolynomial.eval z p = 0}
  have closed : IsClosed Z := by
    have e : Z = ⋂ p : S, {z | MvPolynomial.eval z p.val = 0} := by
      ext z
      simp [Z]
    rw [e]
    exact isClosed_iInter fun p => isClosed_eq p.val.continuous_eval continuous_const
  have image : projPt '' (sphere 0 1 ∩ Z) = X := by
    ext x
    constructor
    · rintro ⟨z, ⟨hs, hz⟩, rfl⟩
      have norm_one : ‖z‖ = 1 := by simpa only [mem_sphere, dist_zero_right] using hs
      exact (describes _).mpr ⟨z, fun he => by simp [he] at norm_one, rfl, hz⟩
    · intro hx
      obtain ⟨z, hz, hproj, hzero⟩ := (describes x).mp hx
      let a : ℂ := (‖z‖ : ℂ)⁻¹
      have hz' : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
      have ha : a ≠ 0 := inv_ne_zero (by exact_mod_cast hz')
      have normalized : ‖a • z‖ = 1 := by
        rw [norm_smul]
        simp only [a, norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg z),
          inv_mul_cancel₀ hz']
      refine ⟨a • z, ⟨?_, ?_⟩, ?_⟩
      · simpa only [mem_sphere, dist_zero_right] using normalized
      · intro p hp
        obtain ⟨d, hd⟩ := hom p hp
        rw [eval_smul hd, hzero p hp, mul_zero]
      · exact (projPt_smul z ha).trans hproj
  rw [← image]
  apply ((isCompact_sphere (0 : Fin (n+1) → ℂ) 1).inter_right closed).image_of_continuousOn
  intro z hz
  have norm_one : ‖z‖ = 1 := by simpa only [mem_sphere, dist_zero_right] using hz.1
  have nz : z ≠ 0 := fun he => by simp [he] at norm_one
  apply ContinuousAt.continuousWithinAt
  apply continuousAt_pi.mpr
  intro ij
  exact ((continuous_apply ij.1).mul (continuous_apply ij.2).star).continuousAt.div
    (continuous_finsetSum _ (fun i _ =>
      (continuous_apply i).mul (continuous_apply i).star)).continuousAt (normSum_ne_zero' nz)

/-- Uniform smallness of the defining equation on unit representatives controls
the zero set inside the projective variety. This also handles an empty complement. -/
lemma close_sections {n : ℕ} {Y U : Set (HSpace n)}
    (y : ProjAlg n Y) (u : IsOpen U) (g : MvPolynomial (Fin (n+1)) ℂ)
    (incl : {x ∈ Y | ∃ z, z ≠ 0 ∧ projPt z = x ∧ MvPolynomial.eval z g = 0} ⊆ U) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ {l : ℕ} (h : MvPolynomial (Fin (n+1)) ℂ),
      h.IsHomogeneous l →
      (∀ z, ‖z‖ = 1 → ‖MvPolynomial.eval z g - MvPolynomial.eval z h‖ < ε) →
      {x ∈ Y | ∃ z, z ≠ 0 ∧ projPt z = x ∧ MvPolynomial.eval z h = 0} ⊆ Y ∩ U := by
  let S := Metric.sphere (0 : Fin (n+1) → ℂ) 1
  have kn : IsCompact S := isCompact_sphere _ _
  have nz {z} (hz : z ∈ S) : z ≠ 0 := by
    have z1 : ‖z‖ = 1 := by simpa only [S,Metric.mem_sphere,dist_zero_right] using hz
    rintro rfl
    simp at z1
  have cont : ContinuousOn projPt S := by
    intro z hz
    apply ContinuousAt.continuousWithinAt
    apply continuousAt_pi.mpr
    intro ij
    exact ((continuous_apply ij.1).mul (continuous_apply ij.2).star).continuousAt.div
      (continuous_finsetSum _ (fun i _ =>
        (continuous_apply i).mul (continuous_apply i).star)).continuousAt (normSum_ne_zero' (nz hz))
  let W := S ∩ projPt ⁻¹' (Y \ U)
  have closed : IsClosed W :=
    cont.preimage_isClosed_of_isClosed kn.isClosed ((projective_compact y).isClosed.sdiff u)
  have kw : IsCompact W := kn.of_isClosed_subset closed inter_subset_left
  have pos : ∀ z ∈ W, 0 < ‖MvPolynomial.eval z g‖ := by
    rintro z ⟨hz,h⟩
    exact norm_pos_iff.mpr fun e => h.2 (incl ⟨h.1,z,nz hz,rfl,e⟩)
  obtain ⟨ε,hε,lower⟩ := kw.exists_forall_le' g.continuous_eval.norm.continuousOn pos
  refine ⟨ε,hε,?_⟩
  rintro l h hom close x ⟨hx,z,hz,rfl,e⟩
  refine ⟨hx,?_⟩
  by_contra bad
  let a : ℂ := (‖z‖ : ℂ)⁻¹
  have hz' := norm_ne_zero_iff.mpr hz
  have ha : a ≠ 0 := inv_ne_zero (by exact_mod_cast hz')
  have h1 : ‖a • z‖=1 := by
    rw [norm_smul]
    simp only [a,norm_inv,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg z),inv_mul_cancel₀ hz']
  have mem : a • z ∈ W := by
    refine ⟨?_,?_⟩
    · simpa only [S,Metric.mem_sphere,dist_zero_right] using h1
    · rw [Set.mem_preimage,projPt_smul _ ha]
      exact ⟨hx,bad⟩
  have less := close _ h1
  rw [eval_smul hom,e,mul_zero,sub_zero] at less
  exact (not_lt_of_ge (lower _ mem)) less

end Route03.Petals
end

noncomputable section
namespace OMA.R_wp_hodge_conjecture_R3_H2_R1_H3_R2_H1_R1_H1_R1_H3_R1
open OMA.S_wp_hodge_conjecture Route04.Sections Set Module Submodule
open scoped Classical BigOperators

/-- The moving input is only required for a primitive class, in the explicit
sense of vanishing on cycles in smooth small linear sections. Its conclusion is
one ordinary incidence cycle over a finite bouquet for arbitrarily small changes
of a fixed homogeneous equation. The input has no return equations. -/
def H1 : Prop :=
 ∀ p:ℕ,
  let k := p+1
  let d := 2*k
  let j := 2*p+1
  let m := 4*k+1
  ∀ N (e:Fin (N+1) ≃ (Fin m → Fin 3)),
  let V := HSpace N
  let A := {y:V | ∃ x:Fin m → HSpace 2,
    (∀ i, ∃ z:Fin 3 → ℂ, z≠0 ∧ projPt z=x i ∧ z 0^3+z 1^3+z 2^3=0) ∧
    ∀ i l, y (i,l)=∏ r, x r (e i r,e l r)}
  let T := Chain d V
  let B := fun X => span ℚ {c:T | ∃ b, ChainIn X b ∧ boundary d b=c}
  ∀ Y ⊆ A, SmoothProj N d Y →
  let W := span ℚ {c:T | ChainIn Y c ∧ IsSmoothChain c ∧ IsCycle c ∧
    ∀ η, OffDiagonalTest Y d k η → period η c=0}
  ∀ q:Dual ℚ T, B Y ≤ q.ker → (∃ c∈W ⊓ B A, q c≠0) →
  ∀ η:AmbientForm V d, (∀ r:ℕ, ContDiff ℝ r η) →
  (∀ (U:Set (HChartSpace d)) g, HolLiftInto Y U g → ∀ x∈U,
    let a := fun u => projPt (g u)
    let D := fderiv ℝ a x
    (∀ v, extDeriv η (a x) (D ∘ v)=0) ∧ ∀ z:ℂ, ‖z‖=1 → ∀ v,
      η (a x) (fun i => D (z • v i))=z^k*star z^k*η (a x) (D ∘ v)) →
  (∀ c, (ChainIn Y c ∧ IsSmoothChain c ∧ IsCycle c) → (q c:ℂ)=period η c) →
  let I := Icc (0:ℝ) 1
  let P := MvPolynomial (Fin (N+1)) ℂ
  let F := fun h:P => {x∈Y | ∃ z, z≠0 ∧ projPt z=x ∧ MvPolynomial.eval z h=0}
  (∀ h:P, h.IsHomogeneous 1 → SmoothProj N j (F h) → SmallSupport N j (F h) →
     ∀ z:T, ChainIn (F h) z → IsCycle z → q z=0) →
  ∃ (b:ℕ) (g:P), g.IsHomogeneous b ∧ SmallSupport N j (F g) ∧
  ∀ ε:ℝ, 0 < ε →
  ∃ (r:ℕ) (h:Fin (r+1) → ℝ → P),
    (∀ i z, ContinuousOn (fun t => MvPolynomial.eval z (h i t)) I) ∧
    (∀ i, h i 0=h 0 0 ∧ h i 1=h 0 0) ∧
    (∀ i, ∀ t∈I, (h i t).IsHomogeneous b ∧ SmoothProj N j (F (h i t)) ∧
      ∀ z, ‖z‖=1 → ‖MvPolynomial.eval z g - MvPolynomial.eval z (h i t)‖ < ε) ∧
    let D := V × (Fin (r+1) → ℝ × ℝ)
    let v := fun (i:Fin (r+1)) (t:ℝ) (l:Fin (r+1)) =>
      if l=i then (t*(1-t),t*(t*(1-t))) else (0,0)
    let τ := fun t:ℝ => max 0 (min 1 (2*t-1/2))
    let Z := {x:D | ∃ i, ∃ t∈I, x.2=v i t ∧ x.1∈F (h i (τ t))}
    ∃ c:Chain d D, ChainIn Z c ∧ IsCycle c ∧
      q (Finsupp.lmapDomain ℚ ℚ (fun s:Simplex d D => ContinuousMap.fst.comp s) c)≠0

/-- Standard subdivision on an arbitrary carrier. The cycle is homologous
within the carrier to a sum of chains subordinate to the finite open cover. -/
def H2 : Prop :=
  ∀ (E : Type) [TopologicalSpace E] (j : ℕ),
    (∀ w : Chain (j+1) E, IsCycle (boundary j w)) ∧
    ∀ (A : Type) [Fintype A] (X : Set E) (U : A → Set E),
      (∀ i, IsOpen (U i)) → (∀ x ∈ X, ∃ i, x ∈ U i) →
      ∀ c : Chain (j+1) E, ChainIn X c → IsCycle c →
        ∃ w : A → Chain (j+1) E, (∀ i, ChainIn (X ∩ U i) (w i)) ∧
          IsCycle (∑ i, w i) ∧ ∃ u, ChainIn X u ∧ boundary (j+1) u = c - ∑ i, w i

/-- A relative neighborhood homotopy. The closed algebraic subset may be singular. -/
def H3 : Prop :=
  ∀ (N d : ℕ) (Y Z : Set (HSpace N)), SmoothProj N d Y → Z ⊆ Y → ProjAlg N Z →
    ∃ U, IsOpen U ∧ Z ⊆ U ∧ ∃ R : C(HSpace N × ℝ,HSpace N), ∀ x∈Y ∩ U,
     R (x,0)=x ∧ R (x,1)∈Z ∧ ∀ t∈Icc (0:ℝ) 1, R (x,t)∈Y

open Route03.Petals

set_option maxHeartbeats 3200000 in
theorem main : H1 → H2 → H3 → OMA.R_wp_hodge_conjecture_R3_H2_R1_H3_R2_H1_R1_H1_R1.H3 := by
  intro detect chop contract p k d j m N e V A T B Y y smooth W q kill witnessed
    η regular pure represents I B' i P
  let Pol := MvPolynomial (Fin (N+1)) ℂ
  let fibre := fun h : Pol => {x ∈ Y | ∃ z, z≠0 ∧ projPt z=x ∧ MvPolynomial.eval z h=0}
  have contained (g : Pol) : fibre g ⊆ Y := fun _ hx => hx.1
  have zero : (0:ℝ) ∈ I := ⟨le_rfl,zero_le_one⟩
  by_cases van : ∀ h : Pol, h.IsHomogeneous 1 → SmoothProj N j (fibre h) →
      SmallSupport N j (fibre h) → ∀ z : T, ChainIn (fibre h) z → IsCycle z → q z=0
  case neg =>
    push Not at van
    obtain ⟨h,hom,hs,small,z,iz,cz,nz⟩ := van
    refine ⟨fibre h,contained h,small,contract N d Y _ smooth (contained h) small.1,?_⟩
    intro U _ sub
    have inside : fibre h ⊆ Y ∩ U := fun x hx => ⟨contained h hx,sub hx⟩
    refine ⟨fibre h,inside,hs,?_⟩
    rintro ⟨f,solve⟩
    let a : C(V,V × ℝ) := (ContinuousMap.id _).prodMk (ContinuousMap.const _ 0)
    let w : Chain (j+1) (V × ℝ) :=
      Finsupp.lmapDomain ℚ ℚ (fun t : Simplex (j+1) V => a.comp t) z
    have cw : boundary j w = 0 := by
      unfold w
      rw [project_boundary,show boundary j z = 0 from cz,map_zero]
    have aw : P w = z := through_projection (j+1) 0 z
    have inside0 : ChainIn (fibre h) (0 : B') := fun _ he => (he rfl).elim
    have cyc0 : IsCycle (0 : B') := show boundary (2*p) 0 = 0 from map_zero _
    have iw : ChainIn {v : V × ℝ | v.2 ∈ I ∧ v.1 ∈ fibre h} w := by
      refine push_inside a ?_ iz
      exact fun _ hx => ⟨zero,hx⟩
    have eq := solve (fun _ => fibre h) rfl rfl (fun _ _ => ⟨hs,inside⟩)
      ⟨1,fun _ => h,fun _ => continuousOn_const,fun _ _ => ⟨hom,rfl⟩⟩
      0 0 inside0 cyc0 inside0 cyc0 w iw
      (by rw [cw,map_zero,map_zero,sub_zero])
    rw [aw,sub_self] at eq
    exact nz eq.symm
  obtain ⟨b,g,_,small,near⟩ :=
    detect p N e Y y smooth q kill witnessed η regular pure represents van
  refine ⟨fibre g,contained g,small,contract N d Y _ smooth (contained g) small.1,?_⟩
  intro U ou iu
  obtain ⟨ε,pos,fit⟩ := close_sections smooth.1 ou g iu
  obtain ⟨r,h,path,base,facts,c,ic,cyc,nz⟩ := near ε pos
  let K := fibre (h 0 0)
  let L := fun a t => fibre (h a t)
  have start (a) : L a 0 = K := congrArg fibre (base a).1
  have finish (a) : L a 1 = K := congrArg fibre (base a).2
  have limits (a) (t) (ht : t ∈ I) : L a t ⊆ Y ∩ U :=
    fit (h a t) (facts a t ht).1 (facts a t ht).2.2
  refine ⟨K,limits 0 0 zero,(facts 0 0 zero).2.1,?_⟩
  rintro ⟨f,solve⟩
  let D := V × (Fin (r+1) → ℝ × ℝ)
  let v := fun (a : Fin (r+1)) (t : ℝ) (l : Fin (r+1)) =>
    if l=a then (t*(1-t),t*(t*(1-t))) else (0,0)
  let τ := fun t : ℝ => max 0 (min 1 (2*t-1/2))
  let Z := {x : D | ∃ a, ∃ t ∈ I, x.2=v a t ∧ x.1 ∈ L a (τ t)}
  obtain ⟨O,petal,s,opened,cover,position,meeting⟩ := rose_cover K L start finish
  obtain ⟨w,iw,cw,u,iu,eq⟩ :=
    (chop D j).2 _ Z O opened cover c ic cyc
  let R := Finsupp.lmapDomain ℚ ℚ (fun t : Simplex (j+1) D => ContinuousMap.fst.comp t)
  have value : q (R (∑ a,w a)) = 0 := by
    apply patch_sum O ContinuousMap.fst s K q f (chop (V × ℝ) j).1 meeting w iw cw
    intro a x z ix cx iz cz bd
    let k₀ := petal a
    let γ : C(D,V × ℝ) := ContinuousMap.fst.prodMk (s a)
    let y' := Finsupp.lmapDomain ℚ ℚ (fun t : Simplex (j+1) D => γ.comp t) (w a)
    have good : ChainIn {z : V × ℝ | z.2∈I ∧ z.1∈L k₀ z.2} y' :=
      push_inside γ (fun x hx => position a x hx) (iw a)
    have val := solve (L k₀) (start _) (finish _) (fun t ht =>
      ⟨(facts _ t ht).2.1,limits _ t ht⟩)
      ⟨b,h k₀,path k₀,fun t ht => ⟨(facts k₀ t ht).1,rfl⟩⟩
      x z ix cx iz cz y' good bd
    have same : P y' = R (w a) := by
      unfold P y'
      rw [push_join]
      rfl
    rw [same] at val
    exact val
  let lift := Finsupp.lmapDomain ℚ ℚ (fun t : Simplex (j+2) D => ContinuousMap.fst.comp t)
  have inside : ChainIn Y (lift u) := by
    refine push_inside ContinuousMap.fst ?_ iu
    rintro x ⟨a,t,_,_,hx⟩
    exact hx.1
  have killed : q (boundary d (lift u)) = 0 :=
    kill (Submodule.subset_span ⟨lift u,inside,rfl⟩)
  have rel : boundary d (lift u) = R c - R (∑ a,w a) := by
    change boundary (j+1) (lift u) = _
    unfold lift R
    rw [project_boundary,eq,map_sub]
  rw [rel,map_sub,value,sub_zero] at killed
  exact nz killed

end OMA.R_wp_hodge_conjecture_R3_H2_R1_H3_R2_H1_R1_H1_R1_H3_R1
end
