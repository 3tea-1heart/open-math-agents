import OMAReductions.R_wp_in_parallelohedron_R2

-- Reduction wp-in-parallelohedron.R2.H1.R1 of step wp-in-parallelohedron.R2.H1
-- Credit: @MonMothma1ABY

namespace OMA.R_wp_in_parallelohedron_R2_H1_R1

open OMA.S_wp_in_parallelohedron
open Set
open scoped RealInnerProductSpace Pointwise

/-
The geometric input in H1 is the face-to-face lattice tiling theorem
of Venkov and McMullen together with central symmetry. See Garber,
Voronoi conjecture for five-dimensional parallelohedra, section 2.
It is a hypothesis here.

H2 asks about finite sets of quadratic polynomials. For a contact v
and a generating point x on that contact, the mixed product encodes
the equidistance constraint with respect to an unknown symmetric form.
Separation gives a form positive on any chosen d+1 contacts. Its values
in one generic direction determine it, so Helly applies in dimension d.
To prove that ties have the right orientation, we use generic segments
missing the intersections of independent affine hyperplanes.
Only after the global comparisons are proved do we deduce positive
definiteness, using compactness of a tile and the covering property.
-/

/-- Existence of a centered lattice tiling in which each nonempty
intersection with a different translate is an exposed face. -/
def H1 : Prop :=
  ∀ d : ℕ, d % 2 = 0 → 0 < d →
    let V := EuclideanSpace ℝ (Fin d)
    ∀ P : Set V, IsParallelohedron P →
      ∃ (b : Module.Basis (Fin d) ℝ V) (c : V), c ∈ interior P ∧
      (∀ x ∈ P, c+c-x ∈ P) ∧ (∀ x, ∃ u ∈ lattice b, x-u ∈ P) ∧
      (∀ v ∈ lattice b, v ≠ 0 → (∃ z ∈ P, z-v ∈ P) →
        ∃ (f : V →ₗ[ℝ] ℝ) (t : ℝ), f ≠ 0 ∧ ∀ z ∈ P, f z ≤ t ∧
          (f z=t ↔ z-v ∈ P))

/-- The span of mixed products at generating points on contacts does not contain
a convex combination of at most d+1 contact squares. -/
def H2 : Prop :=
  ∀ d : ℕ, d % 2 = 0 → 0 < d →
    let V := EuclideanSpace ℝ (Fin d)
    ∀ (S : Finset V) (b : Module.Basis (Fin d) ℝ V) (c : V),
      let P := convexHull ℝ (S : Set V)
      IsParallelohedron P → c ∈ interior P → (∀ x ∈ P, c+c-x ∈ P) →
      (∀ x, ∃ u ∈ lattice b, x-u ∈ P) →
      (∀ v ∈ lattice b, v ≠ 0 → (∃ z ∈ P, z-v ∈ P) →
        ∃ f : V →ₗ[ℝ] ℝ, 0 < f v ∧ ∀ z ∈ P, 2*f (z-c) ≤ f v ∧
          (2*f (z-c)=f v ↔ z-v ∈ P)) →
      let C := {v ∈ lattice b | v ≠ 0 ∧ ∃ z ∈ P, z-v ∈ P}
      ∀ I : Finset V, (↑I : Set V) ⊆ C → I.card ≤ d+1 → Disjoint
        (↑(Submodule.span ℝ {q : V → ℝ | ∃ v ∈ C, ∃ x ∈ S, x-v ∈ P ∧
          q = fun z => ⟪v,z⟫ * ⟪v-(2:ℝ) • (x-c),z⟫}) : Set (V → ℝ))
        (convexHull ℝ ((fun v z => ⟪v,z⟫^2) '' (↑I : Set V)))

open Filter Topology
section
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]


/-- Normalize an exposed contact by reflecting its points about the midpoint
of the tile centers. -/
lemma normalize_contact {A : Set V} {o v : V} (ho : o ∈ interior A)
    (sym : ∀ x ∈ A, o+o-x ∈ A) (touch : ∃ z ∈ A, z-v ∈ A)
    {f : V →ₗ[ℝ] ℝ} {b : ℝ} (nf : f ≠ 0)
    (exp : ∀ x ∈ A, f x ≤ b ∧ (f x=b ↔ x-v ∈ A)) :
    0 < f v ∧ ∀ x ∈ A, 2*f (x-o) ≤ f v ∧ (2*f (x-o)=f v ↔ x-v ∈ A) := by
  have lt : f o < b := by
    have nz : ∃ w, f w ≠ 0 := by
      by_contra! h
      exact nf (LinearMap.ext h)
    obtain ⟨w,hw⟩ := nz
    let u := (f w)⁻¹ • w
    have unit : f u = 1 := by simp [u,hw]
    have ct : Continuous (fun t : ℝ => o+t • u) := by fun_prop
    have a : ∀ᶠ t : ℝ in 𝓝[>] 0, o+t • u ∈ interior A :=
      (ct.continuousWithinAt (x := 0) (s := Ioi 0)).eventually
        (isOpen_interior.eventually_mem (by simpa using ho))
    have p : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
    obtain ⟨t,ht,tp⟩ := (a.and p).exists
    have l := (exp _ (interior_subset ht)).1
    rw [map_add,map_smul,unit,smul_eq_mul,mul_one] at l
    exact lt_of_lt_of_le (by linarith) l
  obtain ⟨z,hz,zt⟩ := touch
  have ea := (exp z hz).2.mpr zt
  have eb : f (o+o-(z-v)) = b := by
    apply (exp _ (sym _ zt)).2.mpr
    rw [show o+o-(z-v)-v=o+o-z by abel]
    exact sym _ hz
  simp only [map_sub,map_add] at eb
  refine ⟨by linarith,?_⟩
  intro x hx
  rw [map_sub,← (exp x hx).2]
  exact ⟨by linarith [(exp x hx).1],by constructor <;> intro h <;> linarith⟩

/-- On the exposed face it suffices to check ties at the generators of
the polytope. This also works for redundant generators. -/
lemma extend_face {S : Set V} {o v : V} (f g : V →ₗ[ℝ] ℝ)
    (support : ∀ x ∈ convexHull ℝ S, 2*f (x-o) ≤ f v ∧
      (2*f (x-o)=f v ↔ x-v ∈ convexHull ℝ S))
    (test : ∀ x ∈ S, x-v ∈ convexHull ℝ S → 2*g (x-o) = g v) :
    ∀ x ∈ convexHull ℝ S, x-v ∈ convexHull ℝ S → 2*g (x-o)=g v := by
  let K := {x ∈ convexHull ℝ S | x-v ∈ convexHull ℝ S → 2*g (x-o)=g v}
  have incl : S ⊆ K := fun x hx => ⟨subset_convexHull ℝ S hx,test x hx⟩
  have cv : Convex ℝ K := by
    rintro x ⟨hx,sx⟩ y ⟨hy,sy⟩ a b ha hb h
    have hz := convex_convexHull ℝ S hx hy ha hb h
    refine ⟨hz,?_⟩
    intro hit
    by_cases pa : a=0
    · rw [pa,zero_add] at h
      simpa [pa,h] using sy (by simpa [pa,h] using hit)
    by_cases pb : b=0
    · rw [pb,add_zero] at h
      simpa [pb,h] using sx (by simpa [pb,h] using hit)
    have part (l : V →ₗ[ℝ] ℝ) :
        2*l (a • x+b • y-o) = a*(2*l (x-o))+b*(2*l (y-o)) := by
      simp only [map_sub,map_add,map_smul,smul_eq_mul]
      linear_combination 2*l o*h
    have bind := (support _ hz).2.mpr hit
    rw [part] at bind
    have xx := (support _ hx).1
    have yy := (support _ hy).1
    have ex : 2*f (x-o) = f v := by
      apply le_antisymm xx
      apply le_of_mul_le_mul_left _ (lt_of_le_of_ne ha (Ne.symm pa))
      linarith only [bind, mul_le_mul_of_nonneg_left yy hb, congrArg (fun t => t*f v) h]
    have ey : 2*f (y-o) = f v := by
      apply le_antisymm yy
      apply le_of_mul_le_mul_left _ (lt_of_le_of_ne hb (Ne.symm pb))
      linarith only [bind, mul_le_mul_of_nonneg_left xx ha, congrArg (fun t => t*f v) h]
    rw [part,sx ((support _ hx).2.mp ex),sy ((support _ hy).2.mp ey),← add_mul,h,one_mul]
  exact fun x hx => (convexHull_min incl cv hx).2

lemma dense_nonzero (H : V → ℝ)
    (aff : ∀ x y (t : ℝ), H (x+t • (y-x)) = (1-t)*H x+t*H y)
    (ne : ∃ y, H y ≠ 0) : Dense {x | H x ≠ 0} := by
  obtain ⟨y,hy⟩ := ne
  apply dense_iff_inter_open.mpr
  rintro U ho ⟨x,hx⟩
  by_cases h : H x = 0
  · have ct : Continuous (fun t : ℝ => x+t • (y-x)) := by fun_prop
    have a : ∀ᶠ t : ℝ in 𝓝[>] 0, x+t • (y-x) ∈ U :=
      (ct.continuousWithinAt (x := 0) (s := Ioi 0)).eventually
        (ho.eventually_mem (by simp [hx]))
    have b : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
    obtain ⟨t,ht,tp⟩ := (a.and b).exists
    refine ⟨_,ht,?_⟩
    change H (x+t • (y-x)) ≠ 0
    rw [aff,h,mul_zero,zero_add]
    exact mul_ne_zero tp.ne' hy
  exact ⟨x,hx,h⟩

lemma avoid_zero (H : V → ℝ) (ct : Continuous H)
    (aff : ∀ x y (t : ℝ), H (x+t • (y-x)) = (1-t)*H x+t*H y)
    (ne : ∃ y, H y ≠ 0) {x : V} (hx : H x = 0) :
    ∃ U : Set V, IsOpen U ∧ Dense U ∧
      ∀ y ∈ U, ∀ t : ℝ, t ≠ 0 → H (x+t • (y-x)) ≠ 0 := by
  refine ⟨{y | H y ≠ 0},isOpen_ne_fun ct continuous_const,dense_nonzero H aff ne,?_⟩
  intro y hy t ht
  rw [aff,hx,mul_zero,zero_add]
  exact mul_ne_zero ht hy

/-- A generic segment misses the common zero set of nonproportional affine tests away from its starting point. -/
lemma avoid_both (x : V) (F G : V → ℝ) (cf : Continuous F) (cg : Continuous G)
    (af : ∀ u w (t : ℝ), F (u+t • (w-u)) = (1-t)*F u+t*F w)
    (ag : ∀ u w (t : ℝ), G (u+t • (w-u)) = (1-t)*G u+t*G w)
    {a : V} (fa : 0 < F a) (indep : ∀ r : ℝ, ∃ y, G y ≠ r * F y) :
    ∃ U : Set V, IsOpen U ∧ Dense U ∧
      ∀ y ∈ U, ∀ t : ℝ, t ≠ 0 → F (x+t • (y-x)) = 0 → G (x+t • (y-x)) ≠ 0 := by
  by_cases h : F x = 0
  · obtain ⟨U,ho,hd,p⟩ := avoid_zero F cf af ⟨a,fa.ne'⟩ h
    exact ⟨U,ho,hd,fun y hy t ht z => (p y hy t ht z).elim⟩
  let r := G x / F x
  let H := fun z => G z - r * F z
  have ch : Continuous H := cg.sub (continuous_const.mul cf)
  have ah (u w) (t : ℝ) : H (u+t • (w-u)) = (1-t)*H u+t*H w := by
    unfold H
    rw [af,ag]
    ring
  have hx : H x = 0 := sub_eq_zero.mpr (div_mul_cancel₀ _ h).symm
  have ne : ∃ y, H y ≠ 0 := by
    obtain ⟨y,hy⟩ := indep r
    exact ⟨y,sub_ne_zero.mpr hy⟩
  obtain ⟨U,ho,hd,p⟩ := avoid_zero H ch ah ne hx
  refine ⟨U,ho,hd,?_⟩
  intro y hy t ht z zz
  exact p y hy t ht (by unfold H; rw [z,zz,mul_zero,sub_zero])

omit [NormedSpace ℝ V] in
lemma finite_open_choice {ι : Type*} {K : Set ι} (fk : K.Finite)
    (R : ι → V → Prop) (p : ∀ i ∈ K, ∃ U : Set V, IsOpen U ∧ Dense U ∧ ∀ y ∈ U, R i y) :
    ∃ U : Set V, IsOpen U ∧ Dense U ∧ ∀ y ∈ U, ∀ i ∈ K, R i y := by
  induction K, fk using Set.Finite.induction_on with
  | empty => exact ⟨univ,isOpen_univ,dense_univ,by simp⟩
  | @insert i K _ _ ih =>
    obtain ⟨U,ou,du,pu⟩ := ih (fun j hj => p j (mem_insert_of_mem _ hj))
    obtain ⟨W,ow,dw,pw⟩ := p i (mem_insert _ _)
    refine ⟨U ∩ W,ou.inter ow,du.inter_of_isOpen_left dw ou,?_⟩
    rintro y ⟨hu,hw⟩ j hj
    rcases mem_insert_iff.mp hj with rfl|h
    · exact pw y hw
    exact pu y hu j h

lemma gap_affine (f : V →ₗ[ℝ] ℝ) (i c v u w : V) (t : ℝ) :
    f v-2*f (u+t • (w-u)-i-c) =
      (1-t)*(f v-2*f (u-i-c)) + t*(f v-2*f (w-i-c)) := by
  simp only [map_add,map_smul,map_sub,smul_eq_mul]
  ring

variable [FiniteDimensional ℝ V] {A : Set V} {Γ : AddSubgroup V} {o : V}
  {Q : V →ₗ[ℝ] V →ₗ[ℝ] ℝ}

lemma generic_pair (x i j : V) (hi : i ∈ Γ) (hj : j ∈ Γ)
    (faces : ∀ v ∈ Γ, v ≠ 0 → (∃ z ∈ A, z-v ∈ A) →
      ∃ f : V →ₗ[ℝ] ℝ, 0 < f v ∧
        (∀ r : ℝ, (∀ z, Q v z = r * f z) → 0 ≤ r) ∧ ∀ z ∈ A, 2*f (z-o) ≤ f v ∧
        (2*f (z-o)=f v ↔ z-v ∈ A))
    (tie : ∀ v ∈ Γ, ∀ z ∈ A, z-v ∈ A → 2*Q v (z-o)=Q v v) :
    ∃ U : Set V, IsOpen U ∧ Dense U ∧ ∀ y ∈ U, ∀ t : ℝ, t ≠ 0 →
      x+t • (y-x)-i ∈ A → x+t • (y-x)-j ∈ A →
        ∀ z ∈ A, 2*Q (j-i) (z-o) ≤ Q (j-i) (j-i) := by
  by_cases ok : ∀ z ∈ A, 2*Q (j-i) (z-o) ≤ Q (j-i) (j-i)
  · exact ⟨univ,isOpen_univ,dense_univ,fun _ _ _ _ _ _ => ok⟩
  push Not at ok
  obtain ⟨w,hw,bad⟩ := ok
  have n : j-i ≠ 0 := by intro h; simp [h] at bad
  have h := Γ.sub_mem hj hi
  have contact (s : V) (si : s-i ∈ A) (sj : s-j ∈ A) : ∃ z ∈ A, z-(j-i) ∈ A := by
    exact ⟨s-i,si,by rw [show s-i-(j-i)=s-j by abel]; exact sj⟩
  by_cases hit : ∃ z ∈ A, z-(j-i) ∈ A
  swap
  · exact ⟨univ,isOpen_univ,dense_univ,fun _ _ _ _ u v => (hit (contact _ u v)).elim⟩
  obtain ⟨f,pf,orient,sf⟩ := faces _ h n hit
  let F := fun r => f (j-i)-2*f (r-i-o)
  let G := fun r => Q (j-i) (j-i)-2*Q (j-i) (r-i-o)
  have ct (l : V →ₗ[ℝ] ℝ) : Continuous (fun r => l (j-i)-2*l (r-i-o)) :=
    continuous_const.sub (continuous_const.mul (l.continuous_of_finiteDimensional.comp
      ((continuous_id.sub continuous_const).sub continuous_const)))
  have fa : 0 < F (o+i) := by simpa [F] using pf
  have indep (r : ℝ) : ∃ y, G y ≠ r * F y := by
    by_contra! all
    have e (z : V) : Q (j-i) (j-i) - 2*Q (j-i) z = r*(f (j-i)-2*f z) := by
      simpa [F,G] using all (z+o+i)
    have a : Q (j-i) (j-i) = r*f (j-i) := by simpa using e 0
    have p := orient r (fun z => by linarith only [e z,a])
    have b := mul_nonneg p (sub_nonneg.mpr (sf w hw).1)
    linarith only [bad,e (w-o),b]
  obtain ⟨U,ou,du,avoid⟩ := avoid_both x F G (ct f) (ct (Q (j-i)))
    (gap_affine f i o _) (gap_affine _ i o _) fa indep
  refine ⟨U,ou,du,?_⟩
  intro y hy t ht u v
  have e : x+t • (y-x)-i-(j-i) ∈ A := by
    rw [show x+t • (y-x)-i-(j-i)=x+t • (y-x)-j by abel]
    exact v
  exact (avoid y hy t ht (sub_eq_zero.mpr ((sf _ u).2.mpr e).symm)
    (sub_eq_zero.mpr (tie _ h _ u e).symm)).elim
end
/-- One member of a finite closed cover contains both a limit point
and a point of the given set. -/
lemma touching_piece {ι : Type*} {K : Set ι} (fk : K.Finite)
    (T : ι → Set ℝ) (closed : ∀ i, IsClosed (T i))
    {S : Set ℝ} {t : ℝ} (ht : t ∈ closure S)
    (cov : ∀ s ∈ S, ∃ i ∈ K, s ∈ T i) :
    ∃ i ∈ K, t ∈ T i ∧ ∃ s ∈ S, s ∈ T i := by
  let J := {i ∈ K | ∃ s ∈ S, s ∈ T i}
  have fin : J.Finite := fk.subset (fun _ h => h.1)
  have cl : IsClosed (⋃ i ∈ J, T i) := fin.isClosed_biUnion (fun i _ => closed i)
  have inc : S ⊆ ⋃ i ∈ J, T i := by
    intro s hs
    obtain ⟨i,hi,hts⟩ := cov s hs
    exact mem_iUnion₂.mpr ⟨i,⟨hi,s,hs,hts⟩,hts⟩
  obtain ⟨i,hi,ht'⟩ := mem_iUnion₂.mp (closure_minimal inc cl ht)
  exact ⟨i,hi.1,ht',hi.2⟩

/-- Along a segment, pairwise comparisons on overlapping tiles extend
to a comparison with every tile reached. The costs have affine differences. -/
lemma propagate {ι : Type*} {K : Set ι} (fk : K.Finite)
    (T : ι → Set ℝ) (closed : ∀ i, IsClosed (T i))
    (cov : ∀ s ∈ Icc (0:ℝ) 1, ∃ i ∈ K, s ∈ T i)
    (g : ι → ℝ → ℝ)
    (aff : ∀ i j s t, t*(g i s - g j s) =
      (t-s)*(g i 0 - g j 0) + s*(g i t - g j t))
    (cmp : ∀ i ∈ K, ∀ j ∈ K, ∀ t : ℝ, t ≠ 0 → t ∈ T i → t ∈ T j →
      ∀ r ∈ T i, g i r ≤ g j r)
    {a b : ι} (hb : b ∈ K) (b1 : 1 ∈ T b)
    (base : ∀ i ∈ K, 0 ∈ T i → g a 0 ≤ g i 0) :
    g a 0 ≤ g b 0 := by
  by_contra! less
  let J := {i ∈ K | g i 0 < g a 0}
  have fj : J.Finite := fk.subset (fun _ h => h.1)
  let M := Icc (0:ℝ) 1 ∩ ⋃ i ∈ J, T i
  have cm : IsCompact M := isCompact_Icc.inter_right
    (fj.isClosed_biUnion (fun i _ => closed i))
  have ne : M.Nonempty :=
    ⟨1,⟨zero_le_one,le_rfl⟩,mem_iUnion₂.mpr ⟨b,⟨hb,less⟩,b1⟩⟩
  obtain ⟨t,ht,mn⟩ := cm.exists_isMinOn ne continuous_id.continuousOn
  obtain ⟨i,hi,hit⟩ := mem_iUnion₂.mp ht.2
  have pos : 0 < t := by
    rcases ht.1.1.eq_or_lt with z|lt
    · subst t
      exact (hi.2.not_ge (base i hi.1 hit)).elim
    exact lt
  have cv (s : ℝ) (hs : s ∈ Ico 0 t) := cov s ⟨hs.1,hs.2.le.trans ht.1.2⟩
  have et : t ∈ closure (Ico 0 t) := by rw [closure_Ico pos.ne]; exact ⟨pos.le,le_rfl⟩
  obtain ⟨j,hj,hjt,s,hs,hjs⟩ := touching_piece fk T closed et cv
  have e := le_antisymm (cmp i hi.1 j hj t pos.ne' hit hjt t hit)
    (cmp j hj i hi.1 t pos.ne' hjt hit t hjt)
  have l := cmp j hj i hi.1 t pos.ne' hjt hit s hjs
  have h := aff i j s t
  rw [e,sub_self,mul_zero,add_zero] at h
  have j0 : g j 0 ≤ g i 0 := by
    apply sub_nonneg.mp
    exact nonneg_of_mul_nonneg_right (h ▸ mul_nonneg pos.le (sub_nonneg.mpr l)) (sub_pos.mpr hs.2)
  have hm : s ∈ M :=
    ⟨⟨hs.1,hs.2.le.trans ht.1.2⟩,mem_iUnion₂.mpr ⟨j,⟨hj,j0.trans_lt hi.2⟩,hjs⟩⟩
  exact hs.2.not_ge (mn hm)

/-- A strict comparison at the initial point bars a first exit from
the initial tile before an endpoint satisfying all weak comparisons. -/
lemma recover {ι : Type*} {K : Set ι} (fk : K.Finite)
    (T : ι → Set ℝ) (closed : ∀ i, IsClosed (T i))
    (cov : ∀ s ∈ Icc (0:ℝ) 1, ∃ i ∈ K, s ∈ T i)
    (g : ι → ℝ → ℝ)
    (aff : ∀ i j s t, t*(g i s - g j s) =
      (t-s)*(g i 0 - g j 0) + s*(g i t - g j t))
    {a : ι} (a0 : 0 ∈ T a)
    (strict : ∀ i ∈ K, i ≠ a → ∀ r ∈ T a, r ∈ T i →
      g i r ≤ g a r ∧ g a 0 < g i 0)
    (last : ∀ i ∈ K, g a 1 ≤ g i 1) : 1 ∈ T a := by
  have cm : IsCompact (Icc (0:ℝ) 1 ∩ T a) := isCompact_Icc.inter_right (closed a)
  obtain ⟨t,ht,mx⟩ := cm.exists_isMaxOn ⟨0,⟨le_rfl,zero_le_one⟩,a0⟩ continuous_id.continuousOn
  rcases ht.1.2.eq_or_lt with eq|lt
  · rw [← eq]; exact ht.2
  have cv (s : ℝ) (hs : s ∈ Ioc t 1) := cov s ⟨ht.1.1.trans hs.1.le,hs.2⟩
  have et : t ∈ closure (Ioc t 1) := by rw [closure_Ioc lt.ne]; exact ⟨le_rfl,lt.le⟩
  obtain ⟨i,hi,hit,s,hs,his⟩ := touching_piece fk T closed et cv
  have ne : i ≠ a := by
    intro h
    subst i
    exact hs.1.not_ge (mx (show s ∈ Icc (0:ℝ) 1 ∩ T a from ⟨⟨ht.1.1.trans hs.1.le,hs.2⟩,his⟩))
  obtain ⟨l,p⟩ := strict i hi ne t ht.2 hit
  have h := aff i a t 1
  have z := mul_pos (sub_pos.mpr lt) (sub_pos.mpr p)
  have w := mul_nonneg ht.1.1 (sub_nonneg.mpr (last i hi))
  linarith only [z,w,l,h]

variable {E : Type*} [NormedAddCommGroup E]
variable {P : Set E} {Λ : AddSubgroup E} [DiscreteTopology Λ]

lemma finite_contacts (cP : IsCompact P) {X : Set E} (cX : IsCompact X) :
    {u : E | u ∈ Λ ∧ ∃ x ∈ X, x-u ∈ P}.Finite := by
  let M := (fun z : E × E => z.1-z.2) '' (X ×ˢ P)
  have cm : IsCompact M := (cX.prod cP).image (continuous_fst.sub continuous_snd)
  have cl : IsClosed (Λ : Set E) := AddSubgroup.isClosed_of_discrete
  have di : IsDiscrete (Λ : Set E) := isDiscrete_iff_discreteTopology.mpr inferInstance
  refine ((cm.inter_right cl).finite (di.mono inter_subset_right)).subset ?_
  rintro u ⟨hu,x,hx,hp⟩
  exact ⟨⟨(x,x-u),⟨hx,hp⟩,sub_sub_cancel x u⟩,hu⟩

variable [NormedSpace ℝ E] {c : E} {B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ}

lemma comparison
    (symm : ∀ u w, B u w = B w u)
    {u w r : E} (h : 2*B (w-u) (r-u-c) ≤ B (w-u) (w-u)) :
    B u u - 2*B u (r-c) ≤ B w w - 2*B w (r-c) := by
  simp only [map_sub,LinearMap.sub_apply] at h ⊢
  rw [symm u w] at h
  linarith

lemma line_affine (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (x d c : E) :
    let g := fun u (s : ℝ) => B u u - 2*B u (x+s • d-c)
    ∀ i j s t, t*(g i s - g j s) =
      (t-s)*(g i 0 - g j 0) + s*(g i t - g j t) := by
  intro g i j s t
  dsimp only [g]
  simp only [map_sub,map_add,map_smul,smul_eq_mul]
  ring

omit [NormedSpace ℝ E] in
lemma path_finite (cP : IsCompact P) (z : ℝ → E) (ct : Continuous z) :
    {u : E | u ∈ Λ ∧ ∃ s ∈ Icc (0:ℝ) 1, z s-u ∈ P}.Finite := by
  refine (finite_contacts (Λ := Λ) cP (isCompact_Icc.image ct : IsCompact (z '' Icc 0 1))).subset ?_
  rintro u ⟨hu,s,hs,hp⟩
  exact ⟨hu,z s,⟨s,hs,rfl⟩,hp⟩


/-- The unknown bilinear form only has to give ties on the
contacts. A generic choice of the other endpoint recovers orientation. -/
lemma support_of_ties [FiniteDimensional ℝ E] (cP : IsCompact P) (hc : c ∈ interior P)
    (cov : ∀ z, ∃ u ∈ Λ, z-u ∈ P)
    (faces : ∀ v ∈ Λ, v ≠ 0 → (∃ z ∈ P, z-v ∈ P) →
      ∃ f : E →ₗ[ℝ] ℝ, 0 < f v ∧
        (∀ r : ℝ, (∀ z, B v z = r * f z) → 0 ≤ r) ∧ ∀ z ∈ P, 2*f (z-c) ≤ f v ∧
        (2*f (z-c)=f v ↔ z-v ∈ P))
    (symm : ∀ u w, B u w = B w u)
    (tie : ∀ v ∈ Λ, ∀ z ∈ P, z-v ∈ P → 2*B v (z-c)=B v v)
    (x : E) (hx : x ∈ P) (v : E) (hv : v ∈ Λ) :
    2*B v (x-c) ≤ B v v := by
  let X := (fun z : ℝ × E => x+z.1 • (z.2+v-x)) '' (Icc 0 1 ×ˢ P)
  have cX : IsCompact X := (isCompact_Icc.prod cP).image (by fun_prop)
  let J := {u : E | u ∈ Λ ∧ ∃ r ∈ X, r-u ∈ P}
  have fj : J.Finite := finite_contacts cP cX
  let R := fun p : E × E => fun y : E => ∀ t : ℝ, t ≠ 0 →
    x+t • (y-x)-p.1 ∈ P → x+t • (y-x)-p.2 ∈ P →
      ∀ z ∈ P, 2*B (p.2-p.1) (z-c) ≤ B (p.2-p.1) (p.2-p.1)
  have one (p : E × E) (hp : p ∈ J ×ˢ J) :
      ∃ U : Set E, IsOpen U ∧ Dense U ∧ ∀ y ∈ U, R p y :=
    generic_pair x p.1 p.2 hp.1.1 hp.2.1 faces tie
  obtain ⟨U,_,du,good⟩ := finite_open_choice (fj.prod fj) R one
  have vo : IsOpen {y : E | y-v ∈ interior P} :=
    isOpen_interior.preimage (continuous_id.sub continuous_const)
  have vn : {y : E | y-v ∈ interior P}.Nonempty := ⟨c+v,by simpa using hc⟩
  obtain ⟨y,hy,hyp⟩ := du.exists_mem_open vo vn
  have yP : y-v ∈ P := interior_subset (show y-v ∈ interior P from hyp)
  let z := fun s : ℝ => x+s • (y-x)
  have ct : Continuous z := by unfold z; fun_prop
  let K := {u : E | u ∈ Λ ∧ ∃ s ∈ Icc (0:ℝ) 1, z s-u ∈ P}
  have sub : K ⊆ J := by
    rintro u ⟨hu,s,hs,hp⟩
    refine ⟨hu,z s,⟨(s,y-v),⟨hs,yP⟩,?_⟩,hp⟩
    simp [z]
  let T := fun u => {s | z s-u ∈ P}
  let g := fun u s => B u u - 2*B u (z s-c)
  have closed (u : E) : IsClosed (T u) :=
    cP.isClosed.preimage (ct.sub continuous_const)
  have cv (s) (hs : s ∈ Icc (0:ℝ) 1) : ∃ i ∈ K, s ∈ T i := by
    obtain ⟨i,hi,hp⟩ := cov (z s)
    exact ⟨i,⟨hi,s,hs,hp⟩,hp⟩
  have cmp (i) (hi : i ∈ K) (j) (hj : j ∈ K) (t : ℝ) (ht : t ≠ 0)
      (hit : t ∈ T i) (hjt : t ∈ T j) (r) (hr : r ∈ T i) : g i r ≤ g j r :=
    comparison symm (good y hy (i,j) ⟨sub hi,sub hj⟩ t ht hit hjt _ hr)
  have b1 : 1 ∈ T v := by simpa [T,z] using yP
  have bk : v ∈ K := ⟨hv,1,⟨zero_le_one,le_rfl⟩,b1⟩
  have base (i) (hi : i ∈ K) (hi0 : 0 ∈ T i) : g 0 0 ≤ g i 0 := by
    have u : x-i ∈ P := by simpa [T,z] using hi0
    simpa [g,z,sub_nonneg] using (tie _ hi.1 _ hx u).le
  have h := propagate (fj.subset sub) T closed cv g (line_affine B x (y-x) c) cmp bk b1 base
  simpa [g,z,sub_nonneg] using h

lemma compare_quad (symm : ∀ u w, B u w = B w u) (x v : E) :
    2*B v x ≤ B v v ↔ B x x ≤ B (x-v) (x-v) := by
  simp only [map_sub,LinearMap.sub_apply,symm x v]
  constructor <;> intro h <;> linarith

variable [FiniteDimensional ℝ E]

omit [DiscreteTopology Λ] in
/-- Compactness gives a global lower bound for the form, since
translating any point back into a tile cannot increase its value. -/
lemma nonnegative (cP : IsCompact P) (hc : c ∈ P)
    (cov : ∀ z, ∃ u ∈ Λ, z-u ∈ P)
    (symm : ∀ u w, B u w = B w u)
    (support : ∀ v ∈ Λ, ∀ x ∈ P, 2*B v (x-c) ≤ B v v)
    (y : E) : 0 ≤ B y y := by
  let f := fun x => B (x-c) (x-c)
  have cf : Continuous f := by
    have t : Continuous (fun x : E => x-c) := continuous_id.sub continuous_const
    exact (B.toContinuousBilinearMap.continuous.comp t).clm_apply t
  obtain ⟨z,hz,mn⟩ := cP.exists_isMinOn ⟨c,hc⟩ cf.continuousOn
  have global_lb (u : E) : f z ≤ B u u := by
    obtain ⟨v,hv,hp⟩ := cov (u+c)
    have h := support _ (Λ.neg_mem hv) _ hp
    rw [compare_quad symm,show u+c-v-c- -v=u by abel] at h
    exact (mn hp).trans h
  have h := global_lb ((2:ℝ) • (z-c))
  simp only [map_smul,LinearMap.smul_apply,smul_eq_mul] at h
  unfold f at h
  exact le_trans (show 0 ≤ f z by unfold f; linarith) (global_lb y)


/-- Pick a direction avoiding all the finitely many supporting hyperplanes. -/
lemma generic_direction (cP : IsCompact P)
    (faces : ∀ v ∈ Λ, v ≠ 0 → (∃ z ∈ P, z-v ∈ P) →
      ∃ f : E →ₗ[ℝ] ℝ, 0 < f v ∧ ∀ z ∈ P, 2*f (z-c) ≤ f v ∧
        (2*f (z-c)=f v ↔ z-v ∈ P)) :
    ∃ p : E, ∀ v ∈ Λ, v ≠ 0 → (∃ z ∈ P, z-v ∈ P) →
      ∃ f : E →ₗ[ℝ] ℝ, 0 < f v ∧ f p ≠ 0 ∧ ∀ z ∈ P, 2*f (z-c) ≤ f v ∧
        (2*f (z-c)=f v ↔ z-v ∈ P) := by
  let C := {v : E | v ∈ Λ ∧ v ≠ 0 ∧ ∃ z ∈ P, z-v ∈ P}
  have fc : C.Finite := (finite_contacts (Λ := Λ) cP cP).subset (fun _ h => ⟨h.1,h.2.2⟩)
  let R := fun (v p : E) => ∃ f : E →ₗ[ℝ] ℝ, 0 < f v ∧ f p ≠ 0 ∧ ∀ z ∈ P,
    2*f (z-c) ≤ f v ∧ (2*f (z-c)=f v ↔ z-v ∈ P)
  have sel (v) (hv : v ∈ C) : ∃ U : Set E, IsOpen U ∧ Dense U ∧ ∀ p ∈ U, R v p := by
    obtain ⟨f,pf,eq⟩ := faces v hv.1 hv.2.1 hv.2.2
    refine ⟨{p | f p ≠ 0},isOpen_ne_fun f.continuous_of_finiteDimensional continuous_const,
      dense_nonzero f ?_ ⟨v,pf.ne'⟩,fun p hp => ⟨f,pf,hp,eq⟩⟩
    intro a b t
    rw [map_add,map_smul,map_sub,smul_eq_mul]
    ring
  obtain ⟨U,_,du,h⟩ := finite_open_choice fc R sel
  obtain ⟨p,hp⟩ := du.nonempty
  exact ⟨p,fun v hv n t => h p hp v ⟨hv,n,t⟩⟩

/-- A tie form annihilating the chosen direction, of either sign,
automatically has the right orientation. -/
lemma directional_nonneg (cP : IsCompact P) (hc : c ∈ interior P)
    (cov : ∀ z, ∃ u ∈ Λ, z-u ∈ P) {p : E}
    (gen : ∀ v ∈ Λ, v ≠ 0 → (∃ z ∈ P, z-v ∈ P) →
      ∃ f : E →ₗ[ℝ] ℝ, 0 < f v ∧ f p ≠ 0 ∧ ∀ z ∈ P, 2*f (z-c) ≤ f v ∧
        (2*f (z-c)=f v ↔ z-v ∈ P))
    (symm : ∀ u w, B u w = B w u)
    (tie : ∀ v ∈ Λ, ∀ z ∈ P, z-v ∈ P → 2*B v (z-c)=B v v)
    (ker : B p = 0) (y : E) : 0 ≤ B y y := by
  refine nonnegative cP (interior_subset hc) cov symm ?_ y
  intro v hv x hx
  refine support_of_ties cP hc cov ?_ symm tie x hx v hv
  intro u hu nz hit
  obtain ⟨f,pf,fp,sf⟩ := gen u hu nz hit
  refine ⟨f,pf,?_,sf⟩
  intro r hr
  have z := hr p
  rw [symm,ker,LinearMap.zero_apply] at z
  exact ((mul_eq_zero.mp z.symm).resolve_right fp).ge

/-- Hence evaluation at one generic vector detects every symmetric tie form. -/
lemma detects_ties (cP : IsCompact P) (hc : c ∈ interior P)
    (cov : ∀ z, ∃ u ∈ Λ, z-u ∈ P)
    (faces : ∀ v ∈ Λ, v ≠ 0 → (∃ z ∈ P, z-v ∈ P) →
      ∃ f : E →ₗ[ℝ] ℝ, 0 < f v ∧ ∀ z ∈ P, 2*f (z-c) ≤ f v ∧
        (2*f (z-c)=f v ↔ z-v ∈ P)) :
    ∃ p : E, ∀ Q : E →ₗ[ℝ] E →ₗ[ℝ] ℝ, (∀ u w, Q u w = Q w u) →
      (∀ v ∈ Λ, ∀ z ∈ P, z-v ∈ P → 2*Q v (z-c)=Q v v) → Q p = 0 → Q = 0 := by
  obtain ⟨p,hp⟩ := generic_direction cP faces
  refine ⟨p,?_⟩
  intro Q sym tie h
  have s (u w) : (-Q) u w = (-Q) w u := by simp [sym u w]
  have t (v) (hv : v ∈ Λ) (z) (hz : z ∈ P) (zv : z-v ∈ P) :
      2*(-Q) v (z-c) = (-Q) v v := by simp [← tie v hv z hz zv]; ring
  have diag (y : E) : Q y y = 0 := by
    have a := directional_nonneg cP hc cov hp sym tie h y
    have b := directional_nonneg cP hc cov hp s t (by simp [h]) y
    simp only [LinearMap.neg_apply] at b
    linarith
  ext x y
  have z := diag (x+y)
  simp only [map_add,LinearMap.add_apply,diag,sym y x] at z
  change Q x y = 0
  linarith

/-- The evaluation map embeds the tie space into the dual of the
original space. Helly therefore uses only d+1 strict tests at a time. -/
lemma small_families (cP : IsCompact P) (hc : c ∈ interior P)
    (cov : ∀ z, ∃ u ∈ Λ, z-u ∈ P)
    (faces : ∀ v ∈ Λ, v ≠ 0 → (∃ z ∈ P, z-v ∈ P) →
      ∃ f : E →ₗ[ℝ] ℝ, 0 < f v ∧ ∀ z ∈ P, 2*f (z-c) ≤ f v ∧
        (2*f (z-c)=f v ↔ z-v ∈ P))
    (C : Finset E)
    (localTest : ∀ I : Finset E, I ⊆ C → I.card ≤ Module.finrank ℝ E + 1 →
      ∃ Q : E →ₗ[ℝ] E →ₗ[ℝ] ℝ, (∀ u w, Q u w = Q w u) ∧
        (∀ v ∈ Λ, ∀ z ∈ P, z-v ∈ P → 2*Q v (z-c)=Q v v) ∧ (∀ v ∈ I, 0 < Q v v)) :
    ∃ Q : E →ₗ[ℝ] E →ₗ[ℝ] ℝ, (∀ u w, Q u w = Q w u) ∧
        (∀ v ∈ Λ, ∀ z ∈ P, z-v ∈ P → 2*Q v (z-c)=Q v v) ∧ (∀ v ∈ C, 0 < Q v v) := by
  obtain ⟨p,detect⟩ := detects_ties cP hc cov faces
  let F := fun (v : E) => {l : E →ₗ[ℝ] ℝ | ∃ Q : E →ₗ[ℝ] E →ₗ[ℝ] ℝ,
    (∀ u w, Q u w = Q w u) ∧
    (∀ w ∈ Λ, ∀ z ∈ P, z-w ∈ P → 2*Q w (z-c)=Q w w) ∧
    0 < Q v v ∧ Q p = l}
  have cv (v) (_ : v ∈ C) : Convex ℝ (F v) := by
    rintro _ ⟨Q,s,t,q,rfl⟩ _ ⟨R,s',t',r,rfl⟩ a b ha hb ab
    refine ⟨a • Q+b • R,?_,?_,?_,rfl⟩
    · intro u w
      simp only [LinearMap.add_apply,LinearMap.smul_apply,s u w,s' u w]
    · intro u hu z hz zu
      simp only [LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul]
      linear_combination a * t u hu z hz zu + b * t' u hu z hz zu
    · simp only [LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul]
      rcases ha.eq_or_lt with h|h
      · rw [← h,zero_add] at ab
        simpa [← h,ab] using r
      exact add_pos_of_pos_of_nonneg (mul_pos h q) (mul_nonneg hb r.le)
  have dim : Module.finrank ℝ (E →ₗ[ℝ] ℝ) = Module.finrank ℝ E := by
    rw [Module.finrank_linearMap]; simp
  have inter (I : Finset E) (sub : I ⊆ C) (size : I.card ≤ Module.finrank ℝ (E →ₗ[ℝ] ℝ)+1) :
      (⋂ v ∈ I, F v).Nonempty := by
    rw [dim] at size
    obtain ⟨Q,s,t,q⟩ := localTest I sub size
    exact ⟨Q p,mem_iInter₂.mpr (fun v hv => ⟨Q,s,t,q v hv,rfl⟩)⟩
  obtain ⟨l,h⟩ := Convex.helly_theorem' cv inter
  rcases C.eq_empty_or_nonempty with hC|⟨u,hu⟩
  · exact localTest C (Finset.Subset.refl _) (by simp [hC])
  obtain ⟨Q,s,t,_,eq⟩ := mem_iInter₂.mp h u hu
  refine ⟨Q,s,t,?_⟩
  intro v hv
  obtain ⟨R,s',t',r,eq'⟩ := mem_iInter₂.mp h v hv
  have e : Q = R := by
    apply sub_eq_zero.mp
    apply detect
    · intro a b
      simp only [LinearMap.sub_apply,s a b,s' a b]
    · intro w hw z hz zw
      simp only [LinearMap.sub_apply,mul_sub,t w hw z hz zw,t' w hw z hz zw]
    · exact sub_eq_zero.mpr (eq.trans eq'.symm)
  exact e.symm ▸ r

omit [FiniteDimensional ℝ E] in
lemma recover_tile (cP : IsCompact P) (hc : c ∈ P)
    (cov : ∀ z, ∃ u ∈ Λ, z-u ∈ P)
    (symm : ∀ u w, B u w = B w u)
    (support : ∀ v ∈ Λ, ∀ x ∈ P, 2*B v (x-c) ≤ B v v)
    (pos : ∀ v ∈ Λ, v ≠ 0 → (∃ y ∈ P, y-v ∈ P) → 0 < B v v)
    (x : E) (hx : ∀ v ∈ Λ, 2*B v (x-c) ≤ B v v) : x ∈ P := by
  let d := x-c
  let z := fun s : ℝ => c+s • d
  have ct : Continuous z := by unfold z; fun_prop
  let K := {u : E | u ∈ Λ ∧ ∃ s ∈ Icc (0:ℝ) 1, z s-u ∈ P}
  let T := fun u => {s | z s-u ∈ P}
  let g := fun u s => B u u - 2*B u (z s-c)
  have closed (u : E) : IsClosed (T u) :=
    cP.isClosed.preimage (ct.sub continuous_const)
  have cv (s) (hs : s ∈ Icc (0:ℝ) 1) : ∃ i ∈ K, s ∈ T i := by
    obtain ⟨i,hi,hp⟩ := cov (z s)
    exact ⟨i,⟨hi,s,hs,hp⟩,hp⟩
  have a0 : 0 ∈ T 0 := by simpa [T,z] using hc
  have strict (i) (hi : i ∈ K) (nz : i ≠ 0) (r) (hr : r ∈ T 0) (ir : r ∈ T i) :
      g i r ≤ g 0 r ∧ g 0 0 < g i 0 := by
    refine ⟨comparison symm (support _ (Λ.sub_mem Λ.zero_mem hi.1) (z r-i) ir),?_⟩
    have zP : z r ∈ P := by simpa [T] using hr
    simpa [g,z] using pos i hi.1 nz ⟨z r,zP,ir⟩
  have last (i) (hi : i ∈ K) : g 0 1 ≤ g i 1 := by
    simpa [g,z,d,sub_nonneg] using hx i hi.1
  have e := recover (path_finite cP z ct) T closed cv g (line_affine B c d c) a0 strict last
  simpa [T,z,d] using e

/-- A null direction would put a whole line in a bounded tile. -/
lemma definite (cP : IsCompact P) (hc : c ∈ P)
    (cov : ∀ z, ∃ u ∈ Λ, z-u ∈ P)
    (symm : ∀ u w, B u w = B w u)
    (support : ∀ v ∈ Λ, ∀ x ∈ P, 2*B v (x-c) ≤ B v v)
    (pos : ∀ v ∈ Λ, v ≠ 0 → (∃ y ∈ P, y-v ∈ P) → 0 < B v v)
    (y : E) (hy : B y y = 0) : y = 0 := by
  by_contra nz
  have line (t : ℝ) : t • y + c ∈ P := by
    apply recover_tile cP hc cov symm support pos
    intro v _
    rw [add_sub_cancel_right, compare_quad symm]
    have z : B (t • y) (t • y) = 0 := by simp [hy]
    rw [z]
    exact nonnegative cP hc cov symm support _
  obtain ⟨r,hr⟩ := (Metric.isBounded_iff_subset_closedBall c).mp cP.isBounded
  have yp := norm_pos_iff.mpr nz
  have h := Metric.mem_closedBall.mp (hr (line ((|r|+1)/‖y‖)))
  rw [dist_eq_norm,add_sub_cancel_right,norm_smul,Real.norm_eq_abs,
    abs_of_pos (by positivity : 0 < (|r|+1)/‖y‖),div_mul_cancel₀ _ yp.ne'] at h
  linarith [le_abs_self r]

lemma realize_form {F : Type*} [AddCommGroup F] [Module ℝ F] [FiniteDimensional ℝ F]
    {d : ℕ} (hd : Module.finrank ℝ F = d) (C : F →ₗ[ℝ] F →ₗ[ℝ] ℝ)
    (s : ∀ x y, C x y = C y x) (p : ∀ x, 0 ≤ C x x) (h : ∀ x, C x x = 0 → x = 0) :
    ∃ L : F ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d), ∀ x y, ⟪L x,L y⟫ = C x y := by
  let cd : InnerProductSpace.Core ℝ F := {
    inner := fun x y => C x y
    conj_inner_symm := fun x y => by simpa using s y x
    re_inner_nonneg := p
    add_left := fun x y z => by simp
    smul_left := fun x y r => by simp
    definite := h }
  let : NormedAddCommGroup F := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℝ)
  let : InnerProductSpace ℝ F := InnerProductSpace.ofCore cd.toCore
  let L := ((stdOrthonormalBasis ℝ F).reindex (finCongr hd)).repr
  exact ⟨L.toLinearEquiv,fun x y => L.inner_map_map x y⟩

section
variable {d : ℕ}
variable {K : Set (EuclideanSpace ℝ (Fin d))}
variable {o : EuclideanSpace ℝ (Fin d)}

lemma lattice_image (b : Module.Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)))
    (L : EuclideanSpace ℝ (Fin d) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d)) :
    lattice (b.map L) = L '' lattice b := by
  ext w
  simp only [lattice,Set.mem_image,SetLike.mem_coe,Submodule.mem_span_range_iff_exists_fun,
    Module.Basis.map_apply]
  constructor
  · rintro ⟨r,hr⟩
    refine ⟨∑ i, r i • b i,⟨r,rfl⟩,?_⟩
    simpa only [map_sum,map_zsmul] using hr
  · rintro ⟨x,⟨r,rfl⟩,rfl⟩
    exact ⟨r,by rw [map_sum]; simp only [map_zsmul]⟩

/-- Only equalities on contacts and positivity in their directions
are needed for the unknown form. Both orientation and global positivity follow. -/
lemma tile_of_local_form (b : Module.Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)))
    (ck : IsCompact K) (hio : o ∈ interior K) (cover : ∀ z, ∃ u ∈ lattice b, z-u ∈ K)
    (Q : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) →ₗ[ℝ] ℝ)
    (symm : ∀ u w, Q u w = Q w u)
    (faces : ∀ v ∈ lattice b, v ≠ 0 → (∃ z ∈ K, z-v ∈ K) →
      ∃ f : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] ℝ, 0 < f v ∧ ∀ z ∈ K, 2*f (z-o) ≤ f v ∧
        (2*f (z-o)=f v ↔ z-v ∈ K))
    (tie : ∀ v ∈ lattice b, ∀ z ∈ K, z-v ∈ K → 2*Q v (z-o)=Q v v)
    (pos : ∀ v ∈ lattice b, v ≠ 0 → (∃ y ∈ K, y-v ∈ K) → 0 < Q v v) :
    ∃ (A : EuclideanSpace ℝ (Fin d) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin d))
        (f : Module.Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))), A '' K = voronoiCell f := by
  let Γ := (Submodule.span ℤ (Set.range b)).toAddSubgroup
  have : DiscreteTopology Γ := by
    change DiscreteTopology (Submodule.span ℤ (Set.range b))
    infer_instance
  have ho : o ∈ K := interior_subset hio
  have support (v) (hv : v ∈ lattice b) (x) (hx : x ∈ K) : 2*Q v (x-o) ≤ Q v v := by
    refine support_of_ties (Λ := Γ) ck hio cover ?_ symm tie x hx v hv
    intro u hu n t
    obtain ⟨f,pf,sf⟩ := faces u hu n t
    refine ⟨f,pf,?_,sf⟩
    intro r e
    have g := pos u hu n t
    rw [e] at g
    exact (pos_of_mul_pos_left g pf.le).le
  have hd : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = d := by simp
  obtain ⟨L,hL⟩ := realize_form hd Q symm
    (nonnegative (Λ := Γ) ck ho cover symm support)
    (definite (Λ := Γ) ck ho cover symm support pos)
  let A := (AffineEquiv.constVAdd ℝ (EuclideanSpace ℝ (Fin d)) (-o)).trans L.toAffineEquiv
  have e (x) : A x = L (x-o) := by
    change L (-o+x) = _
    rw [sub_eq_add_neg,add_comm]
  have test (x v) : ‖A x‖ ≤ ‖A x-L v‖ ↔ 2*Q v (x-o) ≤ Q v v := by
    rw [e,← map_sub,← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
      ← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq,hL,hL,compare_quad symm]
  refine ⟨A,b.map L,Set.Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨x,hx,rfl⟩ v hv
    rw [lattice_image] at hv
    obtain ⟨w,hw,rfl⟩ := hv
    exact (test x w).mpr (support w hw x hx)
  · intro y hy
    obtain ⟨x,rfl⟩ := A.surjective y
    refine ⟨x,recover_tile (Λ := Γ) ck ho cover symm support pos x ?_,rfl⟩
    intro v hv
    exact (test x v).mp (hy (L v) (by rw [lattice_image]; exact ⟨v,hv,rfl⟩))
end

section

/-- Separate a finite set of strict tests from the subspace of all ties. -/
lemma separate_tests {W : Type*} [AddCommGroup W] [Module ℝ W] [TopologicalSpace W]
    [IsTopologicalAddGroup W] [ContinuousSMul ℝ W] [LocallyConvexSpace ℝ W] [T2Space W]
    (T : Submodule ℝ W) [FiniteDimensional ℝ T] {A : Set W} (fa : A.Finite)
    (dis : Disjoint (T : Set W) (convexHull ℝ A)) :
    ∃ l : W →ₗ[ℝ] ℝ, (∀ w ∈ T, l w = 0) ∧ ∀ w ∈ A, 0 < l w := by
  obtain ⟨f,u,v,h₁,lt,h₂⟩ := geometric_hahn_banach_closed_compact T.convex
    T.closed_of_finiteDimensional (convex_convexHull ℝ A) (fa.isCompact_convexHull ℝ) dis
  have pu : 0 < u := by simpa using h₁ 0 T.zero_mem
  refine ⟨f.toLinearMap,?_,fun w hw => (pu.trans lt).trans (h₂ w (subset_convexHull ℝ A hw))⟩
  intro w hw
  change f w = 0
  by_contra ne
  have p := h₁ _ (T.smul_mem (u/f w) hw)
  rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ ne] at p
  exact p.false

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

lemma mixed_form (l : (V → ℝ) →ₗ[ℝ] ℝ) :
    ∃ Q : V →ₗ[ℝ] V →ₗ[ℝ] ℝ, (∀ v w, Q v w = Q w v) ∧
      ∀ v w, Q v w = l (fun z => ⟪v,z⟫ * ⟪w,z⟫) := by
  let g := fun v w : V => l (fun z => ⟪v,z⟫ * ⟪w,z⟫)
  have a (u v w) : g (u+v) w = g u w + g v w := by
    unfold g
    rw [← map_add]
    congr 1
    ext z
    simp only [Pi.add_apply,inner_add_left,add_mul]
  have m (r : ℝ) (u w) : g (r • u) w = r • g u w := by
    unfold g
    rw [← map_smul]
    congr 1
    ext z
    simp only [Pi.smul_apply,real_inner_smul_left,smul_eq_mul,mul_assoc]
  have s (u v) : g u v = g v u := by unfold g; simp only [mul_comm]
  refine ⟨LinearMap.mk₂ ℝ g a m ?_ ?_,s,fun _ _ => rfl⟩
  · intro u v w
    rw [s,a,s v,s w]
  · intro r u v
    rw [s,m,s v]

variable [FiniteDimensional ℝ V]

/-- The ties can range over whole polyhedral faces. Their quadratic
expressions still lie in the span of a finite family of products. -/
lemma ties_finite {C : Set V} (fc : C.Finite) {T : Set (V → ℝ)}
    (h : ∀ t ∈ T, ∃ u ∈ C, ∃ w : V, t = fun z => ⟪u,z⟫ * ⟪w,z⟫) :
    FiniteDimensional ℝ (Submodule.span ℝ T) := by
  let e := Module.finBasis ℝ V
  let m (u : V) : V →ₗ[ℝ] (V → ℝ) := {
    toFun := fun w z => ⟪u,z⟫ * ⟪w,z⟫
    map_add' := by intros; ext; simp [inner_add_left,mul_add]
    map_smul' := by intros; ext; simp [real_inner_smul_left]; ring }
  let S := (fun p : V × Fin (Module.finrank ℝ V) => m p.1 (e p.2)) '' (C ×ˢ univ)
  have fs : S.Finite := (fc.prod finite_univ).image _
  have : FiniteDimensional ℝ (Submodule.span ℝ S) := FiniteDimensional.span_of_finite ℝ fs
  apply Submodule.finiteDimensional_of_le (S₂ := Submodule.span ℝ S)
  apply Submodule.span_le.mpr
  intro t ht
  obtain ⟨u,hu,w,rfl⟩ := h t ht
  change m u w ∈ Submodule.span ℝ S
  rw [← e.sum_repr w,map_sum]
  refine Submodule.sum_mem _ (fun i _ => ?_)
  rw [map_smul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (show m u (e i) ∈ S from
    ⟨(u,i),⟨hu,mem_univ _⟩,rfl⟩))

lemma extract_ties {C P : Set V} {S : Finset V} {c : V} (fc : C.Finite)
    (I : Finset V) (dis :
      Disjoint
        (↑(Submodule.span ℝ {q : V → ℝ | ∃ v ∈ C, ∃ x ∈ S, x-v ∈ P ∧
          q = fun z => ⟪v,z⟫ * ⟪v-(2:ℝ) • (x-c),z⟫}) : Set (V → ℝ))
        (convexHull ℝ ((fun v z => ⟪v,z⟫^2) '' (↑I : Set V)))) :
    ∃ Q : V →ₗ[ℝ] V →ₗ[ℝ] ℝ, (∀ u w, Q u w = Q w u) ∧
      (∀ v ∈ I, 0 < Q v v) ∧ ∀ v ∈ C, ∀ x ∈ S, x-v ∈ P → 2*Q v (x-c)=Q v v := by
  let T := {q : V → ℝ | ∃ v ∈ C, ∃ x ∈ S, x-v ∈ P ∧
          q = fun z => ⟪v,z⟫ * ⟪v-(2:ℝ) • (x-c),z⟫}
  have : FiniteDimensional ℝ (Submodule.span ℝ T) := by
    apply ties_finite fc
    rintro q ⟨v,hv,x,_,_,rfl⟩
    exact ⟨v,hv,v-(2:ℝ) • (x-c),rfl⟩
  obtain ⟨l,zero,pos⟩ := separate_tests (Submodule.span ℝ T)
    (I.finite_toSet.image (fun v z => ⟪v,z⟫^2)) dis
  obtain ⟨Q,sym,ev⟩ := mixed_form l
  refine ⟨Q,sym,?_,?_⟩
  · intro v hv
    rw [ev]
    simpa only [sq] using pos _ ⟨v,hv,rfl⟩
  · intro v hv x hx h
    have z : Q v (v-(2:ℝ) • (x-c)) = 0 := by
      rw [ev]
      exact zero _ (Submodule.subset_span (show _ ∈ T from ⟨v,hv,x,hx,h,rfl⟩))
    rw [map_sub,map_smul,smul_eq_mul] at z
    linarith
end

lemma zero_case (P : Set (EuclideanSpace ℝ (Fin 0))) (hp : IsParallelohedron P) :
    ∃ (A : EuclideanSpace ℝ (Fin 0) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 0))
        (b : Module.Basis (Fin 0) ℝ (EuclideanSpace ℝ (Fin 0))),
        A '' P = voronoiCell b := by
  obtain ⟨b,_⟩ := hp.2.2
  refine ⟨AffineEquiv.refl ℝ _,b,?_⟩
  ext x
  constructor
  · intro _ v _
    exact le_of_eq (congrArg norm (Subsingleton.elim x (x-v)))
  · intro _
    obtain ⟨t,ht⟩ := hp.2.1
    exact ⟨x,by rw [Subsingleton.elim x t]; exact interior_subset ht,rfl⟩

theorem main : H1 → H2 → OMA.R_wp_in_parallelohedron_R2.H1 := by
  intro h₁ h₂ d P even hp
  rcases Nat.eq_zero_or_pos d with z|pd
  · subst d
    exact zero_case P hp
  obtain ⟨b,c,hc,cent,cov,exposed⟩ := h₁ d even pd P hp
  obtain ⟨S,hS⟩ := hp.1
  subst P
  let V := EuclideanSpace ℝ (Fin d)
  let P := convexHull ℝ (S : Set V)
  have faces (v) (hv : v ∈ lattice b) (n : v ≠ 0) (hit : ∃ z ∈ P, z-v ∈ P) :
      ∃ f : V →ₗ[ℝ] ℝ, 0 < f v ∧ ∀ z ∈ P, 2*f (z-c) ≤ f v ∧ (2*f (z-c)=f v ↔ z-v ∈ P) := by
    obtain ⟨f,t,nf,h⟩ := exposed v hv n hit
    exact ⟨f,normalize_contact hc cent hit nf h⟩
  have cp : IsCompact P := S.finite_toSet.isCompact_convexHull ℝ
  let C := {v ∈ lattice b | v ≠ 0 ∧ ∃ z ∈ P, z-v ∈ P}
  let Γ := (Submodule.span ℤ (Set.range b)).toAddSubgroup
  have : DiscreteTopology Γ := by
    change DiscreteTopology (Submodule.span ℤ (Set.range b))
    infer_instance
  have fc : C.Finite := (finite_contacts (Λ := Γ) cp cp).subset (fun _ h => ⟨h.1,h.2.2⟩)
  let D := fc.toFinset
  have dm (v) : v ∈ D ↔ v ∈ C := fc.mem_toFinset
  have small (I) (sub : I ⊆ D)
      (size : I.card ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) + 1) :
      ∃ Q : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) →ₗ[ℝ] ℝ,
        (∀ u w, Q u w = Q w u) ∧
        (∀ v ∈ Γ, ∀ z ∈ P, z-v ∈ P → 2*Q v (z-c)=Q v v) ∧ (∀ v ∈ I, 0 < Q v v) := by
    have sub' : (↑I : Set _) ⊆ C := fun v hv => (dm v).mp (sub hv)
    obtain ⟨Q,sym,pos,ties⟩ := extract_ties (P := P) (S := S) (c := c) fc I
      (h₂ d even pd S b c hp hc cent cov faces I sub' (by simpa using size))
    refine ⟨Q,sym,?_,pos⟩
    intro v hv z hz hz'
    by_cases n : v=0
    · simp [n]
    obtain ⟨f,_,hs⟩ := faces v hv n ⟨z,hz,hz'⟩
    have st := ties v ⟨hv,n,z,hz,hz'⟩
    exact extend_face f (Q v) hs st z hz hz'
  obtain ⟨Q,sym,ties,pos⟩ := small_families (Λ := Γ) cp hc cov faces D small
  exact tile_of_local_form b cp hc cov Q sym faces ties
    (fun v hv n t => pos v ((dm v).mpr ⟨hv,n,t⟩))

end OMA.R_wp_in_parallelohedron_R2_H1_R1
