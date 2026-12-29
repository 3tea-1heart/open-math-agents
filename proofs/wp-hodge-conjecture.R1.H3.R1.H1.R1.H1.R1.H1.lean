import OMAReductions.R_wp_hodge_conjecture_R1_H3_R1_H1_R1_H1_R1
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Analysis.Complex.CoveringMap

section

/-!
# A nonzero ambient two-class for every positive dimensional input

Proof of wp-hodge-conjecture.R1.H3.R1.H1.R1.H1.R1.H1 by @William7743.
The statement is by @Hennyrick, R1 by @AnilAlapati and R1.H3.R1
by @jimmyvosika. I wrote the subsequent reductions.

This is the ambient construction from my curve branch with the
dimension restriction removed. If n=0 a holomorphic lift with
nonzero coordinates on its domain gives a constant projective map.
At a chart point its derivative would be zero and also injective on
a positive dimensional vector space. Thus the same two-coordinate
disc works even for curves and surfaces.

https://github.com/William7743/open-math-agents/commit/cb9019001f0808ed065816a8489c61b3bb1658bb

In the rank-one projector model, lift each singular simplex to a
continuous field of nonzero vectors. Existence is clopen along a
contraction. Locally in time the new projectors act on the old field
without killing it, by compactness of the domain simplex.

For a lifted triangle take the alternating sum over its edges of the
logarithmic increments of the lift relative to fixed lifts of the
edges. Two lifts differ by an exponential on a simplex, by the
covering property. The three endpoint differences from a change of
lift telescope. Taking one lift of a tetrahedron now proves the
cocycle identity.

An explicit disc uses two coordinates. The second is a product of
barycentric coordinates, and the first winds once along the last face
while staying one on the other two faces. Its projectivization minus
a constant triangle is a cycle detected with value 2πi. An algebraic
rational functional nonzero on this value gives the desired cocycle.
No classification of projective cohomology or smoothness of any
singular simplex is assumed.

For the general line bundle interpretation see Hatcher, Vector
Bundles and K-Theory, sections 1.1 and 3.1.
https://pi.math.cornell.edu/~hatcher/VBKT/VB.pdf
I reuse the basic projector and chain identities of my earlier
R1.H2.R1.H2.R1.H4, with projector calculations adapted there from
@tharunekam, @AnilAlapati and @matthewalbert-tech.
https://github.com/William7743/open-math-agents/commit/a21cdb98392ec3b4d6d815ed5983fd28e97a6116
-/

end

section

section



end

section

open OMA.S_wp_hodge_conjecture Set Function
open scoped Topology BigOperators
namespace ProjectiveLift
noncomputable section
variable {n j : ℕ}

abbrev Vec (n : ℕ) := Fin (n+1) → ℂ
def space (n : ℕ) := {x : HSpace n | ∃ v : Vec n, v ≠ 0 ∧ projPt v = x}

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


lemma proj_cont : ContinuousOn (@projPt n) {z | z ≠ 0} := by
  intro z hz
  apply ContinuousAt.continuousWithinAt
  apply continuousAt_pi.mpr
  intro p
  exact ((continuous_apply p.1).mul (continuous_apply p.2).star).continuousAt.div
    (continuous_finsetSum _ fun i _ => (continuous_apply i).mul
      (continuous_apply i).star).continuousAt (normSum_ne_zero' hz)

def act (x : HSpace n) (v : Vec n) : Vec n := fun i => ∑ j, x (i,j) * v j
def ratio (v w : Vec n) := (∑ i, w i * star (v i)) / ∑ j, v j * star (v j)

lemma act_eq (v w : Vec n) : act (projPt v) w = ratio v w • v := by
  funext i
  simp only [act,projPt,Pi.smul_apply,smul_eq_mul,ratio,Finset.sum_div,Finset.sum_mul]
  exact Finset.sum_congr rfl fun t _ => by ring

lemma act_self {v : Vec n} (hv : v ≠ 0) : act (projPt v) v = v := by
  rw [act_eq,ratio,div_self (normSum_ne_zero' hv),one_smul]

lemma act_smul (x : HSpace n) (v : Vec n) (a : ℂ) : act x (a • v) = a • act x v := by
  funext i
  simp only [act,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun t _ => by ring

lemma act_cont {B : Type} [TopologicalSpace B] {f : B → HSpace n} {g : B → Vec n}
    (hf : Continuous f) (hg : Continuous g) : Continuous (fun x => act (f x) (g x)) :=
  continuous_pi fun i => continuous_finsetSum _ fun k _ =>
    ((continuous_apply (i,k)).comp hf).mul ((continuous_apply k).comp hg)

def oneWay (x y : HSpace n) := ∃ w : Vec n, act y (act x w) ≠ 0
lemma next_ne {x y : HSpace n} (h : oneWay x y) {v : Vec n}
    (ev : projPt v = x) : act y v ≠ 0 := by
  obtain ⟨w,hw⟩ := h
  intro eq
  rw [← ev,act_eq,act_smul,eq,smul_zero] at hw
  exact hw rfl
lemma next_eq {x y : HSpace n} (h : oneWay x y) (hy : y ∈ space n) {v : Vec n}
    (ev : projPt v = x) : projPt (act y v) = y := by
  have nz := next_ne h ev
  obtain ⟨w,_,rfl⟩ := hy
  rw [act_eq] at nz ⊢
  exact projPt_smul w (fun e => nz (by rw [e,zero_smul]))

lemma simplex_contr (j : ℕ) : ContractibleSpace (BarySimplex j) :=
  (convex_stdSimplex ℝ (Fin (j+1))).contractibleSpace
    ⟨_,(_root_.stdSimplex.vertex (S:=ℝ) (0:Fin (j+1))).property⟩
lemma simplex_lpc (j : ℕ) : LocallyPathConnectedSpace (BarySimplex j) :=
  Convex.locallyPathConnectedSpace _ (convex_stdSimplex ℝ (Fin (j+1)))

end
end ProjectiveLift

end

section

open OMA.S_wp_hodge_conjecture Set Function
open scoped Topology BigOperators
namespace ProjectiveLift
noncomputable section
variable {n j : ℕ}

open Filter
def pair (x y : HSpace n) := oneWay x y ∧ oneWay y x
lemma pair_self {x : HSpace n} (h : x ∈ space n) : pair x x := by
  obtain ⟨v,hv,rfl⟩ := h
  have e : oneWay (projPt v) (projPt v) := ⟨v,by rw [act_self hv,act_self hv];exact hv⟩
  exact ⟨e,e⟩

lemma pair_open {B : Type} [TopologicalSpace B] {f g : B → HSpace n}
    (hf : Continuous f) (hg : Continuous g) : IsOpen {x | pair (f x) (g x)} := by
  have op {f g : B → HSpace n} (cf : Continuous f) (cg : Continuous g) :
      IsOpen {x | oneWay (f x) (g x)} := by
    simp only [oneWay,ofPred_exists]
    exact isOpen_iUnion fun w => isOpen_ne_fun
      (act_cont cg (act_cont cf (continuous_const (y:=w)))) continuous_const
  exact (op hf hg).inter (op hg hf)

def HasLift {B : Type} [TopologicalSpace B] (f : B → HSpace n) :=
  ∃ v : B → Vec n, Continuous v ∧ (∀ p, v p ≠ 0) ∧ ∀ p, projPt (v p) = f p

lemma transport {B : Type} [TopologicalSpace B] {f g : B → HSpace n}
    (s : HasLift f) (cg : Continuous g) (ig : ∀ x, g x ∈ space n)
    (h : ∀ x, oneWay (f x) (g x)) : HasLift g := by
  obtain ⟨v,cv,_,ev⟩ := s
  exact ⟨_,act_cont cg cv,fun p => next_ne (h p) (ev p),fun p => next_eq (h p) (ig p) (ev p)⟩

lemma homotopy {B : Type} [TopologicalSpace B] [CompactSpace B]
    (f : unitInterval × B → HSpace n) (cf : Continuous f) (im : ∀ p, f p ∈ space n)
    (h : HasLift (fun p => f (1,p))) : HasLift (fun p => f (0,p)) := by
  let U := {t : unitInterval | HasLift (fun p => f (t,p))}
  have rel (t : unitInterval) : ∀ᶠ u in 𝓝 t, u ∈ U ↔ t ∈ U := by
    let V := {p : unitInterval × B | pair (f p) (f (t,p.2))}
    have ov : IsOpen V := pair_open cf (cf.comp (continuous_const.prodMk continuous_snd))
    have closed : IsClosed (Prod.fst '' Vᶜ) := isClosedMap_fst_of_compactSpace _ ov.isClosed_compl
    have mt : t ∈ (Prod.fst '' Vᶜ)ᶜ := by
      rintro ⟨⟨a,p⟩,hp,rfl⟩
      exact hp (pair_self (im (a,p)))
    filter_upwards [closed.isOpen_compl.mem_nhds mt] with u hu
    have pu : ∀ p, pair (f (u,p)) (f (t,p)) := fun p => by
      by_contra abs
      exact hu ⟨(u,p),abs,rfl⟩
    exact ⟨fun m => transport m (cf.comp (continuous_const.prodMk continuous_id))
      (fun p => im _) (fun p => (pu p).1),
      fun m => transport m (cf.comp (continuous_const.prodMk continuous_id))
        (fun p => im _) (fun p => (pu p).2)⟩
  have cu : IsClopen U := by
    constructor
    · rw [← isOpen_compl_iff]
      exact isOpen_iff_mem_nhds.mpr fun t ht => (rel t).mono fun u hu m => ht (hu.mp m)
    · exact isOpen_iff_mem_nhds.mpr fun t ht => (rel t).mono fun u hu => hu.mpr ht
  show (0:unitInterval) ∈ U
  rw [cu.eq_univ ⟨1,h⟩]
  exact mem_univ _

theorem simplex_lift (s : Simplex j (HSpace n)) (h : ∀ t, s t ∈ space n) : HasLift s := by
  let := simplex_contr j
  obtain ⟨p,⟨H⟩⟩ := id_nullhomotopic (BarySimplex j)
  obtain ⟨v,hv,ev⟩ := h p
  have m : HasLift (fun t => s (H (1,t))) :=
    ⟨fun _ => v,continuous_const,fun _ => hv,fun t => by change projPt v = s (H (1,t)); rw [H.apply_one]; exact ev⟩
  have a := homotopy (fun z => s (H z)) (s.continuous.comp H.continuous) (fun _ => h _) m
  simpa only [H.apply_zero,ContinuousMap.id_apply] using a

end
end ProjectiveLift

end

section

open OMA.S_wp_hodge_conjecture Set Function
open scoped Topology BigOperators
namespace ProjectiveLift
noncomputable section
variable {n j : ℕ}

open Complex
def Over (s : Simplex j (HSpace n)) (v : Simplex j (Vec n)) :=
  ∀ t, v t ≠ 0 ∧ projPt (v t) = s t
def Inside (s : Simplex j (HSpace n)) := ∀ t, s t ∈ space n

lemma Over.inside {s : Simplex j (HSpace n)} {v : Simplex j (Vec n)}
    (h : Over s v) : Inside s := fun t => ⟨_,h t⟩

lemma Over.face {s : Simplex (j+1) (HSpace n)} {v : Simplex (j+1) (Vec n)}
    (h : Over s v) (i : Fin (j+2)) :
    Over (simplexFace s i) (simplexFace v i) :=
  fun t => h (_root_.stdSimplex.map i.succAbove t)

lemma over_exists (s : Simplex j (HSpace n)) (h : Inside s) : ∃ v, Over s v := by
  obtain ⟨v,cv,hv,ev⟩ := simplex_lift s h
  exact ⟨⟨v,cv⟩,fun t => ⟨hv t,ev t⟩⟩

open Classical in
def frame (s : Simplex j (HSpace n)) : Simplex j (Vec n) :=
  if h : Inside s then (over_exists s h).choose else 0

lemma over_frame (s : Simplex j (HSpace n)) (h : Inside s) : Over s (frame s) := by
  rw [frame,dif_pos h]
  exact (over_exists s h).choose_spec

lemma continuous_log (u : Simplex j ℂ) (hu : ∀ t, u t ≠ 0) :
    ∃ f : Simplex j ℂ, ∀ t, exp (f t) = u t := by
  let := simplex_contr j
  let := simplex_lpc j
  obtain ⟨f,⟨_,e⟩,_⟩ := isCoveringMapOn_exp.existsUnique_continuousMap_lifts
    u (exp_log (hu (_root_.stdSimplex.vertex 0))) hu
  exact ⟨f,fun t => congrFun e t⟩

lemma log_diff (a b : BarySimplex j) {f g : Simplex j ℂ} (h : ∀ t, exp (f t) = exp (g t)) :
    f b - f a = g b - g a := by
  let := simplex_contr j
  let := simplex_lpc j
  let u : Simplex j ℂ := ⟨exp ∘ f,continuous_exp.comp f.continuous⟩
  let k : Simplex j ℂ := ⟨fun t => g t - g a + f a,
    (g.continuous.sub continuous_const).add continuous_const⟩
  have e : k a = f a := by simp [k]
  have z : exp ∘ k = u := by
    funext t
    change exp (g t - g a + f a) = exp (f t)
    rw [exp_add,exp_sub,h a,div_mul_cancel₀ _ (exp_ne_zero _),h t]
  have unique := isCoveringMapOn_exp.existsUnique_continuousMap_lifts
    u (show exp (f a) = u a from rfl) (fun t => exp_ne_zero _)
  have fk : f = k := unique.unique ⟨rfl,rfl⟩ ⟨e,z⟩
  have eq : f b = g b - g a + f a := DFunLike.congr_fun fk b
  exact sub_eq_iff_eq_add.mpr eq

lemma gauge {s : Simplex j (HSpace n)} {u v : Simplex j (Vec n)}
    (hu : Over s u) (hv : Over s v) :
    ∃ f : Simplex j ℂ, ∀ t, v t = exp (f t) • u t := by
  have eq (t) : v t = ratio (u t) (v t) • u t := by
    rw [← act_eq,(hu t).2,← (hv t).2,act_self (hv t).1]
  let r : Simplex j ℂ := ⟨fun t => ratio (u t) (v t),
    (continuous_finsetSum _ (fun i _ => ((continuous_apply i).comp v.continuous).mul
      ((continuous_apply i).comp u.continuous).star)).div
      (continuous_finsetSum _ (fun i _ => ((continuous_apply i).comp u.continuous).mul
        ((continuous_apply i).comp u.continuous).star))
      (fun t => normSum_ne_zero' (hu t).1)⟩
  have nz (t) : r t ≠ 0 := by
    change ratio (u t) (v t) ≠ 0
    intro e
    have q := eq t
    rw [e,zero_smul] at q
    exact (hv t).1 q
  obtain ⟨f,hf⟩ := continuous_log r nz
  exact ⟨f,fun t => by rw [hf];exact eq t⟩

end
end ProjectiveLift

end

section

open OMA.S_wp_hodge_conjecture Set Function
open scoped Topology BigOperators
namespace ProjectiveLift
noncomputable section
variable {n j : ℕ}

open Complex
open Classical in
def transition (s : Simplex 1 (HSpace n)) (v : Simplex 1 (Vec n)) : Simplex 1 ℂ :=
  if h : Over s v then (gauge (over_frame s h.inside) h).choose else 0

lemma transition_eq {s : Simplex 1 (HSpace n)} {v : Simplex 1 (Vec n)}
    (h : Over s v) (t : BarySimplex 1) :
    v t = exp (transition s v t) • frame s t := by
  rw [transition,dif_pos h]
  exact (gauge (over_frame s h.inside) h).choose_spec t

def jump (s : Simplex 1 (HSpace n)) (v : Simplex 1 (Vec n)) : ℂ :=
  transition s v (_root_.stdSimplex.vertex 1) - transition s v (_root_.stdSimplex.vertex 0)

lemma jump_shift {s : Simplex 1 (HSpace n)} {u v : Simplex 1 (Vec n)}
    (hu : Over s u) (hv : Over s v)
    (f : Simplex 1 ℂ) (e : ∀ t, v t = exp (f t) • u t) :
    jump s v = jump s u + f (_root_.stdSimplex.vertex 1) - f (_root_.stdSimplex.vertex 0) := by
  have h (t) : exp (transition s v t) = exp ((f + transition s u) t) := by
    apply smul_left_injective ℂ (over_frame s hu.inside t).1
    dsimp only
    rw [← transition_eq hv,e t,ContinuousMap.add_apply,exp_add,mul_smul,← transition_eq hu]
  unfold jump
  rw [log_diff _ _ h,ContinuousMap.add_apply,ContinuousMap.add_apply]
  abel

def delta (s : Simplex 2 (HSpace n)) (v : Simplex 2 (Vec n)) : ℂ :=
  jump (simplexFace s 0) (simplexFace v 0)
    - jump (simplexFace s 1) (simplexFace v 1)
    + jump (simplexFace s 2) (simplexFace v 2)

lemma face_vertex {B : Type} [TopologicalSpace B] (f : Simplex (j+1) B)
    (i : Fin (j+2)) (k : Fin (j+1)) :
    simplexFace f i (_root_.stdSimplex.vertex k) =
      f (_root_.stdSimplex.vertex (i.succAbove k)) := by
  change f (_root_.stdSimplex.map _ (_root_.stdSimplex.vertex _)) = _
  rw [_root_.stdSimplex.map_vertex]

lemma delta_eq {s : Simplex 2 (HSpace n)} {u v : Simplex 2 (Vec n)}
    (hu : Over s u) (hv : Over s v) : delta s v = delta s u := by
  obtain ⟨f,h⟩ := gauge hu hv
  have d (i : Fin 3) := jump_shift (hu.face i) (hv.face i) (simplexFace f i)
    (fun x => h (_root_.stdSimplex.map i.succAbove x))
  unfold delta
  rw [d 0,d 1,d 2]
  simp only [face_vertex]
  have v01 : (0:Fin 3).succAbove (1:Fin 2) = (1:Fin 3).succAbove (1:Fin 2) := by decide
  have v00 : (0:Fin 3).succAbove (0:Fin 2) = (2:Fin 3).succAbove (1:Fin 2) := by decide
  have v10 : (1:Fin 3).succAbove (0:Fin 2) = (2:Fin 3).succAbove (0:Fin 2) := by decide
  rw [v01,v00,v10]
  abel

end
end ProjectiveLift

end

section

open OMA.S_wp_hodge_conjecture Set Function
open scoped Topology BigOperators
namespace ProjectiveLift
noncomputable section
variable {n j : ℕ}

section Faces
variable {E : Type} [TopologicalSpace E]

theorem face_pair (σ : Simplex (j+2) E) (i : Fin (j+3)) (k : Fin (j+2)) :
    simplexFace (simplexFace σ (i.succAbove k)) (k.predAbove i) =
    simplexFace (simplexFace σ i) k := by
  apply ContinuousMap.ext
  intro x
  change σ (_root_.stdSimplex.map _ (_root_.stdSimplex.map _ x)) =
    σ (_root_.stdSimplex.map _ (_root_.stdSimplex.map _ x))
  rw [_root_.stdSimplex.map_comp_apply,_root_.stdSimplex.map_comp_apply]
  congr 2
  exact funext (Fin.succAbove_succAbove_succAbove_predAbove i k)

theorem atom_decomp (c : Chain j E) :

    ∑ σ ∈ c.support, c σ • (Finsupp.single σ (1 : ℚ)) = c := by
  simpa only [Finsupp.smul_single, smul_eq_mul, mul_one] using
    (show ∑ σ ∈ c.support, Finsupp.single σ (c σ) = c from Finsupp.sum_single c)

theorem boundary_atom (σ : Simplex (j+1) E) :
    boundary j (Finsupp.single σ 1) = ∑ i : Fin (j+2), ((-1:ℚ)^i.val) • (Finsupp.single (simplexFace σ i) (1 : ℚ)) := by
  simp only [boundary,Finsupp.linearCombination_single,one_smul,
    Finsupp.smul_single, smul_eq_mul, mul_one]


lemma bd3 (s : Simplex 3 E) :
  boundary 2 (Finsupp.single s 1) =
      Finsupp.single (simplexFace s 0) 1 - Finsupp.single (simplexFace s 1) 1
      + Finsupp.single (simplexFace s 2) 1 - Finsupp.single (simplexFace s 3) 1 := by
  rw [boundary_atom]
  norm_num [Fin.sum_univ_succ,sub_eq_add_neg,add_assoc]
  rfl

end Faces

lemma delta_zero (s : Simplex 3 (HSpace n)) (v : Simplex 3 (Vec n)) :
    delta (simplexFace s 0) (simplexFace v 0)
    - delta (simplexFace s 1) (simplexFace v 1)
    + delta (simplexFace s 2) (simplexFace v 2)
    - delta (simplexFace s 3) (simplexFace v 3) = 0 := by
  have p00 {B : Type} [TopologicalSpace B] (w : Simplex 3 B) :
      simplexFace (simplexFace w 1) 0 = simplexFace (simplexFace w 0) 0 :=
    face_pair w 0 0
  have p01 {B : Type} [TopologicalSpace B] (w : Simplex 3 B) :
      simplexFace (simplexFace w 2) 0 = simplexFace (simplexFace w 0) 1 :=
    face_pair w 0 1
  have p02 {B : Type} [TopologicalSpace B] (w : Simplex 3 B) :
      simplexFace (simplexFace w 3) 0 = simplexFace (simplexFace w 0) 2 :=
    face_pair w 0 2
  have p11 {B : Type} [TopologicalSpace B] (w : Simplex 3 B) :
      simplexFace (simplexFace w 2) 1 = simplexFace (simplexFace w 1) 1 :=
    face_pair w 1 1
  have p12 {B : Type} [TopologicalSpace B] (w : Simplex 3 B) :
      simplexFace (simplexFace w 3) 1 = simplexFace (simplexFace w 1) 2 :=
    face_pair w 1 2
  have p22 {B : Type} [TopologicalSpace B] (w : Simplex 3 B) :
      simplexFace (simplexFace w 3) 2 = simplexFace (simplexFace w 2) 2 :=
    face_pair w 2 2
  unfold delta
  rw [p00 s,p00 v,p01 s,p01 v,p02 s,p02 v,p11 s,p11 v,p12 s,p12 v,p22 s,p22 v]
  abel

def cochain (n : ℕ) : Chain 2 (HSpace n) →ₗ[ℚ] ℂ :=
  Finsupp.linearCombination ℚ (fun s => delta s (frame s))

lemma cochain_at {s : Simplex 2 (HSpace n)} {v : Simplex 2 (Vec n)} (h : Over s v) :
    cochain n (Finsupp.single s 1) = delta s v := by
  rw [cochain,Finsupp.linearCombination_single,one_smul]
  exact delta_eq h (over_frame s h.inside)

lemma closed (b : Chain 3 (HSpace n)) (ib : ChainIn (space n) b) :
    cochain n (boundary 2 b) = 0 := by
  rw [← atom_decomp b,map_sum,map_sum]
  refine Finset.sum_eq_zero fun s hs => ?_
  obtain ⟨v,hv⟩ := over_exists s (ib s (Finsupp.mem_support_iff.mp hs))
  rw [map_smul,map_smul,bd3,map_sub,map_add,map_sub,cochain_at (hv.face 0),
    cochain_at (hv.face 1),cochain_at (hv.face 2),cochain_at (hv.face 3),delta_zero,smul_zero]

end
end ProjectiveLift

end

section

open OMA.S_wp_hodge_conjecture Set Function
open scoped Topology BigOperators
namespace ProjectiveLift
noncomputable section
variable {n j : ℕ}

open Complex
def turn : ℂ := 2 * Real.pi * I
def argFn (t : ℝ) : ℂ := (min (2*t) 1 : ℝ) * turn
lemma arg_zero : argFn 0 = 0 := by simp [argFn]
lemma arg_one {t : ℝ} (h : 1 ≤ 2*t) : argFn t = turn := by
  simp [argFn, min_eq_right h]
lemma turn_ne : turn ≠ 0 := by
  unfold turn
  exact mul_ne_zero (mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero
lemma arg_cont : Continuous argFn := by unfold argFn;fun_prop

def first (p : BarySimplex 2) : ℂ :=
  1 + (1 - (min (2*p.val 2) 1 : ℝ)) * (exp (argFn (p.val 1)) - 1)
def second (p : BarySimplex 2) : ℂ := (p.val 0 * p.val 1 * p.val 2 : ℝ)

lemma first0 {p : BarySimplex 2} (h : p.val 0 = 0) : first p = 1 := by
  have e : p.val 0 + p.val 1 + p.val 2 = 1 := by
    exact (Fin.sum_univ_three p.val).symm.trans p.property.2
  rcases le_total 1 (2*p.val 1) with h1|h1
  · simp [first,arg_one h1,turn,exp_two_pi_mul_I]
  · have h2 : 1 ≤ 2*p.val 2 := by linarith
    simp [first,min_eq_right h2]

lemma first1 {p : BarySimplex 2} (h : p.val 1 = 0) : first p = 1 := by
  simp [first,h,arg_zero]
lemma first2 {p : BarySimplex 2} (h : p.val 2 = 0) :
    first p = exp (argFn (p.val 1)) := by
  simp [first,h]
lemma second_eq (p : BarySimplex 2) :
    second p = 0 ↔ (p.val 0 = 0 ∨ p.val 1 = 0) ∨ p.val 2 = 0 := by
  simp only [second,ofReal_eq_zero,mul_eq_zero]

lemma face_zero (i : Fin 3) (p : BarySimplex 1) :
    (_root_.stdSimplex.map i.succAbove p).val i = 0 := by
  change FunOnFinite.linearMap ℝ ℝ i.succAbove p.val i = 0
  rw [FunOnFinite.linearMap_apply_apply]
  apply Finset.sum_eq_zero
  intro k hk
  exact (i.succAbove_ne k (Finset.mem_filter.mp hk).2).elim

lemma face_same (p : BarySimplex 1) :
    (_root_.stdSimplex.map (2:Fin 3).succAbove p).val 1 = p.val 1 := by
  let i := (2:Fin 3)
  change FunOnFinite.linearMap ℝ ℝ i.succAbove p.val (i.succAbove 1) = _
  rw [FunOnFinite.linearMap_apply_apply]
  simp [Fin.succAbove_right_injective.eq_iff,Finset.sum_filter]

end
end ProjectiveLift

end

section

open OMA.S_wp_hodge_conjecture Set Function
open scoped Topology BigOperators
namespace ProjectiveLift
noncomputable section
variable {n j : ℕ}

open Complex
def pole (n : ℕ) : Vec n := fun i => if i = 0 then 1 else 0
lemma pole_ne (n : ℕ) : pole n ≠ 0 := fun h => by
  have e := congrFun h 0
  simp [pole] at e

def disc (n : ℕ) : Simplex 2 (Vec n) := by
  refine ⟨fun p i => if i = 0 then first p else second p,continuous_pi fun i => ?_⟩
  have ct (k : Fin 3) : Continuous (fun p : BarySimplex 2 => p.val k) :=
    (continuous_apply k).comp continuous_subtype_val
  by_cases h : i = 0
  · simp only [if_pos h]
    exact continuous_const.add ((continuous_const.sub (continuous_ofReal.comp
      ((continuous_const.mul (ct 2)).min continuous_const))).mul
      ((continuous_exp.comp (arg_cont.comp (ct 1))).sub continuous_const))
  · simp only [if_neg h]
    exact continuous_ofReal.comp (((ct 0).mul (ct 1)).mul (ct 2))

lemma disc_eq {p : BarySimplex 2} (h : second p = 0) : disc n p = first p • pole n := by
  funext i
  by_cases eq : i = 0 <;> simp [disc,pole,eq,h]

lemma disc_ne (hn : 1 ≤ n) (p : BarySimplex 2) : disc n p ≠ 0 := by
  intro e
  have g : first p = 0 := by simpa [disc] using congrFun e 0
  let k : Fin (n+1) := ⟨1,by omega⟩
  have nk : k ≠ 0 := by simp [k,Fin.ext_iff]
  have h : second p = 0 := by simpa [disc,nk] using congrFun e k
  rcases (second_eq p).mp h with (h0|h1)|h2
  · exact one_ne_zero ((first0 h0).symm.trans g)
  · exact one_ne_zero ((first1 h1).symm.trans g)
  · exact exp_ne_zero _ ((first2 h2).symm.trans g)

def winding : Simplex 1 ℂ :=
  ⟨fun t => argFn (t.val 1),arg_cont.comp ((continuous_apply 1).comp continuous_subtype_val)⟩
def phases (i : Fin 3) : Simplex 1 ℂ := if i = 2 then winding else 0

lemma disc_face (n : ℕ) (i : Fin 3) (p : BarySimplex 1) :
    simplexFace (disc n) i p = exp (phases i p) • pole n := by
  change disc n (_root_.stdSimplex.map i.succAbove p) = _
  have h := face_zero i p
  have e : second (_root_.stdSimplex.map i.succAbove p) = 0 := by
    rw [second_eq]
    fin_cases i
    · exact .inl (.inl h)
    · exact .inl (.inr h)
    · exact .inr h
  rw [disc_eq e]
  congr 1
  fin_cases i
  · rw [first0 h]
    simp [phases]
  · rw [first1 h]
    simp [phases]
  · rw [first2 h]
    change exp (argFn ((_root_.stdSimplex.map (2:Fin 3).succAbove p).val 1)) = _
    rw [face_same]
    simp [phases,winding]

lemma phase_eval :
    winding (_root_.stdSimplex.vertex 1) - winding (_root_.stdSimplex.vertex 0) = turn := by
  have e : argFn 1 = turn := arg_one (by norm_num)
  simp [winding,_root_.stdSimplex.vertex,e,arg_zero]

end
end ProjectiveLift

end

section

open OMA.S_wp_hodge_conjecture Set Function
open scoped Topology BigOperators
namespace ProjectiveLift
noncomputable section
variable {n j : ℕ}

open Complex
lemma sphere_pair {s t : Simplex 2 (HSpace n)}
    (hs : Inside s) (ht : Inside t) (faces : ∀ i, simplexFace s i = simplexFace t i) :
    let z : Chain 2 (HSpace n) := Finsupp.single s 1 - Finsupp.single t 1
    ChainIn (space n) z ∧ IsCycle z := by
  classical
  intro z
  constructor
  · intro a ha p
    by_cases es : s = a
    · rw [← es]
      exact hs p
    by_cases et : t = a
    · rw [← et]
      exact ht p
    exact (ha (by simp [z,es,et])).elim
  · change boundary 1 (Finsupp.single s 1 - Finsupp.single t 1) = 0
    rw [map_sub,boundary_atom,boundary_atom]
    simp only [faces,sub_self]

theorem detected (hn : 1 ≤ n) :
    ∃ z, ChainIn (space n) z ∧ IsCycle z ∧ cochain n z = turn := by
  let s : Simplex 2 (HSpace n) := ⟨projPt ∘ disc n,
    proj_cont.comp_continuous (disc n).continuous (disc_ne hn)⟩
  let t : Simplex 2 (HSpace n) := ContinuousMap.const _ (projPt (pole n))
  let u : Simplex 2 (Vec n) := ContinuousMap.const _ (pole n)
  have hs : Over s (disc n) := fun p => ⟨disc_ne hn p,rfl⟩
  have ht : Over t u := fun _ => ⟨pole_ne n,rfl⟩
  have faces (i : Fin 3) : simplexFace s i = simplexFace t i := by
    apply ContinuousMap.ext
    intro p
    change projPt (simplexFace (disc n) i p) = projPt (pole n)
    rw [disc_face,projPt_smul _ (exp_ne_zero _)]
  have jump_eq (i : Fin 3) :
      jump (simplexFace s i) (simplexFace (disc n) i) =
      jump (simplexFace t i) (simplexFace u i)
      + phases i (_root_.stdSimplex.vertex 1) - phases i (_root_.stdSimplex.vertex 0) := by
    have e := hs.face i
    rw [faces i] at e ⊢
    exact jump_shift (ht.face i) e (phases i) (disc_face n i)
  obtain ⟨iz,cz⟩ := sphere_pair hs.inside ht.inside faces
  refine ⟨_,iz,cz,?_⟩
  rw [map_sub,cochain_at hs,cochain_at ht,delta,delta,jump_eq 0,jump_eq 1,jump_eq 2]
  have a : phases 0 = 0 := by simp [phases]
  have b : phases 1 = 0 := by simp [phases]
  have c : phases 2 = winding := by simp [phases]
  rw [a,b,c,← phase_eval]
  abel

theorem nonvanishing (hn : 1 ≤ n) :
    ∃ L : Chain 2 (HSpace n) →ₗ[ℚ] ℚ,
      (∀ b, ChainIn (space n) b → L (boundary 2 b) = 0) ∧
      ∃ z, ChainIn (space n) z ∧ IsCycle z ∧ L z ≠ 0 := by
  obtain ⟨z,iz,cz,e⟩ := detected hn
  obtain ⟨F,hF,_⟩ := Submodule.exists_dual_map_eq_bot_of_notMem
    (show turn ∉ (⊥ : Submodule ℚ ℂ) from turn_ne) inferInstance
  refine ⟨F.comp (cochain n),fun b ib => ?_,z,iz,cz,?_⟩
  · rw [LinearMap.comp_apply,closed b ib,map_zero]
  · rw [LinearMap.comp_apply,e]
    exact hF

end
end ProjectiveLift
end

end

section

open OMA.S_wp_hodge_conjecture Set Function Filter
open scoped Topology BigOperators
namespace ProjectiveLift
noncomputable section
variable {n d : ℕ}

lemma room_any {X : Set (HSpace n)} (hx : SmoothProj n d X) (hd : 1 ≤ d) : 1 ≤ n := by
  by_contra! hn
  have kn : n = 0 := by omega
  subst n
  obtain ⟨x,hm⟩ := hx.2.1.nonempty
  obtain ⟨U,V,g,_,l,_,hv,im,_,_,inj⟩ := hx.2.2 x hm
  have hu' : x ∈ (fun t => projPt (g t)) '' U := by rw [im];exact ⟨hm,hv⟩
  obtain ⟨u,hu,_⟩ := hu'
  have e : (fun t => projPt (g t)) =ᶠ[𝓝 u] fun _ => projPt (n:=0) (fun _ => 1) := by
    filter_upwards [l.1.mem_nhds hu] with t ht
    have k : g t 0 ≠ 0 := by
      intro j
      refine (l.2.2 t ht).1 ?_
      funext i
      rw [show i = 0 by omega]
      exact j
    have f : g t = g t 0 • (fun _ : Fin 1 => (1:ℂ)) := by
      funext i
      simp only [Pi.smul_apply,smul_eq_mul,mul_one,show i = 0 by omega]
    exact (congrArg projPt f).trans (projPt_smul _ k)
  have i := inj u hu
  rw [e.fderiv_eq,fderiv_const_apply] at i
  have r : (0 : HChartSpace d) = (fun _ => 1) := i rfl
  exact zero_ne_one (congrFun r ⟨0,hd⟩)

theorem positive : OMA.R_wp_hodge_conjecture_R1_H3_R1_H1_R1_H1_R1.H1 := by
  intro n d X hx hd
  exact nonvanishing (room_any hx hd)

end
end ProjectiveLift

end

theorem OMA.solution : OMA.R_wp_hodge_conjecture_R1_H3_R1_H1_R1_H1_R1.H1 := by
  exact ProjectiveLift.positive
