import OMAReductions.R_opg_which_compact_boundaryless_3_manifolds_embed_smoothly_in_the_4_sphere_R1_H1_R3

/-!
# Openness by local parity

Cochains act on ordered lists. All statements of local equality use lists in
one neighbourhood, with no bound on their length. The prism identity allows a
contraction to be used one short time interval at a time.

For a map g without zeros, the k-th cochain uses the first k coordinate
signs of g. Its coboundary vanishes locally wherever one of those coordinates
is nonzero. Thus the final cochain is locally closed throughout the disk.

On the boundary, opposite lists give a sum equal to the coboundary of
the preceding cochain. Contract the sphere inside the disk and add the
two prism formulas for opposite lists. The constant endpoint cancels.
This makes the preceding cochain locally closed on the sphere after adding
a symmetric correction. Repeat on each equator using the upper hemisphere.
The correction cancels at the next step, so on the last pair of points
we would have a locally closed cochain taking value one on the empty list.
Evaluating its coboundary at a singleton yields the contradiction.
-/

namespace LocalParity
open Set Filter Topology Metric OMA.S_opg_which_compact_boundaryless_3_manifolds_embed_smoothly_in_the_4_sphere

noncomputable section
abbrev Co (X : Type) := List X → ZMod 2

variable {X : Type}

/-- Sum over all single deletions, counting positions with multiplicity. -/
def D (F : Co X) : Co X
  | [] => 0
  | x :: l => F l + D (fun r => F (x :: r)) l

def pull (f : X → X) (F : Co X) : Co X := fun l => F (l.map f)

lemma Dadd : ∀ (F G : Co X) l, D (F + G) l = D F l + D G l
  | _, _, [] => rfl
  | F, G, x :: l => (congrArg (_ + ·) (Dadd (fun r => F (x :: r)) (fun r => G (x :: r)) l)).trans
      (add_add_add_comm ..)

lemma DD : ∀ (F : Co X) l, D (D F) l = 0
  | _, [] => rfl
  | F, x :: l => by
    change _ + D (F + D _) l = 0
    rw [Dadd, CharTwo.add_cancel_left, DD _ l]

lemma Dpull (f : X → X) : ∀ (F : Co X) l, D (pull f F) l = D F (l.map f)
  | _, [] => rfl
  | F, x :: l => congrArg (F (l.map f) + ·) (Dpull f (fun r => F (f x :: r)) l)

/-- Each summand repeats one vertex, mapped first by f and then by g. -/
def prism (f g : X → X) (F : Co X) : Co X
  | [] => 0
  | x :: l => F (f x :: g x :: l.map g) + prism f g (fun r => F (f x :: r)) l

lemma prism_add (f g : X → X) : ∀ (F G : Co X) l,
    prism f g (F + G) l = prism f g F l + prism f g G l
  | _, _, [] => rfl
  | F, G, x :: l =>
    (congrArg (_ + ·) (prism_add f g (fun r => F (f x :: r)) (fun r => G (f x :: r)) l)).trans
      (add_add_add_comm ..)

lemma prism_identity (f g : X → X) : ∀ (F : Co X) l,
    D (prism f g F) l + prism f g (D F) l = F (l.map f) + F (l.map g)
  | F, [] => (CharTwo.add_self_eq_zero _).symm
  | F, x :: l => by
    let A : Co X := fun r => F (f x :: r)
    let B : Co X := fun r => A (g x :: r)
    have := prism_identity f g A l
    change prism f g F l + D (pull g B + prism f g A) l +
      (F (g x :: l.map g) + (A (l.map g) + D B (l.map g)) + prism f g (F + D A) l) =
      A (l.map f) + F (g x :: l.map g)
    rw [Dadd, Dpull, prism_add]
    grind

def inside (s : Set X) (l : List X) := ∀ y ∈ l, y ∈ s

lemma prism_zero (f g : X → X) {s : Set X} : ∀ (F : Co X), (∀ l, inside s l → F l = 0) →
    ∀ l, (∀ y ∈ l, f y ∈ s ∧ g y ∈ s) → prism f g F l = 0
  | _, _, [], _ => rfl
  | F, hz, x :: l, h => by
    have ⟨⟨hf, hg⟩, h⟩ := List.forall_mem_cons.1 h
    rw [prism, hz _ (List.forall_mem_cons.2 ⟨hf, List.forall_mem_cons.2
        ⟨hg, List.forall_mem_map.2 fun y hy => (h y hy).2⟩⟩),
      prism_zero f g _ (fun r hr => hz _ (List.forall_mem_cons.2 ⟨hf, hr⟩)) l h, add_zero]

lemma Dlocal {s : Set X} : ∀ (F G : Co X), (∀ l, inside s l → F l = G l) →
    ∀ l, inside s l → D F l = D G l
  | _, _, _, [], _ => rfl
  | F, G, h, x :: l, hl => by
    have ⟨hx, ht⟩ := List.forall_mem_cons.1 hl
    rw [D, D, h _ ht, Dlocal _ (fun r => G (x :: r))
      (fun r hr => h _ (List.forall_mem_cons.2 ⟨hx, hr⟩)) l ht]

variable [MetricSpace X]

def nearList (S : Set X) (x : X) (p : List X → Prop) : Prop :=
  ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ ∀ l, inside (U ∩ S) l → p l

def closedAt (S : Set X) (x : X) (F : Co X) := nearList S x (fun l => D F l = 0)

lemma exact_closed {S : Set X} {x : X} {F G : Co X} (h : nearList S x fun l => F l = D G l) :
    closedAt S x F :=
  have ⟨U,hu,hx,h⟩ := h
  ⟨U,hu,hx,fun l hl => (Dlocal _ _ h l hl).trans (DD _ _)⟩

lemma deformation (S T : Set X) (hs : IsCompact S) (F : Co X)
    (H : ℝ → X → X) (hc : Continuous (Function.uncurry H))
    (hm : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ S, H t x ∈ T ∧ closedAt T (H t x) F) :
    ∃ P : Co X, ∀ x ∈ S, nearList S x (fun l =>
      D P l = F (l.map (H 0)) + F (l.map (H 1))) := by
  choose U ho hu hz using fun p : Icc (0:ℝ) 1 ×ˢ S => (hm _ p.2.1 _ p.2.2).2
  obtain ⟨δ, hd, hδ⟩ := lebesgue_number_lemma_of_metric (isCompact_Icc.prod hs)
    (fun p => (ho p).preimage hc) fun p hp => mem_iUnion.2 ⟨⟨p, hp⟩, hu _⟩
  refine isPreconnected_Icc.induction₂ (fun a b => ∃ P : Co X, ∀ x ∈ S, nearList S x fun l =>
    D P l = F (l.map (H a)) + F (l.map (H b))) (fun a ha => ?_) ?_ ?_ ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
  · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds a hd)]
      with b hb hb'
    refine ⟨prism (H a) (H b) F, fun x hx => ⟨ball x δ, isOpen_ball, mem_ball_self hd, fun l hl => ?_⟩⟩
    obtain ⟨p, hp⟩ := hδ (a,x) ⟨ha,hx⟩
    have key (t) (ht : t ∈ Icc (0:ℝ) 1) (ht' : t ∈ ball a δ) (y) (hy : y ∈ l) : H t y ∈ U p ∩ T :=
      ⟨@hp (t,y) ((ball_prod_same a x δ).le ⟨ht', (hl y hy).1⟩), (hm t ht y (hl y hy).2).1⟩
    have h := prism_identity (H a) (H b) F l
    rwa [prism_zero _ _ _ (hz p) l
      (fun y hy => ⟨key a ha (mem_ball_self hd) y hy, key b hb hb' y hy⟩), add_zero] at h
  · rintro a b c _ _ _ ⟨P,hp⟩ ⟨Q,hq⟩
    refine ⟨P + Q, fun x hx => ?_⟩
    obtain ⟨U,hu,hx1,hp⟩ := hp x hx
    obtain ⟨V,hv,hx2,hq⟩ := hq x hx
    refine ⟨U ∩ V, hu.inter hv, ⟨hx1,hx2⟩, fun l hl => ?_⟩
    simp only [Dadd, hp l fun y hy => ⟨(hl y hy).1.1, (hl y hy).2⟩,
      hq l fun y hy => ⟨(hl y hy).1.2, (hl y hy).2⟩, add_assoc, CharTwo.add_cancel_left]
  · exact fun a b _ _ ⟨P,hp⟩ => ⟨P, by simpa only [add_comm] using hp⟩

open scoped Classical

def tower (p : ℕ → X → Prop) : ℕ → Co X
  | 0, _ => 1
  | _+1, [] => 0
  | k+1, x :: l => if p k x then D (tower p k) (x :: l) else 0

lemma tower_pair (p : ℕ → X → Prop) (S : Set X) (a : X → X)
    (hp : ∀ i, ∀ x ∈ S, p i (a x) ↔ ¬ p i x) (k : ℕ) (l : List X) (hl : inside S l) :
    tower p (k+1) l + tower p (k+1) (l.map a) = D (tower p k) l := by
  have he : D (tower p k) (l.map a) = D (tower p k) l := by
    cases k with
    | zero => exact (Dpull a _ l).symm
    | succ k =>
      have e := Dlocal (tower p (k+1) + pull a (tower p (k+1))) _ (tower_pair p S a hp k) l hl
      rw [Dadd, Dpull, DD] at e
      exact (CharTwo.add_eq_zero.1 e).symm
  cases l with
  | nil => rfl
  | cons x l =>
    rw [List.map_cons] at he ⊢
    by_cases h : p k x <;> simp [tower, h, he, hp k x (hl x (.head _))]

lemma tower_closed {S : Set X} {x : X} {p : ℕ → X → Prop} {i : ℕ} {q : Prop}
    (h : ∀ᶠ y in 𝓝[S] x, (p i y ↔ q)) (k : ℕ) (hi : i < k) : closedAt S x (tower p k) := by
  induction k with
  | zero => omega
  | succ k ih =>
    obtain hk | hk := Nat.lt_succ_iff_lt_or_eq.mp hi
    · obtain ⟨U,hu,hx,hz⟩ := ih hk
      exact exact_closed (G := tower p k) ⟨U,hu,hx,fun l hl => by cases l <;> simp [tower, hz _ hl]⟩
    rw [hk] at h
    obtain ⟨U,hu,hx,hU⟩ := mem_nhdsWithin.1 h
    refine exact_closed (G := if q then tower p k else D (tower p k)) ⟨U,hu,hx,fun l hl => ?_⟩
    cases l with
    | nil => rfl
    | cons y r =>
      have hy : p k y ↔ q := hU (hl y (.head _))
      simp only [tower, hy]
      split_ifs
      exacts [rfl, (DD _ _).symm]

variable {n : ℕ}

def sphereAt (n k : ℕ) : Set (Euclidean n) :=
  {x | ‖x‖ = 1 ∧ ∀ i : Fin n, k ≤ i.val → x i = 0}

def disk (n : ℕ) := closedBall (0 : Euclidean n) 1

lemma onDisk {x : Euclidean n} : x ∈ disk n ↔ ‖x‖ ≤ 1 := mem_closedBall_zero_iff

lemma sphere_neg (k : ℕ) : MapsTo Neg.neg (sphereAt n k) (sphereAt n k) :=
  fun x hx => ⟨(norm_neg x).trans hx.1, fun i hi => by simp [hx.2 i hi]⟩

lemma compactSphere (k : ℕ) : IsCompact (sphereAt n k) := by
  refine (isCompact_sphere (0 : Euclidean n) 1).of_isClosed_subset
    ((isClosed_eq continuous_norm continuous_const).and ?_) fun x hx => by simpa using hx.1
  simp only [ofPred_forall]
  exact isClosed_iInter fun i => isClosed_iInter fun _ =>
    isClosed_eq (PiLp.continuous_apply _ _ _) continuous_const

def positive (i : ℕ) (v : Euclidean n) : Prop :=
  0 < toLex (if h : i < n then v ⟨i,h⟩ else 0, toLex ⇑v)

lemma sign_flip (i : ℕ) (v : Euclidean n) (hv : v ≠ 0) :
    positive i (-v) ↔ ¬ positive i v := by
  unfold positive
  rw [show (if h : i < n then (-v) ⟨i,h⟩ else 0) = -(if h : i < n then v ⟨i,h⟩ else 0) by
    split_ifs <;> simp]
  generalize (if h : i < n then v ⟨i,h⟩ else 0) = c
  have h : toLex (c, toLex ⇑v) ≠ 0 := fun h => hv (by
    ext j; exact congrFun (congrArg (fun x => ofLex (ofLex x).2) h) j)
  show 0 < -toLex (c, toLex ⇑v) ↔ _
  rw [neg_pos]
  exact ⟨fun h' => h'.asymm, h.lt_or_gt.resolve_right⟩

def paired (P : Co (Euclidean n)) := P + pull Neg.neg P

/-- Pass local closedness down one dimension, allowing a symmetric correction. -/
lemma descend (k : ℕ) (p : ℕ → Euclidean n → Prop)
    (hp : ∀ i, ∀ x ∈ sphereAt n (k+1), p i (-x) ↔ ¬ p i x)
    (T : Set (Euclidean n)) (P : Co (Euclidean n))
    (hc : ∀ x ∈ T, closedAt T x (tower p (k+1) + paired P))
    (H : ℝ → Euclidean n → Euclidean n) (hH : Continuous (Function.uncurry H))
    (hm : ∀ t ∈ Icc (0 : ℝ) 1, MapsTo (H t) (sphereAt n (k+1)) T)
    (h₀ : ∀ x, H 0 (-x) = H 0 x) (h₁ : H 1 = id) :
    ∃ Q : Co (Euclidean n), ∀ x ∈ sphereAt n (k+1),
      closedAt (sphereAt n (k+1)) x (tower p k + paired Q) := by
  obtain ⟨Q,hq⟩ := deformation _ T (compactSphere _) _ H hH
    fun t ht x hx => ⟨hm t ht hx, hc _ (hm t ht hx)⟩
  refine ⟨Q, fun x hx => ?_⟩
  obtain ⟨U,hu,hxU,hu'⟩ := hq x hx
  obtain ⟨V,hv,hxV,hv'⟩ := hq (-x) (sphere_neg _ hx)
  refine ⟨U ∩ Neg.neg ⁻¹' V, hu.inter (hv.preimage continuous_neg), ⟨hxU,hxV⟩, fun l hl => ?_⟩
  have hlS : inside (sphereAt n (k+1)) l := fun y hy => (hl y hy).2
  have ha := hu' l fun y hy => ⟨(hl y hy).1.1, hlS y hy⟩
  have hb := hv' (l.map Neg.neg)
    (List.forall_mem_map.2 fun y hy => ⟨(hl y hy).1.2, sphere_neg _ (hlS y hy)⟩)
  simp only [h₁, List.map_id, List.map_map, Function.id_comp,
    show H 0 ∘ Neg.neg = H 0 from funext h₀] at ha hb
  simp only [Dadd, ← tower_pair p _ _ hp k l hlS, paired, Dpull, ha, hb]
  simp [pull, Function.comp_def]
  grind

lemma sphere_step (k : ℕ) (hk : k < n) :
    ∃ H : ℝ → Euclidean n → Euclidean n, Continuous (Function.uncurry H) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, MapsTo (H t) (sphereAt n k) (sphereAt n (k+1))) ∧
      (∀ x, H 0 (-x) = H 0 x) ∧ H 1 = id := by
  let e : Euclidean n := EuclideanSpace.single ⟨k,hk⟩ 1
  refine ⟨fun t x => t • x + Real.sqrt (1 - t^2) • e, by unfold Function.uncurry; fun_prop,
    fun t ht x hx => ⟨?_, fun j hj => ?_⟩, by simp, by ext; simp⟩
  · have ht2 : 0 ≤ 1 - t^2 := by nlinarith [ht.1,ht.2]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 (by
      simp [e, norm_add_sq_real, real_inner_smul_right,
        EuclideanSpace.inner_single_right, norm_smul, hx.1, hx.2 ⟨k,hk⟩ le_rfl,
        Real.sq_sqrt ht2])
  · simp [e, hx.2 j (by omega), show j ≠ ⟨k,hk⟩ from Fin.ne_of_gt hj]

lemma obstruction (p : ℕ → Euclidean n → Prop)
    (hp : ∀ i x, ‖x‖ = 1 → (p i (-x) ↔ ¬ p i x))
    (k : ℕ) (hk : k < n) (P : Co (Euclidean n))
    (hc : ∀ x ∈ sphereAt n (k+1),
      closedAt (sphereAt n (k+1)) x (tower p k + paired P)) : False := by
  induction k generalizing P with
  | zero =>
    let e : Euclidean n := EuclideanSpace.single ⟨0,hk⟩ 1
    have he : e ∈ sphereAt n 1 :=
      ⟨by simp [e], fun j hj => by simp [e, show j ≠ ⟨0,hk⟩ from Fin.ne_of_gt hj]⟩
    obtain ⟨U,_,hu,hz⟩ := hc e he
    have h := hz [e] (by simp [inside,hu,he])
    simp [D, tower, paired, pull, CharTwo.add_self_eq_zero] at h
  | succ k ih =>
    obtain ⟨H,hh,hm,h₀,h₁⟩ := sphere_step (k+1) hk
    obtain ⟨Q,hq⟩ := descend k p (fun i x hx => hp i x hx.1) _ P hc H hh hm h₀ h₁
    exact ih (by omega) Q hq

theorem boundary_zero (g : Euclidean n → Euclidean n) (hg : ContinuousOn g (disk n))
    (ho : ∀ x, ‖x‖ = 1 → g (-x) = -g x) : ∃ x ∈ disk n, g x = 0 := by
  by_contra! hn
  let p (j : ℕ) (y : Euclidean n) := positive j (g y)
  have hp (i : ℕ) (x : Euclidean n) (hx : ‖x‖ = 1) : p i (-x) ↔ ¬ p i x := by
    simp only [p, ho x hx]
    exact sign_flip _ _ (hn x (onDisk.2 hx.le))
  have hc (x) (hx : x ∈ disk n) : closedAt (disk n) x (tower p n) := by
    obtain ⟨i,hi⟩ : ∃ i, g x i ≠ 0 := not_forall.1 fun h => hn x hx (PiLp.ext h)
    have := hg x hx
    refine tower_closed (i := i) (q := 0 < g x i) ?_ n i.isLt
    filter_upwards [((show ContinuousWithinAt (fun y => g y i) (disk n) x by fun_prop).const_mul
      (g x i)).eventually (lt_mem_nhds (mul_self_pos.2 hi))] with y hy
    simp [p, positive, Prod.Lex.lt_iff, (right_ne_zero_of_mul hy.ne').symm, pos_iff_pos_of_mul_pos hy]
  cases n with
  | zero => exact hn 0 (by simp [disk]) (Subsingleton.elim _ _)
  | succ k =>
    obtain ⟨Q,hq⟩ := descend k p (fun i x hx => hp i x hx.1) (disk (k+1)) 0
      (by rw [show paired (0 : Co (Euclidean (k+1))) = 0 from add_zero 0, add_zero]; exact hc)
      (fun t x => t • x) continuous_smul
      (fun t ht x hx => onDisk.2 (by simpa [norm_smul, hx.1, abs_of_nonneg ht.1] using ht.2))
      (by simp) (funext (one_smul ℝ))
    exact obstruction p hp k (by omega) Q hq

/-- For an injection on the unit ball, move the second point of a chord
from the centre to the opposite endpoint. Above radius one half, compactness
keeps the image chord uniformly away from zero. -/
lemma open_centre (f : Euclidean n → Euclidean n) (hf : ContinuousOn f (disk n))
    (hi : InjOn f (disk n)) : f '' disk n ∈ 𝓝 (f 0) := by
  let a (x : Euclidean n) := max 0 (2 * ‖x‖ - 1)
  let b (x : Euclidean n) := -(a x • x)
  have ha (x) (hx : x ∈ disk n) : a x ∈ Icc (0 : ℝ) 1 :=
    ⟨le_max_left _ _, max_le zero_le_one (by linarith [onDisk.1 hx])⟩
  have hb : MapsTo b (disk n) (disk n) := fun x hx => onDisk.2 (by
    simpa [b, norm_smul, abs_of_nonneg (ha x hx).1] using
      mul_le_one₀ (ha x hx).2 (norm_nonneg _) (onDisk.1 hx))
  let d (x : Euclidean n) := f x - f (b x)
  have hd : ContinuousOn d (disk n) := hf.sub (hf.comp (by unfold b a; fun_prop) hb)
  let w (x : Euclidean n) := ‖d x‖ + max 0 (1 / 2 - ‖x‖)
  obtain ⟨z,hz,hmin⟩ := (isCompact_closedBall (0 : Euclidean n) 1).exists_isMinOn
    ⟨0, by simp⟩ (show ContinuousOn w (disk n) from hd.norm.add (by fun_prop))
  have hpos : 0 < w z := by
    by_cases h : d z = 0
    · have he : z = -(a z • z) := hi hz (hb hz) (sub_eq_zero.1 h)
      have hzz : z = 0 := (smul_eq_zero.1 (show (1 + a z) • z = 0 by
        rw [add_smul, one_smul]; exact add_eq_zero_iff_eq_neg.2 he)).resolve_left
          (by linarith [(ha z hz).1])
      exact add_pos_of_nonneg_of_pos (norm_nonneg _) (by norm_num [hzz])
    · exact add_pos_of_pos_of_nonneg (norm_pos_iff.2 h) (le_max_left _ _)
  refine Metric.mem_nhds_iff.2 ⟨w z,hpos,fun y hy => ?_⟩
  obtain ⟨x,hx,he⟩ := boundary_zero (fun x => d x - (1 - a x) • (y - f 0))
    (hd.sub (by unfold a; fun_prop)) fun x hx => by norm_num [d, b, a, hx]
  have he' : d x = (1 - a x) • (y - f 0) := sub_eq_zero.1 he
  have hsmall : ‖x‖ < 1 / 2 := by
    by_contra! h
    have hm : w x ≤ ‖y - f 0‖ := by
      simp only [w, max_eq_left (show 1 / 2 - ‖x‖ ≤ 0 by linarith), add_zero, he', norm_smul,
        Real.norm_of_nonneg (sub_nonneg.2 (ha x hx).2)]
      exact mul_le_of_le_one_left (norm_nonneg _) (by linarith [(ha x hx).1])
    exact ((hmin hx).trans hm).not_gt (mem_ball_iff_norm.1 hy)
  have hax : a x = 0 := max_eq_left (by linarith)
  exact ⟨x,hx, by simpa [d, b, hax] using he'⟩

lemma invariance (n : ℕ) (U : Set (Euclidean n)) (f : Euclidean n → Euclidean n) (hU : IsOpen U)
    (hf : ContinuousOn f U) (hi : InjOn f U) : IsOpen (f '' U) := by
  refine isOpen_iff_mem_nhds.2 ?_
  rintro _ ⟨a,ha,rfl⟩
  obtain ⟨r,hr,hu⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hU.mem_nhds ha)
  let e (x : Euclidean n) := a + r • x
  have he : MapsTo e (disk n) U := fun x hx => hu (by
    simpa [e, norm_smul, abs_of_pos hr] using mul_le_of_le_one_right hr.le (onDisk.1 hx))
  have h := open_centre (f ∘ e) (hf.comp (by unfold e; fun_prop) he) fun x hx y hy h =>
    smul_right_injective _ hr.ne' (add_left_cancel (hi (he hx) (he hy) h))
  rw [show (f ∘ e) 0 = f a by simp [e]] at h
  exact mem_of_superset h (image_comp f e _ ▸ image_mono he.image_subset)

end
end LocalParity

theorem OMA.solution : OMA.R_opg_which_compact_boundaryless_3_manifolds_embed_smoothly_in_the_4_sphere_R1_H1_R3.H1 := by
  exact LocalParity.invariance
