import OMAStatements.S_mo_3332
import Mathlib
/-!
# Two commuting maps of the disk that never agree

This refutes the statement of the problem. There are two continuous maps of the
closed unit disk of the plane into itself that commute and have different values
at every point.

Earlier work. A negative answer in dimension two was announced before this file
was written, by P. Ivanisvili in a comment on the MathOverflow question, dated
23 December 2026 (UTC). The comment credits an AI system and names the same key idea: a
compatible labelling of the edges in the commuting diagram of finite trees of
R. Hernandez-Gutierrez and L. C. Hoehn (Colloq. Math. 151 (2018), arXiv
1608.08094), a common invariant dendrite, and a retraction. F. Temur (arXiv
2609.06247) had used such diagrams, due to L. G. Oversteegen and J. T. Rogers, to
refute Horn's conjecture in Hilbert space. The argument below was found without
knowledge of the comment. This file claims no priority for the answer.

Method. The first part builds a sequence of finite trees with two maps from each
tree to the one before it, which commute in the evident sense. The two maps to
the bottom tree never agree, at a vertex or inside an edge. It uses the traversals and the triods
of Hernandez-Gutierrez and Hoehn, but encodes traversals as finite words. The
induction matches projected walks by checking their starting vertices and
comparing their lists of moves after deleting pauses. Every edge carries a label.
An edge that the first map does not collapse keeps its label in the image, and an
edge that the second map does not collapse has an image whose label is smaller by
one. In the second part the sequences of vertices of all the trees form a
compact space with countably many edges. Each edge cuts this space in two, and
the cuts are nested or disjoint. Filling in the edges inside a cube gives a
compact space on which both maps act continuously, commute and never agree. A
kernel formed from coordinatewise minima gives it a metric with the four point
inequality and midpoints. Such a space embeds in the disk by an explicit pair of
coordinates and is a retract of the disk. Composing with the retraction carries
the two maps to the disk.

Argument and Lean text by an AI model (GPT-6.3 Astra), from an outline partly
set out by Claude Opus 5.6, which also checked and submitted the file.
-/

section


end

section
/-! Interfaces for the disk problem. All graphs have indexed, arbitrarily oriented
edges. A step can use an edge backwards or stay put. -/
noncomputable section
namespace OMA.DiskLean

abbrev Disk : Type := ↥(Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)

structure Ends (V E : Type) where
  src : E → V
  dst : E → V

variable {V E W F : Type}

def Along (G : Ends V E) (e : E) (x y : V) : Prop :=
  (x = G.src e ∧ y = G.dst e) ∨ (x = G.dst e ∧ y = G.src e)

def Step (G : Ends V E) (x y : V) : Prop :=
  x = y ∨ ∃ e, Along G e x y

def SimpMap (G : Ends V E) (H : Ends W F) (a : V → W) : Prop :=
  ∀ e, Step H (a (G.src e)) (a (G.dst e))

def NoFlip (p q : W × W) : Prop := ¬ (p.1 = q.2 ∧ p.2 = q.1)

def Apart (G : Ends V E) (a b : V → W) : Prop :=
  (∀ x, a x ≠ b x) ∧
  ∀ e, NoFlip (a (G.src e), b (G.src e)) (a (G.dst e), b (G.dst e))

structure FinTree (G : Ends V E) : Prop where
  smallV : Finite V
  smallE : Finite E
  size : Nat.card V = Nat.card E + 1
  joined : ∀ f : V → Bool, (∀ e, f (G.src e) = f (G.dst e)) → ∀ x y, f x = f y

structure Tree where
  V : Type
  E : Type
  g : Ends V E
  tree : FinTree g

structure Ladder where
  T : ℕ → Tree
  a : ∀ n, (T (n+1)).V → (T n).V
  b : ∀ n, (T (n+1)).V → (T n).V
  sa : ∀ n, SimpMap (T (n+1)).g (T n).g (a n)
  sb : ∀ n, SimpMap (T (n+1)).g (T n).g (b n)
  square : ∀ n x, a n (b (n+1) x) = b n (a (n+1) x)
  apart : Apart (T 1).g (a 0) (b 0)

/- Paths use a list of directed pairs. The empty list has specified endpoints. -/
abbrev Moves (X : Type) := List (X × X)

inductive Walk (R : V → V → Prop) : V → V → Moves V → Prop
  | nil (x : V) : Walk R x x []
  | cons {x y z : V} {l : Moves V} :
      R x y → Walk R y z l → Walk R x z ((x,y) :: l)

def travel (f : V → W) (p : Moves V) : Moves W := by
  classical
  exact (p.map (fun s => (f s.1, f s.2))).filter (fun t => decide (t.1 ≠ t.2))

def backwards (p : Moves V) : Moves V := p.reverse.map Prod.swap

def MatchTag (G : Ends V E) (k : E → ℕ) (d i : ℕ) (x y : V) : Prop :=
  ∀ e, Along G e x y → i = k e + d

variable {S T U : Tree}

structure Tags (L : Ladder) where
  k : ∀ n, (L.T n).E → ℕ
  ta : ∀ n e, MatchTag (L.T n).g (k n) 0 (k (n+1) e)
    (L.a n ((L.T (n+1)).g.src e)) (L.a n ((L.T (n+1)).g.dst e))
  tb : ∀ n e, MatchTag (L.T n).g (k n) 1 (k (n+1) e)
    (L.b n ((L.T (n+1)).g.src e)) (L.b n ((L.T (n+1)).g.dst e))

/- Vertex sequences and their edges. The coordinate spaces are discrete. -/
instance vertexTopology (S : Tree) : TopologicalSpace S.V := ⊥

abbrev Tape (L : Ladder) := ∀ n, (L.T n).V

def dropA (L : Ladder) (x : Tape L) : Tape L := fun n => L.a n (x (n+1))
def dropB (L : Ladder) (x : Tape L) : Tape L := fun n => L.b n (x (n+1))

structure Markers (L : Ladder) where
  w : ℕ → Tape L
  a : ∀ i, dropA L (w i) = w i
  b : ∀ i, dropB L (w (i+1)) = w i

abbrev HeadV (L : Ladder) (n : ℕ) := ∀ i : Fin n, (L.T i.val).V
def takeV (L : Ladder) (n : ℕ) (x : Tape L) : HeadV L n := fun i => x i.val

structure Key (L : Ladder) where
  n : ℕ
  pre : HeadV L n
  e : (L.T n).E

variable {L : Ladder}

def tip (K : Tags L) (M : Markers L) (d : Key L) (v : (L.T d.n).V) : Tape L :=
  fun i =>
    if h : i < d.n then d.pre ⟨i,h⟩
    else if h' : d.n = i then h' ▸ v
    else M.w (K.k d.n d.e) i

def wires (K : Tags L) (M : Markers L) : Ends (Tape L) (Key L) where
  src d := tip K M d ((L.T d.n).g.src d.e)
  dst d := tip K M d ((L.T d.n).g.dst d.e)

abbrev ShortKey (L : Ladder) (n : ℕ) := {d : Key L // d.n < n}

def truncG (K : Tags L) (M : Markers L) (n : ℕ) : Ends (HeadV L n) (ShortKey L n) where
  src d := takeV L n ((wires K M).src d.val)
  dst d := takeV L n ((wires K M).dst d.val)

/- Edge coordinates and the union of closed segments. -/
def Different (G : Ends V E) (c : E → V → ℝ) : Prop :=
  ∀ e f, c e (G.src f) ≠ c e (G.dst f) ↔ e = f

def FiniteCodes (G : Ends V E) : Prop :=
  ∀ r : V, ∃ c : E → V → ℝ, (∀ e x, c e x = 0 ∨ c e x = 1) ∧
    (∀ e, c e r = 0) ∧ Different G c ∧
    (∀ x y, (∀ e, c e x = c e y) → x = y) ∧
    (∀ e (b : V → ℝ), (∀ x, b x = 0 ∨ b x = 1) → b r = 0 →
      (∀ f, b (G.src f) ≠ b (G.dst f) ↔ e = f) → b = c e)

def Rule (u v : ℝ) : Prop := u = 0 ∨ v = 1

def Compatible {X : Type} (c : E → X → ℝ) : Prop :=
  ∀ e f, e ≠ f →
    (∀ x, Rule (c e x) (c f x)) ∨ (∀ x, Rule (c f x) (c e x)) ∨
    (∀ x, c e x = 0 ∨ c f x = 0)

structure Cuts [TopologicalSpace V] (G : Ends V E) where
  bit : E → V → ℝ
  binary : ∀ e x, bit e x = 0 ∨ bit e x = 1
  cont : ∀ e, Continuous (bit e)
  root : ∃ x, ∀ e, bit e x = 0
  diff : Different G bit
  sep : ∀ x y, (∀ e, bit e x = bit e y) → x = y
  pairwise : Compatible bit

def mix (c : E → V → ℝ) (x y : V) (t : ℝ) : E → ℝ :=
  fun e => (1-t) * c e x + t * c e y

def body (G : Ends V E) (c : E → V → ℝ) : Set (E → ℝ) :=
  {z | ∃ x y, Step G x y ∧ ∃ t ∈ Set.Icc (0 : ℝ) 1, z = mix c x y t}

def coord (X : Set (E → ℝ)) (e : E) (x : X) : ℝ := x.val e

structure Fan (X : Set (E → ℝ)) : Prop where
  compact : IsCompact X
  unit : ∀ x : X, ∀ e, coord X e x ∈ Set.Icc (0 : ℝ) 1
  base : (0 : E → ℝ) ∈ X
  pairwise : Compatible (coord X)
  segment : ∀ e : E, ∃ u : X, coord X e u = 1 ∧
    ∀ t ∈ Set.Icc (0 : ℝ) 1, ∃ v : X, coord X e v = t ∧
      ∀ f, f ≠ e → coord X f v = coord X f u

structure PairMaps (X : Type) [TopologicalSpace X] where
  a : X → X
  b : X → X
  ca : Continuous a
  cb : Continuous b
  square : ∀ x, a (b x) = b (a x)
  diff : ∀ x, a x ≠ b x

def Acts (G : Ends V E) (c : E → V → ℝ) (f : V → V)
    (a : body G c → body G c) : Prop :=
  ∀ (z : body G c) (x y : V), Step G x y → ∀ t ∈ Set.Icc (0 : ℝ) 1,
    z.val = mix c x y t → (a z).val = mix c (f x) (f y) t

/- A strictly increasing continuous function on the cube of codes. -/
def InCube (z : E → ℝ) : Prop := ∀ e, z e ∈ Set.Icc (0 : ℝ) 1

structure Score (E : Type) where
  val : (E → ℝ) → ℝ
  cont : ContinuousOn val {z | InCube z}
  unit : ∀ x, InCube x → val x ∈ Set.Icc (0 : ℝ) 1
  strict : ∀ x y, InCube x → InCube y → (∀ e, x e ≤ y e) →
    (∃ e, x e < y e) → val x < val y

def common (s : Score E) {X : Set (E → ℝ)} (x y : X) : ℝ :=
  s.val (fun e => min (x.val e) (y.val e))

structure Kernel (X : Type) [TopologicalSpace X] (p : X → X → ℝ) : Prop where
  cont : Continuous (fun z : X × X => p z.1 z.2)
  symm : ∀ x y, p x y = p y x
  unit : ∀ x y, p x y ∈ Set.Icc (0 : ℝ) 1
  le : ∀ x y, p x y ≤ p x x
  eq : ∀ x y, p x x = p x y → p y y = p x y → x = y
  fork : ∀ x y z, min (p x y) (p y z) ≤ p x z

end OMA.DiskLean
end
end

section
namespace OMA.DiskLean

variable {L : Ladder}

namespace PS

variable (K : Tags L) (M : Markers L)

lemma wire_off (d : Key L) {i : ℕ} (hi : d.n ≠ i) :
    (wires K M).src d i = (wires K M).dst d i := by
  simp only [wires, tip, dif_neg hi]

variable (f : ∀ n, (L.T (n+1)).V → (L.T n).V) (δ : ℕ)

/-- For a surviving edge the prefix shifts independently of the endpoint.
The tag equation determines the marker on the entire tail. -/
lemma shift_tip (hm : ∀ i j, f j (M.w (i+δ) (j+1)) = M.w i j)
    {n : ℕ} (p : HeadV L (n+1)) (e : (L.T (n+1)).E) (a : (L.T n).E)
    (ht : K.k (n+1) e = K.k n a + δ) (v : (L.T (n+1)).V) :
    (fun j => f j (tip K M ⟨n+1, p, e⟩ v (j+1))) =
      tip K M ⟨n, fun i => f i.val (p ⟨i.val+1, Nat.succ_lt_succ i.isLt⟩), a⟩ (f n v) := by
  funext j
  rcases lt_trichotomy j n with h | rfl | h
  · simp [tip, h]
  · simp [tip]
  · simp [tip, h.not_gt, h.ne, ht, hm]

lemma shift_simpMap (hs : ∀ n, SimpMap (L.T (n+1)).g (L.T n).g (f n))
    (ht : ∀ n e, MatchTag (L.T n).g (K.k n) δ (K.k (n+1) e)
      (f n ((L.T (n+1)).g.src e)) (f n ((L.T (n+1)).g.dst e)))
    (hm : ∀ i j, f j (M.w (i+δ) (j+1)) = M.w i j) :
    SimpMap (wires K M) (wires K M) (fun x j => f j (x (j+1))) := by
  rintro ⟨_ | n, p, e⟩
  · left
    funext j
    exact congrArg (f j) (wire_off K M ⟨0, p, e⟩ (Nat.succ_ne_zero j).symm)
  rcases hs n e with h | ⟨a, ha⟩
  · left
    funext j
    by_cases hj : n = j
    · subst j
      simpa [wires, tip] using h
    · exact congrArg (f j) (wire_off K M ⟨n+1, p, e⟩ (Nat.succ_ne_succ_iff.mpr hj))
  · have he := shift_tip K M f δ hm p e a (ht n e a ha)
    right
    let b : Key L := ⟨n, fun i => f i.val (p ⟨i.val+1, Nat.succ_lt_succ i.isLt⟩), a⟩
    refine ⟨b, ?_⟩
    rcases ha with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · left
      exact ⟨(he _).trans (congrArg (tip K M b) hu), (he _).trans (congrArg (tip K M b) hv)⟩
    · right
      exact ⟨(he _).trans (congrArg (tip K M b) hu), (he _).trans (congrArg (tip K M b) hv)⟩

lemma wire_apart : Apart (wires K M) (dropA L) (dropB L) := by
  constructor
  · exact fun x h => L.apart.1 (x 1) (congrFun h 0)
  intro d h
  have h₁ : L.a 0 ((wires K M).src d 1) = L.b 0 ((wires K M).dst d 1) := congrFun h.1 0
  have h₂ : L.b 0 ((wires K M).src d 1) = L.a 0 ((wires K M).dst d 1) := congrFun h.2 0
  by_cases hd : d.n = 1
  · obtain ⟨n, p, e⟩ := d
    change n = 1 at hd
    subst n
    simp [wires, tip] at h₁ h₂
    exact L.apart.2 e ⟨h₁, h₂⟩
  · rw [wire_off K M d hd] at h₁
    exact L.apart.1 _ h₁

end PS

theorem wire_maps (K : Tags L) (M : Markers L) :
    SimpMap (wires K M) (wires K M) (dropA L) ∧
    SimpMap (wires K M) (wires K M) (dropB L) ∧
    Apart (wires K M) (dropA L) (dropB L) := by
  exact ⟨PS.shift_simpMap K M L.a 0 L.sa K.ta (fun i j => congrFun (M.a i) j),
    PS.shift_simpMap K M L.b 1 L.sb K.tb (fun i j => congrFun (M.b i) j),
    PS.wire_apart K M⟩

theorem tape_facts (L : Ladder) : CompactSpace (Tape L) ∧ Countable (Key L) := by
  have : ∀ n, Finite (L.T n).V := fun n => (L.T n).tree.smallV
  have : ∀ n, Finite (L.T n).E := fun n => (L.T n).tree.smallE
  refine ⟨inferInstance, ?_⟩
  let pack : (Σ n, HeadV L n × (L.T n).E) → Key L := fun q => ⟨q.1, q.2.1, q.2.2⟩
  exact Function.Surjective.countable (f := pack) fun d => ⟨⟨d.n, d.pre, d.e⟩, rfl⟩

theorem drop_continuity (L : Ladder) : Continuous (dropA L) ∧ Continuous (dropB L) := by
  have : ∀ n, DiscreteTopology (L.T n).V := fun _ => ⟨rfl⟩
  have hc (f : ∀ n, (L.T (n+1)).V → (L.T n).V) :
      Continuous (fun (x : Tape L) (n : ℕ) => f n (x (n+1))) := by
    apply continuous_pi
    intro n
    exact (continuous_of_discreteTopology (f := f n)).comp (continuous_apply (n+1))
  exact ⟨hc L.a, hc L.b⟩

end OMA.DiskLean

end

section
namespace OMA.DiskLean

variable {L : Ladder}

namespace PT

def appendVertex (L : Ladder) (n : ℕ) :
    (L.T n).V × HeadV L n ≃ HeadV L (n+1) :=
  Fin.snocEquiv (fun i : Fin (n+1) => (L.T i.val).V)

theorem take_tip (K : Tags L) (M : Markers L) (n : ℕ)
    (p : HeadV L n) (e : (L.T n).E) (v : (L.T n).V) :
    takeV L (n+1) (tip K M ⟨n,p,e⟩ v) = appendVertex L n (v,p) := by
  apply (appendVertex L n).symm.injective
  rw [Equiv.symm_apply_apply]
  apply Prod.ext
  · change tip K M ⟨n,p,e⟩ v n = v
    simp [tip]
  · funext i
    change tip K M ⟨n,p,e⟩ v i.val = p i
    simp [tip, i.isLt]

/-- The edges at level n force the coloring to descend to the first n entries. -/
theorem joined_succ (K : Tags L) (M : Markers L) (n : ℕ)
    (h : FinTree (truncG K M n)) (f : HeadV L (n+1) → Bool)
    (hf : ∀ d, f ((truncG K M (n+1)).src d) = f ((truncG K M (n+1)).dst d))
    (x y : HeadV L (n+1)) : f x = f y := by
  have fiber (p : HeadV L n) (v w : (L.T n).V) :
      f (appendVertex L n (v,p)) = f (appendVertex L n (w,p)) := by
    refine (L.T n).tree.joined (fun u => f (appendVertex L n (u,p))) ?_ v w
    intro e
    rw [← take_tip K M n p e, ← take_tip K M n p e]
    exact hf ⟨⟨n,p,e⟩, Nat.lt_succ_self n⟩
  let g := fun p : HeadV L n => f (appendVertex L n (M.w 0 n,p))
  have desc (z : HeadV L (n+1)) : f z = g ((appendVertex L n).symm z).2 :=
    (congrArg f ((appendVertex L n).apply_symm_apply z)).symm.trans
      (fiber ((appendVertex L n).symm z).2 ((appendVertex L n).symm z).1 (M.w 0 n))
  rw [desc x, desc y]
  apply h.joined g
  intro d
  have he := hf ⟨d.val, Nat.lt_succ_of_lt d.property⟩
  rw [desc, desc] at he
  exact he

/-- Old keys keep their data. Each prefix also gets a copy of the level n edges. -/
def extendKey (L : Ladder) (n : ℕ) :
    ShortKey L n ⊕ (HeadV L n × (L.T n).E) → ShortKey L (n+1) :=
  Sum.elim (fun d => ⟨d.val, Nat.lt_succ_of_lt d.property⟩)
    (fun q => ⟨⟨n,q.1,q.2⟩, Nat.lt_succ_self n⟩)

theorem extendKey_bijective (L : Ladder) (n : ℕ) :
    Function.Bijective (extendKey L n) := by
  constructor
  · have sep (d : ShortKey L n) (q : HeadV L n × (L.T n).E) :
        extendKey L n (.inl d) ≠ extendKey L n (.inr q) := by
      intro h
      exact (Nat.ne_of_lt d.property) (congrArg (fun k : ShortKey L (n+1) => k.val.n) h)
    rintro (d | ⟨p,e⟩) (c | ⟨r,b⟩) h
    · exact congrArg Sum.inl (Subtype.ext (congrArg (fun k : ShortKey L (n+1) => k.val) h))
    · exact (sep d (r,b) h).elim
    · exact (sep c (p,e) h.symm).elim
    · have eq : Key.mk n p e = Key.mk n r b := congrArg Subtype.val h
      cases eq
      rfl
  · rintro ⟨⟨m,p,e⟩, h⟩
    change m < n+1 at h
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ h) with hm | rfl
    · exact ⟨.inl ⟨⟨m,p,e⟩, hm⟩, rfl⟩
    · exact ⟨.inr (p,e), rfl⟩

end PT

theorem trunc_tree (K : Tags L) (M : Markers L) (n : ℕ) :
    FinTree (truncG K M n) := by
  induction n with
  | zero =>
    have : IsEmpty (ShortKey L 0) := ⟨fun d => Nat.not_lt_zero _ d.property⟩
    have : Nonempty (HeadV L 0) := ⟨takeV L 0 (M.w 0)⟩
    have : Subsingleton (HeadV L 0) := ⟨fun _ _ => funext fun i => Fin.elim0 i⟩
    refine ⟨inferInstance, inferInstance, ?_, fun f _ x y => congrArg f (Subsingleton.elim x y)⟩
    rw [Nat.card_unique, Nat.card_of_isEmpty]
  | succ n ih =>
    have := ih.smallV
    have := ih.smallE
    have := (L.T n).tree.smallV
    have := (L.T n).tree.smallE
    have hk := PT.extendKey_bijective L n
    refine ⟨Finite.of_equiv _ (PT.appendVertex L n), Finite.ofBijective hk, ?_,
      PT.joined_succ K M n ih⟩
    rw [← Nat.card_congr (PT.appendVertex L n), ← Nat.card_eq_of_bijective _ hk,
      Nat.card_sum, Nat.card_prod, Nat.card_prod, (L.T n).tree.size, Nat.add_mul,
      Nat.one_mul, Nat.mul_comm (Nat.card (L.T n).E), Nat.add_comm (Nat.card (ShortKey L n)),
      Nat.add_assoc, ← ih.size]

end OMA.DiskLean

end

section
namespace OMA.DiskLean
namespace PU

variable {V E : Type} {G : Ends V E}

def delta (a b : Bool) : Bool := decide (a ≠ b)

lemma delta_true {a b : Bool} : delta a b = true ↔ a ≠ b :=
  decide_eq_true_iff

lemma delta_false {a b : Bool} : delta a b = false ↔ a = b := by
  simp [delta]

lemma delta_swap (a b c d : Bool) :
    delta a b = delta c d ↔ delta a c = delta b d := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

def dataAt (G : Ends V E) (r : V) (b : V → Bool) : Bool × (E → Bool) :=
  (b r, fun e => delta (b (G.src e)) (b (G.dst e)))

/-- A coloring is determined by its root value and its changes on edges.
The tree count then ensures that every prescription is realized. -/
lemma data_bijective (h : FinTree G) (r : V) : Function.Bijective (dataAt G r) := by
  have := h.smallV
  have := h.smallE
  apply (Nat.bijective_iff_injective_and_card _).mpr
  constructor
  · intro b c heq
    have hd : ∀ e, delta (b (G.src e)) (c (G.src e)) =
        delta (b (G.dst e)) (c (G.dst e)) :=
      fun e => (delta_swap _ _ _ _).mpr (congrFun (congrArg Prod.snd heq) e)
    funext x
    apply delta_false.mp
    exact (h.joined (fun v => delta (b v) (c v)) hd x r).trans
      (delta_false.mpr (congrArg Prod.fst heq))
  · rw [Nat.card_fun, Nat.card_prod, Nat.card_fun, h.size, pow_succ, Nat.mul_comm]

/-- Remove one possible change at a time by toggling the corresponding cut. -/
lemma agree (h : FinTree G) (u : E → V → Bool)
    (du : ∀ e f, u e (G.src f) ≠ u e (G.dst f) ↔ e = f)
    {x y : V} (hu : ∀ e, u e x = u e y) (s : Finset E) :
    ∀ b : V → Bool, (∀ f, f ∉ s → b (G.src f) = b (G.dst f)) → b x = b y := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro b hb
    exact h.joined b (fun f => hb f (Finset.notMem_empty f)) x y
  | @insert e s _ ih =>
    intro b hb
    by_cases he : b (G.src e) = b (G.dst e)
    · apply ih b
      intro f hf
      by_cases hfe : f = e
      · exact hfe.symm ▸ he
      · exact hb f (by simp [hfe, hf])
    · have ho : delta (b x) (u e x) = delta (b y) (u e y) := by
        apply ih (fun v => delta (b v) (u e v))
        intro f hf
        apply (delta_swap _ _ _ _).mpr
        rw [Bool.eq_iff_iff, delta_true, delta_true, du]
        by_cases hfe : f = e
        · subst f
          exact iff_of_true he rfl
        · exact iff_of_false (fun hn => hn (hb f (by simp [hfe, hf]))) (Ne.symm hfe)
      exact delta_false.mp (((delta_swap _ _ _ _).mp ho).trans (delta_false.mpr (hu e)))

noncomputable def realBit (a : Bool) : ℝ := if a then 1 else 0

lemma realBit_inj : Function.Injective realBit := by
  intro a b hab
  cases a <;> cases b <;> simp_all [realBit]

lemma realBit_ne {a b : Bool} : realBit a ≠ realBit b ↔ a ≠ b :=
  not_congr realBit_inj.eq_iff

end PU

open PU in
theorem finite_codes {V E : Type} {G : Ends V E} (h : FinTree G) : FiniteCodes G := by
  classical
  intro r
  have bij := data_bijective h r
  choose u hu using fun e : E => bij.surjective (false, fun f => decide (e = f))
  have du : ∀ e f, u e (G.src f) ≠ u e (G.dst f) ↔ e = f := by
    intro e f
    have he : delta (u e (G.src f)) (u e (G.dst f)) = decide (e = f) :=
      congrFun (congrArg Prod.snd (hu e)) f
    rw [← delta_true, he, decide_eq_true_iff]
  refine ⟨fun e x => realBit (u e x), ?_, ?_, ?_, ?_, ?_⟩
  · intro e x
    change realBit (u e x) = 0 ∨ realBit (u e x) = 1
    cases u e x
    · exact Or.inl rfl
    · exact Or.inr rfl
  · intro e
    have he : u e r = false := congrArg Prod.fst (hu e)
    exact congrArg realBit he
  · exact fun e f => realBit_ne.trans (du e f)
  · intro x y heq
    have := h.smallE
    let _ := Fintype.ofFinite E
    have hx := agree h u du (x := x) (y := y) (fun e => realBit_inj (heq e))
      Finset.univ (fun v => decide (x = v)) (fun f hf => (hf (Finset.mem_univ f)).elim)
    simpa using hx
  · intro e b hb hr hd
    have lift : ∀ x, ∃ t : Bool, realBit t = b x := by
      intro x
      rcases hb x with h0 | h1
      · exact ⟨false, h0.symm⟩
      · exact ⟨true, h1.symm⟩
    choose a ha using lift
    have ha' : a = u e := by
      apply bij.injective
      rw [hu]
      apply Prod.ext
      · exact realBit_inj ((ha r).trans hr)
      · funext f
        change delta (a (G.src f)) (a (G.dst f)) = decide (e = f)
        rw [Bool.eq_iff_iff, delta_true, decide_eq_true_iff, ← realBit_ne, ha, ha, hd]
    subst a
    exact funext (fun x => (ha x).symm)

end OMA.DiskLean

end

section
namespace OMA.DiskLean
namespace PU

/-- On the two selected edges the displayed disjunction is true.
On all other edges both of its inputs are unchanged. -/
lemma finite_compatible {V E : Type} {G : Ends V E} (t : FinTree G)
    {c : E → V → ℝ} (hb : ∀ e x, c e x = 0 ∨ c e x = 1)
    {r : V} (hr : ∀ e, c e r = 0) (hd : Different G c) : Compatible c := by
  classical
  intro e f hef
  have fixed : ∀ i j, i ≠ j → c i (G.src j) = c i (G.dst j) := by
    intro i j hij
    by_contra hn
    exact hij ((hd i j).mp hn)
  let P := fun x => c e x = c e (G.src f) ∨ c f x = c f (G.src e)
  have edge : ∀ g, decide (P (G.src g)) = decide (P (G.dst g)) := by
    intro g
    rw [Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff]
    dsimp only [P]
    by_cases he : e = g
    · subst g
      exact iff_of_true (Or.inr rfl) (Or.inr (fixed f e hef.symm).symm)
    by_cases hf : f = g
    · subst g
      exact iff_of_true (Or.inl rfl) (Or.inl (fixed e f hef).symm)
    rw [fixed e g he, fixed f g hf]
  have all : ∀ x, P x := by
    intro x
    apply of_decide_eq_true
    exact (t.joined (fun v => decide (P v)) edge x (G.src e)).trans
      (decide_eq_true (show P (G.src e) from Or.inr rfl))
  dsimp only [P] at all
  rcases hb e (G.src f) with a | a <;> rcases hb f (G.src e) with b | b
  · right
    right
    intro x
    simpa only [a, b] using all x
  · left
    intro x
    simpa only [Rule, a, b] using all x
  · right
    left
    intro x
    simpa only [Rule, a, b] using (all x).symm
  · have h := all r
    simp [hr, a, b] at h

variable {L : Ladder}

lemma cont_head (n : ℕ) (f : HeadV L n → ℝ) :
    Continuous (fun x : Tape L => f (takeV L n x)) := by
  have : ∀ S : Tree, DiscreteTopology S.V := fun S => discreteTopology_bot S.V
  have hc : Continuous (takeV L n) :=
    continuous_pi fun i => continuous_apply (A := fun j => (L.T j).V) i.val
  have hf : Continuous f := continuous_of_discreteTopology
  exact hf.comp hc

/-- The finite cut can be tested on every wire. Wires introduced later
have identical endpoints in this prefix. -/
lemma test_wire {K : Tags L} {M : Markers L} {n : ℕ}
    {c : ShortKey L n → HeadV L n → ℝ} (hd : Different (truncG K M n) c)
    (e : ShortKey L n) (f : Key L) :
    c e (takeV L n ((wires K M).src f)) ≠ c e (takeV L n ((wires K M).dst f)) ↔
      e.val = f := by
  by_cases hf : f.n < n
  · exact (hd e ⟨f, hf⟩).trans Subtype.ext_iff
  · have he : takeV L n ((wires K M).src f) = takeV L n ((wires K M).dst f) := by
      funext i
      have hi : i.val < f.n := lt_of_lt_of_le i.isLt (le_of_not_gt hf)
      simp only [takeV, wires, tip, dif_pos hi]
    exact iff_of_false (fun h => h (congrArg (c e) he))
      (fun h => hf (h ▸ e.property))

end PU

variable {L : Ladder}

open PU in
theorem coherent_cuts (K : Tags L) (M : Markers L)
    (trees : ∀ n, FinTree (truncG K M n))
    (codes : ∀ n, FiniteCodes (truncG K M n)) :
    Nonempty (Cuts (wires K M)) := by
  choose c hb hr hd hs hu using fun n => codes n (takeV L n (M.w 0))
  let bit := fun (e : Key L) (x : Tape L) =>
    c (e.n + 1) ⟨e, Nat.lt_succ_self _⟩ (takeV L (e.n + 1) x)
  -- Restrict a longer prefix to the first one containing e. The resulting
  -- bit has the same root and the same change rule as the longer cut.
  have agreeAt : ∀ n (e : ShortKey L n) (x : Tape L),
      bit e.val x = c n e (takeV L n x) := by
    intro n e x
    let m := e.val.n + 1
    let p : HeadV L n → HeadV L m :=
      fun v i => v ⟨i.val, lt_of_lt_of_le i.isLt (Nat.succ_le_of_lt e.property)⟩
    let d : ShortKey L m := ⟨e.val, Nat.lt_succ_self _⟩
    have eq : (fun v => c m d (p v)) = c n e := by
      apply hu n e
      · exact fun v => hb m d (p v)
      · exact hr m d
      · intro f
        have sameKey : e.val = f.val ↔ e = f := Subtype.ext_iff.symm
        exact (test_wire (hd m) d f.val).trans sameKey
    exact congrFun eq (takeV L n x)
  refine ⟨⟨bit, ?_, ?_, ⟨M.w 0, ?_⟩, ?_, ?_, ?_⟩⟩
  · exact fun e x => hb (e.n + 1) ⟨e, Nat.lt_succ_self _⟩ (takeV L (e.n + 1) x)
  · exact fun e => cont_head (e.n + 1) (c (e.n + 1) ⟨e, Nat.lt_succ_self _⟩)
  · exact fun e => hr (e.n + 1) ⟨e, Nat.lt_succ_self _⟩
  · exact fun e f => test_wire (hd (e.n + 1)) ⟨e, Nat.lt_succ_self _⟩ f
  · intro x y hxy
    funext i
    have same : takeV L (i + 1) x = takeV L (i + 1) y := by
      apply hs
      intro e
      rw [← agreeAt, ← agreeAt, hxy]
    exact congrFun same ⟨i, Nat.lt_succ_self i⟩
  · intro e f hef
    let n := max e.n f.n + 1
    let a : ShortKey L n := ⟨e, Nat.lt_succ_of_le (le_max_left _ _)⟩
    let b : ShortKey L n := ⟨f, Nat.lt_succ_of_le (le_max_right _ _)⟩
    have hab : a ≠ b := fun h => hef (congrArg Subtype.val h)
    have he : ∀ x, bit e x = c n a (takeV L n x) := agreeAt n a
    have hf : ∀ x, bit f x = c n b (takeV L n x) := agreeAt n b
    simp_rw [he, hf]
    rcases finite_compatible (trees n) (hb n) (hr n) (hd n) a b hab with h | h | h
    · exact Or.inl fun x => h (takeV L n x)
    · exact Or.inr (Or.inl fun x => h (takeV L n x))
    · exact Or.inr (Or.inr fun x => h (takeV L n x))

end OMA.DiskLean

end

section
namespace OMA.DiskLean

section Segments
variable {V E : Type} [TopologicalSpace V] {G : Ends V E}

namespace PV

lemma fixed_bit (c : Cuts G) {x y : V} {e f : E} (hne : f ≠ e)
    (h : Along G e x y) : c.bit f x = c.bit f y := by
  have he : c.bit f (G.src e) = c.bit f (G.dst e) :=
    not_not.mp (mt (c.diff f e).mp hne)
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact he
  · exact he.symm

lemma eq_or_along (c : Cuts G) {x y : V} (h : Step G x y) (e : E) :
    c.bit e x = c.bit e y ∨ Along G e x y := by
  rcases h with rfl | ⟨f, hf⟩
  · exact Or.inl rfl
  by_cases he : e = f
  · subst f
    exact Or.inr hf
  exact Or.inl (fixed_bit c he hf)

lemma mix_eq (c : Cuts G) {x y : V} {e : E} {a : ℝ}
    (hx : c.bit e x = a) (hy : c.bit e y = a) (t : ℝ) :
    mix c.bit x y t e = a := by
  rw [mix, hx, hy, ← add_mul, sub_add_cancel, one_mul]

/-- Since one of the two bits stays fixed, some side of the clause holds
at both endpoints and hence on the entire segment. -/
lemma clause (c : Cuts G) {e f : E} (hne : e ≠ f) {a b : ℝ}
    (h : ∀ x, c.bit e x = a ∨ c.bit f x = b) (z : body G c.bit) :
    coord _ e z = a ∨ coord _ f z = b := by
  rcases z with ⟨z, x, y, hs, t, _, rfl⟩
  have same := (eq_or_along c hs e).imp_right (fixed_bit c hne.symm)
  have both : (c.bit e x = a ∧ c.bit e y = a) ∨ (c.bit f x = b ∧ c.bit f y = b) := by
    have hx := h x
    have hy := h y
    rcases same with he | hf
    · rw [he] at hx ⊢
      rw [and_self, or_and_left]
      exact ⟨hx, hy⟩
    · rw [hf] at hx ⊢
      rw [and_self, and_or_right]
      exact ⟨hx, hy⟩
  exact both.imp (fun p => mix_eq c p.1 p.2 t) (fun p => mix_eq c p.1 p.2 t)

lemma orient (c : Cuts G) (e : E) :
    ∃ x y, Along G e x y ∧ c.bit e x = 0 ∧ c.bit e y = 1 := by
  have hn := (c.diff e e).mpr rfl
  rcases c.binary e (G.src e) with h | h
  · exact ⟨G.src e, G.dst e, Or.inl ⟨rfl, rfl⟩, h,
      (c.binary e (G.dst e)).resolve_left (fun he => hn (h.trans he.symm))⟩
  · exact ⟨G.dst e, G.src e, Or.inr ⟨rfl, rfl⟩,
      (c.binary e (G.dst e)).resolve_right (fun he => hn (h.trans he.symm)), h⟩

lemma compact_body [CompactSpace V] (c : Cuts G)
    (h : IsClosed {p : V × V | Step G p.1 p.2}) :
    IsCompact (body G c.bit) := by
  let m : (V × V) × ℝ → E → ℝ := fun p => mix c.bit p.1.1 p.1.2 p.2
  have cm : Continuous m := by
    apply continuous_pi
    intro e
    exact ((continuous_const.sub continuous_snd).mul
      ((c.cont e).comp continuous_fst.fst)).add
      (continuous_snd.mul ((c.cont e).comp continuous_fst.snd))
  have heq : body G c.bit =
      m '' ({p : V × V | Step G p.1 p.2} ×ˢ Set.Icc (0 : ℝ) 1) := by
    ext z
    constructor
    · rintro ⟨x, y, hs, t, ht, rfl⟩
      exact ⟨((x, y), t), ⟨hs, ht⟩, rfl⟩
    · rintro ⟨⟨⟨x, y⟩, t⟩, ⟨hs, ht⟩, rfl⟩
      exact ⟨x, y, hs, t, ht, rfl⟩
  rw [heq]
  exact (h.isCompact.prod isCompact_Icc).image cm

end PV

/-- A pair is a step exactly when it lies along each edge whose bit changes.
This expresses the step relation as an intersection of closed sets. -/
theorem closed_steps (c : Cuts G) :
    IsClosed {p : V × V | Step G p.1 p.2} := by
  have : T1Space V := t1Space_of_injective_of_continuous
    (f := fun x e => c.bit e x) (fun x y h => c.sep x y (congrFun h))
    (continuous_pi c.cont)
  have heq : {p : V × V | Step G p.1 p.2} =
      ⋂ e, {p : V × V | c.bit e p.1 = c.bit e p.2 ∨ Along G e p.1 p.2} := by
    ext p
    rw [Set.mem_iInter]
    constructor
    · exact fun hp e => PV.eq_or_along c hp e
    · intro hp
      by_cases h : ∀ e, c.bit e p.1 = c.bit e p.2
      · exact Or.inl (c.sep _ _ h)
      obtain ⟨e, he⟩ := not_forall.mp h
      exact Or.inr ⟨e, (hp e).resolve_left he⟩
  rw [heq]
  apply isClosed_iInter
  intro e
  have hs : IsClosed ({G.src e} : Set V) := isClosed_singleton
  have hd : IsClosed ({G.dst e} : Set V) := isClosed_singleton
  have hc : IsClosed {p : V × V | c.bit e p.1 = c.bit e p.2} :=
    isClosed_eq ((c.cont e).comp continuous_fst) ((c.cont e).comp continuous_snd)
  exact hc.union ((hs.prod hd).union (hd.prod hs))

theorem segment_fan [CompactSpace V] (c : Cuts G)
    (h : IsClosed {p : V × V | Step G p.1 p.2}) :
    Fan (body G c.bit) := by
  refine ⟨PV.compact_body c h, ?_, ?_, ?_, ?_⟩
  · rintro ⟨z, x, y, _, t, ht, rfl⟩ e
    change mix c.bit x y t e ∈ Set.Icc (0 : ℝ) 1
    rcases c.binary e x with hx | hx <;> rcases c.binary e y with hy | hy <;>
      simp only [mix, hx, hy, mul_zero, mul_one, add_zero, zero_add, sub_add_cancel]
    · exact ⟨le_rfl, zero_le_one⟩
    · exact ht
    · exact ⟨sub_nonneg.mpr ht.2, sub_le_self _ ht.1⟩
    · exact ⟨zero_le_one, le_rfl⟩
  · obtain ⟨r, hr⟩ := c.root
    refine ⟨r, r, Or.inl rfl, 0, ⟨le_rfl, zero_le_one⟩, ?_⟩
    funext e
    exact (PV.mix_eq c (hr e) (hr e) 0).symm
  · intro e f hef
    rcases c.pairwise e f hef with ef | fe | disj
    · exact Or.inl (PV.clause c hef ef)
    · exact Or.inr (Or.inl (PV.clause c hef.symm fe))
    · exact Or.inr (Or.inr (PV.clause c hef disj))
  · intro e
    obtain ⟨x, y, hxy, hx, hy⟩ := PV.orient c e
    have mem (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : mix c.bit x y t ∈ body G c.bit :=
      ⟨x, y, Or.inr ⟨e, hxy⟩, t, ht, rfl⟩
    have val (t : ℝ) : mix c.bit x y t e = t := by simp [mix, hx, hy]
    refine ⟨⟨_, mem 1 ⟨zero_le_one, le_rfl⟩⟩, val 1, ?_⟩
    intro t ht
    refine ⟨⟨_, mem t ht⟩, val t, ?_⟩
    intro f hf
    have same := PV.mix_eq c (PV.fixed_bit c hf hxy) (y := y) rfl
    exact (same t).trans (same 1).symm

end Segments
end OMA.DiskLean

end

section
namespace OMA.DiskLean

variable {V E : Type} [TopologicalSpace V] {G : Ends V E}

namespace PW

omit [TopologicalSpace V] in
lemma step_map {f : V → V} (sf : SimpMap G G f) {x y : V} (h : Step G x y) :
    Step G (f x) (f y) := by
  rcases h with rfl | ⟨e, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · exact Or.inl rfl
  · exact sf e
  · rcases sf e with he | ⟨d, hd | hd⟩
    · exact Or.inl he.symm
    · exact Or.inr ⟨d, Or.inr hd.symm⟩
    · exact Or.inr ⟨d, Or.inl hd.symm⟩

variable (c : Cuts G) {x y u v : V} {s t : ℝ}

lemma mix_zero (x y : V) : mix c.bit x y 0 = fun e => c.bit e x := by
  funext e
  simp [mix]

lemma mix_one (x y : V) : mix c.bit x y 1 = fun e => c.bit e y := by
  funext e
  simp [mix]

lemma mix_self (x : V) (t : ℝ) : mix c.bit x x t = fun e => c.bit e x := by
  funext e
  rw [mix, ← add_mul, sub_add_cancel, one_mul]

lemma mix_swap (x y : V) (t : ℝ) : mix c.bit x y (1 - t) = mix c.bit y x t := by
  funext e
  rw [mix, mix, sub_sub_cancel, add_comm]

/-- A binary value determines each endpoint bit with nonzero coefficient. -/
lemma flat {e : E} (h : mix c.bit x y t e = c.bit e u) :
    (t ≠ 1 → c.bit e x = c.bit e u) ∧ (t ≠ 0 → c.bit e y = c.bit e u) := by
  rcases c.binary e x with hx | hx <;> rcases c.binary e y with hy | hy <;>
    rcases c.binary e u with hu | hu <;>
    simp [mix, hx, hy, hu, sub_eq_zero, sub_eq_self] at h ⊢ <;>
    first | exact h | exact h.symm

lemma vertex (h : mix c.bit x y t = fun e => c.bit e u) :
    (t ≠ 1 → x = u) ∧ (t ≠ 0 → y = u) :=
  ⟨fun ht => c.sep _ _ fun e => (flat c (congrFun h e)).1 ht,
   fun ht => c.sep _ _ fun e => (flat c (congrFun h e)).2 ht⟩

lemma vertex_map (f : V → V) (h : mix c.bit x y t = fun e => c.bit e u) :
    mix c.bit (f x) (f y) t = fun e => c.bit e (f u) := by
  obtain ⟨hx, hy⟩ := vertex c h
  by_cases h₀ : t = 0
  · rw [h₀, mix_zero, hx (h₀.trans_ne zero_ne_one)]
  by_cases h₁ : t = 1
  · rw [h₁, mix_one, hy h₀]
  rw [hx h₁, hy h₀, mix_self]

lemma along {e : E} (h : Step G x y) (hd : c.bit e x ≠ c.bit e y) :
    Along G e x y := by
  rcases h with rfl | ⟨d, hd'⟩
  · exact (hd rfl).elim
  have he : e = d := by
    apply (c.diff e d).mp
    rcases hd' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hd
    · exact hd.symm
  exact he.symm ▸ hd'

/-- Two interior presentations agree up to reversal. A stationary step
allows any parameter. -/
lemma interior (hxy : Step G x y) (huv : Step G u v)
    (ht₀ : t ≠ 0) (ht₁ : t ≠ 1) (hs₀ : s ≠ 0) (hs₁ : s ≠ 1)
    (h : mix c.bit x y t = mix c.bit u v s) :
    (x = u ∧ y = v ∧ (x = y ∨ t = s)) ∨ (x = v ∧ y = u ∧ t = 1 - s) := by
  by_cases hsame : x = y
  · subst y
    obtain ⟨hu, hv⟩ := vertex c (h.symm.trans (mix_self c x t))
    exact Or.inl ⟨(hu hs₁).symm, (hv hs₀).symm, Or.inl rfl⟩
  obtain ⟨e, hd⟩ : ∃ e, c.bit e x ≠ c.bit e y := by
    by_contra! he
    exact hsame (c.sep x y he)
  have hd' : c.bit e u ≠ c.bit e v := by
    intro he
    have hh : mix c.bit x y t e = c.bit e v := by
      rw [h, mix, he, ← add_mul, sub_add_cancel, one_mul]
    obtain ⟨hx, hy⟩ := flat c hh
    exact hd ((hx ht₁).trans (hy ht₀).symm)
  have hor : (x = u ∧ y = v) ∨ (x = v ∧ y = u) := by
    rcases along c hxy hd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases along c huv hd' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      first | exact Or.inl ⟨rfl, rfl⟩ | exact Or.inr ⟨rfl, rfl⟩
  have param {r : ℝ} (hr : mix c.bit x y t = mix c.bit x y r) : t = r := by
    have he := congrFun hr e
    rcases c.binary e x with hx | hx <;> rcases c.binary e y with hy | hy <;>
      simp [mix, hx, hy, sub_right_inj] at hd he <;> exact he
  rcases hor with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Or.inl ⟨rfl, rfl, Or.inr (param h)⟩
  · exact Or.inr ⟨rfl, rfl, param (h.trans (mix_swap c _ _ s).symm)⟩

lemma respects (f : V → V) (hxy : Step G x y) (huv : Step G u v)
    (h : mix c.bit x y t = mix c.bit u v s) :
    mix c.bit (f x) (f y) t = mix c.bit (f u) (f v) s := by
  by_cases ht₀ : t = 0
  · subst t
    rw [mix_zero] at h ⊢
    exact (vertex_map c f h.symm).symm
  by_cases ht₁ : t = 1
  · subst t
    rw [mix_one] at h ⊢
    exact (vertex_map c f h.symm).symm
  by_cases hs₀ : s = 0
  · subst s
    rw [mix_zero] at h ⊢
    exact vertex_map c f h
  by_cases hs₁ : s = 1
  · subst s
    rw [mix_one] at h ⊢
    exact vertex_map c f h
  rcases interior c hxy huv ht₀ ht₁ hs₀ hs₁ h with
    ⟨rfl, rfl, hsame | rfl⟩ | ⟨rfl, rfl, ht⟩
  · rw [hsame, mix_self, mix_self]
  · rfl
  · rw [ht, mix_swap]

abbrev Params (G : Ends V E) :=
  {p : V × V // Step G p.1 p.2} × Set.Icc (0 : ℝ) 1

noncomputable def project (f : V → V) (sf : SimpMap G G f) (p : Params G) :
    body G c.bit :=
  ⟨mix c.bit (f p.1.val.1) (f p.1.val.2) p.2.val,
    _, _, step_map sf p.1.property, _, p.2.property, rfl⟩

lemma continuous_project (f : V → V) (cf : Continuous f) (sf : SimpMap G G f) :
    Continuous (project c f sf) := by
  have hp : Continuous (fun p : Params G => p.1.val) := continuous_fst.subtype_val
  have ht : Continuous (fun p : Params G => p.2.val) := continuous_snd.subtype_val
  apply continuous_induced_rng.2
  apply continuous_pi
  intro e
  exact ((continuous_const.sub ht).mul ((c.cont e).comp (cf.comp hp.fst))).add
    (ht.mul ((c.cont e).comp (cf.comp hp.snd)))

end PW

theorem interpolate [CompactSpace V] (c : Cuts G)
    (h : IsClosed {p : V × V | Step G p.1 p.2})
    (f : V → V) (cf : Continuous f) (sf : SimpMap G G f) :
    ∃ a : body G c.bit → body G c.bit, Continuous a ∧ Acts G c.bit f a := by
  have : CompactSpace {p : V × V // Step G p.1 p.2} :=
    isCompact_iff_compactSpace.mp h.isCompact
  have sid : SimpMap G G id := fun e => Or.inr ⟨e, Or.inl ⟨rfl, rfl⟩⟩
  let q := PW.project c id sid
  have surj : Function.Surjective q := by
    intro z
    obtain ⟨x, y, hxy, t, ht, hz⟩ := z.property
    exact ⟨⟨⟨(x,y), hxy⟩, ⟨t, ht⟩⟩, Subtype.ext hz.symm⟩
  have hq := Topology.IsQuotientMap.of_surjective_continuous surj
    (PW.continuous_project c id continuous_id sid)
  obtain ⟨r, hr⟩ := surj.hasRightInverse
  let a := PW.project c f sf ∘ r
  have ha : Acts G c.bit f a := by
    intro z x y hxy t ht hz
    exact PW.respects c f (r z).1.property hxy ((congrArg Subtype.val (hr z)).trans hz)
  refine ⟨a, ?_, ha⟩
  have heq : a ∘ q = PW.project c f sf := by
    funext p
    exact Subtype.ext (ha (q p) _ _ p.1.property _ p.2.property rfl)
  rw [hq.continuous_iff, heq]
  exact PW.continuous_project c f cf sf

end OMA.DiskLean

end

section
namespace OMA.DiskLean

variable {V E : Type} [TopologicalSpace V] {G : Ends V E}

namespace PW

omit [TopologicalSpace V] in
/-- A simultaneous reversal of the two endpoint images violates Apart
in either direction of traversal. -/
lemma no_reverse {f g : V → V} (sep : Apart G f g) {x y : V}
    (hxy : Step G x y) (hx : f x = g y) (hy : f y = g x) : False := by
  rcases hxy with rfl | ⟨e, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · exact sep.1 _ hx
  · exact sep.2 e ⟨hx, hy.symm⟩
  · exact sep.2 e ⟨hy, hx.symm⟩

lemma mix_apart (c : Cuts G) {f g : V → V} (sf : SimpMap G G f) (sg : SimpMap G G g)
    (sep : Apart G f g) {x y : V} (hxy : Step G x y) (t : ℝ) :
    mix c.bit (f x) (f y) t ≠ mix c.bit (g x) (g y) t := by
  intro h
  by_cases ht₀ : t = 0
  · simp only [ht₀, mix_zero] at h
    exact sep.1 x (c.sep _ _ (congrFun h))
  by_cases ht₁ : t = 1
  · simp only [ht₁, mix_one] at h
    exact sep.1 y (c.sep _ _ (congrFun h))
  rcases interior c (step_map sf hxy) (step_map sg hxy) ht₀ ht₁ ht₀ ht₁ h with
    ⟨hx, _, _⟩ | ⟨hx, hy, _⟩
  · exact sep.1 x hx
  · exact no_reverse sep hxy hx hy

end PW

theorem interpolated_pair (c : Cuts G) (f g : V → V)
    (sf : SimpMap G G f) (sg : SimpMap G G g)
    (sq : ∀ x, f (g x) = g (f x)) (sep : Apart G f g)
    (a b : body G c.bit → body G c.bit) (ca : Continuous a) (cb : Continuous b)
    (ha : Acts G c.bit f a) (hb : Acts G c.bit g b) :
    Nonempty (PairMaps (body G c.bit)) := by
  refine ⟨⟨a, b, ca, cb, ?_, ?_⟩⟩
  · intro z
    obtain ⟨x, y, hxy, t, ht, hz⟩ := z.property
    apply Subtype.ext
    rw [ha (b z) _ _ (PW.step_map sg hxy) t ht (hb z x y hxy t ht hz),
        hb (a z) _ _ (PW.step_map sf hxy) t ht (ha z x y hxy t ht hz),
        sq x, sq y]
  · intro z heq
    obtain ⟨x, y, hxy, t, ht, hz⟩ := z.property
    have he := congrArg Subtype.val heq
    rw [ha z x y hxy t ht hz, hb z x y hxy t ht hz] at he
    exact PW.mix_apart c sf sg sep hxy t he

end OMA.DiskLean

end

section
namespace OMA.DiskLean

variable {E : Type} {X : Set (E → ℝ)}

private theorem px_score_mono (s : Score E) {x y : E → ℝ} (hx : InCube x) (hy : InCube y)
    (hxy : ∀ e, x e ≤ y e) : s.val x ≤ s.val y := by
  by_cases h : ∃ e, x e < y e
  · exact (s.strict x y hx hy hxy h).le
  · have he : x = y := funext fun e =>
      le_antisymm (hxy e) (le_of_not_gt fun ht => h ⟨e, ht⟩)
    exact le_of_eq (congrArg s.val he)

private theorem px_min_cube (h : Fan X) (x y : X) :
    InCube (fun e => min (x.val e) (y.val e)) := by
  intro e
  exact ⟨le_min (h.unit x e).1 (h.unit y e).1, (min_le_left _ _).trans (h.unit x e).2⟩

/-- A higher score for the common part requires a coordinate where both
entries exceed the discarded entry. -/
private theorem px_witness (h : Fan X) (s : Score E) (x y z : X)
    (hlt : common s x z < common s x y) :
    ∃ e, z.val e < x.val e ∧ z.val e < y.val e := by
  by_contra hn
  refine hlt.not_ge (px_score_mono s (px_min_cube h x y) (px_min_cube h x z) ?_)
  intro e
  exact le_min (min_le_left _ _) (le_of_not_gt fun ht => hn ⟨e, lt_min_iff.mp ht⟩)

theorem common_kernel (h : Fan X) (s : Score E) :
    Kernel X (common s (X := X)) := by
  have sym (x y : X) : common s x y = common s y x :=
    congrArg s.val (funext fun _ => min_comm _ _)
  have diag (x : X) : common s x x = s.val x.val := by simp only [common, min_self]
  have below (x y : X) (he : common s x x = common s x y) (e : E) : x.val e ≤ y.val e := by
    rw [diag] at he
    refine le_of_not_gt fun ht => ?_
    have he' := (min_le_right (x.val e) (y.val e)).trans_lt ht
    exact (s.strict _ _ (px_min_cube h x y) (h.unit x)
      (fun _ => min_le_left _ _) ⟨e, he'⟩).ne he.symm
  refine ⟨?_, sym, fun x y => s.unit _ (px_min_cube h x y), ?_, ?_, ?_⟩
  · have hc : Continuous (fun z : X × X => fun e => min (z.1.val e) (z.2.val e)) := by
      apply continuous_pi
      intro e
      exact ((continuous_apply e).comp (continuous_subtype_val.comp continuous_fst)).min
        ((continuous_apply e).comp (continuous_subtype_val.comp continuous_snd))
    exact s.cont.comp_continuous hc (fun z => px_min_cube h z.1 z.2)
  · intro x y
    rw [diag]
    exact px_score_mono s (px_min_cube h x y) (h.unit x) (fun _ => min_le_left _ _)
  · intro x y hx hy
    exact Subtype.ext (funext fun e =>
      le_antisymm (below x y hx e) (below y x (hy.trans (sym x y)) e))
  · intro x y z
    by_contra hn
    obtain ⟨hxy, hyz⟩ := lt_min_iff.mp (lt_of_not_ge hn)
    rw [sym x z, sym y z] at hyz
    obtain ⟨e, ex, ey⟩ := px_witness h s x y z hxy
    obtain ⟨f, fz, fy⟩ := px_witness h s z y x hyz
    have hef : e ≠ f := by
      intro he
      subst f
      exact ex.asymm fz
    rcases h.pairwise e f hef with hr | hr | hr
    · have hxe : 0 < coord X e x := lt_of_le_of_lt (h.unit z e).1 ex
      have hxf : coord X f x < 1 := fz.trans_le (h.unit z f).2
      exact hxf.ne (Or.resolve_left (hr x) hxe.ne')
    · have hzf : 0 < coord X f z := lt_of_le_of_lt (h.unit x f).1 fz
      have hze : coord X e z < 1 := ex.trans_le (h.unit x e).2
      exact hze.ne (Or.resolve_left (hr z) hzf.ne')
    · have hye : 0 < coord X e y := lt_of_le_of_lt (h.unit z e).1 ey
      have hyf : 0 < coord X f y := lt_of_le_of_lt (h.unit x f).1 fy
      exact hyf.ne' ((hr y).resolve_left hye.ne')

end OMA.DiskLean

end

section
namespace OMA.DiskLean

/-- Weight the coordinates by positive terms of a geometric series.
On the cube the same weights bound the terms uniformly. -/
theorem score_exists (E : Type) (hc : Countable E) : Nonempty (Score E) := by
  let _ : Encodable E := @Encodable.ofCountable E hc
  obtain ⟨w, hp, c, hw, hc1⟩ := posSumOfEncodable zero_lt_one E
  let t (e : E) (x : E → ℝ) := w e * x e
  have hn (x : E → ℝ) (hx : InCube x) (e : E) : 0 ≤ t e x :=
    mul_nonneg (hp e).le (hx e).1
  have hb (x : E → ℝ) (hx : InCube x) (e : E) : t e x ≤ w e :=
    mul_le_of_le_one_right (hp e).le (hx e).2
  have hs (x : E → ℝ) (hx : InCube x) : Summable (fun e => t e x) :=
    .of_nonneg_of_le (hn x hx) (hb x hx) hw.summable
  refine ⟨⟨fun x => ∑' e, t e x, ?_, ?_, ?_⟩⟩
  · refine continuousOn_tsum (f := t) (fun e => ?_) hw.summable (fun e x hx => ?_)
    · exact (continuous_const.mul (continuous_apply e)).continuousOn
    · rw [Real.norm_eq_abs, abs_of_nonneg (hn x hx e)]
      exact hb x hx e
  · intro x hx
    exact ⟨tsum_nonneg (hn x hx), (hasSum_le (hb x hx) (hs x hx).hasSum hw).trans hc1⟩
  · rintro x y hx hy hxy ⟨e, he⟩
    exact Summable.tsum_lt_tsum (i := e)
      (fun i => mul_le_mul_of_nonneg_left (hxy i) (hp i).le)
      (mul_lt_mul_of_pos_left he (hp e)) (hs x hx) (hs y hy)

end OMA.DiskLean

end

section
namespace DD.A

/-- Midpoints exist. -/
def Mid (L : Type) [MetricSpace L] : Prop :=
  ∀ x y : L, ∃ m, dist x m = dist x y / 2 ∧ dist m y = dist x y / 2

/-- The four point inequality of trees. -/
def Four (L : Type) [MetricSpace L] : Prop :=
  ∀ x y u v : L, dist x y + dist u v ≤ max (dist x u + dist y v) (dist x v + dist y u)

end DD.A

end

section
noncomputable section
namespace OMA.DiskLean.Kernel

variable {Y : Type} [TopologicalSpace Y] {p : Y → Y → ℝ}

/-- A copy of Y with the metric determined by its common heights. -/
def Space (_k : Kernel Y p) : Type := Y

variable (k : Kernel Y p)

def toSpace : Y ≃ k.Space := Equiv.refl Y

instance [Nonempty Y] : Nonempty k.Space := Nonempty.map k.toSpace inferInstance

instance : MetricSpace k.Space where
  dist x y := p x x + p y y - 2 * p x y
  dist_self x := by rw [two_mul, sub_self]
  dist_comm x y := by rw [add_comm, k.symm x y]
  dist_triangle x y z := by
    rcases min_le_iff.mp (k.fork x y z) with h | h
    · linarith only [h, k.le y z]
    · linarith only [h, k.le y x, k.symm x y]
  eq_of_dist_eq_zero {x y} h := by
    apply k.eq x y
    · linarith only [h, k.le x y, k.le y x, k.symm x y]
    · linarith only [h, k.le x y, k.le y x, k.symm x y]

theorem dist_space (x y : k.Space) :
    dist x y = p x x + p y y - 2 * p x y := rfl

theorem dist_toSpace (x y : Y) :
    dist (k.toSpace x) (k.toSpace y) = p x x + p y y - 2 * p x y := rfl

theorem continuous_toSpace : Continuous k.toSpace := by
  apply continuous_iff_continuous_dist.mpr
  have hd : Continuous (fun x : Y => p x x) :=
    k.cont.comp (continuous_id.prodMk continuous_id)
  exact ((hd.comp continuous_fst).add (hd.comp continuous_snd)).sub
    (continuous_const.mul k.cont)

instance [CompactSpace Y] : CompactSpace k.Space :=
  k.toSpace.surjective.compactSpace k.continuous_toSpace

def homeo [CompactSpace Y] : Y ≃ₜ k.Space :=
  k.continuous_toSpace.homeoOfEquivCompactToT2

/-- In the matrix with rows (a,b) and (c,d), the entries adjacent to a
largest entry are a row minimum and a column minimum. -/
private theorem cross_sum {a b c d r s : ℝ}
    (hac : min a c ≤ r) (hbd : min b d ≤ r)
    (hab : min a b ≤ s) (hcd : min c d ≤ s) :
    a + d ≤ r + s ∨ b + c ≤ r + s := by
  rcases le_total (max a d) (max b c) with h | h
  · left
    rcases le_max_iff.mp h with hb | hc
    · obtain ⟨ha, hd⟩ := max_le_iff.mp hb
      rw [min_eq_left ha] at hab
      rw [min_eq_right hd] at hbd
      rw [add_comm a]
      exact add_le_add hbd hab
    · obtain ⟨ha, hd⟩ := max_le_iff.mp hc
      rw [min_eq_left ha] at hac
      rw [min_eq_right hd] at hcd
      exact add_le_add hac hcd
  · right
    rcases le_max_iff.mp h with ha | hd
    · obtain ⟨hb, hc⟩ := max_le_iff.mp ha
      rw [min_eq_right hc] at hac
      rw [min_eq_right hb] at hab
      rw [add_comm b]
      exact add_le_add hac hab
    · obtain ⟨hb, hc⟩ := max_le_iff.mp hd
      rw [min_eq_left hb] at hbd
      rw [min_eq_left hc] at hcd
      exact add_le_add hbd hcd

theorem four : DD.A.Four k.Space := by
  intro x y u v
  have hac := k.fork x u y
  have hbd := k.fork x v y
  have hab := k.fork u x v
  have hcd := k.fork u y v
  rw [k.symm u y] at hac
  rw [k.symm v y] at hbd
  rw [k.symm u x] at hab
  rw [k.symm u y] at hcd
  simp only [k.dist_space, le_max_iff]
  rcases cross_sum hac hbd hab hcd with h | h
  · left
    linarith only [h]
  · right
    linarith only [h]

end OMA.DiskLean.Kernel
end

end

section
namespace DD.A.PP

variable {L : Type} [MetricSpace L]

/-- Length common to the two paths from the root. -/
noncomputable def meetLen (o x y : L) : ℝ :=
  (dist o x + dist o y - dist x y) / 2

def Rooted (o : L) : Prop :=
  ∀ x y z, min (meetLen o x y) (meetLen o y z) ≤ meetLen o x z

lemma meet_comm (o x y : L) : meetLen o x y = meetLen o y x := by
  unfold meetLen
  rw [add_comm, dist_comm x y]

lemma meet_nonneg (o x y : L) : 0 ≤ meetLen o x y := by
  unfold meetLen
  linarith only [dist_triangle_left x y o]

lemma meet_le (o x y : L) : meetLen o x y ≤ dist o x := by
  unfold meetLen
  linarith only [dist_triangle o x y]

lemma height_sub_meet (o x y : L) : dist o x - meetLen o x y ≤ dist x y := by
  unfold meetLen
  linarith only [dist_triangle_right o x y]

variable {o x y z : L}

lemma meet_eq (hr : Rooted o) (h : meetLen o x y < meetLen o x z) :
    meetLen o z y = meetLen o x y := by
  apply le_antisymm
  · exact (min_le_iff.mp (hr x z y)).resolve_left h.not_ge
  · apply le_trans _ (hr z x y)
    rw [meet_comm o z x]
    exact le_min h.le le_rfl

/-- Replacing x by z closer along its own branch cannot change a comparison
with y. At each test point the coordinates either agree or both exceed y's. -/
lemma meet_compare (hr : Rooted o) (h : meetLen o x y < meetLen o x z) (t : L) :
    meetLen o x t = meetLen o z t ∨
      (meetLen o y t < meetLen o x t ∧ meetLen o y t < meetLen o z t) := by
  rcases lt_or_ge (meetLen o x t) (meetLen o x z) with ht | ht
  · exact Or.inl (meet_eq hr ht).symm
  · right
    have hxt := h.trans_le ht
    rw [meet_comm o y t, meet_eq hr hxt]
    refine ⟨hxt, lt_of_lt_of_le ?_ (hr z x t)⟩
    rw [meet_comm o z x]
    exact lt_min h hxt

noncomputable def key (o : L) (u : ℕ → L) (x : L) : Lex (ℕ → ℝ) :=
  toLex (fun j => meetLen o x (u j))

lemma key_lt (o : L) (u : ℕ → L) (x y : L) :
    key o u x < key o u y ↔
      ∃ i, (∀ j < i, meetLen o x (u j) = meetLen o y (u j)) ∧
        meetLen o x (u i) < meetLen o y (u i) := Iff.rfl

variable {u : ℕ → L}

lemma key_move (hr : Rooted o) (u : ℕ → L) (h : meetLen o x y < meetLen o x z) :
    (key o u x < key o u y → key o u z < key o u y) ∧
    (key o u y < key o u x → key o u y < key o u z) := by
  simp only [key_lt]
  constructor
  · rintro ⟨i, he, hi⟩
    refine ⟨i, fun j hj => ?_, ?_⟩
    · rcases meet_compare hr h (u j) with e | e
      · exact e.symm.trans (he j hj)
      · exact (e.1.ne (he j hj).symm).elim
    · rcases meet_compare hr h (u i) with e | e
      · exact e ▸ hi
      · exact (hi.asymm e.1).elim
  · rintro ⟨i, he, hi⟩
    refine ⟨i, fun j hj => ?_, ?_⟩
    · rcases meet_compare hr h (u j) with e | e
      · exact (he j hj).trans e
      · exact (e.1.ne (he j hj)).elim
    · rcases meet_compare hr h (u i) with e | e
      · exact e ▸ hi
      · exact e.2

/-- A dense test point in the branch of x strictly above the split. -/
lemma test_exists (hd : DenseRange u) (hxy : x ≠ y) (hh : dist o x = dist o y) :
    ∃ i, meetLen o x y < meetLen o x (u i) := by
  have hs : meetLen o x y < dist o x := by
    unfold meetLen
    linarith only [dist_pos.mpr hxy, hh]
  obtain ⟨i, hi⟩ := hd.exists_dist_lt x (sub_pos.mpr hs)
  exact ⟨i, by linarith only [hi, height_sub_meet o x (u i)]⟩

lemma key_ne (hr : Rooted o) (hd : DenseRange u) (hxy : x ≠ y)
    (hh : dist o x = dist o y) : key o u x ≠ key o u y := by
  obtain ⟨i, hi⟩ := test_exists hd hxy hh
  intro hk
  have he : meetLen o x (u i) = meetLen o y (u i) :=
    congrArg (fun k : Lex (ℕ → ℝ) => ofLex k i) hk
  rw [meet_comm o y, meet_eq hr hi] at he
  exact hi.ne he.symm

open scoped Classical in
/-- The scalar contributed by the test point t. -/
noncomputable def offset (o : L) (u : ℕ → L) (t x : L) : ℝ :=
  if key o u t < key o u x then dist o x - meetLen o x t else 0

lemma offset_nonneg (o : L) (u : ℕ → L) (t x : L) : 0 ≤ offset o u t x := by
  unfold offset
  split
  · exact sub_nonneg.mpr (meet_le o x t)
  · exact le_rfl

lemma offset_le (o : L) (u : ℕ → L) (t x : L) :
    offset o u t x ≤ dist o x - meetLen o x t := by
  unfold offset
  split
  · exact le_rfl
  · exact sub_nonneg.mpr (meet_le o x t)

lemma offset_mono (hr : Rooted o) (hh : dist o x = dist o y)
    (hk : key o u x < key o u y) (t : L) : offset o u t x ≤ offset o u t y := by
  by_cases ht : key o u t < key o u x
  · have hy : meetLen o y t ≤ meetLen o y x :=
      le_of_not_gt fun h => ht.asymm ((key_move hr u h).2 hk)
    have hp : meetLen o y t ≤ meetLen o x t := by
      rw [meet_comm o y x] at hy
      exact (le_min hy le_rfl).trans (hr x y t)
    have hty : key o u t < key o u y := ht.trans hk
    apply (offset_le o u t x).trans
    rw [offset, if_pos hty, hh]
    exact sub_le_sub_left hp _
  · rw [offset, if_neg ht]
    exact offset_nonneg o u t y

lemma offset_strict (hr : Rooted o) (hh : dist o x = dist o y)
    (hk : key o u x < key o u y) (ht : meetLen o x y < meetLen o x z) :
    offset o u z x < offset o u z y := by
  apply lt_of_le_of_lt (offset_le o u z x)
  rw [offset, if_pos ((key_move hr u ht).1 hk), meet_comm o y z, meet_eq hr ht, hh]
  exact sub_lt_sub_left ht _

lemma offset_sub_le (hr : Rooted o) (u : ℕ → L) (t x z : L) :
    offset o u t x - offset o u t z ≤ dist x z := by
  by_cases h : meetLen o x t < meetLen o x z
  · by_cases hk : key o u t < key o u x
    · unfold offset
      rw [if_pos hk, if_pos ((key_move hr u h).2 hk)]
      unfold meetLen
      linarith only [dist_triangle_right o x z, dist_triangle x z t]
    · rw [offset, if_neg hk]
      exact (sub_nonpos.mpr (offset_nonneg o u t z)).trans dist_nonneg
  · have hle := sub_le_sub_left (le_of_not_gt h) (dist o x)
    exact (sub_le_self _ (offset_nonneg o u t z)).trans
      ((offset_le o u t x).trans (hle.trans (height_sub_meet o x z)))

lemma continuous_offset (hr : Rooted o) (u : ℕ → L) (t : L) :
    Continuous (offset o u t) := by
  refine Metric.continuous_iff.mpr fun z ε hε => ⟨ε, hε, fun x hx => ?_⟩
  rw [Real.dist_eq]
  apply lt_of_le_of_lt _ hx
  rw [abs_le]
  have hz := offset_sub_le hr u t z x
  rw [dist_comm z x] at hz
  exact ⟨by linarith only [hz], offset_sub_le hr u t x z⟩

end DD.A.PP

end

section
namespace DD.A.PP

variable {L : Type} [MetricSpace L]

/-- The weights sum to one, so the second coordinate is bounded by the height. -/
noncomputable def term (o : L) (u : ℕ → L) (n : ℕ) (x : L) : ℝ :=
  offset o u (u n) x / 2 / 2 ^ n

noncomputable def ordinate (o : L) (u : ℕ → L) (x : L) : ℝ :=
  ∑' n, term o u n x

lemma term_nonneg (o : L) (u : ℕ → L) (n : ℕ) (x : L) :
    0 ≤ term o u n x :=
  div_nonneg (div_nonneg (offset_nonneg o u (u n) x) zero_le_two)
    (pow_nonneg zero_le_two n)

variable {o x y : L} {u : ℕ → L} {M : ℝ}

lemma term_le (u : ℕ → L) (h : dist o x ≤ M) (n : ℕ) :
    term o u n x ≤ M / 2 / 2 ^ n := by
  have hoff := (offset_le o u (u n) x).trans
    ((sub_le_self _ (meet_nonneg o x (u n))).trans h)
  exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hoff zero_le_two)
    (pow_nonneg zero_le_two n)

lemma term_summable (o : L) (u : ℕ → L) (x : L) : Summable (fun n => term o u n x) :=
  .of_nonneg_of_le (fun n => term_nonneg o u n x) (term_le u le_rfl)
    (summable_geometric_two' (dist o x))

lemma ordinate_nonneg (o : L) (u : ℕ → L) (x : L) : 0 ≤ ordinate o u x :=
  tsum_nonneg (fun n => term_nonneg o u n x)

lemma ordinate_le (o : L) (u : ℕ → L) (x : L) : ordinate o u x ≤ dist o x :=
  hasSum_le (term_le u le_rfl) (term_summable o u x).hasSum
    (hasSum_geometric_two' (dist o x))

lemma continuous_ordinate (hr : Rooted o) (u : ℕ → L) (hb : ∀ x, dist o x ≤ M) :
    Continuous (ordinate o u) := by
  refine continuous_tsum (f := term o u) (fun n => ?_)
    (summable_geometric_two' M) (fun n x => ?_)
  · exact ((continuous_offset hr u (u n)).div_const 2).div_const (2 ^ n)
  · rw [Real.norm_eq_abs, abs_of_nonneg (term_nonneg o u n x)]
    exact term_le u (hb x) n

lemma ordinate_lt (hr : Rooted o) (hd : DenseRange u) (hh : dist o x = dist o y)
    (hk : key o u x < key o u y) : ordinate o u x < ordinate o u y := by
  have hne : x ≠ y := fun he => hk.ne (congrArg (key o u) he)
  obtain ⟨i, hi⟩ := test_exists hd hne hh
  refine Summable.tsum_lt_tsum_of_nonneg (i := i) (fun n => term_nonneg o u n x)
    (fun n => ?_) ?_ (term_summable o u y)
  · exact div_le_div_of_nonneg_right
      (div_le_div_of_nonneg_right (offset_mono hr hh hk (u n)) zero_le_two)
      (pow_nonneg zero_le_two n)
  · exact div_lt_div_of_pos_right
      (div_lt_div_of_pos_right (offset_strict hr hh hk hi) zero_lt_two)
      (pow_pos zero_lt_two i)

lemma eq_of_coords (hr : Rooted o) (hd : DenseRange u) (hh : dist o x = dist o y)
    (hv : ordinate o u x = ordinate o u y) : x = y := by
  by_contra hne
  rcases lt_or_gt_of_ne (key_ne hr hd hne hh) with hk | hk
  · exact (ordinate_lt hr hd hh hk).ne hv
  · exact (ordinate_lt hr hd hh.symm hk).ne hv.symm

end DD.A.PP

end

section
namespace DD.A.PP

open Metric Set TopologicalSpace

/-- Divide both coordinates by twice a positive diameter bound. -/
noncomputable def plane (M a b : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  EuclideanSpace.single 0 (a / (2 * M)) + EuclideanSpace.single 1 (b / (2 * M))

lemma plane_mem {M a b : ℝ} (hm : 0 < M) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (haM : a ≤ M) (hbM : b ≤ M) : plane M a b ∈ closedBall 0 1 := by
  have h2 := mul_pos zero_lt_two hm
  rw [mem_closedBall, dist_zero_right]
  unfold plane
  apply (norm_add_le _ _).trans
  simp only [EuclideanSpace.single, PiLp.norm_single, Real.norm_eq_abs,
    abs_of_nonneg (div_nonneg ha h2.le), abs_of_nonneg (div_nonneg hb h2.le)]
  rw [← add_div, div_le_iff₀ h2]
  linarith only [haM, hbM]

lemma plane_eq {M a b c d : ℝ} (hm : 0 < M) (h : plane M a b = plane M c d) :
    a = c ∧ b = d := by
  have hn := (mul_pos zero_lt_two hm).ne'
  constructor
  · apply (div_left_inj' hn).mp
    simpa [plane, EuclideanSpace.single] using
      congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h
  · apply (div_left_inj' hn).mp
    simpa [plane, EuclideanSpace.single] using
      congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) h

lemma continuous_plane {L : Type} [TopologicalSpace L] {f g : L → ℝ}
    (M : ℝ) (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x => plane M (f x) (g x)) := by
  have hs (i : Fin 2) : Isometry (EuclideanSpace.single i : ℝ → EuclideanSpace ℝ (Fin 2)) := by
    intro a b
    simp [EuclideanSpace.single]
  exact ((hs 0).continuous.comp (hf.div_const (2 * M))).add
    ((hs 1).continuous.comp (hg.div_const (2 * M)))

lemma embed_rooted {L : Type} [MetricSpace L] [CompactSpace L] [Nonempty L]
    {o : L} (hr : Rooted o) :
    ∃ i : L → closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1, Continuous i ∧ Function.Injective i := by
  obtain ⟨M, hM, hb⟩ := (isBounded_iff_exists_ge 1).mp
    (isCompact_univ (X := L)).isBounded
  have hm := zero_lt_one.trans_le hM
  have bound (x : L) : dist o x ≤ M := hb (mem_univ o) (mem_univ x)
  let u := denseSeq L
  have hd : DenseRange u := denseRange_denseSeq L
  have hi (x : L) : plane M (dist o x) (ordinate o u x) ∈ closedBall 0 1 :=
    plane_mem hm dist_nonneg (ordinate_nonneg o u x) (bound x)
      ((ordinate_le o u x).trans (bound x))
  refine ⟨fun x => ⟨_, hi x⟩, ?_, ?_⟩
  · have ch : Continuous (fun x => dist o x) := continuous_const.dist continuous_id'
    exact (continuous_plane M ch (continuous_ordinate hr u bound)).subtype_mk hi
  · intro x y h
    have he : plane M (dist o x) (ordinate o u x) = plane M (dist o y) (ordinate o u y) :=
      congrArg Subtype.val h
    exact eq_of_coords hr hd (plane_eq hm he).1 (plane_eq hm he).2

end DD.A.PP

end

section
namespace DD.A

open Metric

/-- The four-point inequality with one point fixed gives the minimum inequality. -/
lemma PP.rooted_of_four {L : Type} [MetricSpace L] (h4 : Four L) (o : L) : PP.Rooted o := by
  intro x y z
  unfold PP.meetLen
  rcases le_max_iff.mp (h4 o y x z) with h | h
  · exact min_le_iff.mpr (Or.inr (by linarith only [h]))
  · rw [dist_comm y x] at h
    exact min_le_iff.mpr (Or.inl (by linarith only [h]))

/-- Planar embedding of a compact four-point metric space. -/
theorem embed (L : Type) [MetricSpace L] [CompactSpace L] [Nonempty L] (h4 : Four L) :
    ∃ i : L → closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1, Continuous i ∧ Function.Injective i := by
  exact PP.embed_rooted (PP.rooted_of_four h4 (TopologicalSpace.denseSeq L 0))

end DD.A

end

section
namespace OMA.DiskLean

/-- Embed the metric copy and precompose with the continuous identity. -/
theorem kernel_embed {Y : Type} [TopologicalSpace Y] [CompactSpace Y] [Nonempty Y] {p : Y → Y → ℝ}
    (k : Kernel Y p) : ∃ i : Y → Disk, Continuous i ∧ Function.Injective i := by
  obtain ⟨i, hi, hinj⟩ := DD.A.embed k.Space k.four
  exact ⟨i ∘ k.toSpace, hi.comp k.continuous_toSpace, hinj.comp k.toSpace.injective⟩

end OMA.DiskLean

end

section
namespace OMA.DiskLean

variable {E : Type} {X : Set (E → ℝ)}

/-- Interpolate a strict coordinate. The pair conditions keep every other
coordinate between the two given points. -/
private theorem pr_between (h : Fan X) (s : Score E) {a b : X}
    (hab : a.val ≤ b.val) (hne : a ≠ b) :
    ∃ v : X, v.val ≤ b.val ∧ s.val a.val < s.val v.val ∧ s.val v.val < s.val b.val := by
  have hne' : a.val ≠ b.val := fun he => hne (Subtype.ext he)
  obtain ⟨e, he⟩ := Function.ne_iff.mp hne'
  obtain ⟨t, hat, htb⟩ := exists_between (lt_of_le_of_ne (hab e) he)
  obtain ⟨_, _, seg⟩ := h.segment e
  obtain ⟨v, hv, _⟩ :=
    seg t ⟨(h.unit a e).1.trans hat.le, htb.le.trans (h.unit b e).2⟩
  have hav : coord X e a < coord X e v := hat.trans_eq hv.symm
  have hvb : coord X e v < coord X e b := hv.trans_lt htb
  have hpos := (h.unit a e).1.trans_lt hav
  have hlt := hvb.trans_le (h.unit b e).2
  have bounds (f : E) : coord X f a ≤ coord X f v ∧ coord X f v ≤ coord X f b := by
    by_cases hef : e = f
    · subst f
      exact ⟨hav.le, hvb.le⟩
    rcases h.pairwise e f hef with r | r | r
    · rw [Or.resolve_left (r v) hpos.ne', Or.resolve_left (r b) (hpos.trans hvb).ne']
      exact ⟨(h.unit a f).2, le_rfl⟩
    · rw [Or.resolve_right (r a) (hav.trans hlt).ne, Or.resolve_right (r v) hlt.ne]
      exact ⟨le_rfl, (h.unit b f).1⟩
    · have heq := (Or.resolve_left (r v) hpos.ne').trans
        (Or.resolve_left (r b) (hpos.trans hvb).ne').symm
      rw [heq]
      exact ⟨hab f, le_rfl⟩
  have hle : v.val ≤ b.val := fun f => (bounds f).2
  exact ⟨v, hle,
    s.strict _ _ (h.unit a) (h.unit v) (fun f => (bounds f).1) ⟨e, hav⟩,
    s.strict _ _ (h.unit v) (h.unit b) hle ⟨e, hvb⟩⟩

/-- Every nonempty clopen subset contains the base point. -/
theorem fan_connected (h : Fan X) (s : Score E) : ConnectedSpace X := by
  have : CompactSpace X := isCompact_iff_compactSpace.mp h.compact
  let o : X := ⟨0, h.base⟩
  have cs : Continuous (fun x : X => s.val x.val) :=
    s.cont.comp_continuous continuous_subtype_val h.unit
  have base_mem (B : Set X) (hB : IsClopen B) (hne : B.Nonempty) : o ∈ B := by
    by_contra ho
    obtain ⟨b, hb, hmin⟩ := hB.isClosed.isCompact.exists_isMinOn hne cs.continuousOn
    have hc : IsClosed (Bᶜ ∩ {x : X | x.val ≤ b.val}) :=
      hB.compl.isClosed.inter (isClosed_le continuous_subtype_val continuous_const)
    obtain ⟨a, ha, hmax⟩ := hc.isCompact.exists_isMaxOn
      ⟨o, ho, fun e => (h.unit b e).1⟩ cs.continuousOn
    have hne' : a ≠ b := fun he => ha.1 (he.symm ▸ hb)
    obtain ⟨v, hv, hav, hvb⟩ := pr_between h s ha.2 hne'
    by_cases hmem : v ∈ B
    · exact hvb.not_ge (isMinOn_iff.mp hmin v hmem)
    · exact hav.not_ge (isMaxOn_iff.mp hmax v ⟨hmem, hv⟩)
  refine connectedSpace_iff_clopen.mpr ⟨⟨o⟩, ?_⟩
  intro B hB
  rcases B.eq_empty_or_nonempty with hb | hb
  · exact Or.inl hb
  right
  apply Set.eq_univ_of_forall
  intro x
  by_contra hx
  exact (base_mem _ hB.compl ⟨x, hx⟩) (base_mem _ hB hb)

end OMA.DiskLean

end

section
namespace DD.A

/-- On the frontier of the points nearer to a, the two distances agree.
The four point inequality on the strict side gives the reverse triangle
inequality at this frontier point. -/
theorem Four.mid {L : Type} [MetricSpace L] [ConnectedSpace L] (h4 : Four L) : Mid L := by
  intro a b
  by_cases hab : a = b
  · subst b
    exact ⟨a, by rw [dist_self, zero_div], by rw [dist_self, zero_div]⟩
  let U := {x : L | dist a x < dist b x}
  have ca : Continuous (dist a) := continuous_const.dist continuous_id
  have cb : Continuous (dist b) := continuous_const.dist continuous_id
  have hu : IsOpen U := isOpen_lt ca cb
  have ha : a ∈ U := by
    change dist a a < dist b a
    rw [dist_self]
    exact dist_pos.mpr (Ne.symm hab)
  have hb : b ∉ U := by
    change ¬ dist a b < dist b b
    rw [dist_self]
    exact dist_nonneg.not_gt
  obtain ⟨m, hm⟩ := nonempty_frontier_iff.mpr
    (show U.Nonempty ∧ U ≠ Set.univ from ⟨⟨a, ha⟩, fun h => hb (h.symm ▸ Set.mem_univ b)⟩)
  rw [hu.frontier_eq] at hm
  have he : dist a m = dist b m :=
    le_antisymm (closure_lt_subset_le ca cb hm.1) (le_of_not_gt hm.2)
  have bound (x : L) (hx : x ∈ U) : dist b x + dist a m ≤ dist b a + dist x m := by
    apply (le_max_iff.mp (h4 b x a m)).resolve_right
    apply not_le.mpr
    rw [he, dist_comm x a, add_comm (dist b m), add_lt_add_iff_right]
    exact hx
  have hd := le_on_closure bound (cb.add continuous_const).continuousOn
    (continuous_const.add (continuous_id.dist continuous_const)).continuousOn hm.1
  have hs : dist a m + dist m b = dist a b := by
    apply le_antisymm _ (dist_triangle a m b)
    rwa [dist_self, add_zero, dist_comm b a, dist_comm b m, add_comm (dist m b)] at hd
  refine ⟨m, ?_⟩
  rw [← hs, dist_comm m b, ← he, add_self_div_two]
  exact ⟨rfl, rfl⟩

end DD.A

end

section
namespace DD.A

open Set

/-- Apply the four point inequality at a point maximizing the penalized
distance from the midpoint. This bounds the distance to any minimizer. -/
private theorem pq_dist_bound {L : Type} [MetricSpace L] (hm : Mid L) (h4 : Four L)
    {p J : L → ℝ}
    (hmax : ∀ x, ∃ y, J x = dist x y - p y ∧ ∀ u, dist x u - p u ≤ J x)
    {a : L} (ha : ∀ x, J a ≤ J x) (b : L) :
    dist a b ≤ 2 * (J b - J a) := by
  obtain ⟨m, ham, hmb⟩ := hm a b
  obtain ⟨y, hy, _⟩ := hmax m
  have h := h4 a b m y
  rw [dist_comm b m, ham, hmb] at h
  rcases le_max_iff.mp h with h | h
  · linarith only [h, hy, ha m, (hmax b).choose_spec.2 y]
  · linarith only [h, hy, ha m, ha b, (hmax a).choose_spec.2 y]

/-- The minimum value varies continuously by compactness. The distance bound
then gives continuity of a minimizing point. -/
private theorem pq_minimizer {L X : Type} [MetricSpace L] [CompactSpace L] [Nonempty L]
    [MetricSpace X] (hm : Mid L) (h4 : Four L) (p J : X → L → ℝ)
    (hJ : Continuous (Function.uncurry J))
    (hmax : ∀ z x, ∃ y, J z x = dist x y - p z y ∧ ∀ u, dist x u - p z u ≤ J z x) :
    ∃ r : X → L, Continuous r ∧ ∀ z x, J z (r z) ≤ J z x := by
  let M (z : X) := sInf (J z '' univ)
  have hM : Continuous M := isCompact_univ.continuous_sInf (f := J) hJ
  have hmin (z : X) : ∃ a, M z = J z a ∧ ∀ x, J z a ≤ J z x := by
    obtain ⟨a, _, ha, hle⟩ := isCompact_univ.exists_sInf_image_eq_and_le univ_nonempty
      (hJ.uncurry_left z).continuousOn
    exact ⟨a, ha, fun x => hle x (mem_univ x)⟩
  choose r hr hle using hmin
  refine ⟨r, continuous_iff_continuousAt.mpr ?_, hle⟩
  intro w
  apply tendsto_iff_dist_tendsto_zero.mpr
  have hcont : Continuous (fun z => 2 * (J z (r w) - M z)) :=
    continuous_const.mul ((hJ.uncurry_right (r w)).sub hM)
  refine squeeze_zero (g := fun z => 2 * (J z (r w) - M z)) (fun _ => dist_nonneg) ?_ ?_
  · intro z
    rw [hr z]
    exact pq_dist_bound hm h4 (hmax z) (hle z) (r w)
  · simpa only [hr w, sub_self, mul_zero] using hcont.tendsto w

/-- Extend the distance continuously from the embedded copy of L, then
minimize the maximum distance minus this penalty. -/
theorem retract (L X : Type) [MetricSpace L] [CompactSpace L] [Nonempty L] [MetricSpace X]
    (hm : Mid L) (h4 : Four L) (i : L → X) (hi : Continuous i) (hinj : Function.Injective i) :
    ∃ r : X → L, Continuous r ∧ ∀ x, r (i x) = x := by
  have he : Topology.IsClosedEmbedding (Prod.map i (id : L → L)) :=
    (hi.isClosedEmbedding hinj).prodMap .id
  let d : C(L × L, ℝ) := ⟨fun q => dist q.1 q.2, continuous_fst.dist continuous_snd⟩
  obtain ⟨p, hp⟩ := d.exists_extension' he
  have hpi (x y : L) : p (i x, y) = dist x y := congrFun hp (x, y)
  let F (q : X × L) (y : L) := dist q.2 y - p (q.1, y)
  have hF : Continuous (Function.uncurry F) :=
    (continuous_fst.snd.dist continuous_snd).sub
      (p.continuous.comp (continuous_fst.fst.prodMk continuous_snd))
  let J (z : X) (x : L) := sSup (F (z, x) '' univ)
  have hJ : Continuous (Function.uncurry J) := isCompact_univ.continuous_sSup (f := F) hF
  have hmax (z : X) (x : L) :
      ∃ y, J z x = dist x y - p (z, y) ∧ ∀ u, dist x u - p (z, u) ≤ J z x := by
    obtain ⟨y, _, hy, hge⟩ := isCompact_univ.exists_sSup_image_eq_and_ge univ_nonempty
      (hF.uncurry_left (z, x)).continuousOn
    exact ⟨y, hy, fun u => (hge u (mem_univ u)).trans_eq hy.symm⟩
  obtain ⟨r, hr, hmin⟩ := pq_minimizer hm h4 (fun z y => p (z, y)) J hJ hmax
  refine ⟨r, hr, ?_⟩
  intro x
  obtain ⟨y, hy, _⟩ := hmax (i x) x
  have h := ((hmax (i x) (r (i x))).choose_spec.2 x).trans (hmin (i x) x)
  rw [hy, hpi, hpi, dist_self, sub_zero, sub_self] at h
  exact dist_le_zero.mp h

end DD.A

end

section
namespace OMA.DiskLean

variable {E : Type} {X : Set (E → ℝ)}

/-- Transport the injection to the connected metric copy and the resulting
retraction back to the original topology on the fan. -/
theorem fan_retraction (h : Fan X) (s : Score E) (i : X → Disk)
    (ci : Continuous i) (inj : Function.Injective i) :
    ∃ r : Disk → X, Continuous r ∧ Function.LeftInverse r i := by
  have hX : CompactSpace X := isCompact_iff_compactSpace.mp h.compact
  let k := common_kernel h s
  let e := k.homeo
  have hc : ConnectedSpace k.Space := e.connectedSpace_iff.mp (fan_connected h s)
  obtain ⟨r, cr, hr⟩ := DD.A.retract k.Space Disk k.four.mid k.four
    (i ∘ e.symm) (ci.comp e.symm.continuous) (inj.comp e.symm.injective)
  refine ⟨e.symm ∘ r, e.symm.continuous.comp cr, ?_⟩
  intro x
  obtain ⟨y, rfl⟩ := e.symm.surjective x
  exact congrArg e.symm (hr y)

end OMA.DiskLean

end

section
/-! A marked ladder gives two maps of the disk. -/
noncomputable section
namespace OMA.DiskLean

section Vertices
variable {L : Ladder}

theorem drop_square (L : Ladder) (x : Tape L) :
    dropA L (dropB L x) = dropB L (dropA L x) := by
  funext n
  exact L.square n (x (n+2))

end Vertices

section Segments
variable {V E : Type} [TopologicalSpace V] {G : Ends V E}

theorem wired_space {L : Ladder} (K : Tags L) (M : Markers L) :
    ∃ X : Set (Key L → ℝ), Fan X ∧ Nonempty (PairMaps X) := by
  letI : CompactSpace (Tape L) := (tape_facts L).1
  obtain ⟨c⟩ := coherent_cuts K M (trunc_tree K M) (fun n => finite_codes (trunc_tree K M n))
  have hc := closed_steps c
  obtain ⟨sf, sg, sep⟩ := wire_maps K M
  obtain ⟨cf, cg⟩ := drop_continuity L
  obtain ⟨a, ca, ha⟩ := interpolate c hc (dropA L) cf sf
  obtain ⟨b, cb, hb⟩ := interpolate c hc (dropB L) cg sg
  exact ⟨body (wires K M) c.bit, segment_fan c hc,
    interpolated_pair c _ _ sf sg (drop_square L) sep a b ca cb ha hb⟩
end Segments

section Plane
variable {E : Type} {X : Set (E → ℝ)}

theorem fan_injection (h : Fan X) (s : Score E) :
    ∃ i : X → Disk, Continuous i ∧ Function.Injective i := by
  haveI : CompactSpace X := isCompact_iff_compactSpace.mp h.compact
  haveI : Nonempty X := ⟨⟨0, h.base⟩⟩
  exact kernel_embed (common_kernel h s)
end Plane

section Extension
variable {E : Type} {X : Set (E → ℝ)}

theorem fan_retract (h : Fan X) (hc : Countable E) :
    ∃ (i : X → Disk) (r : Disk → X), Continuous i ∧ Continuous r ∧ Function.LeftInverse r i := by
  obtain ⟨s⟩ := score_exists E hc
  obtain ⟨i, ci, inj⟩ := fan_injection h s
  obtain ⟨r, cr, ri⟩ := fan_retraction h s i ci inj
  exact ⟨i, r, ci, cr, ri⟩
end Extension

theorem transfer {X : Type} [TopologicalSpace X] (p : PairMaps X)
    (i : X → Disk) (r : Disk → X) (ci : Continuous i) (cr : Continuous r)
    (ri : Function.LeftInverse r i) : Nonempty (PairMaps Disk) := by
  refine ⟨⟨fun x => i (p.a (r x)), fun x => i (p.b (r x)),
    ci.comp (p.ca.comp cr), ci.comp (p.cb.comp cr), ?_, ?_⟩⟩
  · intro x
    change i (p.a (r (i (p.b (r x))))) = i (p.b (r (i (p.a (r x)))))
    rw [ri (p.b (r x)), ri (p.a (r x)), p.square]
  · intro x h
    exact p.diff (r x) (ri.injective h)

theorem counterexample (H : ∃ L : Ladder, Nonempty (Tags L) ∧ Nonempty (Markers L)) :
    Nonempty (PairMaps Disk) := by
  obtain ⟨R, ⟨K⟩, ⟨M⟩⟩ := H
  obtain ⟨X, h, ⟨p⟩⟩ := wired_space K M
  obtain ⟨i, r, ci, cr, ri⟩ := fan_retract h (tape_facts R).2
  exact transfer p i r ci cr ri

end OMA.DiskLean
end
end

section
/-! Interfaces for the finite word construction. Indices are integers. A spine
interval is stored from its even end to its odd end, split at a port. -/
noncomputable section
namespace OMA.DiskLean.G

abbrev Color := Fin 3
def rot (u : Color) : Color := u + 1
def Size (m : ℤ) : Prop := 0 < m ∧ m % 6 = 0 ∧ m % 18 ≠ 0
def Site (m i : ℤ) : Prop := 0 ≤ i ∧ i ≤ m
def Near (m i j : ℤ) : Prop :=
  Site m i ∧ Site m j ∧ (j = i + 1 ∨ j = i - 1)
def Half (m i j : ℤ) : Prop := Near m i j ∧ i % 2 = 0
def nbr (m i : ℤ) : ℤ := if i < m then i + 1 else i - 1
def h (m i : ℤ) : ℤ := 2 * min i (m - i)
def mid (m i j : ℤ) : ℤ := (h m i + h m j) / 2
def q (m j : ℤ) : ℤ := min j |2 * m - j|
def base (m k : ℤ) : ℤ := q m (3 * (k / 2))
def via (m k l : ℤ) : ℤ := q m (3 * (k / 2) + (l - k))
def paint (j : ℤ) : Color :=
  if j % 9 = 1 ∨ j % 9 = 8 then 0 else if j % 9 = 2 ∨ j % 9 = 7 then 1 else 2
def hue (k l : ℤ) := paint (3 * (k / 2) + (l - k))

structure Basic (m : ℤ) : Prop where
  size : Size m
  neighbor : ∀ i, Site m i → Near m i (nbr m i)
  image : ∀ i j, Near m i j → Half m (h m i) (mid m i j)
  other : ∀ i j, Half m i j → Half m (2*j-i) j
  odd : ∀ i j, Half m i j → j % 2 = 1

structure Indices (m : ℤ) : Prop where
  old : Basic m
  new : Basic (2*m)
  origin : base m 0 = 0
  site : ∀ k, Site (2*m) k → k % 2 = 0 → Site m (base m k)
  fixed : ∀ k, Site (2*m) k → k % 2 = 0 →
    (h m (base m k) = base m k ↔ base m k = 0) ∧
    (h (2*m) k = k ↔ base m k = 0) ∧ base m (h (2*m) k) = h m (base m k)
  first : ∀ k l, Half (2*m) k l → Near m (base m k) (via m k l)
  second : ∀ k l, Half (2*m) k l → Near m (via m k l) (via m (2*l-k) l)
  middle : ∀ k l, Half (2*m) k l →
    base m (h (2*m) l) = mid m (via m k l) (via m (2*l-k) l)
  turn1 : ∀ k l, Half (2*m) k l →
    via m (h (2*m) k) (mid (2*m) k l) = mid m (base m k) (via m k l)
  turn2 : ∀ k l, Half (2*m) k l →
    via m (h (2*m) l) (mid (2*m) k l) = h m (via m k l)
  color : ∀ k l, Half (2*m) k l →
    hue (h (2*m) l) (mid (2*m) k l) = rot (hue k l)

variable {X Y : Type}

structure Comb (X : Type) where
  x : ℤ → X
  port : ℤ → ℤ → X
  front : ℤ → ℤ → Moves X
  back : ℤ → ℤ → Moves X
  leaf : ℤ → Color → X
  branch : ℤ → Color → Moves X

namespace Comb
variable (C : Comb X)
def full (i j : ℤ) := C.front i j ++ C.back i j
def rail (i j : ℤ) := if i % 2 = 0 then C.full i j else backwards (C.full j i)
def tip (i : ℤ) (u : Color) := if i % 2 = 0 then C.leaf i u else C.x i
def arm (i : ℤ) (u : Color) := if i % 2 = 0 then C.branch i u else []
def y (m i j : ℤ) :=
  if h m i = i then C.port (h m i) (mid m i j) else C.x (h m i)
def cap (m i j : ℤ) :=
  if h m i = i then C.front (h m i) (mid m i j) else []
def rest (m i j : ℤ) :=
  if h m i = i then C.back (h m i) (mid m i j) else C.full (h m i) (mid m i j)
def across (m i j : ℤ) := C.rest m i j ++ backwards (C.rest m j i)
def link (m i j : ℤ) (u : Color) := backwards (C.cap m i j) ++ C.arm (h m i) (rot u)
def start (m i j : ℤ) := (C.x i, C.y m i j)
def finish (m i : ℤ) (u : Color) := (C.tip i u, C.tip (h m i) (rot u))
end Comb

structure Good (m : ℤ) (C : Comb X) (R : X → X → Prop) : Prop where
  front : ∀ i j, Half m i j → Walk R (C.x i) (C.port i j) (C.front i j)
  back : ∀ i j, Half m i j → Walk R (C.port i j) (C.x j) (C.back i j)
  branch : ∀ i u, Site m i → i % 2 = 0 → Walk R (C.x i) (C.leaf i u) (C.branch i u)

structure Tests (m : ℤ) (C : Comb X) (a b : X → Y) : Prop where
  start : ∀ i j, Near m i j → b (C.x i) = a (C.y m i j)
  rail : ∀ i j, Half m i j → travel b (C.full i j) = travel a (C.across m i j)
  arm : ∀ i j u, Near m i j → travel b (C.arm i u) = travel a (C.link m i j u)

abbrev Rel (X : Type) := (X × X) → (X × X) → Prop

structure Paired (R : Rel X) (p r : X × X) (a b : Moves X)
    (w : Moves (X × X)) : Prop where
  walk : Walk R p r w
  fst : travel Prod.fst w = a
  snd : travel Prod.snd w = b

structure Planned (m : ℤ) (C : Comb X) (R : Rel X) : Prop where
  start : ∀ i j, Near m i j → R (C.start m i j) (C.start m i j)
  rail : ∀ i j, Near m i j → ∃ w, Paired R (C.start m i j) (C.start m j i)
    (C.rail i j) (C.across m i j) w
  arm : ∀ i j u, Near m i j → ∃ w, Paired R (C.start m i j) (C.finish m i u)
    (C.arm i u) (C.link m i j u) w

/- Each rail has two available cuts, used in different places. There is
no requirement to coordinate their choices of pauses. -/
structure Pieces (m : ℤ) (C : Comb X) (R : Rel X) where
  stop : ℤ → ℤ → X × X
  left : ℤ → ℤ → Moves (X × X)
  right : ℤ → ℤ → Moves (X × X)
  center : ℤ → ℤ → X × X
  part : ℤ → ℤ → Moves (X × X)
  detour : ℤ → ℤ → Color → Moves (X × X)
  start : ∀ i j, Near m i j → R (C.start m i j) (C.start m i j)
  wl : ∀ i j, Near m i j → Walk R (C.start m i j) (stop i j) (left i j)
  wr : ∀ i j, Near m i j → Walk R (stop i j) (C.start m j i) (right i j)
  fl : ∀ i j, Near m i j → travel Prod.fst (left i j) =
    if i = 0 then C.front i j else []
  fr : ∀ i j, Near m i j → travel Prod.fst (right i j) =
    if i = 0 then C.back i j else C.rail i j
  outer : ∀ i j, Near m i j → travel Prod.snd (left i j ++ right i j) = C.across m i j
  same : ∀ i j, Near m i j → center i j = center j i
  value : ∀ i j, Near m i j → (center i j).2 = C.x (mid m i j)
  wp : ∀ i j, Near m i j → Walk R (C.start m i j) (center i j) (part i j)
  fp : ∀ i j, Near m i j → travel Prod.fst (part i j) ++
    backwards (travel Prod.fst (part j i)) = C.rail i j
  sp : ∀ i j, Near m i j → travel Prod.snd (part i j) = C.rest m i j
  link : ∀ i j u, Near m i j → Paired R (C.start m i j) (C.finish m i u)
    (C.arm i u) (C.link m i j u) (detour i j u)

def Move (T : Tree) (x y : T.V) : Prop := Step T.g x y ∧ x ≠ y
def Plain (T : Tree) : Prop := ∀ e, T.g.src e ≠ T.g.dst e

structure Station where
  T : Tree
  plain : Plain T
  k : T.V → T.V → ℕ
  sym : ∀ x y, k x y = k y x
  m : ℤ
  size : Size m
  C : Comb T.V
  good : Good m C (Move T)

def Transmit (S : Station) (p r : S.T.V × S.T.V) (i : ℕ) : Prop :=
  Step S.T.g p.1 r.1 ∧ Step S.T.g p.2 r.2 ∧
  (p.1 ≠ r.1 → i = S.k p.1 r.1) ∧ (p.2 ≠ r.2 → i = S.k p.2 r.2 + 1)

structure Legal (S : Station) (Q R : Rel S.T.V) : Prop where
  rev : ∀ p r, R p r → R r p
  stay : ∀ p r, R p r → R p p
  extra : ∀ p r, R p r → Q p r
  tag : ∀ p r, R p r → ∃ i, Transmit S p r i

def Ready (S : Station) (Q : Rel S.T.V) : Prop :=
  ∃ R, Legal S Q R ∧ Planned S.m S.C R

def separate : Rel X := fun p r => p.1 ≠ p.2 ∧ NoFlip p r
def commute (p : X → Y × Y) : Rel X := fun v _ => (p v.2).1 = (p v.1).2

structure Over (S T : Station) (p : T.T.V → S.T.V × S.T.V) : Prop where
  send : ∀ x y, Step T.T.g x y → Transmit S (p x) (p y) (T.k x y)
  tips : ∀ u, p (T.C.leaf 0 u) = (S.C.leaf 0 u, S.C.leaf 0 (rot u))

structure Stage where
  S : Station
  Q : Rel S.T.V
  ready : Ready S Q

structure Rise (s : Stage) where
  T : Station
  p : T.T.V → s.S.T.V × s.S.T.V
  above : Over s.S T p
  extra : ∀ x y, Step T.T.g x y → s.Q (p x) (p y)
  ready : Ready T (commute p)

def Rise.next {s : Stage} (r : Rise s) : Stage := ⟨r.T, commute r.p, r.ready⟩

end OMA.DiskLean.G
end
end

section
namespace OMA.DiskLean.G
namespace GA

variable {m i j k l : ℤ}

/- The map q carries adjacent indices to adjacent indices and commutes with
the tent maps. Thus it also carries their intervening marks to each other. -/

theorem q_step (m : ℤ) (d : j = i + 1 ∨ j = i - 1) :
    q m j = q m i + 1 ∨ q m j = q m i - 1 := by
  simp only [q, abs_eq_max_neg]
  omega

theorem q_h (hm : 0 < m) (i : ℤ) :
    q m (h (3*m) i) = h m (q m i) := by
  simp only [q, h, abs_eq_max_neg]
  omega

theorem h_step (hm : m % 2 = 0) (d : j = i + 1 ∨ j = i - 1) :
    h m j = h m i + 2 ∨ h m j = h m i - 2 := by
  unfold h
  omega

theorem q_average (d : j = i + 2 ∨ j = i - 2)
    (e : q m j = q m i + 2 ∨ q m j = q m i - 2) :
    q m ((i + j) / 2) = (q m i + q m j) / 2 := by
  have u := q_step (i := i) (j := (i + j) / 2) m (by omega)
  have v := q_step (i := j) (j := (i + j) / 2) m (by omega)
  omega

theorem q_mid (hm : 0 < m) (he : m % 2 = 0) (d : j = i + 1 ∨ j = i - 1) :
    q m (mid (3*m) i j) = mid m (q m i) (q m j) := by
  unfold mid
  rw [← q_h hm i, ← q_h hm j]
  apply q_average (h_step (m := 3*m) (by omega) d)
  rw [q_h hm, q_h hm]
  exact h_step he (q_step m d)

/- Auxiliary indices before applying q. The two formulas for the intervening
marks work in either direction, including at a turn. -/

def j0 (k : ℤ) := 3 * (k / 2)
def j1 (k l : ℤ) := j0 k + (l - k)

theorem j0_h (m : ℤ) (hk : k % 2 = 0) :
    j0 (h (2*m) k) = h (3*m) (j0 k) := by
  unfold j0 h
  omega

theorem j1_h (m : ℤ) (hk : k % 2 = 0) (d : l = k + 1 ∨ l = k - 1) :
    j1 (h (2*m) l) (mid (2*m) k l) = h (3*m) (j1 k l) := by
  unfold j1 j0 mid h
  omega

theorem first_mid (m : ℤ) (hk : k % 2 = 0) (d : l = k + 1 ∨ l = k - 1) :
    j1 (h (2*m) k) (mid (2*m) k l) = mid (3*m) (j0 k) (j1 k l) := by
  unfold j1 j0 mid h
  omega

theorem second_mid (he : m % 2 = 0) (hk : k % 2 = 0) (d : l = k + 1 ∨ l = k - 1) :
    j0 (h (2*m) l) = mid (3*m) (j1 k l) (j1 (2*l-k) l) := by
  unfold j1 j0 mid h
  omega

theorem paint_h (hm : m % 6 = 0) (hj : j % 3 ≠ 0) :
    paint (h (3*m) j) = rot (paint j) := by
  have r : j % 9 = 1 ∨ j % 9 = 8 ∨ j % 9 = 2 ∨ j % 9 = 7 ∨
      j % 9 = 4 ∨ j % 9 = 5 := by omega
  have e : h (3*m) j % 9 = (2 * (j % 9)) % 9 ∨
      h (3*m) j % 9 = (-(2 * (j % 9))) % 9 := by
    unfold h
    omega
  unfold paint
  rcases e with e | e <;> rw [e] <;>
    rcases r with r | r | r | r | r | r <;> rw [r] <;> decide

theorem q_site (a : Site (3*m) i) : Site m (q m i) := by
  unfold Site at a
  simp only [Site, q, abs_eq_max_neg]
  omega

theorem q_near (a : Near (3*m) i j) : Near m (q m i) (q m j) :=
  ⟨q_site a.1, q_site a.2.1, q_step m a.2.2⟩

theorem hits (a : Half (2*m) k l) :
    Near (3*m) (j0 k) (j1 k l) ∧ Near (3*m) (j1 k l) (j1 (2*l-k) l) := by
  simp only [Half, Near, Site] at a
  simp only [Near, Site, j1, j0]
  omega

/- As 6 divides m, if 2m = 9i then m is divisible by 18. -/
theorem no_nine (hm : Size m) (i : ℤ) (e : 2*m = 9*i) : False := by
  have h6 := hm.2.1
  apply hm.2.2
  exact Int.emod_eq_zero_of_dvd ⟨i - m / 6, by omega⟩

theorem twice (hm : Size m) : Size (2*m) := by
  have hp := hm.1
  have h6 := hm.2.1
  refine ⟨by omega, by omega, fun hz => ?_⟩
  exact no_nine hm (2 * (2*m / 18)) (by omega)

theorem old_fixed (hm : Size m) (k : ℤ) :
    h m (base m k) = base m k ↔ base m k = 0 := by
  have hp := hm.1
  have h6 := hm.2.1
  have h3 : base m k % 3 = 0 := by
    simp only [base, q, abs_eq_max_neg]
    omega
  have hn : 2*m ≠ 3 * base m k := fun e => no_nine hm (base m k / 3) (by omega)
  unfold h
  constructor <;> intro <;> omega

theorem new_fixed (hm : 0 < m) (hk : k % 2 = 0) :
    h (2*m) k = k ↔ base m k = 0 := by
  simp only [h, base, q, abs_eq_max_neg]
  constructor <;> intro <;> omega

theorem basic (hm : Size m) : Basic m := by
  have hp := hm.1
  have h6 := hm.2.1
  have he : m % 2 = 0 := by omega
  refine ⟨hm, ?_, ?_, ?_, ?_⟩
  · intro i a
    unfold Site at a
    unfold Near Site nbr
    split <;> omega
  · intro i j a
    simp only [Near, Site] at a
    simp only [Half, Near, Site, mid, h]
    omega
  · intro i j a
    simp only [Half, Near, Site] at a ⊢
    omega
  · intro i j a
    simp only [Half, Near] at a
    omega

end GA

open GA in
theorem index_facts (m : ℤ) (hm : Size m) : Indices m := by
  have hp := hm.1
  have h6 := hm.2.1
  have he : m % 2 = 0 := by omega
  refine ⟨basic hm, basic (twice hm), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [base, q, abs_eq_max_neg]
    omega
  · intro k a _
    apply q_site
    unfold Site at a ⊢
    omega
  · intro k _ hk
    exact ⟨old_fixed hm k, new_fixed hp hk,
      (congrArg (q m) (j0_h m hk)).trans (q_h hp (j0 k))⟩
  · intro k l a
    exact q_near (hits a).1
  · intro k l a
    exact q_near (hits a).2
  · intro k l a
    exact (congrArg (q m) (second_mid he a.2 a.1.2.2)).trans
      (q_mid hp he (hits a).2.2.2)
  · intro k l a
    exact (congrArg (q m) (first_mid m a.2 a.1.2.2)).trans
      (q_mid hp he (hits a).1.2.2)
  · intro k l a
    exact (congrArg (q m) (j1_h m a.2 a.1.2.2)).trans (q_h hp (j1 k l))
  · intro k l a
    have d := a.1.2.2
    have hj : j1 k l % 3 ≠ 0 := by
      unfold j1 j0
      omega
    exact (congrArg paint (j1_h m a.2 d)).trans (paint_h h6 hj)

end OMA.DiskLean.G

end

section
noncomputable section
namespace OMA.DiskLean.G.GB

/- The spine vertices are numbered 0 to 12. Tip (k,u) hangs at 4k. -/
abbrev V := Fin 13 ⊕ (Fin 4 × Color)
abbrev E := Fin 12 ⊕ (Fin 4 × Color)

def sp (i : Fin 13) : V := .inl i
def root (k : Fin 4) := sp (Fin.ofNat 13 (4 * k.val))
def tip (k : Fin 4) (u : Color) : V := .inr (k,u)

def graph : Ends V E where
  src := Sum.elim (fun i => sp i.castSucc) (fun ku => root ku.1)
  dst := Sum.elim (fun i => sp i.succ) Sum.inr

theorem finiteTree : FinTree graph := by
  refine ⟨inferInstance, inferInstance, ?_, ?_⟩
  · unfold V E
    rw [Nat.card_sum, Nat.card_sum, Nat.card_fin, Nat.card_fin]
    omega
  · intro f hf x y
    have line (i : Fin 13) : f (sp 0) = f (sp i) := by
      induction i using Fin.induction with
      | zero => rfl
      | succ i ih => exact ih.trans (hf (.inl i))
    have all (v : V) : f (sp 0) = f v := by
      cases v with
      | inl i => exact line i
      | inr ku => exact (line (Fin.ofNat 13 (4 * ku.1.val))).trans (hf (.inr ku))
    exact (all x).symm.trans (all y)

def tree : Tree := ⟨V, E, graph, finiteTree⟩

theorem plain : Plain tree := by
  rintro (i | ku)
  · exact fun e => Fin.castSucc_lt_succ.ne (Sum.inl.inj e)
  · intro e
    cases e

theorem up (i : Fin 12) : Move tree (sp i.castSucc) (sp i.succ) :=
  ⟨.inr ⟨.inl i, .inl ⟨rfl, rfl⟩⟩, plain (.inl i)⟩

theorem down (i : Fin 12) : Move tree (sp i.succ) (sp i.castSucc) :=
  ⟨.inr ⟨.inl i, .inr ⟨rfl, rfl⟩⟩, (plain (.inl i)).symm⟩

theorem twig (k : Fin 4) (u : Color) : Move tree (root k) (tip k u) :=
  ⟨.inr ⟨.inr (k,u), .inl ⟨rfl, rfl⟩⟩, plain (.inr (k,u))⟩

def mark (i : ℤ) := sp (Fin.ofNat 13 (2 * i.toNat))
def port (i j : ℤ) := sp (Fin.ofNat 13 (i+j).toNat)
def leaf (i : ℤ) := tip (Fin.ofNat 4 (i.toNat / 2))

def comb : Comb V where
  x := mark
  port := port
  front i j := [(mark i, port i j)]
  back i j := [(port i j, mark j)]
  leaf := leaf
  branch i u := [(mark i, leaf i u)]

theorem halves {P : ℤ → ℤ → Prop}
    (a : P 0 1) (b : P 2 1) (c : P 2 3) (d : P 4 3) (e : P 4 5) (f : P 6 5) :
    ∀ i j, Half 6 i j → P i j := by
  intro i j h
  unfold Half Near Site at h
  have hi : i = 0 ∨ i = 2 ∨ i = 4 ∨ i = 6 := by omega
  rcases hi with rfl | rfl | rfl | rfl
  · obtain rfl : j = 1 := by omega
    exact a
  · have : j = 1 ∨ j = 3 := by omega
    rcases this with rfl | rfl
    · exact b
    · exact c
  · have : j = 3 ∨ j = 5 := by omega
    rcases this with rfl | rfl
    · exact d
    · exact e
  · obtain rfl : j = 5 := by omega
    exact f

theorem incidences {P : ℤ → ℤ → Prop}
    (ab : P 0 1) (ba : P 1 0) (bc : P 1 2) (cb : P 2 1)
    (cd : P 2 3) (dc : P 3 2) (de : P 3 4) (ed : P 4 3)
    (ef : P 4 5) (fe : P 5 4) (fg : P 5 6) (gf : P 6 5) :
    ∀ i j, Near 6 i j → P i j := by
  have both := halves (P := fun i j => P i j ∧ P j i)
    ⟨ab,ba⟩ ⟨cb,bc⟩ ⟨cd,dc⟩ ⟨ed,de⟩ ⟨ef,fe⟩ ⟨gf,fg⟩
  intro i j hij
  by_cases hi : i % 2 = 0
  · exact (both i j ⟨hij, hi⟩).1
  · have rev : Half 6 j i := by
      have := hij.2.2
      exact ⟨⟨hij.2.1, hij.1, by omega⟩, by omega⟩
    exact (both j i rev).2

theorem good : Good 6 comb (Move tree) := by
  have path := halves (P := fun i j =>
      Move tree (mark i) (port i j) ∧ Move tree (port i j) (mark j))
    ⟨up 0, up 1⟩ ⟨down 3, down 2⟩ ⟨up 4, up 5⟩
    ⟨down 7, down 6⟩ ⟨up 8, up 9⟩ ⟨down 11, down 10⟩
  refine ⟨fun i j hij => .cons (path i j hij).1 (.nil _),
    fun i j hij => .cons (path i j hij).2 (.nil _), ?_⟩
  intro i u hi he
  unfold Site at hi
  have : i = 0 ∨ i = 2 ∨ i = 4 ∨ i = 6 := by omega
  rcases this with rfl | rfl | rfl | rfl
  · exact .cons (twig 0 u) (.nil _)
  · exact .cons (twig 1 u) (.nil _)
  · exact .cons (twig 2 u) (.nil _)
  · exact .cons (twig 3 u) (.nil _)

def station : Station :=
  ⟨tree, plain, fun _ _ => 0, fun _ _ => rfl, 6, by unfold Size; decide, comb, good⟩

/- Either coordinate can wait. Both pairs must be off the diagonal. -/
def R : Rel V := fun p r =>
  p.1 ≠ p.2 ∧ r.1 ≠ r.2 ∧ Step graph p.1 r.1 ∧ Step graph p.2 r.2 ∧
  (p.1 = r.1 ∨ p.2 = r.2)

theorem idle {p : V × V} (hp : p.1 ≠ p.2) : R p p :=
  ⟨hp, hp, .inl rfl, .inl rfl, .inl rfl⟩

theorem reverseStep {x y : V} (h : Step graph x y) : Step graph y x := by
  rcases h with h | ⟨e, h | h⟩
  · exact .inl h.symm
  · exact .inr ⟨e, .inr h.symm⟩
  · exact .inr ⟨e, .inl h.symm⟩

theorem legal : Legal station separate R := by
  constructor
  · rintro p r ⟨a,b,c,d,e⟩
    exact ⟨b, a, reverseStep c, reverseStep d, e.imp Eq.symm Eq.symm⟩
  · exact fun _ _ h => idle h.1
  · rintro p r ⟨a,_,_,_,e⟩
    refine ⟨a, ?_⟩
    rintro ⟨f,g⟩
    rcases e with e | e
    · exact a (e.trans g.symm)
    · exact a (f.trans e.symm)
  · rintro p r ⟨_,_,c,d,e | e⟩
    · exact ⟨1, c, d, fun h => (h e).elim, fun _ => rfl⟩
    · exact ⟨0, c, d, fun _ => rfl, fun h => (h e).elim⟩

/- Build a schedule backwards from its final pair. Each extension checks
only the distinctness of the two new starting coordinates. -/
def Route (p r : V × V) (a b : Moves V) : Prop :=
  p.1 ≠ p.2 ∧ ∃ w, Paired R p r a b w

theorem stop {x y : V} (h : x ≠ y) : Route (x,y) (x,y) [] [] :=
  ⟨h, [], .nil _, rfl, rfl⟩

variable {x y z : V} {r : V × V} {a b : Moves V}

theorem first (m : Move tree x y) (t : Route (y,z) r a b) (h : x ≠ z := by decide) :
    Route (x,z) r ((x,y) :: a) b := by
  obtain ⟨k, w, path, ha, hb⟩ := t
  refine ⟨h, ((x,z),(y,z)) :: w, .cons ⟨h,k,m.1,.inl rfl,.inr rfl⟩ path, ?_, ?_⟩
  · rw [← ha]
    simp [travel, show x ≠ y from m.2]
  · rw [← hb]
    simp [travel]

theorem second (m : Move tree x y) (t : Route (z,y) r a b) (h : z ≠ x := by decide) :
    Route (z,x) r a ((x,y) :: b) := by
  obtain ⟨k, w, path, ha, hb⟩ := t
  refine ⟨h, ((z,x),(z,y)) :: w, .cons ⟨h,k,.inl rfl,m.1,.inl rfl⟩ path, ?_, ?_⟩
  · rw [← ha]
    simp [travel]
  · rw [← hb]
    simp [travel, show x ≠ y from m.2]

end OMA.DiskLean.G.GB
end
end

section
noncomputable section
namespace OMA.DiskLean.G
namespace GB

def Rail (i j : ℤ) : Prop :=
  Route (comb.start 6 i j) (comb.start 6 j i) (comb.rail i j) (comb.across 6 i j)

theorem halt (x y : Fin 13) (h : sp x ≠ sp y := by decide) :
    Route (sp x, sp y) (sp x, sp y) [] [] := stop h

/- Each row gives a schedule in both directions. For increasing indices
the second coordinate moves first. The reverse schedule swaps the phases.
The arguments of up and down are the lower endpoints of spine edges. -/
theorem rail01 : Rail 0 1 :=
  second (up 1) (second (up 2) (second (up 3)
    (first (up 0) (first (up 1) (halt 2 4)))))

theorem rail10 : Rail 1 0 :=
  first (down 1) (first (down 0)
    (second (down 3) (second (down 2) (second (down 1) (halt 0 1)))))

theorem rail12 : Rail 1 2 :=
  second (up 4) (second (up 5) (second (up 6) (second (up 7)
    (first (up 2) (first (up 3) (halt 4 8))))))

theorem rail21 : Rail 2 1 :=
  first (down 3) (first (down 2)
    (second (down 7) (second (down 6) (second (down 5) (second (down 4) (halt 2 4))))))

theorem rail23 : Rail 2 3 :=
  second (up 8) (second (up 9) (second (up 10) (second (up 11)
    (first (up 4) (first (up 5) (halt 6 12))))))

theorem rail32 : Rail 3 2 :=
  first (down 5) (first (down 4)
    (second (down 11) (second (down 10) (second (down 9) (second (down 8) (halt 4 8))))))

theorem rail34 : Rail 3 4 :=
  second (down 11) (second (down 10) (second (down 9)
    (first (up 6) (first (up 7) (halt 8 9)))))

theorem rail43 : Rail 4 3 :=
  first (down 7) (first (down 6)
    (second (up 9) (second (up 10) (second (up 11) (halt 6 12)))))

theorem rail45 : Rail 4 5 :=
  second (down 6) (second (down 5) (second (down 4)
    (first (up 8) (first (up 9) (halt 10 4)))))

theorem rail54 : Rail 5 4 :=
  first (down 9) (first (down 8)
    (second (up 4) (second (up 5) (second (up 6) (halt 8 7)))))

theorem rail56 : Rail 5 6 :=
  second (down 3) (second (down 2) (second (down 1) (second (down 0)
    (first (up 10) (first (up 11) (halt 12 0))))))

theorem rail65 : Rail 6 5 :=
  first (down 11) (first (down 10)
    (second (up 0) (second (up 1) (second (up 2) (second (up 3) (halt 10 4))))))

theorem rails : ∀ i j, Near 6 i j → Rail i j :=
  incidences rail01 rail10 rail12 rail21 rail23 rail32
    rail34 rail43 rail45 rail54 rail56 rail65

/- A tip can wait while the other coordinate goes out on the rotated arm,
even when both arms have the same root. -/
theorem off (k : Fin 4) (u : Color) (i : Fin 13) : tip k u ≠ sp i := by
  intro h
  cases h

theorem tips (k l : Fin 4) (u : Color) : tip k u ≠ tip l (rot u) := by
  have diff : ∀ v : Color, v ≠ rot v := by decide
  intro e
  exact diff u (congrArg Prod.snd (Sum.inr.inj e))

theorem lastTwig (k l : Fin 4) (u : Color) :
    Route (tip k u, root l) (tip k u, tip l (rot u))
      [] [(root l, tip l (rot u))] :=
  second (twig l (rot u)) (stop (tips k l u)) (off k u _)

theorem oddArm (i : Fin 13) (l : Fin 4) (u : Color) (h : sp i ≠ root l := by decide) :
    Route (sp i, root l) (sp i, tip l (rot u)) [] [(root l, tip l (rot u))] :=
  second (twig l (rot u)) (stop (off l (rot u) i).symm) h

theorem evenArm (k l : Fin 4) (u : Color) (h : root k ≠ root l := by decide) :
    Route (root k, root l) (tip k u, tip l (rot u))
      [(root k, tip k u)] [(root l, tip l (rot u))] :=
  first (twig k u) (lastTwig k l u) h

theorem fixedArm (k : Fin 4) (i : Fin 13) (m : Move tree (sp i) (root k)) (u : Color) :
    Route (root k, sp i) (tip k u, tip k (rot u))
      [(root k, tip k u)] [(sp i, root k), (root k, tip k (rot u))] :=
  first (twig k u) (second m (lastTwig k k u) (off k u i)) m.2.symm

def Arms (i j : ℤ) : Prop :=
  ∀ u, Route (comb.start 6 i j) (comb.finish 6 i u) (comb.arm i u) (comb.link 6 i j u)

theorem arms : ∀ i j, Near 6 i j → Arms i j :=
  incidences (P := Arms)
    (fixedArm 0 1 (down 0)) (fun u => oddArm 2 1 u)
    (fun u => oddArm 2 1 u) (fun u => evenArm 1 2 u)
    (fun u => evenArm 1 2 u) (fun u => oddArm 6 3 u)
    (fun u => oddArm 6 3 u) (fixedArm 2 9 (down 8))
    (fixedArm 2 7 (up 7)) (fun u => oddArm 10 1 u)
    (fun u => oddArm 10 1 u) (fun u => evenArm 3 0 u)

theorem planned : Planned 6 comb R where
  start i j hij := idle (rails i j hij).1
  rail i j hij := (rails i j hij).2
  arm i j u hij := (arms i j hij u).2

end GB

theorem seed_ready : ∃ S : Station, Ready S separate := by
  exact ⟨GB.station, GB.R, GB.legal, GB.planned⟩

end OMA.DiskLean.G
end
end

section
namespace OMA.DiskLean.G
namespace GC

variable {X Y : Type}

lemma skip (f : X → Y) (x y : X) (e : f x = f y) (l : Moves X) :
    travel f ((x,y) :: l) = travel f l := by
  simp [travel, e]

lemma take (f : X → Y) (x y : X) (e : f x ≠ f y) (l : Moves X) :
    travel f ((x,y) :: l) = (f x, f y) :: travel f l := by
  simp [travel, e]

/-- The labels agree at each end. Simultaneous moves must change the label. -/
def aligned (D : Tree) (f g : D.V → Y) : Rel D.V := fun s t =>
  f s.1 = g s.2 ∧ f t.1 = g t.2 ∧ Step D.g s.1 t.1 ∧ Step D.g s.2 t.2 ∧
  (s.1 ≠ t.1 → s.2 ≠ t.2 → f s.1 ≠ f t.1)

variable {D : Tree} {f g : D.V → Y} {x y u v : D.V} {l r : Moves D.V}

lemma advanceRight {u' : D.V} (hs : f x = g u) (hu : g u = g u') (du : Move D u u')
    (tail : ∃ w, Paired (aligned D f g) (x,u') (y,v) l r w) :
    ∃ w, Paired (aligned D f g) (x,u) (y,v) l ((u,u') :: r) w := by
  obtain ⟨w, a, b, c⟩ := tail
  refine ⟨((x,u),(x,u')) :: w, .cons ⟨hs, hs.trans hu, Or.inl rfl, du.1,
    fun h => False.elim (h rfl)⟩ a, ?_, ?_⟩
  · rw [skip Prod.fst (x,u) (x,u') rfl, b]
  · rw [take Prod.snd (x,u) (x,u') du.2, c]

/-- Move one coordinate at a time while its label stays constant.
When both change, the heads of the two travel words must coincide. -/
lemma synchronize (L : Walk (Move D) x y l) (R : Walk (Move D) u v r)
    (hs : f x = g u) (hw : travel f l = travel g r) :
    ∃ w, Paired (aligned D f g) (x,u) (y,v) l r w := by
  induction L generalizing u v r with
  | nil x =>
    induction R with
    | nil u => exact ⟨[], .nil _, rfl, rfl⟩
    | @cons u u' v r du _ ih =>
      by_cases hu : g u = g u'
      · rw [skip g u u' hu] at hw
        exact advanceRight hs hu du (ih (hs.trans hu) hw)
      · rw [take g u u' hu] at hw
        cases hw
  | @cons x x' y l dx _ ih =>
    by_cases hx : f x = f x'
    · rw [skip f x x' hx] at hw
      have hs' := hx.symm.trans hs
      obtain ⟨w, a, b, c⟩ := ih R hs' hw
      refine ⟨((x,u),(x',u)) :: w, .cons ⟨hs, hs', dx.1, Or.inl rfl,
        fun _ h => False.elim (h rfl)⟩ a, ?_, ?_⟩
      · rw [take Prod.fst (x,u) (x',u) dx.2, b]
      · rw [skip Prod.snd (x,u) (x',u) rfl, c]
    rw [take f x x' hx] at hw
    induction R with
    | nil u => cases hw
    | @cons u u' v r du ru ih' =>
      by_cases hu : g u = g u'
      · rw [skip g u u' hu] at hw
        exact advanceRight hs hu du (ih' (hs.trans hu) hw)
      rw [take g u u' hu] at hw
      obtain ⟨head, tail⟩ := List.cons.inj hw
      have hs' : f x' = g u' := congrArg Prod.snd head
      obtain ⟨w, a, b, c⟩ := ih ru hs' tail
      refine ⟨((x,u),(x',u')) :: w, .cons ⟨hs, hs', dx.1, du.1,
        fun _ _ => hx⟩ a, ?_, ?_⟩
      · rw [take Prod.fst (x,u) (x',u') dx.2, b]
      · rw [take Prod.snd (x,u) (x',u') du.2, c]

lemma stepRev (d : Step D.g x y) : Step D.g y x := by
  rcases d with h | ⟨e, h | h⟩
  · exact Or.inl h.symm
  · exact Or.inr ⟨e, Or.inr ⟨h.2, h.1⟩⟩
  · exact Or.inr ⟨e, Or.inl ⟨h.2, h.1⟩⟩

lemma legal {S T : Station} {p : T.T.V → S.T.V × S.T.V} (o : Over S T p) :
    Legal T (commute p) (aligned T.T (fun z => (p z).2) (fun z => (p z).1)) := by
  constructor
  · rintro s t ⟨hs, ht, a, b, d⟩
    exact ⟨ht, hs, stepRev a, stepRev b, fun m n => (d m.symm n.symm).symm⟩
  · rintro s t ⟨hs, _⟩
    exact ⟨hs, hs, Or.inl rfl, Or.inl rfl, fun m => False.elim (m rfl)⟩
  · exact fun _ _ h => h.1.symm
  rintro s t ⟨hs, ht, a, b, d⟩
  by_cases h : s.1 = t.1
  · exact ⟨T.k s.2 t.2 + 1, a, b, fun m => False.elim (m h), fun _ => rfl⟩
  refine ⟨T.k s.1 t.1, a, b, fun _ => rfl, ?_⟩
  intro n
  change (p s.1).2 = (p s.2).1 at hs
  change (p t.1).2 = (p t.2).1 at ht
  have m : (p s.1).2 ≠ (p t.1).2 := d h n
  have m' : (p s.2).1 ≠ (p t.2).1 := by
    rw [← hs, ← ht]
    exact m
  rw [(o.send _ _ a).2.2.2 m, (o.send _ _ b).2.2.1 m', hs, ht]

lemma revCons (a b : X) (w : Moves X) :
    backwards ((a,b) :: w) = backwards w ++ [(b,a)] := by
  simp [backwards]

lemma revAppend (w z : Moves X) :
    backwards (w ++ z) = backwards z ++ backwards w := by
  simp [backwards]

lemma revTwice (w : Moves X) : backwards (backwards w) = w := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    obtain ⟨b,c⟩ := a
    rw [revCons, revAppend, ih]
    rfl

lemma travelAppend (a : X → Y) (w z : Moves X) :
    travel a (w ++ z) = travel a w ++ travel a z := by
  simp [travel]

lemma travelBack (a : X → Y) (w : Moves X) :
    travel a (backwards w) = backwards (travel a w) := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    obtain ⟨s,t⟩ := b
    have emp : travel a [] = [] := rfl
    rw [revCons, travelAppend, ih]
    by_cases e : a s = a t
    · rw [skip a s t e, skip a t s e.symm, emp, List.append_nil]
    · rw [take a s t e, take a t s (Ne.symm e), emp, revCons]

lemma walkJoin (a : Walk (Move D) x y l) (b : Walk (Move D) y v r) :
    Walk (Move D) x v (l ++ r) := by
  induction a with
  | nil => exact b
  | cons d _ ih => exact .cons d (ih b)

lemma walkBack (a : Walk (Move D) x y l) : Walk (Move D) y x (backwards l) := by
  induction a with
  | nil => exact .nil _
  | cons d _ ih =>
    rw [revCons]
    exact walkJoin ih (.cons ⟨stepRev d.1, d.2.symm⟩ (.nil _))

variable {m i j : ℤ} {C : Comb D.V}

lemma nearRev (n : Near m i j) : Near m j i := by
  obtain ⟨hi, hj, d⟩ := n
  exact ⟨hj, hi, by omega⟩

lemma railTest (B : Good m C (Move D)) (t : Tests m C g f) (n : Near m i j) :
    Walk (Move D) (C.x i) (C.x j) (C.rail i j) ∧
    travel f (C.rail i j) = travel g (C.across m i j) := by
  unfold Comb.rail
  by_cases hi : i % 2 = 0
  · rw [if_pos hi]
    have e : Half m i j := ⟨n, hi⟩
    exact ⟨walkJoin (B.front i j e) (B.back i j e), t.rail i j e⟩
  rw [if_neg hi]
  have d := n.2.2
  have e : Half m j i := ⟨nearRev n, by omega⟩
  refine ⟨walkBack (walkJoin (B.front j i e) (B.back j i e)), ?_⟩
  rw [travelBack, t.rail j i e, ← travelBack]
  unfold Comb.across
  rw [revAppend, revTwice]

/-- The port separates the cap and the rest only at a fixed index. -/
lemma parts (A : Basic m) (B : Good m C (Move D)) (n : Near m i j) :
    Walk (Move D) (C.x (h m i)) (C.y m i j) (C.cap m i j) ∧
    Walk (Move D) (C.y m i j) (C.x (mid m i j)) (C.rest m i j) := by
  have a := B.front _ _ (A.image i j n)
  have b := B.back _ _ (A.image i j n)
  by_cases hi : h m i = i
  · simp only [Comb.y, Comb.cap, Comb.rest, if_pos hi]
    exact ⟨a, b⟩
  · simp only [Comb.y, Comb.cap, Comb.rest, if_neg hi]
    exact ⟨.nil _, walkJoin a b⟩

lemma armWalk (B : Good m C (Move D)) (hi : Site m i) (c : Color) :
    Walk (Move D) (C.x i) (C.tip i c) (C.arm i c) := by
  by_cases e : i % 2 = 0
  · rw [Comb.arm, Comb.tip, if_pos e, if_pos e]
    exact B.branch i c hi e
  · rw [Comb.arm, Comb.tip, if_neg e, if_neg e]
    exact .nil _

lemma planned (A : Basic m) (B : Good m C (Move D)) (t : Tests m C g f) :
    Planned m C (aligned D f g) := by
  constructor
  · intro i j n
    exact ⟨t.start i j n, t.start i j n, Or.inl rfl, Or.inl rfl,
      fun d => False.elim (d rfl)⟩
  · intro i j n
    obtain ⟨a, e⟩ := railTest B t n
    have b := (parts A B n).2
    have c := (parts A B (nearRev n)).2
    have hm : mid m j i = mid m i j := by
      unfold mid
      rw [add_comm]
    rw [hm] at c
    exact synchronize a (walkJoin b (walkBack c)) (t.start i j n) e
  · intro i j c n
    have a := armWalk B n.1 c
    have b := walkBack (parts A B n).1
    have d := armWalk B (A.image i j n).1.1 (rot c)
    exact synchronize a (walkJoin b d) (t.start i j n) (t.arm i j c n)

end GC

theorem match_tests (S T : Station) (p : T.T.V → S.T.V × S.T.V)
    (A : Basic T.m) (o : Over S T p)
    (t : Tests T.m T.C (fun x => (p x).1) (fun x => (p x).2)) :
    Ready T (commute p) := by
  exact ⟨_, GC.legal o, GC.planned A T.good t⟩

end OMA.DiskLean.G

end

section
namespace OMA.DiskLean.G.GD

variable {X Y : Type} {R : X → X → Prop} {x y z : X}

theorem travel_append (f : X → Y) (p q : Moves X) :
    travel f (p ++ q) = travel f p ++ travel f q := by
  simp only [travel, List.map_append, List.filter_append]

theorem pause (f : X → Y) (p : Moves X) (e : f x = f y) :
    travel f ((x,y) :: p) = travel f p := by
  simp [travel, e]

theorem change_step (f : X → Y) (p : Moves X) (e : f x ≠ f y) :
    travel f ((x,y) :: p) = (f x,f y) :: travel f p := by
  simp [travel, e]

/-- A cut after the given changes in one coordinate. The original walk
    is preserved even when the coordinate pauses. -/
theorem cut (f : X → Y) {w : Moves X} (hw : Walk R x z w)
    {p q : Moves Y} (e : travel f w = p ++ q) :
    ∃ y a b, Walk R x y a ∧ Walk R y z b ∧ a ++ b = w ∧
      travel f a = p ∧ travel f b = q := by
  induction hw generalizing p with
  | nil x =>
    cases p with
    | nil => exact ⟨x, [], [], .nil x, .nil x, rfl, rfl, e⟩
    | cons t p => simp [travel] at e
  | @cons x y z w h hw ih =>
    cases p with
    | nil => exact ⟨x, [], _, .nil x, .cons h hw, rfl, rfl, e⟩
    | cons t p =>
      by_cases d : f x = f y
      · rw [pause f w d] at e
        obtain ⟨u, a, b, ha, hb, hab, ea, eb⟩ := ih e
        refine ⟨u, (x,y) :: a, b, .cons h ha, hb, ?_, (pause f a d).trans ea, eb⟩
        rw [List.cons_append, hab]
      · rw [change_step f w d, List.cons_append] at e
        obtain ⟨rfl, et⟩ := List.cons.inj e
        obtain ⟨u, a, b, ha, hb, hab, ea, eb⟩ := ih et
        refine ⟨u, (x,y) :: a, b, .cons h ha, hb, ?_, ?_, eb⟩
        · rw [List.cons_append, hab]
        · rw [change_step f a d, ea]

/-- A projected word together with its starting point fixes its endpoint. -/
theorem arrival (f : X → Y) {w : Moves X} (hw : Walk R x z w)
    {M : Y → Y → Prop} {v : Y} (ht : Walk M (f x) v (travel f w)) : f z = v := by
  induction hw with
  | nil x =>
    change Walk M (f x) v [] at ht
    cases ht
    rfl
  | @cons x y z w _ _ ih =>
    by_cases d : f x = f y
    · rw [pause f w d, d] at ht
      exact ih ht
    · rw [change_step f w d] at ht
      cases ht with
      | cons _ h => exact ih h

theorem join {p q : Moves X} (hp : Walk R x y p) (hq : Walk R y z q) :
    Walk R x z (p ++ q) := by
  induction hp with
  | nil => exact hq
  | cons h _ ih => exact .cons h (ih hq)

theorem back_cons (x y : X) (w : Moves X) :
    backwards ((x,y) :: w) = backwards w ++ [(y,x)] := by
  simp [backwards]

theorem back_append (p q : Moves X) :
    backwards (p ++ q) = backwards q ++ backwards p := by
  simp only [backwards, List.reverse_append, List.map_append]

theorem back_back (p : Moves X) : backwards (backwards p) = p := by
  induction p with
  | nil => rfl
  | cons t p ih =>
    obtain ⟨x,y⟩ := t
    rw [back_cons, back_append, ih]
    rfl

theorem travel_back (f : X → Y) (p : Moves X) :
    travel f (backwards p) = backwards (travel f p) := by
  induction p with
  | nil => rfl
  | cons t p ih =>
    obtain ⟨x,y⟩ := t
    rw [back_cons, travel_append, ih]
    by_cases d : f x = f y
    · rw [pause f [] d.symm, pause f p d]
      exact List.append_nil _
    · rw [change_step f [] (Ne.symm d), change_step f p d, back_cons]
      rfl

theorem walk_back (rev : ∀ a b, R a b → R b a) {p : Moves X}
    (hp : Walk R x y p) : Walk R y x (backwards p) := by
  induction hp with
  | nil => exact .nil _
  | cons h _ ih =>
    rw [back_cons]
    exact join ih (.cons (rev _ _ h) (.nil _))

end OMA.DiskLean.G.GD

end

section
namespace OMA.DiskLean.G
namespace GD

variable {X : Type} {m : ℤ} {C : Comb X} {M : X → X → Prop} {R : Rel X}

theorem rest_walk (A : Basic m) (g : Good m C M) {i j : ℤ} (n : Near m i j) :
    Walk M (C.y m i j) (C.x (mid m i j)) (C.rest m i j) := by
  have t := A.image i j n
  unfold Comb.y Comb.rest
  by_cases e : h m i = i
  · rw [if_pos e, if_pos e]
    exact g.back _ _ t
  · rw [if_neg e, if_neg e]
    exact join (g.front _ _ t) (g.back _ _ t)

/-- What one end of an edge sees of the common center and its two paths. -/
structure Side (m : ℤ) (C : Comb X) (R : Rel X) (i j : ℤ) (z : X × X)
    (a b : Moves (X × X)) : Prop where
  value : z.2 = C.x (mid m i j)
  wp : Walk R (C.start m i j) z a
  fp : travel Prod.fst a ++ backwards (travel Prod.fst b) = C.rail i j
  sp : travel Prod.snd a = C.rest m i j

/-- The reversed suffix supplies the other side, with the very same center. -/
theorem middle (A : Basic m) (g : Good m C M)
    (rev : ∀ p r, R p r → R r p) (P : Planned m C R) (i j : ℤ) (n : Half m i j) :
    ∃ z a b, Side m C R i j z a b ∧ Side m C R j i z b a := by
  obtain ⟨w, hw⟩ := P.rail i j n.1
  have hs : travel Prod.snd w = C.rest m i j ++ backwards (C.rest m j i) := hw.snd
  obtain ⟨z, a, b, ha, hb, hab, ea, eb⟩ := cut Prod.snd hw.walk hs
  have hz : z.2 = C.x (mid m i j) := by
    apply arrival Prod.snd ha (M := M)
    rw [ea]
    exact rest_walk A g n.1
  have hf : travel Prod.fst a ++ travel Prod.fst b = C.full i j := by
    rw [← travel_append, hab, hw.fst, Comb.rail, if_pos n.2]
  have hj : j % 2 ≠ 0 := by rw [A.odd i j n]; decide
  refine ⟨z, a, backwards b, ⟨hz, ha, ?_, ea⟩, ⟨?_, walk_back rev hb, ?_, ?_⟩⟩
  · rw [travel_back, back_back, hf, Comb.rail, if_pos n.2]
  · simpa only [mid, add_comm] using hz
  · rw [travel_back, ← back_append, hf, Comb.rail, if_neg hj]
  · rw [travel_back, eb, back_back]

theorem centers (A : Basic m) (g : Good m C M)
    (rev : ∀ p r, R p r → R r p) (P : Planned m C R) :
    ∃ (center : ℤ → ℤ → X × X) (part : ℤ → ℤ → Moves (X × X)),
      ∀ i j, Near m i j → center i j = center j i ∧
        Side m C R i j (center i j) (part i j) (part j i) := by
  have : Nonempty X := ⟨C.x 0⟩
  choose! z a b hs using middle A g rev P
  let center := fun (i j : ℤ) => if i % 2 = 0 then z i j else z j i
  let part := fun (i j : ℤ) => if i % 2 = 0 then a i j else b j i
  refine ⟨center, part, ?_⟩
  intro i j n
  by_cases hi : i % 2 = 0
  · have t : Half m i j := ⟨n, hi⟩
    have hj : j % 2 ≠ 0 := by rw [A.odd i j t]; decide
    simp only [center, part, if_pos hi, if_neg hj, true_and]
    exact (hs i j t).1
  · obtain ⟨si, sj, e⟩ := n
    have hj : j % 2 = 0 := by omega
    have t : Half m j i := ⟨⟨sj, si, by omega⟩, hj⟩
    simp only [center, part, if_neg hi, if_pos hj, true_and]
    exact (hs j i t).2

/-- Independently cut the first projection at the port when leaving zero. -/
theorem outside (P : Planned m C R) (i j : ℤ) (n : Near m i j) :
    ∃ z a b, Walk R (C.start m i j) z a ∧ Walk R z (C.start m j i) b ∧
      travel Prod.fst a = (if i = 0 then C.front i j else []) ∧
      travel Prod.fst b = (if i = 0 then C.back i j else C.rail i j) ∧
      travel Prod.snd (a ++ b) = C.across m i j := by
  obtain ⟨w, hw⟩ := P.rail i j n
  have hf : travel Prod.fst w = (if i = 0 then C.front i j else []) ++
      (if i = 0 then C.back i j else C.rail i j) := by
    rw [hw.fst]
    by_cases e : i = 0
    · subst i
      simp [Comb.rail, Comb.full]
    · rw [if_neg e, if_neg e, List.nil_append]
  obtain ⟨z, a, b, ha, hb, hab, ea, eb⟩ := cut Prod.fst hw.walk hf
  exact ⟨z, a, b, ha, hb, ea, eb, by rw [hab, hw.snd]⟩

end GD

theorem cut_plans (S : Station) (R : Rel S.T.V) (A : Basic S.m)
    (rev : ∀ p r, R p r → R r p) (P : Planned S.m S.C R) :
    Nonempty (Pieces S.m S.C R) := by
  have : Nonempty S.T.V := ⟨S.C.x 0⟩
  obtain ⟨center, part, hc⟩ := GD.centers A S.good rev P
  choose! stop left right wl wr fl fr outer using GD.outside P
  choose! detour link using P.arm
  exact ⟨⟨stop, left, right, center, part, detour, P.start, wl, wr, fl, fr, outer,
    fun i j n => (hc i j n).1, fun i j n => (hc i j n).2.value,
    fun i j n => (hc i j n).2.wp, fun i j n => (hc i j n).2.fp,
    fun i j n => (hc i j n).2.sp, link⟩⟩

end OMA.DiskLean.G

end

section
/-! Extension of a labeled finite tree by a walk with one prescribed end. -/
noncomputable section
namespace OMA.DiskLean.G.GE

variable {Y : Type} {R : Y → Y → Prop}

structure Frame (R : Y → Y → Prop) where
  T : Tree
  plain : Plain T
  p : T.V → Y
  send : ∀ u v, Step T.g u v → R (p u) (p v)

structure Emb (B C : Frame R) where
  f : B.T.V → C.T.V
  label : ∀ u, C.p (f u) = B.p u
  move : ∀ u v, Move B.T u v → Move C.T (f u) (f v)

variable {B C D : Frame R}

def Emb.refl (B : Frame R) : Emb B B :=
  ⟨id, fun _ => rfl, fun _ _ h => h⟩

def Emb.thenEmb (e : Emb B C) (d : Emb C D) : Emb B D :=
  ⟨fun x => d.f (e.f x), fun x => (d.label _).trans (e.label x),
    fun x y h => d.move _ _ (e.move x y h)⟩

theorem singleton (a : Y) (ha : R a a) : ∃ B : Frame R, ∃ x, B.p x = a := by
  let g : Ends Unit Empty := ⟨Empty.elim, Empty.elim⟩
  have t : FinTree g := by
    refine ⟨inferInstance, inferInstance, ?_, fun f _ x y => congrArg f (Subsingleton.elim x y)⟩
    rw [Nat.card_unique, Nat.card_of_isEmpty]
  exact ⟨⟨⟨Unit, Empty, g, t⟩, fun e => Empty.elim e, fun _ => a, fun _ _ _ => ha⟩, (), rfl⟩

def addEdge (T : Tree) (x : T.V) : Ends (T.V ⊕ Unit) (T.E ⊕ Unit) where
  src := Sum.elim (fun e => .inl (T.g.src e)) (fun _ => .inl x)
  dst := Sum.elim (fun e => .inl (T.g.dst e)) (fun _ => .inr ())

theorem add_tree (T : Tree) (x : T.V) : FinTree (addEdge T x) := by
  have := T.tree.smallV
  have := T.tree.smallE
  refine ⟨inferInstance, inferInstance, ?_, ?_⟩
  · rw [Nat.card_sum, Nat.card_sum, T.tree.size, Nat.add_right_comm]
  · intro f hf u v
    have h (w : T.V ⊕ Unit) : f w = f (.inl x) := by
      cases w with
      | inl z => exact T.tree.joined (fun a => f (.inl a)) (fun e => hf (.inl e)) z x
      | inr z => exact (hf (.inr ())).symm
    exact (h u).trans (h v).symm

theorem grow (rev : ∀ a b, R a b → R b a) (stay : ∀ a b, R a b → R a a)
    (B : Frame R) (x : B.T.V) (b : Y) (h : R (B.p x) b) :
    ∃ C : Frame R, ∃ e : Emb B C, ∃ y, C.p y = b ∧ Move C.T (e.f x) y := by
  let T : Tree := ⟨_, _, addEdge B.T x, add_tree B.T x⟩
  let p : T.V → Y := Sum.elim B.p (fun _ => b)
  have pl : Plain T := by
    rintro (i | i)
    · exact fun eq => B.plain i (Sum.inl.inj eq)
    · exact Sum.inl_ne_inr
  have edges (i : T.E) : R (p (T.g.src i)) (p (T.g.dst i)) := by
    cases i with
    | inl i => exact B.send _ _ (.inr ⟨i, .inl ⟨rfl, rfl⟩⟩)
    | inr i => exact h
  have send : ∀ u v, Step T.g u v → R (p u) (p v) := by
    rintro u v (rfl | ⟨i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩)
    · cases u with
      | inl z => exact B.send z z (.inl rfl)
      | inr z => exact stay _ _ (rev _ _ h)
    · exact edges i
    · exact rev _ _ (edges i)
  let C : Frame R := ⟨T, pl, p, send⟩
  have mv : ∀ u v, Move B.T u v → Move C.T (.inl u) (.inl v) := by
    rintro u v ⟨huv, ne⟩
    refine ⟨?_, fun eq => ne (Sum.inl.inj eq)⟩
    rcases huv with eq | ⟨i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact (ne eq).elim
    · exact .inr ⟨.inl i, .inl ⟨rfl, rfl⟩⟩
    · exact .inr ⟨.inl i, .inr ⟨rfl, rfl⟩⟩
  exact ⟨C, ⟨Sum.inl, fun _ => rfl, mv⟩, .inr (), rfl,
    .inr ⟨.inr (), .inl ⟨rfl, rfl⟩⟩, Sum.inl_ne_inr⟩

theorem move_rev {T : Tree} {x y : T.V} (h : Move T x y) : Move T y x := by
  refine ⟨?_, h.2.symm⟩
  rcases h.1 with eq | ⟨i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · exact .inl eq.symm
  · exact .inr ⟨i, .inr ⟨rfl, rfl⟩⟩
  · exact .inr ⟨i, .inl ⟨rfl, rfl⟩⟩

/-- An exact record of all moves, including those on which the label is constant. -/
def Lifted (B : Frame R) (x y : B.T.V) (l : Moves Y) : Prop :=
  ∃ w, Walk (Move B.T) x y w ∧ w.map (Prod.map B.p B.p) = l

theorem Emb.walk (e : Emb B C) {x y : B.T.V} {w : Moves B.T.V}
    (hw : Walk (Move B.T) x y w) :
    Walk (Move C.T) (e.f x) (e.f y) (w.map (Prod.map e.f e.f)) := by
  induction hw with
  | nil => exact .nil _
  | cons h _ ih => exact .cons (e.move _ _ h) ih

theorem Emb.lifted (e : Emb B C) {x y : B.T.V} {l : Moves Y}
    (h : Lifted B x y l) : Lifted C (e.f x) (e.f y) l := by
  obtain ⟨w, hw, rfl⟩ := h
  refine ⟨_, e.walk hw, ?_⟩
  rw [List.map_map]
  apply List.map_congr_left
  rintro ⟨u,v⟩ _
  exact Prod.ext (e.label u) (e.label v)

theorem lifted_cons {x y z : B.T.V} {a b : Y} {l : Moves Y}
    (hx : B.p x = a) (hy : B.p y = b) (mv : Move B.T x y) (hl : Lifted B y z l) :
    Lifted B x z ((a,b) :: l) := by
  obtain ⟨w, hw, rfl⟩ := hl
  exact ⟨_, .cons mv hw, congrArg (fun s => s :: w.map (Prod.map B.p B.p)) (Prod.ext hx hy)⟩

variable (rev : ∀ a b, R a b → R b a) (stay : ∀ a b, R a b → R a a)
include rev stay

theorem forward {a b : Y} {l : Moves Y} (h : Walk R a b l)
    (B : Frame R) (x : B.T.V) (hx : B.p x = a) :
    ∃ C : Frame R, ∃ e : Emb B C, ∃ y, C.p y = b ∧ Lifted C (e.f x) y l := by
  induction h generalizing B with
  | nil => exact ⟨B, Emb.refl B, x, hx, [], .nil x, rfl⟩
  | @cons a b c l hab _ ih =>
    obtain ⟨C, e, y, hy, mv⟩ := grow rev stay B x b (hx.symm ▸ hab)
    obtain ⟨D, d, z, hz, hl⟩ := ih C y hy
    exact ⟨D, e.thenEmb d, z, hz, lifted_cons ((d.label _).trans ((e.label x).trans hx))
      ((d.label y).trans hy) (d.move _ _ mv) hl⟩

theorem backward {a b : Y} {l : Moves Y} (h : Walk R a b l)
    (B : Frame R) (y : B.T.V) (hy : B.p y = b) :
    ∃ C : Frame R, ∃ e : Emb B C, ∃ x, C.p x = a ∧ Lifted C x (e.f y) l := by
  induction h generalizing B with
  | nil => exact ⟨B, Emb.refl B, y, hy, [], .nil y, rfl⟩
  | @cons a b c l hab _ ih =>
    obtain ⟨C, e, z, hz, hl⟩ := ih B y hy
    obtain ⟨D, d, x, hx, mv⟩ := grow rev stay C z a (hz.symm ▸ rev _ _ hab)
    exact ⟨D, e.thenEmb d, x, hx, lifted_cons hx ((d.label z).trans hz)
      (move_rev mv) (d.lifted hl)⟩

end OMA.DiskLean.G.GE
end
end

section
/-! Construct the spine and then attach the arms. All paths are stored from
the even end, including when that end was the last to be added. -/
noncomputable section
namespace OMA.DiskLean.G.GE

variable {Y : Type} {R : Y → Y → Prop} {D : Comb Y} {m n i j : ℤ}
  {B C : Frame R}

def Interval (D : Comb Y) (B : Frame R) (i j : ℤ) (x y : B.T.V) : Prop :=
  ∃ v, B.p v = D.port i j ∧ Lifted B x v (D.front i j) ∧ Lifted B v y (D.back i j)

structure Spine (n : ℤ) (D : Comb Y) (B : Frame R) (x : ℤ → B.T.V) : Prop where
  label : ∀ i, Site n i → B.p (x i) = D.x i
  path : ∀ i j, Half n i j → Interval D B i j (x i) (x j)

def Arm (D : Comb Y) (B : Frame R) (i : ℤ) (u : Color) (x : B.T.V) : Prop :=
  ∃ y, B.p y = D.leaf i u ∧ Lifted B x y (D.branch i u)

theorem Emb.interval (e : Emb B C) {x y : B.T.V} (h : Interval D B i j x y) :
    Interval D C i j (e.f x) (e.f y) := by
  obtain ⟨v, hv, hf, hb⟩ := h
  exact ⟨e.f v, (e.label v).trans hv, e.lifted hf, e.lifted hb⟩

theorem Emb.spine (e : Emb B C) {x : ℤ → B.T.V} (h : Spine n D B x) :
    Spine n D C (fun i => e.f (x i)) :=
  ⟨fun i hi => (e.label _).trans (h.label i hi), fun i j hij => e.interval (h.path i j hij)⟩

theorem Emb.arm (e : Emb B C) {x : B.T.V} {u : Color} (h : Arm D B i u x) :
    Arm D C i u (e.f x) := by
  obtain ⟨v, hv, hl⟩ := h
  exact ⟨e.f v, (e.label v).trans hv, e.lifted hl⟩

variable (rev : ∀ a b, R a b → R b a) (stay : ∀ a b, R a b → R a a)
  (g : Good m D R)
include rev stay g

theorem next_interval (lo : 0 ≤ n) (hi : n + 1 ≤ m) (x : B.T.V) (hx : B.p x = D.x n) :
    ∃ C : Frame R, ∃ e : Emb B C, ∃ y, C.p y = D.x (n+1) ∧
      (n % 2 = 0 → Interval D C n (n+1) (e.f x) y) ∧
      ((n+1) % 2 = 0 → Interval D C (n+1) n y (e.f x)) := by
  by_cases even : n % 2 = 0
  · have h : Half m n (n+1) := ⟨⟨⟨lo, by omega⟩, ⟨by omega, hi⟩, .inl rfl⟩, even⟩
    obtain ⟨C, e, v, hv, hf⟩ := forward rev stay (g.front _ _ h) B x hx
    obtain ⟨F, d, y, hy, hb⟩ := forward rev stay (g.back _ _ h) C v hv
    exact ⟨F, e.thenEmb d, y, hy, fun _ =>
      ⟨d.f v, (d.label _).trans hv, d.lifted hf, hb⟩, by omega⟩
  · have h : Half m (n+1) n :=
      ⟨⟨⟨by omega, hi⟩, ⟨lo, by omega⟩, .inr (by omega)⟩, by omega⟩
    obtain ⟨C, e, v, hv, hb⟩ := backward rev stay (g.back _ _ h) B x hx
    obtain ⟨F, d, y, hy, hf⟩ := backward rev stay (g.front _ _ h) C v hv
    exact ⟨F, e.thenEmb d, y, hy, fun eq => (even eq).elim, fun _ =>
      ⟨d.f v, (d.label _).trans hv, hf, d.lifted hb⟩⟩

theorem spine_step (lo : 0 ≤ n) (hi : n + 1 ≤ m)
    (prev : ∃ B : Frame R, ∃ x, Spine n D B x) :
    ∃ C : Frame R, ∃ z, Spine (n+1) D C z := by
  obtain ⟨B, x, s⟩ := prev
  obtain ⟨C, e, y, hy, f, b⟩ :=
    next_interval rev stay g lo hi (B := B) (x n) (s.label n ⟨lo, le_rfl⟩)
  let z := fun i => if i ≤ n then e.f (x i) else y
  have old (i) (h : i ≤ n) : z i = e.f (x i) := if_pos h
  have last : z (n+1) = y := if_neg (by omega)
  refine ⟨C, z, ?_, ?_⟩
  · rintro i ⟨hi₀, hi₁⟩
    by_cases h : i ≤ n
    · rw [old i h, e.label, s.label i ⟨hi₀, h⟩]
    · rw [show i = n+1 by omega, last, hy]
  · rintro i j ⟨⟨⟨hi₀, hi₁⟩, ⟨hj₀, hj₁⟩, adj⟩, even⟩
    by_cases h : i ≤ n ∧ j ≤ n
    · rw [old i h.1, old j h.2]
      exact e.interval (s.path i j ⟨⟨⟨hi₀, h.1⟩, ⟨hj₀, h.2⟩, adj⟩, even⟩)
    · rcases show (i = n ∧ j = n+1) ∨ (i = n+1 ∧ j = n) by omega with
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [old _ le_rfl, last]
        exact f even
      · rw [last, old _ le_rfl]
        exact b even

theorem spine (root : R (D.x 0) (D.x 0)) (n : ℕ) (hn : (n : ℤ) ≤ m) :
    ∃ B : Frame R, ∃ x, Spine n D B x := by
  induction n with
  | zero =>
    rw [Nat.cast_zero]
    obtain ⟨B, x, hx⟩ := singleton _ root
    refine ⟨B, fun _ => x, ?_, ?_⟩
    · rintro i ⟨lo, hi⟩
      rw [show i = 0 by omega]
      exact hx
    · rintro i j ⟨⟨⟨_, _⟩, ⟨_, _⟩, _⟩, _⟩
      omega
  | succ n ih =>
    rw [Nat.cast_succ] at hn ⊢
    exact spine_step rev stay g (by omega) hn (ih (by omega))

theorem arms (start : ∃ B : Frame R, ∃ x, Spine m D B x)
    (s : Finset (ℤ × Color)) (valid : ∀ r ∈ s, Site m r.1 ∧ r.1 % 2 = 0) :
    ∃ B : Frame R, ∃ x, Spine m D B x ∧ ∀ r ∈ s, Arm D B r.1 r.2 (x r.1) := by
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨B, x, h⟩ := start
    exact ⟨B, x, h, fun r h => (Finset.notMem_empty r h).elim⟩
  | @insert r s _ ih =>
    obtain ⟨B, x, h, a⟩ := ih (fun q hq => valid q (Finset.mem_insert_of_mem hq))
    obtain ⟨site, even⟩ := valid r (Finset.mem_insert_self _ _)
    obtain ⟨C, e, y, hy, hl⟩ := forward rev stay (g.branch _ r.2 site even)
      B (x r.1) (h.label _ site)
    refine ⟨C, _, e.spine h, ?_⟩
    intro q hq
    rcases Finset.mem_insert.mp hq with rfl | hq
    · exact ⟨y, hy, hl⟩
    · exact e.arm (a q hq)

theorem build (hm : 0 ≤ m) (root : R (D.x 0) (D.x 0)) :
    ∃ B : Frame R, ∃ x, Spine m D B x ∧
      ∀ i u, Site m i → i % 2 = 0 → Arm D B i u (x i) := by
  have start := spine rev stay g root m.toNat (by omega)
  rw [Int.toNat_of_nonneg hm] at start
  let s := (Finset.Icc 0 m).filter (fun i => i % 2 = 0) ×ˢ (Finset.univ : Finset Color)
  have valid (r) (hr : r ∈ s) : Site m r.1 ∧ r.1 % 2 = 0 := by
    obtain ⟨h, e⟩ := Finset.mem_filter.mp (Finset.mem_product.mp hr).1
    exact ⟨Finset.mem_Icc.mp h, e⟩
  obtain ⟨B, x, hs, ha⟩ := arms rev stay g start s valid
  refine ⟨B, x, hs, fun i u hi he => ha (i,u) ?_⟩
  exact Finset.mem_product.mpr
    ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr hi, he⟩, Finset.mem_univ _⟩

end OMA.DiskLean.G.GE
end
end

section
/-! Choose the comb and transport its tests through the vertex labels. -/
noncomputable section
namespace OMA.DiskLean.G
namespace GE

variable {X Y Z : Type} {m i j : ℤ}

/-- Only the data actually used by the comb need lift to the new tree. -/
structure Labels (m : ℤ) (C : Comb Z) (D : Comb Y) (p : Z → Y) : Prop where
  x : ∀ i, Site m i → p (C.x i) = D.x i
  port : ∀ i j, Half m i j → p (C.port i j) = D.port i j
  front : ∀ i j, Half m i j → (C.front i j).map (Prod.map p p) = D.front i j
  back : ∀ i j, Half m i j → (C.back i j).map (Prod.map p p) = D.back i j
  leaf : ∀ i u, Site m i → i % 2 = 0 → p (C.leaf i u) = D.leaf i u
  branch : ∀ i u, Site m i → i % 2 = 0 → (C.branch i u).map (Prod.map p p) = D.branch i u

theorem select {R : Y → Y → Prop} {B : Frame R} {D : Comb Y} {x : ℤ → B.T.V}
    (s : Spine m D B x) (a : ∀ i u, Site m i → i % 2 = 0 → Arm D B i u (x i)) :
    ∃ C : Comb B.T.V, Good m C (Move B.T) ∧ Labels m C D B.p := by
  have : Nonempty B.T.V := ⟨x 0⟩
  have intervals (i j) (h : Half m i j) :
      ∃ v f b, B.p v = D.port i j ∧ Walk (Move B.T) (x i) v f ∧
        f.map (Prod.map B.p B.p) = D.front i j ∧ Walk (Move B.T) v (x j) b ∧
        b.map (Prod.map B.p B.p) = D.back i j := by
    obtain ⟨v, hv, ⟨f, wf, mf⟩, ⟨b, wb, mb⟩⟩ := s.path i j h
    exact ⟨v, f, b, hv, wf, mf, wb, mb⟩
  have branches (i u) (h : Site m i) (he : i % 2 = 0) :
      ∃ y w, B.p y = D.leaf i u ∧ Walk (Move B.T) (x i) y w ∧
        w.map (Prod.map B.p B.p) = D.branch i u := by
    obtain ⟨y, hy, w, hw, mw⟩ := a i u h he
    exact ⟨y, w, hy, hw, mw⟩
  choose! v f b hv wf mf wb mb using intervals
  choose! y w hy hw mw using branches
  exact ⟨⟨x, v, f, b, y, w⟩, ⟨wf, wb, hw⟩, ⟨s.label, hv, mf, mb, hy, mw⟩⟩

theorem map_back (p : Z → Y) (w : Moves Z) :
    (backwards w).map (Prod.map p p) = backwards (w.map (Prod.map p p)) := by
  simp only [backwards, List.map_reverse, List.map_map, Function.comp_def, Prod.map, Prod.swap]

theorem travel_map (p : Z → Y) (f : Y → X) (w : Moves Z) :
    travel (fun z => f (p z)) w = travel f (w.map (Prod.map p p)) := by
  simp only [travel, List.map_map, Function.comp_def, Prod.map]

namespace Labels
variable {C : Comb Z} {D : Comb Y} {p : Z → Y} (L : Labels m C D p)
include L

theorem full (h : Half m i j) :
    (C.full i j).map (Prod.map p p) = D.full i j := by
  rw [Comb.full, List.map_append, L.front _ _ h, L.back _ _ h, Comb.full]

theorem arm (hi : Site m i) (u : Color) :
    (C.arm i u).map (Prod.map p p) = D.arm i u := by
  unfold Comb.arm
  split
  · exact L.branch i u hi ‹_›
  · rfl

theorem y (A : Basic m) (n : Near m i j) : p (C.y m i j) = D.y m i j := by
  have h := A.image i j n
  unfold Comb.y
  split
  · exact L.port _ _ h
  · exact L.x _ h.1.1

theorem rest (A : Basic m) (n : Near m i j) :
    (C.rest m i j).map (Prod.map p p) = D.rest m i j := by
  have h := A.image i j n
  unfold Comb.rest
  split
  · exact L.back _ _ h
  · exact L.full h

theorem cap (A : Basic m) (n : Near m i j) :
    (C.cap m i j).map (Prod.map p p) = D.cap m i j := by
  unfold Comb.cap
  split
  · exact L.front _ _ (A.image i j n)
  · rfl

theorem across (A : Basic m) (n : Near m i j) :
    (C.across m i j).map (Prod.map p p) = D.across m i j := by
  have r : Near m j i := ⟨n.2.1, n.1, by have := n.2.2; omega⟩
  unfold Comb.across
  rw [List.map_append, map_back, L.rest A n, L.rest A r]

theorem link (A : Basic m) (n : Near m i j) (u : Color) :
    (C.link m i j u).map (Prod.map p p) = D.link m i j u := by
  unfold Comb.link
  rw [List.map_append, map_back, L.cap A n, L.arm (A.image i j n).1.1]

end Labels

theorem transfer {C : Comb Z} {D : Comb (X × X)} {p : Z → X × X}
    (L : Labels m C D p) (A : Basic m) (t : Tests m D Prod.fst Prod.snd) :
    Tests m C (fun x => (p x).1) (fun x => (p x).2) := by
  constructor
  · intro i j n
    rw [L.x i n.1, L.y A n]
    exact t.start i j n
  · intro i j h
    rw [travel_map p Prod.snd, travel_map p Prod.fst, L.full h, L.across A h.1]
    exact t.rail i j h
  · intro i j u n
    rw [travel_map p Prod.snd, travel_map p Prod.fst, L.arm n.1, L.link A n]
    exact t.arm i j u n

end GE

theorem realize_comb {X : Type} (m : ℤ) (D : Comb (X × X)) (R : Rel X)
    (A : Basic m) (rev : ∀ p r, R p r → R r p) (stay : ∀ p r, R p r → R p p)
    (g : Good m D R) (root : R (D.x 0) (D.x 0)) (t : Tests m D Prod.fst Prod.snd) :
    ∃ T : Tree, Plain T ∧ ∃ (C : Comb T.V) (p : T.V → X × X),
      Good m C (Move T) ∧ (∀ x y, Step T.g x y → R (p x) (p y)) ∧
      Tests m C (fun x => (p x).1) (fun x => (p x).2) ∧
      ∀ u, p (C.leaf 0 u) = D.leaf 0 u := by
  obtain ⟨B, x, s, a⟩ := GE.build rev stay g A.size.1.le root
  obtain ⟨C, good, L⟩ := GE.select s a
  exact ⟨B.T, B.plain, C, B.p, good, B.send, GE.transfer L A t,
    fun u => L.leaf 0 u ⟨le_rfl, A.size.1.le⟩ rfl⟩

end OMA.DiskLean.G
end
end

section
/-! The word induction. Each new interval starts at its even mark, crosses
one old rail, makes its two link trips and ends on the cut middle rail. -/
noncomputable section
namespace OMA.DiskLean.G
namespace Double

variable {X Y : Type}

theorem join {M : X → X → Prop} {x y z : X} {a b : Moves X}
    (ha : Walk M x y a) (hb : Walk M y z b) : Walk M x z (a ++ b) := by
  induction ha with
  | nil => exact hb
  | cons e _ ih => exact .cons e (ih hb)

theorem backJoin (a b : Moves X) :
    backwards (a ++ b) = backwards b ++ backwards a := by
  simp [backwards]

theorem backBack (a : Moves X) : backwards (backwards a) = a := by
  induction a with
  | nil => rfl
  | cons p a ih =>
    obtain ⟨x,y⟩ := p
    have eq : backwards ((x,y)::a) = backwards a ++ [(y,x)] := by simp [backwards]
    rw [eq, backJoin, ih]
    rfl

theorem revWalk {M : X → X → Prop} (rev : ∀ p r, M p r → M r p)
    {x y : X} {a : Moves X} (w : Walk M x y a) : Walk M y x (backwards a) := by
  induction w with
  | nil => exact .nil _
  | @cons x y z a e _ ih =>
    have eq : backwards ((x,y)::a) = backwards a ++ [(y,x)] := by simp [backwards]
    rw [eq]
    exact join ih (.cons (rev _ _ e) (.nil _))

theorem mapJoin (f : X → Y) (a b : Moves X) :
    travel f (a ++ b) = travel f a ++ travel f b := by simp [travel]

theorem mapBack (f : X → Y) (a : Moves X) :
    travel f (backwards a) = backwards (travel f a) := by
  induction a with
  | nil => rfl
  | cons p a ih =>
    obtain ⟨x,y⟩ := p
    change travel f (backwards ([(x,y)] ++ a)) = backwards (travel f ([(x,y)] ++ a))
    rw [backJoin, mapJoin, ih, mapJoin, backJoin]
    by_cases e : f x = f y
    · simp [backwards, travel, e]
    · simp [backwards, travel, e, Ne.symm e]

def dest (x : X) (w : Moves X) : X := w.foldl (fun _ p => p.2) x

theorem endpoint {M : X → X → Prop} {x y : X} {a : Moves X}
    (w : Walk M x y a) : dest x a = y := by
  induction w with
  | nil => rfl
  | cons _ _ ih => exact ih

theorem mappedEndpoint {M : X → X → Prop} {x y : X} {a : Moves X}
    (f : X → Y) (w : Walk M x y a) : dest (f x) (travel f a) = f y := by
  induction w with
  | nil => rfl
  | @cons x y z a _ _ ih =>
    by_cases e : f x = f y
    · simpa [travel, e] using ih
    · simpa [dest, travel, e] using ih

variable {m k l i j : ℤ} {C : Comb X} {R : Rel X}

theorem flip (a : Near m i j) : Near m j i := by
  unfold Near Site at *
  omega

theorem midFlip (m i j : ℤ) : mid m i j = mid m j i := by
  unfold mid
  rw [add_comm]

theorem zeroNear (a : Near m i j) (z : i = 0) : j = 1 := by
  unfold Near Site at *
  omega

theorem which (a : Near m i j) : Half m i j ∨ Half m j i := by
  have b := flip a
  have d := a.2.2
  by_cases e : i % 2 = 0
  · exact .inl ⟨a,e⟩
  · exact .inr ⟨b,by omega⟩

theorem opp (_a : Near m k l) : 2 * mid m k l - h m k = h m l := by
  unfold mid h
  omega

theorem oddNonfix (A : Basic m) (a : Half m k l) : h m l ≠ l := by
  have := A.odd _ _ a
  unfold h
  omega

/- The two detours are attached at their common tips. -/
def trail (P : Pieces m C R) (i v w : ℤ) (u : Color) :=
  P.detour v i u ++ (backwards (P.detour v w u) ++ P.part v w)

def tail (P : Pieces m C R) (k l : ℤ) :=
  trail P (base m k) (via m k l) (via m (2*l-k) l) (hue k l)

def doubled (P : Pieces m C R) : Comb (X × X) where
  x k := if k % 2 = 0 then C.start m (base m k) (nbr m (base m k))
    else P.center (via m (k-1) k) (via m (k+1) k)
  port k l := P.stop (base m k) (via m k l)
  front k l := P.left (base m k) (via m k l)
  back k l := P.right (base m k) (via m k l) ++ tail P k l
  leaf k u := C.finish m (base m k) u
  branch k u := P.detour (base m k) (nbr m (base m k)) u

variable (A : Indices m) (P : Pieces m C R)
include A

theorem baseNbr (s : Site (2*m) k) (e : k % 2 = 0) :
    Near m (base m k) (nbr m (base m k)) :=
  A.old.neighbor _ (A.site _ s e)

theorem nbrEq (a : Half (2*m) k l) (z : base m k = 0) :
    nbr m (base m k) = via m k l :=
  (zeroNear (baseNbr A a.1.1 a.2) z).trans (zeroNear (A.first _ _ a) z).symm

theorem evenX (a : Half (2*m) k l) :
    (doubled P).x k = C.start m (base m k) (via m k l) := by
  simp only [doubled, if_pos a.2]
  by_cases z : base m k = 0
  · rw [nbrEq A a z]
  · have n := mt (A.fixed _ a.1.1 a.2).1.mp z
    simp [Comb.start, Comb.y, n]

theorem oddX (a : Half (2*m) k l) :
    (doubled P).x l = P.center (via m k l) (via m (2*l-k) l) := by
  have no : l % 2 ≠ 0 := by have := A.new.odd _ _ a; omega
  simp only [doubled, if_neg no]
  rcases a.1.2.2 with e | e
  · rw [show l-1 = k by omega, show l+1 = 2*l-k by omega]
  · rw [show l+1 = k by omega, show l-1 = 2*l-k by omega]
    exact (P.same _ _ (A.second _ _ a)).symm

theorem good (rev : ∀ p r, R p r → R r p) : Good (2*m) (doubled P) R := by
  constructor
  · intro k l a
    rw [evenX A P a]
    exact P.wl _ _ (A.first _ _ a)
  · intro k l a
    rw [oddX A P a]
    have b := A.first _ _ a
    have c := A.second _ _ a
    exact join (P.wr _ _ b) (join (P.link _ _ _ (flip b)).walk
      (join (revWalk rev (P.link _ _ _ c).walk) (P.wp _ _ c)))
  · intro k u s e
    simp only [doubled, if_pos e]
    exact (P.link _ _ _ (baseNbr A s e)).walk

theorem root : R ((doubled P).x 0) ((doubled P).x 0) := by
  have s : Site (2*m) 0 := by have := A.old.size.1; unfold Site; omega
  exact P.start _ _ (baseNbr A s rfl)

theorem tips (u : Color) : (doubled P).leaf 0 u = (C.leaf 0 u, C.leaf 0 (rot u)) := by
  have e : h m 0 = 0 := by have := A.old.size.1; unfold h; omega
  simp [doubled, A.origin, Comb.finish, e, Comb.tip]

/- The beginning of the comparison path is special only at the two fixed
indices. Use the actual endpoint of the projected prefix at these indices. -/
omit A in
theorem stopFst {M : X → X → Prop} (g : Good m C M) (a : Half m i j) (z : i = 0) :
    (P.stop i j).1 = C.port i j := by
  have b := mappedEndpoint Prod.fst (P.wl _ _ a.1)
  rw [P.fl _ _ a.1, if_pos z] at b
  exact b.symm.trans (endpoint (g.front _ _ a))

omit A in
theorem evenFst (e : k % 2 = 0) : ((doubled P).x k).1 = C.x (base m k) := by
  simp only [doubled, if_pos e, Comb.start]

theorem evenStart {M : X → X → Prop} (g : Good m C M) (a : Half (2*m) k l) :
    ((doubled P).x k).2 = ((doubled P).y (2*m) k l).1 := by
  obtain ⟨fo, fn, bh⟩ := A.fixed _ a.1.1 a.2
  rw [evenX A P a]
  change C.y m (base m k) (via m k l) = _
  unfold Comb.y
  by_cases e : base m k = 0
  · rw [if_pos (fo.mpr e), if_pos (fn.mpr e)]
    change _ = (P.stop (base m (h (2*m) k)) (via m (h (2*m) k) (mid (2*m) k l))).1
    rw [bh, A.turn1 _ _ a]
    exact (stopFst P g (A.old.image _ _ (A.first _ _ a)) ((fo.mpr e).trans e)).symm
  · rw [if_neg (mt fo.mp e), if_neg (mt fn.mp e), evenFst P (A.new.image _ _ a.1).2, bh]

theorem oddStart (a : Half (2*m) k l) :
    ((doubled P).x l).2 = ((doubled P).y (2*m) l k).1 := by
  rw [oddX A P a, P.value _ _ (A.second _ _ a), Comb.y, if_neg (oddNonfix A.new a),
    evenFst P (A.new.image _ _ (flip a.1)).2, A.middle _ _ a]

theorem fstArm (s : Site (2*m) k) (e : k % 2 = 0) (u : Color) :
    travel Prod.fst ((doubled P).arm k u) = C.arm (base m k) u := by
  rw [Comb.arm, if_pos e]
  exact (P.link _ _ _ (baseNbr A s e)).fst

theorem sndArm (a : Half (2*m) k l) (u : Color) :
    travel Prod.snd ((doubled P).arm k u) = C.link m (base m k) (via m k l) u := by
  rw [Comb.arm, if_pos a.2]
  refine (P.link _ _ _ (baseNbr A a.1.1 a.2)).snd.trans ?_
  by_cases z : base m k = 0
  · rw [nbrEq A a z]
  · have n := mt (A.fixed _ a.1.1 a.2).1.mp z
    simp [Comb.link, Comb.cap, n]

theorem fstCap (a : Half (2*m) k l) :
    travel Prod.fst ((doubled P).cap (2*m) k l) = C.cap m (base m k) (via m k l) := by
  obtain ⟨fo, fn, bh⟩ := A.fixed _ a.1.1 a.2
  unfold Comb.cap
  by_cases e : base m k = 0
  · rw [if_pos (fo.mpr e), if_pos (fn.mpr e)]
    change travel Prod.fst (P.left _ _) = _
    rw [P.fl _ _ (A.first _ _ (A.new.image _ _ a.1)), bh, A.turn1 _ _ a,
      if_pos ((fo.mpr e).trans e)]
  · rw [if_neg (mt fo.mp e), if_neg (mt fn.mp e)]
    rfl

theorem evenLink (a : Half (2*m) k l) (u : Color) :
    travel Prod.snd ((doubled P).arm k u) =
      travel Prod.fst ((doubled P).link (2*m) k l u) := by
  have b := A.new.image _ _ a.1
  rw [sndArm A P a, Comb.link, Comb.link, mapJoin, mapBack, fstCap A P a,
    fstArm A P b.1.1 b.2, (A.fixed _ a.1.1 a.2).2.2]

theorem oddLink (a : Half (2*m) k l) (u : Color) :
    travel Prod.snd ((doubled P).arm l u) =
      travel Prod.fst ((doubled P).link (2*m) l k u) := by
  have b := A.new.image _ _ (flip a.1)
  have hl : l % 2 ≠ 0 := by have := A.new.odd _ _ a; omega
  have ho := A.old.odd _ _ (A.old.image _ _ (A.second _ _ a))
  rw [Comb.link, Comb.cap, if_neg (oddNonfix A.new a), mapJoin,
    fstArm A P b.1.1 b.2, A.middle _ _ a, Comb.arm, if_neg hl, Comb.arm, if_neg (by omega)]
  rfl

omit A

/- Both projections have the same excursion, with the same color. -/
def trip (a : Moves X) := a ++ backwards a

theorem revTrip (a : Moves X) : backwards (trip a) = trip a := by
  rw [trip, backJoin, backBack]

theorem fill (C : Comb X) (m i j : ℤ) :
    C.cap m i j ++ C.rest m i j = C.full (h m i) (mid m i j) := by
  unfold Comb.cap Comb.rest
  split <;> rfl

theorem reassemble (a b c d e f : Moves X) :
    (a ++ backwards b) ++ ((backwards c ++ d) ++ (backwards (backwards e ++ d) ++ f)) =
    a ++ backwards (c ++ b) ++ trip d ++ (e ++ f) := by
  simp only [backJoin, backBack, trip, List.append_assoc]

def target (C : Comb X) (m i v w : ℤ) (u : Color) :=
  C.rest m i v ++ backwards (C.full (h m v) (mid m i v)) ++
    trip (C.arm (h m v) (rot u)) ++ C.full (h m v) (mid m v w)


def extra (P : Pieces m C R) (v w : ℤ) (u : Color) :=
  trip (C.arm v u) ++ travel Prod.fst (P.part v w)

theorem fstTrail {i v w : ℤ} (a : Near m i v) (b : Near m v w) (u : Color) :
    travel Prod.fst (trail P i v w u) = extra P v w u := by
  unfold trail extra trip
  rw [mapJoin, mapJoin, mapBack, (P.link _ _ _ (flip a)).fst,
    (P.link _ _ _ b).fst, List.append_assoc]

theorem sndWord {i v w : ℤ} (a : Near m i v) (b : Near m v w) (u : Color) :
    travel Prod.snd ((P.left i v ++ P.right i v) ++ trail P i v w u) =
      target C m i v w u := by
  rw [mapJoin, P.outer _ _ a, trail, mapJoin, mapJoin, mapBack,
    (P.link _ _ _ (flip a)).snd, (P.link _ _ _ b).snd, P.sp _ _ b,
    Comb.across, Comb.link, Comb.link, reassemble, fill, fill, midFlip m v i]
  rfl

theorem fstOuter {i v : ℤ} (a : Near m i v) :
    travel Prod.fst (P.left i v ++ P.right i v) = C.rail i v := by
  rw [mapJoin, P.fl _ _ a, P.fr _ _ a]
  by_cases e : i = 0
  · rw [if_pos e, if_pos e, Comb.rail, if_pos (by omega)]
    rfl
  · rw [if_neg e, if_neg e, List.nil_append]

theorem fullWord (k l : ℤ) :
    (doubled P).full k l = (P.left (base m k) (via m k l) ++
      P.right (base m k) (via m k l)) ++ tail P k l := by
  rw [List.append_assoc]
  rfl

include A

theorem sndFull (a : Half (2*m) k l) :
    travel Prod.snd ((doubled P).full k l) =
      target C m (base m k) (via m k l) (via m (2*l-k) l) (hue k l) := by
  rw [fullWord]
  exact sndWord P (A.first _ _ a) (A.second _ _ a) _

theorem fstTail (a : Half (2*m) k l) :
    travel Prod.fst (tail P k l) =
      extra P (via m k l) (via m (2*l-k) l) (hue k l) :=
  fstTrail P (A.first _ _ a) (A.second _ _ a) _

theorem fstFull (a : Half (2*m) k l) :
    travel Prod.fst ((doubled P).full k l) = C.rail (base m k) (via m k l) ++
      extra P (via m k l) (via m (2*l-k) l) (hue k l) := by
  rw [fullWord, mapJoin, fstOuter P (A.first _ _ a), fstTail A P a]

theorem fstBack (a : Half (2*m) k l) (z : base m k = 0) :
    travel Prod.fst ((doubled P).back k l) = C.back (base m k) (via m k l) ++
      extra P (via m k l) (via m (2*l-k) l) (hue k l) := by
  change travel Prod.fst (P.right (base m k) (via m k l) ++ tail P k l) = _
  rw [mapJoin, P.fr _ _ (A.first _ _ a), if_pos z, fstTail A P a]

theorem firstRest (a : Half (2*m) k l) :
    travel Prod.fst ((doubled P).rest (2*m) k l) =
      C.rest m (base m k) (via m k l) ++
      travel Prod.fst (P.part (mid m (base m k) (via m k l)) (h m (via m k l))) := by
  have b := A.new.image _ _ a.1
  have c := A.old.image _ _ (A.first _ _ a)
  have odd : mid m (base m k) (via m k l) % 2 ≠ 0 := by
    have := A.old.odd _ _ c
    omega
  obtain ⟨fo, fn, bh⟩ := A.fixed _ a.1.1 a.2
  unfold Comb.rest
  by_cases e : base m k = 0
  · rw [if_pos (fo.mpr e), if_pos (fn.mpr e),
      fstBack A P b (bh.trans ((fo.mpr e).trans e)), opp a.1, bh, A.turn1 _ _ a, A.turn2 _ _ a,
      extra, Comb.arm, if_neg odd]
    rfl
  · rw [if_neg (mt fo.mp e), if_neg (mt fn.mp e), fstFull A P b,
      opp a.1, bh, A.turn1 _ _ a, A.turn2 _ _ a, Comb.rail, if_pos c.2,
      extra, Comb.arm, if_neg odd]
    rfl

theorem lastRest (a : Half (2*m) k l) :
    travel Prod.fst ((doubled P).rest (2*m) l k) =
      backwards (C.full (h m (via m k l)) (mid m (via m k l) (via m (2*l-k) l))) ++
      extra P (h m (via m k l)) (mid m (base m k) (via m k l)) (rot (hue k l)) := by
  have b := A.new.image _ _ (flip a.1)
  have c := A.old.image _ _ (A.second _ _ a)
  have odd : mid m (via m k l) (via m (2*l-k) l) % 2 ≠ 0 := by
    have := A.old.odd _ _ c
    omega
  rw [Comb.rest, if_neg (oddNonfix A.new a), fstFull A P b, opp (flip a.1),
    midFlip (2*m) l k, A.middle _ _ a, A.turn1 _ _ a, A.turn2 _ _ a, A.color _ _ a,
    Comb.rail, if_neg odd]


omit A in
theorem meet {a b r : Moves X} (s t p : Moves X) (e : a ++ backwards b = backwards r) :
    (s ++ a) ++ backwards (backwards t ++ (trip p ++ b)) =
      s ++ backwards r ++ trip p ++ t := by
  rw [backJoin, backJoin, backBack, revTrip, ← e]
  simp only [List.append_assoc]

theorem railTest (a : Half (2*m) k l) :
    travel Prod.snd ((doubled P).full k l) =
      travel Prod.fst ((doubled P).across (2*m) k l) := by
  have c := A.old.image _ _ (A.first _ _ a)
  have otherSide := A.old.image _ _ (flip (A.first _ _ a))
  rw [midFlip] at otherSide
  have d := P.fp _ _ (flip otherSide.1)
  have odd : mid m (base m k) (via m k l) % 2 ≠ 0 := by
    have := A.old.odd _ _ c
    omega
  rw [Comb.rail, if_neg odd] at d
  rw [sndFull A P a, Comb.across, mapJoin, mapBack, firstRest A P a, lastRest A P a,
    extra, target]
  exact (meet _ _ _ d).symm

theorem tests {M : X → X → Prop} (g : Good m C M) :
    Tests (2*m) (doubled P) Prod.fst Prod.snd := by
  constructor
  · intro k l a
    rcases which a with e | e
    · exact evenStart A P g e
    · exact oddStart A P e
  · exact fun _ _ a => railTest A P a
  · intro k l u a
    rcases which a with e | e
    · exact evenLink A P e u
    · exact oddLink A P e u

end Double

theorem double_comb {X : Type} (m : ℤ) (C : Comb X) (R : Rel X)
    (A : Indices m) {M : X → X → Prop} (gC : Good m C M)
    (rev : ∀ p r, R p r → R r p) (P : Pieces m C R) :
    ∃ D : Comb (X × X), Good (2*m) D R ∧ R (D.x 0) (D.x 0) ∧
      Tests (2*m) D Prod.fst Prod.snd ∧
      ∀ u, D.leaf 0 u = (C.leaf 0 u, C.leaf 0 (rot u)) :=
  ⟨Double.doubled P, Double.good A P rev, Double.root A P,
    Double.tests A P gC, Double.tips A P⟩

end OMA.DiskLean.G
end
end

section
/-! A finite stage includes a plan for the next pair of projections. The
seed plan enforces separation. Every later plan enforces the square with
the preceding pair of projections. -/
noncomputable section
namespace OMA.DiskLean
namespace G

/- On a joint move, Legal.tag ensures that the two prescriptions coincide. -/
def inheritTag (S : Station) (p r : S.T.V × S.T.V) : ℕ := by
  classical
  exact if p.1 = r.1 then S.k p.2 r.2 + 1 else S.k p.1 r.1

theorem inherit_sym (S : Station) (p r : S.T.V × S.T.V) :
    inheritTag S p r = inheritTag S r p := by
  unfold inheritTag
  rw [eq_comm (a := p.1), S.sym p.2, S.sym p.1]

theorem inherit_send (S : Station) (p r : S.T.V × S.T.V)
    (w : ∃ i, Transmit S p r i) : Transmit S p r (inheritTag S p r) := by
  obtain ⟨i, a, b, h₁, h₂⟩ := w
  refine ⟨a, b, fun h => if_neg h, fun h => ?_⟩
  unfold inheritTag
  split
  · rfl
  · rename_i h'
    exact (h₁ h').symm.trans (h₂ h)

/-- Cut the old walks, double the labeled comb, realize its labels on a fresh
tree and synchronize its word tests for the next stage. -/
theorem advance (s : Stage) : Nonempty (Rise s) := by
  obtain ⟨R, L, P⟩ := s.ready
  have A := index_facts s.S.m s.S.size
  obtain ⟨U⟩ := cut_plans s.S R A.old L.rev P
  obtain ⟨D, g, z, t, d⟩ := double_comb _ _ R A s.S.good L.rev U
  obtain ⟨T, pl, C, p, good, hr, tests, tip⟩ :=
    realize_comb _ D R A.new L.rev L.stay g z t
  let W : Station := ⟨T, pl, fun x y => inheritTag s.S (p x) (p y),
    fun x y => inherit_sym s.S (p x) (p y), _, A.new.size, C, good⟩
  have o : Over s.S W p := ⟨fun x y e =>
    inherit_send s.S _ _ (L.tag _ _ (hr x y e)), fun u => (tip u).trans (d u)⟩
  exact ⟨W, p, o, fun x y e => L.extra _ _ (hr x y e),
    match_tests s.S W p A.new o tests⟩

def climb (s : Stage) (up : ∀ v, Rise v) : ℕ → Stage :=
  Nat.rec s (fun _ v => (up v).next)

theorem edge_step (T : Tree) (e : T.E) : Step T.g (T.g.src e) (T.g.dst e) :=
  Or.inr ⟨e, Or.inl ⟨rfl, rfl⟩⟩

theorem edge_tag (S : Station) (x y : S.T.V) (d i : ℕ)
    (h : x ≠ y → i = S.k x y + d) :
    MatchTag S.T.g (fun e => S.k (S.T.g.src e) (S.T.g.dst e)) d i x y := by
  intro e he
  rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact h (S.plain e)
  · have he := h (S.plain e).symm
    rw [S.sym] at he
    exact he

/- The second projection adds one to the tip color, so the sequence of
marker tapes must subtract one at each successive index. -/
def spin : ℕ → Color := Nat.rec 0 (fun _ u => u - 1)

theorem spin_rot (i : ℕ) : rot (spin (i+1)) = spin i := by
  change spin i - 1 + 1 = spin i
  exact sub_add_cancel _ _

end G

open G in
/-- The infinite ladder, its edge tags and the marker tapes on the three tips. -/
theorem exists_marked_ladder : ∃ L : Ladder, Nonempty (Tags L) ∧ Nonempty (Markers L) := by
  obtain ⟨S, hS⟩ := seed_ready
  let up : ∀ v, Rise v := fun v => Classical.choice (advance v)
  let s := climb ⟨S, separate, hS⟩ up
  let r := fun n => up (s n)
  let T := fun n => (s n).S.T
  let p : ∀ n, (T (n+1)).V → (T n).V × (T n).V := fun n => (r n).p
  have send := fun (n : ℕ) (e : (T (n+1)).E) =>
    (r n).above.send _ _ (edge_step _ e)
  let L : Ladder := {
    T := T
    a := fun n x => (p n x).1
    b := fun n x => (p n x).2
    sa := fun n e => (send n e).1
    sb := fun n e => (send n e).2.1
    square := fun n x => (r (n+1)).extra x x (Or.inl rfl)
    apart := ⟨fun x => ((r 0).extra x x (Or.inl rfl)).1,
      fun e => ((r 0).extra _ _ (edge_step _ e)).2⟩ }
  refine ⟨L, ⟨⟨fun n e => (s n).S.k ((T n).g.src e) ((T n).g.dst e), ?_, ?_⟩⟩,
    ⟨⟨fun i n => (s n).S.C.leaf 0 (spin i), ?_, ?_⟩⟩⟩
  · exact fun n e => edge_tag (s n).S _ _ _ _ (send n e).2.2.1
  · exact fun n e => edge_tag (s n).S _ _ _ _ (send n e).2.2.2
  · intro i
    funext n
    exact congrArg Prod.fst ((r n).above.tips (spin i))
  · intro i
    funext n
    have eq := congrArg Prod.snd ((r n).above.tips (spin (i+1)))
    change _ = (s n).S.C.leaf 0 (rot (spin (i+1))) at eq
    rw [spin_rot] at eq
    exact eq

end OMA.DiskLean
end
end

section
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_3332.main) := by
  intro h
  obtain ⟨p⟩ := OMA.DiskLean.counterexample OMA.DiskLean.exists_marked_ladder
  have comm : p.a ∘ p.b = p.b ∘ p.a := funext p.square
  obtain ⟨x, hx⟩ := h p.a p.b p.ca p.cb comm
  exact p.diff x hx

end

