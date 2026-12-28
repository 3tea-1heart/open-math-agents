import OMAReductions.R_opg_caccetta_haggkvist_conjecture_R1_H2_R2_H1_R2_H1_R2_H1_R1

/-!
# Directed triangles for sign matrices of order at most 10

Source: https://www.openproblemgarden.org/op/caccetta_haggkvist_conjecture
Credit: L. Caccetta and R. Häggkvist for the conjecture. The proof uses
the upstream reduction's inverse_nonnegative_submatrix theorem.

This is the positive-vector form of the order-ten argument from my
PR #389807. In this branch M x = 1 with x positive
already gives the strictly positive image used in the minimization.
Consequently the triangle-free assumption is impossible even before
using the condition on opposite vertices of a four-cycle.

If a counterexample exists, choose one of minimum order for the weaker
condition that some positive vector is sent to a strictly positive vector.
Maximize its arcs. The principal submatrix theorem, by minimality, now
gives both the row and column inequalities in Core. A large outdegree
can be put at vertex zero. This argument can reduce the order and does
not preserve parity, so we check every order from one through 10.

The numbers below encode a finite case split. Each 16-bit instruction
records an operation and up to three vertex indices or other arguments.
The soundness lemmas handle forced arcs, exclusions, swaps fixing the root,
and integer linear combinations of rows or columns. At a split both children
are required. Each subtree is checked by kernel reduction. The procedure
used to find the instructions plays no role in the proof.
-/

namespace SmallCyclic

open Finset
open scoped Classical

variable {V W : Type} [Fintype V] [Fintype W]

noncomputable def entry (G : V → V → Prop) (i j : V) : ℝ :=
  (if i = j then 1 else 0) + (if G i j then 3 else 0) - 1

def back (G : V → V → Prop) : V → V → Prop := fun i j => G j i

def view (G : V → V → Prop) (e : W ≃ V) : W → W → Prop :=
  fun i j => G (e i) (e j)

omit [Fintype V] in
theorem entry_back (G : V → V → Prop) (i j : V) :
    entry (back G) i j = entry G j i := by
  by_cases h : i = j
  · subst j
    rfl
  · by_cases t : G j i <;> simp [entry, back, h, Ne.symm h, t]

omit [Fintype V] [Fintype W] in
theorem entry_view (G : V → V → Prop) (e : W ≃ V) (i j : W) :
    entry (view G e) i j = entry G (e i) (e j) := by
  by_cases h : G (e i) (e j) <;> simp [entry, view, h]

def NoCut (G : V → V → Prop) : Prop :=
  ∀ x : V → ℝ, (∀ j, ∑ i, x i * entry G i j ≤ 0) → ∀ i, x i ≤ 0

theorem NoCut.view {G : V → V → Prop} (hg : NoCut G) (e : W ≃ V) :
    NoCut (view G e) := by
  intro x hx i
  have hh (j : V) : ∑ k, x (e.symm k) * entry G k j ≤ 0 := by
    obtain ⟨l, rfl⟩ := e.surjective j
    rw [← Equiv.sum_comp e (fun k => x (e.symm k) * entry G k (e l))]
    simpa only [entry_view, e.symm_apply_apply] using hx l
  simpa using hg (fun k => x (e.symm k)) hh (e i)

structure Safe (G : V → V → Prop) : Prop where
  ori : ∀ i j, G i j → ¬ G j i
  tri : ∀ i j k, G i j → G j k → ¬ G k i

structure Core (G : V → V → Prop) : Prop extends Safe G where
  sat : ∀ i j, i ≠ j → ¬ G i j → ¬ G j i → ∃ k, G i k ∧ G k j
  rows : NoCut G
  cols : NoCut (back G)

variable {G : V → V → Prop}

omit [Fintype V] in
theorem Safe.loop (a : Safe G) (i : V) : ¬ G i i := fun h => a.ori i i h h

theorem Core.reverse (a : Core G) : Core (back G) where
  ori i j := a.ori j i
  tri i j k h f := a.tri k j i f h
  sat i j hij h f := by
    obtain ⟨k, p, q⟩ := a.sat j i hij.symm h f
    exact ⟨k, q, p⟩
  rows := a.cols
  cols := a.rows

theorem Core.rename (a : Core G) (e : W ≃ V) : Core (view G e) where
  ori i j := a.ori _ _
  tri i j k := a.tri _ _ _
  sat i j hij h f := by
    obtain ⟨k, p, q⟩ := a.sat (e i) (e j) (fun q => hij (e.injective q)) h f
    exact ⟨e.symm k, by simpa [view] using p, by simpa [view] using q⟩
  rows := a.rows.view e
  cols := a.cols.view e

theorem Core.exclusive (a : Core G) {i j : V} (h : G i j) :
    ∃ k, G j k ∧ ¬ G i k := by
  by_contra! hx
  have ne : i ≠ j := by rintro rfl; exact a.loop _ h
  have cmp (k : V) : entry G j k ≤ entry G i k := by
    by_cases h₁ : k = i
    · subst k
      norm_num [entry, ne.symm, a.ori _ _ h, a.loop]
    by_cases h₂ : k = j
    · subst k
      norm_num [entry, ne, h, a.loop]
    by_cases t : G j k
    · simp [entry, Ne.symm h₁, Ne.symm h₂, t, hx k t]
    by_cases q : G i k <;> norm_num [entry, Ne.symm h₁, Ne.symm h₂, t, q]
  let w : V → ℝ := fun l => (if j = l then 1 else 0) - (if i = l then 1 else 0)
  have bad := a.rows w (by
    intro k
    simpa [w, sub_mul, ite_mul, sum_sub_distrib] using sub_nonpos.mpr (cmp k)) j
  norm_num [w, ne] at bad

theorem Core.square (a : Core G) {i j : V} (h : G i j) :
    ∃ k l, G j k ∧ G k l ∧ G l i := by
  obtain ⟨k, p, q⟩ := a.exclusive h
  have ne : k ≠ i := by rintro rfl; exact a.ori _ _ h p
  obtain ⟨l, r, t⟩ := a.sat k i ne (a.tri i j k h p) q
  exact ⟨k, l, p, r, t⟩

noncomputable def deg (G : V → V → Prop) (i : V) :=
  ∑ j, if G i j then (1 : ℕ) else 0

theorem deg_view (G : V → V → Prop) (e : W ≃ V) (i : W) :
    deg (view G e) i = deg G (e i) := by
  have h := Equiv.sum_comp e (fun j => if G (e i) j then (1 : ℕ) else 0)
  unfold deg
  rw [← h]
  exact sum_congr rfl fun j _ => by by_cases t : G (e i) (e j) <;> simp [view, t]

theorem Core.high [Nonempty V] (a : Core G) :
    ∃ i, Fintype.card V ≤ 3 * deg G i := by
  by_contra! h
  let v := Classical.arbitrary V
  have hh (i : V) : ∑ j, (1 : ℝ) * entry (back G) j i ≤ 0 := by
    have r : 3 * deg G i + 1 ≤ Fintype.card V := h i
    have rr : 3 * (deg G i : ℝ) + 1 ≤ (Fintype.card V : ℝ) := by exact_mod_cast r
    simp only [one_mul, entry_back]
    simp [← sum_filter, deg, entry, sum_sub_distrib, sum_add_distrib] at rr ⊢
    linarith
  have bad := a.cols (fun _ => 1) hh v
  norm_num at bad

end SmallCyclic

namespace SmallCyclic

open Finset
open scoped Classical Matrix

variable {V : Type} [Fintype V] {G : V → V → Prop}

noncomputable def signMat (G : V → V → Prop) : Matrix V V ℝ :=
  Matrix.of (entry G)

def Positive (G : V → V → Prop) : Prop :=
  ∃ x : V → ℝ, (∀ i, 0 < x i) ∧ ∀ i, 0 < (signMat G *ᵥ x) i

def Maximal (G : V → V → Prop) : Prop :=
  ∀ i j, i ≠ j → ¬ G i j → ¬ G j i → ∃ k, G i k ∧ G k j

omit [Fintype V] in
theorem Safe.enlarge (s : Safe G) {i j : V} (ne : i ≠ j) (no : ¬ G i j)
    (nop : ¬ ∃ k, G i k ∧ G k j) :
    Safe (fun a b => G a b ∨ (a = j ∧ b = i)) where
  ori a b h f := by
    rcases h with h | ⟨rfl, rfl⟩ <;> rcases f with f | ⟨e, r⟩
    · exact s.ori a b h f
    · exact no (r ▸ e ▸ h)
    · exact no f
    · exact ne e
  tri a b c h f t := by
    rcases h with h | ⟨rfl, rfl⟩ <;> rcases f with f | ⟨u,v⟩ <;> rcases t with t | ⟨r,l⟩
    · exact s.tri a b c h f t
    · exact nop ⟨b, by simpa [l] using h, by simpa [r] using f⟩
    · exact nop ⟨a, by simpa [v] using t, by simpa [u] using h⟩
    · exact ne (v.symm.trans r)
    · exact nop ⟨c, f, t⟩
    · exact ne l.symm
    · exact ne u
    · exact ne u

theorem Positive.mono (g : Positive G) {H : V → V → Prop}
    (inc : ∀ i j, G i j → H i j) : Positive H := by
  obtain ⟨x, hx, hp⟩ := g
  refine ⟨x, hx, fun i => (hp i).trans_le ?_⟩
  change (∑ j, entry G i j * x j) ≤ ∑ j, entry H i j * x j
  refine sum_le_sum fun j _ => mul_le_mul_of_nonneg_right ?_ (hx j).le
  by_cases t : G i j
  · simp [entry, t, inc _ _ t]
  by_cases k : H i j <;> simp [entry, t, k]

noncomputable def gaps (G : V → V → Prop) : Finset (V × V) :=
  univ.filter fun a => ¬ G a.1 a.2

theorem saturate (s : Safe G) (x : Positive G) :
    ∃ H : V → V → Prop, Safe H ∧ Positive H ∧ Maximal H := by
  let P (m : ℕ) := ∃ H : V → V → Prop, Safe H ∧ Positive H ∧ (gaps H).card = m
  have ex : ∃ m, P m := ⟨_, G, s, x, rfl⟩
  obtain ⟨H, a, b, hc⟩ := Nat.find_spec ex
  refine ⟨H, a, b, ?_⟩
  intro i j ne ij ji
  by_contra n
  let K := fun u v => H u v ∨ (u = j ∧ v = i)
  have hK : Safe K := a.enlarge ne ij n
  have bK : Positive K := b.mono fun _ _ h => Or.inl h
  have hsub : gaps K ⊂ gaps H := by
    refine ⟨fun p hp => ?_, fun h => ?_⟩
    · simp [gaps, K] at hp ⊢
      exact hp.1
    · have hp := h (show (j, i) ∈ gaps H by simp [gaps, ji])
      simp [gaps, K] at hp
  have lt := card_lt_card hsub
  rw [hc] at lt
  exact (Nat.find_min ex lt) ⟨K, hK, bK, rfl⟩

def Principal : Prop :=
  ∀ (I : Type) [Fintype I] [Nonempty I] (M : Matrix I I ℝ),
    (∃ x : I → ℝ, (∀ i, 0 < x i) ∧ ∀ i, 0 < (M *ᵥ x) i) →
    ∃ (J : Type) (_inst : Fintype J) (_ : Nonempty J) (_deq : DecidableEq J) (e : J ↪ I),
      IsUnit (M.submatrix e e) ∧ ∀ i j, 0 ≤ (M.submatrix e e)⁻¹ i j

theorem of_inverse [DecidableEq V] (M : Matrix V V ℝ)
    (same : ∀ i j, M i j = entry G i j) (unit : IsUnit M)
    (pos : ∀ i j, 0 ≤ M⁻¹ i j) : Positive G ∧ NoCut G ∧ NoCut (back G) := by
  have mat : signMat G = M := by ext i j; exact (same i j).symm
  have hdet := M.isUnit_iff_isUnit_det.mp unit
  have u := Matrix.mul_nonsing_inv M hdet
  have v := Matrix.nonsing_inv_mul M hdet
  refine ⟨⟨M⁻¹ *ᵥ (fun _ => 1), ?_, ?_⟩, ?_, ?_⟩
  · intro i
    have some : ∃ j, 0 < M⁻¹ i j := by
      by_contra! h
      have e (j) : M⁻¹ i j = 0 := (h j).antisymm (pos i j)
      have hh : (M⁻¹ * M) i i = 1 := by rw [v, Matrix.one_apply_eq]
      simp [Matrix.mul_apply, e] at hh
    obtain ⟨j, hj⟩ := some
    change 0 < ∑ k, M⁻¹ i k * 1
    exact sum_pos' (fun k _ => by simpa using pos i k) ⟨j, mem_univ _, by simpa using hj⟩
  · intro i
    rw [mat, Matrix.mulVec_mulVec, u, Matrix.one_mulVec]
    exact zero_lt_one
  · intro x hx i
    have h (j) : (x ᵥ* M) j ≤ 0 := by
      change ∑ k, x k * M k j ≤ 0
      simpa only [same] using hx j
    have e : x ᵥ* M ᵥ* M⁻¹ = x := by rw [Matrix.vecMul_vecMul, u, Matrix.vecMul_one]
    have hn : (x ᵥ* M ᵥ* M⁻¹) i ≤ 0 := sum_nonpos fun j _ =>
      mul_nonpos_of_nonpos_of_nonneg (h j) (pos j i)
    rwa [e] at hn
  · intro x hx i
    have h (j) : (M *ᵥ x) j ≤ 0 := by
      change ∑ k, M j k * x k ≤ 0
      simpa only [entry_back, same, mul_comm] using hx j
    have e : M⁻¹ *ᵥ M *ᵥ x = x := by rw [Matrix.mulVec_mulVec, v, Matrix.one_mulVec]
    have hn : (M⁻¹ *ᵥ M *ᵥ x) i ≤ 0 := sum_nonpos fun j _ =>
      mul_nonpos_of_nonneg_of_nonpos (pos i j) (h j)
    rwa [e] at hn

def Bad (m : ℕ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (_ : Nonempty I) (R : I → I → Prop),
    Fintype.card I = m ∧ Safe R ∧ Positive R

theorem critical [Nonempty V] (p : Principal) (s : Safe G) (x : Positive G) :
    ∃ (I : Type) (_ : Fintype I) (_ : Nonempty I) (R : I → I → Prop),
      Fintype.card I ≤ Fintype.card V ∧ Core R := by
  have orig : Bad (Fintype.card V) := ⟨V, inferInstance, inferInstance, G, rfl, s, x⟩
  have ex : ∃ m, Bad m := ⟨_, orig⟩
  obtain ⟨I, fi, ni, R, eq, a, b⟩ := Nat.find_spec ex
  obtain ⟨T, c, d, h⟩ := saturate a b
  obtain ⟨J, fj, nj, dj, e, u, t⟩ := p I (signMat T) d
  let Q : J → J → Prop := fun i j => T (e i) (e j)
  have safe : Safe Q := ⟨fun i j => c.ori _ _, fun i j k => c.tri _ _ _⟩
  have mat (i j : J) : (signMat T).submatrix e e i j = entry Q i j := by
    change entry T (e i) (e j) = entry Q i j
    by_cases he : T (e i) (e j) <;> simp [entry, Q, he]
  obtain ⟨rich, row, col⟩ := of_inverse _ mat u t
  have claim : Bad (Fintype.card J) := ⟨J, fj, nj, Q, rfl, safe, rich⟩
  have le : Fintype.card I ≤ Fintype.card J := eq ▸ Nat.find_min' ex claim
  have rev := Fintype.card_le_of_embedding e
  have sur := ((Fintype.bijective_iff_injective_and_card e).mpr
    ⟨e.injective, rev.antisymm le⟩).2
  refine ⟨J, fj, nj, Q, rev.trans (eq.le.trans (Nat.find_min' ex orig)), safe, ?_, row, col⟩
  intro i j ne ij ji
  obtain ⟨k, hk, fk⟩ := h (e i) (e j) (fun r => ne (e.injective r)) ij ji
  obtain ⟨l, rfl⟩ := sur k
  exact ⟨l, hk, fk⟩

end SmallCyclic

namespace SmallCyclic

open Finset
open scoped Classical Matrix

def Excluded (m : ℕ) : Prop :=
  ∀ (G : Fin m → Fin m → Prop) (r : Fin m), r.val = 0 → Core G → m ≤ 3 * deg G r → False

theorem wrap (p : Principal) {d : ℕ} (endcases : ∀ m, 1 ≤ m → m ≤ d → Excluded m)
    {I : Type} [Fintype I] [Nonempty I] [DecidableEq I] (M : Matrix I I ℝ)
    (card : Fintype.card I ≤ d)
    (diag : ∀ i, M i i = 0) (off : ∀ i j, i ≠ j → M i j = -1 ∨ M i j = 2)
    (ori : ∀ i j, 0 < M i j → M j i ≤ 0) (x : I → ℝ)
    (hx : ∀ i, 0 < x i) (hx1 : M *ᵥ x = fun _ => 1) :
    ∃ a b c, 0 < M a b ∧ 0 < M b c ∧ 0 < M c a := by
  by_contra no
  let G := fun i j => 0 < M i j
  have mat (i j : I) : M i j = entry G i j := by
    by_cases h : i = j
    · subst j
      norm_num [entry, G, diag]
    rcases off i j h with y | y <;> norm_num [entry, G, y, h]
  have good : Safe G := ⟨fun i j e => not_lt.mpr (ori i j e),
    fun i j k e f t => no ⟨i, j, k, e, f, t⟩⟩
  have rich : Positive G := by
    have hm : signMat G = M := by
      ext i j
      exact (mat i j).symm
    refine ⟨x, hx, fun i => ?_⟩
    rw [hm, hx1]
    exact zero_lt_one
  obtain ⟨J, fj, nj, R, le, a⟩ := critical p good rich
  obtain ⟨u, hu⟩ := a.high
  let r : Fin (Fintype.card J) := ⟨0, Fintype.card_pos⟩
  let e := (Fintype.equivFin J).symm
  let f := e.trans (Equiv.swap (e r) u)
  have eq : f r = u := Equiv.swap_apply_left _ _
  exact endcases _ Fintype.card_pos (le.trans card) _ r rfl (a.rename f)
    (by rw [deg_view, eq]; exact hu)

end SmallCyclic

namespace SmallCyclic

/-- Ten rows of ten bits, with stride 16. -/
def flag (i : Nat) := 1 <<< i
def spanBits (n : Nat) := flag n - 1
def atPos (i j : Nat) := 16 * i + j
def arcBit (i j : Nat) := flag (atPos i j)
def cell (w i j : Nat) := w.testBit (atPos i j)
def lane (w i : Nat) := (w >>> (16 * i)) &&& 1023
def columnMask : Nat := 0x1000100010001000100010001000100010001
def spread (w : Nat) := (w * 0x8001000200040008001000200040008001) &&& columnMask
def dropBits (x y : Nat) := x ^^^ (x &&& y)
def band (i j : Nat) := (spanBits (j+1-i)) <<< i

/-- Required arcs, excluded arcs, and the corresponding facts in the reverse graph. -/
structure Box where
  p : Nat
  b : Nat
  r : Nat
  t : Nat

def blank : Box := ⟨0,0,0,0⟩
def Box.rev (s : Box) : Box := ⟨s.r, s.t, s.p, s.b⟩

def avail (n w i : Nat) := dropBits (spanBits n) (lane w i ||| flag i)
def forbidBlock (s : Box) (i m : Nat) : Box :=
  ⟨s.p, s.b ||| (m <<< (16 * i)), s.r, s.t ||| (spread m <<< i)⟩

/-- Insert i → j, exclude its reverse, and rule out every directed triangle
whose two known sides are the new arc and an old arc. -/
def includeArc (s : Box) (i j : Nat) : Box :=
  let a := lane s.r i
  let b := lane s.p j
  ⟨s.p ||| arcBit i j,
   s.b ||| arcBit j i ||| (a <<< (16 * j)) ||| (spread b <<< i),
   s.r ||| arcBit j i,
   s.t ||| arcBit i j ||| (b <<< (16 * i)) ||| (spread a <<< j)⟩

def sumN (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | t+1 => sumN f t + f t

def every (f : Nat → Bool) : Nat → Bool
  | 0 => true
  | t+1 => f t && every f t

def countBits (x n : Nat) := sumN (fun i => if x.testBit i then 1 else 0) n

def digit (z w i : Nat) := (z >>> ((w+1)*i)) &&& spanBits (w+1)
def plusW (z w i : Nat) :=
  let v := digit z w i
  bif v.testBit 0 then 0 else v / 2
def minusW (z w i : Nat) :=
  let v := digit z w i
  bif v.testBit 0 then v / 2 else 0

/-- Check a signed combination of rows using upper and lower arc bounds. -/
def weigh (n : Nat) (s : Box) (p q : Nat → Nat) (i : Nat) : Bool :=
  let a := sumN p n
  let b := sumN q n
  (decide (i < n) && decide (q i < p i)) &&
    every (fun j =>
      let can := avail n s.t j
      let req := lane s.r j
      decide (3 * sumN (fun u => if can.testBit u then p u else 0) n + p j + b ≤
        3 * sumN (fun u => if req.testBit u then q u else 0) n + q j + a)) n

def sameLines (w i j : Nat) : Bool :=
  (lane w i == lane w j) && (((w >>> i) &&& columnMask) == ((w >>> j) &&& columnMask))
def twins (s : Box) (j k : Nat) : Bool :=
  sameLines s.p j k && sameLines s.b j k && sameLines s.r j k && sameLines s.t j k

inductive Action where
  | stuck
  | done
  | move (s : Box)
  | split (s t : Box)

def Action.rev : Action → Action
  | stuck => stuck
  | done => done
  | move s => move s.rev
  | split s t => split s.rev t.rev

def privateMask (n : Nat) (s : Box) (i j : Nat) :=
  dropBits (avail n s.b j) (lane s.p i ||| flag i)
def routeMask (n : Nat) (s : Box) (i j : Nat) :=
  avail n s.b i &&& avail n s.t j

def absentStep (n : Nat) (s : Box) (i j : Nat) : Action :=
  bif privateMask n s i j == 0 then .move (forbidBlock s i (flag j)) else .stuck
def distinctStep (n : Nat) (s : Box) (i j k : Nat) : Action :=
  bif cell s.p i j && (privateMask n s i j == flag k)
  then .move (forbidBlock (includeArc s j k) i (flag k)) else .stuck
def directStep (n : Nat) (s : Box) (i j : Nat) : Action :=
  bif (i != j) && cell s.b j i && (routeMask n s i j == 0)
  then .move (includeArc s i j) else .stuck
def returnStep (n : Nat) (s : Box) (i j : Nat) : Action :=
  bif (i != j) && cell s.b i j && (routeMask n s i j == 0)
  then .move (includeArc s j i) else .stuck
def pathStep (n : Nat) (s : Box) (i j k : Nat) : Action :=
  bif (i != j) && cell s.b i j && cell s.b j i && (routeMask n s i j == flag k)
  then .move (includeArc (includeArc s i k) k j) else .stuck

/-- For interchangeable labels j through k, one representative suffices
in the branch with at least one arc from i to this interval. -/
def splitStep (s : Box) (i j k : Nat) : Action :=
  bif (j == k) || (decide (0 < j) && decide (j ≤ k) && !(band j k).testBit i &&
    every (fun v => twins s j (j+v)) (k+1-j))
  then .split (includeArc s i j) (forbidBlock s i (band j k)) else .stuck

def smallStep (n : Nat) (s : Box) (op i j k : Nat) : Action :=
  match op with
  | 0 => bif cell s.p i j && cell s.b i j then .done else .stuck
  | 1 => bif decide (3 * countBits (avail n s.b 0) n < n) then .done else .stuck
  | 2 => absentStep n s i j
  | 3 => (absentStep n s.rev i j).rev
  | 4 => distinctStep n s i j k
  | 5 => (distinctStep n s.rev i j k).rev
  | 6 => directStep n s i j
  | 7 => returnStep n s i j
  | 8 => pathStep n s i j k
  | 11 => splitStep s i j j
  | 12 => splitStep s i j k
  | 13 => (splitStep s.rev i j k).rev
  | _ => .stuck

def action (n : Nat) (s : Box) (z : Nat) : Action :=
  let op := z % 16
  let i := (z >>> 4) % 16
  let j := (z >>> 8) % 16
  let k := (z >>> 12) % 16
  bif (op == 9) || (op == 10) then
    let w := z >>> 16
    bif weigh n (bif op == 9 then s else s.rev) (plusW w j) (minusW w j) i
    then .done else .stuck
  else bif decide (i < n) && decide (j < n) && decide (k < n)
  then smallStep n s op i j k else .stuck

/-- The tree is stored from the low end of z. A branch carries a 16-bit
word count for its left subtree. The recursion has an independent depth bound. -/
def replay (n : Nat) : Nat → Box → Nat → Bool
  | 0, _, _ => false
  | d+1, s, z =>
    match action n s z with
    | .done => true
    | .stuck => false
    | .move u => replay n d u (z >>> 16)
    | .split u v =>
      let w := 16 * ((z >>> 16) % 65536)
      let body := z >>> 32
      replay n d u (body &&& spanBits w) && replay n d v (body >>> w)

end SmallCyclic

namespace SmallCyclic

theorem flag_bit (i j : Nat) : (flag i).testBit j = true ↔ i = j := by
  simp [flag, Nat.one_shiftLeft, Nat.testBit_two_pow]

theorem span_bit (n j : Nat) : (spanBits n).testBit j = true ↔ j < n := by
  simp [spanBits, flag, Nat.one_shiftLeft, Nat.testBit_two_pow_sub_one]

theorem band_bit (i j k : Nat) : (band i j).testBit k = true ↔ i ≤ k ∧ k ≤ j := by
  simp only [band, Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq, span_bit]
  omega

theorem drop_bit (x y k : Nat) :
    (dropBits x y).testBit k = true ↔ x.testBit k = true ∧ ¬ y.testBit k = true := by
  simp only [dropBits, Nat.testBit_xor, Nat.testBit_and]
  cases x.testBit k <;> cases y.testBit k <;> decide

theorem lane_bound (w i : Nat) : lane w i < 1024 :=
  Nat.lt_succ_of_le (Nat.and_le_right (n := w >>> (16*i)) (m := 1023))

theorem lane_bit (w i j : Nat) (hj : j < 10) :
    (lane w i).testBit j = cell w i j := by
  have a : (1023 : Nat).testBit j = true := (span_bit 10 j).mpr hj
  simp [lane, cell, atPos, Nat.testBit_and, Nat.testBit_shiftRight, a]

theorem avail_bit (n w i j : Nat) (hj : j < 10) :
    (avail n w i).testBit j = true ↔ j < n ∧ ¬ cell w i j = true ∧ i ≠ j := by
  simp only [avail, drop_bit, span_bit, Nat.testBit_or, Bool.or_eq_true, flag_bit,
    lane_bit _ _ _ hj]
  exact and_congr_right' not_or

theorem arc_bit (i j a b : Nat) (hj : j < 10) (hb : b < 10) :
    cell (arcBit i j) a b = true ↔ a = i ∧ b = j := by
  simp only [cell, arcBit, flag_bit, atPos]
  omega

theorem row_bit (x i a b : Nat) (hx : x < 1024) (hb : b < 10) :
    cell (x <<< (16 * i)) a b = true ↔ a = i ∧ x.testBit b = true := by
  simp only [cell, atPos, Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq]
  by_cases h : a = i
  · subst a
    simp
  by_cases f : a < i
  · have c : ¬16*a+b ≥ 16*i := by omega
    simp [c, h]
  have lt : x < 2 ^ (16*a+b-16*i) := by
    apply Nat.lt_of_lt_of_le hx
    exact Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 10 ≤ 16*a+b-16*i)
  simp [h, Nat.testBit_lt_two_pow lt]

set_option maxRecDepth 6000 in
set_option maxHeartbeats 3000000 in
theorem spread_check : ∀ x : Fin 1024, ∀ a : Fin 10,
    (spread x.val).testBit (16*a.val) = x.val.testBit a.val := by
  decide +kernel

set_option maxRecDepth 2048 in
theorem columns_check : ∀ a b j : Fin 10,
    (columnMask <<< j.val).testBit (16*a.val+b.val) = decide (b.val = j.val) := by
  decide +kernel

theorem column_bit (x j a b : Nat) (hx : x < 1024) (hj : j < 10)
    (ha : a < 10) (hb : b < 10) :
    cell (spread x <<< j) a b = true ↔ b = j ∧ x.testBit a = true := by
  unfold cell atPos
  by_cases h : b = j
  · subst b
    have e : (spread x).testBit (16*a) = x.testBit a :=
      spread_check ⟨x,hx⟩ ⟨a,ha⟩
    simp [Nat.testBit_shiftLeft, e]
  have q : (columnMask <<< j).testBit (16*a+b) = decide (b = j) :=
    columns_check ⟨a,ha⟩ ⟨b,hb⟩ ⟨j,hj⟩
  rw [Nat.testBit_shiftLeft] at q
  simp only [h, decide_false] at q
  rw [Nat.testBit_shiftLeft, Bool.and_eq_true]
  refine ⟨fun e => ?_, fun e => False.elim (h e.1)⟩
  have z := (Bool.and_eq_true _ _).mp (Nat.testBit_and _ _ _ ▸ e.2 :
    ((x * 0x8001000200040008001000200040008001).testBit (16*a+b-j) && columnMask.testBit (16*a+b-j)) = true)
  rw [e.1, z.2] at q
  contradiction

theorem some_bit {x i : Nat} (h : x.testBit i = true) : x ≠ 0 := by
  rintro rfl
  simp at h

theorem band_bound {i j : Nat} (hi : i ≤ j) (hj : j < 10) : band i j < 1024 := by
  have h : spanBits (j+1-i) < 2^(j+1-i) := by
    unfold spanBits flag
    rw [Nat.one_shiftLeft]
    exact Nat.sub_lt (Nat.two_pow_pos _) (by decide)
  have e := Nat.mul_lt_mul_of_pos_right h (Nat.two_pow_pos i)
  rw [← Nat.pow_add, Nat.sub_add_cancel (by omega : i ≤ j+1)] at e
  unfold band
  rw [Nat.shiftLeft_eq]
  exact Nat.lt_of_lt_of_le e (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : j+1 ≤ 10))

theorem flag_bound {i : Nat} (hi : i < 10) : flag i < 1024 := by
  rw [flag, Nat.one_shiftLeft]
  exact Nat.pow_lt_pow_right (by decide : 1 < 2) hi

end SmallCyclic

namespace SmallCyclic

variable {n : Nat} {G : Fin n → Fin n → Prop} {s : Box}

structure Fits (G : Fin n → Fin n → Prop) (s : Box) : Prop where
  yes : ∀ i j : Fin n, cell s.p i.val j.val = true → G i j
  no : ∀ i j : Fin n, cell s.b i.val j.val = true → ¬ G i j
  revYes : ∀ i j : Fin n, cell s.r i.val j.val = true → G j i
  revNo : ∀ i j : Fin n, cell s.t i.val j.val = true → ¬ G j i

theorem fits_blank (G : Fin n → Fin n → Prop) : Fits G blank := by
  constructor <;> intro i j <;> simp [blank, cell]

theorem Fits.rev (f : Fits G s) : Fits (back G) s.rev :=
  ⟨f.revYes, f.revNo, f.yes, f.no⟩

theorem Fits.available (f : Fits G s) (hn : n ≤ 10) (g : Safe G)
    {i j : Fin n} (a : G i j) : (avail n s.b i.val).testBit j.val = true := by
  rw [avail_bit _ _ _ _ (j.isLt.trans_le hn)]
  exact ⟨j.isLt, fun h => f.no i j h a,
    fun h => g.loop j (Fin.ext h ▸ a)⟩

theorem cell_or (x y i j : Nat) :
    cell (x ||| y) i j = true ↔ cell x i j = true ∨ cell y i j = true := by
  simp [cell, Nat.testBit_or]

theorem Fits.block (f : Fits G s) (hn : n ≤ 10)
    (i : Fin n) {m : Nat} (b : m < 1024)
    (h : ∀ j : Fin n, m.testBit j.val = true → ¬ G i j) :
    Fits G (forbidBlock s i.val m) := by
  have small (x : Fin n) := x.isLt.trans_le hn
  refine ⟨f.yes, ?_, f.revYes, ?_⟩
  · intro u v a
    simp only [forbidBlock, cell_or, row_bit _ _ _ _ b (small v), Fin.val_inj] at a
    rcases a with a | ⟨rfl, a⟩
    · exact f.no u v a
    · exact h v a
  · intro u v a
    simp only [forbidBlock, cell_or, column_bit _ _ _ _ b (small i) (small u) (small v),
      Fin.val_inj] at a
    rcases a with a | ⟨rfl, a⟩
    · exact f.revNo u v a
    · exact h u a

theorem Fits.ban (f : Fits G s) (hn : n ≤ 10)
    {i j : Fin n} (h : ¬ G i j) :
    Fits G (forbidBlock s i.val (flag j.val)) := by
  apply f.block hn i (flag_bound (j.isLt.trans_le hn))
  intro v hv
  have := Fin.ext (flag_bit _ _ |>.mp hv) (n := n)
  exact this ▸ h

theorem Fits.insert (f : Fits G s) (hn : n ≤ 10) (g : Safe G)
    {i j : Fin n} (h : G i j) : Fits G (includeArc s i.val j.val) := by
  have sm (x : Fin n) := x.isLt.trans_le hn
  constructor
  · intro a b t
    simp only [includeArc, cell_or, arc_bit _ _ _ _ (sm j) (sm b), Fin.val_inj] at t
    rcases t with t | ⟨rfl,rfl⟩
    · exact f.yes _ _ t
    · exact h
  · intro a b t
    simp only [includeArc, cell_or, arc_bit _ _ _ _ (sm i) (sm b),
      row_bit _ _ _ _ (lane_bound _ _) (sm b),
      column_bit _ _ _ _ (lane_bound _ _) (sm i) (sm a) (sm b),
      lane_bit _ _ _ (sm a), lane_bit _ _ _ (sm b), Fin.val_inj] at t
    rcases t with ((t | ⟨rfl,rfl⟩) | ⟨rfl,t⟩) | ⟨rfl,t⟩
    · exact f.no _ _ t
    · exact g.ori _ _ h
    · exact g.tri _ _ _ (f.revYes _ _ t) h
    · exact g.tri _ _ _ h (f.yes _ _ t)
  · intro a b t
    simp only [includeArc, cell_or, arc_bit _ _ _ _ (sm i) (sm b), Fin.val_inj] at t
    rcases t with t | ⟨rfl,rfl⟩
    · exact f.revYes _ _ t
    · exact h
  · intro a b t
    simp only [includeArc, cell_or, arc_bit _ _ _ _ (sm j) (sm b),
      row_bit _ _ _ _ (lane_bound _ _) (sm b),
      column_bit _ _ _ _ (lane_bound _ _) (sm j) (sm a) (sm b),
      lane_bit _ _ _ (sm a), lane_bit _ _ _ (sm b), Fin.val_inj] at t
    rcases t with ((t | ⟨rfl,rfl⟩) | ⟨rfl,t⟩) | ⟨rfl,t⟩
    · exact f.revNo _ _ t
    · exact g.ori _ _ h
    · exact g.tri _ _ _ h (f.yes _ _ t)
    · exact g.tri _ _ _ (f.revYes _ _ t) h

theorem Fits.exclusive (f : Fits G s) (hn : n ≤ 10) (g : Core G)
    {i j : Fin n} (h : G i j) :
    ∃ k : Fin n, (privateMask n s i.val j.val).testBit k.val = true ∧ G j k ∧ ¬G i k := by
  obtain ⟨k, p, q⟩ := g.exclusive h
  refine ⟨k, ?_, p, q⟩
  simp only [privateMask, drop_bit, Nat.testBit_or, Bool.or_eq_true,
    lane_bit _ _ _ (k.isLt.trans_le hn), flag_bit]
  refine ⟨f.available hn g.toSafe p, ?_⟩
  rintro (t|t)
  · exact q (f.yes _ _ t)
  · exact g.ori _ _ h (show G j i by rw [Fin.ext t]; exact p)

theorem Fits.route (f : Fits G s) (hn : n ≤ 10) (g : Core G)
    {i j : Fin n} (ne : i.val ≠ j.val) (h : ¬ G i j) (b : ¬G j i) :
    ∃ k : Fin n, (routeMask n s i.val j.val).testBit k.val = true ∧ G i k ∧ G k j := by
  obtain ⟨k, p, q⟩ := g.sat i j (fun e => ne (congrArg Fin.val e)) h b
  refine ⟨k, ?_, p, q⟩
  rw [routeMask, Nat.testBit_and, Bool.and_eq_true]
  exact ⟨f.available hn g.toSafe p, f.rev.available hn g.reverse.toSafe q⟩

end SmallCyclic

namespace SmallCyclic

variable {n : Nat} {G : Fin n → Fin n → Prop} {s : Box}

theorem every_spec {f : Nat → Bool} {m : Nat} (h : every f m = true) :
    ∀ i < m, f i = true := by
  induction m with
  | zero => intro i hi; omega
  | succ m ih =>
    rw [every, Bool.and_eq_true] at h
    intro i hi
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with e | e
    · exact e.symm ▸ h.1
    · exact ih h.2 i e

theorem when_swap {α : Type} {i j : Fin n} {f : Fin n → α}
    (h : f i = f j) (k : Fin n) : f (Equiv.swap i j k) = f k := by
  by_cases e : k = i
  · subst k
    rw [Equiv.swap_apply_left]
    exact h.symm
  by_cases d : k = j
  · subst k
    rw [Equiv.swap_apply_right]
    exact h
  rw [Equiv.swap_apply_of_ne_of_ne e d]

theorem same_cell (hn : n ≤ 10) {w : Nat} {i j : Fin n}
    (h : sameLines w i.val j.val = true) (a b : Fin n) :
    cell w (Equiv.swap i j a).val (Equiv.swap i j b).val = cell w a.val b.val := by
  simp only [sameLines, Bool.and_eq_true, beq_iff_eq] at h
  have row (k : Fin n) : cell w i.val k.val = cell w j.val k.val := by
    have l := k.isLt.trans_le hn
    rw [← lane_bit _ _ _ l, ← lane_bit _ j.val _ l, h.1]
  have col (k : Fin n) : cell w k.val i.val = cell w k.val j.val := by
    have yes : columnMask.testBit (16*k.val) = true := by
      have a := columns_check ⟨k.val,k.isLt.trans_le hn⟩ ⟨0,by decide⟩ ⟨0,by decide⟩
      simpa using a
    have z := congrArg (fun x => Nat.testBit x (16*k.val)) h.2
    simp only [Nat.testBit_and, yes, Bool.and_true, Nat.testBit_shiftRight] at z
    simpa only [cell, atPos, Nat.add_comm] using z
  exact (when_swap (f := fun t => cell w t.val (Equiv.swap i j b).val)
    (i := i) (j := j) (row _) a).trans
    (when_swap (f := fun t => cell w a.val t.val) (i := i) (j := j) (col _) b)

theorem Fits.swap (f : Fits G s) (hn : n ≤ 10) {i j : Fin n}
    (h : twins s i.val j.val = true) : Fits (view G (Equiv.swap i j)) s := by
  simp only [twins, Bool.and_eq_true] at h
  constructor
  · intro a b v
    apply f.yes
    exact (same_cell hn h.1.1.1 a b).trans v
  · intro a b v
    apply f.no
    exact (same_cell hn h.1.1.2 a b).trans v
  · intro a b v
    apply f.revYes
    exact (same_cell hn h.1.2 a b).trans v
  · intro a b v
    apply f.revNo
    exact (same_cell hn h.2 a b).trans v

/-- A step either makes no assertion, or keeps at least one compatible graph.
The distinguished vertex r is fixed by all allowed relabellings. -/
def Lives (G : Fin n → Fin n → Prop) (r : Fin n) : Action → Prop
  | .stuck => True
  | .done => False
  | .move s => Fits G s
  | .split s t => (∃ e : Fin n ≃ Fin n, e r = r ∧ Fits (view G e) s) ∨ Fits G t

theorem Lives.rev {a : Action} {r : Fin n}
    (f : Lives (back G) r a) : Lives G r a.rev := by
  cases a with
  | done => exact f
  | stuck => trivial
  | move s => exact Fits.rev f
  | split s t =>
    rw [Lives] at f
    rw [Action.rev, Lives]
    rcases f with ⟨e, h, k⟩ | u
    · exact Or.inl ⟨e, h, k.rev⟩
    · exact Or.inr u.rev

theorem Fits.branch (f : Fits G s) (hn : n ≤ 10) (g : Core G)
    {r : Fin n} (hr : r.val = 0) (i j k : Fin n) :
    Lives G r (splitStep s i.val j.val k.val) := by
  simp only [splitStep, Bool.cond_eq_ite, Bool.or_eq_true, Bool.and_eq_true,
    Bool.not_eq_true', beq_iff_eq, decide_eq_true_eq]
  split
  case isFalse => trivial
  next h =>
    have hjk : j.val ≤ k.val := h.elim (fun eq => eq.le) (fun t => t.1.1.2)
    rw [Lives]
    by_cases edge : ∃ a : Fin n, (band j.val k.val).testBit a.val = true ∧ G i a
    · obtain ⟨a, ha, ga⟩ := edge
      rcases h with eq | ⟨⟨⟨pos,_⟩, out⟩, ok⟩
      · rw [band_bit] at ha
        have e : j = a := Fin.ext (by omega)
        exact Or.inl ⟨Equiv.refl _, rfl, f.insert hn g.toSafe (show G i j by rwa [e])⟩
      have mem := (band_bit _ _ _).mp ha
      have sub : a.val - j.val < k.val+1-j.val := by omega
      have tw := every_spec ok _ sub
      rw [Nat.add_sub_of_le mem.1] at tw
      have e := f.swap hn (i := j) (j := a) tw
      have ine : i.val < j.val ∨ k.val < i.val := by
        have nq : ¬ (band j.val k.val).testBit i.val = true := by simp [out]
        rw [band_bit] at nq
        omega
      have fixr : Equiv.swap j a r = r := Equiv.swap_apply_of_ne_of_ne
        (fun t => by have := congrArg Fin.val t; omega)
        (fun t => by have := congrArg Fin.val t; omega)
      have fixi : Equiv.swap j a i = i := Equiv.swap_apply_of_ne_of_ne
        (fun t => by have := congrArg Fin.val t; omega)
        (fun t => by have := congrArg Fin.val t; omega)
      have seen : view G (Equiv.swap j a) i j := by
        rw [view, fixi, Equiv.swap_apply_left]
        exact ga
      exact Or.inl ⟨_, fixr, e.insert hn (g.rename _).toSafe seen⟩
    · exact Or.inr (f.block hn i (band_bound hjk (k.isLt.trans_le hn))
        (fun j h a => edge ⟨j,h,a⟩))

end SmallCyclic

namespace SmallCyclic

open Finset
open scoped Classical

variable {n : Nat} {G : Fin n → Fin n → Prop} {s : Box}

theorem sumN_spec (f : Nat → Nat) (n : Nat) :
    sumN f n = ∑ i : Fin n, f i.val := by
  induction n with
  | zero => simp [sumN]
  | succ n ih =>
    rw [sumN, ih, Fin.sum_univ_castSucc]
    rfl

theorem Fits.cap (f : Fits G s) (hn : n ≤ 10) (g : Core G)
    {r : Fin n} (hr : r.val = 0) :
    deg G r ≤ countBits (avail n s.b 0) n := by
  rw [deg, countBits, sumN_spec]
  refine sum_le_sum fun i _ => ?_
  by_cases hi : G r i
  · have k := f.available hn g.toSafe hi
    rw [hr] at k
    simp [hi, k]
  · simp [hi]

noncomputable def onCol (G : Fin n → Fin n → Prop) (p : Nat → Nat) (j : Fin n) :=
  ∑ i : Fin n, if G i j then p i.val else 0

theorem linear (G : Fin n → Fin n → Prop) (p : Nat → Nat) (j : Fin n) :
    (∑ i : Fin n, (p i.val : ℝ) * entry G i j) =
    (p j.val : ℝ) + 3 * (onCol G p j : ℝ) - (sumN p n : ℝ) := by
  let f (i : Fin n) : ℝ := if i = j then (p j.val : ℝ) else 0
  calc
    _ = ∑ i : Fin n, (f i + 3 * ((if G i j then p i.val else 0 : Nat) : ℝ) -
        (p i.val : ℝ)) := by
      refine sum_congr rfl fun i _ => ?_
      by_cases he : i = j
      · subst i
        by_cases h : G j j <;> simp [f, entry, h]
        ring
      · by_cases h : G i j <;> simp [f, entry, h, he]
        ring
    _ = _ := by
      rw [sum_sub_distrib, sum_add_distrib, ← mul_sum, sumN_spec, onCol]
      simp [f]

theorem Fits.contradiction (f : Fits G s) (hn : n ≤ 10) (g : Core G)
    {p q : Nat → Nat} {i : Nat} (h : weigh n s p q i = true) : False := by
  simp only [weigh, Bool.and_eq_true, decide_eq_true_eq] at h
  have cols (j : Fin n) :
      3 * onCol G p j + p j.val + sumN q n ≤
      3 * onCol G q j + q j.val + sumN p n := by
    have H := every_spec h.2 j.val j.isLt
    simp only [decide_eq_true_eq] at H
    have a : onCol G p j ≤
        sumN (fun u => if (avail n s.t j.val).testBit u then p u else 0) n := by
      rw [sumN_spec, onCol]
      refine sum_le_sum fun u _ => ?_
      by_cases ht : G u j
      · have hk := f.rev.available hn g.reverse.toSafe (i := j) (j := u) ht
        change (avail n s.t j.val).testBit u.val = true at hk
        simp [ht, hk]
      · simp [ht]
    have b : sumN (fun u => if (lane s.r j.val).testBit u then q u else 0) n ≤
        onCol G q j := by
      rw [sumN_spec, onCol]
      refine sum_le_sum fun u _ => ?_
      rw [lane_bit _ _ _ (u.isLt.trans_le hn)]
      by_cases ht : cell s.r j.val u.val = true
      · simp [ht, f.revYes _ _ ht]
      · simp [ht]
    exact (Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_left 3 a) _) _).trans
      (H.trans (Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_left 3 b) _) _))
  let w (k : Fin n) : ℝ := p k.val - (q k.val : ℝ)
  have no := g.rows w (by
    intro j
    simp only [w, sub_mul, sum_sub_distrib, linear]
    have z : 3 * (onCol G p j : ℝ) + p j.val + sumN q n ≤
        3 * (onCol G q j : ℝ) + q j.val + sumN p n := by exact_mod_cast cols j
    linarith) ⟨i,h.1.1⟩
  have yes : (q i : ℝ) < p i := by exact_mod_cast h.1.2
  exact (sub_pos.mpr yes).not_ge no

end SmallCyclic

namespace SmallCyclic

variable {n : Nat} {G : Fin n → Fin n → Prop} {s : Box}

theorem Fits.absent (f : Fits G s) (hn : n ≤ 10) (g : Core G)
    (r i j : Fin n) : Lives G r (absentStep n s i.val j.val) := by
  simp only [absentStep, Bool.cond_eq_ite, beq_iff_eq]
  split
  · rename_i e
    rw [Lives]
    apply f.ban hn (i := i) (j := j)
    intro t
    obtain ⟨k, b, _⟩ := f.exclusive hn g t
    exact some_bit b e
  · trivial

theorem Fits.distinct (f : Fits G s) (hn : n ≤ 10) (g : Core G)
    (r i j k : Fin n) : Lives G r (distinctStep n s i.val j.val k.val) := by
  simp only [distinctStep, Bool.cond_eq_ite, Bool.and_eq_true, beq_iff_eq]
  split
  · rename_i e
    obtain ⟨l, b, y, z⟩ := f.exclusive hn g (f.yes i j e.1)
    rw [e.2, flag_bit] at b
    obtain rfl := Fin.ext (a := k) (b := l) b
    exact (f.insert hn g.toSafe y).ban hn z
  · trivial

theorem Fits.direct (f : Fits G s) (hn : n ≤ 10) (g : Core G)
    (r i j : Fin n) : Lives G r (directStep n s i.val j.val) := by
  simp only [directStep, Bool.cond_eq_ite, Bool.and_eq_true, bne_iff_ne, beq_iff_eq]
  split
  · rename_i e
    have edge : G i j := by
      by_contra no
      obtain ⟨k, t, _⟩ := f.route hn g (i := i) (j := j) e.1.1 no (f.no j i e.1.2)
      exact some_bit t e.2
    exact f.insert hn g.toSafe edge
  · trivial

theorem Fits.returnArc (f : Fits G s) (hn : n ≤ 10) (g : Core G)
    (r i j : Fin n) : Lives G r (returnStep n s i.val j.val) := by
  simp only [returnStep, Bool.cond_eq_ite, Bool.and_eq_true, bne_iff_ne, beq_iff_eq]
  split
  · rename_i e
    have edge : G j i := by
      by_contra no
      obtain ⟨k, t, _⟩ := f.route hn g (i := i) (j := j) e.1.1 (f.no i j e.1.2) no
      exact some_bit t e.2
    exact f.insert hn g.toSafe edge
  · trivial

theorem Fits.path (f : Fits G s) (hn : n ≤ 10) (g : Core G)
    (r i j k : Fin n) : Lives G r (pathStep n s i.val j.val k.val) := by
  simp only [pathStep, Bool.cond_eq_ite, Bool.and_eq_true, bne_iff_ne, beq_iff_eq]
  split
  · rename_i e
    obtain ⟨l, t, p, q⟩ := f.route hn g (i := i) (j := j) e.1.1.1
      (f.no i j e.1.1.2) (f.no j i e.1.2)
    rw [e.2, flag_bit] at t
    obtain rfl := Fin.ext (a := k) (b := l) t
    exact (f.insert hn g.toSafe p).insert hn g.toSafe q
  · trivial

theorem Fits.localStep (f : Fits G s) (hn : n ≤ 10) (g : Core G)
    {r : Fin n} (hr : r.val = 0) (high : n ≤ 3 * deg G r) (op : Nat)
    (i j k : Fin n) : Lives G r (smallStep n s op i.val j.val k.val) := by
  unfold smallStep
  split
  · simp only [Bool.cond_eq_ite, Bool.and_eq_true]
    split
    · rename_i h
      exact f.no i j h.2 (f.yes i j h.1)
    · trivial
  · simp only [Bool.cond_eq_ite, decide_eq_true_eq]
    split
    · rename_i h
      exact (high.trans (Nat.mul_le_mul_left 3 (f.cap hn g hr))).not_gt h
    · trivial
  · exact f.absent hn g r i j
  · exact (f.rev.absent hn g.reverse r i j).rev
  · exact f.distinct hn g r i j k
  · exact (f.rev.distinct hn g.reverse r i j k).rev
  · exact f.direct hn g r i j
  · exact f.returnArc hn g r i j
  · exact f.path hn g r i j k
  · exact f.branch hn g hr i j j
  · exact f.branch hn g hr i j k
  · exact (f.rev.branch hn g.reverse hr i j k).rev
  · trivial

theorem Fits.action_ok (f : Fits G s) (hn : n ≤ 10) (g : Core G)
    {r : Fin n} (hr : r.val = 0) (high : n ≤ 3 * deg G r) (z : Nat) :
    Lives G r (action n s z) := by
  simp only [action, Bool.cond_eq_ite, Bool.and_eq_true, decide_eq_true_eq]
  split
  · split
    · split
      · rename_i h
        exact f.contradiction hn g h
      · trivial
    · split
      · rename_i h
        exact f.rev.contradiction hn g.reverse h
      · trivial
  · split
    · rename_i h
      exact f.localStep hn g hr high _ ⟨_,h.1.1⟩ ⟨_,h.1.2⟩ ⟨_,h.2⟩
    · trivial

end SmallCyclic

namespace SmallCyclic

def Closed (n : Nat) (s : Box) :=
  n ≤ 10 → ∀ (G : Fin n → Fin n → Prop) (r : Fin n),
    r.val = 0 → Core G → n ≤ 3 * deg G r → Fits G s → False

def Ends (n : Nat) : Action → Prop
  | .done => True
  | .stuck => False
  | .move s => Closed n s
  | .split s t => Closed n s ∧ Closed n t

variable {n : Nat} {s l r : Box}

theorem resolved {z : Nat} (e : Ends n (action n s z)) : Closed n s := by
  intro hn G a h0 core high box
  have alive := box.action_ok hn core h0 high z
  cases h : action n s z with
  | done => rw [h] at alive; exact alive
  | stuck => rw [h] at e; exact e
  | move t =>
    rw [h, Ends] at e
    rw [h] at alive
    exact e hn G a h0 core high alive
  | split t u =>
    rw [h, Ends] at e
    rw [h, Lives] at alive
    rcases alive with ⟨p, hfix, hp⟩ | hu
    · exact e.1 hn _ a h0 (core.rename p) (by rwa [deg_view, hfix]) hp
    · exact e.2 hn _ a h0 core high hu

theorem replay_ok {d z : Nat} (h : replay n d s z = true) : Closed n s := by
  induction d generalizing s z with
  | zero => contradiction
  | succ d ih =>
    apply resolved (z := z)
    rw [replay] at h
    cases eq : action n s z <;> rw [eq] at h
    · contradiction
    · trivial
    · exact ih h
    · rw [Ends]
      have a := (Bool.and_eq_true _ _).mp h
      exact ⟨ih a.1, ih a.2⟩

theorem certify (z : Nat) (h : replay n 64 s z = true) : Closed n s := replay_ok h

def equalBox (s t : Box) : Bool :=
  s.p == t.p && s.b == t.b && s.r == t.r && s.t == t.t

theorem equalBox_ok {s t : Box} (h : equalBox s t = true) : s = t := by
  cases s
  cases t
  simp only [equalBox, Bool.and_eq_true, beq_iff_eq] at h
  rw [h.1.1.1, h.1.1.2, h.1.2, h.2]

/-- Independently checked subtrees can be joined after any number of forced steps.
Their starting positions must agree with the computed children. -/
def follow (n : Nat) (l r : Box) : Nat → Box → Nat → Bool
  | 0, _, _ => false
  | d+1, s, z =>
    match action n s z with
    | .move u => follow n l r d u (z >>> 16)
    | .split u v => equalBox u l && equalBox v r
    | _ => false

theorem follow_ok (a : Closed n l) (b : Closed n r) {d z : Nat}
    (h : follow n l r d s z = true) : Closed n s := by
  induction d generalizing s z with
  | zero => contradiction
  | succ d ih =>
    apply resolved (z := z)
    rw [follow] at h
    cases eq : action n s z <;> rw [eq] at h
    · contradiction
    · contradiction
    · exact ih h
    · have ands := (Bool.and_eq_true _ _).mp h
      rw [Ends, equalBox_ok ands.1, equalBox_ok ands.2]
      exact ⟨a, b⟩

theorem linkProof (z : Nat) (a : Closed n l) (b : Closed n r)
    (h : follow n l r 64 s z = true) : Closed n s :=
  follow_ok a b h

end SmallCyclic

namespace SmallCyclic

set_option maxHeartbeats 15000000 in
theorem n1 : Closed 1 blank := certify 0x1 (by decide +kernel)

set_option maxHeartbeats 15000000 in
theorem n2 : Closed 2 blank := certify 0x10102 (by decide +kernel)

set_option maxHeartbeats 15000000 in
theorem n3 : Closed 3 blank := certify 0x10824032921040003210c (by decide +kernel)

set_option maxHeartbeats 15000000 in
theorem n4 : Closed 4 blank := certify 0x100010002010a31040003320c0006310c (by decide +kernel)

set_option maxHeartbeats 15000000 in
theorem n5 : Closed 5 blank := certify 0x1000101000102028a010943140212320440150006431c0002010a41040003430c000f420c0012410c (by decide +kernel)

set_option maxHeartbeats 15000000 in
theorem n6 : Closed 6 blank := certify 0x100010100010214a25a0b04290d43824a04490003542c31240126351834180123088a0109542442043124021700288ee403194528502542040006223b3144040049aa04290003221b351850150016541d08a55970042a5414531401265025021250150009541c0030531c0a0a01090a82010932140003321c045445145304520451040a0a01090a82010932140003321c4304420450155414000b314d0100001351040003314c0002010a51040003540c0023530c0059520c005c510c (by decide +kernel)

set_option maxHeartbeats 15000000 in
theorem n7 : Closed 7 blank := certify 0x100010001010001020a0a010a6244451803200326461860356025023203225304520460154154000b651d43184218012001266035602560150005651c02000202000109a4354024110619630435440007652c461845180e928c4890a2544c0819461843253515652432156025520460154154000e651d4124001829800229002242a98e2f0864a20609695325045251240009542c6058604860353215602560150014651c0034321d01300313fa5140099456060a605860255214603564140009653d43040600708a030a6315521460150006653c3125012a800142a4055a6058603564245324321442046015000b651d021001236025321460150005651c002b321c007d641c280a0109280a010a088222280309342442140005431d280a010a42140003431c000e421c056456146404630462046104280a0109024b002807aa055a088222280309342442140005431d024b0a0007aa055a42140005431c0012421c54045304520460156514001b415d0100001361040003415c0002010a61040003650c003f640c00c2630c00c5620c00c8610c (by decide +kernel)

set_option maxHeartbeats 15000000 in
theorem q8_5 : Closed 8 ⟨0x1e,0x10001000100010000,0x10001000100010000,0x1e⟩ := certify 0x2010a0c600048036a280a010ab9f70a28a289057974047304003e01a24f41d0e8749f085947640007436d000f426d0013416d0766067208280119721800302c005247045971240005421d7164021002120a0801197418001b0506020a0003442ba8b90050051805790004776b000e432c6148613861252822010a4615431542140005431d001b2106020a642403224314421473040008431c72040027421c71040035416c5078506850455035502550150650065606527605056275057404730472047104000a760d0063750d0002010aa00a0109a00a010a88022228030905423524342425182418882202280309541503425315214452140008541d21340013531da00a010a88220228030945240322531452140007541da00a010a52140003541c0010531c0029521c6714750474047304720471040033760d0002010a71040003760c003c750c (by decide +kernel)
set_option maxHeartbeats 15000000 in
theorem q8_8 : Closed 8 ⟨0x10001000000000000000e,0x310031003100f0,0x1000100010030,0x10001000f000f000000000000000e⟩ := certify 0x6000606730472047104071001266274032263047318032362047218000301402a46044974057204612476142880222803090543002d1b0010e33ba0d0d8084a04520007547c6528620432156304731801200122620472150004331d0018546c0022321d1a402200068c0569721431250542750504527405761428802228030905433c4800b4568a4590074a04520006547c0367651873243214620471252880222803090543002d1b0010e339a1d0d8084a04520007547c026765186304731572140012331d02100123731472140004331b002c546c0039321c0068316d03200326023203226304731862047218263e5050563dc28c071973253215620471240009321d7164aa2a010a045305437200780b907952660739054604520007546c6324321472040010321c7518741871040029316c000c0042034a02280119650562047218022801197505621872040005326c000301402a46044932157204612461047505645500500503006001402a46044932156204712471040008765d000c774d0018321d30acc5d18208020879040969753807636438752864286104750564550050050328a0048893d0053a0136aa8a0109032307620003252463800419372502320006327c000c331b6538652871040016765d001a774d002a321c02100216617401220212620475056104713802100216745536157164012202127204650571547104000b216c0015014d3af40439721531240126731402126204610475056455005005030030df9e2014aac20649312401266314021272047104000b765d000f774d001e213d02a02400a7ac050923153708012262046104750564550050050390a0300147aa0549231536450762012272047104000a765d000e774d001b213c30540054325c00a8764d0546045290a02c000a9e0549009d98604489003e06690005321c6538652800d80802026900af1e841462e38034cc08797154023201220009216c360830540010325c7438742874656505741874050025764c00d6315c000801199001a54aa4220619726402320322730463187204621861447405000d761c000801192a31006a96008423073963180094f8a260002b28061952150232032273046134000a331d6718060ae0c0033973046318002132612142a616061952150232032273046134000a331d541561740013771d65186144720461247405002d761c0031321d010001024a4c4a43034900094812062002e86cdc08695768282201090002776d000b662b48c600a46cde001b07290005552d543563440437630473281520380c044a4ca248c54480847e0869657891e01200080a05790004775b000c554d00d93ad00a96e00b06790005554b5315623473046134001c332d7214013603200326023303236002c7640339032602320005326c243b57aca15d6848085a00824658f54fe59c5e1f10ee0a497468a82001290002664b000c554b6324032602320016325c731472140025331b4a4ca4430349000948120625d0d800dc08695768288201090002776d000b663b48c600a4de006c1b07390005553d04275415732432146204001c771d651874050083761c0087321c501500ce314c021002160232032201320122005850a14f4ac2dc063932140006321c7605750574057304720471040014760d (by decide +kernel)
set_option maxHeartbeats 15000000 in
theorem q8_9 : Closed 8 ⟨0x1000000000000000e,0x100010001000000110011001100f0,0x1000100010010,0x100010001000f00000000000000ee⟩ := certify 0x1431b99041902280119521802280119420072f08a647a000749375862180007652c0228011962186574617405620006657c713871280015761c0008613002195618016933c80419531819402a4604490003331d5164000a761d5124a95241310048060a7304326832583215720466000048030a2178631821380c99d0a2b110f4ec084963253715056232150009771d61240009262807aa0509530432783268028801196600687e258842ba070a05620006653c73257124000c762c32150016771b0282ba014ba205490562612472150007331d0033652c003e761c0051321d0054a80241202248060a5304317826453168312502603a336318054953187214000861a0022900b4f003626ca37e060a374500a5a2a1541c05390004772b000c552b0011332b989420139100062925640005556b617861250054a802401104c8060a3715321452040008771d6a00062c030a731572140005331d36450034761d0060014049460449721431257204a800120142a4057a321471250028f801a5828044060a026602a001296600687e254288ba070a05620006653c000a662b731572140014331d001428503366e116061a72140006331b0024652c002d761c006f321c00de751c407840684058403540254015 (by decide +kernel)
theorem q8_7 : Closed 8 ⟨0x1000000000000000e,0x110011001100f0,0x1000100010010,0x100010001000f000000000000000e⟩ := linkProof 0x750d q8_8 q8_9 (by decide +kernel)
set_option maxHeartbeats 15000000 in
theorem q8_10 : Closed 8 ⟨0xe,0x100010001000100010001000100f0,0x1000100010000,0x100010001000100000000000000fe⟩ := certify 0x2010a (by decide +kernel)
theorem q8_6 : Closed 8 ⟨0xe,0x10001000100f0,0x1000100010000,0x1000100010001000000000000000e⟩ := linkProof 0x740d q8_7 q8_10 (by decide +kernel)
theorem q8_4 : Closed 8 ⟨0xe,0x1000100010000,0x1000100010000,0xe⟩ := linkProof 0x740c q8_5 q8_6 (by decide +kernel)
set_option maxHeartbeats 15000000 in
theorem q8_11 : Closed 8 ⟨0x6,0x1000100f8,0x100010000,0x10001000100010001000000000006⟩ := certify 0x1 (by decide +kernel)
theorem q8_3 : Closed 8 ⟨0x6,0x100010000,0x100010000,0x6⟩ := linkProof 0x730c q8_4 q8_11 (by decide +kernel)
set_option maxHeartbeats 15000000 in
theorem q8_12 : Closed 8 ⟨0x2,0x100fc,0x10000,0x10001000100010001000100000002⟩ := certify 0x1 (by decide +kernel)
theorem q8_2 : Closed 8 ⟨0x2,0x10000,0x10000,0x2⟩ := linkProof 0x720c q8_3 q8_12 (by decide +kernel)
set_option maxHeartbeats 15000000 in
theorem q8_13 : Closed 8 ⟨0x0,0xfe,0x0,0x10001000100010001000100010000⟩ := certify 0x1 (by decide +kernel)
theorem n8 : Closed 8 blank := linkProof 0x710c q8_2 q8_13 (by decide +kernel)

set_option maxHeartbeats 15000000 in
theorem q9_6 : Closed 9 ⟨0x3e,0x100010001000100010000,0x100010001000100010000,0x3e⟩ := certify 0x2010ac6000048037aa00a010a003aa6228a28a28f05898504840483047b6a120140130569518803200326023241380322412853184155521800670d4318c0046941885318321551240008321d0014388050003232001d0769587484040014388050003232001d076958740007447d0011321c0026314c003aa6228a28a28f0589850484047c03449e83a1d0e8009f086958740007547d0010318d003f537d0049527d004d517d08760782202801198218060580005247046981240005521d81740210021222080119841820880119280801195788002a2e400050051805890005887b000a438d208801190002438c0012542c0017532c715871487138712502100212280801198518a022010a0002552b2820012985185715817484040006772d0001687b1320bd0001f8d305fd220a0a53257125531573048134000d332d001e542ca022010a57155415531552140006541d002a531d08100786058704870872220801190002548c7158714871357125a022010a5715541502320322531452140008541d00d90106020a752454145314521484040008541c83040022531c82040070521c8104007e517c608860786055604560356025601507600766076287050672860585048404830482048104000b870d00e8860d0002010a0002800a01090002800a010a0008800222280309000882002228030965440005654c362435243424261825182418000ee000842e030a000160b0190741c1900ced60080964340008653d043603420032c8e0842083b2050963486355453463154524000a653c261825180008820022280309000882200228030954340005543c651564156315215462140010651d21440031641d21340045631d0002800a010a1290008328f2040912900023189204095328526462380008802202280309632505620006332d0034d0a284254434050a63240006332b0017652c4168415841354125009898201a0a14142c9807096515045264150232032263146214000d651d0030641d0008822002280309000882220028030943240005432c1564051256246414631462140008822002280309000882220028030943240005432c5414531461250612521465240011425d0210012362140003425c0029641c0060631c00ac621c781486048504840483048204810400b8870d0002010a81040003870c00c1860c (by decide +kernel)
set_option maxHeartbeats 15000000 in
theorem q9_10 : Closed 9 ⟨0x1000100010000000000000000001e,0xe100e100e100e101e0,0x100010001000100e0,0x1001f001f001f0000000000000000001e⟩ := certify 0x21002160142013201222e1428503065e016061a0008008222280309003880840e38e3b8050976540006765c34244214000e431d5c2850a050a9fd2c061a42140006431c001d421c8705860585058404830482048104 (by decide +kernel)
set_option maxHeartbeats 15000000 in
theorem q9_13 : Closed 9 ⟨0x100070000000000000000001e,0x1000100020000006100610061006101e0,0x10001002100210060,0x10001001f001f0000000000000040019e⟩ := certify 0x5005037c24800a806033963819081a20a001297638021c002882d05a40886329b0096a008d500004c19b2a06690005665b0487000f883b431542140016431d8718021601223ca509800012245c060932184128000dca140c1186b875e0371280614a040c6a4215000a221d5a26f090000deb22068a42140006221b0877002255600a28a00305890005887b0767023e9d18f9e81c070761316d09590007776b0657065006520002665b0032431c02100212050845a35287455a05e3d649c3db0b598418003c0245124920f0058903430433050845a35287405e55a3d649c3db0b590008438c0011442b001c432c712520a001297638002402a30c39201c056a00080802222803090004778d0487000c883b431542140013431d0216651501220039217c0055109c8664892b06495635831800c20cb0021987284215012601230007213d0436034200066c600084036a471886780001189e326481c000b85ca908790007776b0657a0080119000666c08004035a0004446b75880009665b001b213c000600806047035923180012022180900791053902462ba102a0002b05a7685609890002820801190003446b000c776b4328003003629e91400005690017e455c67613cc57827d52d0b74c5c0c690009776b843403470012332d42140029331d02168635651501220034217c0065436c7548753886188204810400fc875d06c00022027985686754c66f00000b4574b05c8c0829243402124154d82a001f6cc0c678d864082924340007213d043603420014437c8548853885758525851576187204710485050024875c7e005c962424241b0749741876556515730472048505715471048148007e00005c962424241b0749841847558655651583048204750581548104000f317c005005030320032665257315721502320322413403174124021702100123432432140004321c861874148304820481040016875d0210021602320322013201220320032232140003321c8575435442546714841473047204710485050014875c0030314d005005030210021681440132012200079004d801a196057900080802222803090673008d500000cd932a06690005665b000c448d871800080802222803090017e44f367618b8ab82bc52d0b744fa0c690009446b0727671565150012771d43243214002a321c861847088304820481040036875d0050050381540003875c003f314c603540540094435c6025 (by decide +kernel)
set_option maxHeartbeats 15000000 in
theorem q9_14 : Closed 9 ⟨0x100030000000000000000001e,0x100010002001c006100610061006101e0,0x10001000100210060,0x10001001f001f0020002000200040019e⟩ := certify 0x2a006a3183062a00061965157128861872847404841873048318815475057204821800546a3183062a0006196515812876188274840474188304731871548505721882040011427c0008011900a8d9b003518024067a761884047418830473187154820471248505000e871c0008011900a8d9b1a8c00024067a76188404742503224315023242157154830471348204712485050012871c0016431d002a421d0050050301300136000a6030021943880566065276380006a01c078505490024019ca29476060559365599380300045406690005665b0287000d884b0013883b43283067261c0a86051984354325823481340008223b43150028431d00405a003613ced37e3d073a0236014774840322842878aa9238c90005590652762883253245014702338424000b324d014004130146003264a02593045982440066a846fc004e56d200075983240007332b08774e16614003c7802406890005887b076718849d800244800506790005776b06571c8c4f19200170b9532408690006665b0027441b002c324c0046431c754875387528861881040079875d013001360002a403200c045a85684e0180180010962a06690005665b4315000d431d009488c6004604694728065286280002a400380c045a85685401f8d98306160006690005665b000c327d07500566065286280004327c001b431c854885388528857585157618710485050036875c00b5421c0050050300067200a20751d28a290729231860a03a60032921340004431d6264e10002940700068986783c9c01b00140211406790005776b06578625000a890700016a150519882801190002228b7588000a665b001b431c8648863803200322324402324218000110075010c1a43359f0e308690002a002010a0003446b8678032003260233032303200322032602320004324c03171764000c776b0657006c5ba2ba30007a0045075a758875150008665b0026321d0a802c0048800459867870869eb830002369921709590006776b0657000666c00804035a482875880006665b0016321c003c36157e5a0000138c070a18903c00281a045a0004446b758875155625000f328c0056436c754875387204861881040089875d007d44448c6e6e089944075a01ed80888024055a000822800822032927540005665b000b431c7648763800ea7e00d4001ee65462078942180036900b80e8661605394325023602330008321d41544e8400e2c300002a068947280006321c001201ca9e0141cc055a023276480008228008220329215417481738071001264154001270ca9e014007055a023217480008228008220329000822880022034943240005432c01470137000d447b0016321c001b437c0024446b5625002e327c004a436c854885388575851582047618710485050069875c00f8426c (by decide +kernel)
theorem q9_12 : Closed 9 ⟨0x100030000000000000000001e,0x1000100000000006100610061006101e0,0x10001000100210060,0x10001001f001f0000000000000000019e⟩ := linkProof 0x425c6015 q9_13 q9_14 (by decide +kernel)
set_option maxHeartbeats 15000000 in
theorem q9_17 : Closed 9 ⟨0x700010000000000000000001e,0x100010000001e006100610061006101e0,0x10001004100410060,0x10001001f001f0020002000200020019e⟩ := certify 0xc00042035a0210021671840122021272048605710481380210021685658174012202128204760581648104000a217c0888011972340122021272047104860575650060060308880119823401220212820481040007876d000b885d0016432d007224128a0000003a56075a8125021601227204710486057565006006030a080119841800760963e25e5ee7bcac07590006442b002a2c090050051805890005887b71487138712502160122820481040019876d001d885d002c432c6c158406261e2a78075943282134753842140216012272047104860575650060060300050017e66ab006e4a84a8d93560a5a871800811214490001d01eb4087a0006771d764843157638421402160122820481040019876d001d885d002e431d08500856864808737548863875387204710486057565006006030a200129842800760963e25e5ebce7ac07590006441b62c60586035a0003442d0126021228783ca4c2100012245c060932184128000dca1408d7208c75e0371280614a040c5a4215000a221d5a2649e0000deb22068a42140006221b001b887d002254058a28a00305890005887b7648763882048104003b876d003f885d004c431c1d2318c404497418730472048605710481481d2318c4044984188565471583048204760581648104000b317c0c31c80001829541066a72048218007228e119e15c678007ee3a09598104760582648204000b327c12a40295e3872bd20649821502320317032284147304720471048605756500600603186fcf100014aac2065903227414830482048104000a876d000e885d001f321d0097001f3849084c8406962209097104860575650060060325df3849084c84069622090981040007876d000b885d0017321c0031dd8001ec0449710481380601dd8001ec044981040005217c03100312021273047204710486057565006006030310031202128304820481040006876d000a885d0014213d021002120216012284147304720471048605756500600603021002120216012274148304820481040008876d000c885d0018213c003d324d008d314d0001ac1910405225416c2280010d0a6a720482180084955000038cc0067a7605826482040008327c67e000ac035971048605756500600603000607e000ac035981040005876d0009885d0011324d67e000ac035971048605756500600603000607e000ac035981040005876d0009885d0011324c67e000ac035971048605756500600603000607e000ac035981040005876d0009885d0011321da8bd80312430055932147304720471048605756500600603002a00bd80312430055932148304820481040009876d000d885d0019321c0068314c40640110436c01eb875d0656056206c0080202790001380c272340019001bc70088a24131242a5400000065a0005431d02165615816401220012217c7648763806c04002027900064760006803090012028a94780007055a043604330007327c56158164000f317c470840640016436c85488538857582047605851885050038875c (by decide +kernel)
set_option maxHeartbeats 15000000 in
theorem q9_18 : Closed 9 ⟨0x300010000000000000000001e,0x10001001c001e006100610061006101e0,0x10001000100410060,0x10001001f001f0060006000600020019e⟩ := certify 0x4e007c382a2a2a9c0607195615712885187284740484187304831881647605720482184e7c382a2a2a9c0607195615812875188274840474188304731871648605721882040011427c0008011900a8d9b003518024067a751884047418830473187164820471248605000e871c0008011900a8d9b1a0118024067a75188404742503224315023242157164830471348204712486050012871c0016431d002a421d00c00042035a08880119721473048318088801198214731883040005437c000220280119830473188214710486057565000202e4410e0e0038b9076aa028011973048318721481040006876d000e885d0019432d0002a82a010a43248628752871048605756500058e0100d3046a02100136762881040004876d000a885d0015432c0056bc328000000e449e0779431586382134753886287528710486057565006006030a08011943880a08011900011a0f731fb1cae801503c08690007884b000b883b43280a08011984354325823481340006223b76484315763876288104001e876d0022885d0033431d032003268605023203227104821483048204032003260323032283148214710486057565032003260323032283148214710486050064a5802380041984287648731481040008776d0012885d001d327d06031409028704190326860502328314710482148204000b327c02000626023342148424752871048605756500600603003189bd5014a17306697414731401470233842476288104000c876d0010885d001b324d016e5eaee14e26002058b9930969724484148314014734257528821471048605756500600603000a28012224f010054a0146003492a02593046982440066a8fc46004e56d200076983240007332b08774e16a0c003c7802406890005887b0016441b76487638721481040022876d0026885d0039324c008d431c0102875d06560562002459250001201e05897648854876388538762885288575760585188505000f875c011a421c (by decide +kernel)
theorem q9_16 : Closed 9 ⟨0x300010000000000000000001e,0x100010000001e006100610061006101e0,0x10001000100410060,0x10001001f001f0020002000200020019e⟩ := linkProof 0x426c q9_17 q9_18 (by decide +kernel)
set_option maxHeartbeats 15000000 in
theorem q9_19 : Closed 9 ⟨0x100010000000000000000001e,0x10001001e001e006100610061006101e0,0x10001000100010060,0x10001001f001f0060006000600060019e⟩ := certify 0x700070684048304820481040810012672847404841873048318720482180430043603422148043221387628752881240277740484187304831801200122720482150002800a01098304713482047124871403200326023203227304431574047204841801200122720482150004441d000f657c0019324c001f431d002f421d04300436761875180343043384248324241823187204812501000516065286050562850587140650065675482134753875280563065306500652065605620004658c76182418880222280309065308225a360021c6774000d0d8085a05620007658c0277740443887638502028509381289c068900d23f0009d9205b8ef209f8095a05620008658c7204248876480002e482222e03097568758586580003e83e0c804405e0bc1782f4c00a0985640009665d000190741c190030180c07d8080986540008665b02870277001e884b04770033883b037743154214004a881b04300436027776180342043274048415730483158214000b441d0069657c0072431d03200326761875180233032374048415412583148214032003267618751802328424032243144214730472048125000c324d0210012382140003324c001e431c00a0421c00dc417d1c631a44041975287404841873048318720482180603140052470429762805627528720481240009421d817402100212000132093198c0016209759e080a85380563065306500652065605620004657c0010432c714871387125003000a90039232a0589853805630653500188fa028d5c2c0669065605620007657c431542140013431d032003260232742403224314421483040008431c82040037421c8618851881040052417c (by decide +kernel)
theorem q9_15 : Closed 9 ⟨0x100010000000000000000001e,0x100010000001e006100610061006101e0,0x10001000100010060,0x10001001f001f0020002000200020019e⟩ := linkProof 0x416c q9_16 q9_19 (by decide +kernel)
theorem q9_11 : Closed 9 ⟨0x100010000000000000000001e,0x1000100000000006100610061006101e0,0x10001000100010060,0x10001001f001f0000000000000000019e⟩ := linkProof 0x415c q9_12 q9_15 (by decide +kernel)
theorem q9_9 : Closed 9 ⟨0x100010000000000000000001e,0x6100610061006101e0,0x10001000100010060,0x10001001f001f0000000000000000001e⟩ := linkProof 0x870d q9_10 q9_11 (by decide +kernel)
set_option maxHeartbeats 15000000 in
theorem q9_21 : Closed 9 ⟨0x200020002200010000000000000000001e,0x10001000101de002100210021006101e0,0x1c000010001000100410020,0x2100210023001f002000200020002001de⟩ := certify 0x63732000014046a000801190828011972180682718471648138000e00925014003e268c076a032382180001ad002992045984280005327c000160340219721871640001603402190054f3964005034e065982180006874c082801198218876481640005876c61480013881b001a324d08280119721871640828011939498051409a0559342582180006872c082801198218876481640005876c61480012881b0018324c0045436d004e871c0052426d000801190828011972187184716481280006871c000a426c0008011900022002010a81640677812402778418831807820888011960a40640035932784788088801190002887d0a08011948740003887b0a30c09004800742060a00244000967e0048020007590006663d213884184615816483040012667d08a0012904e04242b81d42460002402429420b0a0008662b0054ab4402460930065942350006332b61388418421581240018227d003c881b0040437c004c871c00080119003000c2c7d86d8d3684074a465503224315023242158304820428c31b0404197418716403200326023303234615431542150007881b88280119821507820004441d0014326d00c84006020a7418826436254615421582040009326c1e5402718003973c0659842546154315078242158124000b327d003b871c003f431d0091421d008006a7031900060a700008036a026e8033631805597318821400b4ae60523c601a076974182a7a1e15c0000189815c080a8678088801190002437c000b442b0888011927640003776b0018432c6188614861251848f18006c00b62060a3685345040e162c0004c060a009f182fce5890002526310e09597864088801197318718442140005228b46850010438d0017446d086606820a08011947640003776b0888011973188125716442140006226b7204002f881d00161640700000ac396407290280266003590c60062a036a00020e88004e030a84250005442d0c60062a036a0003442b000f872c0014432c00b938f983000b78060a52a1980002b0050a03060001a2aa056a0004443bf60043ca8002f2586af1088927640007886b0013432c006321324d26900070b8085984782318876443afd08331b0a89e08598318421482040008227b0036015a8001e5120589820427640007886b4675001d437d0039876c614861250059881b00af436d0a05a0400012046a4688140121236000054e060a46850006886b46357204813846550011436c00c8871c008006a703190c0028004946045942780026000f00098e0705590005772d82040a080119741882140042285a540000a419a8070a7818005a003c3613008c157e072a0006882b000f442b0015772b0c00280049460459461582040a080119741846158214846d1999800363e83f86080a7818365586150009442b0010772b71640019662d0c00280049460459431582040a08011974184315821400a803f128c91600065948558325630483150009442b0010772b61257134001a332d2a00a920001104c8060a48154615431542147204000a881d08a001293669002b0947e1507aa808590cc6240c030a0003883b46750677000d873c063606334615431542140016881b002a00963100006a2384076a8415831582140009441d008a871c008f431d28031b990419001e01448702802a050a032336001aa20009990006590005327c8628831482140004b9a300cc04597348831400043983199004590e050400025a040a83280e050400025a040a83250005332d5a00f1b1300ca37e060a83240006332b0014327d0a0801190002327c001e334d0a080119008411183c0006065878078a0006774b000a776b61882a00a920001104c8060a481502320322431473047204000b881d0306060142aa056a0004881b0046324d90003482472001d5790e080a001e0144b600056a054a0005441d86288214000f324c02100123461582140004326c006f871c46550075431c01d5421c (by decide +kernel)
set_option maxHeartbeats 15000000 in
theorem q9_22 : Closed 9 ⟨0x200020002000010000000000000000001e,0x10001001f01de002100210021002101e0,0x1c000010001000100010020,0x2100210021001f006000600060006001de⟩ := certify 0x63732000014046a1c631a440419712808637284740484187304831872048218082801198128721882040005427c01e98000a91805590624821122401424065974188648731876848638003124e00180045947647204821500580106020a82040004327c01e98000a91805597268280a010a0002886b0009324d01e98000a91805597268280a010a0002886b0009324c0023431d002f876c0035421d06200626068206722e890c3120120569746883047368726876848628000a876c0010421c03600366068206720360036687640054320348d15c000de378790959846847558304000a437c0360036626758764043004360343043300053067010c04590004432c17e8fc9c6624007e0759213501230007431c84047468e40018ef55c88018016f085948640007886b8304001f437c0025217d0036876c000162f46142856a0609741806728148000162f46142856a0609841806820007317c2a020109a0aeae00052205597414814500029d20000c044947648648a0aeae00052205598178003caa72e009803c06598215031784140008771b87640010446d0018321d00029d20000c044947648648a0aeae0005220559817832002da2000161e8acf2085a8214312584140009117d87640011446d0019321c003b876c003f314d076007660467068206720320032603234138023341288318821801e98a000918055974680002080a0109840447640005886b280a0109880a0109003caa7004c0173c065938740006881b000a771b8764000f446d001d321d0e4a9401e012055937550004acc020cc04591e7e6c3e18002e90070a0005334b000530e020cc04590004337d0011227d78680007028a9401e01205593755727d4eb0e052805c068a000530e020cc04590004337d000b227d0013886d840474681602e00528040489840447640006886ba07a8001e5120559341581789672f67e546200dc07594188413823184125003caa7004cb803c0659831582140007331d003caa726188803c06594874831482140008331b00010e6c147d93a6300084ea085908822228030a0003884b047734153214000f881b002d117d87640036446d0070321c0099876c00a0314c00f4436d0132426d0190416d (by decide +kernel)
theorem q9_20 : Closed 9 ⟨0x10000000000000000001e,0x1000100010000002100210021002101e0,0x10001000100010020,0x100010001001f000000000000000001de⟩ := linkProof 0x416c5088507850685045503550255015 q9_21 q9_22 (by decide +kernel)
theorem q9_8 : Closed 9 ⟨0x10000000000000000001e,0x2100210021002101e0,0x10001000100010020,0x100010001001f0000000000000000001e⟩ := linkProof 0x860d q9_9 q9_20 (by decide +kernel)
set_option maxHeartbeats 15000000 in
theorem q9_23 : Closed 9 ⟨0x1e,0x1000100010001000100010001000101e0,0x10001000100010000,0x1000100010001000000000000000001fe⟩ := certify 0x2010a (by decide +kernel)
theorem q9_7 : Closed 9 ⟨0x1e,0x100010001000101e0,0x10001000100010000,0x10001000100010000000000000000001e⟩ := linkProof 0x850d q9_8 q9_23 (by decide +kernel)
theorem q9_5 : Closed 9 ⟨0x1e,0x10001000100010000,0x10001000100010000,0x1e⟩ := linkProof 0x850c q9_6 q9_7 (by decide +kernel)
set_option maxHeartbeats 15000000 in
theorem q9_28 : Closed 9 ⟨0x1000100010001000000000000000e,0xf100f100f101f0,0x10001000100f0,0x1000f000f000f000f000000000000000e⟩ := certify 0x54005460472046204520210021602320322013201222c2850a00f4ac2dc063932140006321c000e754c8705860585058405830482048104 (by decide +kernel)
set_option maxHeartbeats 15000000 in
theorem q9_30 : Closed 9 ⟨0x100010003000000000000000e,0x1000100000000000000710071007101f0,0x1000100110070,0x10001000f000f000f000000000000018e⟩ := certify 0x8011900480001a54aa4220619827402320322830473188204721871448405000e871c0008011900480001a54aa4220619827402320322830473188204721885057154714484050010871c60150015651d0008011900918c603804047a830473183215002a3100006a96008423073973180320032602320322830471340006331d781894ac0d9a454003f1503d087a428d00000b8c90aae83208390006662d8354053702360322830473180320032602320322830471340006331d7184001d881d002f652d761875187144820471248405003e871c000801190540054678180453054384150310031685156455013273043544054605430009546c76188505715471448204712484050018871c6015001d651d0061321d0100010200060c2c0082034a84680563845884757548841506500656753875280563065306500652065605620004658c0094f4a64f130459013600021a140f9c91646a5944e1863f0a490008331b8428000a0c30021932140004224b86550566752805638304001b653d2220fcd5e97320570649732403260232843800480076175a00ae7e2407290136031273040009334b86550566056382040018652d06470044654d2220012a6315654422212e04cbcfcd57063a863800029a624002263fc4f942045ad60a2a06560562000a663d0012553d7234713403278438006028bd33e6043964358315213473040008334b60468007033a71340327843803400342213473040004334b84758455000e774b8214013602463a8545e0001f80005e16098963257234023603227528845565441204d989e953042a862800067c4c40012e4fe050dd91c26e0a89865406560562000b662d7324032602320015325c831482140027331b303c02240e402407063935446415832432147204000a881d006d654c76187518840500c2871c01000102054005460453054384150c0335fa0166045a84380300053683150352213473040006334b01362818215400d22408b4c5128890b4087900788418905cd20f48000739032602320008327c00017a487696848000032857086a0007326c83148214001b331b765885156455054605430032546c761885058405003c871c60150041651d0109321c (by decide +kernel)
set_option maxHeartbeats 15000000 in
theorem q9_32 : Closed 9 ⟨0x100010005000000000000000e,0x1000100020002000200710071007101f0,0x1001100010070,0x10001000f000f000f000000000070018e⟩ := certify 0x1000102152001cc044a8528851805630653860585050a08011a84188425720484580006657c0a08011a85187485742582047405730485480a08011a83047528841884758425720484050009774b00080042034a730485480320032684758505023281241344032212446714730472048405000d774b60350015334b002b653d00080042034a720485480540054684387628841884758425850572048405000a774b00080042034a720485480320032684758505023281241344032212446714730472048405000d774b0014334b60250028652d1200000204892722061982440232032283047318721874057184812800017a480000194242d3b4570819824404370326761875187405023282047218830471340006180000d9c663053900028800222803090653063020061d0c045a05620005658c7645754506477244043784057204821881340015873c3128001d881b0031331d181800062576b8000619824474058234231473048135000b331b00017a4800001945a123b457081983440437023676187518032283047318740582047124000618000073666305290002880022280309065306302003b10c045a05620005658c7645754506477344043773048318840581240015872c2138001d881b0320032676187518740502320322830471348204712402000202013003130094f4a6627304592220fcd5e99025d706490005332b865505660563000e653d764524640647752824541ea8a93000c01436067965456315850567140009774b71348438032003260232032273040005334b84058124002d872c0031881b003e331d0310023608727618751882047418213583140009331b007c221d0100041684058324321472048125181800062e169580063973048328761875183125824474058214000d331d0210012302327405831482140006331b001e221b00ec654d0012000014024a8a0519032283047318864564257218740571848128000280861a400419761864557518864564257405023282047218830471340006180000d9c6630539c122e860d912057975440437764564258405720482188134000c873c31280014881b0025331d126000a063400419854464557518824474058234231473048135000d331b0002808332400419761886456455751803228304731874058204712400061800007366630529c122e83589120579671475446435734404377304831884058124000d872c21380015881b0320032676188645645575187405023203228304713482047124020002022208011a6315654400021a14144e1852cc8c489f3e3f0a3a8638004800007eae5a177624074a065605620008663d0013553d7628003000307e6e3c67d018071a531586050008662d75280001097240002518061a64556315850567140009552d830472340236480c0211d00b55660609631565441204d98d2a73043a8638543c0132a001943606898654065605620008663d000f553d7628006000ba6c0f78004430076a0466046353158605000a662d75280001097240002518061a64556315850567140009552d713483240033332b84058124006a872c006e881b007d331d547b000acc0000aa0ca8081a087276188645645575188204741821358314000f331b00b5221d010004168405832432147204812500084d8002297304832876188645645575183125824474058214000d331d0210012302327405831482140006331b001e221b011b654c0273871c (by decide +kernel)
set_option maxHeartbeats 15000000 in
theorem q9_33 : Closed 9 ⟨0x100010001000000000000000e,0x1000100060006000600710071007101f0,0x1000100010070,0x10001000f000f000f000000700070018e⟩ := certify 0x700070683048204810401000416860585058405871408100126728403227304831803237204821800e4a800006afa4f24c3959e09493215812474287485854800011a480025c843c50800a808293215812474288655654575058454000e654de66a178778e20ce978c8084a0012300a8f39e4c605590005664d2a13218425422066074a0005664b00829402279c04090004887d76287528720432157304831801200122720482150004331d0026654c0044321d0a08011a85180652745886487438742874858548e66410674bc2f0ef1cd4081a001218e79302a3cc05290005331d662542201321842a071a0005331b1c012805281004890004887b076700010922e0002518061a86180006776b7438742886556545750584540029654de66a178778e5e4e882c8084a0012300a8f4de38605590005664d2a13218420422566074a0005664b0082940e249c04090004887d0377761875188324321472048125e66a178778e20af274c8084a0012300a8f39378605590005664d2a13218425204266074a0005664b00829402713c04090004887d0277761875187304831582140020331d02100123831482140004331b0049654c0080321c00d1647c00d9317d0070007684388428022801198218016933c8041983253215720481240007321d8174054005460462045200c308800259765465440005654c732432148204000e321c001d647c86188518841881040027317c01000102152001cc044a85388528851805630653860585050a08011a84188435730484580006657c00080042034a730485480540054676388428841884758435850573048405000a774b60350012653d0c0100317a80003606397ca8887576055fe001da096a03260001a40024298452428944b40889008478185c9048d20f000729021601220008218c0011223b001a213c743505377428654575058304740586486000b982ae9f800006292878bca4ec91c83e3e2907590005778b086700010922e0002518061a0005886b843505378428841876556545850573048405001e774b0650065685287428851805630653830474058545860585050650065675280563065306500652065605620004658c84288418764573048405065006520656742886450562854583040008774d001a657c00049972810c046a74058454001c005e5eb1000a0a40075a84050007774b60350010653d003a664d0085654d21b40219740583440232032283047318721871848128007224000072123a8a1d071985446455751802328204721874058304713402000202020004268405730482350005872c3128000a881b001b331d01000416840582342314730481350007331b060001462b000419854464357405830473183215820471240006180000736663052900930043015004796714754464358405730483188124000b872c32150013881b01200122720482150004331d126000ac6800042985446455751872048215834474058314000c331b0035221d126000ac03400419854464557518834474058324321472048125002a30003e90ce8005498544645575188304741831258214000c331d0210012303227405831482140006331b0023221b008d654c013c871c0140643d (by decide +kernel)
theorem q9_31 : Closed 9 ⟨0x100010001000000000000000e,0x1000100020002000200710071007101f0,0x1000100010070,0x10001000f000f000f000000000070018e⟩ := linkProof 0x642d q9_32 q9_33 (by decide +kernel)
theorem q9_29 : Closed 9 ⟨0x100010001000000000000000e,0x1000100000000000000710071007101f0,0x1000100010070,0x10001000f000f000f000000000000018e⟩ := linkProof 0x641d q9_30 q9_31 (by decide +kernel)
theorem q9_27 : Closed 9 ⟨0x100010001000000000000000e,0x710071007101f0,0x1000100010070,0x10001000f000f000f000000000000000e⟩ := linkProof 0x870d q9_28 q9_29 (by decide +kernel)
set_option maxHeartbeats 15000000 in
theorem q9_38 : Closed 9 ⟨0x20000100030000000000c4000e,0x1001300130042000000310033003101f0,0x20002004000000001000300110030,0x100010021000f00cf0000000000e401ce⟩ := certify 0x3c492024483c14058906733728523583140137076336282220012984380018218402290136503503120006334b5468000c768c0c018102c8060429843800184983022900905e8a20026c2d27c1208d09290007773b036783155035000f334b5468826401360005000dc9505fd602546c9ab19a0a4a85282280013954683c24680484001814064a00082208228003190004558d0787000c886b0011552d762573240326023283140021331b003c762d820410bcfd14b806abcc067a076737250276001b0d9f8b59e2a640290839009e2535327a04098764076606720007763c000f772b54355035043783287f8007ca885d81576a1d094a02760001a451288009022921694c08890e003b334f8002625c68085a546806720008768c0011772b83045315001c332d8214013682800139873800765e5e09e2bce7ac6307490006772b606c5862034a0003773d023603223858005a00005e806c6c8a48071963287238000dca3af01b85030462500c2940835c0c4a7325000a332d5a00009bc6f59112068a73240006332b001c885d002228a5562800c005890005885b054700300002b651e900054984788468023603223544000a554b831482140047331b0ca019f02cda040a02769051288014cd2121684508390018d20f785c844800900779076606720008763c0001da00002f44848650aeb4088a0007768c0019772b04273845541532140024881d00ac762c0214e3431112064a84380094e368940c064a831550350006334b84581e002c043240048984784e84033156c0002906590005774b5325032753158438003c001a7c008472551e07398315503525440009334b8455001c554b821401360620062646752822010985387325023602330006326d076606720006006c0846034a752884580001180e00278c9170b9532408590007554b000f326c00060600047803093628001202402201e44605690004b60005e0ab46421ceb8451bc0a890028e808802ae01405790005774b000f554b7638d848348011c300a8004608490017e42bc13e95719d8a5a16e98b89e60c490009554b876406770013663d7324002d662d032602320036325c831482140058331b84658415008a764c50788405 (by decide +kernel)
set_option maxHeartbeats 15000000 in
theorem q9_41 : Closed 9 ⟨0x2002000010003008200000044000e,0x10009009b00420000003100bb01b901f0,0x80002004000000001000300990030,0x300470021000f004f00c60000006401ce⟩ := certify 0x8a00129062602628368871575381e092931ef00075ca06b81830a1906260262876824574800000734e0245708290004980a28c004390004662b000c667b00d83983022965481464498004298528899907972198052a0004662b01560480047a7c382e8810c1092982540008552d0014554d842800066005002aa780052916a8887086408b46c0ca09690006662b50885025541561440011442d002e557d87281464498004298528003dfaa0079195320669654800a28c3848326c3007690002208801190003885b000a554d0012662b8428360001510a9b240206295a0067ad0ac842d26456086906820007662b5088541561440011442d01059452a1800529862884286525402582540009552d571561740039227b743840350086553d0001080004d3892206292478f0000515090b0629002401e0169b64800529842800d874130000607e6c3307890006442d000e227b546854791801e65f95000629002a56303a90181e07298528000220a001290003552d000b772d841521440014446d576800127b000052a4c405698758003631a60000002e058a0005557b54680024a8a01837249e052a72015005065f832006290005552d84152144000e446d871521740020776d004f662d0001812321f20942066954682aa8b40022305a7a07595768007ed83374136c6007590005776d5644000e664b8428282201095088541561440005442d87283b691601e49805690054002769c000358ba3922409695868282201090002886d000c664b8428282201095088541561440005442d57156174001c772d003d662b74380ca019f3017a040a50785435840520440008443d00a0663b832829e90048c5000559457806260262876800751af00a531c9506590024480180300396058a0005445b000c667b87150270000484993e1423e002ca090a65488415000628051802a78005291cb60b415e568f09006609690006662b8728001200039c1a4600052900b4182cab419e5f96886000095906820008662b000f227b8428369c01400019a114062900b467acab4000181688617e095906820008662b872871250011224b0033445b003e775b5388000102002880090079216874088987680a0588004012046942313f240006c1c0303c085a00022880822003390004446d000c886d0012667b9128804407860579003d6c2f47c1216a88a80869000c2c0600c403190004885b000c554d0012557d87280065527160cd831e06694ca248c54480847e08690005445b68740787571561740010772d408862340045883b4078532540355315613400a4332d8214 (by decide +kernel)
set_option maxHeartbeats 15000000 in
theorem q9_42 : Closed 9 ⟨0x2002000010003008000000044000e,0x10009009300420000003300b301b901f0,0x80002004000000001000300910030,0x300470021000f004f00820000006c01ce⟩ := certify 0x790d8c69805390ca9310004390003552d418873840386763875387438280808880119852824001403c5351b170629fd0f470011ae60f2baa8083a0006446d120000c51a8004190004886b753848340015552d763882042368001d883b2a0001418b491300063926747838004a740f87e9c6c80b0278110939543573840009883d7638753828087344840520440018443d23180012000000aa450a0539832882740888011975387438340138066f4d9ee0063a4688d2819b400a25e1c9752a08090006886b000e883b08880119753873440004443d001a662b842841257238821402a218243802047a418868747838002c3e1223314c83062140000939583541887384000a883d75387438280800042523501e040a001e1d2028500a8005193cb4900235002a0c06790005774b000c554d12002b00156312d01af6084a0006554b06870002fa074d6a0d2965340021c3b40a196c5a46800146f0c6885208190006775b07470048a89068402014063957440006774b941705800a0004008aca082a0006554b0021446d8428000668006c2624860c0007297548aa4617280792057a07471e9c90f0b00a0c0006790005774b000c554d3f19e91a1f5758d901a009590006554b42884b450083f995ef1a0619786458340007882b068761440029442d0626006c12179c0073d86a00072985287e00780548ca9e320689845828dc09b0dbe1e6a4e037a19a03878b920d89001ab005002a050005790005774b0010445d75380019552d84154625826482040026226b0093883b01b109c319180639012c408007196ac6042360ba09390007552d78380012e4006c00cea86016077973840007883d75382808734484052044001c443d00c9223d000b01a002294e0199200496010006690005225b546800867435004ac800418c073a0006446d743886286325001e0184a403258005295468002a01503681235e054a0005446d8628000600a40ca00329852800028028011987281200052348c404290004772d04578254000c552d462582640015662d840520440027443d7538823482040042223b0136663d0048009c5a481848262207695835842840255268002600d2962e480642c00769583584280b01b182884606ce06695088541561440008442d0012662b0386743828080288001ec1f9683c718508b609292400006bc535211b06290005886b6c01992003f2013406890005446d4834526882040004984500d0046902460a50031e056967440005774b546800042523501e040a01413229cbd9735484d33a42095a07470072f03c8a611100d80407790006774b0010554d00360030ba7bc7ae324307590006554b00690e0b4d83c490fe3c082a0006776d0026886b005a002ca750744e03c242c2096958680be9fa81a14a45416025c9dc0b690007886d57680001cb00ae90d87806090005776d074700143459800be67831c485280a0957440008774b56440025446d842800486a00cc08128a5a66075975480064b009011c040a29e900400598055a0004775b074706c31400500004790004774b0011554d3672c017005a527807590005554b42003610000c101c0659507847650007776d42886818130625364d5a0409786408665415740506825834000a882b61440039442d0097662b00b1883b0096b800f64326fc070902670214e2c98612064a0078003a30ba3896003c074a846828a001290002664b000b445d00b70035484c61d0666c085a0006445b0019552d1c3c79800840001a06395835543506720008883d5078280884052044002f443d23180106663b0603240c01c3043958747838002ac66003396835418873840006883d763828087354b424cc00338c7812075a00668278780005190004554b652800180c22023986280b8a17306e26e9ce24e6c84dc3620b89763845250872000b662d82540012552d8428120300c3484404296818614462040007224b4088002b883b2318004ac81fa3e0b0741c60449e097a63280c5700154ac9c5b96a54082945350007883d735400360c0018a8091a05890005883b842841257238821400ba000e4d2004708096087a18540000ea8c1e1606390005552d4188783800018eae0002d82acc24031ce16f0a39841545357384000b883d28087354378700178005a0d8c05708790786453508724834000a883b002a223d840034a047200601c429082985355468060a8c00032900c58e1a44800529360138028859801406290005552d000b554b841521440012446d8628007e0025666800ba8842072985288415462553258264000b662d82348204002c223b0077663d4078403500ba553d00022644c1f1d60f42d96111e9a80a2a00a4912a121e4e2707000789087607820008875c6c800648192425052ce4092a0006876d0847074703000076674484050004874c3044042738085415321462040028881d (by decide +kernel)
theorem q9_40 : Closed 9 ⟨0x2002000010003000000000044000e,0x10001009300420000003100b301b101f0,0x2004000000001000300910030,0x300470021000f004f00000000006401ce⟩ := linkProof 0x331d3708 q9_41 q9_42 (by decide +kernel)
set_option maxHeartbeats 15000000 in
theorem q9_44 : Closed 9 ⟨0x2000810003000000000044000e,0x300630013004200000031003301b101f0,0x200002004000000001000300110030,0x3000300a1008f004f0000000001e401ce⟩ := certify 0x664b800028c04597858654821346538652827186575606c8046034a74388548001200012430e018054a7438c3079a30010605692134036728180007884d60cc0264034a0003884b271821440016664b136d69e7e0001946064a85485a6c4de7e0001946064a4e8aa8008e0006320759213463040007884d606c0846034a0003884b0013664b27082044001d334b003c885d00066c6000a20369652828182718658565750009885b0214e0099112064a271865756525402582540009225b003c3600c6780004504e075a40886548652827186575922612180200057927186548c08620e0031900d922336280180606790005664b7428000b884b7805064aa1960529742561440006224b83287e00006e68048d48068a418841250007223b280873040027885d00124b000e6004840569652848542818271865856575000b885b0214e0099112064a271865756525402582540009225b4035004d335b1e1d69d240001b3c0669785821346538652827186575ba00378c019be274215c083a853800859f186406340005a360c90979270801b241667410191a1007404490dd0b49831582142754000b773b21340016663b001f885d2244a2ee40040ad506490005885b0600c004f6425be6060a0005225b0014bd202b06045a6528875427186575001200039c1a4600052967188214275473040009885d2244a2ee40040ad506490005885b73603d61f4f8050a657565250272875482540009225b0025335b0847004a95020143044a87547438271865750008884b2a860066000c5909064a2754857567183708312550258214000c224b01800186508873153848008520ee6001952d0649831587541364b13d026a043a6838004da2826709812406696874087607820008883d000f773d280821346304001b884d0080008607372134653865750006884b270850352044002d334b00a9445b0136005c31b18000221f061a65750876078224c001b42008ae12067a2094007688801632064a0005332d085760cc2064034a0003885b02643454a36007000be7e64009890007887b6548398792004900051a657513ad687fe0031b3106492678001238013603090d05490005667d000d885d0006067c020903490004885b001a554d37088214003a327c0006700a8c000980055a0270120004f9268f800142ca090a083332547204000a885d0a5139000280045a0004885b0006700a8c000980055a82540006335b654800012004454a890a06696588653865756525005a0013f92332606d0908490006885d5a2d0018bbc0c2e0d95d08490006885b0c086640036968748754835482540007335b0022554d0044325c418841354125008d331b4078 (by decide +kernel)
set_option maxHeartbeats 15000000 in
theorem q9_45 : Closed 9 ⟨0x2000010003000000000044000e,0x30003001301c200000031003301b101f0,0x2004000000001000300110030,0x2300230021000f004f0000000001e401ce⟩ := certify 0x1278b49f8870519321462040650280c30000439213463040008022808220329087607820006873c05272644013628180091e8004866045a078237583644652835440a141049ca04289c06399d9158126a34994208fc097a07820007873c2858264465382d840229732872848238822808220329832507820005332d0a510844d084042a83240005332b063706270015335b0028225b0033331b028a028a42629c14290140bc094928450782264425440132234403126304000f334b0058872c046745780680ac00032927652134630408700872087607820004873c08670136281827188808011a05428808011a12519180780c0429876537458204264465385d272712713920dc0869001828c19e02400e05298728006d38028cd0801406390001327552855d2d54680158084908720008883b000f332b08f014013159c5fc1d65962e01820b8a37258274000a772d374582040025326c002c335b846504670039554b003d325c413541250044331b0056876d00d800ae9ed9ba001596078a831521346538254488080119375865280004041787ba5014c168f08790000a5a0c0324661040045a0004332d8628ee00214a10e0037ae843081982640007226b0018225b001e335b0210021262040003224b206580700339213463040005334b013605400542158ec549acaea000002009393874087628580782275865384a5298a110409dc0068907826600d804848e033406890005327c86388628003600062401e090058a3264720486250008326c0019335b0027325c41354125002d331b45780067876c408840780080008674054858004004030300043628552755213463040c0169b31ac4c7fe060a8368003000090d392136050a0005663b28558315000f873c084706006810024a83153755312582140007224b018001867315384801300313370063173a402ac206590005873d285521346304000c884d275520440014334b0037874d003b885d04560542005a00003a4e54905411072900022288ae2503290004663b41788428671883153708402582040013225b0078000556274000ac6c084a006c015222552500062900d2378ccaf990c4b0e0007f0939028e0096e8a09c739534380009890007882b0010662b067700361466b43a7800ba00071986740007667b00500b88aca0b2500100080a0006887b00216d2062d084e8b8cf09590006664b0031774d040e1e842c91e4006481508820000b59846800ce001ac728328182c2f00009390007664b84280013774b14d02f4a080e047a842561440006224b045706c0c0a5033965880004445b7328424ed81030848c000759826880c036c003190003662d01de73118e99ac912385996009596818002a01890a79748005890005882b000f662b2d3249f1b199310908590005664b04571eae787c443c9c00076982687001aa2dec0005190004662d360dca9544003f0c0619681800c30116020a1e8a7858563c66000769562b368dcb000022084e08190006886b000d776b0012882b001a662b0028445b417841250050223b843827084035830400b4335b01360210021262042d840229732872848238003014c04a870419ba484db0785c85885d1680000a49001e2c001c7e005a901f07190006876c36250010882b0016662d003000090d48e136050a82380006662b7802a45aa0100529723400506c000239015e42827223e8ba1dc39e87e0e30b4982340009873c6325000f882b82280119832507820004662d08f62721fa4af05045818415b8a20b8a83250009662b0027332d003c00c6c601a024058a823506100086020a862583240005662d5e2f0d05a1c76d600894082a83240007662b0016332b0066872c0857045605422d84022983282a00321805cc42e0060a0005332d8728600914c1e280053903668628004513a884c8a57052000829038600028aa2010a0783180325207100042902d6408005bb8a76938cb00409490007886b000d776b0013883b001c663b5a6c348fe3c000e0f124080a0006662d002c332b2d84022983280052048aaea480580102080a0006332d8274000c772d02caa68cb3ac240004868ae8090a8628364400fc460066a800d2564e078a00080228082203290004332d872818a614a9e000053912018d4530c604490004883b7638006024ac408004390001327500295d2d546ab02a084908720008883b000e336b001b332b002a662d086948ee04298328372582740006772d003d664b0457006004c048c4042987288288011903668628222001290386001802a2a45d278005690005883b000a663ba9630018e49e057a76250005662d0017332b222001298628652582740005772d0025445b3708820400b0325c41884178413541250124331b0235875d (by decide +kernel)
theorem q9_43 : Closed 9 ⟨0x2000010003000000000044000e,0x300030013004200000031003301b101f0,0x2004000000001000300110030,0x300030021000f004f0000000001e401ce⟩ := linkProof 0x875c q9_44 q9_45 (by decide +kernel)
theorem q9_39 : Closed 9 ⟨0x2000010003000000000044000e,0x100010013004200000031003301b101f0,0x2004000000001000300110030,0x300030021000f004f00000000006401ce⟩ := linkProof 0x871d q9_40 q9_43 (by decide +kernel)
theorem q9_37 : Closed 9 ⟨0x2000010003000000000044000e,0x1000100130042000000310033003101f0,0x2004000000001000300110030,0x100010021000f004f00000000006401ce⟩ := linkProof 0x871c q9_38 q9_39 (by decide +kernel)
set_option maxHeartbeats 15000000 in
theorem q9_46 : Closed 9 ⟨0x2000010003000000000040000e,0x1000100130042000000310031003d01f0,0x2004000000001000100110030,0x100010021000f004f00020002006001ce⟩ := certify 0x810081683648264671807000706826402320322830482040320032602330323de3246c1440000ec5d2341ee0a19728438080232000a328c7364681808200236738473048328003d2360022939460619730483250007332d0320023383240003332b541561840015881d0029327d01201402a90a05298428541581288274370882648204000b327ca002010a000e82c49409ae00051983243254023285250009557d40787364726468189004454aa4090619002401e91f00b49c055a84050006874c54156184000e881d0021325c08280119752803263808023284057364726468180040040360000a8b8e82d272108b08198528370882040009874d2cb20219374483243244720484050007874c541561840018881d502530440026324c6174008b871d631862186144000141b002198528032602320001396486c7241e066963280005a000295804090004332d32002c238294f22de4e608590006332b72180015762c001e60048c01c3a4050a03237218718406720009768c021002165235009c600764989800064973240006762d03260232000d325c50788138541581288405003c871c0200020200580106020a752838080006600040c803190004882b0006600040c803196d872000b06901ea811809190006882d38080006600040c803190004882b0013552d47642364631800ea109688700022dcab41180919752812ccf00006c6b20006790005552d74280050500262004444c20707190006442d732882382c600a06036a5315830472348215a8bd3a800003d84ba9ee0809830472342a5490000002644406190005882b000f552d47640019332d036b12b0e00c056a523540255215486483240009332b61340041331d0066872c681867180014606000a80c0a051973848328736400058c0050f2046a820400580106020a75287428380801c49202000c052a0004882b000c772b7200d8000185b644068982040600053002197828001e912000500a830519437876b82846781b702e076a1834812503c2041948340005553d000c773b0014882d380800604e5a0000420f903e0719087248240008882b40780026772b002e552d36a28424007a0034076a541574057864824482048af630007c441872076a75283808724484050009772b502530440017442d005c332d012014a8090a05397438842840255215820473243c0048b00600334a061975384834820401cc070be2c80028063a1a3409190007772b402552150013883b012014a8090a05397200d8016180364406890005883b4078000c553d00010c34021975385035521573448204732484052044000b443d7364003b332b681800400403060ae0c0033903162404c865c4c238400089a2c50b1985382708503557158304000d334b003a00c048f29018d27907495025304482040009224b001d874d007000768475057784050005874c54156184002a881d63180800080602320322730483157204821500022088011972388428832837088204424968000166241c0669531582380007772b0002200a01098204001e000c1e19e5dc30440729730483250008772b000e332d06ec21e8a838c0f20c8575a04b2c0b09523573248204061800b40219531583240005772b0012332b68180004a4832a4704190004a4231a440419732872848238288202820319832507820005332d000a2b4d04254d10051a83240006332b0016872c40884078581557155415531561840023881d005b325c00ead26044c00a36076a6818531572443808542584057204821550253044000f324c61340077331d6174014b871d61446124060ae0c00339123402360673076303228304000280820282031907660587526806720008763c0817546800060006a0c203194e00d9406000335006195268731806720008763c0787213800726c5a940066008a800759831537658674067652150762000c331d001e768d22800139376407665268067284380007012b8002aa1505597818001e01a007000160050a0005881d5035000e334b54680018768c82048220012a84383c22c0a2119ee980080963040006334b842806000832021968286e17f5828012a4a8d58cd1b20a69781854250009882d07660763380830440013442d7318213800c0c63980616678962821870a49830407667318541506723215000d881d01263d9c6858960010e5595809590766542504270327781853153808067282150010331d71240045762c0602003202198428246c00f48001ce26064a0005224b84580002080801198428004282000672003d1286070a0006224b8455000d554b213800430d2040e0044a820452681804a80031400489531538080423821571240009326d076606720013331d78188465841571440035764c5078840500d0871c028d321d (by decide +kernel)
theorem q9_36 : Closed 9 ⟨0x10003000000000040000e,0x1000100130002000000310031003101f0,0x2000000000001000100110030,0x100010001000f004f00000000006001ce⟩ := linkProof 0x321c5068 q9_37 q9_46 (by decide +kernel)
set_option maxHeartbeats 15000000 in
theorem q9_47 : Closed 9 ⟨0x10003000000000000000e,0x100010001000200000031003101f101f0,0x1000100110030,0x300030003000f000f00000000002001ce⟩ := certify 0x1000102 (by decide +kernel)
theorem q9_35 : Closed 9 ⟨0x10003000000000000000e,0x1000100010000000000310031003101f0,0x1000100110030,0x100010001000f000f00000000000001ce⟩ := linkProof 0x861c5015 q9_36 q9_47 (by decide +kernel)
set_option maxHeartbeats 15000000 in
theorem q9_50 : Closed 9 ⟨0x2000030041000000000000000e,0x1000100110050000e00310031007101f0,0x10004000000001000100210030,0x100010023000f006f00100010001001ce⟩ := certify 0xc0042034a060006060007b6022224054a6848743874287418746506400456000280e0024c0419000600c64008035a713881040006004296426a002654075a81380007771b012918480390055a73158104000600c64008035a0004771b000c331d0058402202690077b0a048cc04693708012918012390055a0004771b01878428000d327c0012331b0031321c658865386515b3db7c881980000174e50869086771040008885d000280e0024c0419f1b221832e1f061906c64446035a813801292a00050a054a83150005331d00584022026901292a00050a054a84280005327c000a331b0017871c001d321c653865150025885b006b875c006f884d006600154ad86c4e005a074a74886848508874387428741874657455000666c408670359009078668300393a0619732800c07807c005335a06490005332de1452c99381405790004332b82180014872c1830ae61e00e0012065a0005321d18581758653818a614a80780053903268218046ac4c0031902f6505521369c5ccc8908ce09890007883b000c223b42008181c84006800639842872150007221d136875381201a9004bc004198218001e4a3a8000e1d4055a0005321d8765000d336d1674076781040031875d16440058884d0068554b00e4326d1523184c044a743885287428741874650640045620012b40e8801632065a3818240182136008ae12066a20012b40e8801632065a0005332d000c221b002e104596028034050a0005881d3618002629403e038014054984387318022a4e9d01598215a363e9d0092a83150008331d21540012116b710485280032875c002c00ae7eca00ded8cd07297104852882040009876d0041884d00d22795d324a360247e087974880316031368487438852874287418746574550200052601b619da69a86306000409150959286836181256d80f009c907907593c1b0aa1b000122906590005112b000c886d21b4021982180c0001402a46044981240005221d019c199e619d4a00056840b4091a8318c60e04c6034a843873150005331d000f221b001b116b752881040036875d003a884d004c554b3608009a326ca2d2543e06f000880729021602137154710481380364c07925a605698318815481040007217c0007b6880224054a684874387428741874650300043626c02a88063c3c5407690005873c5868576836280c080664036913b4dbf3c0001946065a810400b4dbf3c001d346065a821800b4dbf3c001d346065a82150006221d13b4dbf3c0001946065a82140006221b0016217d60ca0008035a81040004217c0024223d845884655674002c876d003a884d81819648002a050987687438362874287418746574558644000c554b0053213d0c08066403698618741874650c08066403690003884d06100616231574187465745586440007554b0014213c006c2e8115409909ec6c08493214021638087154012272048515741874650640045600242430a21848002358075a81540007875c91fd9f0009da055a7515815481040007876d0014884dba4800ea306c58b6074932140216380802320122508874387428741874657455010001020300043619201c32a80005292874087607820007873c1868362821b402197218718481280054000400c69b1e064971240650018051800449016236066002be11106649320949078281240009872c32150010881b0018221d0210012382140003221b180310c54806048a7438284583150007331d002d226b003c871c0228011982182a010f00018b9885065a0005221d871862401403078a0529023683180045510004c27452b829081902860002aa28011a0783033001a88002606a80cf191e0919000114302400156002c8f12e08490007883b0010773b0016882b001f332b5a6c1fe483c690007078085a0006331d002f221b0228011982180061e5202840044a0004221d8174000a771d27588104004a876d129aa7a04f0c04490767321402163745012282048104000b875d0099884d00ab554b00d2216c360830540154325c02da874d0006040a00ca0319011c338ce202600511868029094a3214003019201106044a000194371ba208c40091300008890007554b000d762c0017321c002400a02c000a9e054960440095400619420689752836080007321c000e761d07600766067337080763360830540007325c5078843884288418847584658405003d874c (by decide +kernel)
set_option maxHeartbeats 15000000 in
theorem q9_51 : Closed 9 ⟨0x2000010041000000000000000e,0x100010011005e000e00310031003101f0,0x10004000000001000100010030,0x100010021000f006f00300030003001ce⟩ := certify 0x600060600080042034a00613a43a011213c06697438380816280453752874187465720482680310031681257214021602135644813800062405301a04090216012283287138564484188318000b217c0006020c0826034a7428821521350123831474187465288201092c64600c03090003873c58685768001814f0963a840000f60709831428820109001814f0963a840000f607090006883b000a773b84588765846556740017876d03670023884d0031e0c001c0045a741874657455864485440009554b003b213de424127e2c8400e2077983158214021602136848743874287418746501000416213401222c64006c0309000136417d9355400298f2b208690007221b000c871c58685768152001cc044a841800036404024a8438009b00160209282201090002227b0007337d000d771b84588765846556740017876d0367002e884d36158c7e5a3c0013075a742874187465745586448544000b554b004b213c009f326d00af874d060a0006020984588438842884188475846556448405000b874c00c1316d00080042034a060006061520190c044a7458023602336848743874287418746506400456001800668c4004a4050a136826388538002e104596000a34050a00287285ba400e800519a20801190002771b0412bb83374ea0a2065a0005331d0010321d0017336d85180022875c06400456851881040004876d002c884d0100051674187465745585440006554b0041326d0210021637088164012202128204810400aa0d0bcd26202815660809831874387428006cf005e00c182606498218009301a0030a044982150005221d0210012382140003221b009301a0030a0449021272040006886d001a884d01000516745585440004554b002b217d7830000484c0237e060a01228328743885188418831881648104000d217cc43f4204c902d498006c082a74287518280883157418746506400456000e014a0298001a055a85180006875c120301a0030a04490212820481040007876d0013884d010005162808831574187465745585440008554b002b213c36080072326c00b9874d001800e01e00080e051a721802585400028a6c1691840a700909004e6c16ea000020e49c07590006554b7318321571240012321d00013e51209987e001b0765a0889751884584200027150078a2a06590005554b36080011321c50788438842884188475846584050034874c00f4316c (by decide +kernel)
theorem q9_49 : Closed 9 ⟨0x10041000000000000000e,0x1000100110000000e00310031003101f0,0x10000000000001000100010030,0x100010001000f004f00100010001001ce⟩ := linkProof 0x315c5068 q9_50 q9_51 (by decide +kernel)
set_option maxHeartbeats 15000000 in
theorem q9_56 : Closed 9 ⟨0x10001000070021000000000000000e,0x10001000100d001ce00310031003101f0,0x1000c00001002100210030,0x1100310031000f002f00100010001001ce⟩ := certify 0x1000102022801196218617471280a018ec002540409f0174908005c86d8b10ba2d00a49001c1e2c1f7e00005a9007090006763c23150010771b0016331d0024c00d8d012384055a71280006331b000a01831e01490005196124000869800229023e15e4280e38ba2721dc39e87e0b4971240009762c3215000f771b220a0109721506720004331d04af8f62728a20501fa45818415b0b7a72150009331b0028221d001bf00906300680057a7125a92c0c400908055a731572140006331d2d2f179281c1a3b6b004081a72140007331b0017221b0068761c078706871501094e69c000360649731800086c2002393878382838651501094e69c0003606490005778d00754242659c6000002407490006778b0015213d351d241bf9e00001d5200849231578180008213c0027768c00022002010a38683815020308c0024604197618000301404946044902367318028801190276000a600024a9749e05390005772b000a332b00060c602046036a63150005331d0019221b028801197318381571640005661d265871040029768d016f3248043938783828386538159f002d2139200199303608490006778dc52d16abbbc00061706c08490006778b0008c664033937647684728471840007228b0020768c0052218c0847380885050210021272040216021371048138028801198318815481040005217c00800086584874287418745500e69499450b053902a00129723800010d062a400419aa8a010a07820003871c01260123000b883b00b018c30188047aaaa8011928740003217d08760782000b223d001d873c08670767003d80c1e7800d52066a7868362836750084554e69c0003606490005886d00424275659c6000002407490006886b0017876c1800df9e2014aac206497215312401263745021282048104000c875d004c884d0054213d0080008676185848742874187455007806a0031900328ec002540409ba4843c0005c86d8b10ba2d00a49001e2c1c1f7e00005a9007090006873c23150010881b48a02000091e0519821507820006221d06030810025a831582140005221b0025871c086707673a480d5bf9e00001d5200849231586180008876c4e00280540051e60060923153745012282048104000a875d0042884d004b213c008000863615584874287418745500b798000112046a367836150081818003ce04198718006001404946044902368318028801190286001800a024a9749e05390005882b000a332bc6602046037a73150004331d0018221b028801198318361581740005771d275881040028876d016f324804393688362836753615005a27e139200199303608490006886d5a2d316bbbc00061706c08490006886b0008c664033938748764826481640007226b0020876c186e039e2015694206493214021606733745012282048104000c875d0060884d0069216c3608011d765d3054 (by decide +kernel)
set_option maxHeartbeats 15000000 in
theorem q9_57 : Closed 9 ⟨0x10001000030021000000000000000e,0x10001000100dc01ce00310031003101f0,0x1000c00001000100210030,0x1100310031000f002f00300030001001ce⟩ := certify 0x2280119de00409ccb48a2fa10000839386872180008762c0228011972187684718406720006768c81280024488cc0091824064900c30880025a732571240005762c3215000d321dec2b15a203802ab19074085a000174c6003d5328415bb4de085973240008762d013703260232003c794249c00598063a01363c00021529122e30061963286274723800022a2a0109732506720005332dec2b15a203802ab19074085a73240007332b0018331b0020762c078706870122049aa16204002e24278a09090136002a01c1de4921be050a2880013937640003326d000a331b768406720016768c004f321c08471758165885388528850506000606745586450080008665385848741874550228011900150919025a8810f42492ca0a49367882180009872c022801198218876481640005876c612818581758653802280119821881040004875d001e884d0026326d21b40219721871848128741874550200052621b40219821881040004875d0008884d36080012326c00800086653865285848741874551224008cc0091824064900843c365600304c2a78078a832581240008872c321518581758653865280c000d405a4d0429016933c8041983180c0001402a4604490004331d000a762c87188618016933c8041983180c0001402a4604490004331d8164000b761d812481040021875d0037884d0040321d0080008665386528584874187455562b3b2203802ab19074085a001201ea8a30e900055983240006872d0137032602321e3c014249c00598063a0136f21529122e300619732872848238aa2a0109832507820004332d562b3b2203802ab19074085a83240007332b0016331b001e872c0867076700126a92216204002e24278a0909013672a1de4921be050a00393024418770309000085938740007327d000d331b87640018876c18581758653865285a00439a43609ab13c7e086a06728618374536453214820400681a1aa91d740089ec070a0080030a6d32d229e2d2087a009c000033d8564812ba074901700005608218408176f8c20949078607837315000a763c0012772b001a882b0c9c3002b58007c2067a731581340007332d0136000198a04a87041982382d84022963286274c0036448e136050a0004882b000a772d374500036c17490ae40f05885d1680000a591e2c7e1c005a901f07190005768c82380010772b000324a2620004296234832537450032b00a30000459027215e4288ba23e1dc39e87e0e30b5972340009763c83250010772b0019332d6c751200030002582122080a782582353745342f178382d76d600894082a83240007772b0012332b0053331b0081762c0c06062a036a362818a61402a780052902368318046a4cc00319001800a024a9749e05390005882b000a332b000204660c60032928640005886b0019776d0003a262ee08635100009929d0490a1987640009776b028801198318362581640005226b003326212365a0013f92080a0006331d75283645003b761d810400cd875d0120884d0129321c01ad765d (by decide +kernel)
theorem q9_55 : Closed 9 ⟨0x10001000030021000000000000000e,0x10001000100d001ce00310031003101f0,0x1000c00001000100210030,0x1100310031000f002f00100010001001ce⟩ := linkProof 0x325c q9_56 q9_57 (by decide +kernel)
set_option maxHeartbeats 15000000 in
theorem q9_58 : Closed 9 ⟨0x1000030021000000000000000e,0x1100110001005001ce00310031003101f0,0x1000400001000100210030,0x1100110031000f01af00100010001001ce⟩ := certify 0x84008460863850557486438642864186455 (by decide +kernel)
theorem q9_54 : Closed 9 ⟨0x1000030021000000000000000e,0x100010001005001ce00310031003101f0,0x1000400001000100210030,0x1100110031000f002f00100010001001ce⟩ := linkProof 0x874d q9_55 q9_58 (by decide +kernel)
set_option maxHeartbeats 15000000 in
theorem q9_59 : Closed 9 ⟨0x1000010021000000000000000e,0x100010001005e01ce00310031003101f0,0x1000400001000100010030,0x1100110031000f002f00300030003001ce⟩ := certify 0x6000606084008468538852885180863850557486438642864550080008685440003874d0010316d0100041664550080008686587538752864557518741885440009874d000e316c (by decide +kernel)
theorem q9_53 : Closed 9 ⟨0x1000010021000000000000000e,0x100010001005001ce00310031003101f0,0x1000400001000100010030,0x1100110031000f002f00100010001001ce⟩ := linkProof 0x315c q9_54 q9_59 (by decide +kernel)
set_option maxHeartbeats 15000000 in
theorem q9_60 : Closed 9 ⟨0x10021000000000000000e,0x1100110011001001ce00310031003101f0,0x1000000001000100010030,0x1100110011000f01ef00100010001001ce⟩ := certify 0xc0042034a (by decide +kernel)
theorem q9_52 : Closed 9 ⟨0x10001000000000000000e,0x100010001000001ce00310031003101f0,0x1000100010030,0x1100110011000f000f00100010001001ce⟩ := linkProof 0x864d05460452 q9_53 q9_60 (by decide +kernel)
theorem q9_48 : Closed 9 ⟨0x10001000000000000000e,0x1000100010000000e00310031003101f0,0x1000100010030,0x100010001000f000f00100010001001ce⟩ := linkProof 0x864c q9_49 q9_52 (by decide +kernel)
theorem q9_34 : Closed 9 ⟨0x10001000000000000000e,0x1000100010000000000310031003101f0,0x1000100010030,0x100010001000f000f00000000000001ce⟩ := linkProof 0x314c q9_35 q9_48 (by decide +kernel)
theorem q9_26 : Closed 9 ⟨0x10001000000000000000e,0x310031003101f0,0x1000100010030,0x100010001000f000f000000000000000e⟩ := linkProof 0x860d q9_27 q9_34 (by decide +kernel)
set_option maxHeartbeats 15000000 in
theorem q9_64 : Closed 9 ⟨0x100010001000100001000000000064000e,0x100010003000301ee00110013001101f0,0x2000201e00001000300010010,0x11001100110011000f00100010007401ee⟩ := certify 0x2a001290664014300031e54060a00181a00a2de84fc99c007290006876c009c6624007e1700e8fc070a657405620008875d0017653c284531882745317831250600619402293258004061a00229718871250c000140494604490004331d000b652d8204000400c300ce046a6238020a571560006c3913dbb3a8090a0007332d82140006426a004200265496070a826800066400008c030a0004662d028801196086046c030a87580004653c0008662b0017332b71887125a862180164b0050a3815078232140007881d0006a000062c030a831582140006331d003b652c00186000440d2a002e8a070a0103698003da22541560108a09496358287565846574056200440838300502005686070a0006225b0014885d000631801200a524050a685823186574056200800d80780e0429631882140006225b87550012335d004c00942013910006292674065225740008667b71887125a800120142a4057a0873381532140007881d0006a000062c030a831582140006331d004d657c3745009f871d0c00014049460449821431258204000280e0480c04293125862879436002e442061a321482680006763c18001520681e040a3214812502a001298315856482140005331d000a28a0036c0a16051a82140006331b0015765d002a0000120142a4058a3214812505200266831582140004331d000a2802836c0a16051a82140006331b0015765c06100086020a3214812501702f0b60008f4b80500206090a831582140009331d002c67914000de28c5db725e091a82140008331b001a762d0007a428c512054931250652031273048358000c00660a0e030a81250005653d008c02354e458cfe060a312587580007653c002a0000120142a4058a321481257805302a403605098315875482140007331d0a0028503366e116061a82140006331b0018657d000e0006082c038a3214812514700029001a040a02760e003e0351043571c740082963040e940805c7dca9d6062900f6388a230162390005aac4090a0007663b000e773b83587954e4cb803c06498654657405620007553b0021772b83158214002a331d0a1428003366e116061a82140006331b003a657c006f762c00c9752c00d2871c (by decide +kernel)
set_option maxHeartbeats 15000000 in
theorem q9_65 : Closed 9 ⟨0x100010001000100001000000000060000e,0x100010003000301ee00110011001d01f0,0x2000201e00001000100010010,0x11001100110011000f00120012007001ee⟩ := certify 0x12001260006a0070008037a02280119606c0e0a03292e08048e030a0003882b2540299804090003332d00066400008c030a0004332b71887138206c64600349375807820005881d6218001d652c0021327d00c10026020a37583725812837450007327c0006a0070008037a0048307a001f00006aae070a631871380228011900a000672b4a033006490005225d385838755784087700c80026020a02280119657405620004337d0009887b0018881d62180023327d00c80026020a8128631837450006327c61740032657c0064871d02280119000e00093c300e9e0549000110430a425cadf000acec084976540008765c38580010752c00821010a43328283ae8070a25a31b1c0409043261800040422232a00c3d8aae0b0a72180009765c3855000f325d022801197218056276840652758471840008768c0021758c813881280039871c0061b403891905290001c8b80180ded004b103f8080a821531780009872c087008760783681808732188671821783845374500012676018013900300a344080a821531780009872c61240016652c000195805180044982150317016933c804190003653d00652a028487054982580005653c00f8429d0000bf669ed772ae090a3745321582040064a4120300054982150064a4120300054900ce308084f86b0f8f800206090a32580008882b000e332d2a1860c00000174a060a82150006332b001d772b0064a4120300054932150005881d000195805180044982150005331d61740038657c000b900012300298057a3845827802a001295328681807833845527482153648000120c3df48060a87250006332d0010772d374536273d801d4872e0d0c60849532871386818384582150084f001e7c40066060a384500bc2d9700008f4b80001606090a0007882b63180010332d1262000001da040a82150005332b0024772b0c99d0a2b110f4ec084963253815371505623215000a881d0282ba014ba20549056282150006331d61240055652c00a3871d0054a953637d006c062a8304327832683258321582040c9bd380c270e11a084a3215865802a001293658384582680005763c0009262807aa050921383600e813700c09c8060a35640006881d00122b900a2003703d26080a7655326885643215000a881b0120021385640003331d001e765d000869800229006e5ce056623e9e074973250006335d3845218821382e9641b3424e2681691a094932680826082338153215000b881d3c005a36158c137e072a83043278326832150009881b0001bc57000e8a35a000d5fe080a831582150009331d0031765c1505019204093654065606538578318ae4e9564c87c15258090a3215032237848758000a653c3262009e440e568007492188731821383262009e440e56800749321537540007881d7124004138378600266c06496304328800720a0000784267988407198304021d2805c7d4f9560619007802d368cc89fe060a0005883b000c663b0015882b32787865363809bc05098325875481240007772b32150029881b820a0109821587540004331d0043657d0a5000400190040a2188731821380001385542801e6006096574056232150008881d71240606478603196304009c6624007e17e800fc070a657405620008553b3288362c003543c01c4e0649857473681d6c42720661acd2070987550006663b03570010882b32780e003e035104338eb940081963040e940805c7d4f956061900062066640c030a0004663b000b773b83587954e4c0173c06498654657405620007553b832581240020772b32150045881b220a010965740562712482150006331d0061657c00bb762c011e752c012b871c01f9321d (by decide +kernel)
theorem q9_63 : Closed 9 ⟨0x100010001000100001000000000060000e,0x100010003000301ee00110011001101f0,0x2000201e00001000100010010,0x11001100110011000f00100010007001ee⟩ := linkProof 0x321c q9_64 q9_65 (by decide +kernel)
set_option maxHeartbeats 15000000 in
theorem q9_66 : Closed 9 ⟨0x100010001000100001000000000020000e,0x100010001000301ee0011001101d101f0,0x201e00001000100010010,0x13001300130011000f00100010003001ee⟩ := certify 0x63210c00298040a361838453745364552049b04e3c91478060a28182718261831680008862c06100616061006163645256431250005321c0009865d000326712486054936540122520419450246044936540004862c581857180008683002192645316831250006321c0017865c02280119521800406130021951240004321d5818571851640c06062a036a3628612536151c22e2ebdede0741e24c09495765384537453214520402603a33631805495318000861a0022920001d89d0266000a8a808495865384500a5a2a1541c05390004882b000e552b0013332b989420139100062925640005556b0021872c6188612500066400008c030a06100016020a83150004873c08670025a47863000549284531885868989420139100062925640005886d2718000f556b0084b005b6cdb1bc067a37453125516482140009226b0027331d0059876d017001760002876c36450066321c02280119521819402a46044932158204016933c80419531819402a4604490003331d0009762c51240011321d51745164028801193658362806730763361507600762076606720004768c0288011900440aa7e9c01b6c06498765765585640008553b0a82010952040003881d231800060a00062c030a831582140006331d001a765d0a60602c030a5318067371253615516482140009762d374536450036321c0050871d00c6861d (by decide +kernel)
theorem q9_62 : Closed 9 ⟨0x100010001000100001000000000020000e,0x100010001000301ee00110011001101f0,0x201e00001000100010010,0x11001100110011000f00100010003001ee⟩ := linkProof 0x861c q9_63 q9_66 (by decide +kernel)
set_option maxHeartbeats 15000000 in
theorem q9_67 : Closed 9 ⟨0x100010001000100001000000000000000e,0x100010001000101ee0011001101f101f0,0x1e00001000100010010,0x13001300130013000f00100010001001ee⟩ := certify 0x1431b990419 (by decide +kernel)
theorem q9_61 : Closed 9 ⟨0x1000000000000000e,0x1000100010001000000110011001101f0,0x1000100010010,0x1000100010001000f00000000000001ee⟩ := linkProof 0x851c4088407840684058403540254015 q9_62 q9_67 (by decide +kernel)
theorem q9_25 : Closed 9 ⟨0x1000000000000000e,0x110011001101f0,0x1000100010010,0x1000100010001000f000000000000000e⟩ := linkProof 0x850d q9_26 q9_61 (by decide +kernel)
set_option maxHeartbeats 15000000 in
theorem q9_68 : Closed 9 ⟨0xe,0x1000100010001000100010001000101f0,0x1000100010000,0x1000100010001000100000000000001fe⟩ := certify 0x2010a (by decide +kernel)
theorem q9_24 : Closed 9 ⟨0xe,0x10001000101f0,0x1000100010000,0x10001000100010001000000000000000e⟩ := linkProof 0x840d q9_25 q9_68 (by decide +kernel)
theorem q9_4 : Closed 9 ⟨0xe,0x1000100010000,0x1000100010000,0xe⟩ := linkProof 0x840c q9_5 q9_24 (by decide +kernel)
set_option maxHeartbeats 15000000 in
theorem q9_69 : Closed 9 ⟨0x6,0x1000101f8,0x100010000,0x100010001000100010001000000000006⟩ := certify 0x1 (by decide +kernel)
theorem q9_3 : Closed 9 ⟨0x6,0x100010000,0x100010000,0x6⟩ := linkProof 0x830c q9_4 q9_69 (by decide +kernel)
set_option maxHeartbeats 15000000 in
theorem q9_70 : Closed 9 ⟨0x2,0x101fc,0x10000,0x100010001000100010001000100000002⟩ := certify 0x1 (by decide +kernel)
theorem q9_2 : Closed 9 ⟨0x2,0x10000,0x10000,0x2⟩ := linkProof 0x820c q9_3 q9_70 (by decide +kernel)
set_option maxHeartbeats 15000000 in
theorem q9_71 : Closed 9 ⟨0x0,0x1fe,0x0,0x100010001000100010001000100010000⟩ := certify 0x1 (by decide +kernel)
theorem n9 : Closed 9 blank := linkProof 0x810c q9_2 q9_71 (by decide +kernel)

set_option maxHeartbeats 15000000 in
theorem q10_8 : Closed 10 ⟨0xfe,0x10001000100010001000100010000,0x10001000100010001000100010000,0xfe⟩ := certify 0x2010a000a000a0109000a000a010a0088000222280309008800022228030a08200820822082200509675475440007764d008800022228030a75440005764c0014754c3724362435243424271826182518241800ee0000842e030a008800202228030a03f9fc560e8744c0e14589fc080974340008763d000e753d04360342000252008c0200d2040946580f3c0144860075bc050945640006765d4534003f7e0050500549097e060a3764765446240009765c4524001b753c2718261825180002523280001d12040936002486020a6348753863757438003f7e5400014144927e06095435641557247344000a543d0aaa28400028632a0509641557244738008802002228030a0004553b0002520088601812040a2324640644283d0440ac3b0944640a0907627544000a764d54340012773d0002520004431812040a6544573454340008773b002c543c0041536c2718261800882000222803099c9c24000a001e262a9c070a08202020820882200509564464340007653d9c9c240a00001e262a9c070a64340007653c0018643c7615751574157315216472140024761d21540071751d214400aa741d213400cf731d000a000a010a00025200008328f204090aaa00a00c00e1aa050956280233092428000600c224050957652674067606735264000a762d3745364500ee2222024e030a37580002520000231892040936546574627405620009657c3725027637450020401428503506cb40060a023603220008772b001d762c0034752c4178416841584135412502100212000252000023189204097438003f7e240001448a857e060973440007543d6328002c58007050a2810858060a003e7c145851c148857c0609054257340008543d62340011332d62740276652864283718031003120230032300ee2222222e03090763008802222008030a0004775b05470db600029200e336050a745874650007664b008820020228030a0004554b74155624001d543d72340022763c023603220028772b003f7e0048014549057e06097364632809243080000062a40509672808200882020880a00509542562740007772d532562340011332d6244092420c0001802a4050956747638092420030018a0240509753808202020882020a0050973540006553d463573640010663d0db6000292380336050a745874656548008820022028030a0004554b00ee2222222e0309076300882202020803090004775b000b554d001b663b0036332b652837185125741531440059542d00ad762c0320032676157515741502320322731472140009761d00bc751d00fe741d000a000a010a00305400a83000038958069a008802200228030a03f9fc2607188ac1d0e8a3fc080947640008436d000e426d0766067236010486020973280f3c1805805121fc050972340006432d7264000318018c2200d8040a6434432473140008432c72140018426c517851685145513551250650065606527615056275157414731472140009761d0042751d000a000a010a0088220002280309008822000228030a08202080820822200509453453240007542d008822000228030a53240005542c0014532c67247514741473147214001f761d000a000a010a72140004761c002a751c0073741c0178731c024e721c89149704960495049404930492049104025b980d0002010a91040003980c (by decide +kernel)
set_option maxHeartbeats 15000000 in
theorem q10_9 : Closed 10 ⟨0x7e,0x1000100010001000100010380,0x1000100010001000100010000,0x100010001000000000000000000000000007e⟩ := certify 0x2010a0021243000000000174a060a0008800a010a00be822222250389860485048404830400be82222225038986048504840400be8222222503898604850422a54050a142853f067968940006659d000e649d0017639d0021629d0026619d0896098280280119821806b000005247047981240005621d819400656ae200000004c2c0d1a6087a2618251824182318808801190002638c0576a8000001e51205890005889b9168915891489138912508100986068705870487213403872618251824180892820801190002648c08100986068705872144048721340387261825180892880801190002658c00088022010a691565156415631562140008651d0019641d002a631d08100986068705870487820801190002648c000172600003188004890005889b91689158914891359125081009860687058704870892880801190002658c00088022010a6915651564150232032263146214000a651d0016641d0810098606870587880801190002658c0028fe9c0001e3c78a1306890006889b9168915891459135912500088022010a691565156414631462140008651d0025147c9800000a0056060a962465146414631462148504000c651c8404002e641c8304005e631c820400a8621c810400b6619c70987088706570557045703570257015087008760872980507829705960495049404930492049104000c980d00fe970d (by decide +kernel)
theorem q10_7 : Closed 10 ⟨0x7e,0x1000100010001000100010000,0x1000100010001000100010000,0x7e⟩ := linkProof 0x970c q10_8 q10_9 (by decide +kernel)
set_option maxHeartbeats 15000000 in
theorem q10_13 : Closed 10 ⟨0x10001000100000000000000000000003e,0x1c101c101c101c101c103c0,0x1000100010001000101c0,0x1003f003f003f00000000000000000000003e⟩ := certify 0x76007660782087206820672441d5ffe1414141414a4076a87640007876c98059705960595049404930492049104 (by decide +kernel)
set_option maxHeartbeats 15000000 in
theorem q10_17 : Closed 10 ⟨0x1000f00000000000000000000003e,0x100010006000000c100c100c100c100c103c0,0x1000100410041004100c0,0x10001003f003f00000000000000800080033e⟩ := certify 0x6006030c00a9001e00029c059a000aa20a010a000155832089209149283383a601b80dcde80c793544000b324d0010314d054604527e4aac24000036366c96077953185218078aa8048000e3240579321551240007321d5144246144eb8454cf1ae000061ae5f40a7925182144024067b707000ae00000e8d2087a0007331b078aa8000048c3a4057932140006551da22aba520078004e268a077a341532140008551b0025321c0039314c05970497079a4f201a186180056a00135047880200409904066a00a4212368430600067935440006324d000e314d549404520017549c0987020cb177114e07005028140f08990007998b005885220008030a05970497820801190002549c0144299f25c00000c0614cb408790007998b005885220008030a05970497820801190002549c0e9588000028a2ae05990071012318c004490004549c000b338b0d95a8000078051205990005998b001e328c0033318c08770dae01800030c3020599006467000068030900180c9ce0f0c1801100067a3418006467000068030900646700060803090004221b000a541d001209911152a0000000067a0006338b001b328c0021318c975897489785002b887b001b3cfd1ad130000032067a000a8002010a0003557b97883601208002890480a9c78700050c057a0002065280450083049931240006321d0485db4787900000057a0008a800015a0003338b000a328c0019318c975802a92002000a45226130980008990d10a1c28a0147090599012236002100028936010100028958280004541d0009321c0d9e900014000c0a0599021234180b14520082808145059932140216023230d02500027a31240004221d000e541d05400546043704270417045305430007338b0020328c0033318c9755003d557b9785005f887b9745006e547c07670036c8019e186184058905121aa7801c71ee050a97580003120780a0001a046a0005557b000d547c869886758635862586150019776b865886489718930492049104016e986d000f0084f0004000120e067a967830c04010027900082802010a48648758360040100289000700e286840a0141118461198f095905460452000a548c000f557b0016547c9675001c776b965896489685963596259615871883048204810496050030986c006006030a9e0365000000ac056a869857640766864586358625861536020002028900646700006803090d98b8040002402205990122ea54e600382424006c9e07990d98b8040002402205990005221b000d431c7206d2611d00006c42ac07790006215c584858380480aa851e000007057a054605430007438c0028428c002e418c978508769758000a8002010a97880002d2201442108004990082822000820319157458485838582800030c002800194004990c2a61f48003c55a0529021601220007215c58485838300b400002590003c6c398a00240049900828220008203190004114b45384528001b70fc002bcb400007067a043604330008325c0017315c58480082822000820319008282200082031a0082822222220379342442140006431d008282200082031a42140005431c0013421c0547053705270517001d448b003c438c004e428c0058418c97850060887b97550067557b000aa80a0109000aa80a010a0088888222280309342442140006431d000aa80a010a42140004431c0011421c0457035702570157048a80000000091e051901a41cb719c0000002b8e9200879186005b588d40009036c3786245c0a7942140009431c0012421c0019415c0896059700752a4a0a18800000009912088a85940008559b00028802010a0003889d0046887d00e7776d97185808940493049204910400fb986d4e007e9c380000007c06076a96780082288000220359008228800022035a08082208020820880559342442140007431d008228800022035a42140005431c0014421c58645764001c776b9685951454645364526478145164840483048204810496050031986c704550640134546c7035 (by decide +kernel)
set_option maxHeartbeats 15000000 in
theorem q10_18 : Closed 10 ⟨0x1000700000000000000000000003e,0x100010006003800c100c100c100c100c103c0,0x1000100010041004100c0,0x10001003f003f00400040004000800080033e⟩ := certify 0x60060303041ae5248ac562b17eb13a087a1fb151a081c80000042c128d72e80a7a000aa822010952140004541d2134000f531d0216012202b8f09f4500000811599924089a24343518341801235a5e80480000006c6c8a07093218000aa08a01090003221d3144024067b707000ae00000e8d2087a52140008221b0017541d02ac1ebd21968004b000b506087a25380235aa993a85400ac52801d208092434435441540342000b435c51280001bd02458920c80e9806e0371250670aac0c7a5215000b221d03041ae5248ac562b17eb13a087a52140008221b002d541c0053531c0597049703970a9e1fe000712486056a000aa20a010a24340004213d3598349880880119513880a001295238565050c886533e8c8ca107690006223d000b213d539403520012549d0430043603425494043253940006549c0029539c09870ea988028a28a28f05990005998b001822786000001d0fb60629820801199418880801199518000608a1d5a272f0bc2f3a7bc26c09790008552b000d542c0012532c0006c2006856037a029290000638c01e057a342552140007542d0006c2060856037a531552140006541d0015531d0d95a8000001e51205990005998b021002120002228b02160122003e218c08770003942400002940049902648c891f800000048084a808990a8ac0000002c01e05790005228b021601220010218c9758974897389785001b887b034cc28492340500057a3818ba4e7e480016b400422f0799a256485400006c4e210007990006221b000e541c0a8a918000c1e01d0539218401220007218c978802f9ac000507c3e54170b800088901f062343c8000049500f2bf0829021601220009218c97850013887b97589748001b3cfd1ad132600044067a000a8002010a0003557b97880024540000a122448b00068900492025a3e6e07320af0af0004f02fa0b7a0122000a218c97580aa60001861865800599000700e21021a1184611a805058f092902160122000a218c97550012557b97850028887b97450037547c97350071537c07670001449806024125e0d86c0c088900028008011902b07aa00093602305290005331b05124aa78000756a050a0005541d02a241c000580a15051902a241c0005a801505290005221b000c541ca8851ce014a8046a0004339b97589748051202a7800071ee050a9758000312078005001a046a0005557b000d547c0036537c86988675862586150043776b86588648863897189204910401c2986d000f0084f0000080120e067a967830c008100279001209892152a0000000066a38648758874800024e20006318000499004920256e0a3e7320004f00af0af2fa0b6a0342000a438c87583600081002898c74112c0e0e5000480007990d1072801470a2890599034236004080028928480004543c000c213d0930025006180b210589051001260147521800030c00006550000499049c32a780500007056a034241240007432c014752150010221d049c32a780500007056a0342421451250008221b0020431c02100216012302130004558b002d548c0043538c0048557b005c547c0067537c9675006d776b96589648963896859625961587188204810496050080986c (by decide +kernel)
theorem q10_16 : Closed 10 ⟨0x1000700000000000000000000003e,0x100010002000000c100c100c100c100c103c0,0x1000100010041004100c0,0x10001003f003f00000000000000000080033e⟩ := linkProof 0x536c7025 q10_17 q10_18 (by decide +kernel)
set_option maxHeartbeats 15000000 in
theorem q10_19 : Closed 10 ⟨0x1000300000000000000000000003e,0x100010002003c00c100c100c100c100c103c0,0x1000100010001004100c0,0x10001003f003f00400040004000400080033e⟩ := certify 0x60060300a28e181212123e360c078902a241c000016a1505190002202801190003229b97589748973800028008011900408c660000036a032a4a400001c680058900408c660000036a9234800609800469023200011233002019c0048900015e660009028004890005332b000c542c0013551b0019331b0020541c0026321c02aa624000780c1d0519329402320007329c975897483c36157e5a000000138c070a000312078000281a046a0005557b000d547c0045537c0054527c8698867507668615005001b0021992180018127c60000008a406061991240007521d013001360001939240052406047a0005531d014001460001939240a02406047a0005541d30cb0004025a0156000aa02a0109000aa02a010a0088882222880309453453240006542d000aa02a010a53240004542c0011532c0597049703970297000220280119d20e5b80000571d24067086900030c00b6b0481b61bc3122e2350a6953240009542c0011532c0016529c0032551b0038541c0043531c004e521c098707860003cac32800024004995895974897389728088a710000028595052984286c3c00001e32540007990008202001290003321c97589748001b3cfd1ad13264c056067a000a8002010a0003557b000b547c001a537c0021527c7984002d998b005001b00219921800300af0c000001d3943067991240007521d07869184000f118bc0040000398704699218c0040007018704699318c00400e0018704699418000a0808011995180082820002820319000a20aea389c0002800078a40a2091a08088080820828080519453453240007542d000a20aea389c0a00000078a40a2091a53240009542c001c532c751591540024551d07479144002c541d073791340035531d07279124003e521d18740046778d00e7776d865886488638862897189104014f986d000f0084f0000001120e067a967830c001100279008228000822032928648758874887380003948100052800049901f062791a00000a01e524bf0839032602320009328c87588748360200020289048072a7800141cc056a0002065280a01083049942340006432d0485d367a40001c0056a00082802010a0003448b000a438c0019428c875807a20001861863800589008228000822032921641858184818380003900000052b0004990c2a7d8000f1549a0539032602320007321c18581848078000018618688e05190003c67614004980049900822800082203290004225b51485138001b7001f9e5a0000287066a054605430008431c0017421c185800822800082203290c004aa00a01e38c059a0082282222220369453453240006542d0c004aa28001e38c059a53240006542c0015532c0157014701370127001f558b0040548c0052538c005c528c0063557b0084547c0098537c00a2527c967500a8776b96589648963896289685961587188104960500ba986c (by decide +kernel)
theorem q10_15 : Closed 10 ⟨0x1000300000000000000000000003e,0x100010000000000c100c100c100c100c103c0,0x1000100010001004100c0,0x10001003f003f00000000000000000000033e⟩ := linkProof 0x526c7015 q10_16 q10_19 (by decide +kernel)
set_option maxHeartbeats 15000000 in
theorem q10_20 : Closed 10 ⟨0x1000100000000000000000000003e,0x100010000003e00c100c100c100c100c103c0,0x1000100010001000100c0,0x10001003f003f00400040004000400040033e⟩ := certify 0xc000042036a0960096609838658864886388628861897058675076007620070070320280119921800181230f8000008a406061991240007521d013001360001934c80052406046a0005531d014001460001934c80a02406046a0005541d305b0004025a0156000aa02a0109027192ba49800560040ab54a088a0088882222880309453453240006542d027192ba498ac000040ab54a088a53240008542c0019532c0597049703970297000280280119d2b70700000571d24067087900030cb58014481b61bc3122e2350a7953240009542c0011532c0016529c003a551b0040541c004b531c0056521c098720280119921800300a61e000001d3943066991240007521d000c118b0a9550600000078705990005998b87588748873887289104007f987d0070070303041a49728ac562b17eb13a086a1fb1510e54100000042c128d72e80a6a000aa822010952140004541d2134000f531d02160122000aa08a010a24343518341801235a5e48800000006c6c8a07093218000aa08a01090003221d31440240670e5b800ae00000e8d2086a52140008221b0017541d23712647d45920108394000b13c60a6a25380235aa754c85400ac52801d208092434435441540342000b435c51280001bd02451904490e9806e0371250670aac0c6a5215000b221d03041a49728ac562b17eb13a086a52140008221b002e541c0050531c0597049703970a9ef87000712486057a72946c5a00800000668a078a24340007213d3598349820880119513820a0012952385650c85086533e8c8ca107790006223d000b213d539403520012549d0430043603425494043253940006549c002c539c09870ea902228a28a28f05990005998b00182230f000001d0fb60629220801199418280801199518000608a189f562f0bc2f3a7bc26c09690008552b000d542c0012532c00062c006856036a029e03000c48e02a056a342552140007542d00062c060856036a531552140006541d0015531d0d9502a00001e51205990005998b021002120002228b02160122003e218c8758874887389204910400ea987d007007038a4e629600ae00003a7e074a000aa20a010a0001558320122c4909283383a601b80dcde80c693544000b324d0010314d054604527e4a24ac000036366c96076953185218000690c600276420000c0e824224096932155124000a321d514424614422bd70e917a000061ae5f40a6925180002443f8080199804690005551d21440240670e5b800ae00000e8d2086a52140008331ba22a52ba0078004e268a076a341532140008551b0025321c003c314c05970497079ac9301a186180057a001350c48c0200409904067a03261ea86184056935440005324d000d314d549404520016549c0987020cb122bb8e07005028140f08990007998b005858220008030a05970497220801190002549c0144294bcf800000c0614cb408690007998b005858220008030a05970497220801190002549c0e9502200028a2ae0599220801190002549c0009338b0d9502a00078051205990005998b001c328c0031318c87588748000aa80a0109000aa80a010a0088888222280309342442140006431d000aa80a010a42140004431c0011421c0457035702570157048a02000000091e051901a41c33db80000002b8e920086918600546b6b00009036c3786245c0a6942140009431c0012421c0019415c08960597098200094e00c1200000084a068a85940007559b5865507494040044547c93049204910400fa987d00fe537c01ee527c0273517c0277996d0283986d076606720054800001cc046a8718001292a00000050a056a87150006517c9678022476730d05028140a050000899090a02c000000a9e056918648758874887388728000394810000294004990d9c03200002462a0599090a02c00002a01e05690005228b02160122000e218c8758874887380dae60000030c3020599006476000068030900180c7138f0c1801100066a3418006476000068030900647600060803090004221b000a541d001209892152a0000000066a0006338b001b328c0021318c8758874836020002028900647600006803090d9802e40002402205990122ea5400e6382424006c9e07992a663a8a145a00003c37076a0006221b000e431c720661d21d00006c42ac07690006215c584858380480a2a51e000007056a054605430007438c0029428c002f418c587550740036547c0062537c007c527c0088517c96750092776b9685708896589648963896289618960500aa986c (by decide +kernel)
theorem q10_14 : Closed 10 ⟨0x1000100000000000000000000003e,0x100010000000000c100c100c100c100c103c0,0x1000100010001000100c0,0x10001003f003f00000000000000000000033e⟩ := linkProof 0x516c q10_15 q10_20 (by decide +kernel)
theorem q10_12 : Closed 10 ⟨0x1000100000000000000000000003e,0xc100c100c100c100c103c0,0x1000100010001000100c0,0x10001003f003f00000000000000000000003e⟩ := linkProof 0x980d q10_13 q10_14 (by decide +kernel)
set_option maxHeartbeats 15000000 in
theorem q10_24 : Closed 10 ⟨0x400040004200010000000000000000000c003e,0x10001000103be0041004100c300c300c103c0,0x380000100010003000300810040,0x410041004f003f0040004000400040004c03be⟩ := certify 0xb03060c1a03d06198c0066400369002d0078d89800ee237e060a3248023602330009882b8c006640036906548040400c0469000549d042865579bb000b3bcb08090a0008994b42582a30007081fcc376f8e000ed06780a0a54255325000a332d3418001c882b000467000786031a0004552d0027542d9214002d0078d80130ee237e060a3258023602330024006cd83800128b6c060a529806004920000d8224050a93250006332d35180010552d06004920000ce4a4050a9325023602330008552b00390018d8000005a26c069a840078244e00004586c6070a0006552d0001c0a08000025a040a0005552b00270000d92000028a48069a53250007332d3975001f992d82048c0066400369002d0078d80130ee237e060a532502360233002d0078d9913000237e060a00648c8200c0046906549462000c04691ef000690799740b41d669dbd5d60a0a0008993b432842540010885b0016995b3525001f552db400786c25252a5e8cfc070a023603220008552b0034882b0039992b0082542c125b000318800489005801a0022908368c00664003690003338b9204000a328c125b0003188004898c0066400369005801a002290003338d34189204000a328c0010548d0022887b71987158714871357125081007860587048708920872220801190002548c83048204000c991d8c00664003690003875ca80003d118920629baa22424005c0ab4077a005d080184860400066947880006552d00d82106020a0003552bc0600606005c28a8077a002a0079221000045d7e060a0006552dc180020182aa057a0004552b0013992dbaa22424005c0ab4077aa802010a0002552d00d82106020a0003552b000e992b0037542c003f982c88600c0000d2040a948898741e4e468e47231090200708693898c0548000500c0429008c903c6606004000e4070a3e3d8cc250500000562607690006332d000e542c0836148114a0001c040a0004338b001b998b92040025328c4c0d667e00600000329c070a958898740084a8306008053c067aa202010a0002442d52149204000b328c57850016548d22080119a202010a52140003324c087008720004c8000ead651000a08d817d690969397452149204000b328c57850010984c0019997b0060987c715871487135712500aa991bc68cb828a2b006980d50c506297a94b00c0a5765001b0110025954980004774b894871985438542854152a00014900390018d8016000226c069a0006774b8548715894389428222001296c1798934244805a0689222001290002328c0977057702ac3c61c002c05b8066e4fc09490007327c07870015884b07460743001b554d002b994d72004e31003000021684070a7158943894289415000a554b2808011954880060a067008c030a5765280801195065caa06000107e060a098608920007885b000b774b0012884b7198543854285415001b994b062480e03000046900030226810d2001140014421be4090a0008554b9488740400d80072360fc00002b02f32080a7325391852443144000b884b023664007c3922000000329a070a74250007992d001da40a38440800013e00055002a8100b0a9488740407803120000282e4052a0005884b93240013332b5728941552148204005801a00229009901100269832493145288018073600061a607056993040006882d000e332b062480e0300004692808011954388c6060400369823493140005334b000a994b5488a212727e0000306240fc070a3518089292443144000a884b0236000340618070039e040a74250006552d280801195488002d0078d8007009a37e060a002d0078d8020000237e060a54980007774b0480780493010224050a2808011900b50e4b79a6436004591bf8080a08920008885b000c774b0013994b0024884b5324002a332b0052882b972854150069992b712500ac324c2a0096310000303a2384077a9515941593149214000a551d001500549000001104c8060a591557155415023203225314521483048204000f991d22200129620e0809257a11d903c2271139062ae40c69cc62040c030a0003994b578507870010984c074607435715541553145214001a991b0152541d280801198518941493149214009a04100269835894149314009a20100269845894140001c0a08000025a040a280801191257a800019804690004885b0008995b000f445d0016435d001e425d0900a93300023d36050a0005425c4866a800c1830d1306896c2528cc0042420c98490769940493041844600d2a0000002e8a070a028845242400c0000001cd1a089a0007558d000f438d1844600d2a0000002e8a070a028845242400c0000001cd1a089a0007558d93040010438c9204002c428c0033887b7198714571357125001500549000001104c8060a5915541453145214840483048204000d991dc1800001a2aa057a52140005991b0060a000062c030a95159414931492140008551d57650087541c037c981c (by decide +kernel)
set_option maxHeartbeats 15000000 in
theorem q10_25 : Closed 10 ⟨0x4000400042000100000000000000000004003e,0x10001000103be00410041004100c300f903c0,0x380000100010001000300810040,0x4100410047003f0042004200420040004403be⟩ := certify 0x80006a703199ba000336318056983189214b4ae0060523c601a077984187eee6436362a642407698518005801a00229001261200000e424050a8975002d0078d8993275a37e060a0006992b000e882b0013552b001b542c0023532c005801a0022928740004887b7198715871487138712502100212220801198418280801198518001500549000001104c8060a0c8039100001802c059a0005992d000240a4c0000158040a0005772d0014552b0019542c001e532c82040023991d16164070000000ac396407290015000349c00469c600062a037a04887980000125b0050a4800c0843636000044dc070a952594250008552d94180010542d0015982c280026600369c600062a037a0020e880004e030a95250005552dc600062a037a0003552b000f982c0014542c0031532c88600c0000d2040a948893880826987400ae60030c300036050a92040006228b0001c0960009091e040a958894882318987400012c301080811023105a05003d0a6993189204000a228b148db240000c0336066952149204287400606600044a030a9588241823180007998b57850012548d0029538d0d8056a00001e5120599920428740007997b0044987c71587148713871250083991b00e0981c080006a7031922080119000180050000494604690005542d851884189214280801198518001d1248c00000da0fe0062a3298bc36423c000000e22bf6070a3125971581740009772d0012552b891882040c0119512007931f0669001f0001800060092c0706690006995b220801190002882d0256005801a00229280801190002882b7198714853158134000b332d001805a00229280801190002882b31983148312557158174000c772d851822080119028642285a54000000a419a8070a0892220801190002548c5a003c361313d89eed7e073a0006332d00c0011c027a34240004772d0019882b001e552b004e992b0069542c02100212280801198518001500549000001104c8060a3000011c029a0003992d0060c7000ad8037a0004772d0130031381340003332d0016552b001b542c82040020991d01300313001079e00650032a050a740443984388715820a001290010099802290003223b0007553d730400d90806020a43784355573800921872183c4e28076943988538001861100249000be0009dc81a45416025c00014a9fa0b0a95450892000b984c0010993b4328009480460812040a00090078c09003000844060a0006774b941891345214000f223b4358a082010a0090008140800303e1106d38080a0007774b4398a202010a0002993b43281e0096840046243200a8070a943543259534923491345214000c223b43550020553b004e773b71585a3f20000bcc1da40639a202010a0543253524350005993b021002120002223b078707360012553d28800139853883740076ba301e004f3ca4f0070a57880007c000a08ba19000455188bb84090a95389374000a987c0013993b4328ae4e060055507c96077a52140006223b57350023773d0090983c00a5543d00a9991b000180050000494604692808011902860003552b92042808011985189214bc36423c000000e22bf6070a72985428532889185a003c361300008c157e072a00c0011c027a0003772d000b992b0017552b001d882b00018005000049460469531592042808011985185315921400e49e483c000000f4900d74080a049249e00002202c050a941581440007442d5728041203c48098791305690005772d891873049315001b552b0022882b8134002c432d001500549000001104c8060a591557155415531552148204000c991d2a0096310000006a2384077a9515941593159214000a551d001805a00229000fda012180000eef24061909870296a022010a0002992b000c982c57155415531552140015991b0089541d01cf981c01d4531d (by decide +kernel)
theorem q10_23 : Closed 10 ⟨0x4000400042000100000000000000000004003e,0x10001000103be00410041004100c300c103c0,0x380000100010001000300810040,0x4100410047003f0040004000400040004403be⟩ := linkProof 0x531c q10_24 q10_25 (by decide +kernel)
set_option maxHeartbeats 15000000 in
theorem q10_26 : Closed 10 ⟨0x4000400042000100000000000000000000003e,0x10001000103be004100410041004100fd03c0,0x380000100010001000100810040,0x4100410043003f0042004200420042004003be⟩ := certify 0x80119202801198218817400604c0002c60319921808920002c600064c030a003d7000060c1d2a066992340006532d0002c600064c030a2028011996d548090005306155f8080a542553240008992b000c542d20280119000e92501400003e268c077a53240007992b000b542c001f532c002d528c202801199218987491740005987c71587148713871280040991b0046981c0008011900180530021983188174812401200213c604800238c0046922200129004e04242b81d40000002462402429420b0a0009772b85288428931891240011982c2088011932983288720400d82106020a3278a022010a004066000428030a0004773b32582800d0b82222603400e8070a952494240008552b0013772b93189124001b982c32450023542c715871480192024000120300056900d80506020a0008102d6080000f170f0669019402a00002848705690005987c000d437d71580013552b720428200129852857258274072700018005240218060469851810c00026020a0003559b7158000c552b00d80506020a63a70048a91205690004437d85287158002200480091224001ce060a952508920008552d05b0008148600013a274158514160a0a034304339524000b552b0022772b941893189124003b982c0058542d0098532d009c991b00a4981c00080119001821300219841881748134812400088002010a91740787913403879124028795189418089200060a4006400369428895182208011908960003558b2808011959840003998b360120b300020f0006694988220801190002998d280801190002998b9518521591240011328d0023548c0031991b101801300219891806058000524704690004991d81748144813481242808011900240262800007aa0509952508920007985c5715541553155215000f991b001f541d005b981c005f531d0109521d (by decide +kernel)
theorem q10_22 : Closed 10 ⟨0x4000400042000100000000000000000000003e,0x10001000103be004100410041004100c103c0,0x380000100010001000100810040,0x4100410043003f0040004000400040004003be⟩ := linkProof 0x521c q10_23 q10_26 (by decide +kernel)
set_option maxHeartbeats 15000000 in
theorem q10_27 : Closed 10 ⟨0x4000400040000100000000000000000000003e,0x10001003f03be0041004100410041004103c0,0x380000100010001000100010040,0x4100410041003f00c000c000c000c000c003be⟩ := certify 0xc6e640000014047a7a600000a9180569175817481738172807920782002da4902a2a2a2a00480779186595048578940484789304837892048278a00a010a0002997b0013987c037003760792078214810000295c040a3580450b45a002a0003c086923840007218d89781460000218d8040a008476000066039a3c00a338e25094251f63b05e09690007119b1be9b152a540003606790005228d0014218d001a997d950485789404847893048378a022010a0123a00a010a0122960fc2024ac000c154a9086984182748380d9980000a9a13066958740006541d8304937827850013981c0018531da00a010a27380003531c0022997b0054987c08700876057704770792078200ae60000030c336050a00024b030043180004990b881daa1570cb1965f0340000940a690008329c001194a85a007200003c076934840007328d0018318d8978019c3000001861a0050a008714a528090469008476000066039a16004006020a0003119b0009329de4a4693182b8ae631380000009690007329c0007e3c91e00011e056913158c7e3c005a00003607790006334b09892152a0000024066913158c7e3c005a00003607790006334b000d214d09892152a000002406690005338d0023328d003d318d0044997d95048578940484780870087254002190840006065c850769597494040008548c087008720005d000296648d1b80180600259096959749404000a548c000e318d001c997b26000016020a0053a400000c0459000392a50001e012056904808a8712609a1c2000000de5020a0a15489488a00a010a1e9cf17000038c60060a0005421da00a010a0002115d000d445b0019435c0020425c0053a400000c0459000392a500780012056900024b030863000004990050ee88200203690004439c000b445b000392a500780012056900958c63010c0469c18a36238660900072b508590006431c019721550123000f445b0016215d002a435c000392a51e000012056945840006438d0038428d0060418d8978000a0002010a0a1055c2800005a2059a00842e0000ee030a0004115d54885388528800068b060618051805690a1055c280016022059a6c54004856000f134ea2070a0006221b000d431c0c1876428001e02a059a215501230007215d5488538813158c7e3c5a0000003607790053a400000c04590004448d000c438d002d428d003d418d0042997d9504857826000016020aa00a010a1965958894889388928800088002010a028093600001e530056aa022010a0002229d01260123000b219d95889488938800088002010a004786000066037a0a3480a0014c04693148004786000606037a004786000066037a0004221b000a541c0004c4012152a000002406690006339d0019329d001f319d9588948800088002010a004786000066037a0a349400014c046900281ea500780012056941580006431c0661acd21d00006c4272076a0006215d5498539800281ea51e0000120569045605420007439d001f429d0025419d5984002b548d0053538d0068528d0071518d98740077557d0e80a6228a28a28f0599950458740007997b012e547d01b8987c01c0537d021c527d023d517d (by decide +kernel)
theorem q10_21 : Closed 10 ⟨0x100000000000000000000003e,0x10001000100000041004100410041004103c0,0x100010001000100010040,0x100010001003f0000000000000000000003be⟩ := linkProof 0x517c60986088607860556045603560256015 q10_22 q10_27 (by decide +kernel)
theorem q10_11 : Closed 10 ⟨0x100000000000000000000003e,0x41004100410041004103c0,0x100010001000100010040,0x100010001003f00000000000000000000003e⟩ := linkProof 0x970d q10_12 q10_21 (by decide +kernel)
set_option maxHeartbeats 15000000 in
theorem q10_28 : Closed 10 ⟨0x3e,0x10001000100010001000100010001000103c0,0x100010001000100010000,0x10001000100010000000000000000000003fe⟩ := certify 0x2010a (by decide +kernel)
theorem q10_10 : Closed 10 ⟨0x3e,0x1000100010001000103c0,0x100010001000100010000,0x100010001000100000000000000000000003e⟩ := linkProof 0x960d q10_11 q10_28 (by decide +kernel)
theorem q10_6 : Closed 10 ⟨0x3e,0x100010001000100010000,0x100010001000100010000,0x3e⟩ := linkProof 0x960c q10_7 q10_10 (by decide +kernel)
set_option maxHeartbeats 15000000 in
theorem q10_33 : Closed 10 ⟨0x10001000100010000000000000000001e,0x1e101e101e101e103e0,0x100010001000101e0,0x1001f001f001f001f0000000000000000001e⟩ := certify 0x210021601420132012200200a1428509129f51c061a008000822228030901f80023001a400331589d26080a0082222222280309786486540006875d01f84600001a400331589d26080a86540008875c0019865c342442140021431d00200a1428509126ef1c061a42140007431c0032421c98059705960595059404930492049104 (by decide +kernel)
set_option maxHeartbeats 15000000 in
theorem q10_36 : Closed 10 ⟨0x1000100070000000000000000001e,0x1000100000000000000e100e100e100e103e0,0x100010021002100e0,0x10001001f001f001f0000000000000000031e⟩ := certify 0x800015a0006c2c00082035a8578067385689758859596580060a0c00062035a857867580760076606730763970585750006775b859806180810026900011d95e809240f15c8310704113889c8310c8900851ac90aae800000017032087a0007446b973507370015436c07660763970585780760076606730763970585750006775b85950027995b854885380060a0c00062035a857867580a9e000d940000ac055a9705857546540008775b85980006e0c000a0037a97058578076007660762970506724954475446540008775b85954354425441540014995b4808853540549304002b435c960585650069765c85258515920491040079985d00500503066488060002046a9678785cb4000900004242000779970585750008776b9685086696489638102712a5001c040a03960620ca80ff0009c0000974c80a8a03420009439c102712a5001c040a0004998b8725072787150717870596780750075209e2bc63ac00765e5ee7078908961205644f8002480e49e8138271c80a897252ba1e00009600561f07790006213c06009205c078098005190005218c0017889d2a303166054803000084070a0006339b97480004b0fc5a2403f54a528006203909690ac25e8a2025273826a47807446e0b8a412800013254480840089001187e088a03420008221d0151147e2e060a2510011854088a42140008221b001d431c09860021362e912000048940069a0006998d001b420091012240002e068a0004b0fc5a2403f54a528006203909690008998b81250002912030c0044942140005431d02160122001a218c004c447b0077437c97058575007d776b009a886d005a6000024a87059678000c002f0820c0030630066a970585750008776b964800061888d8f923800000067a87059678000c004b500000818d3c066a970585750008776b96450013446b96350026436c965507560001e0008e8a73f06019060180a8097a06760866964896380673076007620002b064250d57c1c57012a4aab50959000900ea758004306c0c0007f8d809990008291460800660062ca6a0000009290008221b0012213c08962f8038ca0b55d6000a48608c15d50a790008889d482eeb0d800d23198c0008690006339b97486c782424291212000088070a0a9800c780080610059a01220002240121b484d9800006292438003f5a007b3181e02732069a0006443d36030022025a0003443b29380015431c186b712008878f0006690005439c0024998d6c782424291212000088070a0006218c0034447b0066437c867507660672006d886d0002b064354947c1c57012a4aab509590008291400182660062c8009a80009190008291400182660062ca6a0000009290008221b0012213c08962f80385ab941d6000a48608c15d50a690008889d48d6174d800d23198c0008790006339b96486c782424291212000088070a00272a3c01b001401722069a01220002249001b484d9800006292438003f5a3c033181e02732069a0006443d0a9e00ab00000900055a0005443b29380017431c18b8d52008878f0006790005439c0027998d6c782424291212000088070a0006218c0037446b876506760673006c436c9755965500ec775d854885389204910401cb985d000200e248a5001c040ade4e66723c00de0032ca073a03420007438c07960060c0a06002037a78940005889b0084917009400018063a8738360024100289874800334e2aa5b42000000006990006447b8735000d437c0015779d9525062795150617954895388765765596058204810495050039985c00500503066615400000046a9678002571ac99e46a00b38c10a10a10a9170b7a4754000a776b96850866964800061888d8fae0000000067a87059678000c004b500040c18a3c066a970547540008776b96450013446b002520002e86c9000000c4dc088a489800022202010a0003998b43740737482887250727481887150717870596782d35464567e0c6000120240486ec0a0a00013254480851200001187e088a481806009205de00098005190005318c000f889d97054754001b776b0034886d965507560066a7700008037a06760647067300667a700008036a06720005886d076007660647067307630010180f312423c78f00066901d80e9726000f80000334680819002118781831200a8e1a069932140007321c0010314c476407660672001b768c0003e0d7082a2998002308c23033096a78640009768d002d889baa0388f95267d56891c1e80f407a08500c7a06760866067300022202010a076606720005886d076007660762087206720862007b419cb0e45f1000641e41e41e42d40b7907660672000b768c0013889b0028449d760c0000a47e18181867075984940007449b00295a306218c0000074060a48950007889d97559655007b775d480893049204910400e2985d008222280008030a974812050f20000404690004884bc648de006c000000a41b077a0006774d063706270617765596059414435442547814415483048204810495050021985c4054010a435c0316765d (by decide +kernel)
set_option maxHeartbeats 15000000 in
theorem q10_37 : Closed 10 ⟨0x1000100030000000000000000001e,0x1000100000000001c00e100e100e100e103e0,0x100010001002100e0,0x10001001f001f001f0020002000200000031e⟩ := certify 0x500503001b000003a2a54ab61b065982949418931892180600280c2647043993183c1e0000b6c42b2ba20007499418000a000a0109090001e30000a494059a06720006768c98180324c669349080000002c89a089a06730763000306050e002992049a06720006768c91840012881d91440021441d9134002b431d91240033421d01300136076007660762873806728638000c0007201c06000549003800142a8405a7144c069908d540000001a73562665713e36a0a890008889b0297000600a03a6003290004762d0017994b000c0007201c060005490005764d241821340027993b6c0028a200069039d80f0719962830681de00116a11806290005226b4328004260300219943592340005223b8765067606730019763d31480430043603420432914404279234913403270009441d0056431d032003260232934403229244914404370427014607600766067307639c485612ba000000d833071a001e2a4000010598056a0005998b8675076606720010768c0016441b0022431c007e421c9755157407579618156406570060a0c00062035a970585786758960585658515060e783300000a9805190130013601a81a4f29e8000531d0d0410859060c4939004760d205290005223b4315000f431d00028202010a0146002120301e61e3c780240659605ca980001fba0006291e900c403156048a43240005432c000c429c0014441b001a431c002f421c02942d272472800000030c4f08590007998b08770084b92000128018062a97280006887b8615061786059768065006525a1702a00013b65b06190048d83a04a90000067a0448082928180002520710006180046900019804a400710004290005221b000c431c0016998b4800a46c1b0000c6de0007190006118b9648963801c5f05aaeb32800030460a925d50a59000190ac355f0251c54a92a702b50969000121b03e824848000da9a66090092966a84ed25646fc000000073a01360007441b001e90a026000018054a01460734b1c24059671c058a009cd81c1942420038a8077a0006324c000d441b0015331b0028321c0032998b009000d61b0ba006331b480008790007118b96480204a22403d6800000012074089a000c20989039e3c7a10006790252a840c05dcc01a0353299010a0a2966a84ed256fc00004600074a014600084af6c084486c6e1b86e74296097a0008441b0011431c001b421c0023998b00012000ad06c27cc6318c69a80009790008118b0036446b007e436c00a7426c87659605856500ae667b0084b92009400018063a860597682a008a29281e1e001e42077a960585650008667b974897380084b924a0000018064a860597686c00a7ae3835000048190769960585650008667b97480012309d71b922448010066a86059768c037f4000ccc045a860516740006667b97450011447b97350026437c9725003c427c9755013b775d0760076606730763970585759605856585150009775b0152765c8548853885289104021d985d0060c2c00082035a95780673956887588658958595150084917000128018062a87280084917009400018063a87380001520200001980048987480a22e8ab80000500057a0005447b8735000e437c87250017427c0797039878c0c0000a9805190130013606880c00023a4388001800842c018200063c067a0006883b4315000d431dc68000e0000c047a0146001042313039e3c7802406690030005cc150001fba0006290174d25a4380114001d8dc12084943240008432c0010428c0018441b001f431c0032421c0039779b0060c0a00602037a78940005889b951506178765765596050067765d301801100269000a510c001f854042109a4320cd09998a00014a8648000186a024000140047a0005446b87350737000c436c872507270018426c076607638705957895858605956595150570075397050003775d0760076695850673076387059575860595659515000a775b0036765c9548953895288104950500b1985c (by decide +kernel)
theorem q10_35 : Closed 10 ⟨0x1000100030000000000000000001e,0x1000100000000000000e100e100e100e103e0,0x100010001002100e0,0x10001001f001f001f0000000000000000031e⟩ := linkProof 0x425c q10_36 q10_37 (by decide +kernel)
set_option maxHeartbeats 15000000 in
theorem q10_39 : Closed 10 ⟨0x1002100010000000000000000001e,0x1000100000000005e00e100e100e100e103e0,0x40000100010001000100e0,0x10001001f003f001f0020002000200020031e⟩ := certify 0x500503cc140d00d02a2a2a2a540759000e842000ee0309cb7ed08a22bc00001a446210098901b74a4887b1381c4000002a65fa0a8a42140009431c0012421c0018419c06860030001202e12244892406990006998b005a0030021a9618003043f1c98000003a0a067a96150007416c000d668d8705795885488538852885189655003f985d756414cc00d00d2a2a2a2a54076900024c003400030a0459000df832288afd0800001a446210099900122a00d0f00000282a061a42140007431c0011421c0018418c0796600170492244892406890005889b0084917000002518061a87180021e0e4c3c000003a0a065a87150007417c000f779d9548953895289518876585647655960595050042985c (by decide +kernel)
set_option maxHeartbeats 15000000 in
theorem q10_40 : Closed 10 ⟨0x1000100010000000000000000001e,0x1000100200020001e00e100e100e100e103e0,0x100010001000100e0,0x10001001f001f00df0020002000200020031e⟩ := certify 0xc00042035a06500656cc5bb02f412090482480085a870579588548853885288518960585650186736640000023056acc140dd0002a2a2a2a540769000e824000ee0309cb7ed08af28800001a446210098901b74a4889c0f61c4000002a65fa0a8a42140009431c0012421c0018419c0030001370012244892406990006998b8705796886488638862886189565002f986d0186736640000023056a060e0cc780000a9805190130013601a81a53d013c00531d0d0410869060c4e44804760d205290005223b4315000f431d482801e420028054060a01460021200f30c1e3c7802406692a0cd9300015230006291e01a4403156048a43240005432c000c429c0014441b001c431c0031421c02942d48e509c00000030c4f08690007998b871507178705957886488638862891040049986d0186736640000023056a102278a5001c040a03960620c7f9500009c0000974c80a8a03420009439c102278a5001c040a0004998b8725072787150717870595788648863892049104001f986d0186736640000023056a002520000d9749000000c4dc088a489800080a0201090003998b43740737482887250727481887150717870595784855930492049104001b986d40640023436c004b426c009d416c6758065006520060060307500752003090062b8f40000451583008292818000252e200006180047904a471a00002a30005290005221b000c431c09865a8150580013b65b06190005998d48006c1ba40000c6de0007190006118b97489738000190ac7c094355c54a92a702b50979000483905738c2a4004fa0a220a8098904a471a00002a30005290005331d3c28024420000530065a01460734709b0059671c058a009c1c19d842420038a8075a0006324c000d441b0015331b0026321c098601c5f07599416a80030460a925d50a690008998d0090003617758006331b480008590007118b9748000c20481e61e3c7a10006590252a802ee610301a0353299010a0a2966a8d2564efc00004600074a014600084af61121bc086e1b86e74296095a0008441b0011431c001b421c0986000120001b09fad0c6318c69a80009590008118b0204a207ad09000000012074089a0007998d0037447b007e437c00a8427c97058675076607500752090a79200002a617052909867c390004a03a3a000058075a00030c9480002380041908a4436000018b8005690005221b000c431c0002202801190003229b0019998d009c1f51000e0000ec69ec5b08290007118b97489738e209acbc63005e5e76e707990986079059800000a9000519527200ba1e000056961f07690006321c00185e480002678005290005329c0014998d302a0531664800000384070a0006118b97482a35a63188acfc090120240006ec0a0a002a00001a3000099536069a192800185e480002678005290005429c000e998d0018447b0040437c006e427c8575976516740075776d8648863886289104012a986d006006030750075209e2bcac6300765e5ee70789089604a471a000a8030005397252ba001e009600561f07790006213c060091780078098005190005218c0014889d2a303105664803000084070a0006339b97480004b0fc5a0fd9014a52800620390959123024c0184a045a41286c6c4b400b801930068a03420006221d00246ca8024366c01a2c068a42140007221b0016431c09860021362e912000048940069a0006998d001e4240005060c01500068a0004b0fc5a0fd9014a528006203909590008998b812503d7230f2710065942140005431d02160122001a218c0045447b006d437c970586750766075007520002b064251f0355c57012a4aab509690790598000280900051907905980002a400005290005221b000c213c08962f8038ca0eb16a800a48608c15d50a790008889d482e9b35800d23198c0008590006339b97486c782429241212000088070a00084138001802d01e078004f0e0099a012200022400da4484d9800006292438003f5a0198f181e02732069a0006443d0a9e2ac000000900056a0005443b29380017431c186a92e008878f0006590005439c0029998d6c782429241212000088070a0006218c0039447b0065437c85759765006b776d864886389204910400e5986d006006032d3546456630fc000120240486ec0a0a0024300792000294058a4818060091781e00098005190005318c000d889d9705476407660010180e926423c78f00065901d80e9700130f800003346808194e4e00008066780c3034075932140007321c0010314c0896004827c6cad26a318c63180009590007449b0145025a03c9090000000074088a0007889d47549765002d776d4855930492049104004d986d40640052436c013d426c026d416c0271775b0349995d0359765c035d985d07600766076395780673956887588658090402000618618c059920b0984eb4c1510b616c2d9f61370a69003324050100045a8638003324a00100045a486540640006436c87250727000f426c87150717001b416c07660763870595780760076606730763870595750006775b860595650030765c9548953895289518958595050040985c (by decide +kernel)
theorem q10_38 : Closed 10 ⟨0x1000100010000000000000000001e,0x1000100000000001e00e100e100e100e103e0,0x100010001000100e0,0x10001001f001f001f0020002000200020031e⟩ := linkProof 0x765d q10_39 q10_40 (by decide +kernel)
theorem q10_34 : Closed 10 ⟨0x1000100010000000000000000001e,0x1000100000000000000e100e100e100e103e0,0x100010001000100e0,0x10001001f001f001f0000000000000000031e⟩ := linkProof 0x415c q10_35 q10_38 (by decide +kernel)
theorem q10_32 : Closed 10 ⟨0x1000100010000000000000000001e,0xe100e100e100e103e0,0x100010001000100e0,0x10001001f001f001f0000000000000000001e⟩ := linkProof 0x980d q10_33 q10_34 (by decide +kernel)
set_option maxHeartbeats 15000000 in
theorem q10_45 : Closed 10 ⟨0x400001008f0000000000000000001e,0x10001002100a60000006100610061006103e0,0x200080000000010021002100210060,0x100010041001f00df0000000000400040039e⟩ := certify 0xc40002035a002a0164c030c31a058901fc0266404924a20589002ad401d2480981833006690002a4e0000c045a18933d40000a045a0004774d96480492006004c60008035a0004774b0012334d001a324d0021314d002ad401d24800c1a63006690006314c2a00cc9c8183061a06496ccc0028492542420c98078993549254000c080060640389420098012000272206190005334d000b324d180d2a608a440000002e075a0288900312234450000000e6089a0007774d92540010324c91540028314c002f446b8568000312003ca0001a045a46540006665b8598609885758535852585150210021602320322013201220320032232140003321c0476ca0618000280046a0004664d0006c026000a0379687804d8200602099875957567840006987d000d774b02a448cc2a00000e055a08920982475446540009665b49084354425441547304720471040033995d480800a6985d040006460012008cf0112000005406090006874c00270001449fe3c78f1406490006446b95680900780aac00000a054a008022880022034a03f84c0e313f9fc560e87451084938740008327d000e317d08760782300b6090024982180f06016f3c014487054981240006321d817400030031b1811006044a7324321482040008321c81040018317c4854475446540034665b608849089585957595359525951543544254415495050054985c60354054 (by decide +kernel)
set_option maxHeartbeats 15000000 in
theorem q10_47 : Closed 10 ⟨0x40000101870000000000000000001e,0x10021002100a60018006100610061006103e0,0x2000200080000000010001002100210060,0x100010041001f01df0020002000400040039e⟩ := certify 0x150000b89070e7a231061900c008000664039900600cc02064035a00122a00c2d360c00ab2065a76380007881d00600cc02064035a0004881b0013431c0019871c060324440006045a4738436403420c2a2a48c04470000030075a234801ea8c380292055a24f3c0000f30990a21ea000f80120a990008871d0326000648c904800000055a0005223b0016443b41540020213c7e0060669c4c0d000032075a48384364034200600cc20064035a0a8091ec1400000a055a0005771d41548104000d213c86350019873d03600362034296000027915a008a6c020799246441540008213c000d446b0053436c956830180810026900c08c0060030369a21e005a6c147c1e1e0007998648043603420008200801190003213c000e873d00a443a0a004033a0060080a760703490004213d0837073704360342033c5a2d0f240007b0008ea0089a41540008213c0018446b002e436c95650034665b60889548953895859575952595159505 (by decide +kernel)
set_option maxHeartbeats 15000000 in
theorem q10_50 : Closed 10 ⟨0x200040000100c70000000000000000001e,0x10001012101a60318006100610161016103e0,0x2000a0010000010001002100210060,0x2100e70041001f00df0020002000400040039e⟩ := certify 0x2402000648618405895a540019a842280000a4075a03420002200801190003213c000312003c05001a045a0005446b0013436c85986098854885388575856585258515006c781ba4e27001293908696c6c66f438007254547f076900666c40680703690410012642180120021341240003221d0210012342140003221bca0519800000044a0004443d0013223d0019213d396838683754764800e4425da42211b0d85c0879021002160432012242540212415400050a38248003942884062a000438008e98d3f4b4154e60481609790008982d001b3690d0000495001d06290006443d021717484254000e60e61f47403ddaa0b517283718a50b49421800050a38248003942884062a41240007221d00050a38248003946804061a42140007221b0002e8ba09210421f8074000008d096a0008443d4242121a20f20a190404b886e037023c0c490009443b0031223d004e213d397838780093b20922403e19061900311001e3d91899062901200213060a18e78090c0000539983800120063a461c0000549000f280a479bacd118a02082dc1b09990008994b000f443b90292a5a300048a0673707290006883d485593040021982d41240026432c01260147012336d000d8027a921542543124012636d000d8027a9238060a18e7809003000539983800120063a46007000549000f280a479bacd118a00b78201b09990008994b000f443b90292a5a30004867a03707190006883d001f332b42140026221b485593040031981d0063431c006a447b00c5437c00e4425da42211b0d85c08790210021601224254021241540002523d00001c0a046a923842548a1e302a660078000a2c079a00082a00014a0003443d983802100216012202120002520300060088048a2f400050416a761a47e02a8901960a990008994b82154124012602120013214d0019443b0060a00ec00003499438483593840007883d0030223d0039213d485593040043437c9575004c987d011b446b0142436c006c781ba4e270012939086900a08c30600503694978003ea1e0000a7c2e904815c0007ba8470b690c560a07036900016c040239943802100216012202120002a1892800044900bbe0003ba47abcc5467d428017a23a0b590009994b82154124012602120013214d0019443b001f223d0003c0f0100005d29a02c73156be090a0008443d002e213d0039337b0210021601223254021231540271202bab824001200000e6089a00020a02010a0003998b000c214d0014997d4878003680003ec83c1c04642e42ae2ae4b50b6900b4003c49070d81e348007f086902100216012202120002a189280004490009900037896a012c66000318ce09590008994b82154124012602120012214d0018223d0021213d3478048a01e20090c300053900620a40c80003393124012602120007213d48284818b43e7e5a4c00ea72000007390d8b48cc00a8628005990005223d48280080228080220339325402120006228b31540017218c9875002a447d37843754005b887d4855930400b6436c956500bf986d72047104020d995d (by decide +kernel)
set_option maxHeartbeats 15000000 in
theorem q10_51 : Closed 10 ⟨0x200040000100870000000000000000001e,0x10001012100a60358006100610161016103e0,0x200080010000010001002100210060,0x2100a70041003f00df0020002000400040039e⟩ := certify 0xc080006640389002d3626f3f000001946065a006004c42008035a0004441d002d3626f3f000001946065a0006441b00600ac00008035a0004991d7104002d3626f3f000001946065a000606c62046035a0004441d002d3626f3f000001946065a0006441b01d4244e4536036000015b3c085a0007771d002d3626f3f000001946065a0002a464000c045a0004441d002d3626f3f000001946065a0006441b0014771b0033991b0050431c000c0600266403894138003324440006045a00052a342d11aed27228c0000280095a0008773d493801eda2200024055a4738763543940007993d0018213d43640342180d2a608a004400002e075a006006c04026035a00600ac00008035a0004991d41547104000c993d002a01248759e48205891238019200c91800a014055a964827080007443b18041c0303c00419002e088200e2031994340005443b000b223d004800002eac49c2f0004cc6085a470892040009223b91040028773d003e213c00249146004061800579091332ad800008f4055a0005217c0288900312234002280000e6089a0007437c0015446b0078436c85986098856885488538857585258515075005666c2a1ff6720000007470076a00020c606046036a0002a4e0000c045a48080005438c9515000c218c76988968764876380750097604770377079200c00660a00e030a3478964802100216012242540212415400604860c600033930430c04023a000280a001290003443d42540002888001390003223d000e883b0014213d001c447d0008600021348000360d9a47914409690025297698882040201406990025297698882050001406990006221b000e431c0007476cfc2045f0ba2e8000021d09790008889b03300048452887e3f00143e4080a0007219c9648002c447b96380053437c005a996d282833e882101000a43a076a0150015201220084000c408d88800000b872086a48080008431c9515000e981d764876380018996b00600ca00008036a00600c640008036a00600c602046036a380808330006448b000c998b00480000589749c13000bcc6086a4808930431540042fcae00827200606207793244421838080009441b912500a80280053931244800008a063c022e005a076a3254412438080009441b0010221d0007b80e02fbc099a00014a0026c096a81253214415400480000589749c13000bcc6086a4808812542149304000b331b0018221b95150042218c764800031a8d4aa1460ce19c2905204a0a79090c4f6a808c0034056a0005438c028806484689000000008ae6089a0007218c76450019446b7698763500c0066a000e030a4955094383040007996dc00498400106046a4818415401420008101f617100001e16066a0006331b0192024304000800056a321441540008101f617100001e16066a0006331b000f221b0c9624c000aa046a491838084154014200090025e1e3c1c01136066a480893040008331b117000bb8d3eff174bc467b218da0a59321441540025398242c00724066a48088125421493040009331b0015221b9515002a981d76480150015201229691278a6c5a00020779425423640007431c7645000d446b7635005d996b00dc436c016c986c720471040172995d (by decide +kernel)
theorem q10_49 : Closed 10 ⟨0x200040000100870000000000000000001e,0x10001012100a60318006100610161016103e0,0x200080010000010001002100210060,0x2100a70041001f00df0020002000400040039e⟩ := linkProof 0x665b q10_50 q10_51 (by decide +kernel)
set_option maxHeartbeats 15000000 in
theorem q10_52 : Closed 10 ⟨0x40000100870000000000000000001e,0x210021002100a60318006100610061006103e0,0x200080000000010001002100210060,0x2100210041001f03df0020002000400040039e⟩ := certify 0xc04002035a (by decide +kernel)
theorem q10_48 : Closed 10 ⟨0x40000100870000000000000000001e,0x10001002100a60318006100610061006103e0,0x200080000000010001002100210060,0x2100210041001f00df0020002000400040039e⟩ := linkProof 0x985d q10_49 q10_52 (by decide +kernel)
theorem q10_46 : Closed 10 ⟨0x40000100870000000000000000001e,0x10001002100a60018006100610061006103e0,0x200080000000010001002100210060,0x100010041001f00df0020002000400040039e⟩ := linkProof 0x985c q10_47 q10_48 (by decide +kernel)
theorem q10_44 : Closed 10 ⟨0x100870000000000000000001e,0x10001002100060000006100610061006103e0,0x200000000000010001002100210060,0x100010001001f009f0000000000400040039e⟩ := linkProof 0x435c6078 q10_45 q10_46 (by decide +kernel)
set_option maxHeartbeats 15000000 in
theorem q10_56 : Closed 10 ⟨0x2000200001000f0080000000000000001e,0x100010011000e0390006101e101e101e103e0,0x100000018000010021002100210060,0x21002f002f001f001f00a0004000400040039e⟩ := certify 0xc0730e000010040a9678964547680870087607830873485612ba339c000000d8070a001b4a1860030000005e060a0006449b9785087607820011879c08670018876d000c70576800c0000062068a9688967501b4647e2a000012055a000bdb021121ba5a121b86e1b9d0098a0d2c70971c59601c059a9cd81c19a80042004238078a0006321c73487248000c63e41c000930e5630360d94c098a0008324d0019314d0023449b987596750877002d886d0870087607830873968596750006886b003f876c0657000aaa02010a078308730a80780d940000ac055a087607820007879c4654000f665b96184808930492049104 (by decide +kernel)
set_option maxHeartbeats 15000000 in
theorem q10_59 : Closed 10 ⟨0x40004000600021000f0080000000000000001e,0x2100210011039e03d0006100e100e100e103e0,0x10038000c000010021002100210060,0x610061006f003f031f00e0004000400040039e⟩ := certify 0x3812318c40449c061e0600100045a94180005984c000501831984044922200129824800240cc02a4004190001024b39174a800158e4ca088a08920008981c143814280010994b0015984c084008460347049204822280013983480100010200019a5e703c03326438000543a80969921431250216013302180980022900019a5e703c03326438150003a8096991240009982c019732150010221d001e981c0022994b160318600188048a0002aa0a010a0e8c32c24a62703e3e00076939840007328d000c318d02bcad25368c47a2b158ac1a08990007994b09860892001d334d0046984c004d324d006a314d0008011906530e0002540409049248690c00068a055a1e2c1c7e1f0000005a9007090006984c41384128000f991b0015981c0008011906530e0002540409ca060000518004691e2c1c7e1f0000005a9007090006982c04260423341532150010991b00122a000000091e0519921508920007331d001f981c0023321d000532031ac604190018688002490024002479200000111a069a0006884b4198413841254011c10a2143dd5806693415321482040008991d0018688002490158046b09e788838000ac2e085a0009129c1a6309000b9e067a0006994b000f984c341532140016991b001221c0003244d805298304931592140008331d1c41f017c0bae422c11c2396705e0a5a941593149214000b331b0047981c004d321c008d314c097708770006c60a000e030a897847384728471847850006c237514bc00000240669001685bc239e587450000360368d07e00b6948659304920400b75e1ff9983560009018c60869148828380048be17ec176001b00204ea08690007448d138893040009d61ff98da000063606691488048e136340000c2405690005448d000e338d0024328d00153e48300180000052060a5d026f8c2081701580000218090a049700030af024060014047a0005449b000f339d048e136340000c24056902120006448d385892040021328c91040056318c005e997da202010a0002997b006d987c000ea8c318000322057a4788197818784738472847152028011992180005900933c0041993180001800500002a4604694215830491340008331d820491240011321d061d8e08018604694315830400248a25124e5700566c077a43158738002a7804800c0398058a83150006443b0010993b000264a74124633a262e001c15100a7a431583049134000b223b013622080119941883148214c6358f2000d404698798934883146c9c1db000001138068a22080119720634b400740000489c07690006994b000a884b0011334d001a324d00248a25124e0057566c077a82140007324c002a331b0005b8005e7eae2cb400313ca2ac0969472838759204000b881d06058100124004692e0d2049c0c0152406690005994b00181a400002221205690005224b413800181a400002221205690005331d22200129841583140004331b8798872887150023441d0084321c9104009d987d0003892318c00449479847384728478547150144536e881400198664102409690007997da202010a0002997b0016987c16f018000112047a4788472547150334569fc19e100003f00005320c0a7a04860002aa82010a49840004998b142e0a0618cc04691a10e703b0e0ae8002884688d2640a690008998b000e448d22080119941832140216471501220007218c385892049104002b987d0005018618c4044947984738478547254715b44fe4a120033001303608690006997da202010a0002997b0003812318c40449498498749374927491740009337b0020987c0056327c011a317c (by decide +kernel)
set_option maxHeartbeats 15000000 in
theorem q10_61 : Closed 10 ⟨0x40004000200031000f0080000000000000001e,0x2100210051030e03d0036100e100e100e103e0,0x10030000c000410021002100210060,0x710071002f00bf031f00a0004000400040039e⟩ := certify 0xcac300000014047a661b005a3084181818650749042004260024912d86500700055a1348873824380030492d80008880055a001849800c00088e05190008220801190003991b000cc0c06654035a0004331d0010321d0017334d0021324d0278095c3d0b088141d8eca0089a0001324a601bc30673f1f80008690007219c003f006922742700000006990006998b0386930400a64842c00096000002075a0006338d04360001b661cd30001404899617722a2b7e0000003a07990006998b8738000e334b87280034324c8718005c314c96780065987dcac300000014047a09700896039702970982006cc6c00a08035a000c66e00a00035a00022880013a0003332d0009339d006cc6c00a08035a0004339b82040016329c96789104001f987dcac300000014047a000c66e0a000035a96783865920491040008987d000e327c0035317cc497388d561384e139000979001b36d95004801c3c1d0619008028220082031a92180005982c000c18987892b00e0000067a0006321d197818781464473847280460046200014ae412007004042a0126004529001448a722040f0829008028220082031a0296079ea14018c0090005393c858030628a1806066a08920006983c000d992b0014982c001c221b000157cabe1cc5151a086bca7841004a2f410c39366550c005449100066a089291340007983c23150014331d1948184834280060000a18c904397ac8f1b06cc78f13068a0005e65892400a00000d06890006889b93289318000f983c001763209f0138c00f01e4ab0a390c0002a48e000a0c059a2134810493150008983c0011213c0028224b0686a0c70319931800241400c101a0001e12069a830493180088249258830c2d02a10000005cc3b80b9a02dc0048551b0a8502f8a80008999304000300049126038004191051c2c91290488313712c06e0000a7a0008993b000f883b0019992b0024332b002e221b000223867c12c55f96b487c31b000321c6430c1993189184000c881d000841b00219921823158304913400b4d8920f0f07f690007000087a0007221b02d0000055924844107a882b08992315918483049134000b881d001d331d287891040063984d00cc214c4738ad173018619205490420042606721c68980009250589000c924345492004056a0005998b0003fb84a6a4262a8e5088d0eb075aa94b9c0c9a5a1e00a2000c006a9017076991240007321d91840014118b8438842891040025984d000c06600042038a000828220082031a4c1c15c41515ac3a3a15076939840007328d000d318d09860892202801199218000c000f603870142407066991240007321d918418360c644006046a8324321492040007321c91040017318c04370098053c2b4cd46745487c440a40a0d10b6955aa001e6c4200720a7f078901220007213c0397000194300c601946048a0005339b09870002a080013a0003998b02e89f204048c155800478e0098a381501220009218c386592049104002e984d005f324c008a314c0090337b0163327c006218034b0904199318820492180a121c0a80016004055a9318000318005d51adc8003c1e066d01095a0008331d820491240012321d00241400c101a0001e12069a83049318006480c5630204190002553b1ac02cc604990005992b000b332b08470015126f08c204e01b24066a93180007224b872841380bd16801a73a13000780000379010a5a8738002401e38c000706058a93048315821424640009443b0036024a8a01c580058a9304831582140008441d001e331d029443e71757738000018c2308797819a8004f6e001e481c07792948341812f317612da004b1f800087900214200358000000e20068a0006334b000e994d82140019324c00024a330c600286041a6c0f39b000001c22068a0005998b842800024a330c600286041a7201faa2000ca806066a0005998b0437000d324c83148214001e441d0042331b15302393066586a2e0000008d0340a79472838159204000b881d0092321c002a01e60018050a058a38182042f43f0cf126159000678cf2300a9a94180098053c548cd42b40d17c440a40a6740b6955aa421e007f00720a6c078901220007213c0397000194300c601946048a0005339b0427001b214c384878a04e003606003c3c3e078a03967e000c000092182a2a3a07490009f0b1032280810800012678b40999000aa888011a02136dc0723d7217cc00395b073a0006213c00082880013a0003334d0011224b001b214c0023339d9645002d448b0056998d0030024900490086058a32140216381501220009218c38659204006b327c9104011d987d029e317c02a6776b (by decide +kernel)
set_option maxHeartbeats 15000000 in
theorem q10_62 : Closed 10 ⟨0x40004000200021000f0080000000000000001e,0x2100210051031e03d0006100e100e100e103e0,0x10030000c000010021002100210060,0x610061002f00bf031f00e0004000400040039e⟩ := certify 0x760076204000646030a19e3400004a00509089291440007984c412801861dc3000384ab0529079ee2a486034780057a932591240007982c01920240001203000569b4c6781344398956000054023117d08c0c699124000a982c0011441d32150022321d000f1e38c1e00a800011063a013600014ae412000384041a0d80300d1482433c0a20a28702140b8a08920009984c0010331b0019321c19781878473847282028011992180005900933c0041993180003f0006340690042390324841b095a0008331d820491240011321d01d4420027300708c0003819085a439843284315830400014f47860fcc742b70ad44980000f883240c5a43158738002a01e4800c060e058a83150006443b0014993b1dd00018eafafd1b64587e80386d0a5a432592348214431583049134000e223b01360228066c350008a000327c6a081902360322942804829418831482142eb17a259699b01c2000002a72a40a9a9348831402ac0060548188430180c12a08999648480139e0e1831510066a8948ea6c969c36000000ee56071a0006994d0009300c421f8000a4018066017809990008994b0018884b0022334d002e324d06628e0049c60429007f25fa151c84ee87380006206ac3600b5a0009992b001891400003078a052993250006332d009c669307e36004eb598c5c0879932483140009332b82140023324c0063331b20880119931800d200a2fc4848940200075a0006332b071025cb80292100055a382591840007882d01b02f66aa984e6a8000b000095a0007331d4728387592040020881d0924018b9e000692055a34988648369f6224e3c4264add960809b40030c600202200787e07690006992b231821440010994b4138d8d29346cde1286300059400095a0007331d00b4d83f8f248d2000007078085a0007331b8728002d441d00e8321c91040101987d04000646000606862020035a349889483428341808400986038702870187089200018630010001c004499304091200053c000d8a05490005338d28789104000f218c0017994d0009125583538a80003d065a0006994b0029984c0400064600080a00014a349834283415003f000d51b000002326069a00c006620064039a93150005331d2945214481040010994d0009125583538a80003d065a0006994b30032800025a931834253415924491440008224b002a984c002e214c47380093b46a9b0150a8541308490002cd31e8c00013049917962b2a3a720000007e07890006889b9438942894180010984c04000646000b181d08000000242a06197406129c000c00604036076900210018c101e3c7848606990006331b000e321c93f60d9c05004848480007890006889b94389428810494150022984c0400064630500022029a31448204810494150007984c000b324c0033314c004d337b1201a8a60000045a384504869648a286304f766c002a2a4e079a4398000aa888011a0213008dc00003c7b02ec3a811959a3f62700b990009213c03470010339d04962a60a000ba878f0006390005339b7e7311c65e7e12000000076a0006449d0987005411d8ac667e000000076a0006998b0032448d123c9c001804046a3214021601220007218c3858920491040047987d00f6327c024a317c0766 (by decide +kernel)
theorem q10_60 : Closed 10 ⟨0x40004000200021000f0080000000000000001e,0x2100210051030e03d0006100e100e100e103e0,0x10030000c000010021002100210060,0x610061002f00bf031f00a0004000400040039e⟩ := linkProof 0x446b q10_61 q10_62 (by decide +kernel)
theorem q10_58 : Closed 10 ⟨0x40004000200021000f0080000000000000001e,0x2100210011030e03d0006100e100e100e103e0,0x10030000c000010021002100210060,0x610061002f003f031f00a0004000400040039e⟩ := linkProof 0x776d q10_59 q10_60 (by decide +kernel)
set_option maxHeartbeats 15000000 in
theorem q10_63 : Closed 10 ⟨0x40004000200001000f0080000000000000001e,0x2100210011032e0390006100e100e100e103e0,0x100300008000010021002100210060,0x610061002f001f035f00a0004000400040039e⟩ := certify 0xe31d8000010040a758846540656753575257515 (by decide +kernel)
theorem q10_57 : Closed 10 ⟨0x200001000f0080000000000000001e,0x2100210011000e0390006100e100e100e103e0,0x100000008000010021002100210060,0x210021002f001f031f00a0004000400040039e⟩ := linkProof 0x665d60986088 q10_58 q10_63 (by decide +kernel)
theorem q10_55 : Closed 10 ⟨0x200001000f0000000000000000001e,0x10001000100060380006100e100e100e103e0,0x8000010021002100210060,0x210021002f001f001f0000000000400040039e⟩ := linkProof 0x985d470860354054 q10_56 q10_57 (by decide +kernel)
set_option maxHeartbeats 15000000 in
theorem q10_66 : Closed 10 ⟨0x4000200020000100470000000002000200001e,0x270001000103a603980061006101e101e103e0,0x6000000000220018000010001002100210060,0x6100670067001f025f0020002002400240039e⟩ := certify 0x6500652091005960001809030640016045a0500480a9e0071ee050a0005447d08760782000e879c38683768964809100596002a366c692000000046069a08700876047703770782000bd2824a8fc25800c20300c000093900024c31800000b0049a0005218c470883040011437c0018889d00038a5020000018049a0005889b0d92b0030000003a050a031e020398080000056a0843439473040008889d0003065018000014049a0005889b0016439c003f879c0043446b005a436c06500652000660622008030a4788001e22270858048000070669001278060c200022050a0005449b000d889d091e000a80280026055a47880006889b38787e7e7311c6120000005e075a01a94c3ec405919c40c865190839048702a229c28058000a058a0005448b5ec611127e007e7307690005218c049702a229c28058000a058a0005449b001e889d7e7e7311c6120000005e075a0006889b002e887d09770061e4a10012040a0004887b040090049e08002a050a47958598472847180009997b002802c0aa00028d056947888a02010a0002778d47150008d1e673c6fd802400000001a6095a0008778b859885150017217c47088304007a436c8565007f876d (by decide +kernel)
set_option maxHeartbeats 15000000 in
theorem q10_68 : Closed 10 ⟨0x400020002000a100070000000002000200001e,0x2700010241020603d80061006101e101e103e0,0x600000040020001c000010001002100210060,0xe10027002700bf021f0020002002400240039e⟩ := certify 0x380a1200029400499060498e00080046a47550005437c1d500080143232000038076a021a6000024a47550004437c000c217c9688786896489638967500c13e198d8c502000000120088a47087398864886380490049686480e05981402349218a3142684d40c0a8a08895847030ca28f0599076008760231121d4f228d6c200000f4083a2438000a2a22010a0003334b0426042347550010437c0014217c048702a8f956521321c1c8e8744c0899754802b0f558501121d0e928944408990007448d0011778b002f438d0039449d08960982008085820227035900c11a2ba890c00930000120083a0007889b3708840447640010779b0052439d02a42400067c800b1180c11b0859000a2002010a0003449b003000003ea44fa260362c80e40e488f0b590009779b00c10cf41296edce822c79c2922928380b8a47552223ac018a85da0005c83486927c0a9a0008773b06240240067ae4940529294829350007213d34981802180e4a400439000300a16fc8f45313a230d4920000900b6a0009213d487873940011449d002ae000d5280a878f1c0689043273940008449b02b98c439f9ec6c00090495e088a43940008779b04870400064674040003448b032400071400618c058a96487548000a223c0018d9000c6d07e1f980099aa26656ae24700000a896076a294829350008213d349800b3d600290a5b8658984d0a088a043773940009449d0430043603427494043273940006449b0026448d0400064674040003448b96750035778b0082889b8638009c439c00fd886d078002a60041230e056a0021062cf00001401822069a0006872d2418231802e800006a8d478452b8192e086a213442140009431d08170717021601220d806a6780000e1205193718078002a60040c48e056a001b0001519220049518066a41240007432c0126000f441b00600ca040a0036a42140005221b00030e030c00028804990024002f9a4360001d2a066a0006221b85384755000f871d002f431c96489638968596750053886b363c007e155a1300008c070a9648006e0c00000a038a0004446b968896759635000c460e3790cd0000250659372837180210fc2c89150000004824c4089a00022202010a0003998b000c997d00028020012a4838005a06135c2b8800010e11f87c0000190b6a09870002a200014a0003998b13640010338b3728000a3066a00003390098053c0d1cd45487c467440a40a2b40b6955aa7f1e42006c720a00078901220007214c0497000194300c031946048a0005449b0327001b213c098700242aa02c00001e054a0005998b4838000cd0b461bf87e00072064a0497000194300c031946048a0005449b09870002a200014a0003998b0327031796350017338b0043227b005c217c487801f8b59e0a64000000d86ca9087900528d9e5a40d200077406151baa4a9e0b8a4218000480004384a8a0f05b05a0012709590008221b0120021341240003221d1478372802f491831a288004e168e5270899000a690e049ce600003b0648d0a2099a42140009331d48388a293c7206002a005a03079996350007338b021698750122001f447d00026481544940043ba80e88061a68d35c350c59361b6584022902136dc0173d72cc5b003972074a0006214c049700059800a124e0078f0006490006449b03270016213c4838012224582d00120648482484084a00060a42338022f020260f23c8c2098a0008449b96350012338b098700022202010a0003998b021002169875012202120005447d0044227b0082217c9675008c778b00752a0025050c4000009912088a489800022202010a0003998b4815000e218c486573040115886d03cc002b4ca1c2a4d003002408994718041601420060008067a703190003c0002cc90100049901260006441b000c331b00600ca400a0036a471800600ca400a0036a42140005331b000c221b00c003601c279e55e1142f60009760000b998548375504160142000d0932001cea501e62800aa193099983040009331b30010c200239231800af80ea21ac7805452806c0007d08340b6a4214000a331d0817006000806a7703290004441b002a12004a3361890e860699421483040008331b0021221b003b871d964800a44a3000a4031a006000860a7703290004431d0817071702160122033c5a2d480780023801eca0089a23640008431c96450019446b9685967596350082886b01ab436c (by decide +kernel)
set_option maxHeartbeats 15000000 in
theorem q10_69 : Closed 10 ⟨0x4000200020002100070000000002000200001e,0x2700010001038603d80061006101e101e103e0,0x600000000020001c000010001002100210060,0x6100670067003f021f0020002002400240039e⟩ := certify 0x4000646489547959638000b102118aae060044c060a00600640806703391e3d202a40000034066a4248008410300000225e076a4718006006408067033900600640860703390004221b000a871d0013443b001a223b0020213c38953795964800122a55204800000044066a0006446b96350034436c96889678079007960497039700600080604703590002863300000010049a0005449b000b439c0b807dc00a28a289059901fc360007ac000961389cc10859475583040009439c0010879dc081d80000c2047a0470047685480870087201a630000658002a050a52ab0b98030dc062060a18566d66970000430076070a021601220008448d0060dc9fbf2ae0025124931a080a0007228b0018438d001f218c0023447d0028437d0876078200667a700008036a0a0903c000d1249905690005889d5c3e3e058600002c2c12075a47880007889b46464070618005690004887b47658304001c437c004e879c086702f48d200158047a47858978472847187e7e73c611120000005e076a000a7152134ce9094132000bd9730919000950ce2f0f2ab800322ea144bf09290008221b0497003ab3be077f5a6042c1619708590007449b0002a04352054858005e8ea3a943095943940342000a339b048760a82d0c9c0000363608078a00018054804803000419234800017c81370a64c2827486c40600098282330c69a26c864f30004e2a2a76079a0006223b0012443b001a213c0003c26c066003490004449b07818cca000004390004339b002e448b0059889b08770830068647380003887b6c9c73d817120000006a076a968896350008337b0071997dac56000c030a0003997b0054726618700000329c070a47889688473596353878471500d8011c026a00247aa00a000026056a0005882d472800184801380060000b4a066a4798000ba202010a0487006ca000000e030a0004448b000a889b0013227b0020887d149090036000054e060a9688478547150008887bac56000c030a0003997b003d217c4708830400c1436c0137876d (by decide +kernel)
theorem q10_67 : Closed 10 ⟨0x4000200020000100070000000002000200001e,0x2700010001020603d80061006101e101e103e0,0x6000000000200018000010001002100210060,0x6100270027003f021f0020002002400240039e⟩ := linkProof 0x876c0657 q10_68 q10_69 (by decide +kernel)
theorem q10_65 : Closed 10 ⟨0x200020000100070000000000000000001e,0x100010001000603980061006101e101e103e0,0x18000010001002100210060,0x2100270027001f001f0020002000400040039e⟩ := linkProof 0x665b961892049104 q10_66 q10_67 (by decide +kernel)
set_option maxHeartbeats 15000000 in
theorem q10_71 : Closed 10 ⟨0x4000400020000100470080008000000000001e,0x210021001903a603980061006100e100e103e0,0x180320008000010001002100210060,0x6100610067001f035f00a000a000400040039e⟩ := certify 0x9200064861840579646060870319a00801190002213c00152a48264000000044065a0006446b000f436c75987588756575257515 (by decide +kernel)
set_option maxHeartbeats 15000000 in
theorem q10_73 : Closed 10 ⟨0x4000400020002900070080008000000000001e,0x2100210059030603d80061036100e100e103e0,0x18030000c000010041002100210060,0x690069002700bf031f00a000a000400040039e⟩ := certify 0x73006760c0495400006044a480892049104126484600010046a3679fa35a2600032066a0005448d000b218d620044178602000038410759285891040008218c897808700986048702870187089201746c87090001206001c43e08790003439ce410821000b10008280b09890008331b1488964806800c0601c00479001e1a25980006c0320006690006331d000c448d285891040023218c002b997d006c365448188fc5a80000f8086a0007997b66860400035a9348243800c26604024a0003443d3e3eaa80eebc05920050075a4938231830c20002027a0003993d30c20002027a479830c20002027a0003993d4715000a113b0019443b0840c660033972487e30483c00002082070a941847150008213c92749174000f227b01e03795c13800828961004d09392318003f001b9a400004a01a069a090000659200038c059a94150006441d000e331d297521748104001b997d006c365448188fc5a80000f8086a0007997b005c217c00b3987c0730067604acd8c00000003a050a087009860287018708920006f93aaa04a170380e0009f0000979000186900c028010047a0005439c280891040011218c0018997dcac300000014047a0004997b04acd8c00000003a050a00c066e00a00035a0923217481040007997dcac300000014047a0004997b0014217c003b987c003f446b07600762001321321a4b4c6fca804b500055c5340b6a4128006664c0806703590004221d8a8a84ec60007890d8150769003633050048aa86058992180006982c04370991325d0df2043480011a16e0290a29008028202082031a92180005982c000f443b31280004c9324e2dc6021028400a3168096a0432a200499b8ae00091001e086a089291440008984c24150014441d00050a1270e000940851062900043800634558e8b4058e63f412095a0008982c0437372842150013221d004c331d4677d800669079df07596140062aa7800529003c006d39228000342a069a0296079e614a3000090005490012324486010500056a08920006984c000d992b0016982c432800a2291151407f2204000829008028202082031a0296079e614a30000900054900010e006624c5a102819824086a08920008984c000f992b0016982c0347001f223b4214003f331d0046221b19781878003307200a81834906590030022646278f1906499000ae9156f06f00002a074a94350007984c0400064600040065347507614a9a064a0006984c2344000b214c0346014498cc04497a0cf32662678f36068a0005e600916501a0004806890006889b94289418000f984c000263205dc609560f01e13e0a490c0002a480380a0c059a2144810494150008984c0011214c0027443b0327000540006a95130a3a43c000286c094a943513440437360c01a402628018064a96480006443b285891040015983d005d213c0064227b64600cc503199218001500860300c00b9885065a0006221d981864600cc503199218000a5cc00600035a0004221d9184000b881d000bd97333a42134c800141a7152099a0987048700ce606000a6038a931828380006448b0780507a8039202305590005998b0787a97600a804ad05390005338b00b4d83f8f248d2000007078085a0007441d00066140002aa7800529024694350660b0000356a1050629000918002ba102a0002b05a7685609990008992b000f442b083704373612b7ad07a19cb09249085a2418964883280009443b0a8a01e48038090c059a864894180346a232486c300000008c38079a84349418008824922a130c5880003b80005cc2d00b9a000212400037b4150c6c5000db2328c188760c9994340228066c320008a000027c5e08191051c2063293241b80012c06e0910a5a0008994b0011884b001e992b0029442b0033443b003d223b00b4d83f8f248d2000007078085a0007441d006d331d0098221b2858910400b6987d01c6217c00e43b6126c36108845c0879001b36900132a540120f067901260342021224640432236400050a38404d0a200e04064a000438008e8fd634e6048b41541609790008984d001b369001a54000121d06490006221d0437372824640430043603260342000e60e61f43dd740728371aa0b518a50b294128000a223b00050a38404d1a000e04063a24340007443b0002e8ba0910884000001f80748d095a0008221d0023441d002814191c584620046262ef08290007221b0049431d19781878009307600f84891906390030022646278f19064903400433000801b40219921800802820208203190004221d0003de919800038e048a000f280a47b346ea082dd18a001b09990008992b000f221b28659104001d984d23440022214c03460327034336033604025a943524641344034636033604025a9418000801b40219921800802822008203190004221d0c02880962000429000f280a47b346e8b782118a001b09990008992b000e221b001a114b24340021443b28659104002c983d005a213c0061227b000252382803800a045a931803422464043223648a1e30662a000a00782c079a00082820012a0003221d981864600cc503199218281591840006881d001891400003078a0529941824640430043684288328034204320003de01a407038c048a2f40005053b02d0aa240691f81960a990008992b84352344034604320013432d001b441d0024221b003a431d286591040048987d0106217c010e446b02da776b (by decide +kernel)
set_option maxHeartbeats 15000000 in
theorem q10_75 : Closed 10 ⟨0x400040002000a100070080008000000000001e,0x2100210359031e03d80061006100e100e103e0,0x58030000c000010001002100210060,0xe100e1002700bf031f00e000e000400040039e⟩ := certify 0x760076201861dc3000384ab05290720072600fc00638c64054001e92204085a42150008432c9124000d982c012624000c760329001001a302290027003d224360071600069a92480480324480190500056a39283244864894250009442d0008a008011a02960005294a4b0fc90000620395a0fd0959000810008bb4e3c0120f95aa3800096a93483685b0c120072800066a08920006443d0144b26c511d00056211f800086a94340008443b001b983c0025992b002b442b003f982c0044432c0049221b03000636006676c08046035a921891340006983c312808d11a88a8a3900004d0d210a80c0a5a0008221d006676c08046035a0004221b0430043603430433241523150006441d0023431d19781878783006c003190c54341eeb600019064a03460343963884188318ca0600005180046901200213000e688205e20319863893180006432d9124000b982c01260012991b0210012392140003221b000c18567a6007000012065a96388134000c18567a6007000012065a0006991b000e40d4330c6768006780c8f980099a86389328841831250900007680613586059a0433941593150008441d92140017221b0029431d004e981c0053227b060a31e0000009140519000a01b00219921800082820012a0003221d0009881d8648863894189318000930005b9d41c8002a800958c6091a8638941893183132ae9710b9fc000394593310990a198648942502469418fc501200a20082007e72079a0296000aa828011a08930229028d4f1a400004ca1c560869061b0110025a0003998b000c438d4200f240014c0a00065a96380006438c001a992b0023442b0031432c003e221b00677ca08000036a9818424267f0c2008200665a076a000a5cc00600035a0004221d9184000d881d863891340039634259536087c00055c0001343cc0b5a0009221b0021431d285891040079987d0157217c (by decide +kernel)
set_option maxHeartbeats 15000000 in
theorem q10_76 : Closed 10 ⟨0x4000400020002100070080008000000000001e,0x2100210019039e03d80061006100e100e103e0,0x18030000c000010001002100210060,0x6100610067003f031f00e000e000400040039e⟩ := certify 0x1000102208801198318819401962975021809800229000ab85651826e90c83211fe6086095a91240009982c21482138012601230012991b363110f06440270c0619813420a001290009e0000a51c710ce0f95bb98b0091a0008883b3148000d221b3198220801198418819481340005991d29751212068e07006c502a1e07690001d1b2223aa38c443500072b5c096991340009983c31483128ca06000051800469425a36ea002c005284a20769089291240008982c03260323431542150012221d20a0012900080880013a43980002912030c0044900015c0c589084e301d0b4f4086a08920008984c000e993b0014983c43154214001a221b0043991b001223a4c0000dbc050930030810025a941593150005221b001223a4c0000dbc05090005991d29750430043603430433241523150006991b001c441d0081431d006600c40080035a000c03a030026486056932180006882b56008a427e007200844c0779894583440008334ba2001360360c005b9e3a079a0006884b41280005b83624024780d00025241c48092a0008221d30034010025a0003221b419804b6024d22000b98058a0a72c84336481684c3503d0653040a6a32180009882b000a01b002198218839403820006339b08de5a5f000007b705590005889b91480014c8ea3e00001a054a24880008aa22010a0003884b094609432415000e441d0c0090dd80012384055a0005441b0780dfc94001e8d6056a0005221d003e991d29750026a03003d583c306292208011902247d340500da7e87a66b5c09090007884b423830034080025a0003332b429822080119021c1b1fe3f05a2d07836978098a08920008984c34253124000e992b0022982c421501260123049a60cc18000910055a0793968c11a1434a30943a000052c72f0ef00d5a2498000a01b00219000546565729c74683846c0674c20a6a08920009982c321831440010994b001d984c24150025441d00dc6e2c8e1181a0d6b27a08082a012602120009441b005e991b00d0431c016f981c09770877246090892240004c060a3e78c2d5e30489000649920491042920281857aa087be010003105db0a4992040001f0f814e2a001582789e278ef09692920281857aa087be011880005db0a490008219d0012228d001d218d0218602002492858471891040006218c479847850030438d89781e8c077906000013133a078a00242b6000580a9c05690137b2076f86b28944053c9208690007431c090c01800001779c059a0005112d24882388920428740019218d0001be7b0a63000004894c956986c01224000649001e22e01202401805690003266ca80380038054060a0006332b4218000e992b021861000249006a725496cc065f842a07490006992b3215000c221d0009d61ff98da000063606690006331d1488048e136340000c2405690005448d285891040035218c003c438d005f997d3e3eada47d2020202065076900f0d0bab915a4e270000049086960007fc6954e0000342b07690006218c47850010983c0018997b00b3987c38000c670329072007260074009525050c4000009912087a942542150009432c9124000e982c0126001001a3022924000c7603290074009525050c4000009912087a4298000114000091546090e0dec07e2c300d52240c7a4925000b992da202010a02460084d92122500ba4067a0005442b000a992b0021432c0026982c002b221b220801190492018700c0014c053a0005221b479847884715000c431d19781878002e0e004ac0046920880119831802180980022901200213222001298428931847250005432d9124000a982c01260010991b0210012392140003221b220801190ac30cc30118040a43150005991b20a00129220801190002882b9328312592140009221b478847150016431d0032981c0038227b208801199318208801190c050000494604690004432d9418931807f68f8a2b08a5c9cf15a200018a413e0f760d5a942502469418208801190296760009e2635e5ee7bcac07690006992b000b442b001a432c0026221b000a01b0021992180001800500021a460469421591240007221d91340c050000494604692208011902960003442b2208011994180720216438b160cc2aaca83dd05b0b2a06002a402a01749e05490005332d000f442b0014992b000c60602046038a841583150006441d0027221b0037431d285891040066987d027075433613800000033c5a08190186987428589104124739e80001971206690480798000300222050a94189318148100a5001c040a92042874a8722a0925a2d000116c080a0006998b01e67caca07ad6529083a18209499318421492042874220801199204001220019804e304090006690006228d94882318000d998b4785001b438d002b221b0034991b003b881b0012080f08036006081306694984987428589104124739e8000197120669012c0069480006448000a156080a00d80886020a0003993b31282208011998740003221d00b400931e0c03c001a000b2087a431542140009221b4798001e991b0025881b47150032431db44fe4a120000199303608690006997d00b45a62ef2ba0000061706c08690007997b08802d600000a29c05990840c66003390003439c987492749174000d227b009c987c0191217c0767 (by decide +kernel)
theorem q10_74 : Closed 10 ⟨0x4000400020002100070080008000000000001e,0x2100210019031e03d80061006100e100e103e0,0x18030000c000010001002100210060,0x6100610027003f031f00e000e000400040039e⟩ := linkProof 0x776b q10_75 q10_76 (by decide +kernel)
theorem q10_72 : Closed 10 ⟨0x4000400020000100070080008000000000001e,0x2100210019030603d80061006100e100e103e0,0x180300008000010001002100210060,0x6100610027003f031f00a000a000400040039e⟩ := linkProof 0x436c0657 q10_73 q10_74 (by decide +kernel)
theorem q10_70 : Closed 10 ⟨0x20000100070000000000000000001e,0x2100210001000603980061006100e100e103e0,0x8000010001002100210060,0x2100210027001f031f0020002000400040039e⟩ := linkProof 0x665b6098608875487538 q10_71 q10_72 (by decide +kernel)
theorem q10_64 : Closed 10 ⟨0x20000100070000000000000000001e,0x100010001000603980061006100e100e103e0,0x8000010001002100210060,0x2100210027001f001f0020002000400040039e⟩ := linkProof 0x985d q10_65 q10_70 (by decide +kernel)
theorem q10_54 : Closed 10 ⟨0x20000100070000000000000000001e,0x100010001000603800061006100e100e103e0,0x8000010001002100210060,0x2100210027001f001f0000000000400040039e⟩ := linkProof 0x435c q10_55 q10_64 (by decide +kernel)
set_option maxHeartbeats 15000000 in
theorem q10_77 : Closed 10 ⟨0x100070000000000000000001e,0x210021002100060380006100610061006103e0,0x10001002100210060,0x2100210021001f039f0000000000400040039e⟩ := certify 0x500503 (by decide +kernel)
theorem q10_53 : Closed 10 ⟨0x100070000000000000000001e,0x10001000100060380006100610061006103e0,0x10001002100210060,0x2100210021001f001f0000000000400040039e⟩ := linkProof 0x975d q10_54 q10_77 (by decide +kernel)
theorem q10_43 : Closed 10 ⟨0x100070000000000000000001e,0x10001000100020000006100610061006103e0,0x10001002100210060,0x100010001001f001f0000000000000040039e⟩ := linkProof 0x975c6025 q10_44 q10_53 (by decide +kernel)
set_option maxHeartbeats 15000000 in
theorem q10_80 : Closed 10 ⟨0x40000101830000000000000000001e,0x10021002100a2001c006100610061006103e0,0x2000200080000000010001000100210060,0x100010041001f01df0020002000200040039e⟩ := certify 0x301000320219000180028c0002870419006006c04446035a8138006006c06246035a000238760005e839722f8001e590095a0008881d0002a403200c045a0004881b00600cc00264035a83150005441d001b431d00600cc00264035a006006c40446035a48150005881d00600cc00264035a0004881b0011431c0035871c003c421c33282882e81010a4003a075a126400079020bac1000f0016065a060324022006045a3728000612246240038a0010065a000648c900120000055a180cc2d1000e0612065a00015015ca82b5000280d60361320a5a01ea8030e292055a0004881b000e441b0015871c001c431c0024442b002b112d00079020bac1000f0016065a0006112b003b432c0036480119b00005180606998104126401f8001558b9c96652bc015e085a86380008432c86250013872d060324402006045a47284264024200079020bac1000f0016065a0006112b000648c904020000055a1324426400079020bac1000f0016065a0006112b000f332b00024064b0c0140a045a4828170842640242003042001b20488001700072085a470881040009112b2ee22e0017f9a797433d90ef10da0a6913244264003042001b20488001700072085a4708723543248104000b112b0017332b8625002e872d0a800154b600079405494154136412640008446b005a436c00b5426c956830180110026974000014802626380068075a027000005d8480073f0a410308290007432d30580800026934180400026986380004872d0009432c03cc002b43a642a0060134240899472804260242006008007a67032900210001280240061700066902360007442b000d112b00600ac40a00035a472800600ac40a00035a43240005112b000c332b00c606600a0203998648176504260242000d0932002947381e002a862993099981040009112b00210000b92004881b000699312800af80ea21a054c785280007d006c8340b5a4324000a112d082700600800a76703390004442b002a12011893648746060699432481040008112b0024332b0039872d0870087607830873186517650006446b006a436c0086426c9565008c665b60889548953895289585957595159505 (by decide +kernel)
set_option maxHeartbeats 15000000 in
theorem q10_86 : Closed 10 ⟨0x2000600040000500c30000000000000080001e,0x10001032303a2031c0061006101e1036103e0,0x2201a0030000010001004100210060,0xe300e70045001f00df00200020002000c0039e⟩ := certify 0xd80004814702814a2944819a3790a69027c1e3f0921c0037378c06a089912079d29614704690004439c0987060030c80688030c05390005998b8138fc460066a80000d2564e079a6c001e70000e1136068a0005998b0147000e431c0026112d247823788648863812f0005716e09a306000811dc3490a6902100146381800012c24da092363d3786625086985389328013612312d15956003d8000d0849015000331a238963d3a8009c0859932800025561d8b018cd04990005334b000f994b0017331b0023441b0002a180494004490c049960196c044a0004994b03170024000069e1400c10120699432895380008331b0015881d002410061208c01e058a953883250007332d0048112d247886480db849e00002601a058a9428932807928ea000387014056a0005432d9875000f447d0065437d278408772754002d13a5f8b8000d803d0669397802748588316b078385484c00002dc77b2b4b0d691728000b447b001a1de140000800051924783818360000804c8a00ae2a2507290024002481e1400c0d0006990006994b090020c90a024180052992440006224b347821540018881d17488648003703e822b53e5c80004888204365430b299234023698280006043e354cea064000a7a295ac431f0b690a8a380780024312059a85489428120014670c5a00512584070a0006442d000f112d001a332b00010d8402299328090075278088702a050a0005332d9284000c882d0036447d06729581800248870589000c105912480364050a0005998b37e16e8089f70900600d188004e40a9a060200c80081e013053992340006432d92840011228b02f4ea27302c4008952abc000899000ab23b22800e7066860000cd20095a0008432d018d2021dba9800bf392dc4308390007432c0987000400c6605c030a0004998b00024b040e00018d04990005228b21540029118b8648004b447b00a8227b120070ea1712849000850769078062a2c00d201305690005223b005d980127d3804306690005993d34788648000200760003300704691e667db006cd4060060a0005223b00c027ab834000b5adc0015709290007993d0015447d0271202bab824000009000e6089a0318209912480024050a0005998b8404000f447b003e997d863800ff437c000c460fc868c00034250669173817280210fc2caa048000904800c4089a00020a02010a0003998b000c997d00028080013a4818005a06135c2000b8810e87c00011f0190b5a09870012780920280000055a0005998b21540012118b1738fc1ba2834ba000020c0008190098053c0d1548cd47c440a40a6742b40b5955aa7f421e00720a6c00078902320007324c049700420b5446843c3c000007490006449b0137001c321c098700020a02010a0003998b4818000cd0b4dcc780001ff2064a0497000c002c749c36362c0007490006449b098710502d80000a044a0004998b0137012795150019118b0046337b0061327c487801f8b59e48052001b0d800a9087900528d9e5a40000d277451baa4061a9e0b8a43280004800043a28128f0168005b12709690008332b0230032342340003332d2478173802f49183510d0002d1c939270899fc460066a80000d2564e079a43240007112d48188a293c067200005a2a03079995150007118b032698750232001d447d000264815449477500200e834d1a6a019c350c69361b6c14023903236dc017723dcc00395b72074a0006324c0497000598009144e3c7800006490006449b01370016321c4818012224580016920090499284084a00060a42338bc008203c8f2260c2098a0008449b95150012118b098700020a02010a0003998b032003269875023203220005447d0044337b0080327c9575008a778b00094e0001824004004a068a489800020a02010a0003998b4825000d328c485593040117436c9204 (by decide +kernel)
set_option maxHeartbeats 15000000 in
theorem q10_89 : Closed 10 ⟨0x2000200040001d00c30000000000000080001e,0x410041032303a2031c00e100e100e1036103e0,0x2200a0030000410041004100210060,0xe300e3005d031f00df00200020002000c0039e⟩ := certify 0xc4a235cc4e1384e559000979001b36d802a00e1e241d0629008022800822032a93280005983c000c189848f007001580067a0006432d297828782154174817380150015200014ae2600e0004043a023600450014914e440a880f0839008022800822032a0396079ea0053002460005493c841b01450c0306065a08920006984c000d993b0014983c001c332b000157cabe1cc34128a94f08200944d78f410c49366462a2a2488000065a089292440007984c34250014442d41382918281800600143180904491cc319831805048a0005e65921250000000d06890006889b94389428000e984c001764f8644600780f009cab0a490c0048ca8002800e059a3244820494250008984c0011324c0027331b0066321c015001520914492c0003c48305299828008824925882d030c0000005cc2a13b80b9a0003000224c07240042994280003000224c07240042900f44485001d856670c80000087a09820008994b000f443b0017993b00b4d8921e078d2000e0fe00087a0007442d002b332b7e7e4e72d20000707166075a0e9030090126045a0004332d9284000d882d387892040044321c95150049981d1748adc446186c120519000c06600402038a000822800822032a4c1c1515c4ac3a3a1515075949840007438d000d428d0986089208a001299328000c000e1ec00a120387065992340007432d92840030012a9060038c058a8434432493040008432c92040018428c0147013706721e21800246250589000c90d912480144055a0005998b0003fb84a6a421ca31541d60eb552911ab9c0c9a5a1e0000a2006a900c17075992340007432d92840014228b814881380098053c2b4674cd47c440a40a5480d10b5955aa006c1e00720a427f078902320007324c049700019431800328c6048a0005449b0987000e82ee0004034a0004998b02e89f012811560011e304e0098a482502320009328c48559304002e431c92040055981d0088421c008e447b0146437c006310696009042994288304932802a000212ba4c00233480044089a0008802801190003442d98284e879bc0004014ac065a0005882d85159128090058081202a3000529942843250007112d830492340021432d4200c1b002c7000a068a94048425832431540bd16801b098e73c00001bc001010a6a87480009441b0246029443e72ecba000031a702308797819a84f00001e486e1c07793918412812f3424ba00963f1b400087900214200c06800070020068a0006441b000e991d83240019431c0022442b10203393ced52c8000bc001050520a790008882d00361e00c24000169120069a84049428006024ac618204290002553b5805998604990005993b000b443b08170015126e6212700d9024065a94280007331b1248002a01878019400a058a940484250007442d00361e00c24000169120069a6c0eda70000e0022068a0005998b813800024a31980050c6042a720153f006541006065a0005998b0147000d431c8424001e442b8738004a112d008f432c2042f43f09319e00033c678aca300a9a912806726071800249620589067260718090096205890005332b049700019431800328c6048a0005449b01370015321c48187e000c0000182a2a923a0719000aaa80013903236dc072723dcc0039175b074a0006324c0137000e63353a65dc81192a8aa7420009990008441d0017321c04970092ea6f408f9aa72390016108490007449b9515002a118b098700022a00014a0003998b4200c1b16380000a068a43240326482502320009328c485593040060437c9204011e987d0282427c (by decide +kernel)
set_option maxHeartbeats 15000000 in
theorem q10_90 : Closed 10 ⟨0x2000200040000d00c30000000000000080001e,0x410041032303b2031c006100e100e1036103e0,0x2200a0030000010041004100210060,0xe300e3004d031f00df00600020002000c0039e⟩ := certify 0x750075200666c4006870369023646d87700907966df07690005332b001321321a46fcb4ca8000055c4b55340b5a001b3690d00000092a1d06190006332dc60419200800044a0004332b0017442d8a8a8460ec0090d878150759000822800822032993280005983c04170991325d1021be3488d0b70000290a39008022800822032a93280005983c000f441b123800050a1270e00a0402510639000438006363a154b4398fd05812096a0008983c0417173843250013332d900512daa2800539008022800822032a0396079e6285300240000549001a31ec0a618000055a08920006984c000d993b0014983c413800a22294914e44081e000839008022800822032a039600274e6192a54014000006694200aa41600d001c065a08920006984c000e993b0015983c0147001e331b4324003c332b0004c9324e180b72100028c28568095a0412a2003724cae12200001e085a089292440008984c34250014442d0089112d297828780033920800c1aa4906690031100643c7989906499000ae5691f000006f2a074a94150007984c04000546000400643a6d00a55d9a064a0006984c3144000b324c01460143192c04491c06198318ac048a0005e600b125000006c806890006889b94389428000e984c000262ec644600780f25593e0a490c00012a8002838c059a3244820494250008984c0011324c0026441b0137000540006a8c25463a0000a43c6c094a941521440417360cd00401400998064a95480006441b386892040015981d005c321c0063337b0117327c07500752003c8930055818000629932885159128580324003808048a000bd9733384d908c85069c00152099a0487002d13fc196e800d804306790006448b0011998d078052a1c04803a305690005998b0787a985c0012aad05190005118b00b4d83fc9078d2000e00078086a0007442d002e332b000180331000498304290005332d0024007091d006d980000629932800046800606221e000438cd0b823096a0008332d9828021001364818a23200486c00008c3830079a854894280146008824922a158830c0000005cc3b82d00b9a000888066c0006691a03282000c40929942821f0066c00019323a019428001780a29000aa8a0012909820004994b000e443b0019993b0024441b002f331b066001600b508d050639000918002b8a884000169da2b05609990008993b0417002a006001b20246002e0699342895480008441b001a881d00b4d83fc9078d2000e00078086a0007442d0059332b006d112d6640cc05032993280c3ca4050800045a0004332d9284000b882d3868920400bd327c957500c2987d7648 (by decide +kernel)
theorem q10_88 : Closed 10 ⟨0x2000200040000d00c30000000000000080001e,0x410041032303a2031c006100e100e1036103e0,0x2200a0030000010041004100210060,0xe300e3004d031f00df00200020002000c0039e⟩ := linkProof 0x446b q10_89 q10_90 (by decide +kernel)
set_option maxHeartbeats 15000000 in
theorem q10_91 : Closed 10 ⟨0x2000200040000500c30000000000000080001e,0x410041032303ba031c0061006100e1036103e0,0x2200a0030000010001004100210060,0xe300e30045031f00df00600060002000c0039e⟩ := certify 0x666c400687036900666c4086070369000822800822032993150005983c04170317ce06080c30000439000822800822032993280005983c0146001b3691b2a00e1e0e800629008022800822032a93280005983c000d441b001b431c002a112d000c185730f007000012066a0006432d29682868275476487638 (by decide +kernel)
theorem q10_87 : Closed 10 ⟨0x2000200040000500c30000000000000080001e,0x410041032303a2031c0061006100e1036103e0,0x2200a0030000010001004100210060,0xe300e30045031f00df00200020002000c0039e⟩ := linkProof 0x436c q10_88 q10_91 (by decide +kernel)
theorem q10_85 : Closed 10 ⟨0x2000200040000500c30000000000000080001e,0x10001032303a2031c0061006100e1036103e0,0x2200a0030000010001004100210060,0xe300e30045001f00df00200020002000c0039e⟩ := linkProof 0x986d q10_86 q10_87 (by decide +kernel)
set_option maxHeartbeats 15000000 in
theorem q10_92 : Closed 10 ⟨0x2000200040000100c30000000000000080001e,0x10001032303be031c006100610061036103e0,0x2200a0030000010001000100210060,0xe300e30041001f00df00600060006000c0039e⟩ := certify 0x55b125cc4e1384e402230969 (by decide +kernel)
theorem q10_84 : Closed 10 ⟨0x2000200040000100c30000000000000000001e,0x10001032103a2031c006100610061036103e0,0x2000a0030000010001000100210060,0xe300e30041001f00df0020002000200040039e⟩ := linkProof 0x426c7104 q10_85 q10_92 (by decide +kernel)
set_option maxHeartbeats 15000000 in
theorem q10_93 : Closed 10 ⟨0x200040000100c30000000000000000001e,0x210001012101a2031c006100610061016103e0,0x2000a0010000010001000100210060,0x2100e30041001f02df0020002000200040039e⟩ := certify 0x8a0092002424242e1807691206800263c004191328000138005d8480073f0a410308290007432d065808000269003c02e49248c8000589002a00e90061048c058912029863114004890004442b000b112d000156004487848400c1440008890007112b9638001c772d0021432c3c3600157e5a0000138c070a000312003c00281a045a0005446b000d436c0040426c85986098854885388528857585658515 (by decide +kernel)
theorem q10_83 : Closed 10 ⟨0x200040000100c30000000000000000001e,0x10001012101a2031c006100610061016103e0,0x2000a0010000010001000100210060,0x2100e30041001f00df0020002000200040039e⟩ := linkProof 0x995d q10_84 q10_93 (by decide +kernel)
set_option maxHeartbeats 15000000 in
theorem q10_95 : Closed 10 ⟨0x2000200040000100830000000000000000001e,0x10001032100a2035c006100610061036103e0,0x200080030000010001000100210060,0xa300a30041003f00df0020002000200040039e⟩ := certify 0x750056600600c600408036a000620052812046a0002a4e0000c045a48080005438c9528000c428c76988968764876387628075009760477037702770792000618a90002a5400008067a2154174896481738963800e5a52059800479000200502c00600a042a00082082010a0003332d000a882b00c006600a0e030a37480005112d2478964800c006600a0e030a20280119c660040041800429498817548466280000243c0007790006998d002a0006c1b4284a4072060a0006442d0015882b060031250002248005290002882001290003882b000a112d0025432d002b447d0046437d0025297698880040a0140699e0630d60016c044a0004889b0011803402190003119b1748964800c0066a000e030a183498031280048a183498002a80048a0004332b013701270416786e9c8a00843c3c009a077a0006114b0167f2db66080000000174e508890007889b8548001f449b030c004542000ce3c1e067ce080a415401420009119b0030447d0002cd9b0e00028604990167f2db66080000000174e508890007889b0011803402190003119b96480014447b9638005c437c962800b2427c00ba996da00a0109282833e882101000a43a076a4a478619045e056a952895150006981d000e421c7648763876280015996b00ea986c0750056601b0060067818005c001190e086ac6800e2003290003881d2418231844020586080038003056076ac6800e2003290003881d2418008401300013892206290005441d21340014431d2154182a0d8a60000000442e076a000528b48d3b4468009c80028e80096a3418000620a50012046a480892040006221b00042024618c0c30c4b68f80002f59ec0b6a0009441d000138004ca645d0f03c00a365f4096a95482808000a441b95380029881d00600c604008036a853885150006991d0039431c769876487638762509eac073000004b505790977015000152f8a8783f0000b08080a1748964817286c0042d812ac200000c6076a0005d1aa811bc768006a86400170097a0008449b00250200813380000052060a000aa882010a0003449b000b229b000270603ea4c1fa0417000001da096a0018008499e006cc001c067a0006449b006006600558030a0004229b85150017119b00053754cdaa02c000168004219309890008889b0040447d300008b0021902888463619e11a002f15920086a0007431c0effaabf5860840000002958f2f50a890008889b00231638400285002f000619016038e80e382388055a14a486665c3800022600078a0006438c0147000aaa02010a0003881d0013431c0092e27c43e4689ae96c00003c3cc13a0b594154000a432d0effaabf5860840000002958f2f50a890008889b0031229b06381a00020204190004119b964817280051447b015000152f8a8783f0000b08080a17489648003f00002b600f081b24069995488428001da8ac95461200f000c96a33a261340b39000180302007180004590005331b0010442d95158128063cfb0aa4000016057a9548842800c00660a00e030a94250005442d000e112d3264002d447d0d0700ea8003048c0599002529769888204020140699000d186c01f00012000206290001c0302406200204590021000c7981e3c2500c06990006442b000d432c01470016221b001e431c076a78c18001202105890005889b03300048452887e3f00143e4080a0007119b96480036447b96250071227b96380113437c8204011c996d282833e882101000a43a076a21540008101f617100001e16066ac00498020106046a38180009121920c003801410066a0192024300100800056a000c0601698100031c12066a0a80ae0015a9500002801b1ac1320a6a00010a7000099112065a0005992b000f442b0017982c001e432c0026441b002d221d0008101f617100001e16066a0006221b003d431c00fc00a22897c00002b8a04e0879920421542a7e73ac496650015f5e086a95380007431c95150013981d764876387625005e996bc0606624037942184154014244020586083800003056076aa924877925820579231801804a4318280014056a954838080007441b00480000589749c00098bcc6086a480893040009331b9204001a881d0022321c182a0d8a60000000442e076ada73a002003c065a48184194415401427ea22897c0057000a04e08790003c093c4c9e60a23e00007a8120a790008441b436483040012331b001c991d000528b48d3b446a720000028e80096a49184154014200c3a00f00c004390020e882e002033994140005441b9304000c331b9515001a881d0040321d7648000240f4ca63181c0479a9300c30c59a05790004119b946493649264a933cc30c91a0579c086600403790003431c9464936400840134e0000922064941540006431d0013421d76450024446b76987635762500c0066a000e030a49550943830482040008996dc00498400106046a4818415401422a2a0cc0484400007030076a314800010a7000099112065a1e000093c4c9e60a20007c07a8120a790008982d01360192024304000800056a0005331b0017441b42640021321c00607e9c664c00000d32076a4918415401420066c6400062037983242318436400fc00a22897c00002b8a04e08790007331d002400d8d9c003061106067993040007331b5ab4724460001c36076a954838080007441b426492040024321c95150030981d76488a4968ba0000251607494154136412640008446b763576250069996b010b436c02ef986c02f3426c7104 (by decide +kernel)
set_option maxHeartbeats 15000000 in
theorem q10_96 : Closed 10 ⟨0x200040000100830000000000000000001e,0x210001012100a2035c006100610061016103e0,0x200080010000010001000100210060,0x2100a30041003f02df0020002000200040039e⟩ := certify 0x61000320219006004c04208035a7138910400032a00c33008800c3a065a91380007771b000606c06246035a0621c62a838be056e554000ece460a5a0008771d000606c06246035a0433741573150007441d9104006004c04208035a0004771b001e431d048000290c010018055a419879857104000606c60246035a41780008286c3915cea156000004f6ec095a0008771d0002a460200c045a0146002d3626f3f000001946065a0006441b000d771b001e991b0028431c0059421c01b000030333c005c230010e085a000c086002e003190004772d1428132844050208860038300056075a000c086002e003190004772d1428420098000004a72206190005442d12340015432d1264180d2a608a000044002e075a00052a342d11aed0009c8a300280095a342801ed92408024055a470891040006112b0004261802430cc0c4b68f82f50009ec0b5a0009442d0001393200174990f03c0d9029f4095a96481708000a442b96380029772d048000c900288018055a763876250007992d003a432c00600ac00008035a048000c90a008018055a0600012c0601019a055a170807130007447b000e997b0004819e1e0d8b11b000083001ea095a4928170842640242004800002eac49c001784cc6085a470891040009112b0007b80b03826ef1a0528000026c095a723513244264004800002eac49c001784cc6085a4708723543249104000b112b0018332b96250032327c00ae004a00121212ba4607191464136412640009446b0053436c00b8426c85986098856885488538852885758515 (by decide +kernel)
theorem q10_94 : Closed 10 ⟨0x200040000100830000000000000000001e,0x10001012100a2035c006100610061016103e0,0x200080010000010001000100210060,0x2100a30041003f00df0020002000200040039e⟩ := linkProof 0x995d q10_95 q10_96 (by decide +kernel)
theorem q10_82 : Closed 10 ⟨0x200040000100830000000000000000001e,0x10001012100a2031c006100610061016103e0,0x200080010000010001000100210060,0x2100a30041001f00df0020002000200040039e⟩ := linkProof 0x665b q10_83 q10_94 (by decide +kernel)
set_option maxHeartbeats 15000000 in
theorem q10_97 : Closed 10 ⟨0x40000100830000000000000000001e,0x210021002100a2031c006100610061006103e0,0x200080000000010001000100210060,0x2100210041001f03df0020002000200040039e⟩ := certify 0xc00402035a (by decide +kernel)
theorem q10_81 : Closed 10 ⟨0x40000100830000000000000000001e,0x10001002100a2031c006100610061006103e0,0x200080000000010001000100210060,0x2100210041001f00df0020002000200040039e⟩ := linkProof 0x985d q10_82 q10_97 (by decide +kernel)
theorem q10_79 : Closed 10 ⟨0x100830000000000000000001e,0x1000100210002001c006100610061006103e0,0x200000000000010001000100210060,0x100010001001f009f0020002000200040039e⟩ := linkProof 0x985c6078 q10_80 q10_81 (by decide +kernel)
set_option maxHeartbeats 15000000 in
theorem q10_104 : Closed 10 ⟨0x4000200060000d00430000000001000200001e,0x230045000103a2039c006102e102e101e103e0,0x20004000002a0018000010041004100210060,0x6d0063006f011f025f0020002001200240039e⟩ := certify 0x9c6c7317d8120000006a075a8598851519787e7e7311c6120000005e075ad88798094a4b04691bb5ec702449944bf488fe8922550a890006307900164212580180639d3e094a0002aa22010a0323003a88dc00003c7b011959a3f62702ec0b890009324c000f441b0019331b0023321c048701661dbe7e83ba6582c0119708690007448b00010ca852216150003a8ea5e943096941840142000a118b0497a8602d9c0c0036360008079a0c00206038c00459314826ebe40a604ea61486c00130510182330c596ca286304f002a2a4e76078a0006331b0011441b0018321c0030c62c660003490004448be0818cc0028004190004118b002c449b006e998b0076997d08770380780498004024050a479585980007997ba5c6000c030a0003887b129c01824004004a067a4788471585151978472500c308c4025a000240602c040012045a0005993d4738091e000a8000a026055a4788000e8a02010a0497001278060c008022050a0005449b000b998b0013337b0020997d129c01824004004a067a4788479547250008997b0061e4a00812040a0004887b003c327c47088304 (by decide +kernel)
set_option maxHeartbeats 15000000 in
theorem q10_105 : Closed 10 ⟨0x4000200060000500430000000001000200001e,0x230045000103ba039c0061006102e101e103e0,0x20004000002a0018000010001004100210060,0x6500630067011f025f0060006001200240039e⟩ := certify 0x48066c0031900038a5020000018049a9818001b00010a22a54f3f1b06190006881d000e221d9718001801471248cf000519981885150007771d764876389418931800b80026fc000096f64307598598714871380009221b000a01b00219001651e60000cd800519981842001cae260000a2a84307690006881d97180002200801199818851591740006771d0017221d763891340002a8a80119832894180002a8a80119000246020007080c049a439804770007883b7638c20c00ba48c0005e3772079a8538470812743a36729c06000729438849a100ab018005290004883dc20c00ba48c0005e3772079a0006883b0014773b001e993b002d442b303cc8500cd800000639832894188274003000d506664645a15801b0080a854837650009442b0013772d000246020007080c049a94184325730482349134000a332d00b80026fc000096f64307590006992d31484050d232815a80000629753884288328180b1d72043a7304823491340006432d0010441d971800b80026fc000096f643075985980007771d007a221b009a431d000a01b002193218000a01b0021901f8005d04c006e000b07102080a0007332b7648000d992d0064980b196c043a96388538475587150008771d412800a007c6000e030a3788000a01b00219321831840005998b14468c001bc704190004778d005d980002539f4306690005778b8148005d980002539f4306690298003002190003887b02a06c6003290003227b000f441db4cc007812000024338c078a000a0002010a0003887b7548000c441b759875387515003c881d000570720024c73188259d49c085091903006b6259024a8605690005994b7548ea1b1ca1c065229800c6085a9648370800931c6c1a4a04393498606a02c003190003994d02221f90a9d8786d8e2001ce095a0007994b0013774b001d884b42388728002d4800a985a00a02ec060a9488006000a80006035a0004884b76489418000f332b001200c4cee47eded291074901b00000438783f6a259206c0869348803773425000a994b75482401d0500019b9250669820000d826002ac68a2b07690006998b000d448d001200c4cee47eded291074900f0030306428072067a3488097234250008994b75482401d0500019b9250669820000d826002ac68a2b07690006998b000d448d0020778d9c211b11620002314b96090a0006332b004c772d2148024084600c53a49800028a0c48040b7a7248842800ab035ec00092b0c4b4087a85480237370874257415000b442d00cc9672648001fe060a85487238004e24258a57006c5612075a84157424004e24258a57006c5612075a84157548a80783018392057a74150005884b31440010994b00b11249c9e000002d32087a0006772d0022332b002b442b0044441d1c81bc041620da0f61ed2f1320000a699788e9479e42366f1d7401ee5a73b00004c90c290009438c09770005d0cc132a038006019bcab000091989740009997b000a2020012998740004887b724872384d89747fc1161210e067030314d5bde40c0a942493248414831424438540b400f834074bab3c0a3a043604339424841440c02400390c047a89784c9011121248483d076940c02400390c047a0004887b000b997d02c02400390c047a89740005997b0019447d0026437da807800d8392057a83140005437c02470001f9bc0038645400b8f30973370969963847658314000b772d004a432c0074441b0005b8b4003ea5e400c4eacca38b0969963885384755000b771d6a2006c003194a22009181800539024646840f001242523707690ac78003138004690004887b8148000c442b0013332b42001cae260000a2a84307690006772d420024ba34008ab43843076903920007441d000220800139781574140005441b7598753875150033881d018f221d0012007a3a90009c2a3707290002580018a0001a040a0005334b84980033110048070429004fea6212035426a0860006663605020b8a0009334b75980010994b75488428006c555142400042060a85483708742574150009442d014608a0012983282d26780804298428002428ca803b001205290005442d87282d26780804298428000c02c0ac7603290004442d8274000b772d73148234001b432d00e0ea210013934000003380080a94889425741400015a8a7a3c307e63a09300001f106495b80c0a94257648a80783018392057a74250005994b32440014884b02460024b6301e60601800ac07798765975503420432942493248414831404300343043604339424841440c02400390c047a8978000322f65ccce908005069c5484d098a087740c02400390c047a0004887b000f997d02c02400390c047a89740005997b001d447d0025437da807800d8392057a83140005437c003c442b0a20012984288882010a0002443b001c40970a48402e050a473582740007773d000138006c0bd9a9aa0002c002a6090a0008442d963847658314001d772d00088002010a4978008401b002c70530067a0005779d342885980a200129498800046156168a9a21a40008c09300090a0008889b4938000e779b0a2001298428493582940005339b92480004a03634a4d1b18c0016500378090a0008442d01a45a6c1fc7800000e0f124080a0007442b76380039992d00b9432c00db441b001d100021a80000d3e2b8e308198598963885384755000b771d0118221b0307431c (by decide +kernel)
theorem q10_103 : Closed 10 ⟨0x4000200060000500430000000000000200001e,0x230001000103a2039c0061006102e101e103e0,0x20000000002a0018000010001004100210060,0x6500630067001f025f0020002000200240039e⟩ := linkProof 0x436c8204 q10_104 q10_105 (by decide +kernel)
set_option maxHeartbeats 15000000 in
theorem q10_106 : Closed 10 ⟨0x4000200020000500430000000000000200001e,0x230041004103a2039c00610061026101e103e0,0x2000000000220018000010001004100210060,0x6500630063019f025f0020002000200240039e⟩ := certify 0x91005960001809030032016045a0483480a807801e6055a8548a008011918740003447d000b437d087607820014879c2868276896489638091005968a02010a47088304820430c32004025a0500480a9e0001e8055a0005447d000a327d446200861702003800410769376882040008327c78980870087604770377027707820002c5d00a282852228c2a04860000000b6a0e5131a646a75000003c085a0006332d247885480680a0250000e980057900093c34033000191b0006590006112d000d447d376882040024327c002c889d001c1224ab0540001eea060a0006889b00660e6c4000036a814834183010601c024a0003441daa3e3eee80bc92000550076a48183128000a0002010a0003881d36100002028a4988000a0002010a0003881d4925000a221b0019441b048066c00319d20400c00002048a84284935013749250008321c83948294000f339b000378007804e57000258408284d091931280006fe0123300250001a068a00a200c072447a2c0006076a84250007442d000f112d389532947204001d889d001c1224ab0540001eea060a0006889b005e329c00b2879c96480910059608970797002a366c692000000046069a001b66305a1818188465071900016c064080cab800958009c1270959231800016c064080caba56000009c1270959241800147201f95002938000066a00093c34033000191b000659882801190002772b000a432d0012441d001d431d00019a0795800000046a5a306b61601e1e0006291221b02c018004390004332b040091848e00048005790005778b74040013448b0146000196698e00027404897217962b2a0000007e3a07790006778b8948000e441b8938002c431c89280057421c005f889d00038a5020000018049a0005889b006e879c091005960d92b0030000003a050a0870087604770377078206cb0004025a00e86a78409b0008437800a9083914a44412d3088400078c9b0093e70a69000300f01406034004790018280c00a9418005590005113d000c442b00866060c40003390004112d001c223d0025447d12f03000101a047a0004447b83040031437c72040039889d00038a5020000018049a0005889b0d92b0030000003a050a031e020398002000056a0843023243940322429473047204000c889d00038a5020000018049a0005889b001a439c0063879c0067429c00dd446b0196436c (by decide +kernel)
theorem q10_102 : Closed 10 ⟨0x4000200020000500430000000000000200001e,0x230001000103a2039c00610061026101e103e0,0x2000000000220018000010001004100210060,0x6500630063001f025f0020002000200240039e⟩ := linkProof 0x876d q10_103 q10_106 (by decide +kernel)
set_option maxHeartbeats 15000000 in
theorem q10_107 : Closed 10 ⟨0x4000200020000100430000000000000200001e,0x230001000103be039c00610061006101e103e0,0x2000000000220018000010001000100210060,0x6100630063001f025f0060006000600240039e⟩ := certify 0x6500652 (by decide +kernel)
theorem q10_101 : Closed 10 ⟨0x4000200020000100430000000000000200001e,0x230001000103a2039c00610061006101e103e0,0x2000000000220018000010001000100210060,0x6100630063001f025f0020002000200240039e⟩ := linkProof 0x426c q10_102 q10_107 (by decide +kernel)
set_option maxHeartbeats 15000000 in
theorem q10_110 : Closed 10 ⟨0x4000200020002d00030000000000000200001e,0x2300010001020203dc00610261026101e103e0,0x200000000020001c000010041004100210060,0x6d00230023003f021f0020002000200240039e⟩ := certify 0x600640086703290008082001290003321c964800122a55204800000044066a0006446b96889678963596250298d43e8b22119190cb1119081904970da4280a80000716059a0005449b5e11c612007e7e7307590005329c0987048704b6b0c00000003a050a02dca2271aaa000000026432089a0007998d000e448b7e7e73c611120000005e076a0006118b7e7e73c611120000005e076a0006998b09770877ac56000c030a0003997b00113c262e1000001207065900247aa00a000026056a006ca000000e030a0004998d000b448b00247aa00a000026056a47980006998b00321900024704199418471591840007118b0877ac56000c030a0003997b002a117b001091201e0000aa050a47859688473847280009887b15f28e5071b83485a0000002421e0a6a978802e8c23aae9440012348005b08990007778d06c20002027a0003448b0d800368001badab05290005118b968896250020327c470883048204009b876d545a00a81942000028a4076a01420008082001290003321c9688964896759635962500a083c00065035949780320032602321364032212640001201549120a50a324002252cb0a49001b00a85d8180001e0f06790006114b0010324d0018997d4764003680003ec1c083c4642ae2ae2e44b50b5900b4003c0e248d869000787f08590320032602320322000415850240044900390049b0924007a62006990006994b83254234023603220010324d0016331d001f321d1478048a00878030c90005190068008060c203191234023603220007321d48384828000690b63d89c348003a8008080009190d8b4b030018aa8005990005331d48380080282002820319136403220006338b12640019328c9875002c447d17840877003ea1e00002e9a7c0480007ba15c8470b5900086034021994180003c0f0101740029a1cc5502ebe090a0008441d000c9636003d58cd0000c273085903200326023203220004158502400449002086080c1c6cfe60ca91a9011bc446130010220e99000b994b83254234023603220015324d001b331d0024441b0034321d003f447b009c117b48657304720400c1886d00c080c000630359b458000044242a2a540007998548041601420008082001290003321c000e871d964896859675963596250019886b006e0c00000a038a96889675964596359625062a01b300000014058a0005886d09007aa000000b0a051a008028200282031a03f84c0e7f188ac1d0ebf851081948740008437d000e427d08760782301904b0021983280f0603c580512f07051982340006432d8274021c00274386c240a02a1c48081a743443248304000a432c8204001a427c186417641464136412640038886b004a446b013b876c (by decide +kernel)
set_option maxHeartbeats 15000000 in
theorem q10_112 : Closed 10 ⟨0x400020002000a500030000000000000200001e,0x2300010241021a03dc00610061026101e103e0,0x200000040020001c000010001004100210060,0xe50023002300bf021f0060006000200240039e⟩ := certify 0x2400034027b000429231802700000092ec0073c83850308190007431d3043080002593003088002590c0001e68079c30005990001880600630114046a0005441b000c221d3003088002590003221b85380017771d001c431c968896489638967596250d80004801428e14a294cd0903790a5900273075500183002b48061a1203bd292b0704590004439c0987060032030688c00c05390005998b823820a21c2dcae0ab00000049a3015e0a1a6c01383800089c36068a0005998b02470010432c0027221d147813788548853812f0005704d2dc306000ee1023490a59000415802a40044904369325000415802a400449002d003170c0a0062a1806690006994b000c334b0827032700240000f0d14008181206994318963882480009332b00012c24926d0363d0cdbc25085986389318023600012c24926d0363d0cdbc25085983249318006499850b000419000255630eb018cd04990005994b000b334b0016332b0022442b002411801208031e058a963883150007331d004e221d147885480003126110000246049a9418931807928c0a803801d4055a0005431d9875000f447d006b437d178408771764002d13a45ff000001b3d06593978003c16106541152b0659078060ba800c049305590005113b347885480001201549120a000a1464a252cb0a391e66d8f806c01ae0060a0005113b000f447d001f997d04628b181ef8935bf3022a08aa03011327170d5927180271202b8495c000000048e6089a0318224252480024050a0005998b000e997d8548001c447b001a1c57800200000529147838283600004c808a002aae2507190a8032448c00e70005990005994b090022430a006900051991440006114b347812640017882d2748854800011583f605118f6e0400004842506492a90c5900080c340219931800270001687003c4a90c066991340007331dc0281e3066500006784e079a864894181200140c675a00255184070a0006441d0010331b001f221d002b447d06729466000229070589000c12415248d024050a0005998b37e16e8098493e80600c002314e40a9a0602020300800793053991340006431d91840011118b02f4ea2758980008957a94000899000ab23b22b9c000668603300120096a0008431d018d2021d32dc00bf5b9c84308390007431c098700040c06650c030a0004998b00024b01e000300d04990005118b12640029228b8548004b447b009c117b853800e5437c7204018d886d9c0000843c1216005450079a02700000092ec0073c83850308190007431d30430800025932030800025985380004871d0009431c96489638968596759625001f886b (by decide +kernel)
set_option maxHeartbeats 15000000 in
theorem q10_115 : Closed 10 ⟨0x4000200060002500030000000001000208001e,0x2300450001039a03dc0061006302e101e103e0,0x200040000028001c000010003004100210060,0x6500630067013f021f0060006001200248039e⟩ := certify 0xa01b00219001500483d2a000009c2060a92180007332b7c6a575e000017b8070a0005771d4128000a01b002193218968806180014026a0003778b06180022026a0003338b814802a06c6003290090340c2980045992180005332b000a441d7538001d881d72007880b49a004e960007596c7e002a366000003288070a348803770008994b75480cc20048ba00c0375e72078a964837080b120060200000b0050a3498606a02c003190003994d0cc20048ba00c0375e72078a0006994b0013774b001d884b42388728025c00005d09800215a15043086996880008772d0007d82820a32088dd0014285088096a000bb8008d8061f836001245e9c8099a0008772d764894180014332b214800e4000a87e654168e77ffa8090a9688723803003876580055ea050a72488428a9e00018a518057a964885483708742574150009442d01d470212700134000640180080a8498843884157424a9e00018a518057a74158548370800014f4ad43c347403f29300000c90f895b80c0a8415000b774b0014994b1dd1b6000af863a2c3f41b403dfa0a0a843593447314841574249144000e334b0480d99010008024057a0005772d0038442b004c332b0057441d000c001e7860086fa743061979231840d0a4050a024687280a8c02448001a7000599968847250007772d000a60300219941800d82806020a0003443b0009442b001a332b004e6c26a2f5aa0b000002a6090a0007441d963885384755002e771d000180050c005a4d042900183c1400742000004e060a76489418024606c20002027a4878a9e00018a518057a0004778d34189688000a6030021948980005591816a882a5a40002423300090a0008998b4838000f778b000a603002199418483591840006338b81480026442b0031332bd9283486c9358c0000059778090a0007441d75380042881d0120221d01f29a8cc4202a0a8e877156097ac4903001a8a4500071a4080a0006778d9688000c6600002a038a0004778b06180014026a0003438c754875388128284000131ad0d80660cd9e1f21990a69968872487238000a187e002704e078002b4480f7092996889638831472480009009c70c306000656060987659755034204329424932484148314000bd8c85ce423380050552a704d099a09770877047702c4800021cc047a0004997b00d9383800089c36067a96880006887b0019437da9e0000ce612057a932483140006437c0060c7000426037a0004772d0037442b0045432c0002e850000c037a0004771d000a6070005c030a0004881d005e221d007e441b00245a00c155a001546c060a8498424908c140001338066a0005994b75488428c2434e480136050a964832448548370874257415000a442d014608a001298328008305800229872806180014026a8928962582740006772d73148234000e432d0030ed0030c7045994257414c68a18005a0e4c90077a7425964837084e00248a255700566c12076a94250007774b0011884b1d10004c94e824b17000e0a880c60a6a942574148244000b334b024600012e826c7fc24208b0e067031ab418bde40c0a94249324841483140120004385a0a800f8345d40eb3c0a3a043604339424841402c4800021cc047a98784c1190121248483d075902c4800021cc047a0004997b000b887d40c4800021cc047a98740005887b0019447d0027437da9e0000ce612057a932483140006437c003f442b460f840012524237075902c4800021cc047a0004997b924860690088848005590004442d02c4800021cc047a792574240006442b76887638001c992d0002d16e00179fa800c4f28ab38b09599638476596258314000c772d0094432c00a9441b0044a1440002bd8da00073f5f47f88170b59963885384755000c771d00d6221b (by decide +kernel)
set_option maxHeartbeats 15000000 in
theorem q10_116 : Closed 10 ⟨0x4000200060002500030000000001000200001e,0x2300450001039a03dc0061006102e101f903e0,0x200040000028001c000010001004100210060,0x6500630067013f021f0062006201200240039e⟩ := certify 0x48066c003196c240d144004d0623c00081998180190004c111683e1f172680008190007881d0010221d9718c0730e000010040a0004771d7648763894189318001200e5992800000574060a9418931800090084a80240018a40067a94250246941812c300001954047a002400ac0051ea800559000936146ad000199e0006290006998b000d438d00643d288a251601c83108290006438c2e1482c22448a90906590005992d0022442b002d432c0877000a080801198974091c318012480038050a0005992d24182318000d997b002404980c428a80400000084653a00c0b299874000a887b0480798000300222050a94189318962582749174000a227b714871380061221b000a01b002194846aa006c000519941802640019540d4000028adc4e08190007441d76889818000180050c005a4d04290005881d9718020a403002199418002a0200a804200012ba069a0006441d76889818000180050c005a4d04290005881d91740016771d0030221d76389134060001864768026a050a94180001c95c001cc9309662270750850929000240048c03098a046a0005883b76389c0024b44cde02000084074a853847080093998348ca044943886600ac2003290003883d9c0024b44cde02000084074a0006883b0012773b001c993b0002409325c0000e044a9648854837650008772d12023920330004590004992d003e442b3148016800000c25a72390a5c3b0080a0007441d9718001b000c79b805400ddc060a94180001c2002c206a8004292a94003ede54006cba0007590006889b1950000cc769a1800504040bfd7c0a0a0008449b8b92c34c009607727f3c090a0006772d007b2590a006303c6b56080a0006332d12023920330004590004992d002d442b0060f189e3c0ceda060a0005441d003d771d0090221b00c9431d (by decide +kernel)
theorem q10_114 : Closed 10 ⟨0x4000200060002500030000000000000200001e,0x2300010001039a03dc0061006102e101e103e0,0x200000000028001c000010001004100210060,0x6500630067003f021f0060006000200240039e⟩ := linkProof 0x431c8204 q10_115 q10_116 (by decide +kernel)
set_option maxHeartbeats 15000000 in
theorem q10_117 : Closed 10 ⟨0x4000200020002500030000000000000200001e,0x2300410041039a03dc00610061026101e103e0,0x200000000020001c000010001004100210060,0x650063006301bf021f0060006000200240039e⟩ := certify 0x12a5700a50010046a00080820012900600640086703290004112b0009432c9688967828682768964896389625 (by decide +kernel)
theorem q10_113 : Closed 10 ⟨0x4000200020002500030000000000000200001e,0x2300010001039a03dc00610061026101e103e0,0x200000000020001c000010001004100210060,0x6500630063003f021f0060006000200240039e⟩ := linkProof 0x876d q10_114 q10_117 (by decide +kernel)
theorem q10_111 : Closed 10 ⟨0x4000200020002500030000000000000200001e,0x2300010001021a03dc00610061026101e103e0,0x200000000020001c000010001004100210060,0x6500230023003f021f0060006000200240039e⟩ := linkProof 0x876c q10_112 q10_113 (by decide +kernel)
theorem q10_109 : Closed 10 ⟨0x4000200020002500030000000000000200001e,0x2300010001020203dc00610061026101e103e0,0x200000000020001c000010001004100210060,0x6500230023003f021f0020002000200240039e⟩ := linkProof 0x436c q10_110 q10_111 (by decide +kernel)
set_option maxHeartbeats 15000000 in
theorem q10_119 : Closed 10 ⟨0x400020002000a100030000000000000200001e,0x2300010241021e03dc00610061006101e103e0,0x200000040020001c000010001000100210060,0xe10023002300bf021f0060006000600240039e⟩ := certify 0x27c078a631812046a001bd6013938c1830048068a021a6000024a47550004437c8528000d427c96887868964896389628967502893e00155bc0000058f0aa089a8628941893189218078c00a340014024050a9418931800082022010a941830c2003202190003441d8675971800024a060c000bd2041942150006771d9818000a2002010a9418481591840006881d86389134001e431d862891240029421d0050a07d5325d1b2800000009006082f0b5981380003c0748c05030c049a863894189318005205b0021902469418005205b002190311196a530fa3219466202c08990007992b000c442b0013432c0877000670667994a19c0000056840b4091a94189318000a227b714871388528002d771d000498000aa440018c4b01c1907e096947642718967587384328000618859f1018d0000005a360c909790006905a0e9263ac49608000024c090a943582144708000b227ba80daa00f65e13005a1307594978000a603002190003997d85482708000e447b0025773d0006787e0015640c436d0000eeac090a94180009223b0001b0006ca81ed0004350e1225309590008993b85380040e400318d0459971827640006773b314800067848000ea394006f87f12e52090a863800270084573000001b290659487a0009861905590004229b2134000d439d0018441d0050a07d5325d1b2800000009006082f0b590009881d00020828011986489418060228e03300041902960005442b00024034292003c004199418000bd94154a9c134c800173908ce09990877047703770570075334240003447b04800a20004807860569000a14c91002676ca51d067a0006993b4315853847550010337b362a001809259c004154073a0006332dfc0056d24eac0067a8660799375534240008772d0034442b003c992b002411800201231e058a96380343753884158315000a441d85280057771d00d1431d078001256a1c746a050a8548000108003f1cab0090488bb0080a9648843884288415000b774b24910e000a212cf7431a9245ce9c0a4a854800022022010a96480237962884258314376472148415000b774b0016324c0146001e0d846ea000001229065901685bc239e580360368d07e07450b599755841483140085e22f84e1fbbe20480000304da5650b592978126d177cc00004b1f90908590006997d0012437d00028008011a0005c017409be308560000086020091a0987185780c00292046a0004998b000f448d00028008011a0003448b0012384d8003090d055903220006997d470883140023437c82140045427c004d441b10b04546ca26580180300600038b0a590008881d0480048696480006324c00070f914c0d836c60e509599418031e00aa8e4809000559934803900c944b0007c0301b18cc089a000c822415af69c90a2c0b0b328a09990008994b0011334d0019324d07802a4010000598056a924400f4ce000ca140022159d800085993240008332b0010324c0987ca0052c0404c4c4c007607990006998b003f448d00273075500003062b48061a94840007448b087700e08e2000e4031a93280043982c02400439029600522c300219048601461c00090c0519000bd00040a763a8fa429337e13209990008994b000f993b0014992b001b223da22693cd807a43ac3e4e083a92340007223b4738000670667994a19c0000056840b4091a94180009337b0037327c000108583913a001b0d928f0088a964884150009441d8538852847550095771d011c431c022a421c0262886d09002ac000000a9e056930430100025932030100025985280004871d0009421c964896389628968596750015886b (by decide +kernel)
set_option maxHeartbeats 15000000 in
theorem q10_120 : Closed 10 ⟨0x4000200020002100030000000000000200001e,0x2300010001039e03dc00610061006101e103e0,0x200000000020001c000010001000100210060,0x6100630063003f021f0060006000600240039e⟩ := certify 0xa01b002199218000a0c3002199318000a6030021994180001800500002a4604690005441d98189718000a6030021994180001800500002a4604690005441d9174000c871d9134001c431d91240023421d01300136000a0c300219000629460002a78005290005432d94189318005205b0021902469418005205b0021900066630080c030a0004992b0009442b0010432c0877d9e00011c2b0057a182400003152048a0004887d24182318000c997b1d1317705440630000009929d0490a1998740009887b0060c600002a037a9418931891740007227b7148713885280044871d030005362418213493040001800580e600c6046943887838432807300876047702770782001d0019389008860f0006690006997b20a001290002227b0011883d000a60300219439843280005883b000903f0000ea6d897e30005cb96098a754828654388029019000006047a24784200903071090836068a0005774b084608432835000f883d00014006fd0a906904590e720eaac0018dd1d42a082998182488000a6030021900024004fd0b818004590005994b000a884b0014874c001b883b2418003a993b004c807e07e4143c10e55140001258280b0a000a60300219923472140005883d004c807e07e4143c10e55140001258280b0a0009883b94189134001d223b007d873c3148060000050002a6cc05290014040856ea24426ee4060a2244738000163e15061902960006882b00812a83235b82d16d68bd0c082a7428732898180a8002400029e02c05090009f85615b7a218006b84ddd0f809690008a82a010983150004439d000e879c0015882b0021992b2466004f598400009396070a7304831591340009432d003c872c0043441d120034a06180045989280002082801190003992d9418000a6030021902960004442b000a6030021994180012a27e7300008223fc070a10562690e00470004f18080a0006332d000e442b0014992b683cb52a2a0865e4070a0005441d8528002f871d00fb431d040005469404b41f006c97be252541fc070a8498000108003f1cab0090488bb0080a0007994b8438842884150013874c0400054631449404002d0c00d98d626007fe060a8498003002434e480136050a0005994b38658425721484150012874c0018324c014613924fc540c060309e4a087a841483148214dbc4c001223a056a004080c6600003590004887da022010a0002887b947893788414831408700876047707820011066090000306064a060a5a901f001e2c1c7e076a0005329d98782043600002490003887d94788414000478ba300fc000601806015206090a0010004d4118204c8262060a0037c2ec22c12482c46c00a00a58c1110b594795000a439d0012429d8974001d447d0034997b0470047698748414001258186001224b006c060a00c85f8c03e905e2f00134630859000330006401c8b16c0e83a2b000095949840009438d0012428d9874001b447d0001802811200160044948740006997b0029887b0065437d0079427d08a001298328827400631a002072040a0004992b2d267808042984280c012005480604290004442d8274731482340012be9f803168000702c2be097a43880084903240e20836067a0005883b07360733472543250013992b0022432d0009005016400246121906595a4632a0078a120006890005887b72987235001140002380a1eeac210659492543240008992d7b7f1e0235a5055a0004442dc8004066037a43240004992b476583140027432c82140058427c00de441b0a9749e0180002a4059a098704872bf593ea5941ed7583dc7b8f12750a490008998b0cc140032818040a0004448b0877ab04d2000132050a0022877c1e91999a80001261266182950b59030000198aa085a2d168008a08990007998b0012887d0018997b1b9349680f48a60002885122514b0a1998740009887b0042d2303c78001038ae077a4788003949281ea000100f37069998740007887b47250011327c664c0da12b4000013f92080a0006441d853885284755005b871d0170431c02b7421c08670767 (by decide +kernel)
theorem q10_118 : Closed 10 ⟨0x4000200020002100030000000000000200001e,0x2300010001021e03dc00610061006101e103e0,0x200000000020001c000010001000100210060,0x6100230023003f021f0060006000600240039e⟩ := linkProof 0x876c q10_119 q10_120 (by decide +kernel)
theorem q10_108 : Closed 10 ⟨0x4000200020000100030000000000000200001e,0x2300010001020203dc00610061006101e103e0,0x2000000000200018000010001000100210060,0x6100230023003f021f0020002000200240039e⟩ := linkProof 0x426c0657 q10_109 q10_118 (by decide +kernel)
theorem q10_100 : Closed 10 ⟨0x200020000100030000000000000000001e,0x1000100010002039c00610061006101e103e0,0x18000010001000100210060,0x2100230023001f001f0020002000200040039e⟩ := linkProof 0x665b96189104 q10_101 q10_108 (by decide +kernel)
set_option maxHeartbeats 15000000 in
theorem q10_121 : Closed 10 ⟨0x20000100030000000000000000001e,0x21002100010002039c00610061006100e103e0,0x8000010001000100210060,0x2100210023001f031f0020002000200040039e⟩ := certify 0x48079800000c222050a94189318921808920036080842520469932802a000415640c0000788ea22b31e0a6992340009432d000a01b00219005c8d9161102c0014022a00097a43240008992b000d432c001f428c019202400012030005690ac30cc01918040a4288423542150007432ca022010a480072a20000305c22b4070a478893180008432d00015c61780a93c24156359e0869942593244215000a432c91240019982c0320032602330323431542150006431d0031421d18780120012604921be1c001ca9e05690382021110d88b822044430fb3c40a6991240009982c214821380320032602330323431542150006431d001a421d0130013600020880013a43887e6dd85657302a37075943988c8ca1c850863e535650076a0006993b000e983c43150015431d000f1e009144e0000598064a0146001ec00a8000a710057a0002a82a010a9283385560c8224874c03701b9bd02450c594984000a438d000f428d098608920090a301e3cf2a1406599428932800052800948becd83c488b4b1000095943259234000a432d92840cf1ae918513ae000030d72fa1150a5939283284ae9019edc00001d1a41c085a0006442b78aa9230e900055943240005992d0216b58bad0806560ac9a96e095a482543240009992b0024432c003a428c0054441b005d431c0078421c09770099987d001a79a4c6186032050a000208800139938800020a00014949840004438d000a428d000a01b002199218000a0c3002199318000a6030021949840004431d91240287000c421d0012117b98740026987c076700a20096701212125c2a078a089200240030f9200340a4000619932800240030f9200340a400061992340007432d001e630180280b0c056a823543240007432c9628001a428c000c18567a60000e0012065a0006421d1764002c776b07200676126484030010046a00d24aa580787010056a964800020820012929840004448d000c438d098608920014987c006664c008670359006664c080670359000828200282031993250005983c0427032700014a20280e02000439000828200282031993180005983c0246001b369153600e077c000619008028200282031a93180005983c000d442b001c432c002b221d000c18567a6007000012065a0006431d1764003a776b07200676126484600010046a3679fa35a264c044066a0005448d09860892000d987c001948b461e000001846067a089309830002a002010a098608920005987c000f446b6c6c6638f4005454727f0759006664c0806703590420023643280230032342340003332d0320023343240003332bca0329800000044a0004441d0013331d0019321d02a44b0300000a8e056a08920982146413641264000a446b1764002e776b0052436c00a8426c0657a28e18121250360c077900014a4838a50010045aa00801196460068703190003221b0007431cf2a654481818c6000779646006870319000f1e00164240000034065a2a6c02a000cb8c32065a48286460068703196460608703190003332b0008982d0010441b0018331b001d321c00152a48264000000044065a0006446b002c436c003c426c75987588756575150047665b1958609818586088754875387528 (by decide +kernel)
theorem q10_99 : Closed 10 ⟨0x20000100030000000000000000001e,0x1000100010002039c00610061006100e103e0,0x8000010001000100210060,0x2100210023001f001f0020002000200040039e⟩ := linkProof 0x985d q10_100 q10_121 (by decide +kernel)
set_option maxHeartbeats 15000000 in
theorem q10_122 : Closed 10 ⟨0x100030000000000000000001e,0x21002100210002039c006100610061006103e0,0x10001000100210060,0x2100210021001f039f0020002000200040039e⟩ := certify 0x500503 (by decide +kernel)
theorem q10_98 : Closed 10 ⟨0x100030000000000000000001e,0x1000100010002039c006100610061006103e0,0x10001000100210060,0x2100210021001f001f0020002000200040039e⟩ := linkProof 0x975d q10_99 q10_122 (by decide +kernel)
theorem q10_78 : Closed 10 ⟨0x100030000000000000000001e,0x1000100010002001c006100610061006103e0,0x10001000100210060,0x100010001001f001f0020002000200040039e⟩ := linkProof 0x975c q10_79 q10_98 (by decide +kernel)
theorem q10_42 : Closed 10 ⟨0x100030000000000000000001e,0x10001000100000000006100610061006103e0,0x10001000100210060,0x100010001001f001f0000000000000000039e⟩ := linkProof 0x425c6015 q10_43 q10_78 (by decide +kernel)
set_option maxHeartbeats 15000000 in
theorem q10_125 : Closed 10 ⟨0x40000101810000000000000000001e,0x10021002100a0001e006100610061006103e0,0x2000200080000000010001000100010060,0x100010041001f01df0020002000200020039e⟩ := certify 0x294003b249141e0f0783d140899003c18009a300000247e060900cc0660004203890680382980000a14051a42140006431c8628000d421c86180016417c0a80280c00000b1e055933282882e8101000a43a075a048001e90619045e055a862886150007871d000f421c33282882e8101000a43a075a016001620122003042001b2048800000b872085a47080008431c8615000e871d00c06206000a0399470843644264416440640009436c0021426c0039416c95683058002002690900280b00000a9e05598418187c0c0606500000079934180080026986280004871d000c421c0780018a8041230e055a0021062c01e001401822069a0006872d2418231802e800001ab5478452b8192e085a213442140009431d08170717021601220d8069e980000e12051937180780018a8040c48e055a001b0000caa220049518065a41240007432c0126000f441b00600ac040a0035a42140005221b0d9a01e980000e1205190024002f233360001d2a065a0006221b86384765000f871d002f431c08700876078308734865476540640007436c0058426c006d416c95650073665b60889548953895289518958595759505 (by decide +kernel)
set_option maxHeartbeats 15000000 in
theorem q10_132 : Closed 10 ⟨0x2000200040000f00c10000000000000000001e,0x10001032103a0031e006100e100e100e103e0,0x2000a0030000010041004100410060,0xe100e1004f001f00df0020002000200020039e⟩ := certify 0x750075204000546030a18d7800004a00509089291440007984c412801861cc7000384ab05290240511e63797a26093210000989932591240009982c01920009001203000559b4c67813412ae1cc000054023117d08c0c599124000a982c0011441d32150024321d000f1e38f1800a800011063a013600014ae260000384041a0d80300824d1433c0a20a28702140b8a08920009984c0010331b0019321c197818784738472804000546000608662020036a34988948342834180840098603870287018708924e540c1a188e000090000719930400150e00225180002a3006190006338d287891040011218c0019994d00091255ab038a80003d066a0006994b00082200014a3498341530420022029a00c006620064039a93150005331d294521448104000d994d00091255ab038a80003d066a0006994b001c214c0049984c47380093d51a3b0150a8541308490002cd350ec00013049917962b3a2a720000007e07890006889b9438942894180010984c04000546000b181c02100000242a0619740612009c0c006040360759002100188181e3c7848606990006331b000e321c93f60d059c004848480007890006889b943894280c0048ca80000a0e059a314482040007324c81049415002b984c002f314c0049337b0099327c082801199218000305300219931801a400031caa4900020b3c6008190007331d85489418000180336800025604090005441d820491240018321d002a0127800c060e058a831547382134930401d4420060138708c0003819086a439800014f47860fcd6e23a0ad44980000f883240c6a000a993b43150015883b0136092402e61e000692056a34988548369f49f103c4264add9608090084ea006013870004d00019086a0007992b231821440011994b4138d8d2937781b1286300059400096a0007331d87280025441d08880119931800d200fca24848940200076a0006332b01b02f6a69a84e6a8000b000096a0007331d4728387592040017881d0228066c001a88a000327c6a081902360322942804829418831482141803242001c8048a8948ea6c96369c000000ee56071a0006994d85480482000ab1b0810d89187e00000d593c091a98486c0eda7000001c22068a0005884d0005585a2a700a2118001a423024096a0492030910905300056a0005334d023602330011884b0023994b0034324d000c60d5000244960529009c669346c3e004eb598c5c0879932483140009332b007f25fa151ee8c847380006206ac3600b6a3425000a992b8214001d324c00b4d83fc9078d2000007078086a0007441d0001062bc7020ee000000034086a0007881d0075331b00d8321c0480374a94780007056a043604339548a28630764f6c002a2a4e079a4398006308c66000035a000aa888011a0213008dc00003c2ec7b03a811959a3f62700b990009213c03470010449b0016339d2a600140ba878f0006390005339b0987005411acd8667e000000075a0006998b002f448d001e02448e600100056a384595480007448b123ba4001804045a3214021601220007218c38689204004d327c91040147987d0235317c01b46781ea000012056a000bdb021129686e121b86e1b9d0098a0d2c71c25c59601c059a9cd81ca8190042004238078a0006321c73487248000c63e41c24c000e5630360d94c098a0008324d0019314d0023449b98759575087748559304920491040031986d47084064 (by decide +kernel)
set_option maxHeartbeats 15000000 in
theorem q10_133 : Closed 10 ⟨0x2000200040000700c10000000000000000001e,0x10001032103b8031e0061006100e100e103e0,0x2000a0030000010001004100410060,0xe100e10047001f00df0060006000200020039e⟩ := certify 0x75007520720072601861cc7000384ab052900fc0063c806254001e92204086a0007982c4215000f432c012620400c760329000201a302290024007433918000341e065a924801d8007c1a33400072625c00085a3928324485489425000b442dce0619800080044a02460005992b0900780a80000b0a051a02960005294a4b2403f000620395a0fd096900038a595a41148d8668f0aa9cc30a6984384a0a090ca480005406c0018e09890007443d000c062a491c800463f0aad9086a0007993b0144b26c3a2880056211f800085a94340008443b0025983c002f992b0037442b0054982c0059432c005e221b0300053600667c608046036a921891340006983c31280430043603430433241523150006441d08d11a88bc81140004d0d210a80c0a6a0008221d000c185730f007000012066a0006221b0025431d19781878738006c003190c540c6eeb600019064a0346034395388418831801200213ca00300051800459000e688205e203198538931891240007982c000d432d012602120013991b007e2b8c0c0472000018076a954884180430043603430433941593150006441d2968000c185730f007000012066a0006991b0019431d003a981c003f227b08280119921800082820012a0003221d854885389418931803190eb1121bc0015003b8a6081a8538941893183132ae970fe217000394593310990a198548942502469418002a460cd80000001526069a0296000aa828011a08930229028d34a7800004ca1c560859061b0110025a0003998b000c438d061b0110025a95380004438c0018992b0021442b002f432c003b221b082801199218001b00540141e000211406190006221d854885389418913412f3066936e1020007700009a2b80a6a0008221b00018033680002560409003684644b583c2e42ae2ae0001c03ec0b6a0009221b0010441d002b431d286891040078987d0158217c7648763800c13e199886d02000000120088a4708739885488538008088520227036900c11a2ba194400930000120083a0007889b3708749885480e05981404904698a3142684d40c0a8a0940048676480750087602383556380700008958ac590899090050ad9e000792055a2418001b31ac3ff0c0168013065a0006114b042604230010217c4765001a437c02b0f558226801d0e928944408990007778b0027448d002c438d002a00e460b80009121c06790006779b089608930040449d0052439dd20018030050048a00c10cf4129ce86ed22c79c2922928380b8a47652223ac018ed1508005c83486927c0a9a0008773b06240009067ae4940529294829350007213d000a223c002406340c6d07e1f980099a7294006c5a800000668a078a294829350008213d0012778b0031889b3498000c333c45dce1f86c00024092c6098a0008779b854802a424007903200b1180c11b086900064800d002c0018918068a76481803100e4a400439000300a16fc5318f43a230d4920000900b5a0009213d487800b3d60014949b8658984d0a088a04370008778b001a448d73940024889b905e00ac8200fa3a3a3f0739839437540008779b0037449d0012540001e122400a58060a0430043603427494043273940006889b0271442eb0000000004824ec088a0007779b85480018449b85380097439c9204910400fa986d (by decide +kernel)
theorem q10_131 : Closed 10 ⟨0x2000200040000700c10000000000000000001e,0x10001032103a0031e0061006100e100e103e0,0x2000a0030000010001004100410060,0xe100e10047001f00df0020002000200020039e⟩ := linkProof 0x436c q10_132 q10_133 (by decide +kernel)
set_option maxHeartbeats 15000000 in
theorem q10_134 : Closed 10 ⟨0x2000200040000300c10000000000000000001e,0x10001032103bc031e00610061006100e103e0,0x2000a0030000010001000100410060,0xe100e10043001f00df0060006000600020039e⟩ := certify 0x3001ca8000a790058a08927800363c88003008a22a071993287800363c88003008a22a071992340007432d1e05b0050184048a823543240006432c95280019428c000c185730f0000e0012066a0006421d19681868175476487638762802893e00378aa0000058f0aa089a8528941893189218078c00d280014024050a94189318078c00d280014024050a94184212005d003c000e4f84070a0006441d853891340010431d85289124001b421d0008886e181261c8003e800528e4099a85389418931846a04cc003190246941846a04cc003190311196a1f6983219466202c08990007992b000c442b0013432c087700067066798675280000056840b4091a94189318000a227b71488628713800210575e18800000c4f0669762895280008881d000a05a00229971827547638241821349538000498000a8009118c4b01c1907e095947542718957587384328a80daaf6005e13005a13076949782718000618859f234404000005a360c90979006b5a034ba062898c4f08690006447b0010997d0006905a0e8eb49849608000024c090a943582144708000b227b0027773d00448803324d0419971827540006773b0001b0006cbb4a04004350e1225309690008993b0006787e00103558436d0000eeac090a94189134000a223b0054883b314800270000a5b008400ae6060a8548941800060a2606c003190296000bd9415484da70c800173908ce099908770477037704800808804807860559000a14c80222676ca51d067a0006993b4315863847650010337b0670076334240003447bfc00564ed2ac0067a8660799376534240008772d002c992b362a000918259c004154073a0006332d003b442b86280046771d00210575e18800000c4f06697628952848150009881d00067848000e53a8006f87f12e52090a85381204e4c000bc040a831576386c90560703690003883b2134000c439d002410060009231e058a95388415831582140009771d006c00698442420041c0070a0006881d002a441d00df431d0006324c003e41c14c0d836c60e509699418090058060a000790059a000b70002989cb88e01384e811ec095a0008994b000f324d00018c37f086a003f1fa042b08690003004038c00252045a0005992b000e324c09870487000861285e014890002789e8f1d0091a94840009448bc017525a78360000720007990006998b08772a232a1181881031a4000839032300088808011a0003993d048601851c00090c0519000bd000408ea9d8fa429337e13209990008994b0297032602320012993b473800067066798675280000056840b4091a94180009337b002c327c8638862871480003d8153fa284841806000001930969762895284815000b881d0c0358800072040a84157648954807800154aa1c746a050a0005884b0c0358800072040a841576483144954824910e0009654477431a9245ce9c0a4a0008884b0012324c00010858275c8001b0d928f0088a95484765841583148214000c771d007c00576a5e000017b8070a0006881d0038441d001e0d8550d800001229066901685bce582390360368d07e07450b699765841483140085e22f84ebe21fb0480000304da5650b692978126d798ba00004b1f90908690006997d0012437d01b8345e7c192002f178731108690005c017408c26f8560000086020091a048700028008011a0003448b000e998d00220050b0a00346800006990006998b00123b610003090d056903220006997d470883140029437c8214004b427c1e00768b12070707202a077a0006771d06000084028a0003881d0060441b011a431c0237421c91040262986d (by decide +kernel)
theorem q10_130 : Closed 10 ⟨0x2000200040000300c10000000000000000001e,0x10001032103a0031e00610061006100e103e0,0x2000a0030000010001000100410060,0xe100e10043001f00df0020002000200020039e⟩ := linkProof 0x426c q10_131 q10_134 (by decide +kernel)
set_option maxHeartbeats 15000000 in
theorem q10_135 : Closed 10 ⟨0x2000200040000100c10000000000000000001e,0x10001032103be031e006100610061006103e0,0x2000a0030000010001000100010060,0xe100e10041001f00df0060006000600060039e⟩ := certify 0x81fa9860c1833d0669 (by decide +kernel)
theorem q10_129 : Closed 10 ⟨0x2000200040000100c10000000000000000001e,0x10001032103a0031e006100610061006103e0,0x2000a0030000010001000100010060,0xe100e10041001f00df0020002000200020039e⟩ := linkProof 0x416c q10_130 q10_135 (by decide +kernel)
set_option maxHeartbeats 15000000 in
theorem q10_137 : Closed 10 ⟨0x2000200040000300810000000000000000001e,0x10001032100a0035e00610061006100e103e0,0x200080030000010001000100410060,0xa100a10043003f00df0020002000200020039e⟩ := certify 0x750056600501c00024c041900600c604008036a8138910400030055998008800c3a066a91380007881b4a4600480390056a06215438df007156e554000ece460a6a0008881d4a4600480390056a0433841583150007441d910400600c604008036a0004881b001e431d00600c640008036a4198897581044a4612000390056a0146000828e41b3a857156000004f6ec096a0008881db4726cfc78000000338c076a01860007441b01eda2000224055a0146002d136df9e000001946066a0006441b000d881b0027991b0030431c0061421c76987648763876287615086009860487038702870892000654300202a5400008068a21641848954818389538090601291401c036050a001216001a4008800042065a0006332d248895482520de1686f11d0001190f8005500a0a006406800c6003290002802801190001586100007ac0042996480006447b0002a02001290003112d0010772b006406800c600329002a0300d984284a4072060a0006772b000c442d0024432d002e448d003f438d00253b5245300040a0140699004600c002c603190004119bec019960016c044a0004779b18489548001216001a4440000042065a0006c6460008037906c324031280047a0004327c0137012700014c91b000028004590005119b0006c646000803790004779b041601c0d400014a0dc371b97358080a0007114b76480024449b002c448d0002d369d8000286049900bca40a002740e0703a689208590007119b0167b6f910330000000174e508790007779b95480018448b9538005d438c952800ac428c810400b5996d00501c00024c041900619400028704196c604446036a91384a4a8000050a055a0001d80023a0e179722f8001e590096a0008991d01ed80880224055a0004991b0014431d4a4a8000050a055a6c640446036a49150004991d0900ab078001400a056a01960006441b4a4a8000050a055a0004991b0018431c0034981c003a421c76487638762876150044996b0169986c07500566c08006640379002d136df9e000001946066a00600c640008036a0004441d00600ca00008036a0004991d00600c640008036a412500600ca00008036a0004991d000b221b002d136df9e000001946066a00600ca00008036a0004991d002d136df9e000001946066a92140007221b0015441b8104002d136df9e000001946066a4a4612000390056a0004441d01d49c126c22836000015b3c086a0007881d4a4612000390056a4125000828e41b3a857156000004f6ec096a0008881d000f221b002d136df9e000001946066a09184b67800003e0056a0005881d002d136df9e000001946066a82140007221b0016441b002d136df9e000001946066a01eda2000224055a0004441d002d136df9e000001946066a42140007221b002d136df9e000001946066a0006441b001d881b005d991b0096431c769876487638762576150860098604870387089200220e008252c6400068060a3488954802100216012242640212416400c00660a00e030a00024a003d80001a045a0005443d000b213d0013448d0008608400000d20360d9a479144095900253b5245302040201406990123000aaa02010a0003771d000c431c000747f0db17c810ba2e8000021d09890008779b03309000512287e3f00143e4080a0007219c9548002a448b9538004a438c820481040053996d0054497070e7a2310619c080066403794a4a8000050a055a00150049698360c00ab2066a85380007991d4a4a8000050a055a4a4a8001400a055a4915421482040007991d000d221b4a4a8000050a055a0900ab078050000a056a0005991d4a4a8000050a055a92140005221b0012441b4a4a8000050a055a0004991b0036431c003b981c76487638762576150046996ba9358030c31a057901c0f199804924a2057900600c640008036a85480002a4e0000c045a12c79940000a046a0004884d01eda2000224055a0004884b0010994b0017324d001e314d002a80a927a000c1a63006590006314c7698763576257615002889c2960c34500589436442644164830482048104000b996d040005460026a21874002424243e07790006984c436442644164000d996b47084064004e436c018d986c0191426c (by decide +kernel)
set_option maxHeartbeats 15000000 in
theorem q10_138 : Closed 10 ⟨0x2000200040000100810000000000000000001e,0x10001032100be035e006100610061006103e0,0x200080030000010001000100010060,0xa100a10041003f00df0060006000600060039e⟩ := certify 0x660c400008036a00600c600048036aa00a0109000e6a6080000a14051a0179a6f47d10c0e0005d643e086942140008431d000e6a6080000a14051a42140006431c95280018421c9518001d418c7698896876a5229241e0f0783d1408790020e840008e030900c0c66000420379000e6a6080000a14051a42140006431c9528000d421c95180014418c001c996b0043986c7648763876287618075008760477037702770177078207000706183298000254048a147813782748864827388638001819a3100004a4050a0012786a1400060c0559002700f042e36000120006790006991b3748000e321d14788648183298000254048a0c30200001c604590008880801190003991b00c69c5aec600000de9a07590008880801190003991b12603400030a045992150005441d0012431d001d421d0023447d003c437d0048427d07000706000140960143000c046a902d481a72000036360707990006998b37488648002c4480083e3e000050076a003c4b60140003b8058a8345043603420008438c9548953800064c00a00a036a004c227c162e2e002482070a12603400030a045912603400600a04590004221b000a431d0001300708a5001c040a0005998b0019448d001f438d0033447d0044437d1c8e402e9a2e2828284007591e04a120034004890004319cb414ba66783a0000003607790006998b04869548000e5280a600001a056a0005448d86384708001f437c8628006a427c861800b9417c956800c3986d (by decide +kernel)
theorem q10_136 : Closed 10 ⟨0x2000200040000100810000000000000000001e,0x10001032100a0035e006100610061006103e0,0x200080030000010001000100010060,0xa100a10041003f00df0020002000200020039e⟩ := linkProof 0x416c q10_137 q10_138 (by decide +kernel)
theorem q10_128 : Closed 10 ⟨0x2000200040000100810000000000000000001e,0x10001032100a0031e006100610061006103e0,0x200080030000010001000100010060,0xa100a10041001f00df0020002000200020039e⟩ := linkProof 0x665b q10_129 q10_136 (by decide +kernel)
set_option maxHeartbeats 15000000 in
theorem q10_139 : Closed 10 ⟨0x200040000100810000000000000000001e,0x210001012100a0031e006100610061006103e0,0x200080010000010001000100010060,0x2100a10041001f02df0020002000200020039e⟩ := certify 0x6004c00068035a001e2809000008120559001a382980000a14051a0179e8d321be80e0005d643e085942140008431d001a382980000a14051a42140006431c96280018421c96180020417c0002880801190002a403184c045a01ed92010224055a47080005437c9628000c427c006004c04028035a01ed92400224055a47080005437c260320060209496543644264416440640008436c0015426c0028416c856800a23682241e1e1e1e140789000393017c631812045a002b37009e70c1830048069a0cb15a1c4f1b80580000000e60760a5a47650009437c96280012427c501d0014803232000038075a3a2412568a7200000000075a47650007437c5a3c0011a87200000094075a40640007436c0018426c0033416c8565003c665b85987958609885488538852885188575 (by decide +kernel)
theorem q10_127 : Closed 10 ⟨0x200040000100810000000000000000001e,0x10001012100a0031e006100610061006103e0,0x200080010000010001000100010060,0x2100a10041001f00df0020002000200020039e⟩ := linkProof 0x995d q10_128 q10_139 (by decide +kernel)
set_option maxHeartbeats 15000000 in
theorem q10_140 : Closed 10 ⟨0x40000100810000000000000000001e,0x210021002100a0031e006100610061006103e0,0x200080000000010001000100010060,0x2100210041001f03df0020002000200020039e⟩ := certify 0xc00042035a (by decide +kernel)
theorem q10_126 : Closed 10 ⟨0x40000100810000000000000000001e,0x10001002100a0031e006100610061006103e0,0x200080000000010001000100010060,0x2100210041001f00df0020002000200020039e⟩ := linkProof 0x985d q10_127 q10_140 (by decide +kernel)
theorem q10_124 : Closed 10 ⟨0x100810000000000000000001e,0x1000100210000001e006100610061006103e0,0x200000000000010001000100010060,0x100010001001f009f0020002000200020039e⟩ := linkProof 0x985c6078 q10_125 q10_126 (by decide +kernel)
set_option maxHeartbeats 15000000 in
theorem q10_148 : Closed 10 ⟨0x2000200060000f00410000000000000000001e,0x10001000103a0039e006100e100e100e103e0,0xa0038000010041004100410060,0x610061006f001f005f0020002000200020039e⟩ := certify 0x1d2318c40449c0640e600100046a94180005984c0840084603470247049204820a20012982480021a0c02a4004190002aa0a010a08920004981c14381428000c994b0a8001398348160318600188048a0002aa0a010a0e8c324ac262703e3e00075939840007328d000c318d098608920014334d0100010202030980022900019a5e700ccf026438150003a8095991240009982c019732150126023300019a5e700ccf026438000543a8095992143125000a221b001e981c0980098603970387029702870197018708920982000a334d002e994b0049324d005c984c0064314d000801190651d8000254040904924a418c00068a056a1e2c1c1f7e0000005a9007090006984c41384128000f991b0012213e80000dbc0509019200090012030005591e2c1c1f7e0000005a9007090006982c04260423341532150011991b0018321d002f981c000668031ac6041900036880024984004e601e0000004a2e079a0006884b419841384125401087822143dd5806593415321482040008991d0003688002490158046b4f04e8838000ac2e086a0009129d303309000b9e067a0006994b000f984c341532140016991b00122007003244d805298304931592140008331d30184010026a9415931492140006331b0042981c0048321c007d314c097708771ec060f3c0000d52067a897847384728471847850006c236a6a3c00000240659001685bc239745e580000360368d07e00b5948559304920400b75e1fb07cd560009018c60859148828380048be17aef60001b00204ea08590007448d138893040009d61ec7f5a000063606591488048e10dd80000c2405590005448d000e338d0024328d5d026f820309701580000218090a04970397000840cc066003490004449b8c00312a000704590004339b048e10dd80000c24055902120006448d38689204001f328c91040054318c005c997d8a02010a0002997b006c987c0006c060002a037a478819781878298319840449479800c34086020a0003997b4785000a987c4738472816f300000112047a4788298618c40449479800c34406020a0003997b473816919ac00014048a0004337b47850011987c47250019327c471508280119921802030130021998180a0801199418471591840005881d82049124000d321d0005b8005e78bfa8b400313ca2ac095947289204813800460f3784000012524207590a2001290002884d8798413887288715000e441d002a798000006294058a4738287521349304831500248a12254e5700566c077a87380007443d0005b80014d93bb97a0020589a2e095942149204000a881d00013b002a1f1025de9c0003014bc12cecd20c29930483158214000d441d002e331d0a0801199418831482146c9cd83800001138068a0a08011901580c42019ecc600000ad26080a879802360233000a994b000e884b0015324d00248a12254e0057566c077a82140007324c000852220022038a0004881d000c66020046038a8415831482140007441d0034331b0081321c0005100053605ba000198664102409590008997b1429700618cc04590334569fd080338003f00005320c0a7a0008448b0002aa82010a49840004998b0a080119941832140216471501220007218c0168004fc27240033001303608590007997b386892040028327c910400ca987d00fd317c087008760783087348561233ba9c000000d8070a001b4a1800c30000005e060a0006449b9785087607820011879c4855930492049104001b986d47554064 (by decide +kernel)
set_option maxHeartbeats 15000000 in
theorem q10_150 : Closed 10 ⟨0x2000600060000700410000000000000000001e,0x10001000103b8039e0061006101e101e103e0,0x1a0038000010001004100410060,0x6100670067001f005f0060006000200020039e⟩ := certify 0x790079604970397006008006047036900088002010a0003449b0009439c0b807c070a28a289059901fc36005803c00961389cc10869475583040009439c0010879dc0830e0000c2047a0470047686480870087201a630000658002a050a52abce10030dc062060a18566d97660000430076070a021601220008448d0060dc9fd5df80025124931a080a0007228b0018438d001f218c0023447d0028437d08760782006677a00008035a0a09000f00d1249905590005889d5c3e3e860500002c2c12076a47880007889b45990070618005590004887b47558304001c437c004e879c92049104 (by decide +kernel)
set_option maxHeartbeats 15000000 in
theorem q10_152 : Closed 10 ⟨0x2000200062000700410080008000000000001e,0x410041001903b8039e0061006100e100f903e0,0x1800a0038000010001004100c10060,0x6100610067031f005f00e200e200200020039e⟩ := certify 0x30800c67032907200726009000b109174d800000ad48087a942542150009432c9124000e982c012620400c760329000201a3022900092000048a85e9500004c289a4099a9248009000b109174d800000ad48087a94250008442d0480780600300222050a0296008491b122500ba4067a0005992b000d442b0022982c0027432c002c221b0a080119049201c600c0014c053a0005221b479847884715000c431d197818780029f0004ac00459088801198318020309800229012002130a2001298428931847250005432d9124000a982c01260010991b0210012392140003221b0a0801190e90300a011e040a43150005991b08a001290a0801190002882b9328312592140009221b478847150016431d0032981c0038227b088801199318088801190c002800494604590004432d9418931807f68f8a2b0a73c29715a200018a413e0f760d6a94250246941808880119029676000963e25e5ee7bcac07590006992b000b442b001a432c0026221b0828011992180001800028021a460459421591240007221d91340c002800494604590a08011902960003442b0a08011994180720216b164380cc2aaca83dd05b0b2a060028092a01749e05490005332d000f442b0014992b000c66002046038a841583150006441d0027221b0036431d286891040065987d02707543271b000000033c5a08190186987428689104001b00e402a122418b74060a9418931891741246f670000197120659a872125505a2d000116c080a9874148008a5001c040a92040005228b0a08011992040ea1d8024002c14262d03007c0360a590008228d9488231898740001866020602012040a9318421492040008228b4785001b438d002b991b0032221b003d881b0012080e02136006081306594984987428689104015d3812001450a0f0b801b0080a92042388012c0069002406448000a156080a91340008883b31280a08011998740003221d941891744239b4e3012000313c4e085900036110024947984785038743150007991b47280010221b002d881b4715003a431db44fc27240000199303608590006997d00b45a62d77780000061706c08590007997b08802c058000a29c0599088801190002439c987492749174000c227b00a5987c (by decide +kernel)
set_option maxHeartbeats 15000000 in
theorem q10_153 : Closed 10 ⟨0x2000200060000700410080008000000000001e,0x410041001f03b8039e0061006100e100e103e0,0x1800a0038000010001004100410060,0x6100610067031f005f00e000e000a000a0039e⟩ := certify 0x78006a003190888011983182975020309800229000ab85651ba4098c83211fe6086096a91240009982c2148213801260011991b0a804d2300000402059a91250006221b082801198218302461f00440240606190005221d29758134121206078e006c502a1e07590001d1b2220e3ea8443500072b5c095991340009983c314831280430043603430433241523150006441d01920009040203000559425a3600ea2c005284a20759089291240008982c03260323431542150013221d0030991b08a001290009e0000a5c4470ce0f95bb98b0091a0008883b31983148312502283c0b3902448240013c66089a941593150009441d297508a00129001e3c01424008402330066a439800036110024900015c0c212c44e301d0b4f4085a08920008984c000d993b0016983c43154214001c991b0039221b0079431d009a981c01000102ba1e0002e436c484b10ba2d00a59000c6a060200038a82180005332ba2001336600c005b9e3a079a0006884b5642ccc08400b400c68e07798945834481440009334b4198412804802008801a401805290828011903b4001eb33544856300ad08089a0007882b000b442ba088011982180003332b08de5bc9400007b705690005889b0828011982188394819403820006339b914800082080013a243801ca4762ea89e35c76a5600aa78e0b59243583448144000b334b0946094324150014441d003d991d001f00b6c760c00d99aa065a019642150008221d2975049a630318000910056a00082200014a2498082801193c0052118281892c065a08920006982c000a994b24380002a8a2010992182435934491440007334b001a984c41280026194003d583c306290a08011902247d140d00da7e87a66b5c09090007884b42980a080119021c1b0fc7f85a2d07836978098a08920008984c000c992b4238000b38763bb941799000077be08e096a91240009332b0026982c4215002e221d0052991b0c00936340012384056a29150196297500dc6e2ca30701a0d6b27a08082a01260008991b0012441b0f006e418c000680059a912530184010026a941592140005441d00dc6e2ca30701a0d4f75808081a92140008441b0017221b00ee981c00f2431c09770877246045212240004c060a3e796985e3048900064992049104292028185042f57be010003105db0a4992040001f0f814c008a9582789e278ef0959292028185042f57be011880005db0a490008219d0012228d001d218d0203602002492868471891040006218c479847850030438d89780001be795863000004890024280d805aa01c05590137b2070d77d289427a029208590007432c090c00060001e5dc059a0005221d14881388001e200b92024018055932201a43600a83a406590005442b082801190003266c015380038054060a42180007992ba208011992180003442b0010332b0009d61ec7f5a000063606590006331d006a729654cc065f842a07499728065618008a9400000c4807490006442b32150010221d1488048e10dd80000c2405590005448d0040438d28689104005b218c0062997d3e3ead7da42020202065075900f0d0baab5c84e270000049085960007f95c64e0000342b07590006218c47850010983c0018997b00b6987c (by decide +kernel)
theorem q10_151 : Closed 10 ⟨0x2000200060000700410000000000000000001e,0x410041000103b8039e0061006100e100e103e0,0xa0038000010001004100410060,0x6100610067031f005f0060006000200020039e⟩ := linkProof 0x217c76487638 q10_152 q10_153 (by decide +kernel)
theorem q10_149 : Closed 10 ⟨0x2000200060000700410000000000000000001e,0x10001000103b8039e0061006100e100e103e0,0xa0038000010001004100410060,0x6100610067001f005f0060006000200020039e⟩ := linkProof 0x986d q10_150 q10_151 (by decide +kernel)
theorem q10_147 : Closed 10 ⟨0x2000200060000700410000000000000000001e,0x10001000103a0039e0061006100e100e103e0,0xa0038000010001004100410060,0x6100610067001f005f0020002000200020039e⟩ := linkProof 0x436c q10_148 q10_149 (by decide +kernel)
set_option maxHeartbeats 15000000 in
theorem q10_154 : Closed 10 ⟨0x2000200020000700410000000000000000001e,0x410041004103a0039e006100610061006103e0,0x20038000010001004100410060,0x6100610061039f005f0020002000200020039e⟩ := certify 0x600603 (by decide +kernel)
theorem q10_146 : Closed 10 ⟨0x2000200020000700410000000000000000001e,0x10001000103a0039e006100610061006103e0,0x20038000010001004100410060,0x6100610061001f005f0020002000200020039e⟩ := linkProof 0x976d q10_147 q10_154 (by decide +kernel)
set_option maxHeartbeats 15000000 in
theorem q10_157 : Closed 10 ⟨0x2000600060000300410000000000000000001e,0x10001000103bc039e00610061006101e103e0,0x1a0038000010001000100410060,0x6100630063001f005f0060006000600020039e⟩ := certify 0x82801199218000305300219931828c31b04041994180001800028002a4604590005441d9818971828c31b04041994180001800028002a4604590005441d9174000c871d9134001c431d91240023421d0130013608880119000629850002a78005290005432d9418931846a04cc003190246941846a04cc0031900124874800160a4050a0005992b000a442b0011432c08770060c060002a037a941893180006227b00273918b0300000212b069998740007887b08880119029600066360080c030a0004992b241823182174000c997b7148713886280041871d03000636241821349304000903f0001b63a897e30005cb96098a7648285543880a080119439800014007b70a906904690e72558740018dd1d42a0829981824880a08011900024007a70b818004690005994b0009884b0013874c001a993b001f883b43280a0801199418432591340005223b0034873c08300786048702870872001d0c004a7008860f0006590006998b08a001290002228b02b401e001ca8a54067a24880084192071090836067a0005884b07460743273524350011993b0a08011994359234913482140006223b8638002d873d3148060001400002a6cc052900aa362bafa85506579c078a0346034386387428732898182245c0e000163e1506190296090000098029e02a05090009f85615886de8006b84ddd0f809590008a82a010983150004439d000e879c0015992b001d882b246600594f8400009396070a7304831591340009432d0036872c003d441d0c0494406200042989280002202801190003992d94180a08011902960003442b0a08011994180012a2737e00008223fc070a105621d3400470004f18080a0006332d000e442b0013992b68b53c2a2a0865e4070a0005441d8628002d871d00d9431d040006469404b41f00976cbe252541fc070a849800010800395f8b0090488bb0080a0007994b84388428002d0c00c5b5626007fe060a8498003000d90e480136050a0005994b3855842572140011324c84150026874c014613920aa7e0c060309e4a087a8414831482144e005a3746001c12008e070a0018030112480b1905690005229d947893788414831408700876047707821801c87380028216c39c738d678c0a0a5a1f90001e2c1c7e075a0005329d987836007cba049a12120c0007690006887d947884141b62c42e8001680ba174620785c80a0a0010004c8e80204c8262060a0037c2ec22c82c12446c00a00a58c1110b694795000a439d0012429d8974001d447d0039997b047004769874841400ae60000c30c036050a00c85f8c5201e5e2f001346308690003d000722ac111bc1384e33000096949840009438d0012428d9874001a447d0001802a01200160044948740006997b0028887b0069437d007c427d000305a0022983288274006358002072040a0004992b2d26780804298428001801e2803a418c05290005442d82747314823402b401e2a0038a54067a43880084192240e20836067a0005883b07360733472543250011992b0021432d0009005120280246121906695a475060078a120006890005887b729872357bcdde0235a5056a0004442d00114001c040a1eeac210669492543240008992d00901803008e047a43240005992b475583140028432c82140059427c00e2441bc060062a037a47280a974807980002a4059a098704872bf593ea4f6b287583dc7b8f12750a490008998b0cc00a032818040a0004448b0001206203580004522871a4080a01623b11bb4186090240d342090a0007448d0010997b0029887d000900a8015240030752067a47987e1f6c48000e1090070a0005997b4725000f327c664c4246cb4000013f92080a0006441d863886284755004b871d015d431c027f421c9104 (by decide +kernel)
set_option maxHeartbeats 15000000 in
theorem q10_158 : Closed 10 ⟨0x2000200060000300410000000000000000001e,0x410041000103bc039e00610061006100e103e0,0xa0038000010001000100410060,0x6100610063031f005f0060006000600020039e⟩ := certify 0x2403400003002049a94189318921808920030380842520459932802a000414602c8000788ea22b31e0a5992340009432d0828011948b1091740000360ad48087a43240007992b0006c060002a037a0004442b0011432c0023428c8822010a019200090012030005590030003cc3c00a131b070659328832450008442b48007200a200305c22b4070a4788931891240009982c001a432d0320032602330323431542150006431d0026421d1878001a793686186032050a000220800139938800022200014949840004438d000a428d0828011992180888011993180a08011949840003431d91240287000a421d000f117b98740023987c012001260492187f8001ca9e055903820211045e1b022044430fb3c40a5991240009982c214821380320032602330323431542150006431d001a421d0130013600022080013a4388000258a09818c761630e0019e3000a4943988c8ca150c8863e535650075a0006993b4328000179025e9603d39b24000311dca0fa99a40c0992349134000c223b0020983c43150027431d000f1e00a124e0000598064a0146001ec2a00000a710057a0002a82a010a928338556449064074c03701b9bd02450c694984000a438d000f428d0986089200918141e3cf2a1406699428932804807aa28038c9000569432592340007432d92840001c8725120419018000ec6903d096939286ca2324830388c0007690005992d342804807aa28030e900056993240006442d3284d290528900045111e890086a482543240008992bae905b8ce00001d1a41c086a93240007442b002d432c0040428c005a441b0063431c0090421c09778a253b280c0000003c0d07990006997b00b9987d19681868764876387628 (by decide +kernel)
theorem q10_156 : Closed 10 ⟨0x2000200060000300410000000000000000001e,0x10001000103bc039e00610061006100e103e0,0xa0038000010001000100410060,0x6100610063001f005f0060006000600020039e⟩ := linkProof 0x986d q10_157 q10_158 (by decide +kernel)
set_option maxHeartbeats 15000000 in
theorem q10_159 : Closed 10 ⟨0x2000200020000300410000000000000000001e,0x410041004103bc039e006100610061006103e0,0x20038000010001000100410060,0x6100610061039f005f0060006000600020039e⟩ := certify 0x600603 (by decide +kernel)
theorem q10_155 : Closed 10 ⟨0x2000200020000300410000000000000000001e,0x10001000103bc039e006100610061006103e0,0x20038000010001000100410060,0x6100610061001f005f0060006000600020039e⟩ := linkProof 0x976d q10_156 q10_159 (by decide +kernel)
theorem q10_145 : Closed 10 ⟨0x2000200020000300410000000000000000001e,0x10001000103a0039e006100610061006103e0,0x20038000010001000100410060,0x6100610061001f005f0020002000200020039e⟩ := linkProof 0x426c q10_146 q10_155 (by decide +kernel)
set_option maxHeartbeats 15000000 in
theorem q10_160 : Closed 10 ⟨0x2000200020000100410000000000000000001e,0x10001000103be039e006100610061006103e0,0x20038000010001000100010060,0x6100610061001f005f0060006000600060039e⟩ := certify 0x6500652 (by decide +kernel)
theorem q10_144 : Closed 10 ⟨0x2000200020000100410000000000000000001e,0x10001000103a0039e006100610061006103e0,0x20038000010001000100010060,0x6100610061001f005f0020002000200020039e⟩ := linkProof 0x416c q10_145 q10_160 (by decide +kernel)
set_option maxHeartbeats 15000000 in
theorem q10_161 : Closed 10 ⟨0x200020000100410000000000000000001e,0x210001000101a0039e006100610061006103e0,0x20018000010001000100010060,0x2100610061001f025f0020002000200020039e⟩ := certify 0x9000966958 (by decide +kernel)
theorem q10_143 : Closed 10 ⟨0x200020000100410000000000000000001e,0x10001000101a0039e006100610061006103e0,0x20018000010001000100010060,0x2100610061001f005f0020002000200020039e⟩ := linkProof 0x995d q10_144 q10_161 (by decide +kernel)
set_option maxHeartbeats 15000000 in
theorem q10_162 : Closed 10 ⟨0x20000100410000000000000000001e,0x210021000100a0039e006100610061006103e0,0x20008000010001000100010060,0x2100210061001f035f0020002000200020039e⟩ := certify 0x950095609739605685875487538752875187565 (by decide +kernel)
theorem q10_142 : Closed 10 ⟨0x20000100410000000000000000001e,0x10001000100a0039e006100610061006103e0,0x20008000010001000100010060,0x2100210061001f005f0020002000200020039e⟩ := linkProof 0x985d q10_143 q10_162 (by decide +kernel)
set_option maxHeartbeats 15000000 in
theorem q10_163 : Closed 10 ⟨0x100410000000000000000001e,0x21002100210020039e006100610061006103e0,0x20000000010001000100010060,0x2100210021001f03df0020002000200020039e⟩ := certify 0xc00042035a (by decide +kernel)
theorem q10_141 : Closed 10 ⟨0x100010000000000000000001e,0x1000100010000039e006100610061006103e0,0x10001000100010060,0x2100210021001f001f0020002000200020039e⟩ := linkProof 0x975d06560562 q10_142 q10_163 (by decide +kernel)
theorem q10_123 : Closed 10 ⟨0x100010000000000000000001e,0x1000100010000001e006100610061006103e0,0x10001000100010060,0x100010001001f001f0020002000200020039e⟩ := linkProof 0x975c q10_124 q10_141 (by decide +kernel)
theorem q10_41 : Closed 10 ⟨0x100010000000000000000001e,0x10001000100000000006100610061006103e0,0x10001000100010060,0x100010001001f001f0000000000000000039e⟩ := linkProof 0x415c q10_42 q10_123 (by decide +kernel)
theorem q10_31 : Closed 10 ⟨0x100010000000000000000001e,0x6100610061006103e0,0x10001000100010060,0x100010001001f001f0000000000000000001e⟩ := linkProof 0x970d q10_32 q10_41 (by decide +kernel)
set_option maxHeartbeats 15000000 in
theorem q10_168 : Closed 10 ⟨0x20002000200020000100000000000000cc001e,0x100010003000303de002100230023002103e0,0x2000203c000010003000300010020,0x21002100210021001f00200020002000ec03de⟩ := certify 0xa2001290664087603290a2001290002326c00152a00012090002248060a0006774b000f764c4198418841354125000800c06640035920a001c0e0051962060a723801d5141b000489c002b679b0080a0007442d921400024c008000020c049a923800664000008c030a0004772d00024c008000020c049a92380006772b0014442b002d3c0001b1300ca37e060a00086060064c030a0004772d002d3c0001b1300ca37e060a0006772b0008295c558001b0e40013dbb3a8090a0008442d9214002d3c0001b1300ca37e060a00024c008000020c049a0005992d002d3c0001b1300ca37e060a0006992b00664000008c030a0004772d06120004800ce4a4050a93250006772b0023442b0044332d20a001c0e0051962060a72350008295c558001b0e40013dbb3a8090a0008442d921400024c008000020c049a923500664000008c030a0004772d002d3c0001b1300ca37e060a93240007772b0015442b0028332b0096762c000602c066400359726800027660a007033979682b5e920a864ad30009f8708c02230a890008996d9304736800024c220000025e040a7468462e761b7028000078b8070a97640007446d000f336d0022326d76840672186000440d2a00002e8a070a00660400026c030a000a000a010a0003992d42147204000b996d00121d6a8079209205592368018c600480280524050a987834180007776b001400a90002a0120529002820e00e28032997640005776b000c336d0048ba4e1780000000998d62080a741893140009336b92140029446d003e326c0a080119092a0004cc023d36050a0005324c02884800115200600001cd1a089a0007764c0012778b007f768c819881358125002a0004800142a4058a09834915431442140009991d006a0000062c030a9415931492140007441d48550135981d0a800004800142a4059a421491250a200129028001689002855c05290280016890a0055c05390005332b051e0004921d5aaa050a0005872d028001689002855c05290280016890a0055c05390005332b000c872cae7011029514040a0004669b94889478001e5a0001b46264e27e060a94880002400218000256040a0005884b000e874c0039864c9415931492140040441d0a0a0a0a092d2d2d941c071a92140007441b0052981c (by decide +kernel)
set_option maxHeartbeats 15000000 in
theorem q10_170 : Closed 10 ⟨0x20002000200020000100000000000001c4001e,0x100030003000303de002100210023003903e0,0x20002000203c000010001000300010020,0x21002100210021001f00220022002001e403de⟩ := certify 0x100301a0022900014000180050e6042900604460046c030a427807861804800103a4050a000179722f80023876000796420e090a0008442d07924806000003a8050a0005442b0016872d00c00260064c030a0e8c0007a40003bc050a84250006442d078000ac2c00002a055a02460006882b00c00260064c030a0004442b001a872c0039432c0040862c821010a4332828003ae8070a00140000cb64800c0336065942140007436d269400018022006000d2040a736800080822010a00270000a1b008450066060a42140007432d0626000d886b00171000f07902000b58060a0006226b02c496652bdf80015002bdce080a497849650009436d0028876c088801190492492300700032050a49888204237823682318000a883b000409500481243800350003ba1c090a83254214000a223b00024c0164060158040a846823188694049200830c0023a4050a831842140007226b49650012763c0576000a8001e51205898204279426940008889b0038879c0074869c91489138912508a0012908a0012927680073f0a7000bb482062408690006876d08a00129000c92b349c0000c065900a8ce13ff2ca834ce81574c0a590007446d000e226d08a0012900434c000239001248cd8081e02205590005446d000a226d000e886b08a001290002226b0026876c3c5a0000360015138c7e071a0002400218000256040a0005883b000d873c0042863c31983148312508a001290042109a4a510c7e0c833550095900036110024943880003c00030c0281a049a0005883b49750977000d873c496509670018863c093609334915431542140021991d04300436034304339415931592140007441d08a00129088222280309640443984388437800036110024900a01e5f062792497e680879076606720008764c43984388000361100249088222280309000c92b4e00d000c06599672f67e005462dc07590005226d078001448070732a050a0005886b0013876c07a4000485d07036050a00270000a1b00a000366060a0006884b000d874c0027864c43980003611002490882222803096204249824882478000305a00229f15c2a7d26980579076606720006762c24982488000305a0022900014004bc67301804590882222803090003669b92889278001e5a0001b7000143fe060a098609830008872c0016862c249808822228030908822228030a0022228222280309897497640006986d08822228030a97640004986c0011976c0297028702770267001a994b0038984c0047974c0050964c0055993b0084983c0095973c009e963c4315421400a4991b011b431d (by decide +kernel)
set_option maxHeartbeats 15000000 in
theorem q10_172 : Closed 10 ⟨0x20002000200020000100000002000000c4001e,0x10001000b000b03de00210021002b033903e0,0x2000203c000010001000300090020,0x23002300210021001f002200e6002000e403de⟩ := certify 0x8a00129c63218000256040a067208a001290002226b8972272b8429e10800300859067208a001290002226b000b986d00152a00012001202248060a0006773b001e763c3198318831483125013003133e0003000b0192070659913e6318c0dc4ec20004d74e090a0007223b8348020308300219285583450005443b41988378836893043c0032d0a252042406590003f03070800438556c85b3ea76090a0008664b9428000a01688042855c05290005224b0003a842870005a08b72800462d0090a0008668b8378002e0088400e030a0004773b8328505062000244440007c2070a0006223b8348943804980004870c09a4051a743429553cb401b008c4d97e060a8378120218000256040a0004773b000c993b285583450017443b41980140041300152a00012001202248060a74340007984d00152a00012001202248060a0006773b04672955285504360017993d014496361f9d4000d80341d4080a7404001344800259004022a617a3844fe1322420004de9fc0b0a0009774b000e884b0a2001290002884d8378693863442c09798804290080c006020e030a02760004c938000005e86d1a4c68022e090a0008772b000f762c0014773b832800646000008c030a006600000228030a0004774b781848557134000d223b295594350047443d00af763c00cb983d00cf441d014c5a0000228004c3d818660859937893684955932524388148931525227c1d43a8369082020021e69c0a0a293881984378436808a001290002099802290003223b0007993d0015443d83040a08011943280a080119432592140004223b8198437843684315000d993b00024c02000001da040a830493150007443b72ae0000490022004ac6070a48380001b9c7c83f91a30a981da2430001ca1c620c0a643800e00060208c039a0004773b9328545401b00904016c060a018c600480280524050a0005889b791871344214000f223b934834000016020a0003443b0029883b81489315006a0006708c030a98384855002d3c0001800300237a060a43980001886000090078040a0006a000800c030a0004994b00780028b8761b462e7007591c80bf6540010e103678000e95040a0a0008668b0010884b43780a08011907940004a40000ea050a248807940004a40000ea050a24980007693c150003aae83dc38002ca094a12a272007e62007000fc070a0006992b2478002d3c0001b000fc02fe060a0006774b0019994b0021884b0029764c002d773b43280f716a4fc000359ca064374cb4460a0a74354325723471349214000d223b005d993b0066883b81981f016a400bcc1da40639604200005a4e0f003e90070a0943293524350009773b021002120002223b086708360016993d0087443d0a8001396438638400b49c00170546045801d108080a486800b49c2e000546045801d108080a743873840009768c0013773b93280cc600005a00536c7cb4078a4955713442140009223b9315001b2400009061e01f48060a98350007443d48550030883d00ef763c000305a00229003f6a43000eef2406190767027600152a000120001104c8060a0006772b000f762c49154815431542140018991d2a9600003100006a2384078a9415931592140009441d0154981d (by decide +kernel)
set_option maxHeartbeats 15000000 in
theorem q10_173 : Closed 10 ⟨0x20002000200020000100000000000000c4001e,0x100010003000303de002300230023033903e0,0x2000203c000010001000300010020,0x23002300210021001f00220022002000fc03de⟩ := certify 0xa0a0a0a092d2d2d941c071a020301a0022900ca640005081c0709c3ea14090a723800243054009003e5b17e060a324820a001c0e0051962060a0005772d0008295c558001b0e40013dbb3a8090a0008442d73180019432d0023762c9214020301a00229018c60048000a524050a7985924800604400006a030a64187248a0a8940005ae050a0973492547250007992d000f772d061200048300e4a4050a429800664000008c030a0004772d0002446000000156040a0005992d74180014442d0080186000ce047a72483c0032d0a90209240659000708303f0004385516cfa6ca76090a0008664b743800664000008c030a0004334b74250017442d001e992b00c00260028c030a9248061200048300e4a4050a94250006442d002d3c0001b54268e37e060a02460007992b0016772b06426a00420000265496070a927800664000008c030a0004772d0002e080408e030a02760005992b30080020029a0296002d3c0001b13271237e060a0006992b000c772b0022442b008a762c008f432c00024c220000025e040a746873687684067200200660b03800002778060a0006226b840031b24d26900070b808597468018c60048000a524050a7968241898650008446d23187684067244083830050200005686070a1001b000780e04290004446d7318000d226b0023436d26004a100013910006292784076226840008778b0040768c8198814881388125006a00700008038a06080026020a3868914830100406020a00092a3cb12000069868060a39684214298404480026020a39780024bd960f8000fe66324be4ca3ce5000b590009779b392804480026020a7318719442140006229b48680019769c48950025439d0a001800616604290004228b09860031448d00022002010a00180009203060c005590005769c38783868421428944985000f998d12038e0300d6040a3865001a105000e162c0004c060a297e00128a0000723a2407592694798400033048015180038e4e060a7318769471944214000a229b396548950016439d0015d80a8001e5120579720426840007778b021002120002228b09670986002d448d00210048e8c0c0000c62060a00028002010a0003339d3878496868940017ae15404fa09f408720f761c288e608b773660e0a0002400024c3290004590005339d49784968172d09da8e3cc3600007a1200a59478472042684000a769c0020778b382800644000060a030a00028002010a0003339d731871844214000c228b49850040998d0076768c00c1438d00c7991d01c9981d (by decide +kernel)
theorem q10_171 : Closed 10 ⟨0x20002000200020000100000000000000c4001e,0x100010003000303de002100210023033903e0,0x2000203c000010001000300010020,0x23002300210021001f00220022002000e403de⟩ := linkProof 0x431d q10_172 q10_173 (by decide +kernel)
theorem q10_169 : Closed 10 ⟨0x20002000200020000100000000000000c4001e,0x100010003000303de002100210023003903e0,0x2000203c000010001000300010020,0x21002100210021001f00220022002000e403de⟩ := linkProof 0x981c q10_170 q10_171 (by decide +kernel)
theorem q10_167 : Closed 10 ⟨0x20002000200020000100000000000000c4001e,0x100010003000303de002100210023002103e0,0x2000203c000010001000300010020,0x21002100210021001f00200020002000e403de⟩ := linkProof 0x431c q10_168 q10_169 (by decide +kernel)
set_option maxHeartbeats 15000000 in
theorem q10_176 : Closed 10 ⟨0x200020002200200001000000000000004c001e,0x100010001008303de002100a300a303a103e0,0x203c000010003000300810020,0x230023006f0021001f002000200020006c03de⟩ := certify 0xaa24f042b85a438a0759485532880236023300664000008c030a0004982d42146204004301a0022900c00260028c030a923848248a005b18007bb0a2071a0006442d0492300000344824050a324802dc00000015c4206839953e089a43250008992d4e4e0c3c0d000041aca8071a0006442d0018332d0492a804cc023d36050a423800183054003804e32e66060a43250007332d000f992b0038662b004301a002290008800a010a923806004804800ce4a4050a8314495593250008332d0230032302360003992b0013662b0018442b00702c0918c6045900c00260028c030a92356c4866003718006fc8c6071a0006442d0320023343240003992b0012662b60a0644003590320023393240003662b0008442b0022332b007b982c005c98031880046980c066400359004c4a100013910006290005336d2968286880c0664003590003336b80c066400359004c4a100013910006290005336d268438759204000d986d0020326c0026667b719871887135712500014a5006e00016040a00664000008c030a71988438842800664000008c030a0004994d00664000008c030a972838558425712592140009324c0018984d30800016020a94150004984c0025441d0006385401b300001160060a47959878024215c58b6912388e22691809594738472867849875000b887d0005c0c066400359687400022002010a4868dfb380db361c63c0cf0812040a590007668b483800022002010a6418618493140006338b92140017328c0870087202efa2e01899615673c1f814a2dc0b79368431849214000b328c486508670011667b97850032887b6a02006c030a476800059c1be0db361c63c0cf0812040a590a2e2ef01899615673c1f814a2dc0b8936740009668b0013667b4738a606002c030a6418617493140006337b078698280783812592140027327c00152a5401b00e800dec063a4915023203224314421463046204000d991d0001863000001090040a9415931492140008441d4855008c981d4755 (by decide +kernel)
set_option maxHeartbeats 15000000 in
theorem q10_177 : Closed 10 ⟨0x2000200022002000010000000000000044001e,0x100010001008303de0021002100a303b903e0,0x203c000010001000300810020,0x23002300670021001f002200220020006403de⟩ := certify 0x980e8033631805596318000139b141401248066a4288697568756204b400ae60523c601a07796418004301a002293a003e00902a2a13664807596975296880a1541c05392968a801541c05490004443b078050048756a4aa050a0005983d296880a1541c05392968a801541c05490004443b000a983c001d992b0026662b002b442b0033982c003e432c004c4a1000139100062926740006667b7198718871487138712508880119000180002800494604590005432d6418631892140a0801196204001f0000030000c92c070659940406a640400359011400001caf4381b1b23c0008590007994b385506a640400359c002b000328004590004994b6438000a884b088801190002334b001d874c088801190002662d0246002b992b641801c85a2d0a18000007110b80082a69186204088801190266066087460339088801190002436c0007662b000c992b0017442b020301a00229819892040a0801190002662b81386418475581256174000e872d005a432c021002120a080119641800152a5401b0001d0dec062a0006442b000b432c021002120a080119641847150004432c61740009972d6204001b991d0085981d000c243c086800118fc2062a72884328020309800229485532884728712561340008332d69186818421462040c002800494604590001ac024a0004591e00dbf0004f3500065996280006986c2c0979880429319831883725471561740008772d5a76c7002475184c076a61340006332d4268ca003000328004590004662d0025992b64180074a0000344680660004266204219060b0a001e007802400fc545ec063a0006332d1cb0000349002400042cc2902c860a0a31250009772d7198395592680a0801190002662d69180a08011902660003992b0029442b0a0801196418000340600c0070fe040a729801446c4b1f9d4000068037d4080a83040013281002590040217a2a63844fe0001324de2429fc0b0a0009883b000e773b718871484955712593156134001e332d69180a0801194868e70070a71200040eec2408690006986d060092b00680270c06590a080119360092a223c0154a06590005446d7188000a336d02030830021932320038b02c40116874075943150007336d000c996b0a0801190002446b0023986c00c0011c027a0003772d0009121800025d9038a4063a74240007332d003e992b0067442b006c662b00c5982c04400a7403290c00280049460459019200090010c800055902660006992b1922a5064604000021631eb8090a84288328691828220109020308300219038600c90001e298055989680007c8004b000010992406590006996d9315000f436d0014986c00c0011c027a0003772d001d992b0029662b2d2079880429007c00004e3308212288e53208590007662b691884154955931561340011432d004a982c004f441d000180002800494604590a08011902660003442b92040a0801196418921401ca8690c080055949553298482847286918c63218004816040a06920a0801190002446b249c66007e0000e817fc070a96740a0801190002446b000b876d01683c1e000d825bd50396fc083a0007332d001f992b002a442b0030662b00018000280049460459471592040a080119641847159214da244200180000ee43f6070a000513120003a6048e002fe8170c098a0008882d4328cc183612240000f24bea072a8125931561340009332d691837559715001f442b0026662b61740030872d00152a5401b0001d0dec062a491548154715431542146204000c991d48aeae00c10000eca9f4070a9415931592140009441d0088981d01b8431d (by decide +kernel)
theorem q10_175 : Closed 10 ⟨0x2000200022002000010000000000000044001e,0x100010001008303de0021002100a303a103e0,0x203c000010001000300810020,0x23002300670021001f002000200020006403de⟩ := linkProof 0x431c q10_176 q10_177 (by decide +kernel)
set_option maxHeartbeats 15000000 in
theorem q10_178 : Closed 10 ⟨0x2000200020002000010000000000000044001e,0x300030003000303de00210021002303a103e0,0x203c000010001000300010020,0x23002300230021001f00200020002003e403de⟩ := certify 0xa0a0a0a092d2d2d941c071a00152a5401b003603a6c061a63043198318831783148312504400a740329028002862c09798804290003982d7428732869186818000106348c00299e040a00a00600687c030a41980005436d9268000648090010c8000559018630090010c80005590005992b000c662d0620029669182822010900430830021900434030021941780004436d0009976c000d992b0012662b002f982c040305100259485532882d20798804290003982d69186818004ac066066000a145b06a81a40b43c10b594188691849559315000d982c417841256134001e432d005c972c0061441d006f431d00152a5401b1b0003a6c061a640441984188417841354125000c431c (by decide +kernel)
theorem q10_174 : Closed 10 ⟨0x2000200020002000010000000000000044001e,0x100010001000303de00210021002303a103e0,0x203c000010001000300010020,0x23002300230021001f002000200020006403de⟩ := linkProof 0x971d q10_175 q10_178 (by decide +kernel)
theorem q10_166 : Closed 10 ⟨0x2000200020002000010000000000000044001e,0x100010001000303de002100210023002103e0,0x203c000010001000300010020,0x21002100210021001f002000200020006403de⟩ := linkProof 0x971c q10_167 q10_174 (by decide +kernel)
set_option maxHeartbeats 15000000 in
theorem q10_182 : Closed 10 ⟨0x20002000200020000100000000000201c0001e,0x100070007000703de002100210021003d03e0,0x20002000203c000010001000100050020,0x21002100210021001f0022002201e201e003de⟩ := certify 0xb098002290249802807aa0509004309800229000c92b34013800c06596e5ce00056623e9e07590005446d8325000d436d0012876c5a7200003c00001194a8070a81240007872c0021862c219821482138000618c90012030005590a0801194288427842689138423542150008432c9204012002130a20012900088c48c794055932480005992b3288327864289148000744a228ad09f00000344245d40929096709260923000b442d0007b15003170000c6000a58eb8a090a4968003c63d43540000ae2fa00017d45085e0b0a74287294000b769c092708880119000f43a644c39000f5200859743506720008763c3248000d992b91480001940000631018040a0926841809230008442d831881240033872c004f432d0002405018005018040a42980a0801190004a4a0369204190004664b0008992b4288427800080822010a4298961e00008446322400a8070a83240007992b84188124000f872c4235913842150026432c007b862c008d991d000b098002290249802807aa0509000c92b00693800c06590001a4e03080045942780005436d004309800229004341800229427893250005436d000a986c0018976c023003230888011906a6404003590368094412e0b4243b83921785dba01ea1620d0a000a774b0437014496361f9d4000de8001d4080a74040008443b83786938001b4e000362b378ad7e060a0006773b4298003caa7004c0173c065974340436043306720009993d0030763c0034983d186900b30865052902008a00a81e2e6c0c540759796802aa962c662a05090004669b9348001e00b401b008cc89fe060a0006443b93780c0a000a800147b6050a0005773b001e763c428893250026983c04300436034304339425932591240007982c0069972c0089962c214821380090991b0a080119428842784268421592040a20012900153060003804f70666060a0006332b92889278642831489215c000244938f3043969284955319842884278032003225a7200003c00001194a8070a93150083217e08e0005430a0aef5187b465e0b9a0009443d81340013873c0367495503260323001b992d0026442d00011c852a2951550c6a01d13026005330dc0c0a42380a08011902498a0007aa05090004664b42350009332b3198428842784215001a992b027012090016a003c311d2d8089a431539559215000a442b0a20012943784368e04d3e2ef045047411a000245890d4f40c0a0011ce384e4b580b9054d173006044d48d0366020e0a0b51ee4fc000359ca0646586ec460a0a0008993b0015883b742872340022763c0327001e5a0001b000ed1c7e060a0006332b314889189215000ae8be05816834700018377a38099a32984955319800d8ba0c060900000218710a080a032689180323000a992d84180018442d08c019942a38a8e8084a0441312144e7753c0d0a4238009388301ee1ee9add644dc73d539d880b0a8324000a332b319884184215001a992b96120000490042586b6c079a4315395592150009442b81240076872c00d7862c0a080119061009660963036702670005864c491543154215000c991d000202109621080e049a9415931592150008441d0320032602330323431542150006991b0100431d (by decide +kernel)
set_option maxHeartbeats 15000000 in
theorem q10_183 : Closed 10 ⟨0x20002000200020000100000000000200c0001e,0x100010007000703de002100210021033d03e0,0x2000203c000010001000100050020,0x23002300210021001f0022002200e200e003de⟩ := certify 0xb0980022900b45a540007800000d60114080a71240008762c21982188214821380031a40238c0045908a001290016e21c4de2a80300000002fa2a68580b0a0009882b64286328791871240011762c814881389215192900120300055930148002424e2a360759326832489428814805300003524b1a30050a006a0006078c030a48550005438c001200183270000ca30006590001a4023980045979850005769c048703870560ab900013211e06590005768c0016882b0024442d81980030992b0a20012958434c4191bb03f80001520cb8b850600c0a0009882b692881980a2001290024618c48a3bc0c00001261923b49420b0a0009882b7918000e992d64288148000206600e0001d8040a8198002912e0e1c61650065906720006992d7418000f442d001e2800012000ad8954060a32880888011900063443025e04090004663b0008882b32488148048c98034000e3b0050a60409c00252a2a0038e4070a0006882b7418000e442d81980024992b73187124005a762c0092432d00010031bc404a40045992789268342881484955923592150a080119427842684235162042c0020f170f0659194a8002848705590004768c4955000c992d0013442d82040a08011942784268423542150006992b0c8e00044001802c059a92150006442b002a0004800142a4058a9288000c3c1c0150000c0b54060a0018069001b00005236c060a0006889b262400248a003c2e3c36075936940007669b0017882b81487918495592359215061200048300e4a4050a4298819842350a080119002542ee00010e8fa0006006400600000b5936940967000b664b0001fab84e000439fc0000030b96090a0008882b79184955001b992d74180026442d07940004801d842a050a42882a00b8445a24849c0759631873240007882b81987418423542150013992b0c8e00044001802c059a92150006442b7124006a762c8138009f432c08880119076671240267741873180672c210e3c0140c06593768088801190002776d3968386874180888011906760003446b0a08011947640003776bc210e3c0140c06593768088801190002776d36840a0801190002776b7418481571840011986d0029436c0033991d0184981d000c1af12d001b2b06390a80013964384235632402370002b8ae8280028cc67a01f4be64090a29552855000a443b0019324000eac010645c060a72340007223b791878187134001e763c319831884215040300b002198278826831480b00082800028e0005190001a4403980045979180005769c000b4c0002390672b43448680c00075971340006763c4855000c332b001a442d319892040a20012964280001e843683570648aee0002dc3e8e9492d20c1a9325000b442d6234032700153090009003f88b7e060a3148823857400025344c3748a343a915e8f712680c5900032083180604590004779b6918648c2091c00500014da2080a0006997b74180019442d31980024992b000640700876032a6454009806d220e6060a098339550007992d006ca200062600a441cc070a0006992b314838550017442b01500c542583e0000358296e080a00082800541162440016c7c73b30090a0008992d6428314800646000026c030a31980002426000001198040a0005992d7418000d442d00147804870164aa050a00092230012000009b42060a73240007442d3198000f992b48550034332b781871240089762c00af982d880a0109067201e98000a9180559880a01090002776b0008986ca0ae80014ba2055906724e12ac00850000d491a8072a006c3e780786e00003284b14080a9315842800a861740c69a0c31000a142cf22fdbc0b0a8325000a442b0c3390054c525ed5800111c5d5100a4a62448325000a442d0021432d79189215002b986c71240033426d0042441d001b00b4021966c000ea031947680a0801190002776d4368426879180a08011906760003996b0010446b0a0801197418c7a000e603190003446b0008776b02498a0007aa0509423ca85a005c4600075947680a0801190002776d79189215000c446b0a0801197418c7a000e603190003446b0008776b7124001d326d0a080119e062080c037a742506720005764c4915481543154215000d991d0021360000f8000004b8069a9415931592150009441d0058981d0177431d (by decide +kernel)
theorem q10_181 : Closed 10 ⟨0x20002000200020000100000000000200c0001e,0x100010007000703de002100210021003d03e0,0x2000203c000010001000100050020,0x21002100210021001f0022002200e200e003de⟩ := linkProof 0x981c q10_182 q10_183 (by decide +kernel)
set_option maxHeartbeats 15000000 in
theorem q10_184 : Closed 10 ⟨0x20002000200020000100000000000000c0001e,0x100010003000303de002300230023003d03e0,0x2000203c000010001000100010020,0x21002100210021001f00220022002200fc03de⟩ := certify 0x120012600664000008c030a741873187218000101b402190a60300050d2045900020e80048e030a0004992b000a772b000101b402190a60300050d2045900020e80048e030a43250005992b6318000c772b0011432d082801190888011973186235018c01848060f524050a492543240007992d019800001e0781e000e5b502080a0007442d00020e80048e030a43240005992b001d772b00018802000001d2040a0005442b0028432c004c426c08280119721879857684718406720007768c81988148813881280067f20162c586de06697418731872180672088801197a52400b921806592768082801190002776d29682868f374800d913006592768082801190002776d912826847184000c986d0019436d741873180003288319000459082801190002324c008066c403190003776d0646741800022002010a0003446b0a080119009e0024f6166060545a075998650007446d913891287418481571840010986d0026436c0047426c0052991d00b6981d08280119c0019c00400c0429002e0080048e030a00adbe00001d8861484a21ca080a43250008432d8218000f872c02100216423507861804800103a4050a0165364100134a6001e6a9f6080a0007442d07924806000003a8050a0005442b0015872d002e0080048e030a432482180006872c0022432c0039862c03c606188c340569002008c008660359726830001a76182424240096070a0006886b000d876c02a90000a7ac0509002008c08066035973680038a5280003641ce2ac0060063429080b0a83184965000b436d82180013876c0019426d082801198218067287940762869481940008879c0038869c914891389128007a981c (by decide +kernel)
theorem q10_180 : Closed 10 ⟨0x20002000200020000100000000000000c0001e,0x100010003000303de002100210021003d03e0,0x2000203c000010001000100010020,0x21002100210021001f00220022002200e003de⟩ := linkProof 0x421d q10_181 q10_184 (by decide +kernel)
set_option maxHeartbeats 15000000 in
theorem q10_185 : Closed 10 ⟨0x2000200020002000010000000000000040001e,0x100010001000303de00210021002103bd03e0,0x203c000010001000100010020,0x23002300230021001f002200220022006003de⟩ := certify 0x8280119621800430130021967180003053002196318020301300219681828c31b0404196418000328002a4604590004441d6184000b981d61340012431d61740019971d61240020421d (by decide +kernel)
theorem q10_179 : Closed 10 ⟨0x2000200020002000010000000000000040001e,0x100010001000303de002100210021003d03e0,0x203c000010001000100010020,0x21002100210021001f002200220022006003de⟩ := linkProof 0x971c q10_180 q10_185 (by decide +kernel)
theorem q10_165 : Closed 10 ⟨0x2000200020002000010000000000000040001e,0x100010001000303de002100210021002103e0,0x203c000010001000100010020,0x21002100210021001f002000200020006003de⟩ := linkProof 0x421c q10_166 q10_179 (by decide +kernel)
set_option maxHeartbeats 15000000 in
theorem q10_186 : Closed 10 ⟨0x2000200020002000010000000000000000001e,0x100010001000103de00210021002103e103e0,0x3c000010001000100010020,0x23002300230023001f002000200020002003de⟩ := certify 0x806186bab0519 (by decide +kernel)
theorem q10_164 : Closed 10 ⟨0x10000000000000000001e,0x10001000100010000002100210021002103e0,0x10001000100010020,0x1000100010001001f000000000000000003de⟩ := linkProof 0x961c50985088507850685045503550255015 q10_165 q10_186 (by decide +kernel)
theorem q10_30 : Closed 10 ⟨0x10000000000000000001e,0x2100210021002103e0,0x10001000100010020,0x1000100010001001f0000000000000000001e⟩ := linkProof 0x960d q10_31 q10_164 (by decide +kernel)
set_option maxHeartbeats 15000000 in
theorem q10_187 : Closed 10 ⟨0x1e,0x10001000100010001000100010001000103e0,0x10001000100010000,0x10001000100010001000000000000000003fe⟩ := certify 0x2010a (by decide +kernel)
theorem q10_29 : Closed 10 ⟨0x1e,0x100010001000103e0,0x10001000100010000,0x100010001000100010000000000000000001e⟩ := linkProof 0x950d q10_30 q10_187 (by decide +kernel)
theorem q10_5 : Closed 10 ⟨0x1e,0x10001000100010000,0x10001000100010000,0x1e⟩ := linkProof 0x950c q10_6 q10_29 (by decide +kernel)
set_option maxHeartbeats 15000000 in
theorem q10_188 : Closed 10 ⟨0xe,0x10001000103f0,0x1000100010000,0x100010001000100010001000000000000000e⟩ := certify 0x1 (by decide +kernel)
theorem q10_4 : Closed 10 ⟨0xe,0x1000100010000,0x1000100010000,0xe⟩ := linkProof 0x940c q10_5 q10_188 (by decide +kernel)
set_option maxHeartbeats 15000000 in
theorem q10_189 : Closed 10 ⟨0x6,0x1000103f8,0x100010000,0x1000100010001000100010001000000000006⟩ := certify 0x1 (by decide +kernel)
theorem q10_3 : Closed 10 ⟨0x6,0x100010000,0x100010000,0x6⟩ := linkProof 0x930c q10_4 q10_189 (by decide +kernel)
set_option maxHeartbeats 15000000 in
theorem q10_190 : Closed 10 ⟨0x2,0x103fc,0x10000,0x1000100010001000100010001000100000002⟩ := certify 0x1 (by decide +kernel)
theorem q10_2 : Closed 10 ⟨0x2,0x10000,0x10000,0x2⟩ := linkProof 0x920c q10_3 q10_190 (by decide +kernel)
set_option maxHeartbeats 15000000 in
theorem q10_191 : Closed 10 ⟨0x0,0x3fe,0x0,0x1000100010001000100010001000100010000⟩ := certify 0x1 (by decide +kernel)
theorem n10 : Closed 10 blank := linkProof 0x910c q10_2 q10_191 (by decide +kernel)

theorem completed : ∀ m, 1 ≤ m → m ≤ 10 → Excluded m := by
  intro m h k
  have a : Closed m blank := by
    interval_cases m
    · exact n1
    · exact n2
    · exact n3
    · exact n4
    · exact n5
    · exact n6
    · exact n7
    · exact n8
    · exact n9
    · exact n10
  exact fun G r hr c hdeg => a (by omega) G r hr c hdeg (fits_blank G)

end SmallCyclic

theorem OMA.solution : OMA.R_opg_caccetta_haggkvist_conjecture_R1_H2_R2_H1_R2_H1_R2_H1_R1.H1 := by
  intro I _ _ _ M x b h₁ h₂ h₃ pos one free _
  exact (free (SmallCyclic.wrap
    OMA.R_opg_caccetta_haggkvist_conjecture_R1_H2_R2.inverse_nonnegative_submatrix
    SmallCyclic.completed M b h₁ h₂ h₃ x pos one)).elim
