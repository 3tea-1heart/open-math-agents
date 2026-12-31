import OMAReductions.R_opg_caccetta_haggkvist_conjecture_R1_H2_R2_H1_R1_H2_R1

/-!
# Directed triangles for sign matrices of order at most 9

Source: https://www.openproblemgarden.org/op/caccetta_haggkvist_conjecture
Credit: L. Caccetta and R. Häggkvist for the conjecture. The proof uses
the upstream reduction's inverse_nonnegative_submatrix theorem.

If a counterexample exists, choose one of minimum order for the weaker
condition that some positive vector is sent to a strictly positive vector.
Maximize its arcs. The principal submatrix theorem, by minimality, now
gives both the row and column inequalities in Core. A large outdegree
can be put at vertex zero. This argument can reduce the order and does
not preserve parity, so we check every order from one through 9.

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
    (ori : ∀ i j, 0 < M i j → M j i ≤ 0) (unit : IsUnit M)
    (pos : ∀ i j, 0 ≤ M⁻¹ i j) :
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
  obtain ⟨J, fj, nj, R, le, a⟩ := critical p good (of_inverse M mat unit pos).1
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

theorem completed : ∀ m, 1 ≤ m → m ≤ 9 → Excluded m := by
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
  exact fun G r hr c hdeg => a (by omega) G r hr c hdeg (fits_blank G)

end SmallCyclic

theorem OMA.solution : OMA.R_opg_caccetta_haggkvist_conjecture_R1_H2_R2_H1_R1_H2_R1.H1 := by
  intro I _ _ _ M n _ hpar h₁ h₂ h₃ u w _
  have b : Fintype.card I ≤ 9 := by omega
  exact SmallCyclic.wrap OMA.R_opg_caccetta_haggkvist_conjecture_R1_H2_R2.inverse_nonnegative_submatrix
    SmallCyclic.completed M b h₁ h₂ h₃ u w
