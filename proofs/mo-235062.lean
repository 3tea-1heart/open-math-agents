import OMAStatements.S_mo_235062
import Mathlib

namespace TripleWork

open OMA.S_mo_235062

variable {G : Type} [Group G]

def Covered (x t : G) (Y : Finset G) (N : ℤ) : Prop :=
  x ≠ 1 ∧ Y.Nonempty ∧ 0 ≤ N ∧
  ∀ y ∈ Y, ∀ z ∈ ({x, x⁻¹} : Set G),
    ∃ e : ℤ, 0 ≤ e ∧ e ≤ N ∧ ∃ w ∈ Y, z * y = t ^ e * w

def Slip (t : G) (D F : Finset G) (N : ℤ) : Prop :=
  D.Nonempty ∧ F.Nonempty ∧ 0 ≤ N ∧
  ∀ d ∈ D, ∀ f ∈ F, ∃ d' ∈ D, d' ≠ d ∧ ∃ f' ∈ F,
    ∃ e : ℤ, 0 ≤ e ∧ e ≤ N ∧ d * f = d' * f' * t ^ (-e)

def Bad (R S : Finset G) : Prop :=
  R.Nonempty ∧ S.Nonempty ∧
  ∀ r ∈ R, ∀ s ∈ S, ∃ g : G, g ≠ 1 ∧ g * r ∈ R ∧ g * s ∈ S

structure Frame (G : Type) where
  gen : Bool → G
  pins : Finset G
  unitLen : ℤ

abbrev Node (G : Type) := Bool × Set G

variable (A : Frame G)

def line (u : Bool) (r : G) : Node G :=
  (u, {s | ∃ i : ℤ, s = A.gen u ^ i * r})

def Runs (u : Bool) (p q : G) (n : ℤ) : Prop :=
  p ∈ A.pins ∧ q ∈ A.pins ∧ n ≠ 0 ∧ q = A.gen u ^ n * p

def HasRun (u : Bool) (c : Node G) (n : ℤ) : Prop :=
  ∃ p q : G, Runs A u p q n ∧ line A u p = c

def SingleDirection (u : Bool) (p : G) : Prop :=
  (∀ q n, Runs A u p q n → 0 < n) ∨ (∀ q n, Runs A u p q n → n < 0)

def Stroke (a b : Node G) (r : G) : Prop :=
  ∃ u : Bool, a = line A u r ∧ b = line A (!u) r

structure Route (G : Type) where
  len : ℕ
  node : ℕ → Node G
  edge : ℕ → G

def Links (P : Route G) (a b : Node G) : Prop :=
  P.node 0 = a ∧ P.node P.len = b ∧
  ∀ i < P.len, Stroke A (P.node i) (P.node (i+1)) (P.edge i)

def Straight (P : Route G) : Prop :=
  ∀ i : ℕ, i+1 < P.len → P.edge i ≠ P.edge (i+1)

def SimplePath (P : Route G) : Prop :=
  ∀ i j : ℕ, i < j → j ≤ P.len → P.node i ≠ P.node j

def ShortTo (a b : Node G) (n : ℕ) : Prop :=
  ∃ P : Route G, Links A P a b ∧ P.len ≤ n

def InCopy (g r : G) : Prop := ∃ p ∈ A.pins, r = p * g

def CycleLaw : Prop :=
  ∀ P : Route G, ∀ a, Links A P a a → 0 < P.len → Straight P →
    ∃ g : G, ∃ i j : ℕ, i + 10000 ≤ j ∧ j ≤ P.len ∧
      (∀ k : ℕ, i ≤ k → k < j → InCopy A g (P.edge k)) ∧
      ∃ Q : Route G, Links A Q (P.node i) (P.node j) ∧ Q.len ≤ 40 ∧
        ∀ k < Q.len, InCopy A g (Q.edge k)

def CompositeRun (c : Node G) (l : List ℤ) : Prop :=
  l ≠ [] ∧ l.length ≤ 8 ∧
  (∀ n ∈ l, HasRun A false c n) ∧
  ((∀ n ∈ l, 0 < n) ∨ (∀ n ∈ l, n < 0))

structure Laws : Prop where
  injective : ∀ u, Function.Injective (fun n : ℤ => A.gen u ^ n)
  separated : ∀ i j : ℤ, A.gen false ^ i = A.gen true ^ j → i = 0 ∧ j = 0
  positive : 0 < A.unitLen
  connected : ∀ u v r s, ∃ P, Links A P (line A u r) (line A v s)
  joined : ∀ u v, ∀ r ∈ A.pins, ∀ s ∈ A.pins,
    ∃ P, Links A P (line A u r) (line A v s) ∧ ∀ i < P.len, P.edge i ∈ A.pins
  unique : ∀ u p q r s n, Runs A u p q n → Runs A u r s n → p = r ∧ q = s
  size : ∀ u p q n, Runs A u p q n →
    A.unitLen ≤ |n| ∧ |n| < 4 * A.unitLen ∧ (u = true → 100 * |n| < 101 * A.unitLen)
  column : ∀ p ∈ A.pins, ∃ q n, Runs A true p q n ∧
    ∀ r m, Runs A true p r m → r = q
  row : ∀ p ∈ A.pins, (∃ q n, Runs A false p q n) ∧
    (SingleDirection A false p ↔ ∃ q n, Runs A true p q n ∧ n < 0)
  addition : ∀ u c d f i j, HasRun A u c i → HasRun A u d j →
    HasRun A u f (i+j) → u = false ∧ c = d ∧ d = f
  independent : ∀ c d l m, c ≠ d → CompositeRun A c l → CompositeRun A d m →
    l.sum ≠ m.sum ∧ ∀ f, ¬ HasRun A false f (l.sum - m.sum)
  longArc : CycleLaw A

structure Region (G : Type) where
  nodes : Finset (Node G)
  edges : Finset G

def Inside (H : Region G) (P : Route G) : Prop :=
  (∀ i ≤ P.len, P.node i ∈ H.nodes) ∧ ∀ i < P.len, P.edge i ∈ H.edges

def FullCopy (H : Region G) (g : G) : Prop :=
  ∀ r, InCopy A g r → r ∈ H.edges

def ClosedRegion (H : Region G) : Prop :=
  (∀ a ∈ H.nodes, ∃ u r, a = line A u r) ∧
  (∀ r ∈ H.edges, ∀ u, line A u r ∈ H.nodes) ∧
  (∀ a ∈ H.nodes, ∀ b ∈ H.nodes, ∃ P, Links A P a b ∧ Inside H P) ∧
  ∀ g : G, ∀ P a b, Links A P a b → SimplePath P → P.len = 100 →
    Inside H P → (∀ i < P.len, InCopy A g (P.edge i)) → FullCopy A H g

def Holds (u : Bool) (S : Finset G) (H : Region G) : Prop :=
  ClosedRegion A H ∧ ∀ s ∈ S, line A u s ∈ H.nodes

def HasLeaf (H : Region G) : Prop :=
  ∃ a ∈ H.nodes, ∃ r ∈ H.edges, a = line A a.1 r ∧
    ∀ s ∈ H.edges, a = line A a.1 s → s = r

def Good (u : Bool) (S : Finset G) (g : G) (Z : Set (Node G)) : Prop :=
  ∀ c ∈ Z, (∃ s ∈ S, c = line A u s) ∧
    ∀ s ∈ S, c ≠ line A u s → ∃ P, Links A P c (line A u s) ∧
      Straight P ∧ 2 ≤ P.len ∧ InCopy A g (P.edge 0) ∧ InCopy A g (P.edge 1) ∧
      ∀ n : ℕ, ShortTo A c (P.node (P.len - 1)) n → P.len ≤ n + 1

def Shiftable (S : Finset G) (g : G) (Z : Set (Node G)) : Prop :=
  ∃ k : ℤ, ∀ s ∈ S, line A true s ∈ Z → InCopy A g (A.gen true ^ (-k) * s)

def MinimalPair (u : Bool) (R S : Finset G) (H K : Region G) : Prop :=
  Bad R S ∧ Holds A u R H ∧ Holds A u S K ∧
    ∀ v D F J M, Bad D F → Holds A v D J → Holds A v F M →
      H.edges.card + K.edges.card ≤ J.edges.card + M.edges.card

def Peripheral (H : Region G) (g : G) (p : Node G) : Prop :=
  FullCopy A H g ∧ (∃ r, InCopy A g r ∧ p = line A p.1 r) ∧
    ∀ r ∈ H.edges, ¬ InCopy A g r → ∀ u, (∃ s, InCopy A g s ∧
      line A u s = line A u r) → ShortTo A p (line A u r) 4

structure Board (I : Type) where
  node : Bool → I → ℕ
  loc : Bool → I → ℤ

abbrev Point := Bool × ℕ

def Board.atEnd {I : Type} (M : Board I) (u : Bool) (p : I) : Point :=
  (u, M.node u p)

def Board.delta {I : Type} (M : Board I) (u : Bool) (p q : I) : ℤ :=
  M.loc u q - M.loc u p

structure ProperBoard {I : Type} (M : Board I) : Prop where
  slot : ∀ u p q, M.node u p = M.node u q → M.loc u p = M.loc u q → p = q
  parallel : ∀ p q, M.node false p = M.node false q → M.node true p = M.node true q → p = q

inductive Near {I : Type} (M : Board I) : Point → Point → ℕ → Prop where
  | same (a : Point) : Near M a a 0
  | edge (p : I) (u : Bool) : Near M (M.atEnd u p) (M.atEnd (!u) p) 1
  | join {a b c : Point} {n m : ℕ} : Near M a b n → Near M b c m → Near M a c (n+m)

def Circuit {I : Type} (M : Board I) (n : ℕ) (u : ℕ → Bool) (e : ℕ → I) :=
  0 < n ∧ M.atEnd (u 0) (e 0) = M.atEnd (!(u (n-1))) (e (n-1)) ∧
    ∀ i, i+1 < n → e i ≠ e (i+1) ∧
      M.atEnd (!(u i)) (e i) = M.atEnd (u (i+1)) (e (i+1))

def Along {I : Type} (M : Board I) (u : Bool) (p q : I) (n : ℤ) : Prop :=
  M.node u p = M.node u q ∧ p ≠ q ∧ M.delta u p q = n

def OnRow {I : Type} (M : Board I) (u : Bool) (k : ℕ) (n : ℤ) : Prop :=
  ∃ p q, Along M u p q n ∧ M.node u p = k

def Batch {I : Type} (M : Board I) (k : ℕ) (l : List ℤ) :=
  l ≠ [] ∧ l.length ≤ 8 ∧ (∀ n ∈ l, OnRow M false k n) ∧
    ((∀ n ∈ l, 0 < n) ∨ (∀ n ∈ l, n < 0))

structure Pattern {I : Type} (M : Board I) (L : ℤ) : Prop extends ProperBoard M where
  positive : 0 < L
  girth : ∀ n u e, Circuit M n u e → 20000 < n
  connected : ∀ P : I → Prop, ∀ p, P p →
    (∀ u x y, M.node u x = M.node u y → P x → P y) → ∀ q, P q
  unique : ∀ u p q r s n, Along M u p q n → Along M u r s n → p = r ∧ q = s
  size : ∀ u p q n, Along M u p q n →
    L ≤ |n| ∧ |n| < 4 * L ∧ (u = true → 100 * |n| < 101 * L)
  column : ∀ p, ∃ q n, Along M true p q n ∧ ∀ r m, Along M true p r m → r = q
  row : ∀ p, (∃ q n, Along M false p q n) ∧
    (((∀ q n, Along M false p q n → 0 < n) ∨ (∀ q n, Along M false p q n → n < 0)) ↔
      ∃ q n, Along M true p q n ∧ n < 0)
  addition : ∀ u c d f i j, OnRow M u c i → OnRow M u d j →
    OnRow M u f (i+j) → u = false ∧ c = d ∧ d = f
  independent : ∀ c d l m, c ≠ d → Batch M c l → Batch M d m →
    l.sum ≠ m.sum ∧ ∀ f, ¬ OnRow M false f (l.sum - m.sum)

structure Chart {I E : Type} (M : Board I) (T : Board E) (F : I → E) : Prop where
  nodes : ∀ u p q, T.node u (F p) = T.node u (F q) ↔ M.node u p = M.node u q
  delta : ∀ u p q, M.node u p = M.node u q → T.delta u (F p) (F q) = M.delta u p q

structure Developed {I E : Type} (M : Board I) (T : Board E) (o : E)
    : Prop extends ProperBoard T where
  total : ∀ u e i, ∃ f, T.node u e = T.node u f ∧ T.delta u e f = i
  filled : ∀ p e, ∃ F, Chart M T F ∧ F p = e
  rooted : ∀ n u e, Circuit T n u e → e 0 = o →
    ∃ i j, i+10000 ≤ j ∧ j ≤ n ∧ ∃ F, Chart M T F ∧ ∃ z : ℕ → I,
      (∀ k, i ≤ k → k < j → F (z k) = e k) ∧
      ∃ m ≤ 40, Near M (M.atEnd (u i) (z i)) (M.atEnd (!(u (j-1))) (z (j-1))) m

structure Shifts (E G : Type) where
  gen : Bool → G
  act : G → E → E

structure Acts {E : Type} (T : Board E) (B : Shifts E G) : Prop where
  one : ∀ e, B.act 1 e = e
  mul : ∀ x y e, B.act (x*y) e = B.act x (B.act y e)
  faithful : ∀ x y, (∀ e, B.act x e = B.act y e) → x = y
  step : ∀ u n e, T.node u e = T.node u (B.act (B.gen u ^ (n : ℤ)) e) ∧
    T.delta u e (B.act (B.gen u ^ (n : ℤ)) e) = n
  generate : ∀ P : G → Prop, P 1 →
    (∀ u (n : ℤ) x, P x → P (B.gen u ^ n * x)) → ∀ y, P y

structure Placed {I : Type} (M : Board I) (L : ℤ) (A : Frame G) (f : I → G) : Prop where
  pins : ∀ p, p ∈ A.pins ↔ ∃ x, f x = p
  unit : A.unitLen = L
  inj : Function.Injective f
  same : ∀ u p q, line A u (f p) = line A u (f q) ↔ M.node u p = M.node u q
  runs : ∀ u p q n, Runs A u (f p) (f q) n ↔ Along M u p q n

structure Basics (A : Frame G) : Prop where
  injective : ∀ u, Function.Injective (fun n : ℤ => A.gen u ^ n)
  separated : ∀ i j : ℤ, A.gen false ^ i = A.gen true ^ j → i = 0 ∧ j = 0
  connected : ∀ u v r s, ∃ P, Links A P (line A u r) (line A v s)
  joined : ∀ u v, ∀ r ∈ A.pins, ∀ s ∈ A.pins,
    ∃ P, Links A P (line A u r) (line A v s) ∧ ∀ i < P.len, P.edge i ∈ A.pins
  longArc : CycleLaw A

abbrev Address := Bool → ℕ × ℤ

def addressBoard (S : Set Address) : Board S :=
  ⟨fun u e => (e.val u).1,fun u e => (e.val u).2⟩

def origin : Address := fun _ => (0,0)

def Fits {I E : Type} (M : Board I) (T : Board E) (u : Bool) (p : I) (x : E) : Prop :=
  ∃ q y, p ≠ q ∧ M.node u p = M.node u q ∧ T.node u x = T.node u y ∧
    M.delta u p q = T.delta u x y

def Saturated {I E : Type} (M : Board I) (T : Board E) : Prop :=
  ∀ p x, Fits M T false p x → Fits M T true p x → ∃ F, Chart M T F ∧ F p = x

def Rooted {I E : Type} (M : Board I) (T : Board E) (o : E) : Prop :=
  ∀ n u e, Circuit T n u e → e 0 = o →
    ∃ i j, i+10000 ≤ j ∧ j ≤ n ∧ ∃ F, Chart M T F ∧ ∃ z : ℕ → I,
      (∀ k, i ≤ k → k < j → F (z k) = e k) ∧
      ∃ m ≤ 40, Near M (M.atEnd (u i) (z i)) (M.atEnd (!(u (j-1))) (z (j-1))) m

structure Layer {I : Type} (M : Board I) (S : Set Address) : Prop where
  root : origin ∈ S
  spare : ∃ v : ℕ → ℕ, Function.Injective v ∧ ∀ x ∈ S, ∀ u i, (x u).1 ≠ v i
  proper : ProperBoard (addressBoard S)
  saturated : Saturated M (addressBoard S)
  rooted : Rooted M (addressBoard S) ⟨origin,root⟩

def Grows {I : Type} (M : Board I) (S J : Set Address) : Prop :=
  S ⊆ J ∧ ∀ x : J, x.val ∈ S →
    (∀ u i, ∃ y, (addressBoard J).node u x = (addressBoard J).node u y ∧
      (addressBoard J).delta u x y = i) ∧
    ∀ p, ∃ F, Chart M (addressBoard J) F ∧ F p = x

def Paired {I E : Type} (M : Board I) (T : Board E) (x y : E) :=
  ∃ F, Chart M T F ∧ ∃ p q, F p = x ∧ F q = y

def Surface {E : Type} (T : Board E) (K : Point → Prop) (x : E) :=
  ∀ u, ¬ K (T.atEnd u x)

inductive Spoke {I E : Type} (M : Board I) (T : Board E) (K : Point → Prop)
    (F : I → E) (a : Point) : Point → ℕ → (I → Prop) → Prop where
  | here {test : I → Prop} : Spoke M T K F a a 0 test
  | step {p : I} {u : Bool} {n : ℕ} {test : I → Prop} (ok : test p) (safe : Surface T K (F p))
      (rest : Spoke M T K F a (M.atEnd (!u) p) n (fun q => q ≠ p)) :
      Spoke M T K F a (M.atEnd u p) (n+1) test

structure Room {I E : Type} (M : Board I) (T : Board E) (K : Point → Prop) (F : I → E)
    : Prop extends Chart M T F where
  exclusive : ∀ u p y, K (T.atEnd u (F p)) → T.node u (F p) = T.node u y → ∃ q, F q = y
  center : ∃ a, ∀ u p, ¬ K (T.atEnd u (F p)) →
    ∃ n ≤ 2, Spoke M T K F a (M.atEnd u p) n (fun _ => True)

structure Patch {I : Type} (M : Board I) (S J : Set Address) (K : Point → Prop) : Prop where
  grows : Grows M S J
  spare : ∃ v : ℕ → ℕ, Function.Injective v ∧ ∀ x ∈ J, ∀ u i, (x u).1 ≠ v i
  proper : ProperBoard (addressBoard J)
  old : ∀ x : J, x.val ∈ S → Surface (addressBoard J) K x
  slot : ∀ x : J, x.val ∉ S → Surface (addressBoard J) K x → ∃ u,
    ∀ y : J, (addressBoard J).node u x = (addressBoard J).node u y →
      (Surface (addressBoard J) K y → x = y ∧ y.val ∉ S) ∧ (x ≠ y → Paired M (addressBoard J) x y)
  internal : ∀ x : J, ¬ Surface (addressBoard J) K x →
    ∃ F, Room M (addressBoard J) K F ∧ ∃ p, F p = x

namespace Model

abbrev Color := Bool × Bool
abbrev Word := {l : List Color // l.length ≤ 20000}

def Push (c : Color) (x y : Word) : Prop :=
  y.val = c :: x.val ∧ x.val.head? ≠ some c

def Link (c : Color) (x y : Word) := Push c x y ∨ Push c y x

theorem link_unique {c : Color} {x y z : Word} (h : Link c x y) (g : Link c x z) : y = z := by
  rcases h with ⟨a,b⟩ | ⟨a,b⟩ <;> rcases g with ⟨d,e⟩ | ⟨d,e⟩
  · exact Subtype.ext (a.trans d.symm)
  · exact (b (by rw [d]; rfl)).elim
  · exact (e (by rw [a]; rfl)).elim
  · exact Subtype.ext (List.cons.inj (a.symm.trans d)).2

noncomputable def spin (c : Color) (x : Word) : Word := by
  classical
  exact if h : ∃ y, Link c x y then h.choose else x

theorem spin_eq {c : Color} {x y : Word} (h : Link c x y) : spin c x = y := by
  have g : ∃ y, Link c x y := ⟨y,h⟩
  unfold spin
  rw [dif_pos g]
  exact link_unique g.choose_spec h

theorem spin_twice (c : Color) (x : Word) : spin c (spin c x) = x := by
  by_cases h : ∃ y, Link c x y
  · obtain ⟨y,g⟩ := h
    rw [spin_eq g]
    exact spin_eq (Or.symm g)
  · have e : spin c x = x := by unfold spin; rw [dif_neg h]
    rw [e,e]

theorem spin_grow (c : Color) (x : Word) (h : x.val.length < 20000) (g : x.val.head? ≠ some c) :
    (spin c x).val = c :: x.val := by
  let y : Word := ⟨c :: x.val, by simp only [List.length_cons]; omega⟩
  rw [spin_eq (show Link c x y from Or.inl ⟨rfl,g⟩)]

abbrev State := Equiv.Perm Word × Bool

noncomputable def move (c : Color) (x : State) : State :=
  (x.1.trans (⟨spin c, spin c, spin_twice c, spin_twice c⟩ : Equiv.Perm Word), !x.2)

def start : State := (Equiv.refl _, false)

def Reach (x : State) : Prop :=
  ∀ P : State → Prop, P start → (∀ c y, P y → P (move c y)) → P x

abbrev Row := {x : State // Reach x}

def root : Row := ⟨start, fun _ h _ => h⟩

noncomputable def turn (c : Color) (x : Row) : Row :=
  ⟨move c x.val, fun P h g => g c _ (x.property P h g)⟩

def bit (x : Row) := x.val.2
def read (x : Row) (w : Word) := x.val.1 w

theorem turn_turn (c : Color) (x : Row) : turn c (turn c x) = x := by
  apply Subtype.ext
  apply Prod.ext
  · apply Equiv.ext
    intro w
    exact spin_twice c (read x w)
  · change (!(!x.val.2)) = x.val.2
    simp

theorem from_root (P : Row → Prop) (h : P root) (g : ∀ c y, P y → P (turn c y)) (x : Row) :
    P x := by
  obtain ⟨t,ht⟩ := x.property (fun z => ∃ t : Reach z, P ⟨z,t⟩) ⟨root.property,h⟩
    (by
      rintro c y ⟨hy,hpy⟩
      exact ⟨(turn c ⟨y,hy⟩).property,g c ⟨y,hy⟩ hpy⟩)
  exact ht

theorem from_any (P : Row → Prop) (x : Row) (h : P x) (g : ∀ c y, P y → P (turn c y)) :
    ∀ z, P z := by
  apply from_root P _ g
  by_contra a
  apply from_root (fun y => ¬ P y) a _ x h
  intro c y hy ht
  have f := g c _ ht
  rw [turn_turn] at f
  exact hy f

theorem row_finite : Finite Row := by
  have : Finite Word := (List.finite_length_le Color 20000).to_subtype
  let _ := Fintype.ofFinite Word
  infer_instance

abbrev Pin := Row × Color

structure Numbering where
  code : Pin → ℕ
  inj : Function.Injective code
  bound : ℕ
  le : ∀ p, code p ≤ bound

theorem numbering : Nonempty Numbering := by
  have := row_finite
  obtain ⟨f,h⟩ := Countable.exists_injective_nat Pin
  obtain ⟨m,hm⟩ := Finite.bddAbove_range f
  exact ⟨f,h,m,fun p => hm ⟨p,rfl⟩⟩

noncomputable def mate (p : Pin) : Pin := (turn p.2 p.1,p.2)

theorem mate_ne (p : Pin) : p ≠ mate p := by
  intro h
  have g := congrArg (fun z : Pin => bit z.1) h
  change bit p.1 = !bit p.1 at g
  cases e : bit p.1 <;> simp [e] at g

noncomputable def owner (p : Pin) : Pin := if bit p.1 then mate p else p

theorem owner_mate (p : Pin) : owner p = owner (mate p) := by
  have a : mate (mate p) = p := Prod.ext (turn_turn _ _) rfl
  have b : bit (mate p).1 = !bit p.1 := rfl
  unfold owner
  rw [a,b]
  cases bit p.1 <;> rfl

theorem owner_eq {p q : Pin} (h : owner p = owner q) : p = q ∨ q = mate p := by
  have a : ∀ x, mate (mate x) = x := fun _ => Prod.ext (turn_turn _ _) rfl
  unfold owner at h
  split at h <;> split at h
  · left
    simpa only [a] using congrArg mate h
  · exact Or.inr h.symm
  · right
    rw [h,a]
  · exact Or.inl h

def place (u b : Bool) (c : Color) : ℤ :=
  if u then (if c.1 = b then 1 else 0)
  else if c.1 = b then (if c.2 then 3 else 0) else (if c.2 then 2 else 1)

def slot (u : Bool) (p : Pin) := place u (bit p.1) p.2

variable (N : Numbering)

noncomputable def node (u : Bool) (p : Pin) :=
  if u then N.code (owner p) else N.code (p.1,(false,false))

theorem node_le (u : Bool) (p : Pin) : node N u p ≤ N.bound := by
  cases u <;> exact N.le _

theorem same_row {p q : Pin} : node N false p = node N false q ↔ p.1 = q.1 :=
  ⟨fun h => (Prod.mk.inj (show (p.1,(false,false)) = (q.1,(false,false)) from N.inj h)).1,fun h => by simp [node,h]⟩

theorem same_col {p q : Pin} (h : node N true p = node N true q) :
    p = q ∨ q = mate p := owner_eq (N.inj h)

theorem col_mate (p : Pin) : node N true p = node N true (mate p) :=
  congrArg N.code (owner_mate p)

theorem parallel {p q : Pin} (h : node N false p = node N false q)
    (g : node N true p = node N true q) : p = q := by
  rcases same_col N g with a | rfl
  · exact a
  · exact Prod.ext ((same_row N).mp h) rfl

theorem mate_slot (p : Pin) : slot true (mate p) = 1 - slot true p := by
  change place true (!bit p.1) p.2 = 1 - place true (bit p.1) p.2
  exact (by decide : ∀ b c, place true (!b) c = 1 - place true b c) _ _

theorem slot_inj (u : Bool) (p q : Pin) (h : node N u p = node N u q)
    (g : slot u p = slot u q) : p = q := by
  cases u
  · have hr := (same_row N).mp h
    apply Prod.ext hr
    unfold slot at g
    rw [hr] at g
    exact (by decide : ∀ b c d, place false b c = place false b d → c = d) _ _ _ g
  · rcases same_col N h with a | rfl
    · exact a
    · rw [mate_slot] at g
      omega

theorem connected (P : Pin → Prop) (p : Pin) (hp : P p)
    (step : ∀ u x y, node N u x = node N u y → P x → P y) (q : Pin) : P q := by
  have h : ∀ x : Row, ∀ c, P (x,c) := by
    apply from_any (fun x => ∀ c, P (x,c)) p.1
    · exact fun c => step false p _ rfl hp
    · intro c x hx d
      exact step false (mate (x,c)) _ rfl (step true (x,c) _ (col_mate N _) (hx c))
  exact h q.1 q.2

def track (w : Word) (p : Pin) := (read p.1 w).val

theorem track_mate {w : Word} {p : Pin} (h : (track w p).length < 20000)
    (g : (track w p).head? ≠ some p.2) :
    track w (mate p) = p.2 :: track w p :=
  spin_grow p.2 (read p.1 w) h g

def Good (w : Word) (b : Bool) (i : ℕ) (u : Bool) (p : Pin) : Prop :=
  (track w p).length ≤ i+1 ∧ (b = true → 0 < (track w p).length) ∧
    ((track w p).head? = some p.2 ↔ u = true) ∧ (u = false → (track w p).length ≤ i)

theorem next_good {w : Word} {b : Bool} {i : ℕ} {u : Bool} {p q : Pin}
    (e : Good w b i u p) (hi : i+1 < 20000) (ne : p ≠ q)
    (h : node N (!u) p = node N (!u) q) : Good w b (i+1) (!u) q := by
  rcases e with ⟨he,hb,hu,hl⟩
  cases u
  · rcases same_col N h with a | rfl
    · exact (ne a).elim
    have grow := track_mate (w := w) (p := p) (by omega) (by
      intro t
      exact Bool.false_ne_true (hu.mp t))
    unfold Good
    rw [grow,List.length_cons]
    exact ⟨by omega,fun _ => by omega,iff_of_true rfl rfl,by simp⟩
  · have hr := (same_row N).mp h
    have eq : track w q = track w p := by unfold track; rw [hr]
    unfold Good
    rw [eq]
    refine ⟨by omega,hb,?_,fun _ => he⟩
    rw [hu.mpr rfl]
    exact iff_of_false (fun t => ne (Prod.ext hr (Option.some.inj t))) Bool.false_ne_true

theorem start_good (u : Bool) (p : Pin) :
    ∃ w, track w p = (if u then [p.2] else []) ∧ Good w u 0 u p := by
  let z : Word := ⟨if u then [p.2] else [], by cases u <;> simp⟩
  let w := p.1.val.1.symm z
  have h : track w p = (if u then [p.2] else []) :=
    congrArg Subtype.val (p.1.val.1.apply_symm_apply z)
  refine ⟨w,h,?_⟩
  unfold Good
  rw [h]
  cases u <;> simp

theorem finish_bad {w : Word} {u : Bool} {p q : Pin} {i : ℕ}
    (a : track w p = (if u then [p.2] else [])) (b : Good w u i (!u) q)
    (h : node N u p = node N u q) (hi : i+1 ≤ 20000) : False := by
  rcases b with ⟨he,hb,hu,hl⟩
  cases u
  · have hr := (same_row N).mp h
    have g := hu.mpr rfl
    have eq : track w q = track w p := by unfold track; rw [hr]
    simp [eq,a] at g
  · have hn : (track w q).head? ≠ some q.2 := fun t => Bool.false_ne_true (hu.mp t)
    rcases same_col N h.symm with e | e
    · subst p
      exact hn (by rw [a]; rfl)
    have grow : track w p = q.2 :: track w q := by
      rw [e]
      exact track_mate (by have := hl rfl; omega) hn
    have g := congrArg List.length (a.symm.trans grow)
    simp only [if_true,List.length_cons,List.length_nil] at g
    have := hb rfl
    omega

theorem girth {M : Board Pin} (nodes : M.node = node N)
    (n : ℕ) (u : ℕ → Bool) (e : ℕ → Pin) (hc : Circuit M n u e) : 20000 < n := by
  by_contra hn
  rcases hc with ⟨pos,close,step⟩
  obtain ⟨w,a,b⟩ := start_good (u 0) (e 0)
  have good : ∀ i, i < n → Good w (u 0) i (u i) (e i) := by
    intro i hi
    induction i with
    | zero => exact b
    | succ i ih =>
      obtain ⟨ne,g⟩ := step i hi
      have t : (!u i) = u (i+1) := congrArg Prod.fst g
      have s : M.node (!u i) (e i) = M.node (u (i+1)) (e (i+1)) := congrArg Prod.snd g
      rw [nodes,← t] at s
      rw [← t]
      exact next_good N (ih (by omega)) (by omega) ne s
  have t : u 0 = !(u (n-1)) := congrArg Prod.fst close
  have s : M.node (u 0) (e 0) = M.node (!(u (n-1))) (e (n-1)) := congrArg Prod.snd close
  rw [nodes,← t] at s
  have g := good (n-1) (by omega)
  have f : u (n-1) = !(u 0) := by rw [t,Bool.not_not]
  rw [f] at g
  exact finish_bad N a g s (by omega)

def base (m : ℕ) : ℤ := 100^(m+3)
def scale (m : ℕ) : ℤ := 1000 * base m
def width (m i : ℕ) : ℤ := base m + 100^i

theorem width_pos (m i : ℕ) : 0 < width m i := by
  unfold width base
  positivity

theorem scale_pos (m : ℕ) : 0 < scale m := by
  unfold scale base
  positivity

theorem width_bound {m i : ℕ} (hi : i ≤ m) :
    scale m + 1000 ≤ 1000 * width m i ∧
    1000000 * (1000 * width m i - scale m) ≤ scale m := by
  have h : (100:ℤ)^i ≤ 100^m := pow_le_pow_right₀ (by norm_num) hi
  have g : 0 < (100:ℤ)^i := by positivity
  unfold width scale base
  rw [pow_add]
  norm_num
  omega

theorem bigger {i j : ℕ} (h : i < j) :
    ∃ z : ℤ, 100^j = 100^i * (100*z) := by
  refine ⟨100^(j-(i+1)),?_⟩
  calc
    (100:ℤ)^j = 100^(i+1+(j-(i+1))) := by congr 1; omega
    _ = _ := by rw [pow_add,pow_succ]; ring

theorem smallest {m i j k : ℕ} {a b c : ℤ} (hi : i ≤ m) (hij : i < j) (hik : i < k)
    (ha : -99 ≤ a ∧ a ≤ 99) (h : a * width m i + b * width m j + c * width m k = 0) :
    a = 0 := by
  obtain ⟨x,hx⟩ := bigger (show i < m+3 by omega)
  obtain ⟨y,hy⟩ := bigger hij
  obtain ⟨z,hz⟩ := bigger hik
  have d : a + 100*(a*x + b*(x+y) + c*(x+z)) = 0 := by
    apply mul_left_cancel₀ (show (100:ℤ)^i ≠ 0 by positivity)
    unfold width base at h
    rw [hx,hy,hz] at h
    linear_combination h
  omega

theorem two_widths {m i j : ℕ} {a b : ℤ} (hi : i ≤ m) (hj : j ≤ m)
    (ha : -99 ≤ a ∧ a ≤ 99) (hb : -99 ≤ b ∧ b ≤ 99) (hne : a ≠ 0 ∨ b ≠ 0)
    (h : a * width m i + b * width m j = 0) : i = j := by
  by_contra ne
  have z : a = 0 ↔ b = 0 := by
    constructor
    · intro e
      apply mul_right_cancel₀ (width_pos m j).ne'
      rw [e,zero_mul] at h
      rw [zero_mul]
      omega
    · intro e
      apply mul_right_cancel₀ (width_pos m i).ne'
      rw [e,zero_mul] at h
      rw [zero_mul]
      omega
  rcases lt_or_gt_of_ne ne with g | g
  · have t := smallest (a:=a) (b:=b) (c:=0) hi g g ha (by simpa using h)
    exact hne.elim (fun f => f t) (fun f => f (z.mp t))
  · have t := smallest (a:=b) (b:=a) (c:=0) hj g g hb (by rw [zero_mul]; omega)
    exact hne.elim (fun f => f (z.mpr t)) (fun f => f t)

theorem three_widths {m i j k : ℕ} {a b c : ℤ} (hi : i ≤ m) (hj : j ≤ m) (hk : k ≤ m)
    (ha : -24 ≤ a ∧ a ≤ 24 ∧ a ≠ 0) (hb : -24 ≤ b ∧ b ≤ 24 ∧ b ≠ 0)
    (hc : -24 ≤ c ∧ c ≤ 24 ∧ c ≠ 0) (h : a * width m i + b * width m j + c * width m k = 0) :
    i = j ∧ j = k := by
  by_cases e : i = j
  · subst j
    exact ⟨rfl,two_widths (a:=a+b) (b:=c) hi hk (by omega) (by omega)
      (Or.inr hc.2.2) (by linear_combination h)⟩
  by_cases f : j = k
  · subst k
    exact ⟨two_widths (a:=a) (b:=b+c) hi hj (by omega) (by omega)
      (Or.inl ha.2.2) (by linear_combination h),rfl⟩
  by_cases g : i = k
  · subst k
    have t := two_widths (a:=a+c) (b:=b) hi hj (by omega) (by omega)
      (Or.inr hb.2.2) (by linear_combination h)
    exact ⟨t,t.symm⟩
  have t : i < j ∧ i < k ∨ j < i ∧ j < k ∨ k < i ∧ k < j := by omega
  exfalso
  rcases t with ⟨x,y⟩ | ⟨x,y⟩ | ⟨x,y⟩
  · exact ha.2.2 (smallest hi x y (by omega) h)
  · exact hb.2.2 (smallest (b:=a) (c:=c) hj x y (by omega) (by omega))
  · exact hc.2.2 (smallest (b:=a) (c:=b) hk x y (by omega) (by omega))

def Encoded (m i : ℕ) (n : ℤ) : Prop :=
  i ≤ m ∧ ∃ a b : ℤ, (-24 ≤ a ∧ a ≤ 24 ∧ a ≠ 0) ∧ (-72 ≤ b ∧ b ≤ 72) ∧
    n = 1000 * (a * width m i) + b

theorem compare_two {m i j : ℕ} {a b c d : ℤ}
    (hi : i ≤ m) (hj : j ≤ m)
    (ha : -24 ≤ a ∧ a ≤ 24 ∧ a ≠ 0) (hb : -72 ≤ b ∧ b ≤ 72)
    (hc : -24 ≤ c ∧ c ≤ 24 ∧ c ≠ 0) (hd : -72 ≤ d ∧ d ≤ 72)
    (eq : 1000 * (a * width m i) + b = 1000 * (c * width m j) + d) :
    i = j ∧ a = c ∧ b = d := by
  have z : a * width m i = c * width m j := by omega
  have t := two_widths (a:=a) (b:=-c) hi hj (by omega) (by omega) (Or.inl ha.2.2)
    (by linear_combination z)
  subst j
  exact ⟨rfl,mul_right_cancel₀ (width_pos m i).ne' z,by omega⟩

theorem encoded_eq {m i j : ℕ} {n : ℤ} (x : Encoded m i n) (y : Encoded m j n) : i = j := by
  obtain ⟨hi,a,b,ha,hb,h⟩ := x
  obtain ⟨hj,c,d,hc,hd,g⟩ := y
  exact (compare_two hi hj ha hb hc hd (h.symm.trans g)).1

theorem encoded_add {m i j k : ℕ} {n l : ℤ}
    (x : Encoded m i n) (y : Encoded m j l) (z : Encoded m k (n+l)) :
    i = j ∧ j = k := by
  obtain ⟨hi,a,b,ha,hb,h⟩ := x
  obtain ⟨hj,c,d,hc,hd,g⟩ := y
  obtain ⟨hk,e,f,he,hf,r⟩ := z
  have w : a * width m i + c * width m j = e * width m k := by omega
  exact three_widths (c:=-e) hi hj hk ha hc (by omega) (by linear_combination w)

theorem run_bounds {m i : ℕ} {a b n : ℤ} (hi : i ≤ m)
    (ha : -3 ≤ a ∧ a ≤ 3 ∧ a ≠ 0) (hb : -9 ≤ b ∧ b ≤ 9)
    (h : n = 1000 * (a * width m i) + b) :
    (0 < n ↔ 0 < a) ∧ (n < 0 ↔ a < 0) ∧
    scale m ≤ |n| ∧ |n| < 4 * scale m ∧
    (-1 ≤ a → a ≤ 1 → 100 * |n| < 101 * scale m) := by
  obtain ⟨lb,ub⟩ := width_bound hi
  have pos := (width_pos m i).le
  have high := mul_le_mul_of_nonneg_right ha.2.1 pos
  have low := mul_le_mul_of_nonneg_right ha.1 pos
  rcases lt_or_gt_of_ne ha.2.2 with hn | hp
  · have h1 := mul_le_mul_of_nonneg_right (show a ≤ -1 by omega) pos
    rw [abs_of_neg (show n < 0 by omega)]
    refine ⟨by omega,by omega,by omega,by omega,?_⟩
    intro l r
    have h2 := mul_le_mul_of_nonneg_right l pos
    omega
  · have h1 := mul_le_mul_of_nonneg_right (show 1 ≤ a by omega) pos
    rw [abs_of_pos (show 0 < n by omega)]
    refine ⟨by omega,by omega,by omega,by omega,?_⟩
    intro l r
    have h2 := mul_le_mul_of_nonneg_right r pos
    omega

noncomputable def board : Board Pin where
  node := node N
  loc u p := 1000 * (slot u p * width N.bound (node N u p)) + (slot u p)^2

theorem slot_bounds (u : Bool) (p : Pin) :
    (0 ≤ slot u p ∧ slot u p ≤ 3) ∧ (0 ≤ (slot u p)^2 ∧ (slot u p)^2 ≤ 9) ∧
    (u = true → slot u p ≤ 1) :=
  (by decide : ∀ u b c, (0 ≤ place u b c ∧ place u b c ≤ 3) ∧
    (0 ≤ (place u b c)^2 ∧ (place u b c)^2 ≤ 9) ∧
    (u = true → place u b c ≤ 1)) _ _ _

structure Info (m k : ℕ) (a b n : ℤ) : Prop where
  le : k ≤ m
  mainBound : -3 ≤ a ∧ a ≤ 3 ∧ a ≠ 0
  extraBound : -9 ≤ b ∧ b ≤ 9
  value : n = 1000 * (a * width m k) + b
  pos : 0 < n ↔ 0 < a
  neg : n < 0 ↔ a < 0
  size : scale m ≤ |n| ∧ |n| < 4 * scale m ∧
    (-1 ≤ a → a ≤ 1 → 100 * |n| < 101 * scale m)

theorem Info.encode {m k : ℕ} {a b n : ℤ} (h : Info m k a b n) : Encoded m k n := by
  have := h.mainBound
  have := h.extraBound
  exact ⟨h.le,a,b,by omega,by omega,h.value⟩

theorem info {u : Bool} {p q : Pin} {n : ℤ} (h : Along (board N) u p q n) :
    Info N.bound (node N u p) (slot u q - slot u p) ((slot u q)^2 - (slot u p)^2) n := by
  obtain ⟨e,ne,rfl⟩ := h
  change node N u p = node N u q at e
  have d : slot u p ≠ slot u q := fun g => ne (slot_inj N u p q e g)
  obtain ⟨pa,pb,_⟩ := slot_bounds u p
  obtain ⟨qa,qb,_⟩ := slot_bounds u q
  have a : -3 ≤ slot u q - slot u p ∧ slot u q - slot u p ≤ 3 ∧
      slot u q - slot u p ≠ 0 := by omega
  have b : -9 ≤ (slot u q)^2 - (slot u p)^2 ∧ (slot u q)^2 - (slot u p)^2 ≤ 9 := by omega
  have eq : (board N).delta u p q =
      1000 * ((slot u q - slot u p) * width N.bound (node N u p)) +
      ((slot u q)^2 - (slot u p)^2) := by
    simp only [Board.delta,board,← e]
    ring
  obtain ⟨pos,neg,sz⟩ := run_bounds (node_le N u p) a b eq
  exact ⟨node_le N u p,a,b,eq,pos,neg,sz⟩

theorem proper : ProperBoard (board N) := by
  refine ⟨?_,fun _ _ h g => parallel N h g⟩
  intro u p q hpq eq
  by_contra ne
  have h : Along (board N) u p q 0 := ⟨hpq,ne,by simp [Board.delta,eq]⟩
  have f := (info N h).size.1
  have := scale_pos N.bound
  norm_num at f
  omega

theorem same_slots {x y z t : ℤ} (h : y - x = t - z)
    (g : y^2 - x^2 = t^2 - z^2) (hne : y - x ≠ 0) : x = z ∧ y = t := by
  have e : y + x = t + z := by
    apply mul_left_cancel₀ hne
    calc
      (y-x)*(y+x) = y^2-x^2 := by ring
      _ = t^2-z^2 := g
      _ = (y-x)*(t+z) := by rw [h]; ring
  omega

theorem unique {u : Bool} {p q r s : Pin} {n : ℤ}
    (h : Along (board N) u p q n) (g : Along (board N) u r s n) : p = r ∧ q = s := by
  have x := info N h
  have y := info N g
  have xa := x.mainBound
  have xb := x.extraBound
  have ya := y.mainBound
  have yb := y.extraBound
  obtain ⟨line,a,b⟩ := compare_two x.le y.le (by omega) (by omega) (by omega) (by omega)
    (x.value.symm.trans y.value)
  obtain ⟨hp,hq⟩ := same_slots a b xa.2.2
  exact ⟨slot_inj N u p r line hp,slot_inj N u q s (h.1.symm.trans (line.trans g.1)) hq⟩

theorem size {u : Bool} {p q : Pin} {n : ℤ} (h : Along (board N) u p q n) :
    scale N.bound ≤ |n| ∧ |n| < 4 * scale N.bound ∧
      (u = true → 100 * |n| < 101 * scale N.bound) := by
  obtain ⟨a,b,c⟩ := (info N h).size
  obtain ⟨x,_,f⟩ := slot_bounds u p
  obtain ⟨y,_,g⟩ := slot_bounds u q
  exact ⟨a,b,fun e => c (by have := f e; omega) (by have := g e; omega)⟩

theorem column (p : Pin) : ∃ q n, Along (board N) true p q n ∧
    ∀ r m, Along (board N) true p r m → r = q := by
  refine ⟨mate p,_,⟨col_mate N p,mate_ne p,rfl⟩,?_⟩
  intro r m h
  exact (same_col N h.1).resolve_left h.2.1

theorem top (p : Pin) : (∃ q n, Along (board N) true p q n ∧ n < 0) ↔
    slot false p = 0 ∨ slot false p = 3 := by
  have e : (1 - slot true p) - slot true p < 0 ↔ slot false p = 0 ∨ slot false p = 3 :=
    (by decide : ∀ b c, (1 - place true b c) - place true b c < 0 ↔
      place false b c = 0 ∨ place false b c = 3) _ _
  constructor
  · rintro ⟨q,n,h,g⟩
    have a := (info N h).neg.mp g
    have f : q = mate p := (same_col N h.1).resolve_left h.2.1
    rw [f,mate_slot] at a
    exact e.mp a
  · intro t
    have h : Along (board N) true p (mate p) ((board N).delta true p (mate p)) :=
      ⟨col_mate N p,mate_ne p,rfl⟩
    refine ⟨_,_,h,(info N h).neg.mpr ?_⟩
    rw [mate_slot]
    exact e.mpr t

theorem to_outer (p : Pin) (i : ℤ) (h : i = 0 ∨ i = 3) (ne : slot false p ≠ i) :
    ∃ q n, Along (board N) false p q n ∧ slot false q = i := by
  let q : Pin := (p.1,(bit p.1,decide (i = 3)))
  have e : slot false q = i := by
    rcases h with rfl | rfl <;> simp [q,slot,place]
  exact ⟨q,_,⟨rfl,fun t => ne (t.symm ▸ e),rfl⟩,e⟩

theorem row (p : Pin) : (∃ q n, Along (board N) false p q n) ∧
    (((∀ q n, Along (board N) false p q n → 0 < n) ∨
      (∀ q n, Along (board N) false p q n → n < 0)) ↔
      ∃ q n, Along (board N) true p q n ∧ n < 0) := by
  rw [top N]
  constructor
  · by_cases h : slot false p = 0
    · obtain ⟨q,n,t,_⟩ := to_outer N p 3 (Or.inr rfl) (by omega)
      exact ⟨q,n,t⟩
    · obtain ⟨q,n,t,_⟩ := to_outer N p 0 (Or.inl rfl) h
      exact ⟨q,n,t⟩
  constructor
  · rintro (pos | neg)
    · left
      by_contra ne
      obtain ⟨q,n,t,e⟩ := to_outer N p 0 (Or.inl rfl) ne
      have := (info N t).pos.mp (pos _ _ t)
      have := (slot_bounds false p).1
      omega
    · right
      by_contra ne
      obtain ⟨q,n,t,e⟩ := to_outer N p 3 (Or.inr rfl) ne
      have := (info N t).neg.mp (neg _ _ t)
      have := (slot_bounds false p).1
      omega
  · rintro (left | right)
    · left
      intro q n t
      have v := info N t
      have := v.mainBound
      have := (slot_bounds false q).1
      exact v.pos.mpr (by omega)
    · right
      intro q n t
      have v := info N t
      have := v.mainBound
      have := (slot_bounds false q).1
      exact v.neg.mpr (by omega)

theorem on_info {u : Bool} {k : ℕ} {n : ℤ} (h : OnRow (board N) u k n) :
    ∃ a b, Info N.bound k a b n := by
  obtain ⟨p,q,h,rfl⟩ := h
  exact ⟨_,_,info N h⟩

theorem on_encoded {u : Bool} {k : ℕ} {n : ℤ} (h : OnRow (board N) u k n) :
    Encoded N.bound k n := by
  obtain ⟨a,b,t⟩ := on_info N h
  exact t.encode

theorem vertical_odd {k : ℕ} {n : ℤ} (h : OnRow (board N) true k n) :
    ∃ t : ℤ, n = 2*t + 1 := by
  obtain ⟨p,q,h,_⟩ := h
  have f := info N h
  have a := f.mainBound
  have b := f.value
  have e : ∀ p : Pin, (slot true p)^2 = slot true p ∧ 0 ≤ slot true p ∧ slot true p ≤ 1 :=
    fun p => (by decide : ∀ b c, (place true b c)^2 = place true b c ∧
      0 ≤ place true b c ∧ place true b c ≤ 1) (bit p.1) p.2
  have := e p
  have := e q
  refine ⟨n/2,?_⟩
  omega

theorem addition {u : Bool} {c d f : ℕ} {i j : ℤ}
    (x : OnRow (board N) u c i) (y : OnRow (board N) u d j)
    (z : OnRow (board N) u f (i+j)) : u = false ∧ c = d ∧ d = f := by
  refine ⟨?_,encoded_add (on_encoded N x) (on_encoded N y) (on_encoded N z)⟩
  cases u
  · rfl
  · obtain ⟨a,ha⟩ := vertical_odd N x
    obtain ⟨b,hb⟩ := vertical_odd N y
    obtain ⟨e,he⟩ := vertical_odd N z
    omega

theorem sum_info {k : ℕ} {l : List ℤ} (h : ∀ n ∈ l, OnRow (board N) false k n) :
    ∃ a b : ℤ, (-3 * (l.length : ℤ) ≤ a ∧ a ≤ 3 * (l.length : ℤ)) ∧
      (-9 * (l.length : ℤ) ≤ b ∧ b ≤ 9 * (l.length : ℤ)) ∧
      ((∀ n ∈ l, 0 < n) → (l.length : ℤ) ≤ a) ∧
      ((∀ n ∈ l, n < 0) → a ≤ -(l.length : ℤ)) ∧
      l.sum = 1000 * (a * width N.bound k) + b := by
  induction l with
  | nil => exact ⟨0,0,by simp⟩
  | cons n l ih =>
    obtain ⟨a,b,ha,hb,hp,hn,eq⟩ := ih (fun i hi => h i (by simp [hi]))
    obtain ⟨c,d,f⟩ := on_info N (h n (by simp))
    have := f.mainBound
    have := f.extraBound
    refine ⟨c+a,d+b,?_,?_,?_,?_,?_⟩
    · rw [List.length_cons]
      omega
    · rw [List.length_cons]
      omega
    · intro pos
      have t := f.pos.mp (pos n (by simp))
      have g := hp (fun i hi => pos i (by simp [hi]))
      rw [List.length_cons]
      omega
    · intro neg
      have t := f.neg.mp (neg n (by simp))
      have g := hn (fun i hi => neg i (by simp [hi]))
      rw [List.length_cons]
      omega
    · rw [List.sum_cons,eq,f.value]
      ring

theorem encode_batch {k : ℕ} {l : List ℤ} (h : Batch (board N) k l) :
    Encoded N.bound k l.sum := by
  obtain ⟨ne,le,r,s⟩ := h
  obtain ⟨a,b,ha,hb,hp,hn,eq⟩ := sum_info N r
  have pos : 0 < l.length := by cases l <;> simp_all
  have kl : k ≤ N.bound := by
    cases l with
    | nil => exact (ne rfl).elim
    | cons i t => exact (on_encoded N (r i (by simp))).1
  refine ⟨kl,a,b,?_,by omega,eq⟩
  rcases s with t | t
  · have := hp t
    omega
  · have := hn t
    omega

theorem independent {c d : ℕ} {l m : List ℤ} (ne : c ≠ d)
    (x : Batch (board N) c l) (y : Batch (board N) d m) :
    l.sum ≠ m.sum ∧ ∀ f, ¬ OnRow (board N) false f (l.sum - m.sum) := by
  have a := encode_batch N x
  have b := encode_batch N y
  constructor
  · intro eq
    rw [eq] at a
    exact ne (encoded_eq a b)
  · intro f h
    have t := on_encoded N h
    have u : Encoded N.bound c (m.sum + (l.sum - m.sum)) := by
      rw [show m.sum + (l.sum - m.sum) = l.sum by omega]
      exact a
    obtain ⟨e,g⟩ := encoded_add b t u
    exact ne (e.trans g).symm

theorem pattern : Pattern (board N) (scale N.bound) where
  toProperBoard := proper N
  positive := scale_pos _
  girth := girth N rfl
  connected := connected N
  unique := fun _ _ _ _ _ _ h g => unique N h g
  size := fun _ _ _ _ h => size N h
  column := column N
  row := row N
  addition := fun _ _ _ _ _ _ h g t => addition N h g t
  independent := fun _ _ _ _ h g t => independent N h g t

end Model

theorem patternExists : ∃ (I : Type) (_ : Fintype I) (_ : Nonempty I) (M : Board I) (L : ℤ),
    Pattern M L := by
  obtain ⟨N⟩ := Model.numbering
  have := Model.row_finite
  exact ⟨Model.Pin,Fintype.ofFinite _,⟨Model.root,false,false⟩,_,_,Model.pattern N⟩

section
def Route.chain (P Q : Route G) : Route G :=
  ⟨P.len + Q.len, fun i => if i < P.len then P.node i else Q.node (i-P.len),
    fun i => if i < P.len then P.edge i else Q.edge (i-P.len)⟩

def Route.seg (P : Route G) (i j : ℕ) : Route G :=
  ⟨j-i, fun k => P.node (i+k), fun k => P.edge (i+k)⟩

def Route.back (P : Route G) : Route G :=
  ⟨P.len, fun i => P.node (P.len-i), fun i => P.edge (P.len-1-i)⟩

def Pass (U : G → Prop) (P : Route G) : Prop :=
  ∀ i < P.len, U (P.edge i)

def Tight (U : G → Prop) (P : Route G) : Prop :=
  Pass U P ∧ ∀ Q : Route G, Links A Q (P.node 0) (P.node P.len) →
    Pass U Q → P.len ≤ Q.len

variable {A} {U : G → Prop} {P Q : Route G} {a b c : Node G}

theorem Route.chain_left (h : Links A P a b) (k : Links A Q b c)
    {i : ℕ} (le : i ≤ P.len) : (P.chain Q).node i = P.node i := by
  change (if i < P.len then P.node i else Q.node (i-P.len)) = _
  split
  · rfl
  · rw [show i - P.len = 0 by omega, show i = P.len by omega, k.1, h.2.1]

omit [Group G] in
theorem Route.chain_right (P Q : Route G) {i : ℕ} (le : P.len ≤ i) :
    (P.chain Q).node i = Q.node (i-P.len) := by
  change (if i < P.len then P.node i else Q.node (i-P.len)) = _
  split
  · omega
  · rfl

theorem Links.chain (h : Links A P a b) (k : Links A Q b c) :
    Links A (P.chain Q) a c := by
  refine ⟨(Route.chain_left h k (by omega)).trans h.1, ?_, ?_⟩
  · change (P.chain Q).node (P.len + Q.len) = c
    rw [Route.chain_right P Q (by omega), show P.len + Q.len - P.len = Q.len by omega]
    exact k.2.1
  · intro i hi
    change i < P.len + Q.len at hi
    by_cases t : i < P.len
    · rw [Route.chain_left h k (by omega), Route.chain_left h k (by omega)]
      simpa [Route.chain, t] using h.2.2 i t
    · rw [Route.chain_right P Q (by omega), Route.chain_right P Q (by omega)]
      rw [show i + 1 - P.len = i - P.len + 1 by omega]
      simpa [Route.chain, t] using k.2.2 (i-P.len) (by omega)

omit [Group G] in
theorem Pass.chain (h : Pass U P) (k : Pass U Q) : Pass U (P.chain Q) := by
  intro i hi
  change i < P.len + Q.len at hi
  by_cases t : i < P.len
  · simpa [Route.chain, t] using h i t
  · simpa [Route.chain, t] using k (i-P.len) (by omega)

theorem Links.seg (h : Links A P a b) {i j : ℕ} (hi : i ≤ j) (hj : j ≤ P.len) :
    Links A (P.seg i j) (P.node i) (P.node j) := by
  refine ⟨rfl, ?_, ?_⟩
  · change P.node (i + (j-i)) = P.node j
    rw [show i + (j-i) = j by omega]
  · intro k hk
    change k < j-i at hk
    exact h.2.2 (i+k) (by omega)

omit [Group G] in
theorem Pass.seg (h : Pass U P) {i j : ℕ} (hj : j ≤ P.len) :
    Pass U (P.seg i j) := by
  intro k hk
  change k < j-i at hk
  exact h (i+k) (by omega)

theorem Stroke.symm {r : G} (h : Stroke A a b r) : Stroke A b a r := by
  obtain ⟨u, rfl, rfl⟩ := h
  exact ⟨!u, rfl, by cases u <;> rfl⟩

theorem Links.back (h : Links A P a b) : Links A P.back b a := by
  refine ⟨h.2.1, ?_, ?_⟩
  · change P.node (P.len - P.len) = _
    rw [show P.len-P.len = 0 by omega, h.1]
  · intro i hi
    change i < P.len at hi
    change Stroke A (P.node (P.len-i)) (P.node (P.len-(i+1))) (P.edge (P.len-1-i))
    rw [show P.len-i = P.len-1-i+1 by omega, show P.len-(i+1) = P.len-1-i by omega]
    exact (h.2.2 _ (by omega)).symm

omit [Group G] in
theorem Pass.back (h : Pass U P) : Pass U P.back := by
  intro i hi
  change i < P.len at hi
  exact h (P.len-1-i) (by omega)

theorem Tight.bound (t : Tight A U P) (h : Links A P a b) {i j : ℕ}
    (hi : i ≤ j) (hj : j ≤ P.len) (k : Links A Q (P.node i) (P.node j))
    (v : Pass U Q) : j-i ≤ Q.len := by
  have hl := h.seg (i := 0) (j := i) (by omega) (by omega)
  have hr := h.seg (i := j) (j := P.len) (by omega) (by omega)
  have e := t.2 _ ((hl.chain k).chain hr)
    (((t.1.seg (by omega)).chain v).chain (t.1.seg (by omega)))
  change P.len ≤ (i-0 + Q.len) + (P.len-j) at e
  omega

theorem Tight.simple (t : Tight A U P) (h : Links A P a b) : SimplePath P := by
  intro i j lt hj eq
  have k : Links A (P.seg i i) (P.node i) (P.node j) := by
    rw [← eq]
    exact h.seg (by omega) (by omega)
  have d := t.bound h (by omega) hj k (t.1.seg (by omega))
  change j-i ≤ i-i at d
  omega

theorem Tight.straight (t : Tight A U P) (h : Links A P a b) : Straight P := by
  intro i hi he
  obtain ⟨u, hu, hu'⟩ := h.2.2 i (by omega)
  obtain ⟨v, hv, hv'⟩ := h.2.2 (i+1) hi
  have e := hu'.symm.trans hv
  have f : (!u) = v := congrArg Prod.fst e
  subst v
  apply t.simple h i (i+1+1) (by omega) (by omega)
  rw [hu, hv', he]
  cases u <;> rfl

theorem Tight.seg (t : Tight A U P) (h : Links A P a b) {i j : ℕ}
    (hi : i ≤ j) (hj : j ≤ P.len) : Tight A U (P.seg i j) := by
  refine ⟨t.1.seg hj, ?_⟩
  intro Q k v
  have m := h.seg hi hj
  rw [m.1, m.2.1] at k
  exact t.bound h hi hj k v

theorem pickTight (ex : ∃ P, Links A P a b ∧ Pass U P) :
    ∃ P, Links A P a b ∧ Tight A U P := by
  classical
  have E : ∃ n : ℕ, ∃ P, Links A P a b ∧ Pass U P ∧ P.len = n := by
    obtain ⟨P, k, v⟩ := ex
    exact ⟨_, P, k, v, rfl⟩
  obtain ⟨P, k, v, d⟩ := Nat.find_spec E
  refine ⟨P, k, v, ?_⟩
  intro Q m w
  rw [k.1, k.2.1] at m
  rw [d]
  exact Nat.find_min' E ⟨Q, m, w, rfl⟩

theorem insideFromPass {H : Region G} (hc : ClosedRegion A H)
    (ha : a ∈ H.nodes) (h : Links A P a b) (w : Pass (fun r => r ∈ H.edges) P) :
    Inside H P := by
  refine ⟨?_, w⟩
  intro i hi
  cases i with
  | zero => rw [h.1]; exact ha
  | succ i =>
    obtain ⟨u, _, e⟩ := h.2.2 i hi
    rw [e]
    exact hc.2.1 _ (w i hi) _

omit [Group G] in
theorem tailStraight (t : Straight P) (s : Straight Q) (u : Pass U Q)
    (bad : ¬ U (P.edge (P.len-1))) : Straight (P.chain Q) := by
  intro i hi he
  change i + 1 < P.len + Q.len at hi
  by_cases k : i+1 < P.len
  · apply t _ k
    simpa [Route.chain, k, show i < P.len by omega] using he
  by_cases j : i < P.len
  · have h : P.edge i = Q.edge (i+1-P.len) := by
      simpa [Route.chain, k, j] using he
    apply bad
    rw [show P.len-1 = i by omega, h]
    exact u _ (by omega)
  · apply s (i-P.len) (by omega)
    simpa [Route.chain, k, j, show i+1-P.len = i-P.len+1 by omega] using he

theorem fullFromArc {H : Region G} (hc : ClosedRegion A H)
    (ha : a ∈ H.nodes) (h : Links A P a b) (t : Tight A (fun r => r ∈ H.edges) P)
    {i : ℕ} (hi : i + 100 ≤ P.len) {g : G}
    (e : ∀ k, i ≤ k → k < i + 100 → InCopy A g (P.edge k)) :
    FullCopy A H g := by
  have l := h.seg (i := i) (by omega) hi
  have m := t.seg h (i := i) (by omega) hi
  have w := (insideFromPass hc ha h t.1).1 i (by omega)
  apply hc.2.2.2 _ _ _ _ l (m.simple l) _ (insideFromPass hc w l m.1)
  · intro k hk
    change k < i+100-i at hk
    exact e (i+k) (by omega) (by omega)
  · change i+100-i = 100
    omega

theorem lastInside (h : Laws A) {H : Region G} (hc : ClosedRegion A H)
    (ha : a ∈ H.nodes) (hb : b ∈ H.nodes) (hp : Links A P a b)
    (t : Tight A (fun _ => True) P) (pos : 0 < P.len) :
    P.edge (P.len-1) ∈ H.edges := by
  by_contra bad
  obtain ⟨Q, hq, tq⟩ := pickTight (A := A) (a := b) (b := a) (U := fun r => r ∈ H.edges)
    (by
      obtain ⟨Q, k, w⟩ := hc.2.2.1 b hb a ha
      exact ⟨Q, k, w.2⟩)
  have st := tailStraight (t.straight hp) (tq.straight hq) tq.1 bad
  obtain ⟨g, i, j, ij, hj, same, W, hw, nw, sub⟩ :=
    h.longArc _ _ (hp.chain hq) (by change 0 < P.len + Q.len; omega) st
  change j ≤ P.len + Q.len at hj
  have cp : ∀ k, i ≤ P.len + k → P.len + k < j → InCopy A g (Q.edge k) := by
    intro k lo hi
    have f := same (P.len+k) lo hi
    simpa [Route.chain, show ¬ P.len+k < P.len by omega] using f
  by_cases left : P.len ≤ i
  · have allG := fullFromArc hc hb hq tq (i := i-P.len) (g := g) (by omega)
      (fun k lo hi => cp k (by omega) (by omega))
    rw [Route.chain_right P Q left, Route.chain_right P Q (by omega)] at hw
    have d := tq.bound hq (by omega) (by omega) hw (fun k hk => allG _ (sub k hk))
    omega
  by_cases right : j ≤ P.len
  · rw [Route.chain_left hp hq (by omega), Route.chain_left hp hq right] at hw
    have d := t.bound hp (by omega) right hw (fun _ _ => trivial)
    omega
  by_cases many : P.len + 100 ≤ j
  · have allG := fullFromArc hc hb hq tq (i := 0) (g := g) (by omega)
      (fun k lo hi => cp k (by omega) (by omega))
    apply bad
    apply allG
    have e := same (P.len-1) (by omega) (by omega)
    simpa [Route.chain, show P.len-1 < P.len by omega] using e
  · rw [Route.chain_left hp hq (by omega), Route.chain_right P Q (by omega)] at hw
    have tback := (hq.seg (i := 0) (j := j-P.len) (by omega) (by omega)).back
    rw [hq.1, ← hp.2.1] at tback
    have d := t.bound hp (by omega) (by omega) (hw.chain tback) (fun _ _ => trivial)
    change P.len - i ≤ W.len + (j-P.len-0) at d
    omega

theorem tightInside (h : Laws A) {H : Region G} (hc : ClosedRegion A H)
    (ha : a ∈ H.nodes) (hb : b ∈ H.nodes) (hp : Links A P a b)
    (t : Tight A (fun _ => True) P) : Inside H P := by
  apply insideFromPass hc ha hp
  intro i hi
  suffices aux : ∀ m : ℕ, i < m → m ≤ P.len → P.node m ∈ H.nodes →
      P.edge i ∈ H.edges by
    exact aux P.len hi (by omega) (by rw [hp.2.1]; exact hb)
  intro m
  induction m with
  | zero => omega
  | succ m ih =>
    intro lo up mem
    have k := hp.seg (i := 0) (by omega) up
    have v := t.seg hp (i := 0) (by omega) up
    have e := lastInside h hc (by rw [hp.1]; exact ha) mem k v
      (by change 0 < m+1-0; omega)
    change P.edge (0 + (m+1-0-1)) ∈ H.edges at e
    rw [show 0 + (m+1-0-1) = m by omega] at e
    by_cases j : i = m
    · rw [j]
      exact e
    obtain ⟨u, hu, _⟩ := hp.2.2 m up
    apply ih (by omega) (by omega)
    rw [hu]
    exact hc.2.1 _ e _

end

section

open scoped Pointwise

theorem makeSlip {x t : G} {Y : Finset G} {N : ℤ} (h : Covered x t Y N) :
    ∃ D F, Slip t D F N := by
  classical
  obtain ⟨hx, hy, hn, hor⟩ := h
  let F : Finset G := {1, x}
  have both : ∀ f : G, f ∈ F ↔ f = 1 ∨ f = x := by simp [F]
  have first := (both 1).2 (Or.inl rfl)
  have second := (both x).2 (Or.inr rfl)
  have hf : F.Nonempty := ⟨1, first⟩
  refine ⟨Y⁻¹ * F⁻¹, F, hy.inv.mul hf.inv, hf, hn, ?_⟩
  intro d hd f mem
  obtain ⟨a, ha, b, hb, eq⟩ := Finset.mem_mul.mp hd
  obtain ⟨y, my, rfl⟩ := Finset.mem_inv.mp ha
  obtain ⟨g, mg, rfl⟩ := Finset.mem_inv.mp hb
  have bound : ∃ e : ℤ, 0 ≤ e ∧ e ≤ N ∧ ∃ w ∈ Y, (f⁻¹ * g) * y = t ^ e * w := by
    by_cases he : f = g
    · exact ⟨0, by omega, hn, y, my, by rw [he, inv_mul_cancel, zpow_zero]⟩
    apply hor y my
    rcases (both f).mp mem with rfl | rfl <;>
      rcases (both g).mp mg with rfl | rfl <;> first | contradiction | simp
  obtain ⟨e, ep, en, w, mw, ew⟩ := bound
  have prod : d * f = w⁻¹ * t ^ (-e) := by
    have hh := congrArg Inv.inv ew
    rw [mul_inv_rev, mul_inv_rev, inv_inv, mul_inv_rev] at hh
    rw [← eq, mul_assoc, zpow_neg]
    exact hh
  have candidates : ∀ a ∈ F, w⁻¹ * a⁻¹ ∈ Y⁻¹ * F⁻¹ :=
    fun a ma => Finset.mul_mem_mul (Finset.inv_mem_inv mw) (Finset.inv_mem_inv ma)
  by_cases he : w⁻¹ = d
  · refine ⟨_, candidates x second, ?_, x, second, e, ep, en, ?_⟩
    · intro bad
      have hi : x⁻¹ = 1 := mul_left_cancel (a := w⁻¹) (by rw [mul_one, bad, he])
      apply hx
      simpa using hi
    · rw [inv_mul_cancel_right, prod]
  · refine ⟨_, candidates 1 first, ?_, 1, first, e, ep, en, ?_⟩
    · simpa using he
    · rw [inv_mul_cancel_right, prod]

theorem noTriple {t : G} {D F : Finset G} {N : ℤ} (h : Slip t D F N) :
    ¬ UniqueTripleProds G := by
  classical
  obtain ⟨hd, hf, hn, step⟩ := h
  let I := (Finset.Icc (-N) N).image (fun i : ℤ => t ^ i)
  have hi : I.Nonempty := ⟨_, Finset.mem_image_of_mem _ (Finset.mem_Icc.mpr
    (show -N ≤ (0 : ℤ) ∧ 0 ≤ N by omega))⟩
  let B := F * I * F⁻¹
  have mid : ∀ f ∈ F, ∀ g ∈ F, ∀ i : ℤ, -N ≤ i → i ≤ N → f * t ^ i * g⁻¹ ∈ B :=
    fun f fm g gm i il iu => Finset.mul_mem_mul
      (Finset.mul_mem_mul fm (Finset.mem_image_of_mem _ (Finset.mem_Icc.mpr ⟨il, iu⟩)))
      (Finset.inv_mem_inv gm)
  intro up
  obtain ⟨d, dm, b, bm, c, cm, unique⟩ :=
    up D B D⁻¹ hd ((hf.mul hi).mul hf.inv) hd.inv
  obtain ⟨a, am, q, qm, rfl⟩ := Finset.mem_mul.mp bm
  obtain ⟨f, fm, r, rm, rfl⟩ := Finset.mem_mul.mp am
  obtain ⟨i, im, rfl⟩ := Finset.mem_image.mp rm
  obtain ⟨il, iu⟩ := Finset.mem_Icc.mp im
  obtain ⟨g, gm, rfl⟩ := Finset.mem_inv.mp qm
  obtain ⟨v, vm, rfl⟩ := Finset.mem_inv.mp cm
  by_cases s : 0 ≤ i
  · obtain ⟨d', dm', ne, f', fm', e, el, eu, eq⟩ := step d dm f fm
    apply ne
    refine (unique d' dm' _ (mid f' fm' g gm (-e+i) (by omega) (by omega))
      _ (Finset.inv_mem_inv vm) ?_).1
    rw [zpow_add]
    simp only [← mul_assoc, eq]
  · obtain ⟨v', vm', ne, g', gm', e, el, eu, eq⟩ := step v vm g gm
    apply ne
    apply inv_injective
    refine (unique d dm _ (mid f fm g' gm' (i+e) (by omega) (by omega))
      _ (Finset.inv_mem_inv vm') ?_).2.2
    have changeEnd : g⁻¹ * v⁻¹ = t ^ e * (g'⁻¹ * v'⁻¹) := by
      rw [← mul_inv_rev, eq, mul_inv_rev, zpow_neg, inv_inv, mul_inv_rev]
    rw [zpow_add]
    simp only [mul_assoc, changeEnd]

theorem pairCriterion (h : ∀ R S : Finset G, ¬ Bad R S) : UniqueProds G := by
  classical
  constructor
  intro D F hd hf
  by_contra no
  apply h D⁻¹ F
  refine ⟨hd.inv, hf, ?_⟩
  intro r rm s sm
  obtain ⟨d, dm, rfl⟩ := Finset.mem_inv.mp rm
  by_contra deny
  apply no
  refine ⟨d, dm, s, sm, ?_⟩
  intro a b am bm eq
  by_cases same : d = a
  · subst a
    exact ⟨rfl, mul_left_cancel eq⟩
  exfalso
  apply deny
  refine ⟨a⁻¹ * d, ?_, ?_, ?_⟩
  · intro e
    apply same
    have t := congrArg (fun u => a * u) e
    simpa using t
  · rw [mul_inv_cancel_right]
    exact Finset.inv_mem_inv am
  · rw [mul_assoc, ← eq, inv_mul_cancel_left]
    exact bm

end

section
variable {A} {P Q W : Route G} {a b c : Node G} {r s g d : G}

def moveNode (g : G) (a : Node G) : Node G :=
  (a.1, {s | ∃ r ∈ a.2, s = r * g})

theorem lineMove (A : Frame G) (u : Bool) (r g : G) :
    moveNode g (line A u r) = line A u (r*g) := by
  change (u, {s | ∃ a ∈ (line A u r).2, s = a*g}) = (u, _)
  congr 1
  ext s
  change (∃ a : G, (∃ n : ℤ, a = A.gen u ^ n * r) ∧ s = a * g) ↔
    ∃ n : ℤ, s = A.gen u ^ n * (r * g)
  constructor
  · rintro ⟨a, ⟨n, rfl⟩, rfl⟩
    exact ⟨n, mul_assoc _ _ _⟩
  · rintro ⟨n, rfl⟩
    exact ⟨_, ⟨n, rfl⟩, (mul_assoc _ _ _).symm⟩

def Route.shift (P : Route G) (g : G) : Route G :=
  ⟨P.len, fun i => moveNode g (P.node i), fun i => P.edge i * g⟩

theorem Links.shift (h : Links A P a b) (g : G) :
    Links A (P.shift g) (moveNode g a) (moveNode g b) := by
  refine ⟨congrArg (moveNode g) h.1, congrArg (moveNode g) h.2.1, ?_⟩
  intro i hi
  obtain ⟨u, e, f⟩ := h.2.2 i hi
  exact ⟨u, (congrArg (moveNode g) e).trans (lineMove A u _ _),
    (congrArg (moveNode g) f).trans (lineMove A (!u) _ _)⟩

theorem pinConnect (h : Laws A) (hr : InCopy A g r) (hs : InCopy A g s)
    (u v : Bool) :
    ∃ P, Links A P (line A u r) (line A v s) ∧ Pass (InCopy A g) P := by
  obtain ⟨p, hp, rfl⟩ := hr
  obtain ⟨q, hq, rfl⟩ := hs
  obtain ⟨P, k, l⟩ := h.joined u v p hp q hq
  rw [← lineMove, ← lineMove]
  exact ⟨P.shift g, k.shift g, fun i hi => ⟨_, l i hi, rfl⟩⟩

theorem equalCopy (h : Laws A) (hr : InCopy A g r) (hs : InCopy A g s)
    (jr : InCopy A d r) (js : InCopy A d s)
    {u : Bool} (e : line A u r = line A u s) (ne : r ≠ s) : g = d := by
  have hm : s ∈ (line A u r).2 := by
    rw [e]
    exact ⟨0, by rw [zpow_zero, one_mul]⟩
  obtain ⟨n, hn⟩ := hm
  have hn0 : n ≠ 0 := by
    intro z
    rw [z, zpow_zero, one_mul] at hn
    exact ne hn.symm
  obtain ⟨p, hp, ep⟩ := hr
  obtain ⟨q, hq, eq⟩ := hs
  obtain ⟨p', hp', ep'⟩ := jr
  obtain ⟨q', hq', eq'⟩ := js
  have one : Runs A u p q n := by
    refine ⟨hp, hq, hn0, mul_right_cancel (b := g) ?_⟩
    rw [mul_assoc, ← ep, ← eq, hn]
  have two : Runs A u p' q' n := by
    refine ⟨hp', hq', hn0, mul_right_cancel (b := d) ?_⟩
    rw [mul_assoc, ← ep', ← eq', hn]
  have val := (h.unique _ _ _ _ _ _ one two).1
  rw [← val] at ep'
  exact mul_left_cancel (ep.symm.trans ep')

theorem copyAt (h : Laws A) (k : Links A P a b) (st : Straight P)
    {i : ℕ} (hi : i+1 < P.len)
    (p : InCopy A g (P.edge i)) (q : InCopy A g (P.edge (i+1)))
    (x : InCopy A d (P.edge i)) (y : InCopy A d (P.edge (i+1))) : g = d := by
  obtain ⟨u, _, e⟩ := k.2.2 i (by omega)
  obtain ⟨v, f, _⟩ := k.2.2 _ hi
  have eq := e.symm.trans f
  have uv : (!u) = v := congrArg Prod.fst eq
  subst v
  exact equalCopy h p q x y eq (st i hi)

theorem SimplePath.straight (si : SimplePath P) (k : Links A P a b) : Straight P := by
  intro i hi he
  obtain ⟨u, hu, hu'⟩ := k.2.2 i (by omega)
  obtain ⟨v, hv, hv'⟩ := k.2.2 (i+1) hi
  have f : (!u) = v := congrArg Prod.fst (hu'.symm.trans hv)
  subst v
  apply si i (i+1+1) (by omega) (by omega)
  rw [hu, hv', he]
  cases u <;> rfl

theorem Tight.back {U : G → Prop} (t : Tight A U P) (h : Links A P a b) :
    Tight A U P.back := by
  refine ⟨t.1.back, ?_⟩
  intro Q k w
  rw [h.back.1, h.back.2.1] at k
  have m := k.back
  rw [← h.1, ← h.2.1] at m
  exact t.2 Q.back m w.back

def Arc (A : Frame G) (g : G) (P : Route G) (i j : ℕ) : Prop :=
  ∀ k, i ≤ k → k < j → InCopy A g (P.edge k)

def Efficient (A : Frame G) (P : Route G) (k : ℕ) : Prop :=
  ∀ g i j, i ≤ j → j ≤ P.len → Arc A g P i j →
    ∀ Q, Links A Q (P.node i) (P.node j) → Pass (InCopy A g) Q → j-i ≤ Q.len + k

theorem tightEff (h : Laws A) (k : Links A P a b)
    (t : Tight A (InCopy A g) P) : Efficient A P 2 := by
  intro d i j lo hi arc Q l w
  by_cases e : i+1 < j
  · have eq := copyAt h k (t.straight k) (i := i) (g := d) (d := g) (by omega)
      (arc i (by omega) (by omega)) (arc (i+1) (by omega) e)
      (t.1 _ (by omega)) (t.1 _ (by omega))
    subst d
    have := t.bound k lo hi l w
    omega
  · omega

theorem closedEff {H : Region G} (hc : ClosedRegion A H) (ha : a ∈ H.nodes)
    (k : Links A P a b) (t : Tight A (fun r => r ∈ H.edges) P) : Efficient A P 100 := by
  intro d i j lo hi arc Q l w
  by_cases e : i+100 ≤ j
  · have allD := fullFromArc hc ha k t (i := i) (g := d) (by omega)
      (fun x l r => arc x l (by omega))
    have := t.bound k lo hi l (fun x hx => allD _ (w x hx))
    omega
  · omega

theorem chainArcL (arc : Arc A g (P.chain Q) i j) :
    Arc A g P i (min j P.len) := by
  intro x l r
  have := arc x l (by omega)
  simpa [Route.chain, show x < P.len by omega] using this

theorem chainArcR (arc : Arc A g (P.chain Q) i j) :
    Arc A g Q (i-P.len) (j-P.len) := by
  intro x l r
  have := arc (P.len+x) (by omega) (by omega)
  simpa [Route.chain, show ¬ P.len+x < P.len by omega] using this

theorem arcPass (arc : Arc A g P i j) : Pass (InCopy A g) (P.seg i j) := by
  intro k hk
  change k < j-i at hk
  exact arc (i+k) (by omega) (by omega)

theorem Efficient.chain {k l m : ℕ} (t : Efficient A P k) (v : Efficient A Q l)
    (p : Links A P a b) (q : Links A Q b c)
    (cut : ∀ g i j, i < P.len → P.len < j → j ≤ P.len + Q.len →
      Arc A g (P.chain Q) i j → P.len-i ≤ m ∨ j-P.len ≤ m) :
    Efficient A (P.chain Q) (k+l+2*m) := by
  intro d i j lo hi arc W path ok
  change j ≤ P.len + Q.len at hi
  have L := chainArcL arc
  have R := chainArcR arc
  by_cases s : j ≤ P.len
  · rw [Route.chain_left p q (by omega), Route.chain_left p q s] at path
    rw [show min j P.len = j by omega] at L
    have := t _ _ _ lo s L W path ok
    omega
  by_cases r : P.len ≤ i
  · rw [Route.chain_right P Q r, Route.chain_right P Q (by omega)] at path
    have := v _ _ _ (by omega) (by omega) R W path ok
    omega
  rw [Route.chain_left p q (by omega), Route.chain_right P Q (by omega)] at path
  rw [show min j P.len = P.len by omega] at L
  rw [show i-P.len = 0 by omega] at R
  have mid := p.2.1.trans q.1.symm
  rcases cut d i j (by omega) (by omega) hi arc with small | small
  · have ls := (p.seg (i := i) (j := P.len) (by omega) (by omega)).back
    rw [mid] at ls
    have d1 := v _ _ _ (by omega) (by omega) R _ (ls.chain path) ((arcPass L).back.chain ok)
    change j-P.len-0 ≤ P.len-i + W.len + l at d1
    omega
  · have rs := (q.seg (i := 0) (j := j-P.len) (by omega) (by omega)).back
    rw [← mid] at rs
    have d2 := t _ _ _ (by omega) (by omega) L _ (path.chain rs) (ok.chain (arcPass R).back)
    change P.len-i ≤ W.len + (j-P.len-0) + k at d2
    omega

end
section
variable {A} {P Q W : Route G} {a b c : Node G} {r s g d : G} {H : Region G}

def Route.one (a b : Node G) (r : G) : Route G :=
  ⟨1, fun i => if i = 0 then a else b, fun _ => r⟩

theorem Stroke.one (h : Stroke A a b r) : Links A (Route.one a b r) a b := by
  refine ⟨rfl, rfl, ?_⟩
  intro i hi
  change i < 1 at hi
  rw [show i = 0 by omega]
  exact h

def Route.stay (a : Node G) : Route G := ⟨0, fun _ => a, fun _ => 1⟩

theorem linksStay (A : Frame G) (a : Node G) : Links A (Route.stay a) a a :=
  ⟨rfl, rfl, fun _ h => by change _ < 0 at h; omega⟩

theorem passStay {U : G → Prop} : Pass U (Route.stay a) :=
  fun _ h => by change _ < 0 at h; omega

omit [Group G] in
theorem joinStraight (p : Straight P) (q : Straight Q)
    (cut : 0 < P.len → 0 < Q.len → P.edge (P.len-1) ≠ Q.edge 0) :
    Straight (P.chain Q) := by
  intro i hi he
  change i + 1 < P.len + Q.len at hi
  by_cases k : i+1 < P.len
  · apply p _ k
    simpa [Route.chain, k, show i < P.len by omega] using he
  by_cases j : i < P.len
  · have h : P.edge i = Q.edge (i+1-P.len) := by
      simpa [Route.chain, k, j] using he
    rw [show i+1-P.len = 0 by omega] at h
    apply cut (by omega) (by omega)
    rw [show P.len-1 = i by omega]
    exact h
  · apply q (i-P.len) (by omega)
    simpa [Route.chain, k, j, show i+1-P.len = i-P.len+1 by omega] using he

theorem efficientNoLoop (h : Laws A) (p : Links A P a a) (st : Straight P)
    (pos : 0 < P.len) {n : ℕ} (e : Efficient A P n) (hn : n < 9000) : False := by
  obtain ⟨g, i, j, lo, hi, arc, Q, k, d, w⟩ := h.longArc P a p pos st
  have := e g i j (by omega) hi arc Q k w
  omega

theorem noExcursion (h : Laws A) (hc : ClosedRegion A H)
    (ha : a ∈ H.nodes) (hb : b ∈ H.nodes)
    (p : Links A P a b) (st : Straight P) (pos : 0 < P.len)
    (outside : Pass (fun r => r ∉ H.edges) P)
    {n : ℕ} (e : Efficient A P n) (hn : n ≤ 8000) : False := by
  obtain ⟨Q, q, t⟩ := pickTight (A := A) (a := b) (b := a) (U := fun r => r ∈ H.edges)
    (by
      obtain ⟨Q, k, w⟩ := hc.2.2.1 b hb a ha
      exact ⟨Q, k, w.2⟩)
  have str := tailStraight st (t.straight q) t.1 (outside (P.len-1) (by omega))
  have cut : ∀ g i j, i < P.len → P.len < j → j ≤ P.len + Q.len →
      Arc A g (P.chain Q) i j → P.len-i ≤ 100 ∨ j-P.len ≤ 100 := by
    intro g i j lo hi up arc
    right
    by_contra big
    have w := chainArcR arc
    have allG := fullFromArc hc hb q t (i := 0) (g := g) (by omega)
      (fun x l r => w x (by omega) (by omega))
    apply outside i lo
    apply allG
    exact chainArcL arc i (by omega) (by omega)
  have eff := e.chain (closedEff hc hb q t) p q cut
  exact efficientNoLoop h (p.chain q) str (by change 0 < P.len+Q.len; omega)
    eff (by omega)

theorem minimalArm (h : Laws A) {u : Bool} (hr : InCopy A g r)
    (meets : ∃ s ∈ H.edges, InCopy A g s) (hc : ClosedRegion A H) :
    ∃ a ∈ H.nodes, ∃ P, Links A P a (line A u r) ∧
      Tight A (InCopy A g) P ∧ Pass (fun r => r ∉ H.edges) P := by
  classical
  have E : ∃ n : ℕ, ∃ a ∈ H.nodes, ∃ P, Links A P a (line A u r) ∧
      Pass (InCopy A g) P ∧ P.len = n := by
    obtain ⟨s, sm, sg⟩ := meets
    obtain ⟨P, p, w⟩ := pinConnect h sg hr u u
    exact ⟨_, _, hc.2.1 s sm u, P, p, w, rfl⟩
  obtain ⟨a, ha, P, p, w, eq⟩ := Nat.find_spec E
  refine ⟨a, ha, P, p, ⟨w, ?_⟩, ?_⟩
  · intro Q q v
    rw [p.1, p.2.1] at q
    rw [eq]
    exact Nat.find_min' E ⟨a, ha, Q, q, v, rfl⟩
  · intro i hi mem
    obtain ⟨v, _, e⟩ := p.2.2 i hi
    have tail := p.seg (i := i+1) (j := P.len) (by omega) (by omega)
    rw [p.2.1, e] at tail
    have d := Nat.find_min' E (m := P.len-(i+1))
      ⟨_, hc.2.1 _ mem _, _, tail, w.seg (by omega), rfl⟩
    omega

theorem armBarrier (h : Laws A) (p : Links A P a b)
    (t : Tight A (InCopy A g) P) (hr : ¬ InCopy A g r)
    (q : Stroke A b c r) :
    Efficient A (P.chain (Route.one b c r)) 5 ∧
    Straight (P.chain (Route.one b c r)) := by
  have e : Efficient A (Route.one b c r) 1 := by
    intro d i j lo hi _ W _ _
    change j ≤ 1 at hi
    omega
  refine ⟨(tightEff h p t).chain (m := 1) e p q.one ?_, ?_⟩
  · intro d i j lo hi up _
    change j ≤ P.len + 1 at up
    omega
  · apply joinStraight (t.straight p)
    · intro i hi
      change i+1 < 1 at hi
      omega
    · intro pos _ eq
      apply hr
      change P.edge (P.len-1) = r at eq
      rw [← eq]
      exact t.1 _ (by omega)

theorem noBridge (h : Laws A) (hc : ClosedRegion A H)
    (ha : a ∈ H.nodes) {z : Node G} (hz : z ∈ H.nodes)
    (p : Links A P a b) (q : Links A Q c z) (step : Stroke A b c r)
    (t : Tight A (InCopy A g) P) (v : Tight A (InCopy A d) Q)
    (outP : Pass (fun s => s ∉ H.edges) P) (outQ : Pass (fun s => s ∉ H.edges) Q)
    (out : r ∉ H.edges) (left : ¬ InCopy A g r) (right : ¬ InCopy A d r) : False := by
  obtain ⟨eff, st⟩ := armBarrier h p t left step
  let B := P.chain (Route.one b c r)
  have len : B.len = P.len+1 := rfl
  have last : B.edge (B.len-1) = r := by simp [B, Route.chain, Route.one]
  have k : Links A B a c := p.chain step.one
  have str : Straight (B.chain Q) := by
    apply joinStraight st (v.straight q)
    intro _ pos eq
    apply right
    rw [← last, eq]
    exact v.1 0 pos
  have cut : ∀ f i j, i < B.len → B.len < j → j ≤ B.len + Q.len →
      Arc A f (B.chain Q) i j → B.len-i ≤ 1 ∨ j-B.len ≤ 1 := by
    intro f i j lo hi up arc
    right
    by_contra big
    have sub := chainArcR arc
    have eq := copyAt h q (v.straight q) (i := 0) (g := f) (d := d) (by omega)
      (sub 0 (by omega) (by omega)) (sub 1 (by omega) (by omega))
      (v.1 _ (by omega)) (v.1 _ (by omega))
    subst f
    apply right
    rw [← last]
    exact chainArcL arc (B.len-1) (by omega) (by omega)
  have e := eff.chain (tightEff h q v) k q cut
  have one : Pass (fun s => s ∉ H.edges) (Route.one b c r) := fun _ _ => out
  exact noExcursion h hc ha hz (k.chain q) str (by change 0 < B.len+Q.len; omega)
    ((outP.chain one).chain outQ) e (by omega)
end
section

variable {A} {P : Route G} {a b : Node G} {r s g : G} {H J : Region G}

theorem SimplePath.edges (si : SimplePath P) (k : Links A P a b)
    {i j : ℕ} (lo : i < j) (hi : j < P.len) : P.edge i ≠ P.edge j := by
  intro e
  obtain ⟨u, f, _⟩ := k.2.2 i (by omega)
  obtain ⟨v, w, z⟩ := k.2.2 j hi
  rw [e] at f
  by_cases eq : u = v
  · apply si i j lo (by omega)
    rw [f, w, eq]
  · have m : u = (!v) := by cases u <;> cases v <;> first | rfl | contradiction
    apply si i (j+1) (by omega) (by omega)
    rw [f, z, m]

def Touched (A : Frame G) (H : Region G) (g : G) : Prop :=
  ∃ s ∈ H.edges, InCopy A g s

def CoveredEdge (A : Frame G) (H : Region G) (s : G) : Prop :=
  ∃ g, Touched A H g ∧ InCopy A g s

def Adds (A : Frame G) (H J : Region G) (r : G) : Prop :=
  (∀ s, s ∈ J.edges ↔ s = r ∨ s ∈ H.edges ∨ CoveredEdge A H s) ∧
    (∀ c, c ∈ J.nodes ↔ c ∈ H.nodes ∨ ∃ s ∈ J.edges, ∃ u, c = line A u s)

theorem makeAdds (A : Frame G) (H : Region G) (r : G) : ∃ J, Adds A H J r := by
  classical
  let Z := Finset.image₂ (fun p s : G => p⁻¹*s) A.pins H.edges
  have hz : ∀ d, d ∈ Z ↔ Touched A H d := by
    intro d
    constructor
    · intro hd
      obtain ⟨p, hp, s, hs, rfl⟩ := Finset.mem_image₂.mp hd
      exact ⟨_, hs, _, hp, (mul_inv_cancel_left _ _).symm⟩
    · rintro ⟨s, hs, p, hp, eq⟩
      exact Finset.mem_image₂.mpr ⟨p, hp, s, hs, by rw [eq, inv_mul_cancel_left]⟩
  let E := insert r (H.edges ∪ Finset.image₂ (fun p d : G => p*d) A.pins Z)
  let V := H.nodes ∪ Finset.image₂ (fun s u => line A u s) E ({false,true} : Finset Bool)
  refine ⟨⟨V,E⟩, ?_, ?_⟩
  · intro s
    change s ∈ E ↔ _
    dsimp only [E]
    rw [Finset.mem_insert, Finset.mem_union, Finset.mem_image₂]
    apply or_congr_right
    apply or_congr_right
    constructor
    · rintro ⟨p, hp, d, hd, rfl⟩
      exact ⟨d, (hz d).mp hd, p, hp, rfl⟩
    · rintro ⟨d, hd, p, hp, eq⟩
      exact ⟨p, hp, d, (hz d).mpr hd, eq.symm⟩
  · intro c
    change c ∈ V ↔ c ∈ H.nodes ∨ ∃ s ∈ E, ∃ u, c = line A u s
    dsimp only [V]
    rw [Finset.mem_union, Finset.mem_image₂]
    apply or_congr_right
    constructor
    · rintro ⟨s, hs, u, _, rfl⟩
      exact ⟨s, hs, u, rfl⟩
    · rintro ⟨s, hs, u, rfl⟩
      exact ⟨s, hs, u, by cases u <;> simp, rfl⟩

theorem Adds.full (ad : Adds A H J r) (t : Touched A H g) : FullCopy A J g :=
  fun s e => (ad.1 s).mpr (Or.inr (Or.inr ⟨g,t,e⟩))

theorem Adds.edge (ad : Adds A H J r) (hs : s ∈ H.edges) : s ∈ J.edges :=
  (ad.1 s).mpr (Or.inr (Or.inl hs))

theorem Adds.node (ad : Adds A H J r) (ha : a ∈ H.nodes) : a ∈ J.nodes :=
  (ad.2 a).mpr (Or.inl ha)

theorem Adds.ends (ad : Adds A H J r) (hs : s ∈ J.edges) (u : Bool) :
    line A u s ∈ J.nodes := (ad.2 _).mpr (Or.inr ⟨s, hs, u, rfl⟩)

def Reach (A : Frame G) (H : Region G) (a b : Node G) : Prop :=
  ∃ P, Links A P a b ∧ Pass (fun s => s ∈ H.edges) P

theorem Reach.join (p : Reach A H a b) {c : Node G} (q : Reach A H b c) :
    Reach A H a c := by
  obtain ⟨P, k, v⟩ := p
  obtain ⟨Q, l, w⟩ := q
  exact ⟨_, k.chain l, v.chain w⟩

theorem Reach.rev (p : Reach A H a b) : Reach A H b a := by
  obtain ⟨P, k, v⟩ := p
  exact ⟨_, k.back, v.back⟩

theorem Adds.toOld (ad : Adds A H J r) (h : Laws A) (hc : ClosedRegion A H)
    {u : Bool} (hr : line A u r ∈ H.nodes) (ha : a ∈ J.nodes) :
    ∃ b ∈ H.nodes, Reach A J a b := by
  have old : ∀ a ∈ H.nodes, ∃ b ∈ H.nodes, Reach A J a b :=
    fun c hm => ⟨c, hm, _, linksStay A c, passStay⟩
  rcases (ad.2 a).mp ha with mem | ⟨s, sm, v, eq⟩
  · exact old _ mem
  subst a
  rcases (ad.1 s).mp sm with eq | mem | ⟨g, ⟨z, zm, zg⟩, sg⟩
  · subst s
    by_cases k : v = u
    · rw [k]
      exact old _ hr
    have st : Stroke A (line A v r) (line A u r) r := by
      exact ⟨v,rfl, by cases u <;> cases v <;> first | rfl | contradiction⟩
    exact ⟨_, hr, _, st.one, fun _ _ => sm⟩
  · exact old _ (hc.2.1 _ mem _)
  · obtain ⟨Q, q, w⟩ := pinConnect h sg zg v v
    exact ⟨_, hc.2.1 z zm v, Q, q, fun i hi => ad.full ⟨z,zm,zg⟩ _ (w i hi)⟩

theorem Adds.connect (ad : Adds A H J r) (h : Laws A) (hc : ClosedRegion A H)
    {u : Bool} (hr : line A u r ∈ H.nodes) (ha : a ∈ J.nodes) (hb : b ∈ J.nodes) :
    ∃ P, Links A P a b ∧ Inside J P := by
  obtain ⟨x, hx, xa⟩ := ad.toOld h hc hr ha
  obtain ⟨y, hy, yb⟩ := ad.toOld h hc hr hb
  obtain ⟨P, k, w⟩ := hc.2.2.1 _ hx _ hy
  have xy : Reach A J x y := ⟨P, k, fun i hi => ad.edge (w.2 i hi)⟩
  obtain ⟨Q, q, v⟩ := (xa.join xy).join yb.rev
  refine ⟨Q, q, ?_, v⟩
  intro i hi
  cases i with
  | zero => rw [q.1]; exact ha
  | succ i =>
    obtain ⟨d, _, eq⟩ := q.2.2 i hi
    rw [eq]
    exact ad.ends (v i hi) _

theorem bridgeInCopy (h : Laws A) (hc : ClosedRegion A H)
    (k : Links A P a b) (st : Straight P) (pg : Pass (InCopy A g) P)
    (avoid : ¬ Touched A H g)
    {i : ℕ} (hi : i+2 < P.len) (L : CoveredEdge A H (P.edge i))
    (R : CoveredEdge A H (P.edge (i+2))) : False := by
  obtain ⟨d, dm, de⟩ := L
  obtain ⟨f, fm, fe⟩ := R
  have left : ¬ InCopy A d (P.edge (i+1)) := by
    intro e
    have eq := copyAt h k st (i := i) (by omega) (pg _ (by omega)) (pg _ (by omega)) de e
    exact avoid (eq.symm ▸ dm)
  have right : ¬ InCopy A f (P.edge (i+1)) := by
    intro e
    have eq := copyAt h k st (i := i+1) hi (pg _ (by omega)) (pg _ hi) e fe
    exact avoid (eq.symm ▸ fm)
  have out : P.edge (i+1) ∉ H.edges := fun mem => avoid ⟨_, mem, pg _ (by omega)⟩
  obtain ⟨u, _, endL⟩ := k.2.2 i (by omega)
  obtain ⟨v, startR, _⟩ := k.2.2 (i+2) hi
  obtain ⟨x, xm, Q, q, qt, qo⟩ := minimalArm h (u := !u) de dm hc
  obtain ⟨y, ym, W, w, wt, wo⟩ := minimalArm h (u := v) fe fm hc
  have step := k.2.2 (i+1) (by omega)
  rw [endL, startR] at step
  exact noBridge h hc xm ym q w.back step qt (wt.back w) qo wo.back out left right

theorem Adds.closed (ad : Adds A H J r) (h : Laws A) (hc : ClosedRegion A H)
    {u : Bool} (hr : line A u r ∈ H.nodes) : ClosedRegion A J := by
  refine ⟨?_, fun _ m => ad.ends m, fun _ x _ y => ad.connect h hc hr x y, ?_⟩
  · intro c m
    rcases (ad.2 _).mp m with old | ⟨s, _, v, eq⟩
    · exact hc.1 c old
    · exact ⟨v,s,eq⟩
  intro d P a b k si len inside pg
  by_cases t : Touched A H d
  · exact ad.full t
  have cov : ∀ i < P.len, P.edge i ≠ r → CoveredEdge A H (P.edge i) := by
    intro i hi ne
    rcases (ad.1 _).mp (inside.2 i hi) with eq | old | cover
    · exact (ne eq).elim
    · exact (t ⟨_,old,pg i hi⟩).elim
    · exact cover
  exfalso
  have must : ∀ i : ℕ, i+2 < P.len → P.edge i = r ∨ P.edge (i+2) = r := by
    intro i hi
    by_cases eq : P.edge i = r
    · exact Or.inl eq
    right
    by_contra ne
    exact bridgeInCopy h hc k (si.straight k) pg t hi
      (cov i (by omega) eq) (cov _ hi ne)
  have unique : ∀ i j, i < j → j < P.len → P.edge i = r → P.edge j = r → False :=
    fun i j lt up f w => si.edges k lt up (f.trans w.symm)
  rcases must 0 (by omega) with e | e <;> rcases must 4 (by omega) with f | f
  · exact unique 0 4 (by omega) (by omega) e f
  · exact unique 0 6 (by omega) (by omega) e f
  · exact unique 2 4 (by omega) (by omega) e f
  · exact unique 2 6 (by omega) (by omega) e f

end

section
variable {A} {P : Route G} {a b : Node G} {H : Region G}

theorem addAlong (h : Laws A) (hc : ClosedRegion A H) (ha : a ∈ H.nodes)
    (k : Links A P a b) :
    ∃ J, ClosedRegion A J ∧ H.nodes ⊆ J.nodes ∧ b ∈ J.nodes := by
  rw [← k.2.1]
  suffices aux : ∀ i ≤ P.len, ∃ J, ClosedRegion A J ∧ H.nodes ⊆ J.nodes ∧
      P.node i ∈ J.nodes from aux _ le_rfl
  intro i
  induction i with
  | zero =>
    intro _
    rw [k.1]
    exact ⟨H,hc,fun _ m => m,ha⟩
  | succ i ih =>
    intro hi
    obtain ⟨J, hj, sub, mem⟩ := ih (by omega)
    obtain ⟨u,e,f⟩ := k.2.2 i hi
    rw [e] at mem
    obtain ⟨K, ad⟩ := makeAdds A J (P.edge i)
    rw [f]
    exact ⟨K, ad.closed h hj mem, fun _ m => ad.node (sub m),
      ad.ends ((ad.1 _).mpr (Or.inl rfl)) _⟩

theorem closedPoint (A : Frame G) (u : Bool) (r : G) :
    ClosedRegion A ⟨{line A u r},∅⟩ := by
  classical
  let c := line A u r
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a ha
    exact ⟨u,r,Finset.mem_singleton.mp ha⟩
  · intro s hs
    exact (Finset.notMem_empty _ hs).elim
  · intro a ha b hb
    have eq : a = b := (Finset.mem_singleton.mp ha).trans (Finset.mem_singleton.mp hb).symm
    subst b
    exact ⟨_, linksStay A a, fun _ _ => ha, passStay⟩
  · intro g P a b _ _ len ins
    exact (Finset.notMem_empty _ (ins.2 0 (by omega))).elim

variable (A) in
theorem enclose (h : Laws A) (u : Bool) (S : Finset G) :
    ∃ H, Holds A u S H := by
  classical
  suffices aux : ∃ H, Holds A u S H ∧ line A u 1 ∈ H.nodes by
    obtain ⟨H, m, _⟩ := aux
    exact ⟨H,m⟩
  induction S using Finset.induction_on with
  | empty =>
    exact ⟨_, ⟨closedPoint A u 1, fun s hs => (Finset.notMem_empty s hs).elim⟩,
      Finset.mem_singleton_self _⟩
  | @insert s S _ ih =>
    obtain ⟨H, ⟨hc, hs⟩, ha⟩ := ih
    obtain ⟨P, k⟩ := h.connected u u 1 s
    obtain ⟨J, hj, sub, m⟩ := addAlong h hc ha k
    refine ⟨J, ⟨hj, ?_⟩, sub ha⟩
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | old
    · exact m
    · exact sub (hs _ old)

end

section
variable {A} {g r : G}
theorem copyShift (hr : InCopy A g r) (d : G) : InCopy A (g*d) (r*d) := by
  obtain ⟨x,xm,rfl⟩ := hr
  exact ⟨x,xm,mul_assoc _ _ _⟩

end

section

variable {A} {P Q : Route G} {a b c : Node G} {H : Region G} {n i j : ℕ} {g r : G}

omit [Group G] in
theorem Straight.seg (st : Straight P) (hi : j ≤ P.len) : Straight (P.seg i j) := by
  intro k hk
  change k+1 < j-i at hk
  exact st (i+k) (by omega)

theorem Efficient.simple (h : Laws A) (e : Efficient A P n) (hn : n ≤ 8000)
    (k : Links A P a b) (st : Straight P) : SimplePath P := by
  intro i j lt up eq
  have l := k.seg (i := i) (by omega) up
  rw [← eq] at l
  obtain ⟨g, x, y, lo, hi, same, W, w, size, sub⟩ :=
    h.longArc _ _ l (by change 0 < j-i; omega) (st.seg up)
  change y ≤ j-i at hi
  have arc : Arc A g P (i+x) (i+y) := by
    intro m left right
    have u := same (m-i) (by omega) (by omega)
    change InCopy A g (P.edge (i+(m-i))) at u
    rw [show i+(m-i) = m by omega] at u
    exact u
  have := e g _ _ (by omega) (by omega) arc W w sub
  omega

omit [Group G] in
theorem SimplePath.card (si : SimplePath P) (ins : Inside H P) :
    P.len < H.nodes.card := by
  have sub : Set.MapsTo P.node (↑(Finset.range (P.len+1)) : Set ℕ) (↑H.nodes) := by
    intro i hi
    exact ins.1 i (by have := Finset.mem_range.mp hi; omega)
  have inj : Set.InjOn P.node (↑(Finset.range (P.len+1)) : Set ℕ) := by
    intro i hi j hj eq
    have x := Finset.mem_range.mp hi
    have y := Finset.mem_range.mp hj
    by_cases l : i < j
    · exact (si i j l (by omega) eq).elim
    by_cases m : j < i
    · exact (si j i m (by omega) eq.symm).elim
    omega
  have t := Finset.card_le_card_of_injOn P.node sub inj
  rw [Finset.card_range] at t
  exact t

def AfterEff (A : Frame G) (P : Route G) (n : ℕ) : Prop :=
  ∀ g i j, i ≤ j → n ≤ j → j ≤ P.len → Arc A g P i j →
    ∀ Q, Links A Q (P.node i) (P.node j) → Pass (InCopy A g) Q → j-i ≤ Q.len + 100

structure Tracked (A : Frame G) (H : Region G) (P : Route G) (n : ℕ) : Prop where
  links : Links A P (P.node 0) (P.node P.len)
  ins : Inside H P
  st : Straight P
  eff : Efficient A P 200
  fresh : AfterEff A P n
  barrier : ∀ g i, i ≤ P.len → Arc A g P i P.len → n ≤ i

theorem Tracked.le (t : Tracked A H P n) : n ≤ P.len :=
  t.barrier 1 _ le_rfl (fun _ x y => by omega)

theorem noLeafStep (hc : ClosedRegion A H) (hm : 2 ≤ H.nodes.card)
    (hl : ¬ HasLeaf A H) (ha : a ∈ H.nodes) (r : G) :
    ∃ s ∈ H.edges, s ≠ r ∧ ∃ b, Stroke A a b s := by
  obtain ⟨x, hx, y, hy, ne⟩ := Finset.one_lt_card.mp hm
  have other : ∃ b ∈ H.nodes, a ≠ b := by
    by_cases e : a = x
    · exact ⟨y,hy,e.symm ▸ ne⟩
    · exact ⟨x,hx,e⟩
  obtain ⟨b, hb, ab⟩ := other
  obtain ⟨Q,k,w⟩ := hc.2.2.1 _ ha _ hb
  have pos : 0 < Q.len := by
    by_contra e
    have l := k.2.1
    rw [show Q.len = 0 by omega, k.1] at l
    exact ab l
  have m := w.2 0 pos
  have first := k.2.2 0 pos
  rw [k.1] at first
  by_cases e : Q.edge 0 = r
  · obtain ⟨u, hu, _⟩ := first
    by_contra no
    apply hl
    refine ⟨a,ha,Q.edge 0,m,?_,?_⟩
    · rw [hu]
      rfl
    intro s hs he
    by_contra diff
    apply no
    exact ⟨s,hs,by rw [← e]; exact diff,_,a.1,he,rfl⟩
  exact ⟨_,m,e,_,first⟩

def AtLimit (A : Frame G) (P : Route G) : Prop :=
  ∃ i, i+100 ≤ P.len ∧ ∃ g, Arc A g P i P.len

theorem Tracked.tick (t : Tracked A H P n) (hc : ClosedRegion A H)
    (hm : 2 ≤ H.nodes.card) (hl : ¬ HasLeaf A H) (small : ¬ AtLimit A P) :
    ∃ Q, Tracked A H Q n ∧ Q.len = P.len+1 := by
  obtain ⟨s,hs,ne,b,step⟩ := noLeafStep hc hm hl (t.ins.1 P.len le_rfl) (P.edge (P.len-1))
  let B := Route.one (P.node P.len) b s
  have bl : B.len = 1 := rfl
  have path : Links A B (P.node P.len) b := step.one
  have k := t.links.chain path
  have size : (P.chain B).len = P.len+1 := rfl
  have short : ∀ g i, i ≤ (P.chain B).len → Arc A g (P.chain B) i (P.chain B).len →
      n ≤ i ∧ (P.chain B).len-i ≤ 100 := by
    intro g i hi arc
    by_cases a : i ≤ P.len
    · have left := chainArcL arc
      rw [show min (P.chain B).len P.len = P.len by omega] at left
      refine ⟨t.barrier _ _ a left, ?_⟩
      by_contra big
      exact small ⟨i,by omega,g,left⟩
    · have := t.le
      omega
  refine ⟨_, ⟨⟨rfl,rfl,k.2.2⟩, insideFromPass hc (t.ins.1 0 (by omega)) k
    (Pass.chain t.ins.2 (show Pass (fun r => r ∈ H.edges) B from fun _ _ => hs)),
    joinStraight t.st (by intro i hi; rw [bl] at hi; omega) (fun _ _ => ne.symm),
    ?_, ?_, fun g i hi arc => (short g i hi arc).1⟩, size⟩
  · intro g i j lo hi arc W w sub
    by_cases up : j ≤ P.len
    · have left := chainArcL arc
      rw [show min j P.len = j by omega] at left
      rw [Route.chain_left t.links path (by omega), Route.chain_left t.links path up] at w
      exact t.eff _ _ _ lo up left _ w sub
    rw [show j = (P.chain B).len by omega] at arc
    have := (short g i (by omega) arc).2
    omega
  · intro g i j lo low hi arc W w sub
    by_cases up : j ≤ P.len
    · have left := chainArcL arc
      rw [show min j P.len = j by omega] at left
      rw [Route.chain_left t.links path (by omega), Route.chain_left t.links path up] at w
      exact t.fresh _ _ _ lo low up left _ w sub
    rw [show j = (P.chain B).len by omega] at arc
    have := (short g i (by omega) arc).2
    omega

end

section
variable {A} {P Q : Route G} {a b c : Node G} {H : Region G} {n i j : ℕ} {g r : G}

theorem Tracked.cut (t : Tracked A H P n) (lo : n ≤ i) (hi : i ≤ P.len) :
    Efficient A (P.seg 0 i) 200 ∧ AfterEff A (P.seg 0 i) (P.seg 0 i).len := by
  constructor
  · intro f x y l u arc W w sub
    change y ≤ i-0 at u
    simp only [Route.seg, Nat.zero_add] at w
    exact t.eff f x y l (by omega) (fun m left right => by
      simpa only [Route.seg,Nat.zero_add] using arc m left right) W w sub
  · intro f x y l m u arc W w sub
    change i-0 ≤ y at m
    change y ≤ i-0 at u
    simp only [Route.seg, Nat.zero_add] at w
    exact t.fresh f x y l (by omega) (by omega) (fun z left right => by
      simpa only [Route.seg,Nat.zero_add] using arc z left right) W w sub

theorem trackJoin (p : Links A P a b) (q : Links A Q b c)
    (e : Efficient A P 200) (last : AfterEff A P P.len) (f : Efficient A Q 5)
    (cut : ∀ d i j, i < P.len → P.len+2 ≤ j → j ≤ P.len+Q.len →
      Arc A d (P.chain Q) i j → False) :
    Efficient A (P.chain Q) 200 ∧ AfterEff A (P.chain Q) (P.len+2) := by
  have after : AfterEff A (P.chain Q) (P.len+2) := by
    intro d i j lo mid hi arc W w sub
    change j ≤ P.len+Q.len at hi
    have low : P.len ≤ i := by
      by_contra no
      exact cut d i j (by omega) mid hi arc
    rw [Route.chain_right P Q low, Route.chain_right P Q (by omega)] at w
    have := f _ _ _ (by omega) (by omega) (chainArcR arc) _ w sub
    omega
  refine ⟨?_,after⟩
  intro d i j lo hi arc W w sub
  by_cases late : P.len+2 ≤ j
  · have := after _ _ _ lo late hi arc _ w sub
    omega
  by_cases early : j ≤ P.len
  · have left := chainArcL arc
    rw [show min j P.len = j by omega] at left
    rw [Route.chain_left p q (by omega), Route.chain_left p q early] at w
    exact e _ _ _ lo early left _ w sub
  by_cases small : P.len ≤ i
  · omega
  change j ≤ P.len+Q.len at hi
  have left := chainArcL arc
  have right := chainArcR arc
  rw [show min j P.len = P.len by omega] at left
  rw [show i-P.len = 0 by omega] at right
  rw [Route.chain_left p q (by omega), Route.chain_right P Q (by omega)] at w
  have back := (q.seg (i := 0) (j := j-P.len) (by omega) (by omega)).back
  rw [q.1,← p.2.1] at back
  have d1 := last _ _ _ (by omega) le_rfl le_rfl left _ (w.chain back) (sub.chain (arcPass right).back)
  change P.len-i ≤ W.len+(j-P.len-0)+100 at d1
  omega

theorem restartWalk (h : Laws A) (hc : ClosedRegion A H) (ha : a ∈ H.nodes)
    (p : Links A P a b) (q : Links A Q b c)
    (st : Straight P) (mem : Pass (fun r => r ∈ H.edges) P)
    (e : Efficient A P 200) (last : AfterEff A P P.len)
    (outside : 0 < P.len → ¬ InCopy A g (P.edge (P.len-1)))
    (t : Tight A (InCopy A g) Q) (size : 5 ≤ Q.len) (allG : FullCopy A H g)
    {z : Node G} (step : Stroke A c z r) (mr : r ∈ H.edges) (no : ¬ InCopy A g r) :
    ∃ W, Tracked A H W (P.len+2) := by
  let B := Q.chain (Route.one c z r)
  have bl : B.len = Q.len+1 := rfl
  have path : Links A B b z := q.chain step.one
  have k := p.chain path
  have num : (P.chain B).len = P.len+B.len := rfl
  have front : ∀ i < Q.len, InCopy A g (B.edge i) := by
    intro i hi
    simpa [B,Route.chain,hi] using t.1 i hi
  obtain ⟨f,s⟩ := armBarrier h q t no step
  have str : Straight (P.chain B) := by
    apply joinStraight st s
    intro pos _ eq
    apply outside pos
    rw [eq]
    exact front 0 (by omega)
  have cut : ∀ d i j, i < P.len → P.len+2 ≤ j → j ≤ P.len+B.len →
      Arc A d (P.chain B) i j → False := by
    intro d i j lo hi _ arc
    have aux := chainArcR arc
    have eq := copyAt h path s (g := d) (d := g) (i := 0) (by omega)
      (aux 0 (by omega) (by omega)) (aux 1 (by omega) (by omega))
      (front 0 (by omega)) (front 1 (by omega))
    subst d
    exact outside (by omega) (chainArcL arc (P.len-1) (by omega) (by omega))
  obtain ⟨eff,fresh⟩ := trackJoin p path e last f cut
  have mb : Pass (fun s => s ∈ H.edges) B :=
    Pass.chain (P := Q) (Q := Route.one c z r) (fun i hi => allG _ (t.1 i hi))
      (fun _ _ => mr)
  refine ⟨_, ⟨rfl,rfl,k.2.2⟩, insideFromPass hc ha k (mem.chain mb),
    str,eff,fresh,?_⟩
  intro d i hi arc
  by_contra bad
  have aux := chainArcR arc
  have eq := copyAt h path s (g := d) (d := g) (i := 2) (by omega)
    (aux 2 (by omega) (by omega)) (aux 3 (by omega) (by omega))
    (front 2 (by omega)) (front 3 (by omega))
  subst d
  have lastB : B.edge Q.len = r := by simp [B,Route.chain,Route.one]
  apply no
  rw [← lastB]
  exact aux Q.len (by omega) (by omega)

end

section
variable {A} {P : Route G} {a b : Node G} {H : Region G} {n i : ℕ} {g r : G}

theorem fullOnTrack (h : Laws A) (hc : ClosedRegion A H)
    (t : Tracked A H P n) (hi : i+100 ≤ P.len) (arc : Arc A g P i P.len) :
    FullCopy A H g := by
  have si := t.eff.simple h (by omega) t.links t.st
  have k := t.links.seg (i := i) (by omega) hi
  have w : Pass (fun s => s ∈ H.edges) (P.seg i (i+100)) :=
    Pass.seg t.ins.2 hi
  apply hc.2.2.2 g _ _ _ k _ _ (insideFromPass hc (t.ins.1 i (by omega)) k w)
  · intro x hx
    change x < i+100-i at hx
    exact arc (i+x) (by omega) (by omega)
  · intro x y lt up
    change y ≤ i+100-i at up
    exact si (i+x) (i+y) (by omega) (by omega)
  · change i+100-i = 100
    omega

theorem escapeCopy (h : Laws A) (full : FullCopy A H g)
    (start : InCopy A g r) {u : Bool} (eq : a = line A u r)
    (no : ¬ Peripheral A H g a) :
    ∃ Q c, Links A Q a c ∧ Tight A (InCopy A g) Q ∧ 5 ≤ Q.len ∧
      ∃ z s, Stroke A c z s ∧ s ∈ H.edges ∧ ¬ InCopy A g s := by
  have ex : ∃ s ∈ H.edges, ¬ InCopy A g s ∧ ∃ v,
      (∃ w, InCopy A g w ∧ line A v w = line A v s) ∧ ¬ ShortTo A a (line A v s) 4 := by
    by_contra bad
    apply no
    refine ⟨full,⟨r,start,?_⟩,?_⟩
    · rw [eq]
      rfl
    intro s m e v adj
    by_contra far
    exact bad ⟨s,m,e,v,adj,far⟩
  obtain ⟨s,sm,se,v,⟨w,wg,ew⟩,far⟩ := ex
  obtain ⟨Q,k,t⟩ := pickTight (pinConnect h start wg u v)
  rw [← eq,ew] at k
  have big : 5 ≤ Q.len := by
    by_contra small
    exact far ⟨Q,k,by omega⟩
  exact ⟨Q,_,k,t,big,line A (!v) s,s,⟨v,rfl,rfl⟩,sm,se⟩

theorem Tracked.advance (h : Laws A) (hc : ClosedRegion A H)
    (t : Tracked A H P n) (lim : AtLimit A P)
    (no : ¬ ∃ g p, Peripheral A H g p) :
    ∃ m, n < m ∧ ∃ Q, Tracked A H Q m := by
  classical
  let i := Nat.find lim
  obtain ⟨hi,g,arc⟩ : i+100 ≤ P.len ∧ ∃ g, Arc A g P i P.len := Nat.find_spec lim
  have lo := t.barrier _ i (by omega) arc
  have full := fullOnTrack h hc t hi arc
  obtain ⟨u,eq,_⟩ := t.links.2.2 i (by omega)
  obtain ⟨Q,c,q,qt,sz,z,s,st,sm,se⟩ := escapeCopy h full
    (arc i le_rfl (by omega)) eq (fun per => no ⟨_,_,per⟩)
  have up : i ≤ P.len := by omega
  have path := t.links.seg (i := 0) (by omega) up
  have out : 0 < (P.seg 0 i).len → ¬ InCopy A g ((P.seg 0 i).edge ((P.seg 0 i).len-1)) := by
    simp only [Route.seg,Nat.zero_add,Nat.sub_zero]
    intro pos mem
    apply Nat.find_min lim (m := i-1) (by change i-1 < i; omega)
    refine ⟨by omega,g,?_⟩
    intro x l u
    by_cases e : x = i-1
    · rw [e]
      exact mem
    exact arc x (by omega) u
  obtain ⟨e,f⟩ := t.cut lo up
  exact ⟨(P.seg 0 i).len+2,by change n < i-0+2; omega,
    restartWalk h hc (t.ins.1 0 (by omega)) path q (t.st.seg up)
      (Pass.seg t.ins.2 up) e f out qt sz full st sm se⟩

theorem boundedMax {U : ℕ → Prop} (ex : ∃ n, U n) {N : ℕ}
    (bound : ∀ n, U n → n ≤ N) : ∃ n, U n ∧ ∀ m, U m → m ≤ n := by
  classical
  have d : ∃ i, ∃ n, U n ∧ N-n = i := by
    obtain ⟨n,un⟩ := ex
    exact ⟨_,n,un,rfl⟩
  obtain ⟨n,un,eq⟩ := Nat.find_spec d
  refine ⟨n,un,?_⟩
  intro m um
  have le := Nat.find_min' d (m := N-m) ⟨m,um,rfl⟩
  have := bound m um
  omega

variable (A) in
theorem peripheralCopy (h : Laws A) {H : Region G} (hc : ClosedRegion A H)
    (hm : 2 ≤ H.nodes.card) (hl : ¬ HasLeaf A H) : ∃ g p, Peripheral A H g p := by
  by_contra no
  have start : ∃ n, ∃ P, Tracked A H P n := by
    obtain ⟨a,ha,_⟩ := Finset.one_lt_card.mp hm
    refine ⟨0,Route.stay a,linksStay A a,⟨fun _ _ => ha,passStay⟩,?_,?_,?_,?_⟩
    · intro i hi
      change i+1 < 0 at hi
      omega
    · intro d i j lo hi _ Q _ _
      change j ≤ 0 at hi
      omega
    · intro d i j lo _ hi _ Q _ _
      change j ≤ 0 at hi
      omega
    · intro d i _ _
      omega
  have bound : ∀ n P, Tracked A H P n → P.len < H.nodes.card := by
    intro n P t
    exact (t.eff.simple h (by omega) t.links t.st).card t.ins
  obtain ⟨n,⟨P,t⟩,maxn⟩ := boundedMax start (N := H.nodes.card) (by
    rintro n ⟨P,t⟩
    have := bound n P t
    have := t.le
    omega)
  have ex : ∃ l, ∃ Q, Tracked A H Q n ∧ Q.len = l := ⟨_,P,t,rfl⟩
  obtain ⟨l,⟨Q,q,eq⟩,maxl⟩ := boundedMax ex (N := H.nodes.card) (by
    rintro l ⟨W,w,rfl⟩
    have := bound n W w
    omega)
  by_cases lim : AtLimit A Q
  · obtain ⟨m,big,yes⟩ := q.advance h hc lim no
    have := maxn m yes
    omega
  · obtain ⟨W,w,len⟩ := q.tick hc hm hl lim
    have := maxl W.len ⟨W,w,rfl⟩
    omega

end

section

theorem minimalExists (h : Laws A) {R S : Finset G} (bad : Bad R S) :
    ∃ u D F H K, MinimalPair A u D F H K := by
  classical
  have ex : ∃ n, ∃ u D F H K, Bad D F ∧ Holds A u D H ∧ Holds A u F K ∧
      H.edges.card + K.edges.card = n := by
    obtain ⟨H,hr⟩ := enclose A h false R
    obtain ⟨K,hs⟩ := enclose A h false S
    exact ⟨_,false,R,S,H,K,bad,hr,hs,rfl⟩
  obtain ⟨u,D,F,H,K,b,m,l,e⟩ := Nat.find_spec ex
  refine ⟨u,D,F,H,K,b,m,l,?_⟩
  intro v X Y J M t x y
  rw [e]
  exact Nat.find_min' ex ⟨v,X,Y,J,M,t,x,y,rfl⟩

theorem minimalSwap {u : Bool} {R S : Finset G} {H K : Region G}
    (m : MinimalPair A u R S H K) : MinimalPair A u S R K H := by
  obtain ⟨⟨hr,hs,b⟩,x,y,z⟩ := m
  refine ⟨⟨hs,hr,?_⟩,y,x,?_⟩
  · intro s sm r rm
    obtain ⟨g,ne,r',s'⟩ := b r rm s sm
    exact ⟨g,ne,s',r'⟩
  · intro v D F J M t k l
    have := z v D F J M t k l
    omega

variable {A} {P Q : Route G} {a b c : Node G} {H K : Region G} {u v : Bool}
    {r s g d : G} {R S : Finset G}

theorem linePower (A : Frame G) (u : Bool) (r : G) (n : ℤ) :
    line A u (A.gen u ^ n * r) = line A u r := by
  unfold line
  congr 1
  ext s
  constructor
  · rintro ⟨m,rfl⟩
    exact ⟨m+n, by rw [zpow_add,mul_assoc]⟩
  · rintro ⟨m,rfl⟩
    exact ⟨m-n, by rw [← mul_assoc,← zpow_add,sub_add_cancel]⟩

theorem onLine (e : line A u r = line A u s) : ∃ n : ℤ, r = A.gen u ^ n * s := by
  change r ∈ (line A u s).2
  rw [← e]
  exact ⟨0,by rw [zpow_zero,one_mul]⟩

theorem powerUnique (h : Laws A) {i j : ℤ}
    (e : A.gen u ^ i * r = A.gen u ^ j * r) : i = j :=
  h.injective u (mul_right_cancel e)

def Mark (A : Frame G) (u : Bool) (R : Finset G) (a : Node G) :=
  ∃ r ∈ R, a = line A u r

def Tip (A : Frame G) (u : Bool) (R : Finset G) (r : G) (pos : Bool) : Prop :=
  r ∈ R ∧ ∀ i : ℤ, A.gen u ^ i * r ∈ R → if pos then 0 ≤ i else i ≤ 0

theorem tipExists (h : Laws A) (m : Mark A u R a) (pos : Bool) :
    ∃ r, a = line A u r ∧ Tip A u R r pos := by
  classical
  obtain ⟨x,hx,rfl⟩ := m
  let T := R.filter (fun r => line A u r = line A u x)
  have tx : x ∈ T := Finset.mem_filter.mpr ⟨hx,rfl⟩
  have ex : ∀ r, ∃ i : ℤ, r ∈ T → r = A.gen u ^ i * x := by
    intro r
    by_cases ok : r ∈ T
    · obtain ⟨n,e⟩ := onLine (Finset.mem_filter.mp ok).2
      exact ⟨n,fun _ => e⟩
    · exact ⟨0,fun k => (ok k).elim⟩
  choose f hf using ex
  obtain ⟨r,hr,le⟩ := T.exists_min_image (fun x => if pos then f x else -f x) ⟨x,tx⟩
  obtain ⟨mem,eq⟩ := Finset.mem_filter.mp hr
  refine ⟨r,eq.symm,mem,?_⟩
  intro i hi
  have ok : A.gen u ^ i * r ∈ T := Finset.mem_filter.mpr ⟨hi,(linePower A u r i).trans eq⟩
  have w := hf _ ok
  have e : i + f r = f (A.gen u ^ i * r) := by
    apply powerUnique h (u := u) (r := x)
    rw [zpow_add,mul_assoc,← hf r hr]
    exact w
  have q := le _ ok
  cases pos <;> simp only [Bool.false_eq_true, if_false, if_true] at q ⊢ <;> omega

theorem offLine (bad : Bad R S) (hr : Tip A u R r true) (hs : Tip A u S s false) :
    ∃ g, g*r ∈ R ∧ g*s ∈ S ∧ line A u r ≠ line A u (g*r) ∧
      line A u s ≠ line A u (g*s) := by
  obtain ⟨g,ne,x,y⟩ := bad.2.2 r hr.1 s hs.1
  have imp : ∀ i : ℤ, g = A.gen u ^ i → False := by
    intro i e
    rw [e] at x y
    have l : 0 ≤ i := hr.2 i x
    have z : i ≤ 0 := hs.2 i y
    exact ne (by rw [e,show i = 0 by omega,zpow_zero])
  refine ⟨g,x,y,?_,?_⟩
  · intro e
    obtain ⟨i,eq⟩ := onLine e.symm
    exact imp i (mul_right_cancel eq)
  · intro e
    obtain ⟨i,eq⟩ := onLine e.symm
    exact imp i (mul_right_cancel eq)

theorem twoMarked (h : Laws A) (bad : Bad R S) (hr : Holds A u R H) :
    2 ≤ H.nodes.card := by
  obtain ⟨r,rm⟩ := bad.1
  obtain ⟨s,sm⟩ := bad.2.1
  obtain ⟨x,_,xt⟩ := tipExists h (u := u) (R := R) (a := line A u r) ⟨r,rm,rfl⟩ true
  obtain ⟨y,_,yt⟩ := tipExists h (u := u) (R := S) (a := line A u s) ⟨s,sm,rfl⟩ false
  obtain ⟨g,gm,_,ne,_⟩ := offLine bad xt yt
  exact Finset.one_lt_card.mpr ⟨_,hr.2 _ xt.1,_,hr.2 _ gm,ne⟩

theorem shiftedBad (bad : Bad R S) (g : G) [DecidableEq G] :
    Bad (R.image (fun r => g*r)) (S.image (fun s => g*s)) := by
  refine ⟨bad.1.image _,bad.2.1.image _,?_⟩
  intro r hr s hs
  obtain ⟨x,xm,rfl⟩ := Finset.mem_image.mp hr
  obtain ⟨y,ym,rfl⟩ := Finset.mem_image.mp hs
  obtain ⟨z,ne,l,k⟩ := bad.2.2 _ xm _ ym
  refine ⟨g*z*g⁻¹,?_,?_,?_⟩
  · intro eq
    have e := congrArg (fun a => a * g) eq
    change g*z*g⁻¹*g = 1*g at e
    rw [inv_mul_cancel_right,one_mul] at e
    exact ne (mul_left_cancel (a := g) (by rw [e,mul_one]))
  · rw [mul_assoc,inv_mul_cancel_left,mul_assoc]
    exact Finset.mem_image_of_mem _ l
  · rw [mul_assoc,inv_mul_cancel_left,mul_assoc]
    exact Finset.mem_image_of_mem _ k

abbrev Shortest (A : Frame G) (P : Route G) := Tight A (fun _ => True) P

theorem shortestExists (h : Laws A) (u v : Bool) (r s : G) :
    ∃ P, Links A P (line A u r) (line A v s) ∧ Shortest A P := by
  obtain ⟨P,k⟩ := h.connected u v r s
  exact pickTight ⟨P,k,fun _ _ => trivial⟩

theorem moveBack (a : Node G) (g : G) : moveNode g⁻¹ (moveNode g a) = a := by
  rcases a with ⟨u,z⟩
  unfold moveNode
  congr 1
  ext s
  constructor
  · rintro ⟨_,⟨r,hr,rfl⟩,rfl⟩
    rw [mul_inv_cancel_right]
    exact hr
  · intro hs
    exact ⟨_,⟨s,hs,rfl⟩,(mul_inv_cancel_right _ _).symm⟩

theorem shortestShift (k : Links A P a b) (t : Shortest A P) (d : G) :
    Shortest A (P.shift d) := by
  refine ⟨fun _ _ => trivial,?_⟩
  intro Q q _
  rw [(k.shift d).1,(k.shift d).2.1] at q
  have path := q.shift d⁻¹
  rw [moveBack, moveBack, ← k.1, ← k.2.1] at path
  exact t.2 (Q.shift d⁻¹) path (fun _ _ => trivial)

theorem Links.positive (k : Links A P a b) (e : a ≠ b) : 0 < P.len := by
  by_contra bad
  exact e (k.1.symm.trans ((congrArg P.node (by omega : 0 = P.len)).trans k.2.1))

theorem Stroke.first (k : Stroke A a b r) : a = line A a.1 r := by
  obtain ⟨v,rfl,_⟩ := k
  rfl

theorem Stroke.second (k : Stroke A a b r) : b = line A b.1 r := k.symm.first

theorem Stroke.next (k : Stroke A a b r) (eq : a = line A u s) : b = line A (!u) r := by
  obtain ⟨v,e,f⟩ := k
  have d : v = u := congrArg Prod.fst (e.symm.trans eq)
  rw [f,d]

end
section
variable {A} {P Q : Route G} {a b c : Node G} {H K : Region G} {u v : Bool}
    {r s g d : G} {R S : Finset G} {U : Node G → Prop}

def AtCopy (A : Frame G) (g : G) (a : Node G) : Prop :=
  ∃ r, InCopy A g r ∧ a = line A a.1 r

theorem copyLine (hr : InCopy A g r) (u : Bool) : AtCopy A g (line A u r) :=
  ⟨r,hr,rfl⟩

theorem AtCopy.mem (x : AtCopy A g a) (hc : ClosedRegion A H)
    (full : FullCopy A H g) : a ∈ H.nodes := by
  obtain ⟨r,hr,eq⟩ := x
  exact eq.symm ▸ hc.2.1 _ (full _ hr) _

theorem otherPin (h : Laws A) (hr : InCopy A g r) (u : Bool) :
    ∃ s, InCopy A g s ∧ line A u s = line A u r ∧ s ≠ r := by
  obtain ⟨p,hp,rfl⟩ := hr
  have ex : ∃ q n, Runs A u p q n := by
    cases u with
    | false => exact (h.row p hp).1
    | true =>
      obtain ⟨q,n,k,_⟩ := h.column p hp
      exact ⟨q,n,k⟩
  obtain ⟨q,n,_,hq,nz,eq⟩ := ex
  refine ⟨q*g,⟨q,hq,rfl⟩,?_,?_⟩
  · rw [eq,mul_assoc,linePower]
  · intro e
    apply nz
    apply powerUnique h (u := u) (r := p)
    rw [← eq,zpow_zero,one_mul]
    exact mul_right_cancel e

def LeafAt (A : Frame G) (H : Region G) (a : Node G) (r : G) :=
  a ∈ H.nodes ∧ r ∈ H.edges ∧ a = line A a.1 r ∧
    ∀ s ∈ H.edges, a = line A a.1 s → s = r

theorem LeafAt.out (leaf : LeafAt A H a r) (h : Laws A)
    (full : FullCopy A H g) : ¬ AtCopy A g a := by
  rintro ⟨s,sg,e⟩
  obtain ⟨x,xg,k,ne⟩ := otherPin h sg a.1
  exact ne ((leaf.2.2.2 x (full x xg) (e.trans k.symm)).trans
    (leaf.2.2.2 s (full s sg) e).symm)

def Keeps (A : Frame G) (H : Region G) (U : Node G → Prop) (r : G) : Prop :=
  r ∈ H.edges ∧ ∀ u, U (line A u r)

theorem keepPath (k : Links A P a b) (w : Inside H P)
    (ok : ∀ i ≤ P.len, U (P.node i)) : Pass (Keeps A H U) P := by
  intro i hi
  refine ⟨w.2 i hi,?_⟩
  intro v
  obtain ⟨u,l,m⟩ := k.2.2 i hi
  by_cases e : u = v
  · rw [← e,← l]
    exact ok _ (by omega)
  · have eq : (!u) = v := by cases u <;> cases v <;> first | rfl | contradiction
    rw [← eq,← m]
    exact ok _ (by omega)

theorem shrink (hc : ClosedRegion A H)
    (less : ∃ r ∈ H.edges, ∃ u, ¬ U (line A u r))
    (connected : ∀ a ∈ H.nodes, U a → ∀ b ∈ H.nodes, U b →
      ∃ P, Links A P a b ∧ Pass (Keeps A H U) P)
    (shut : ∀ g, FullCopy A H g → ∀ P a b, Links A P a b → SimplePath P → P.len = 100 →
      U a → U b → Pass (InCopy A g) P → ∀ c, AtCopy A g c → U c) :
    ∃ J, ClosedRegion A J ∧ J.edges.card < H.edges.card ∧
      ∀ a ∈ H.nodes, U a → a ∈ J.nodes := by
  classical
  let J : Region G := ⟨H.nodes.filter U,H.edges.filter (Keeps A H U)⟩
  have keep : ∀ a ∈ H.nodes, U a → a ∈ J.nodes := fun _ m x => Finset.mem_filter.mpr ⟨m,x⟩
  have get : ∀ a ∈ J.nodes, a ∈ H.nodes ∧ U a := fun _ m => Finset.mem_filter.mp m
  have kept : ∀ s ∈ J.edges, Keeps A H U s := fun _ m => (Finset.mem_filter.mp m).2
  have ends : ∀ s ∈ J.edges, ∀ u, line A u s ∈ J.nodes :=
    fun s m u => keep _ (hc.2.1 _ (kept s m).1 _) ((kept s m).2 u)
  refine ⟨J,⟨fun a m => hc.1 _ (get a m).1,ends,?_,?_⟩,?_,keep⟩
  · intro a ha b hb
    obtain ⟨P,k,w⟩ := connected a (get a ha).1 (get a ha).2 b (get b hb).1 (get b hb).2
    have pass : Pass (fun s => s ∈ J.edges) P :=
      fun i hi => Finset.mem_filter.mpr ⟨(w i hi).1,w i hi⟩
    refine ⟨P,k,?_,pass⟩
    intro i hi
    cases i with
    | zero => rw [k.1]; exact ha
    | succ i =>
      obtain ⟨v,_,e⟩ := k.2.2 i hi
      rw [e]
      exact ends _ (pass _ hi) _
  · intro g P a b k si len ins allG
    have old : Inside H P :=
      ⟨fun i hi => (get _ (ins.1 i hi)).1,fun i hi => (kept _ (ins.2 i hi)).1⟩
    have full := hc.2.2.2 g P a b k si len old allG
    have x := (get _ (ins.1 0 (by omega))).2
    have y := (get _ (ins.1 P.len le_rfl)).2
    rw [k.1] at x
    rw [k.2.1] at y
    intro r rg
    exact Finset.mem_filter.mpr ⟨full r rg,full r rg,
      fun u => shut g full P a b k si len x y allG _ (copyLine rg u)⟩
  · obtain ⟨s,sm,u,no⟩ := less
    apply Finset.card_lt_card
    apply (Finset.ssubset_iff_of_subset (show J.edges ⊆ H.edges from
      fun _ m => (kept _ m).1)).mpr
    exact ⟨s,sm,fun mem => no ((kept _ mem).2 u)⟩

theorem trimLeaf (h : Laws A) (hc : ClosedRegion A H) (leaf : LeafAt A H a r) :
    ∃ J, ClosedRegion A J ∧ J.edges.card < H.edges.card ∧
      ∀ b ∈ H.nodes, b ≠ a → b ∈ J.nodes := by
  apply shrink (U := fun b => b ≠ a) hc
  · exact ⟨r,leaf.2.1,a.1,fun diff => diff leaf.2.2.1.symm⟩
  · intro b hb ba c hc' ca
    obtain ⟨P,k,t⟩ := pickTight (A := A) (a := b) (b := c) (U := fun x => x ∈ H.edges) (by
      obtain ⟨P,k,w⟩ := hc.2.2.1 b hb c hc'
      exact ⟨P,k,w.2⟩)
    refine ⟨P,k,keepPath k (insideFromPass hc hb k t.1) ?_⟩
    intro i hi eq
    by_cases l : i = 0
    · exact ba (by rw [← eq,l,k.1])
    by_cases m : i = P.len
    · exact ca (by rw [← eq,m,k.2.1])
    have left := (k.2.2 (i-1) (by omega)).second
    rw [show i-1+1 = i by omega,eq] at left
    have right := (k.2.2 i (by omega)).first
    rw [eq] at right
    apply t.straight k (i-1) (by omega)
    rw [show i-1+1 = i by omega,leaf.2.2.2 _ (t.1 _ (by omega)) left,
      leaf.2.2.2 _ (t.1 _ (by omega)) right]
  · intro g full _ _ _ _ _ _ _ _ _ x hx e
    subst x
    exact leaf.out h full hx

theorem leafMarked (h : Laws A) (m : MinimalPair A u R S H K)
    (leaf : LeafAt A H a r) : Mark A u R a := by
  by_contra no
  obtain ⟨J,jc,small,keep⟩ := trimLeaf h m.2.1.1 leaf
  have jr : Holds A u R J := ⟨jc,fun s sm =>
    keep _ (m.2.1.2 s sm) (fun e => no ⟨s,sm,e.symm⟩)⟩
  have := m.2.2.2 u R S J K m.1 jr m.2.2.1
  omega

end
section
variable {A} {P Q : Route G} {a b c : Node G} {H K : Region G} {u v : Bool}
    {r s g d x y : G} {R S : Finset G}

def Alone (A : Frame G) (u : Bool) (R : Finset G) (a : Node G) (r : G) : Prop :=
  r ∈ R ∧ a = line A u r ∧ ∀ x ∈ R, a = line A u x → x = r

theorem bothTips (lo : Tip A u R r true) (hi : Tip A u R r false)
    (eq : a = line A u r) : Alone A u R a r := by
  refine ⟨lo.1,eq,?_⟩
  intro x xm xe
  obtain ⟨n,e⟩ := onLine (xe.symm.trans eq)
  rw [e] at xm
  have l : 0 ≤ n := lo.2 _ xm
  have m : n ≤ 0 := hi.2 _ xm
  rw [e,show n = 0 by omega,zpow_zero,one_mul]

theorem pairTips (h : Laws A) (ma : Mark A u R a) (mb : Mark A u S b) (d : G)
    (lock : ∀ r, a = line A u r → ∀ s, b = line A u s →
      (Tip A u R r true ∧ Tip A u S s false ∨ Tip A u R r false ∧ Tip A u S s true) →
        s = r*d) :
    ∃ r, Alone A u R a r ∧ Alone A u S b (r*d) := by
  obtain ⟨r,er,rm⟩ := tipExists h ma true
  obtain ⟨x,ex,xm⟩ := tipExists h ma false
  obtain ⟨s,es,sm⟩ := tipExists h mb false
  obtain ⟨y,ey,ym⟩ := tipExists h mb true
  have se := lock r er s es (Or.inl ⟨rm,sm⟩)
  have ye := lock x ex y ey (Or.inr ⟨xm,ym⟩)
  obtain ⟨i,e⟩ := onLine (ex.symm.trans er)
  have pos : 0 ≤ i := rm.2 i (e ▸ xm.1)
  have neg : i ≤ 0 := sm.2 i (by rw [se,← mul_assoc,← e,← ye]; exact ym.1)
  rw [show i = 0 by omega,zpow_zero,one_mul] at e
  subst x
  subst y
  subst s
  exact ⟨r,bothTips rm xm er,bothTips ym sm es⟩

theorem Alone.off (m : Alone A u R a r) (ne : g ≠ 1) (gm : g*r ∈ R) :
    a ≠ line A u (g*r) := by
  intro e
  apply ne
  exact mul_right_cancel (b := r) (by rw [m.2.2 _ gm e,one_mul])

def Directs (A : Frame G) (u : Bool) (S : Finset G) (a : Node G) (s : G) : Prop :=
  a = line A u s ∧ ∀ y ∈ S, a ≠ line A u y → ∀ d : G, ∀ H : Region G,
    ClosedRegion A H → moveNode d a ∈ H.nodes → line A u (y*d) ∈ H.nodes → s*d ∈ H.edges

theorem leafDirects (h : Laws A) (ks : Holds A u S K) (ma : Mark A u S a)
    (leaf : LeafAt A K a s) : Directs A u S a s := by
  obtain ⟨x,xm,eq⟩ := ma
  subst a
  refine ⟨leaf.2.2.1,?_⟩
  intro y ym ne d H hc l m
  obtain ⟨P,p,t⟩ := shortestExists h u u x y
  have pos := p.positive ne
  have old := tightInside h ks.1 (ks.2 x xm) (ks.2 y ym) p t
  have first := (p.2.2 0 pos).first
  rw [p.1] at first
  have e := leaf.2.2.2 _ (old.2 0 pos) first
  have q := p.shift d
  rw [lineMove A u y] at q
  have w := tightInside h hc l m q (shortestShift p t d)
  rw [← e]
  exact w.2 0 pos

theorem Directs.toLeaf (dir : Directs A u S b s) (leaf : LeafAt A H a r)
    (hr : Holds A u R H) (ex : a = line A u x) (xm : x ∈ R)
    (ey : b = line A u y) (gx : g*x ∈ R) (ne : b ≠ line A u (g*y)) (gy : g*y ∈ S) :
    y = x*(r⁻¹*s) := by
  let d := y⁻¹*x
  have dy : y*d = x := mul_inv_cancel_left y x
  have start : moveNode d b = a := by rw [ey,lineMove,dy,ex]
  have stop : g*y*d = g*x := by rw [mul_assoc,dy]
  have mem := dir.2 _ gy ne d H hr.1 (by rw [start,ex]; exact hr.2 x xm)
    (by rw [stop]; exact hr.2 _ gx)
  have lineEq : a = line A u (s*d) := by
    have e := congrArg (moveNode d) dir.1
    rw [start,lineMove] at e
    exact e
  have sd := leaf.2.2.2 _ mem (by
    have au : a.1 = u := congrArg Prod.fst ex
    rw [au]; exact lineEq)
  have dr : d = s⁻¹*r := by rw [← sd,inv_mul_cancel_left]
  rw [← dy,dr,mul_assoc,mul_assoc,mul_inv_cancel_left,inv_mul_cancel,mul_one]

theorem Directs.transfer (dir : Directs A u R a r) (bad : Bad R S)
    (hk : Holds A u S K) (alone : Alone A u R a x) {z : G} (zz : z*x = r) :
    ∀ y ∈ S, z*y ∈ K.edges := by
  intro y ym
  obtain ⟨g,ne,gx,gy⟩ := bad.2.2 _ alone.1 _ ym
  let d := x⁻¹*y
  have dx : x*d = y := mul_inv_cancel_left x y
  have e := dir.2 _ gx (alone.off ne gx) d K hk.1
    (by rw [alone.2.1,lineMove,dx]; exact hk.2 _ ym)
    (by rw [mul_assoc,dx]; exact hk.2 _ gy)
  rw [← zz,mul_assoc,dx] at e
  exact e

theorem badSwap (bad : Bad R S) : Bad S R := by
  refine ⟨bad.2.1,bad.1,?_⟩
  intro s sm r rm
  obtain ⟨g,ne,gm,gs⟩ := bad.2.2 _ rm _ sm
  exact ⟨g,ne,gs,gm⟩

theorem againstLeaf (h : Laws A) (m : MinimalPair A u R S H K)
    (leaf : LeafAt A H a r) (mb : Mark A u S b) (dir : Directs A u S b s) : False := by
  classical
  have ma := leafMarked h m leaf
  have rd := leafDirects h m.2.1 ma leaf
  obtain ⟨x,xa,ya⟩ := pairTips h ma mb (r⁻¹*s) (by
    intro x ex y ey tips
    rcases tips with ⟨lo,hi⟩ | ⟨hi,lo⟩
    · obtain ⟨g,gx,gy,_,off⟩ := offLine m.1 lo hi
      exact dir.toLeaf leaf m.2.1 ex lo.1 ey gx (by rw [ey]; exact off) gy
    · obtain ⟨g,gy,gx,off,_⟩ := offLine (badSwap m.1) lo hi
      exact dir.toLeaf leaf m.2.1 ex hi.1 ey gx (by rw [ey]; exact off) gy)
  let z := r*x⁻¹
  have zx : z*x = r := inv_mul_cancel_right _ _
  have zy : z*(x*(r⁻¹*s)) = s := by rw [← mul_assoc,zx,mul_inv_cancel_left]
  have eK := rd.transfer m.1 m.2.2.1 xa zx
  have eH := dir.transfer (badSwap m.1) m.2.1 ya zy
  obtain ⟨J,jc,lt,keep⟩ := trimLeaf h m.2.1.1 leaf
  have newH : Holds A (!u) (R.image (fun q => z*q)) J := by
    refine ⟨jc,?_⟩
    intro w wm
    obtain ⟨q,qm,rfl⟩ := Finset.mem_image.mp wm
    apply keep _ (m.2.1.1.2.1 _ (eH q qm) _)
    intro eq
    have e : (!u) = u := congrArg Prod.fst (eq.trans xa.2.1)
    cases u <;> contradiction
  have newK : Holds A (!u) (S.image (fun q => z*q)) K := by
    refine ⟨m.2.2.1.1,?_⟩
    intro w wm
    obtain ⟨q,qm,rfl⟩ := Finset.mem_image.mp wm
    exact m.2.2.1.1.2.1 _ (eK q qm) _
  have := m.2.2.2 _ _ _ _ _ (shiftedBad m.1 z) newH newK
  omega

variable (A) in
theorem twoLeaves (h : Laws A) {u : Bool} {R S : Finset G} {H K : Region G}
    (m : MinimalPair A u R S H K) (r : HasLeaf A H) (s : HasLeaf A K) : False := by
  obtain ⟨a,ha,x,hx,h1,h2⟩ := r
  obtain ⟨b,hb,y,hy,k1,k2⟩ := s
  have leaf : LeafAt A K b y := ⟨hb,hy,k1,k2⟩
  have mb := leafMarked h (minimalSwap A m) leaf
  exact againstLeaf h m (a := a) (r := x) ⟨ha,hx,h1,h2⟩ mb
    (leafDirects h m.2.2.1 mb leaf)

end

section
variable {A} {P Q : Route G} {a b c : Node G} {H K : Region G} {u v : Bool}
    {r s g d : G} {R S : Finset G} {n m : ℕ}

omit [Group G] in
theorem Straight.back (st : Straight P) : Straight P.back := by
  intro i hi
  change i+1 < P.len at hi
  change P.edge (P.len-1-i) ≠ P.edge (P.len-1-(i+1))
  rw [show P.len-1-i = P.len-1-(i+1)+1 by omega]
  exact (st _ (by omega)).symm

theorem ShortTo.flip (p : ShortTo A a b n) : ShortTo A b a n := by
  obtain ⟨P,k,t⟩ := p
  exact ⟨P.back,k.back,t⟩

theorem ShortTo.add (p : ShortTo A a b n) (q : ShortTo A b c m) : ShortTo A a c (n+m) := by
  obtain ⟨P,k,t⟩ := p
  obtain ⟨Q,l,w⟩ := q
  exact ⟨_,k.chain l,by change P.len+Q.len ≤ n+m; omega⟩

theorem ShortTo.up (p : ShortTo A a b n) (le : n ≤ m) : ShortTo A a b m := by
  obtain ⟨P,k,t⟩ := p
  exact ⟨P,k,by omega⟩

theorem ShortTo.shift (p : ShortTo A a b n) (d : G) :
    ShortTo A (moveNode d a) (moveNode d b) n := by
  obtain ⟨P,k,t⟩ := p
  exact ⟨P.shift d,k.shift d,t⟩

theorem ShortTo.bound (p : ShortTo A a b n) (k : Links A P a b)
    (t : Shortest A P) : P.len ≤ n := by
  obtain ⟨Q,l,w⟩ := p
  rw [← k.1,← k.2.1] at l
  have := t.2 Q l (fun _ _ => trivial)
  omega

theorem shortSelf (A : Frame G) (a : Node G) (n : ℕ) : ShortTo A a a n :=
  ⟨_,linksStay A a,by change 0 ≤ n; omega⟩

theorem shortEdge (k : Stroke A a b r) : ShortTo A a b 1 := ⟨_,k.one,le_rfl⟩

theorem shortPart (k : Links A P a b) {i j : ℕ} (l : i ≤ j) (r : j ≤ P.len) :
    ShortTo A (P.node i) (P.node j) (j-i) := ⟨_,k.seg l r,le_rfl⟩

theorem shortStart (k : Links A P a b) {i : ℕ} (l : i ≤ P.len) :
    ShortTo A a (P.node i) i := by
  have q := k.seg (i := 0) (by omega) l
  rw [k.1] at q
  exact ⟨_,q,le_rfl⟩

theorem shortEnd (k : Links A P a b) {i : ℕ} (l : i ≤ P.len) :
    ShortTo A (P.node i) b (P.len-i) := by
  have q := k.seg (i := i) (j := P.len) l le_rfl
  rw [k.2.1] at q
  exact ⟨_,q,le_rfl⟩

theorem shortMin (h : Laws A) (p : Links A P a b) (st : Straight P)
    (small : P.len ≤ 4000) : Shortest A P := by
  suffices aux : ∀ n, ∀ (W : Route G) (x y), Links A W x y → Straight W →
      W.len ≤ 4000 → W.len = n → ∀ V, Links A V x y → Straight V → W.len ≤ V.len by
    refine ⟨fun _ _ => trivial,?_⟩
    intro V k _
    rw [p.1,p.2.1] at k
    obtain ⟨Q,q,t⟩ := pickTight (A := A) (a := a) (b := b) (U := fun _ => True)
      ⟨V,k,fun _ _ => trivial⟩
    have u := aux _ _ _ _ p st small rfl _ q (t.straight q)
    rw [← q.1,← q.2.1] at k
    have v := t.2 V k (fun _ _ => trivial)
    omega
  intro n
  induction n with
  | zero => intro W x y k _ _ e V _ _; omega
  | succ n ih =>
    intro W x y k t size e V l v
    by_contra too
    have hit : 0 < V.len ∧ W.edge 0 = V.edge 0 := by
      by_contra no
      have str : Straight (W.back.chain V) := by
        apply joinStraight t.back v
        intro _ pos eq
        apply no
        refine ⟨pos,?_⟩
        simpa [Route.back] using eq
      obtain ⟨_,i,j,ij,up,_⟩ := h.longArc _ _ (k.back.chain l)
        (by change 0 < W.len+V.len; omega) str
      change j ≤ W.len+V.len at up
      omega
    have pos : 0 < W.len := by omega
    have fe := (k.2.2 0 pos).first
    rw [k.1] at fe
    have mid := (l.2.2 0 hit.1).next (u := x.1) (s := W.edge 0) (l.1.trans fe)
    rw [← hit.2,← (k.2.2 0 pos).next (k.1.trans fe)] at mid
    have L := k.seg (i := 1) (j := W.len) pos le_rfl
    have D := l.seg (i := 1) (j := V.len) hit.1 le_rfl
    rw [k.2.1] at L
    rw [l.2.1,mid] at D
    have less := ih _ _ _ L (t.seg le_rfl) (by change W.len-1 ≤ 4000; omega)
      (by change W.len-1 = n; omega) _ D (v.seg le_rfl)
    change W.len-1 ≤ V.len-1 at less
    omega

theorem forkBound (h : Laws A) (k : Links A P a b) (l : Links A Q a c)
    (st : Straight P) (v : Straight Q) (small : P.len+Q.len ≤ 4000)
    (diff : P.edge 0 ≠ Q.edge 0) (near : ShortTo A b c n) :
    P.len+Q.len ≤ n := by
  have s : Straight (P.back.chain Q) := by
    apply joinStraight st.back v
    intro _ _ e
    apply diff
    simpa [Route.back] using e
  exact near.bound (k.back.chain l) (shortMin h (k.back.chain l) s small)

theorem commonStart (h : Laws A) (k : Links A P a b) (l : Links A Q a c)
    (st : Straight P) (v : Straight Q) (small : P.len+Q.len ≤ 4000)
    (near : ShortTo A b c n) (far : P.len+Q.len > n)
    (hp : 0 < P.len) (hq : 0 < Q.len) :
    P.edge 0 = Q.edge 0 ∧ P.node 1 = Q.node 1 := by
  have eq : P.edge 0 = Q.edge 0 := by
    by_contra no
    have := forkBound h k l st v small no near
    omega
  have fe := (k.2.2 0 hp).first
  rw [k.1] at fe
  have left := (k.2.2 0 hp).next (k.1.trans fe)
  have right := (l.2.2 0 hq).next (l.1.trans fe)
  rw [eq] at left
  exact ⟨eq,left.trans right.symm⟩

theorem samePart (h : Laws A) (k : Links A P a b) (l : Links A Q a c)
    (t : Shortest A P) (v : Straight Q) (small : P.len+Q.len ≤ 4000)
    (near : ShortTo A b c n) (size : m+n ≤ P.len) :
    m ≤ Q.len ∧ P.node m = Q.node m := by
  have z := (show ShortTo A a c Q.len from ⟨Q,l,le_rfl⟩).add near.flip
  have lt := z.bound k t
  refine ⟨by omega,?_⟩
  induction m with
  | zero => exact k.1.trans l.1.symm
  | succ m ih =>
    have eq := ih (by omega)
    have left := k.seg (i := m) (j := P.len) (by omega) le_rfl
    have right := l.seg (i := m) (j := Q.len) (by omega) le_rfl
    rw [k.2.1] at left
    rw [l.2.1,← eq] at right
    exact (commonStart h left right ((t.straight k).seg le_rfl) (v.seg le_rfl)
      (by change P.len-m+(Q.len-m) ≤ 4000; omega) near
      (by change P.len-m+(Q.len-m) > n; omega)
      (by change 0 < P.len-m; omega) (by change 0 < Q.len-m; omega)).2

end

section
variable {A} {P Q : Route G} {a b c p : Node G} {H K : Region G} {u v : Bool}
    {r s g d : G} {R S : Finset G} {n m : ℕ}

theorem copyWalk (h : Laws A) (ha : AtCopy A g a) (n : ℕ) :
    ∃ P b, Links A P a b ∧ Straight P ∧ Pass (InCopy A g) P ∧ P.len = n := by
  induction n with
  | zero => exact ⟨_,a,linksStay A a,by intro i hi; change i+1 < 0 at hi; omega,passStay,rfl⟩
  | succ n ih =>
    obtain ⟨P,b,k,st,w,len⟩ := ih
    have adj : ∃ r, InCopy A g r ∧ b = line A b.1 r ∧ (0 < P.len → P.edge (P.len-1) = r) := by
      by_cases pos : 0 < P.len
      · have e := (k.2.2 (P.len-1) (by omega)).second
        rw [show P.len-1+1 = P.len by omega,k.2.1] at e
        exact ⟨_,w _ (by omega),e,fun _ => rfl⟩
      have e : P.len = 0 := by omega
      have q := k.2.1
      rw [e,k.1] at q
      subst b
      obtain ⟨r,m,f⟩ := ha
      exact ⟨r,m,f,fun l => by omega⟩
    obtain ⟨r,rg,eq,last⟩ := adj
    obtain ⟨s,sg,l,ne⟩ := otherPin h rg b.1
    have step : Stroke A b (line A (!b.1) s) s := ⟨b.1,eq.trans l.symm,rfl⟩
    have one : Pass (InCopy A g) (Route.one b (line A (!b.1) s) s) := fun _ _ => sg
    refine ⟨_,_,k.chain step.one,joinStraight st ?_ ?_,w.chain one,?_⟩
    · intro i hi
      change i+1 < 1 at hi
      omega
    · intro pos _ e
      exact ne (e.symm.trans (last pos))
    · change P.len+1 = n+1
      omega

theorem contact (per : Peripheral A H g p) (ha : AtCopy A g a)
    (mr : r ∈ H.edges) (out : ¬ InCopy A g r) (e : a = line A a.1 r) : ShortTo A p a 4 := by
  obtain ⟨s,sg,es⟩ := ha
  have d := per.2.2 r mr out a.1 ⟨s,sg,es.symm.trans e⟩
  exact e.symm ▸ d

theorem sharedNear (h : Laws A) (per : Peripheral A H g p)
    (other : FullCopy A H d) (diff : g ≠ d) (ha : AtCopy A g a)
    (hd : AtCopy A d a) : ShortTo A p a 4 := by
  obtain ⟨r,rd,e⟩ := hd
  by_cases rg : InCopy A g r
  · obtain ⟨s,sd,eq,ne⟩ := otherPin h rd a.1
    exact contact per ha (other _ sd) (fun sg =>
      diff (equalCopy h sg rg sd rd eq ne)) (e.trans eq.symm)
  · exact contact per ha (other _ rd) rg e

theorem shortestNode (hc : ClosedRegion A H) (ha : a ∈ H.nodes)
    (hb : b ∈ H.nodes) (h : Laws A) : ∃ P, Links A P a b ∧ Shortest A P := by
  obtain ⟨u,x,rfl⟩ := hc.1 _ ha
  obtain ⟨v,y,rfl⟩ := hc.1 _ hb
  exact shortestExists h u v x y

def Retain (A : Frame G) (g : G) (p a : Node G) : Prop :=
  AtCopy A g a → ShortTo A p a 40

theorem keepTo (h : Laws A) (hc : ClosedRegion A H) (per : Peripheral A H g p)
    (ha : a ∈ H.nodes) (ok : Retain A g p a) :
    ∃ P, Links A P p a ∧ Pass (Keeps A H (Retain A g p)) P := by
  have pc : AtCopy A g p := per.2.1
  have pm := pc.mem hc per.1
  obtain ⟨P,k,t⟩ := shortestNode hc pm ha h
  have ins := tightInside h hc pm ha k t
  refine ⟨P,k,keepPath k ins ?_⟩
  intro i hi cp
  by_cases small : i ≤ 40
  · exact (shortStart k hi).up small
  have grow : ∀ j, i ≤ j → j ≤ P.len → AtCopy A g (P.node j) := by
    intro j
    induction j with
    | zero => intro lo; omega
    | succ j ih =>
      intro lo up
      by_cases e : i = j+1
      · rw [← e]
        exact cp
      have prev := ih (by omega) (by omega)
      have step := k.2.2 j up
      by_cases inside : InCopy A g (P.edge j)
      · exact ⟨_,inside,step.second⟩
      have reach := contact per prev (ins.2 _ up) inside step.first
      rw [← k.1] at reach
      obtain ⟨Q,q,size⟩ := reach
      have := t.bound k (by omega) (by omega) q (fun _ _ => trivial)
      omega
  have endp := grow _ hi le_rfl
  rw [k.2.1] at endp
  have := (ok endp).bound k t
  omega

theorem trimCopy (h : Laws A) (hc : ClosedRegion A H) (per : Peripheral A H g p) :
    ∃ J, ClosedRegion A J ∧ J.edges.card < H.edges.card ∧
      ∀ a ∈ H.nodes, Retain A g p a → a ∈ J.nodes := by
  apply shrink (U := Retain A g p) hc
  · obtain ⟨P,b,k,st,w,len⟩ := copyWalk h (g := g) per.2.1 100
    have t := shortMin h k st (by omega)
    have e := (k.2.2 99 (by omega)).second
    rw [show 99+1 = P.len by omega,k.2.1] at e
    have rg := w 99 (by omega)
    refine ⟨_,per.1 _ rg,b.1,?_⟩
    intro keep
    have near := keep (copyLine rg b.1)
    rw [← e] at near
    have := near.bound k t
    omega
  · intro a ha x b hb y
    obtain ⟨P,k,w⟩ := keepTo h hc per ha x
    obtain ⟨Q,l,v⟩ := keepTo h hc per hb y
    exact ⟨_,k.back.chain l,w.back.chain v⟩
  · intro d full P a b k si len x y w c cp cg
    by_cases e : g = d
    · subst d
      have first := (k.2.2 0 (by omega)).first
      rw [k.1] at first
      have last := (k.2.2 99 (by omega)).second
      rw [show 99+1 = P.len by omega,k.2.1] at last
      have near := (x ⟨_,w 0 (by omega),first⟩).flip.add (y ⟨_,w 99 (by omega),last⟩)
      have := near.bound k (shortMin h k (si.straight k) (by omega))
      omega
    exact (sharedNear h per full e cg cp).up (by omega)

theorem farMark (h : Laws A) (m : MinimalPair A u R S H K) (per : Peripheral A H g p) :
    ∃ a, Mark A u R a ∧ AtCopy A g a ∧ ¬ ShortTo A p a 40 := by
  by_contra no
  obtain ⟨J,jc,lt,keep⟩ := trimCopy h m.2.1.1 per
  have hj : Holds A u R J := by
    refine ⟨jc,?_⟩
    intro x xm
    apply keep _ (m.2.1.2 _ xm)
    intro cp
    by_contra far
    exact no ⟨_,⟨x,xm,rfl⟩,cp,far⟩
  have := m.2.2.2 _ _ _ _ _ m.1 hj m.2.2.1
  omega

end

section
variable {A} {u v : Bool} {R S : Finset G} {Z : Set (Node G)} {g r s p q : G}
    {a b : Node G} {D : ℤ → Prop} {N C : Finset ℤ} {i j k n : ℤ} {pos : Bool}

def Jam (A : Frame G) (v : Bool) (D : ℤ → Prop) (N : Finset ℤ) (n : ℤ) (p : G) :=
  ∃ q e, Runs A v p q e ∧ (D (n+e) ∨ n+e ∈ N)

def Trap (A : Frame G) (u : Bool) (S : Finset G) (g : G) (Z : Set (Node G))
    (D : ℤ → Prop) (N : Finset ℤ) (n : ℤ) (C : Finset ℤ) :=
  C.Nonempty ∧ ∀ k ∈ C, ∀ s ∈ S, line A u s ∈ Z →
   (∃ p, A.gen u ^ (-k) * s = p*g ∧ Jam A (!u) D N n p) ∨
   ∃ i : ℤ, i ≠ 0 ∧ A.gen u ^ i * s ∈ S ∧ k+i ∈ C

structure Blocked (A : Frame G) (u : Bool) (S : Finset G) (g : G) (Z : Set (Node G))
    (D : ℤ → Prop) (N : Finset ℤ) : Prop where
  nonempty : N.Nonempty
  nonzero : ∀ n ∈ N, n ≠ 0
  zero : D 0
  gap : ∀ i j, D i → D j → i ≠ j → ∃ c, HasRun A (!u) c (i-j)
  trap : ∀ n ∈ N, ∃ C, Trap A u S g Z D N n C

def Corner (A : Frame G) (u : Bool) (S : Finset G) (g : G) (Z : Set (Node G))
    (D : ℤ → Prop) (N : Finset ℤ) (n : ℤ) (pos : Bool) (k : ℤ) :=
  ∀ s, line A u s ∈ Z → Tip A u S s pos →
    ∃ p, A.gen u ^ (-k) * s = p*g ∧ Jam A (!u) D N n p

theorem trapCorners (t : Trap A u S g Z D N n C) :
    ∃ i ∈ C, ∃ j ∈ C, (∀ k ∈ C, i ≤ k ∧ k ≤ j) ∧
      Corner A u S g Z D N n false i ∧ Corner A u S g Z D N n true j := by
  obtain ⟨i,im,l⟩ := C.exists_min_image (fun i => i) t.1
  obtain ⟨j,jm,m⟩ := C.exists_max_image (fun i => i) t.1
  refine ⟨i,im,j,jm,fun k km => ⟨l k km,m k km⟩,?_,?_⟩
  · intro s sm tip
    rcases t.2 _ im _ tip.1 sm with yes | ⟨d,ne,dm,sum⟩
    · exact yes
    have le : d ≤ 0 := tip.2 _ dm
    have lo : i ≤ i+d := l _ sum
    omega
  · intro s sm tip
    rcases t.2 _ jm _ tip.1 sm with yes | ⟨d,ne,dm,sum⟩
    · exact yes
    have le : 0 ≤ d := tip.2 _ dm
    have hi : j+d ≤ j := m _ sum
    omega

theorem pinLine (e : A.gen u ^ (-k) * s = p*g) :
    line A u s = line A u (p*g) := by rw [← e,linePower]

theorem pinRun (ep : A.gen u ^ (-i) * s = p*g) (eq : A.gen u ^ (-j) * s = q*g)
    (pm : p ∈ A.pins) (qm : q ∈ A.pins) (ne : i ≠ j) : Runs A u p q (i-j) := by
  refine ⟨pm,qm,by omega,mul_right_cancel (b := g) ?_⟩
  rw [mul_assoc,← ep,← eq,← mul_assoc,← zpow_add,show i-j + -i = -j by omega]

theorem cornerUnique (h : Laws A) (good : Good A u S g Z)
    (ma : a ∈ Z) (mb : b ∈ Z) (ne : a ≠ b)
    {m : ℤ} (x : Corner A u S g Z D N n pos i) (y : Corner A u S g Z D N m pos j) :
    i = j := by
  by_contra diff
  have get : ∀ c ∈ Z, ∃ p q, Runs A u p q (i-j) ∧ c = line A u (p*g) := by
    intro c cm
    obtain ⟨s,eq,tip⟩ := tipExists h (u := u) (R := S) (a := c) (good c cm).1 pos
    subst c
    obtain ⟨p,ep,_,_,run,_⟩ := x _ cm tip
    obtain ⟨q,eq,_,_,run',_⟩ := y _ cm tip
    exact ⟨_,_,pinRun ep eq run.1 run'.1 diff,pinLine ep⟩
  obtain ⟨p,q,r,ea⟩ := get a ma
  obtain ⟨p',q',r',eb⟩ := get b mb
  exact ne (by rw [ea,eb,(h.unique _ _ _ _ _ _ r r').1])

def FixedPin (A : Frame G) (u : Bool) (g : G) (D : ℤ → Prop) (N : Finset ℤ)
    (a : Node G) (p : G) :=
  a = line A u (p*g) ∧ p ∈ A.pins ∧ ∀ n ∈ N, Jam A (!u) D N n p

theorem fixedCorner (h : Laws A) (good : Good A u S g Z)
    (ma : a ∈ Z) (mb : b ∈ Z) (ne : a ≠ b) (block : Blocked A u S g Z D N)
    (x : Corner A u S g Z D N n false i) (sm : line A u s ∈ Z)
    (tip : Tip A u S s false) :
    ∃ p, A.gen u ^ (-i) * s = p*g ∧ FixedPin A u g D N (line A u s) p := by
  obtain ⟨p,e,jam⟩ := x s sm tip
  have pm : p ∈ A.pins := by obtain ⟨_,_,run,_⟩ := jam; exact run.1
  refine ⟨p,e,pinLine e,pm,?_⟩
  intro m mm
  obtain ⟨C,t⟩ := block.trap m mm
  obtain ⟨j,_,_,_,_,y,_⟩ := trapCorners t
  have eq := cornerUnique h good ma mb ne x y
  subst j
  obtain ⟨q,f,jam'⟩ := y s sm tip
  have same : p = q := mul_right_cancel (e.symm.trans f)
  rw [same]
  exact jam'

theorem fixedAt (h : Laws A) (good : Good A u S g Z)
    (ma : a ∈ Z) (mb : b ∈ Z) (ne : a ≠ b) (block : Blocked A u S g Z D N)
    (c : Node G) (cm : c ∈ Z) : ∃ p, FixedPin A u g D N c p := by
  obtain ⟨n,nm⟩ := block.nonempty
  obtain ⟨C,t⟩ := block.trap n nm
  obtain ⟨_,_,_,_,_,x,_⟩ := trapCorners t
  obtain ⟨s,rfl,tip⟩ := tipExists h (u := u) (R := S) (a := c) (good c cm).1 false
  obtain ⟨p,_,fp⟩ := fixedCorner h good ma mb ne block x cm tip
  exact ⟨p,fp⟩

theorem fixedTop (h : Laws A) (good : Good A true S g Z)
    (ma : a ∈ Z) (mb : b ∈ Z) (ne : a ≠ b) (block : Blocked A true S g Z D N)
    (no : ¬ Shiftable A S g Z) (c : Node G) (cm : c ∈ Z) :
    ∃ p, FixedPin A true g D N c p ∧ SingleDirection A false p := by
  obtain ⟨n,nm⟩ := block.nonempty
  obtain ⟨C,t⟩ := block.trap n nm
  obtain ⟨i,im,j,jm,le,x,y⟩ := trapCorners t
  have lt : i < j := by
    by_contra hle
    apply no
    refine ⟨i,?_⟩
    intro s sm sz
    rcases t.2 i im s sm sz with ⟨p,e,_,_,run,_⟩ | ⟨d,dn,_,inc⟩
    · exact ⟨_,run.1,e⟩
    · have := le _ inc
      omega
  obtain ⟨s,rfl,tip⟩ := tipExists h (u := true) (R := S) (a := c) (good c cm).1 false
  obtain ⟨p,e,fp⟩ := fixedCorner h good ma mb ne block x cm tip
  obtain ⟨r,eq,low⟩ := tipExists h (u := true) (R := S) (a := line A true s)
    (good _ cm).1 true
  obtain ⟨k,rk⟩ := onLine eq.symm
  have neg : k ≤ 0 := tip.2 _ (rk ▸ low.1)
  obtain ⟨q,f,_,_,run,_⟩ := y r (by rw [← eq]; exact cm) low
  have re : A.gen true ^ (-(j-k)) * s = q*g := by
    rw [rk,← mul_assoc,← zpow_add] at f
    rw [show -(j-k) = -j+k by omega,f]
  refine ⟨p,fp,(h.row p fp.2.1).2.mpr ?_⟩
  exact ⟨_,_,pinRun e re fp.2.1 run.1 (by omega),by omega⟩

end
section
variable {A} {u v : Bool} {R S : Finset G} {Z : Set (Node G)} {g r s p q : G}
    {a b c : Node G} {D : ℤ → Prop} {N : Finset ℤ} {i j k n : ℤ} {pos : Bool}

def SignedAt (A : Frame G) (v : Bool) (p : G) (pos : Bool) :=
  ∀ q e, Runs A v p q e → if pos then A.unitLen ≤ e else e ≤ -A.unitLen

theorem direction (h : Laws A) (si : SingleDirection A v p) : ∃ pos, SignedAt A v p pos := by
  rcases si with all | all
  · refine ⟨true,?_⟩
    intro q e run
    have le := (h.size _ _ _ _ run).1
    rw [abs_of_nonneg (by have := all q e run; omega)] at le
    exact le
  · refine ⟨false,?_⟩
    intro q e run
    have le := (h.size _ _ _ _ run).1
    rw [abs_of_nonpos (by have := all q e run; omega)] at le
    change e ≤ -A.unitLen
    omega

theorem verticalSign (h : Laws A) (pm : p ∈ A.pins) : ∃ pos, SignedAt A true p pos := by
  obtain ⟨q,n,run,only⟩ := h.column p pm
  have eq : ∀ s i, Runs A true p s i → i = n := by
    intro s i w
    apply powerUnique h (u := true) (r := p)
    rw [← w.2.2.2,← run.2.2.2]
    exact only s i w
  apply direction h
  by_cases e : 0 < n
  · exact Or.inl (fun s i w => by rw [eq s i w]; exact e)
  · exact Or.inr (fun s i w => by rw [eq s i w]; have := run.2.2.1; omega)

def Extreme (N : Finset ℤ) (pos : Bool) (n : ℤ) :=
  n ∈ N ∧ ∀ k ∈ N, if pos then k ≤ n else n ≤ k

theorem getExtreme (ok : N.Nonempty) (pos : Bool) : ∃ n, Extreme N pos n := by
  cases pos with
  | true => exact N.exists_max_image (fun i => i) ok
  | false => exact N.exists_min_image (fun i => i) ok

theorem atExtreme (h : Laws A) (fp : FixedPin A u g D N a p)
    (sg : SignedAt A (!u) p pos) (x : Extreme N pos n) :
    ∃ q e, Runs A (!u) p q e ∧ D (n+e) := by
  obtain ⟨q,e,run,hit⟩ := fp.2.2 _ x.1
  refine ⟨q,e,run,?_⟩
  rcases hit with done | mem
  · exact done
  have l := h.positive
  have step := sg _ _ run
  have bound := x.2 _ mem
  cases pos <;> simp only [Bool.false_eq_true,if_false,if_true] at step bound <;> omega

theorem gapSmall (h : Laws A) (b : Blocked A u S g Z D N)
    (x : D i) (y : D j) : |i-j| < 4*A.unitLen ∧
      ((!u) = true → 100*|i-j| < 101*A.unitLen) := by
  by_cases eq : i = j
  · rw [eq,sub_self,abs_zero]
    have := h.positive
    constructor
    · omega
    · intro _
      omega
  obtain ⟨_,p,q,run,_⟩ := b.gap _ _ x y eq
  exact (h.size _ _ _ _ run).2

theorem oppositeGap (h : Laws A) (b : Blocked A u S g Z D N)
    (fp : FixedPin A u g D N a p) (fq : FixedPin A u g D N c q)
    (sp : SignedAt A (!u) p true) (sq : SignedAt A (!u) q false) :
    u = true ∧ ∀ i ∈ N, ∀ j ∈ N, i-j < 2*A.unitLen := by
  obtain ⟨x,xm⟩ := getExtreme b.nonempty true
  obtain ⟨y,ym⟩ := getExtreme b.nonempty false
  obtain ⟨r,e,run,dx⟩ := atExtreme h fp sp xm
  obtain ⟨s,f,run',dy⟩ := atExtreme h fq sq ym
  have left : A.unitLen ≤ e := sp _ _ run
  have right : f ≤ -A.unitLen := sq _ _ run'
  have le : y ≤ x := xm.2 _ ym.1
  have pos := h.positive
  have small := gapSmall h b dx dy
  rw [abs_of_nonneg (by omega)] at small
  constructor
  · cases u with
    | true => rfl
    | false =>
      have := small.2 rfl
      omega
  · intro i im j jm
    have l : i ≤ x := xm.2 _ im
    have r : y ≤ j := ym.2 _ jm
    omega

theorem noHorizontalBlock (h : Laws A) (good : Good A false S g Z)
    (ma : a ∈ Z) (mb : b ∈ Z) (ne : a ≠ b) (block : Blocked A false S g Z D N) :
    False := by
  obtain ⟨p,fp⟩ := fixedAt h good ma mb ne block a ma
  obtain ⟨q,fq⟩ := fixedAt h good ma mb ne block b mb
  obtain ⟨v,sp⟩ := verticalSign h fp.2.1
  obtain ⟨w,sq⟩ := verticalSign h fq.2.1
  have same : v = w := by
    cases v <;> cases w
    · rfl
    · have bad := (oppositeGap h block fq fp sq sp).1
      contradiction
    · have bad := (oppositeGap h block fp fq sp sq).1
      contradiction
    · rfl
  subst w
  obtain ⟨n,ex⟩ := getExtreme block.nonempty v
  obtain ⟨r,e,pr,x⟩ := atExtreme h fp sp ex
  obtain ⟨s,f,qs,y⟩ := atExtreme h fq sq ex
  by_cases eq : n+e = n+f
  · have ef : e = f := by omega
    subst f
    exact ne (by rw [fp.1,fq.1,(h.unique _ _ _ _ _ _ pr qs).1])
  obtain ⟨c,d⟩ := block.gap _ _ x y eq
  have l : HasRun A true (line A true q) f := ⟨q,s,qs,rfl⟩
  have m : HasRun A true (line A true p) (n+e-(n+f)+f) := by
    rw [show n+e-(n+f)+f = e by omega]
    exact ⟨p,r,pr,rfl⟩
  have bad := (h.addition _ _ _ _ _ _ d l m).1
  contradiction

end
section
variable {A} {S : Finset G} {Z : Set (Node G)} {g p q : G}
    {a b : Node G} {D : ℤ → Prop} {N : Finset ℤ} {n : ℤ} {pos : Bool}

theorem compOne (_h : Laws A) {r : G} {e : ℤ} (run : Runs A false p r e) :
    CompositeRun A (line A false p) [e] := by
  have hr : HasRun A false (line A false p) e := ⟨_,_,run,rfl⟩
  have nz := run.2.2.1
  simp [CompositeRun,hr]
  omega

theorem compTwo (h : Laws A) (sg : SignedAt A false p pos) {r s : G} {e f : ℤ}
    (run : Runs A false p r e) (run' : Runs A false p s f) :
    CompositeRun A (line A false p) [e,f] := by
  have hr : HasRun A false (line A false p) e := ⟨_,_,run,rfl⟩
  have hs : HasRun A false (line A false p) f := ⟨_,_,run',rfl⟩
  have x := sg _ _ run
  have y := sg _ _ run'
  have l := h.positive
  simp [CompositeRun,hr,hs]
  cases pos <;> simp only [Bool.false_eq_true,if_false,if_true] at x y <;> omega

theorem quickHit (h : Laws A) (fp : FixedPin A true g D N a p)
    (sg : SignedAt A false p pos) (mem : n ∈ N)
    (bound : Extreme N pos n ∨ ∀ i ∈ N, ∀ j ∈ N, i-j < 2*A.unitLen) :
    ∃ l, CompositeRun A (line A false p) l ∧ D (n+l.sum) := by
  rcases bound with ext | narrow
  · obtain ⟨r,e,run,x⟩ := atExtreme h fp sg ext
    exact ⟨[e],compOne h run,by simpa using x⟩
  obtain ⟨r,e,run,x⟩ := fp.2.2 n mem
  rcases x with dx | em
  · exact ⟨[e],compOne h run,by simpa using dx⟩
  obtain ⟨s,f,run',y⟩ := fp.2.2 _ em
  rcases y with dy | fm
  · exact ⟨[e,f],compTwo h sg run run',by simpa [add_assoc] using dy⟩
  have u := narrow n mem _ fm
  have v := narrow _ fm n mem
  have l := sg _ _ run
  have k := sg _ _ run'
  cases pos <;> simp only [Bool.false_eq_true,if_false,if_true] at l k <;> omega

theorem noVerticalBlock (h : Laws A) (good : Good A true S g Z)
    (ma : a ∈ Z) (mb : b ∈ Z) (far : ¬ ShortTo A a b 4)
    (block : Blocked A true S g Z D N) : Shiftable A S g Z := by
  by_contra no
  have ne : a ≠ b := fun eq => far (by rw [eq]; exact shortSelf _ _ _)
  obtain ⟨p,fp,dp⟩ := fixedTop h good ma mb ne block no a ma
  obtain ⟨q,fq,dq⟩ := fixedTop h good ma mb ne block no b mb
  have diff : line A false p ≠ line A false q := by
    intro eq
    have mid := congrArg (moveNode g) eq
    rw [lineMove,lineMove] at mid
    have l : Stroke A a (line A false (p*g)) (p*g) := ⟨true,fp.1,rfl⟩
    have r : Stroke A b (line A false (q*g)) (q*g) := ⟨true,fq.1,rfl⟩
    rw [mid] at l
    exact far (((shortEdge l).add (shortEdge r).flip).up (by omega))
  obtain ⟨v,sp⟩ := direction h dp
  obtain ⟨w,sq⟩ := direction h dq
  obtain ⟨n,x⟩ := getExtreme block.nonempty v
  obtain ⟨l,lc,ld⟩ := quickHit h fp sp x.1 (Or.inl x)
  have bound : Extreme N w n ∨ ∀ i ∈ N, ∀ j ∈ N, i-j < 2*A.unitLen := by
    by_cases eq : v = w
    · exact Or.inl (eq ▸ x)
    right
    cases v <;> cases w
    · contradiction
    · exact (oppositeGap h block fq fp sq sp).2
    · exact (oppositeGap h block fp fq sp sq).2
    · contradiction
  obtain ⟨m,mc,md⟩ := quickHit h fq sq x.1 bound
  have clash := h.independent _ _ _ _ diff lc mc
  have nz : n+l.sum ≠ n+m.sum := by have := clash.1; omega
  obtain ⟨c,gap⟩ := block.gap _ _ ld md nz
  apply clash.2 c
  rw [show n+l.sum-(n+m.sum) = l.sum-m.sum by omega] at gap
  exact gap

end

section
variable {A} {P Q : Route G} {a b c : Node G} {g : G} {i j : ℕ}

def Almost (A : Frame G) (P : Route G) :=
  ∀ n, ShortTo A (P.node 0) (P.node (P.len-1)) n → P.len ≤ n+1

def Clean (A : Frame G) (P : Route G) :=
  Efficient A P 20 ∧
  ∀ g i, i ≤ P.len → Arc A g P i P.len →
    ∀ W, Links A W (P.node i) (P.node P.len) → Pass (InCopy A g) W → P.len-i ≤ W.len+6

theorem almostEff (k : Links A P a b) (w : Almost A P) : Efficient A P 2 := by
  intro d x y l r _ W q _
  have pos : 0 ≤ x := by omega
  have left := k.seg (i := 0) (j := x) pos (by omega)
  have right := k.seg (i := y) (j := P.len) r le_rfl
  have last := (k.seg (i := P.len-1) (j := P.len) (by omega) le_rfl).back
  have path := ((left.chain q).chain right).chain last
  have := w _ ⟨_,path,le_rfl⟩
  change P.len ≤ (x-0+W.len+(P.len-y)+(P.len-(P.len-1)))+1 at this
  omega

theorem efficientSeg {n : ℕ} (e : Efficient A P n) (l : i ≤ j) (r : j ≤ P.len) :
    Efficient A (P.seg i j) n := by
  intro g x y lo hi arc W w sub
  change y ≤ j-i at hi
  have ar : Arc A g P (i+x) (i+y) := by
    intro m left right
    have u := arc (m-i) (by omega) (by omega)
    change InCopy A g (P.edge (i+(m-i))) at u
    rw [show i+(m-i) = m by omega] at u
    exact u
  have := e _ _ _ (by omega) (by omega) ar W w sub
  omega

theorem effClean (e : Efficient A P 2) : Clean A P := by
  constructor
  · intro g i j l r arc W w s
    have := e _ _ _ l r arc W w s
    omega
  · intro g i l arc W w s
    have := e _ _ _ l le_rfl arc W w s
    omega

def SplitSafe (A : Frame G) (P Q : Route G) :=
  ∀ g i j, i < P.len → P.len < j → j ≤ P.len+Q.len →
    Arc A g (P.chain Q) i j →
    P.len-i ≤ 1 ∨ (j-P.len = 1 ∧ 2 ≤ Q.len ∧ Clean A P)

theorem cleanCross (p : Links A P a b) (q : Links A Q b c)
    (v : Efficient A Q 2) (cut : SplitSafe A P Q)
    (lo : i < P.len) (hi : P.len < j) (up : j ≤ P.len+Q.len)
    (arc : Arc A g (P.chain Q) i j) {W : Route G}
    (w : Links A W ((P.chain Q).node i) ((P.chain Q).node j)) (s : Pass (InCopy A g) W) :
    j-i ≤ W.len+20 ∧ (j = P.len+Q.len → j-i ≤ W.len+6) := by
  have L := chainArcL arc
  have R := chainArcR arc
  rw [Route.chain_left p q (by omega), Route.chain_right P Q (by omega)] at w
  rw [show min j P.len = P.len by omega] at L
  rw [show i-P.len = 0 by omega] at R
  have mid := p.2.1.trans q.1.symm
  rcases cut _ _ _ lo hi up arc with left | ⟨right,big,t⟩
  · have ls := (p.seg (i := i) (j := P.len) (by omega) le_rfl).back
    rw [mid] at ls
    have d1 := v _ _ _ (by omega) (by omega) R _ (ls.chain w) ((arcPass L).back.chain s)
    change j-P.len-0 ≤ P.len-i + W.len + 2 at d1
    omega
  · have rs := (q.seg (i := 0) (j := j-P.len) (by omega) (by omega)).back
    rw [← mid] at rs
    have d2 := t.2 _ _ (by omega) L _ (w.chain rs) (s.chain (arcPass R).back)
    change P.len-i ≤ W.len + (j-P.len-0) + 6 at d2
    omega

theorem cleanJoin (p : Links A P a b) (q : Links A Q b c)
    (t : Efficient A P 20) (v : Efficient A Q 2) (pos : 0 < Q.len)
    (cut : SplitSafe A P Q) : Clean A (P.chain Q) := by
  have num : (P.chain Q).len = P.len+Q.len := rfl
  constructor
  · intro g i j lo hi arc W w s
    by_cases l : j ≤ P.len
    · have L := chainArcL arc
      rw [show min j P.len = j by omega] at L
      rw [Route.chain_left p q (by omega),Route.chain_left p q l] at w
      exact t _ _ _ lo l L W w s
    by_cases r : P.len ≤ i
    · rw [Route.chain_right P Q r,Route.chain_right P Q (by omega)] at w
      have := v _ _ _ (by omega) (by omega) (chainArcR arc) _ w s
      omega
    exact (cleanCross p q v cut (by omega) (by omega) hi arc w s).1
  · intro g i lo arc W w s
    by_cases r : P.len ≤ i
    · rw [Route.chain_right P Q r,Route.chain_right P Q (by omega)] at w
      have := v _ _ _ (by omega) (by omega) (chainArcR arc) _ w s
      omega
    exact (cleanCross p q v cut (by omega) (by omega) (by omega) arc w s).2 num

end
section
variable {A} {P Q : Route G} {a b c : Node G} {R S E : Finset G} {g d r s x y z : G}
    {Z : Set (Node G)} {u v : Bool} {i j : ℕ} {n : ℤ}

structure Walk (A : Frame G) (u : Bool) (R E : Finset G) (P : Route G) : Prop where
  path : Links A P (P.node 0) (P.node P.len)
  first : Mark A u R (P.node 0)
  last : Mark A u R (P.node P.len)
  size : 2 ≤ P.len
  straight : Straight P
  clean : Clean A P
  mem : Pass (fun x => x ∈ E) P

theorem walkOf (k : Links A P a b) (ma : Mark A u R a) (mb : Mark A u R b)
    (l : 2 ≤ P.len) (st : Straight P) (e : Clean A P) (w : Pass (fun x => x ∈ E) P) :
    Walk A u R E P :=
  ⟨⟨rfl,rfl,k.2.2⟩,by rw [k.1]; exact ma,by rw [k.2.1]; exact mb,l,st,e,w⟩

theorem walkBound (h : Laws A) (w : Walk A u R E P) : P.len ≤ E.card := by
  have si := w.clean.1.simple h (by omega) w.path w.straight
  have sub : Set.MapsTo P.edge (↑(Finset.range P.len) : Set ℕ) (↑E) :=
    fun _ hi => w.mem _ (Finset.mem_range.mp hi)
  have inj : Set.InjOn P.edge (↑(Finset.range P.len) : Set ℕ) := by
    intro i hi j hj eq
    have l := Finset.mem_range.mp hi
    have r := Finset.mem_range.mp hj
    by_cases lt : i < j
    · exact (si.edges w.path lt r eq).elim
    by_cases gt : j < i
    · exact (si.edges w.path gt l eq.symm).elim
    omega
  have m := Finset.card_le_card_of_injOn P.edge sub inj
  rw [Finset.card_range] at m
  exact m

theorem Walk.lastLine (w : Walk A u R E P) :
    P.node P.len = line A u (P.edge (P.len-1)) := by
  have l := w.size
  have k := (w.path.2.2 (P.len-1) (by omega)).second
  have ty : (P.node P.len).1 = u := by
    obtain ⟨r,_,e⟩ := w.last
    exact congrArg Prod.fst e
  rw [show P.len-1+1 = P.len by omega,ty] at k
  exact k

theorem Walk.lastPower (w : Walk A u R E P) :
    ∃ n : ℤ, n ≠ 0 ∧ P.edge (P.len-1) = A.gen (!u) ^ n * P.edge (P.len-2) := by
  have l := w.size
  have k := (w.path.2.2 (P.len-1) (by omega)).symm
  rw [show P.len-1+1 = P.len by omega] at k
  have e := k.next w.lastLine
  have m := (w.path.2.2 (P.len-2) (by omega)).second
  rw [show P.len-2+1 = P.len-1 by omega,e] at m
  obtain ⟨n,eq⟩ := onLine m
  refine ⟨n,?_,eq⟩
  intro zero
  rw [zero,zpow_zero,one_mul] at eq
  apply w.straight (P.len-2) (by omega)
  rw [show P.len-2+1 = P.len-1 by omega,eq]

theorem implyExponent (_h : Laws A) (eq : line A u x = line A u y) (ne : x ≠ y)
    (a : InCopy A g x) (b : InCopy A g y) :
    ∃ p q n, x = p*g ∧ y = q*g ∧ Runs A u p q n := by
  obtain ⟨p,pm,rfl⟩ := a
  obtain ⟨q,qm,rfl⟩ := b
  obtain ⟨n,e⟩ := onLine eq.symm
  refine ⟨p,q,n,rfl,rfl,pm,qm,?_,mul_right_cancel (b := g) ?_⟩
  · intro z
    rw [z,zpow_zero,one_mul] at e
    exact ne e.symm
  · rw [mul_assoc,e]

theorem almostShift (k : Links A P a b)
    (hm : ∀ n, ShortTo A a (P.node (P.len-1)) n → P.len ≤ n+1)
    (d : G) : Almost A (P.shift d) := by
  intro n s
  have z := s.shift d⁻¹
  change ShortTo A (moveNode d⁻¹ (moveNode d (P.node 0)))
    (moveNode d⁻¹ (moveNode d (P.node (P.len-1)))) n at z
  rw [moveBack,moveBack,k.1] at z
  exact hm n z

def Spells (A : Frame G) (u : Bool) (S : Finset G) (g : G) (Z : Set (Node G))
    (R E : Finset G) :=
  ∀ x ∈ R, ∀ s ∈ S, ∀ y ∈ S, line A u s ∈ Z → line A u s ≠ line A u y →
  ∃ P, Links A P (line A u x) (line A u (y*(s⁻¹*x))) ∧
    Straight P ∧ 2 ≤ P.len ∧ InCopy A (g*(s⁻¹*x)) (P.edge 0) ∧
    InCopy A (g*(s⁻¹*x)) (P.edge 1) ∧ Efficient A P 2 ∧ Pass (fun r => r ∈ E) P

omit [Group G] in
theorem gather {α : Type} (T : Finset α) (F : α → Finset G → Prop)
    (mono : ∀ a E J, E ⊆ J → F a E → F a J) (yes : ∀ a ∈ T, ∃ E, F a E) :
    ∃ E, ∀ a ∈ T, F a E := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨∅,fun x hx => (Finset.notMem_empty x hx).elim⟩
  | @insert a T _ ih =>
    obtain ⟨J,w⟩ := ih (fun x m => yes x (Finset.mem_insert.mpr (Or.inr m)))
    obtain ⟨E,k⟩ := yes a (Finset.mem_insert.mpr (Or.inl rfl))
    refine ⟨E ∪ J,?_⟩
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | old
    · exact mono _ E _ (fun _ m => Finset.mem_union.mpr (Or.inl m)) k
    · exact mono _ J _ (fun _ m => Finset.mem_union.mpr (Or.inr m)) (w x old)

theorem spellExists (good : Good A u S g Z) (R : Finset G) :
    ∃ E, Spells A u S g Z R E := by
  classical
  unfold Spells
  apply gather
  · intro x E J sub old s sm y ym sz ne
    obtain ⟨P,k,t,l,m,f,e,w⟩ := old s sm y ym sz ne
    exact ⟨P,k,t,l,m,f,e,fun i hi => sub (w i hi)⟩
  intro x xm
  apply gather
  · intro s E J sub old y ym sz ne
    obtain ⟨P,k,t,l,m,f,e,w⟩ := old y ym sz ne
    exact ⟨P,k,t,l,m,f,e,fun i hi => sub (w i hi)⟩
  intro s sm
  apply gather
  · intro y E J sub old sz ne
    obtain ⟨P,k,t,l,m,f,e,w⟩ := old sz ne
    exact ⟨P,k,t,l,m,f,e,fun i hi => sub (w i hi)⟩
  intro y ym
  by_cases sz : line A u s ∈ Z
  · by_cases ne : line A u s ≠ line A u y
    · obtain ⟨P,k,t,l,m,f,hm⟩ := (good _ sz).2 y ym ne
      let d := s⁻¹*x
      have path := k.shift d
      have z : s*d = x := mul_inv_cancel_left _ _
      rw [lineMove,lineMove,z] at path
      refine ⟨(Finset.range P.len).image (fun i => P.edge i * d),fun _ _ =>
        ⟨P.shift d,path,?_,l,copyShift m d,copyShift f d,almostEff path (almostShift k hm d),?_⟩⟩
      · intro i hi e
        exact t i hi (mul_right_cancel (b := d) e)
      · intro i hi
        exact Finset.mem_image_of_mem _ (Finset.mem_range.mpr hi)
    · exact ⟨∅,fun _ e => (ne e).elim⟩
  · exact ⟨∅,fun m => (sz m).elim⟩

theorem firstWalk (h : Laws A) (good : Good A u S g Z) (ma : a ∈ Z)
    (bad : Bad R S) (spell : Spells A u S g Z R E) : ∃ P, Walk A u R E P := by
  obtain ⟨r,rm⟩ := bad.1
  obtain ⟨x,_,xt⟩ := tipExists h (u := u) (R := R) (a := line A u r) ⟨r,rm,rfl⟩ true
  obtain ⟨s,e,st⟩ := tipExists h (u := u) (R := S) (a := a) (good a ma).1 false
  obtain ⟨y,yx,ys,_,off⟩ := offLine bad xt st
  obtain ⟨P,k,t,l,_,_,eff,w⟩ := spell _ xt.1 _ st.1 _ ys (by rw [← e]; exact ma) off
  rw [mul_assoc,mul_inv_cancel_left] at k
  exact ⟨_,walkOf k ⟨_,xt.1,rfl⟩ ⟨_,yx,rfl⟩ l t (effClean eff) w⟩

end
section
variable {A} {P Q : Route G} {a b c : Node G} {R S E : Finset G} {g d r s x y z : G}
    {Z : Set (Node G)} {u v : Bool} {i j L : ℕ} {n k : ℤ}

def FitsEnd (A : Frame G) (u : Bool) (R E : Finset G) (L : ℕ) (r x : G) (n : ℤ) :=
  ∃ P, Walk A u R E P ∧ P.len = L ∧ (3 ≤ L → P.edge (L-3) = r) ∧
    P.edge (L-2) = x ∧ P.edge (L-1) = A.gen (!u) ^ n * x

def Danger (A : Frame G) (u : Bool) (L : ℕ) (r x : G) (n : ℤ) :=
  n = 0 ∨ (3 ≤ L ∧ ∃ d, InCopy A d r ∧ InCopy A d x ∧ InCopy A d (A.gen (!u) ^ n * x))

theorem FitsEnd.nz (w : FitsEnd A u R E L r x n) : n ≠ 0 := by
  obtain ⟨P,t,rfl,_,e,f⟩ := w
  intro zero
  rw [zero,zpow_zero,one_mul] at f
  have sz := t.size
  apply t.straight (P.len-2) (by omega)
  rw [show P.len-2+1 = P.len-1 by omega,e,f]

theorem inRun {i' j' : ℤ} (_h : Laws A) (p : InCopy A g (A.gen v ^ i' * x))
    (q : InCopy A g (A.gen v ^ j' * x)) (ne : i' ≠ j') :
    ∃ c, HasRun A v c (i'-j') := by
  obtain ⟨a,ha,ea⟩ := p
  obtain ⟨b,hb,eb⟩ := q
  refine ⟨_,b,a,⟨hb,ha,by omega,mul_right_cancel (b := g) ?_⟩,rfl⟩
  rw [mul_assoc,← ea,← eb,← mul_assoc,← zpow_add,sub_add_cancel]

theorem dangerGap (h : Laws A) (w : Walk A u R E P)
    {l m : ℤ} (e : Danger A u P.len (P.edge (P.len-3)) (P.edge (P.len-2)) l)
    (f : Danger A u P.len (P.edge (P.len-3)) (P.edge (P.len-2)) m)
    (ne : l ≠ m) : ∃ c, HasRun A (!u) c (l-m) := by
  rcases e with rfl | ⟨sz,d,dr,dx,de⟩ <;> rcases f with rfl | ⟨sz',g,gr,gx,ge⟩
  · contradiction
  · exact inRun h (g := g) (x := P.edge (P.len-2))
      (by rw [zpow_zero,one_mul]; exact gx) ge ne
  · exact inRun h de (by rw [zpow_zero,one_mul]; exact dx) ne
  · have eq : d = g := by
      have sub : P.len-3+1 = P.len-2 := by omega
      apply copyAt h w.path w.straight (i := P.len-3) (by omega) dr _ gr _
      · rw [sub]; exact dx
      · rw [sub]; exact gx
    subst g
    exact inRun h de ge ne

theorem finitePowers (h : Laws A) (u : Bool) (x : G) (T : Finset G)
    (F : ℤ → Prop) (sub : ∀ k, F k → A.gen u ^ k * x ∈ T) :
    ∃ C : Finset ℤ, ∀ k, k ∈ C ↔ F k := by
  have fin : {k : ℤ | F k}.Finite := by
    let f := fun k : ℤ => A.gen u ^ k * x
    have inj : Function.Injective f := fun _ _ e => powerUnique h e
    exact (T.finite_toSet.preimage inj.injOn).subset (fun k hk => sub k hk)
  exact ⟨fin.toFinset,fun _ => fin.mem_toFinset⟩

theorem moveRun (h : Laws A) (k : Links A Q (line A u x) b) (st : Straight Q)
    (l : 2 ≤ Q.len) (f : InCopy A g (Q.edge 0)) (s : InCopy A g (Q.edge 1)) :
    ∃ p q e, Q.edge 0 = p*g ∧ Q.edge 1 = q*g ∧ Runs A (!u) p q e := by
  have m := (k.2.2 0 (by omega)).next k.1
  have z := (k.2.2 1 l).first
  rw [m] at z
  exact implyExponent h z (st 0 l) f s

theorem corrected {p' : G} (eq : x = p' * (g*(s⁻¹*(A.gen u ^ k*x)))) :
    A.gen u ^ (-k)*s = p'*g := by
  have e : x = (p'*g*s⁻¹*A.gen u ^ k)*x := by simpa only [mul_assoc] using eq
  have l : p'*g*s⁻¹*A.gen u ^ k = 1 := mul_right_cancel (b := x) (by rw [← e,one_mul])
  have r := congrArg (fun z => z * (A.gen u ^ k)⁻¹ * s) l
  change p'*g*s⁻¹*A.gen u ^ k * (A.gen u ^ k)⁻¹ * s = 1 * (A.gen u ^ k)⁻¹ * s at r
  rw [mul_inv_cancel_right,inv_mul_cancel_right,one_mul,← zpow_neg] at r
  exact r.symm

theorem preventCross (h : Laws A) (w : Walk A u R E P)
    (e : P.edge (P.len-1) = A.gen (!u) ^ n * P.edge (P.len-2))
    (kq : Links A Q (P.node P.len) b) (st : Straight Q) (len : 2 ≤ Q.len)
    (f : InCopy A d (Q.edge 0)) (m : InCopy A d (Q.edge 1))
    (safe : ∀ p, P.edge (P.len-1) = p*d →
      ¬ ∃ q, Runs A (!u) p q (-n)) :
    SplitSafe A P Q := by
  intro g i j l r up arc
  by_cases a : P.len-i ≤ 1
  · exact Or.inl a
  by_cases y : j-P.len = 1
  · exact Or.inr ⟨y,len,w.clean⟩
  have Rg := chainArcR arc
  have eq := copyAt h kq st (i := 0) len (Rg 0 (by omega) (by omega))
    (Rg 1 (by omega) (by omega)) f m
  subst g
  have Lg := chainArcL arc
  obtain ⟨p,pm,ep⟩ := Lg (P.len-1) (by omega) (by omega)
  obtain ⟨q,qm,eq⟩ := Lg (P.len-2) (by omega) (by omega)
  exfalso
  apply safe _ ep
  refine ⟨q,pm,qm,?_,mul_right_cancel (b := d) ?_⟩
  · intro zero
    have sz := w.size
    rw [show n = 0 by omega,zpow_zero,one_mul] at e
    apply w.straight (P.len-2) (by omega)
    rw [show P.len-2+1 = P.len-1 by omega,e]
  · rw [mul_assoc,← eq,← ep,e,zpow_neg,inv_mul_cancel_left]

theorem mergeCross (_w : Walk A u R E P)
    (e : Q.edge 1 = A.gen (!u) ^ n * P.edge (P.len-2))
    (safe : ¬ Danger A u P.len (P.edge (P.len-3)) (P.edge (P.len-2)) n) :
    SplitSafe A (P.seg 0 (P.len-1)) (Q.seg 1 Q.len) := by
  intro g i j lo hi up arc
  left
  by_contra many
  change i < P.len-1-0 at lo
  change P.len-1-0 < j at hi
  change ¬ (P.len-1-0-i ≤ 1) at many
  have l := chainArcL arc
  have r := chainArcR arc
  simp only [Route.seg,Nat.zero_add,Nat.sub_zero] at l r
  apply safe
  refine Or.inr ⟨by omega,g,?_,?_,?_⟩
  · simpa only [Route.seg,Nat.zero_add] using l (P.len-3) (by omega) (by omega)
  · simpa only [Route.seg,Nat.zero_add] using l (P.len-2) (by omega) (by omega)
  · rw [← e]
    exact r 0 (by omega) (by omega)

end

section
variable {A} {P Q : Route G} {a b c : Node G} {R S E : Finset G} {g d r s x y z : G}
    {Z : Set (Node G)} {u v : Bool} {i j L : ℕ} {n k : ℤ}

theorem mergeFit (w : Walk A u R E P)
    (maxP : ∀ W, Walk A u R E W → W.len ≤ P.len)
    (q : Links A Q (P.node P.len) b) (mb : Mark A u R b)
    (st : Straight Q) (len : 2 ≤ Q.len) (eff : Efficient A Q 2)
    (mem : Pass (fun r => r ∈ E) Q)
    (touch : P.edge (P.len-1) = Q.edge 0)
    (e : Q.edge 1 = A.gen (!u) ^ n * P.edge (P.len-2))
    (safe : ¬ Danger A u P.len (P.edge (P.len-3)) (P.edge (P.len-2)) n)
    (h : Laws A) :
    FitsEnd A u R E P.len (P.edge (P.len-3)) (P.edge (P.len-2)) n := by
  have sz := w.size
  have prev := (w.path.2.2 (P.len-1) (by omega)).symm
  rw [show P.len-1+1 = P.len by omega,touch] at prev
  have mid := (prev.next prev.first).trans
    ((q.2.2 0 (by omega)).next (q.1.trans prev.first)).symm
  let X := P.seg 0 (P.len-1)
  let Y := Q.seg 1 Q.len
  have xl : X.len = P.len-1 := rfl
  have yl : Y.len = Q.len-1 := rfl
  have l : Links A X (P.node 0) (Q.node 1) := by
    rw [← mid]
    exact w.path.seg (by omega) (by omega)
  have m : Links A Y (Q.node 1) b := by
    have path := q.seg (i := 1) (j := Q.len) (by omega) le_rfl
    rw [q.2.1] at path
    exact path
  have last : X.edge (X.len-1) = P.edge (P.len-2) := by
    change P.edge (0+(P.len-1-0-1)) = _
    rw [show 0+(P.len-1-0-1) = P.len-2 by omega]
  have str : Straight (X.chain Y) := by
    apply joinStraight (w.straight.seg (by omega)) (st.seg le_rfl)
    intro _ _ eq
    rw [last] at eq
    change P.edge (P.len-2) = Q.edge 1 at eq
    rw [e] at eq
    apply safe
    left
    exact powerUnique h (u := !u) (r := P.edge (P.len-2))
      (by rw [zpow_zero,one_mul]; exact eq.symm)
  have clean := cleanJoin l m (efficientSeg w.clean.1 (by omega) (by omega))
    (efficientSeg eff (by omega) le_rfl) (by omega) (mergeCross w e safe)
  have num : (X.chain Y).len = X.len+Y.len := rfl
  have ok := walkOf (E := E) (l.chain m) w.first mb (by omega) str clean
    (Pass.chain (P := X) (Q := Y) (w.mem.seg (by omega)) (mem.seg le_rfl))
  have := maxP _ ok
  refine ⟨_,ok,by omega,?_,?_,?_⟩
  · intro big
    simp only [Route.chain,if_pos (show P.len-3 < X.len by omega)]
    change P.edge (0+(P.len-3)) = _
    rw [Nat.zero_add]
  · simp only [Route.chain,if_pos (show P.len-2 < X.len by omega)]
    change P.edge (0+(P.len-2)) = _
    rw [Nat.zero_add]
  · simp only [Route.chain,if_neg (show ¬ P.len-1 < X.len by omega),
      show P.len-1-X.len = 0 by omega]
    exact e

theorem blockMove (h : Laws A) (w : Walk A u R E P)
    (maxP : ∀ W, Walk A u R E W → W.len ≤ P.len)
    (e : P.edge (P.len-1) = A.gen (!u) ^ n * P.edge (P.len-2))
    (q : Links A Q (P.node P.len) b) (mb : Mark A u R b)
    (st : Straight Q) (len : 2 ≤ Q.len) (eff : Efficient A Q 2)
    (mem : Pass (fun r => r ∈ E) Q)
    (f : InCopy A d (Q.edge 0)) (m : InCopy A d (Q.edge 1))
    {N : Finset ℤ} (okN : ∀ t, FitsEnd A u R E P.len (P.edge (P.len-3))
      (P.edge (P.len-2)) t → t ∈ N) :
    ∃ p, P.edge (P.len-1) = p*d ∧
      Jam A (!u) (Danger A u P.len (P.edge (P.len-3)) (P.edge (P.len-2))) N n p := by
  by_cases touch : P.edge (P.len-1) = Q.edge 0
  · have path := q
    rw [w.lastLine] at path
    obtain ⟨p,y,i,ep,ey,run⟩ := moveRun h path st len f m
    refine ⟨_,touch.trans ep,y,i,run,?_⟩
    have next : Q.edge 1 = A.gen (!u) ^ (n+i) * P.edge (P.len-2) := by
      rw [ey,run.2.2.2,mul_assoc,← ep,← touch,e,show n+i = i+n by omega,zpow_add,mul_assoc]
    by_cases bad : Danger A u P.len (P.edge (P.len-3)) (P.edge (P.len-2)) (n+i)
    · exact Or.inl bad
    exact Or.inr (okN _ (mergeFit w maxP q mb st len eff mem touch next bad h))
  by_contra no
  have safe : ∀ p, P.edge (P.len-1) = p*d → ¬ ∃ y, Runs A (!u) p y (-n) := by
    rintro p ep ⟨y,run⟩
    exact no ⟨_,ep,y,-n,run,Or.inl (Or.inl (by omega))⟩
  have cut := preventCross h w e q st len f m safe
  have clean := cleanJoin w.path q w.clean.1 eff (by omega) cut
  have str := joinStraight w.straight st (fun _ _ => touch)
  have num : (P.chain Q).len = P.len+Q.len := rfl
  have := maxP _ (walkOf (w.path.chain q) w.first mb (by omega) str clean (w.mem.chain mem))
  omega

end
section
variable {A} {P Q : Route G} {a b : Node G} {R S E : Finset G} {g d r s x y z : G}
    {Z : Set (Node G)} {u v : Bool} {L : ℕ} {n k : ℤ} {N : Finset ℤ}

theorem trapAt (h : Laws A) (bad : Bad R S) (spell : Spells A u S g Z R E)
    (w : Walk A u R E P) (maxP : ∀ W, Walk A u R E W → W.len ≤ P.len)
    (e : P.edge (P.len-1) = A.gen (!u) ^ n * P.edge (P.len-2))
    (okN : ∀ t, FitsEnd A u R E P.len (P.edge (P.len-3)) (P.edge (P.len-2)) t → t ∈ N) :
    ∃ C, Trap A u S g Z (Danger A u P.len (P.edge (P.len-3)) (P.edge (P.len-2))) N n C := by
  let r := P.edge (P.len-1)
  obtain ⟨C,mem⟩ := finitePowers h u r R (fun i => A.gen u ^ i * r ∈ R) (fun _ m => m)
  refine ⟨C,?_,?_⟩
  · obtain ⟨x,xm,eq⟩ := w.last
    obtain ⟨i,f⟩ := onLine (eq.symm.trans w.lastLine)
    exact ⟨i,(mem i).mpr (f ▸ xm)⟩
  intro k km s sm sz
  have rm := (mem k).mp km
  obtain ⟨x,ne,xr,xs⟩ := bad.2.2 _ rm s sm
  by_cases eq : line A u s = line A u (x*s)
  · obtain ⟨i,f⟩ := onLine eq.symm
    have xi : x = A.gen u ^ i := mul_right_cancel f
    refine Or.inr ⟨i,?_,by rw [← xi]; exact xs,(mem _).mpr ?_⟩
    · intro zero
      exact ne (by rw [xi,zero,zpow_zero])
    · rw [show k+i = i+k by omega,zpow_add,mul_assoc,← xi]
      exact xr
  obtain ⟨Q,q,st,len,f,m,eff,pass⟩ := spell _ rm s sm _ xs sz eq
  have start : line A u (A.gen u ^ k * r) = P.node P.len :=
    (linePower _ _ _ _).trans w.lastLine.symm
  rw [start,mul_assoc,mul_inv_cancel_left] at q
  obtain ⟨p,ep,jam⟩ := blockMove h w maxP e q ⟨_,xr,rfl⟩ st len eff pass f m okN
  exact Or.inl ⟨p,corrected ep,jam⟩

theorem formBlock (h : Laws A) (good : Good A u S g Z) (ma : a ∈ Z)
    (bad : Bad R S) : ∃ D N, Blocked A u S g Z D N := by
  obtain ⟨E,spell⟩ := spellExists good R
  have ex : ∃ L, ∃ P, Walk A u R E P ∧ P.len = L := by
    obtain ⟨P,w⟩ := firstWalk h good ma bad spell
    exact ⟨_,P,w,rfl⟩
  obtain ⟨L,⟨P,w,rfl⟩,best⟩ := boundedMax ex (N := E.card) (by
    rintro n ⟨P,w,rfl⟩
    exact walkBound h w)
  let r := P.edge (P.len-3)
  let x := P.edge (P.len-2)
  obtain ⟨N,mem⟩ := finitePowers h (!u) x E (FitsEnd A u R E P.len r x) (by
    rintro n ⟨Q,t,len,_,_,last⟩
    have sz := t.size
    rw [← last]
    exact t.mem _ (by omega))
  refine ⟨Danger A u P.len r x,N,?_,fun n nm => ((mem n).mp nm).nz,Or.inl rfl,
    fun _ _ => dangerGap h w,?_⟩
  · obtain ⟨n,_,eq⟩ := w.lastPower
    exact ⟨n,(mem n).mpr ⟨P,w,rfl,fun _ => rfl,rfl,eq⟩⟩
  intro n nm
  obtain ⟨Q,t,len,prev,last,eq⟩ := (mem n).mp nm
  have mx : ∀ V, Walk A u R E V → V.len ≤ Q.len := by
    intro V ok
    rw [len]
    exact best _ ⟨V,ok,rfl⟩
  have power : Q.edge (Q.len-1) = A.gen (!u) ^ n * Q.edge (Q.len-2) := by
    rw [len,last,eq]
  have okN : ∀ i, FitsEnd A u R E Q.len (Q.edge (Q.len-3)) (Q.edge (Q.len-2)) i → i ∈ N := by
    intro i f
    rw [len,last] at f
    obtain ⟨V,ok,size,old,y,z⟩ := f
    exact (mem _).mpr ⟨V,ok,size,fun big => (old big).trans (prev big),y,z⟩
  have same : Danger A u P.len r x = Danger A u Q.len (Q.edge (Q.len-3)) (Q.edge (Q.len-2)) := by
    rw [len,last]
    funext i
    by_cases big : 3 ≤ P.len
    · rw [prev big]
    · simp [Danger,big]
  rw [same]
  exact trapAt h bad spell t mx power okN

variable (A) in
theorem horizontal (h : Laws A) {R S : Finset G} (bad : Bad R S)
    {g : G} {Z : Set (Node G)} (good : Good A false S g Z)
    {c d : Node G} (hc : c ∈ Z) (hd : d ∈ Z) (hne : c ≠ d) : False := by
  obtain ⟨D,N,block⟩ := formBlock h good hc bad
  exact noHorizontalBlock h good hc hd hne block

variable (A) in
theorem vertical (h : Laws A) {R S : Finset G} (bad : Bad R S)
    {g : G} {Z : Set (Node G)} (good : Good A true S g Z)
    {c d : Node G} (hc : c ∈ Z) (hd : d ∈ Z) (hne : ¬ ShortTo A c d 4) :
    Shiftable A S g Z := by
  obtain ⟨D,N,block⟩ := formBlock h good hc bad
  exact noVerticalBlock h good hc hd hne block

end

section
variable {A} {P Q : Route G} {a b c p : Node G} {H K : Region G} {u v : Bool}
    {r s g d : G} {R S : Finset G} {n m : ℕ}

def Distant (A : Frame G) (u : Bool) (S : Finset G) (g : G) (p : Node G)
    (n : ℕ) : Set (Node G) :=
  {a | Mark A u S a ∧ AtCopy A g a ∧ ¬ ShortTo A p a n}

theorem distanceDown (ha : a ∈ Distant A u S g p n) (le : m ≤ n) :
    a ∈ Distant A u S g p m :=
  ⟨ha.1,ha.2.1,fun t => ha.2.2 (t.up le)⟩

theorem farStep (per : Peripheral A H g p) (cp : AtCopy A g a)
    (far : ¬ ShortTo A p a 4) (step : Stroke A a b r) (mem : r ∈ H.edges) :
    InCopy A g r := by
  by_contra out
  exact far (contact per cp mem out step.first)

theorem startsIn (per : Peripheral A H g p) (cp : AtCopy A g a)
    (far : ¬ ShortTo A p a 10) (k : Links A P a b) (ins : Inside H P) :
    ∀ i < P.len, i ≤ 1 → InCopy A g (P.edge i) := by
  have first : 0 < P.len → InCopy A g (P.edge 0) := by
    intro pos
    have step := k.2.2 0 pos
    rw [k.1] at step
    exact farStep per cp (fun near => far (near.up (by omega))) step (ins.2 0 pos)
  intro i hi le
  by_cases e : i = 0
  · subst i
    exact first hi
  rw [show i = 1 by omega] at hi ⊢
  have one := k.2.2 0 (by omega)
  have mid : AtCopy A g (P.node 1) := ⟨_,first (by omega),one.second⟩
  exact farStep per mid (fun near => far ((near.add (shortStart k (by omega)).flip).up
    (by omega))) (k.2.2 1 hi) (ins.2 1 hi)

theorem evenStart (k : Links A P a b) (ne : a ≠ b) (e : a.1 = b.1) : 2 ≤ P.len := by
  have pos := k.positive ne
  by_contra small
  obtain ⟨u,f,l⟩ := k.2.2 0 pos
  rw [k.1] at f
  rw [show 0+1 = P.len by omega,k.2.1] at l
  rw [f,l] at e
  change u = (!u) at e
  cases u <;> contradiction

theorem Mark.type (ma : Mark A u S a) : a.1 = u := by
  obtain ⟨_,_,rfl⟩ := ma
  rfl

theorem Mark.mem (ma : Mark A u S a) (ks : Holds A u S K) : a ∈ K.nodes := by
  obtain ⟨s,sm,rfl⟩ := ma
  exact ks.2 s sm

theorem almostLast (k : Links A P a b) (t : Shortest A P) :
    ∀ n, ShortTo A a (P.node (P.len-1)) n → P.len ≤ n+1 := by
  intro n short
  have := (short.add (shortEnd k (i := P.len-1) (by omega))).bound k t
  omega

theorem farGood (h : Laws A) (ks : Holds A u S K) (per : Peripheral A K g p) :
    Good A u S g (Distant A u S g p 10) := by
  rintro c ⟨mc,cp,far⟩
  refine ⟨mc,?_⟩
  intro s sm ne
  have cm := Mark.mem mc ks
  obtain ⟨P,k,t⟩ := shortestNode ks.1 cm (ks.2 s sm) h
  have l := evenStart k ne (Mark.type mc)
  have front := startsIn per cp far k (tightInside h ks.1 cm (ks.2 s sm) k t)
  exact ⟨P,k,t.straight k,l,front 0 (by omega) (by omega),front 1 l le_rfl,almostLast k t⟩

def Routed (A : Frame G) (g : G) (c b : Node G) : Prop :=
  ∃ P, Links A P c b ∧ Straight P ∧ 2 ≤ P.len ∧ InCopy A g (P.edge 0) ∧
    InCopy A g (P.edge 1) ∧
    ∀ n : ℕ, ShortTo A c (P.node (P.len - 1)) n → P.len ≤ n + 1

theorem appendTarget (k : Links A P a b) (t : Shortest A P) (pos : 0 < P.len)
    (step : Stroke A b c r) (ne : a ≠ c) (same : a.1 = c.1)
    (front : ∀ i < P.len, i ≤ 1 → InCopy A g (P.edge i))
    (last : P.len = 1 → InCopy A g r) : Routed A g a c := by
  by_cases cancel : P.edge (P.len-1) = r
  · have q := k.seg (i := 0) (j := P.len-1) (by omega) (by omega)
    have tq := t.seg k (i := 0) (j := P.len-1) (by omega) (by omega)
    have back := (k.2.2 (P.len-1) (by omega)).symm
    rw [show P.len-1+1 = P.len by omega,k.2.1,cancel] at back
    have eq := (back.next step.first).trans (step.next step.first).symm
    rw [k.1,eq] at q
    have l := evenStart q ne same
    refine ⟨_,q,tq.straight q,l,?_,?_,almostLast q tq⟩
    · exact front 0 pos (by omega)
    · change 2 ≤ P.len-1-0 at l
      exact front 1 (by omega) le_rfl
  let B := Route.one b c r
  have l : Links A B b c := step.one
  have str : Straight (P.chain B) :=
    joinStraight (t.straight k) (by intro i hi; change i+1 < 1 at hi; omega)
      (fun _ _ => cancel)
  have size : (P.chain B).len = P.len+1 := rfl
  refine ⟨_,k.chain l,str,by omega,?_,?_,?_⟩
  · simpa [Route.chain,pos] using front 0 pos (by omega)
  · by_cases big : 1 < P.len
    · simpa [Route.chain,big] using front 1 big le_rfl
    · simpa [Route.chain,big,B,Route.one] using last (by omega)
  · intro n near
    rw [show (P.chain B).len-1 = P.len by omega,Route.chain_left k l le_rfl,k.2.1] at near
    have := near.bound k t
    omega

theorem shiftedRoute (h : Laws A) (ks : Holds A true S K) (per : Peripheral A K g p)
    {z : ℤ} (shift : ∀ s ∈ S, line A true s ∈ Distant A true S g p 10 →
      InCopy A g (A.gen true ^ (-z) * s))
    (cp : AtCopy A g a) (atp : a.1 = false) (far : ¬ ShortTo A p a 12)
    (sm : s ∈ S) (ne : a ≠ line A false (A.gen true ^ (-z) * s)) :
    Routed A g a (line A false (A.gen true ^ (-z) * s)) := by
  have am := cp.mem ks.1 per.1
  obtain ⟨P,k,t⟩ := shortestNode ks.1 am (ks.2 s sm) h
  have pos := k.positive (by
    intro e
    have eq : a.1 = true := congrArg Prod.fst e
    rw [atp] at eq
    contradiction)
  have front := startsIn per cp (fun w => far (w.up (by omega))) k
    (tightInside h ks.1 am (ks.2 s sm) k t)
  have step : Stroke A (line A true s) (line A false (A.gen true ^ (-z) * s))
      (A.gen true ^ (-z) * s) := ⟨true,(linePower _ _ _ _).symm,rfl⟩
  apply appendTarget k t pos step ne atp front
  intro one
  apply shift s sm
  refine ⟨⟨s,sm,rfl⟩,?_,?_⟩
  · have eq := (k.2.2 0 pos).second
    rw [show 0+1 = P.len by omega,k.2.1] at eq
    exact ⟨_,front 0 pos (by omega),eq⟩
  · intro near
    exact far ((near.add (show ShortTo A a (line A true s) 1 from ⟨P,k,by omega⟩).flip).up
      (by omega))

theorem verticalClose (h : Laws A) (bad : Bad R S) (ks : Holds A true S K)
    (per : Peripheral A K g p) (ca : a ∈ Distant A true S g p 14)
    (cb : b ∈ Distant A true S g p 14) : ShortTo A a b 4 := by
  classical
  by_contra far
  obtain ⟨z,shift⟩ := vertical A h bad (farGood h ks per)
    (distanceDown ca (by omega)) (distanceDown cb (by omega)) far
  let f := fun s => A.gen true ^ (-z) * s
  let T := S.image f
  let Z := Distant A false T g p 12
  have good : Good A false T g Z := by
    rintro c ⟨mc,cp,fc⟩
    refine ⟨mc,?_⟩
    intro w wm ne
    obtain ⟨s,sm,rfl⟩ := Finset.mem_image.mp wm
    exact shiftedRoute h ks per shift cp (Mark.type mc) fc sm ne
  have get : ∀ c ∈ Distant A true S g p 14, ∃ d ∈ Z, ShortTo A c d 1 := by
    rintro c ha
    obtain ⟨x,xm,e⟩ := ha.1
    subst c
    have step : Stroke A (line A true x) (line A false (f x)) (f x) :=
      ⟨true,(linePower _ _ _ _).symm,rfl⟩
    have near := shortEdge step
    exact ⟨_,⟨⟨_,Finset.mem_image_of_mem f xm,rfl⟩,
      copyLine (shift x xm (distanceDown ha (by omega))) _,
      fun small => ha.2.2 ((small.add near.flip).up (by omega))⟩,near⟩
  obtain ⟨c,cm,ac⟩ := get a ca
  obtain ⟨d,dm,bd⟩ := get b cb
  apply horizontal A h (shiftedBad bad (A.gen true ^ (-z))) good cm dm
  intro e
  subst d
  exact far ((ac.add bd.flip).up (by omega))

theorem farClose (h : Laws A) (bad : Bad R S) (ks : Holds A u S K)
    (per : Peripheral A K g p) (ca : a ∈ Distant A u S g p 14)
    (cb : b ∈ Distant A u S g p 14) : ShortTo A a b 4 := by
  cases u with
  | true => exact verticalClose h bad ks per ca cb
  | false =>
    by_cases e : a = b
    · subst b
      exact shortSelf _ _ _
    exact (horizontal A h bad (farGood h ks per) (distanceDown ca (by omega))
      (distanceDown cb (by omega)) e).elim

end

section
variable {A} {P Q : Route G} {a b c p : Node G} {H K : Region G} {u v : Bool}
    {r s g d : G} {R S : Finset G} {n m i : ℕ}

def Stops (A : Frame G) (P : Route G) (g : G) (i : ℕ) : Prop :=
  i ≤ P.len ∧ Arc A g P 0 i ∧ (i < P.len → ¬ InCopy A g (P.edge i))

theorem findStop (A : Frame G) (P : Route G) (g : G) : ∃ i, Stops A P g i := by
  classical
  have ex : ∃ i, i < P.len → ¬ InCopy A g (P.edge i) := ⟨P.len,fun l => by omega⟩
  refine ⟨Nat.find ex,Nat.find_min' ex (m := P.len) (fun l => by omega),?_,Nat.find_spec ex⟩
  intro i _ hi
  by_contra no
  exact Nat.find_min ex hi (fun _ => no)

theorem Stops.initial (stop : Stops A P g i) (f : InCopy A g (P.edge 0))
    (pos : 0 < P.len) : 0 < i := by
  by_contra no
  have eq : i = 0 := by omega
  subst i
  exact stop.2.2 pos f

theorem Stops.endpoint (stop : Stops A P g i) (k : Links A P a b)
    (pos : 0 < i) : AtCopy A g (P.node i) := by
  have hi := stop.1
  have e := (k.2.2 (i-1) (by omega)).second
  rw [show i-1+1 = i by omega] at e
  exact ⟨_,stop.2.1 _ (by omega) (by omega),e⟩

theorem Stops.near (stop : Stops A P g i) (k : Links A P a b)
    (pos : 0 < i) (per : Peripheral A H g p) (ins : Inside H P) (early : i < P.len) :
    ShortTo A p (P.node i) 4 :=
  contact per (stop.endpoint k pos) (ins.2 _ early) (stop.2.2 early) (k.2.2 i early).first

theorem copyUnshift (hr : InCopy A (g*d) (r*d)) : InCopy A g r := by
  have := copyShift hr d⁻¹
  rw [mul_inv_cancel_right,mul_inv_cancel_right] at this
  exact this

theorem AtCopy.shift (ha : AtCopy A g a) (d : G) : AtCopy A (g*d) (moveNode d a) := by
  obtain ⟨r,rg,e⟩ := ha
  exact ⟨_,copyShift rg d,(congrArg (moveNode d) e).trans (lineMove A a.1 r d)⟩

theorem Stops.shift (stop : Stops A P g i) (d : G) : Stops A (P.shift d) (g*d) i :=
  ⟨stop.1,fun x l r => copyShift (stop.2.1 x l r) d,
    fun early bad => stop.2.2 early (copyUnshift (d := d) bad)⟩

theorem forceCopy (hc : ClosedRegion A H) (k : Links A P a b) (t : Shortest A P)
    (ins : Inside H P) (stop : Stops A P g i) (big : 100 ≤ i) :
    FullCopy A H g := by
  have up := stop.1
  have hi : 100 ≤ P.len := by omega
  have l := k.seg (i := 0) (by omega) hi
  have w := t.seg k (i := 0) (by omega) hi
  have pass : Pass (fun r => r ∈ H.edges) (P.seg 0 100) := Pass.seg ins.2 hi
  apply hc.2.2.2 g _ _ _ l (w.simple l) rfl
    (insideFromPass hc (ins.1 0 (by omega)) l pass)
  intro j hj
  change j < 100 at hj
  exact stop.2.1 (0+j) (by omega) (by omega)

theorem focusDirects (h : Laws A) (ks : Holds A u S K) (per : Peripheral A K g p)
    (ca : a ∈ Distant A u S g p 14)
    (root : Node G) (rm : root ∈ K.nodes) (q : Links A Q a root) (tq : Shortest A Q) (sz : Q.len ≤ 200)
    (best : ∀ c ∈ Distant A u S g p 14, ShortTo A root c Q.len)
    (base : root = p ∨ ¬ ShortTo A p a 114) :
    ∃ s, Directs A u S a s := by
  obtain ⟨x,xg,e⟩ := ca.2.1
  have choose : ∃ s, InCopy A g s ∧ a = line A u s ∧ (0 < Q.len → Q.edge 0 = s) := by
    by_cases l : 0 < Q.len
    · have first := (q.2.2 0 l).first
      rw [q.1,Mark.type ca.1] at first
      exact ⟨_,startsIn per ca.2.1 (fun w => ca.2.2 (w.up (by omega))) q
        (tightInside h ks.1 (Mark.mem ca.1 ks) rm q tq) 0 l (by omega),first,fun _ => rfl⟩
    · rw [Mark.type ca.1] at e
      exact ⟨x,xg,e,fun pos => (l pos).elim⟩
  obtain ⟨s,atS,es,first⟩ := choose
  refine ⟨s,es,?_⟩
  intro y ym ne d H hc left right
  have ma := Mark.mem ca.1 ks
  obtain ⟨P,k,t⟩ := shortestNode ks.1 ma (ks.2 y ym) h
  have ins := tightInside h ks.1 ma (ks.2 y ym) k t
  have pos := k.positive ne
  have start := startsIn per ca.2.1 (fun w => ca.2.2 (w.up (by omega))) k ins 0 pos (by omega)
  obtain ⟨i,stop⟩ := findStop A P g
  have ip := stop.initial start pos
  have l := k.shift d
  rw [lineMove A u y] at l
  have v := shortestShift k t d
  have inside := tightInside h hc left right l v
  by_cases big : 100 ≤ i
  · have full := forceCopy hc l v inside (stop.shift d) big
    exact full _ (copyShift atS d)
  have short : ShortTo A root (P.node i) Q.len := by
    by_cases early : i < P.len
    · have near := stop.near k ip per ins early
      rcases base with rootEq | far
      · rw [← rootEq] at near
        have lower : 14 < Q.len := by
          by_contra small
          apply ca.2.2
          rw [← rootEq]
          exact (show ShortTo A a root 14 from ⟨Q,q,by omega⟩).flip
        exact near.up (by omega)
      exact (far ((near.add (shortStart k stop.1).flip).up (by omega))).elim
    have eq : i = P.len := by have := stop.1; omega
    by_cases near : ShortTo A p (P.node i) 14
    · rcases base with rootEq | far
      · rw [← rootEq] at near
        have lower : 14 < Q.len := by
          by_contra small
          apply ca.2.2
          rw [← rootEq]
          exact (show ShortTo A a root 14 from ⟨Q,q,by omega⟩).flip
        exact near.up (by omega)
      exact (far ((near.add (shortStart k stop.1).flip).up (by omega))).elim
    exact best _ ⟨⟨y,ym,by rw [eq,k.2.1]⟩,stop.endpoint k ip,near⟩
  have path := k.seg (i := 0) (by omega) stop.1
  rw [k.1] at path
  have rel := t.seg k (i := 0) (by omega) stop.1
  have above := ((show ShortTo A a root Q.len from ⟨Q,q,le_rfl⟩).add short).bound path rel
  change i-0 ≤ Q.len+Q.len at above
  have m : 0 < Q.len := by omega
  have same := (commonStart h q path (tq.straight q) (rel.straight path)
    (by change Q.len+(i-0) ≤ 4000; omega) short
    (by change Q.len+(i-0) > Q.len; omega) m (by change 0 < i-0; omega)).1
  have eq : s = P.edge 0 := (first m).symm.trans same
  rw [eq]
  exact inside.2 0 pos

end
section
variable {A} {p : Node G} {H K : Region G} {u : Bool}
    {g : G} {R S : Finset G}

theorem getDirection (h : Laws A) (m : MinimalPair A u R S H K)
    (per : Peripheral A K g p) : ∃ a s, Mark A u S a ∧ Directs A u S a s := by
  have ks := m.2.2.1
  obtain ⟨b,bm,bc,bf⟩ := farMark h (minimalSwap A m) per
  have cb : b ∈ Distant A u S g p 14 := ⟨bm,bc,fun w => bf (w.up (by omega))⟩
  have rootEx : ∃ root ∈ K.nodes, ∀ c ∈ Distant A u S g p 14,
      ShortTo A root c 200 ∧ (root = p ∨ ¬ ShortTo A p c 114) := by
    by_cases close : ShortTo A p b 120
    · refine ⟨p,AtCopy.mem per.2.1 ks.1 per.1,?_⟩
      intro c cm
      exact ⟨(close.add (farClose h m.1 ks per cb cm)).up (by omega), Or.inl rfl⟩
    · refine ⟨b,bm.mem ks,?_⟩
      intro c cm
      have near := farClose h m.1 ks per cb cm
      exact ⟨near.up (by omega),Or.inr (fun w => close ((w.add near.flip).up (by omega)))⟩
  obtain ⟨root,rm,allC⟩ := rootEx
  have ex : ∃ n, ∃ c ∈ Distant A u S g p 14, ∃ P,
      Links A P c root ∧ Shortest A P ∧ P.len = n := by
    obtain ⟨P,k,t⟩ := shortestNode ks.1 (bm.mem ks) rm h
    exact ⟨_,b,cb,P,k,t,rfl⟩
  obtain ⟨n,⟨a,ca,Q,q,tq,eq⟩,maxn⟩ := boundedMax ex (N := 200) (by
    rintro n ⟨c,cm,P,k,t,rfl⟩
    exact (allC c cm).1.flip.bound k t)
  have best : ∀ c ∈ Distant A u S g p 14, ShortTo A root c Q.len := by
    intro c cm
    obtain ⟨P,k,t⟩ := shortestNode ks.1 (Mark.mem cm.1 ks) rm h
    rw [eq]
    exact ⟨P.back,k.back,maxn P.len ⟨c,cm,P,k,t,rfl⟩⟩
  obtain ⟨s,dir⟩ := focusDirects h ks per ca root rm q tq
    ((allC a ca).1.flip.bound q tq) best (allC a ca).2
  exact ⟨a,s,ca.1,dir⟩

variable (A) in
theorem oneLeaf (h : Laws A) {u : Bool} {R S : Finset G} {H K : Region G}
    (m : MinimalPair A u R S H K) (r : HasLeaf A H) (s : ¬ HasLeaf A K) : False := by
  obtain ⟨a,ha,x,hx,h1,h2⟩ := r
  have ks := m.2.2.1
  obtain ⟨g,p,per⟩ := peripheralCopy A h ks.1 (twoMarked h (badSwap m.1) ks) s
  obtain ⟨b,y,mb,dir⟩ := getDirection h m per
  exact againstLeaf h m (a := a) (r := x) ⟨ha,hx,h1,h2⟩ mb dir

end

section
variable {A} {P Q : Route G} {a b c p q : Node G} {H K : Region G} {u v : Bool}
    {r s g d f x y z : G} {R S : Finset G} {n m i : ℕ}

theorem farAlign (h : Laws A) (hr : Holds A u R H) (ks : Holds A u S K)
    (pr : Peripheral A H g p) (ps : Peripheral A K f q)
    (ar : line A u r ∈ Distant A u R g p 10) (as' : line A u s ∈ Distant A u S f q 10)
    (xr : x*r ∈ R) (xs : x*s ∈ S) (ne : line A u r ≠ line A u (x*r)) :
    s = r*(g⁻¹*f) := by
  let d := r⁻¹*s
  have rd : r*d = s := mul_inv_cancel_left _ _
  obtain ⟨P,k,t⟩ := shortestExists h u u r (x*r)
  have len := evenStart k ne rfl
  have l := k.shift d
  rw [lineMove,lineMove,rd,mul_assoc,rd] at l
  have inside := tightInside h hr.1 (Mark.mem ar.1 hr) (hr.2 _ xr) k t
  have v := shortestShift k t d
  have ins := tightInside h ks.1 (Mark.mem as'.1 ks) (ks.2 _ xs) l v
  have lp := startsIn pr ar.2.1 ar.2.2 k inside
  have rp := startsIn ps as'.2.1 as'.2.2 l ins
  have eq : g*d = f := copyAt h l (v.straight l) (i := 0) len
    (copyShift (lp 0 (by omega) (by omega)) d) (copyShift (lp 1 len le_rfl) d)
    (rp 0 (show 0 < P.len by omega) (by omega)) (rp 1 len le_rfl)
  rw [← eq,inv_mul_cancel_left,rd]

theorem farSingles (h : Laws A) (bad : Bad R S) (hr : Holds A u R H) (ks : Holds A u S K)
    (pr : Peripheral A H g p) (ps : Peripheral A K f q)
    (ar : a ∈ Distant A u R g p 10) (bs : b ∈ Distant A u S f q 10) :
    ∃ r, Alone A u R a r ∧ Alone A u S b (r*(g⁻¹*f)) := by
  apply pairTips h ar.1 bs.1
  intro r er s es tips
  subst a
  subst b
  rcases tips with ⟨lo,hi⟩ | ⟨hi,lo⟩
  · obtain ⟨x,xr,xs,ne,_⟩ := offLine bad lo hi
    exact farAlign h hr ks pr ps ar bs xr xs ne
  · obtain ⟨x,xs,xr,_,ne⟩ := offLine (badSwap bad) lo hi
    exact farAlign h hr ks pr ps ar bs xr xs ne

structure Sole (A : Frame G) (u : Bool) (R : Finset G) (g : G) (p : Node G) (r : G) : Prop where
  solo : Alone A u R (line A u r) r
  pin : AtCopy A g (line A u r)
  far : ¬ ShortTo A p (line A u r) 40
  only : ∀ a ∈ Distant A u R g p 10, a = line A u r

theorem matchSole (h : Laws A) (m : MinimalPair A u R S H K)
    (pr : Peripheral A H g p) (ps : Peripheral A K f q) :
    ∃ r, Sole A u R g p r ∧ Sole A u S f q (r*(g⁻¹*f)) := by
  obtain ⟨a,ma,ca,fa⟩ := farMark h m pr
  obtain ⟨b,mb,cb,fb⟩ := farMark h (minimalSwap A m) ps
  have ar : a ∈ Distant A u R g p 10 := ⟨ma,ca,fun t => fa (t.up (by omega))⟩
  have bs : b ∈ Distant A u S f q 10 := ⟨mb,cb,fun t => fb (t.up (by omega))⟩
  obtain ⟨r,ra,sb⟩ := farSingles h m.1 m.2.1 m.2.2.1 pr ps ar bs
  obtain ⟨rm,rfl,ru⟩ := ra
  obtain ⟨sm,rfl,su⟩ := sb
  refine ⟨r,⟨⟨rm,rfl,ru⟩,ca,fa,?_⟩,⟨⟨sm,rfl,su⟩,cb,fb,?_⟩⟩
  · intro c cm
    obtain ⟨x,xa,ya⟩ := farSingles h m.1 m.2.1 m.2.2.1 pr ps cm bs
    have eq : x = r := mul_right_cancel (su _ ya.1 ya.2.1)
    rw [xa.2.1,eq]
  · intro c cm
    obtain ⟨x,xa,ya⟩ := farSingles h m.1 m.2.1 m.2.2.1 pr ps ar cm
    have eq := ru _ xa.1 xa.2.1
    rw [ya.2.1,eq]

theorem Sole.stopping (sr : Sole A u R g p r) (per : Peripheral A H g p)
    (k : Links A P (line A u r) (line A u x)) (mem : x ∈ R)
    (ne : line A u r ≠ line A u x) (ins : Inside H P) (stop : Stops A P g i) :
    0 < i ∧ ShortTo A p (P.node i) 10 := by
  have pos := k.positive ne
  have ip := stop.initial
    (startsIn per sr.pin (fun w => sr.far (w.up (by omega))) k ins 0 pos (by omega)) pos
  refine ⟨ip,?_⟩
  by_cases early : i < P.len
  · exact (stop.near k ip per ins early).up (by omega)
  by_contra far
  have e : P.node i = line A u x := by
    rw [show i = P.len by have := stop.1; omega,k.2.1]
  have eq := sr.only _ ⟨⟨x,mem,e⟩,stop.endpoint k ip,far⟩
  exact ne (eq.symm.trans e)

def Access (A : Frame G) (H : Region G) (g : G) (a : Node G) : Prop :=
  ∃ P b, Links A P a b ∧ 2 ≤ P.len ∧ Straight P ∧ Inside H P ∧ Pass (InCopy A g) P

theorem fullAccess (h : Laws A) (hc : ClosedRegion A H)
    (full : FullCopy A H g) (ca : AtCopy A g a) : Access A H g a := by
  obtain ⟨P,b,k,st,w,len⟩ := copyWalk h ca 2
  exact ⟨P,b,k,by omega,st,insideFromPass hc (ca.mem hc full) k
    (fun i hi => full _ (w i hi)),w⟩

theorem Access.mem (acc : Access A H g a) : a ∈ H.nodes := by
  obtain ⟨P,b,k,_,_,ins,_⟩ := acc
  rw [← k.1]
  exact ins.1 _ (by omega)

theorem Access.kept (acc : Access A H f a) (h : Laws A) (per : Peripheral A H g p)
    (diff : g ≠ f) : Retain A g p a := by
  intro cp
  by_contra far
  obtain ⟨P,b,k,len,st,ins,w⟩ := acc
  have both := startsIn per cp (fun s => far (s.up (by omega))) k ins
  exact diff (copyAt h k st (i := 0) len
    (both 0 (by omega) (by omega)) (both 1 len le_rfl) (w 0 (by omega)) (w 1 len))

theorem accessOnPath (hc : ClosedRegion A H) (k : Links A P a b) (t : Shortest A P)
    (ins : Inside H P) (stop : Stops A P g i) (low : 2 ≤ m) (up : m ≤ i) :
    Access A H g (P.node m) := by
  have hi := stop.1
  have sz : m ≤ P.len := by omega
  have q := k.seg (i := 0) (by omega) sz
  have v := t.seg k (i := 0) (by omega) sz
  have w : Pass (fun s => s ∈ H.edges) (P.seg 0 m) := Pass.seg ins.2 sz
  have arc : Arc A g P 0 m := fun x l r => stop.2.1 x l (by omega)
  exact ⟨_,_,q.back,low,(v.straight q).back,insideFromPass hc (ins.1 m sz) q.back w.back,
    (arcPass arc).back⟩

end

section
variable {A} {P Q : Route G} {a b c p q : Node G} {H K : Region G} {u v : Bool}
    {r s g d f x y z : G} {R S : Finset G} {n m i : ℕ}

def Guide (A : Frame G) (u : Bool) (r g : G) (p : Node G) (v : Bool) (z : G) :=
  ∃ P i b, Links A P (line A u r) b ∧ Shortest A P ∧ Stops A P g i ∧
    ShortTo A p (P.node i) 10 ∧ P.node (i-20) = line A v (z*r)

theorem guidePair (h : Laws A) (bad : Bad R S) (hr : Holds A u R H) (ks : Holds A u S K)
    (pr : Peripheral A H g p) (ps : Peripheral A K (g*d) q)
    (sr : Sole A u R g p r) (ss : Sole A u S (g*d) q (r*d)) :
    ∃ v z, Guide A u r g p v z ∧ Guide A u (r*d) (g*d) q v z := by
  obtain ⟨x,ne,xr,xs⟩ := bad.2.2 _ sr.solo.1 _ ss.solo.1
  obtain ⟨P,k,t⟩ := shortestExists h u u r (x*r)
  have ins := tightInside h hr.1 (hr.2 _ sr.solo.1) (hr.2 _ xr) k t
  obtain ⟨i,stop⟩ := findStop A P g
  obtain ⟨ip,near⟩ := sr.stopping pr k xr (sr.solo.off ne xr) ins stop
  have l := k.shift d
  rw [lineMove,lineMove,mul_assoc] at l
  have v := shortestShift k t d
  have ins' := tightInside h ks.1 (ks.2 _ ss.solo.1) (ks.2 _ xs) l v
  have near' := (ss.stopping ps l xs (ss.solo.off ne xs) ins' (stop.shift d)).2
  have up := stop.1
  obtain ⟨w,e,_⟩ := k.2.2 (i-20) (by omega)
  let z := P.edge (i-20)*r⁻¹
  have eq : P.node (i-20) = line A w (z*r) := by
    rw [show z*r = P.edge (i-20) from inv_mul_cancel_right _ _]
    exact e
  refine ⟨w,z,⟨P,i,_,k,t,stop,near,eq⟩,P.shift d,i,_,l,v,stop.shift d,near',?_⟩
  change moveNode d (P.node (i-20)) = _
  rw [eq,lineMove,mul_assoc]

theorem guideSize (sr : Sole A u R g p r)
    (k : Links A P (line A u r) b) (stop : Stops A P g i) (near : ShortTo A p (P.node i) 10) :
    30 < i := by
  by_contra small
  exact sr.far ((near.add (shortStart k stop.1).flip).up (by omega))

theorem Guide.kept (guide : Guide A u r g p v z) (sr : Sole A u R g p r)
    (hc : ClosedRegion A H) (per : Peripheral A H g p) :
    line A v (z*r) ∈ H.nodes ∧ Retain A g p (line A v (z*r)) := by
  obtain ⟨P,i,b,k,t,stop,near,e⟩ := guide
  have size := guideSize sr k stop near
  have up := stop.1
  have eq := (k.2.2 (i-20) (by omega)).first
  have cp : AtCopy A g (P.node (i-20)) :=
    ⟨_,stop.2.1 _ (by omega) (by omega),eq⟩
  rw [← e]
  exact ⟨cp.mem hc per.1,fun _ =>
    (near.add (shortPart k (i := i-20) (by omega) up).flip).up (by omega)⟩

theorem Guide.transport (guide : Guide A u r g p v z) (h : Laws A)
    (sr : Sole A u R g p r) (hr : Holds A u R H) (per : Peripheral A H g p)
    (xm : x ∈ R) (ne : line A u r ≠ line A u x)
    (kc : ClosedRegion A K) (left : line A u (r*d) ∈ K.nodes)
    (right : line A u (x*d) ∈ K.nodes) :
    Access A K (g*d) (line A v (z*(r*d))) := by
  obtain ⟨P,i,b,k,t,stop,near,e⟩ := guide
  have size := guideSize sr k stop near
  obtain ⟨Q,l,w⟩ := shortestExists h u u r x
  have ins := tightInside h hr.1 (hr.2 _ sr.solo.1) (hr.2 _ xm) l w
  obtain ⟨j,stop'⟩ := findStop A Q g
  obtain ⟨_,near'⟩ := sr.stopping per l xm ne ins stop'
  have m := l.shift d
  rw [lineMove,lineMove] at m
  have wt := shortestShift l w d
  have sub := tightInside h kc left right m wt
  have target : line A v (z*(r*d)) = moveNode d (P.node (i-20)) := by
    rw [e,lineMove,mul_assoc]
  rw [target]
  by_cases big : 100 ≤ j
  · have full := forceCopy kc m wt sub (stop'.shift d) big
    have up := stop.1
    have cp : AtCopy A g (P.node (i-20)) :=
      ⟨_,stop.2.1 _ (by omega) (by omega),(k.2.2 _ (by omega)).first⟩
    exact fullAccess h kc full (cp.shift d)
  have gap := near.flip.add near'
  have leftPath := k.seg (i := 0) (by omega) stop.1
  have rightPath := l.seg (i := 0) (by omega) stop'.1
  rw [k.1] at leftPath
  rw [l.1] at rightPath
  have first := t.seg k (i := 0) (by omega) stop.1
  have bound := ((shortStart l stop'.1).add gap.flip).bound leftPath first
  change i-0 ≤ j+(10+10) at bound
  have same := samePart h leftPath rightPath first ((w.straight l).seg stop'.1)
    (by change i-0+(j-0) ≤ 4000; omega) gap (m := i-20) (by change i-20+(10+10) ≤ i-0; omega)
  have eq : P.node (i-20) = Q.node (i-20) := by
    simpa only [Route.seg,Nat.zero_add] using same.2
  rw [eq]
  exact accessOnPath kc m wt sub (stop'.shift d) (m := i-20) (by omega) (by omega)

theorem guideAll (h : Laws A) (bad : Bad R S) (hr : Holds A u R H) (ks : Holds A u S K)
    (pr : Peripheral A H g p) (sr : Sole A u R g p r) (guide : Guide A u r g p v z)
    (y : G) (ym : y ∈ S) :
    Access A K (g*(r⁻¹*y)) (line A v (z*y)) := by
  obtain ⟨x,ne,xr,xy⟩ := bad.2.2 _ sr.solo.1 y ym
  have acc := guide.transport h sr hr pr xr (sr.solo.off ne xr) ks.1 (d := r⁻¹*y)
    (by rw [mul_inv_cancel_left]; exact ks.2 _ ym)
    (by rw [mul_assoc,mul_inv_cancel_left]; exact ks.2 _ xy)
  rw [mul_inv_cancel_left] at acc
  exact acc

theorem finalTrim (h : Laws A) (m : MinimalPair A u R S H K)
    (pr : Peripheral A H g p) (ps : Peripheral A K (g*d) q)
    (sr : Sole A u R g p r) (ss : Sole A u S (g*d) q (r*d))
    (gr : Guide A u r g p v z) (gs : Guide A u (r*d) (g*d) q v z) : False := by
  classical
  have hr := m.2.1
  have ks := m.2.2.1
  obtain ⟨J,jc,lt,keep⟩ := trimCopy h hr.1 pr
  have newH : Holds A v (R.image (fun x => z*x)) J := by
    refine ⟨jc,?_⟩
    intro w wm
    obtain ⟨x,xm,rfl⟩ := Finset.mem_image.mp wm
    by_cases eq : x = r
    · subst x
      have old := gr.kept sr hr.1 pr
      exact keep _ old.1 old.2
    have acc := guideAll h (badSwap m.1) ks hr ps ss gs x xm
    apply keep _ acc.mem
    apply acc.kept h pr
    intro e
    have cancel : 1 = d*((r*d)⁻¹*x) := mul_left_cancel (a := g) (by
      rw [mul_one,← mul_assoc]; exact e)
    apply eq
    calc
      x = r*(d*((r*d)⁻¹*x)) := by rw [← mul_assoc,mul_inv_cancel_left]
      _ = r := by rw [← cancel,mul_one]
  have newK : Holds A v (S.image (fun x => z*x)) K := by
    refine ⟨ks.1,?_⟩
    intro w wm
    obtain ⟨x,xm,rfl⟩ := Finset.mem_image.mp wm
    exact (guideAll h m.1 hr ks pr sr gr x xm).mem
  have := m.2.2.2 _ _ _ _ _ (shiftedBad m.1 z) newH newK
  omega

variable (A) in
theorem noLeaves (h : Laws A) {u : Bool} {R S : Finset G} {H K : Region G}
    (m : MinimalPair A u R S H K) (r : ¬ HasLeaf A H) (s : ¬ HasLeaf A K) : False := by
  have hr := m.2.1
  have ks := m.2.2.1
  obtain ⟨g,p,pr⟩ := peripheralCopy A h hr.1 (twoMarked h m.1 hr) r
  obtain ⟨f,q,ps⟩ := peripheralCopy A h ks.1 (twoMarked h (badSwap m.1) ks) s
  obtain ⟨x,sr,ss⟩ := matchSole h m pr ps
  let d := g⁻¹*f
  have ps' : Peripheral A K (g*d) q := by simpa only [d,mul_inv_cancel_left] using ps
  have ss' : Sole A u S (g*d) q (x*d) := by simpa only [d,mul_inv_cancel_left] using ss
  obtain ⟨v,z,gr,gs⟩ := guidePair h m.1 hr ks pr ps' sr ss'
  exact finalTrim h m pr ps' sr ss' gr gs

end

section

theorem actExists {E : Type} (T : Board E) (h : ProperBoard T)
    (total : ∀ u e i, ∃ f, T.node u e = T.node u f ∧ T.delta u e f = i) :
    ∃ (G : Type) (_ : Group G) (B : Shifts E G), Acts T B := by
  classical
  choose f hf using total
  have back : ∀ u e i j, i+j = 0 → f u (f u e i) j = e := by
    intro u e i j eq
    obtain ⟨n,d⟩ := hf u e i
    obtain ⟨m,r⟩ := hf u (f u e i) j
    apply h.slot u _ _ (n.trans m).symm
    unfold Board.delta at d r
    omega
  let gen : Bool → Equiv.Perm E := fun u =>
    ⟨fun e => f u e 1,fun e => f u e (-1),fun e => back _ _ _ _ (by omega),
      fun e => back _ _ _ _ (by omega)⟩
  have power : ∀ u (n : ℤ) e, T.node u e = T.node u ((gen u ^ n) e) ∧
      T.delta u e ((gen u ^ n) e) = n := by
    intro u n
    induction n using Int.induction_on with
    | zero =>
      intro e
      rw [zpow_zero,Equiv.Perm.one_apply]
      exact ⟨rfl,sub_self _⟩
    | succ n ih =>
      intro e
      rw [zpow_add_one,Equiv.Perm.mul_apply]
      obtain ⟨x,y⟩ := hf u e 1
      obtain ⟨l,m⟩ := ih (f u e 1)
      refine ⟨x.trans l,?_⟩
      change T.delta u e ((gen u ^ (n : ℤ)) (f u e 1)) = _
      unfold Board.delta at y m ⊢
      omega
    | pred n ih =>
      intro e
      rw [zpow_sub_one,Equiv.Perm.mul_apply]
      obtain ⟨x,y⟩ := hf u e (-1)
      obtain ⟨l,m⟩ := ih (f u e (-1))
      refine ⟨x.trans l,?_⟩
      change T.delta u e ((gen u ^ (-(n : ℤ))) (f u e (-1))) = _
      unfold Board.delta at y m ⊢
      omega
  let H := Subgroup.closure (Set.range gen)
  let B : Shifts E H :=
    ⟨fun u => ⟨gen u,Subgroup.subset_closure ⟨u,rfl⟩⟩,fun x e => x.val e⟩
  refine ⟨H,inferInstance,B,fun _ => rfl,fun _ _ _ => rfl,?_,?_,?_⟩
  · intro x y e
    apply Subtype.ext
    exact Equiv.ext e
  · intro u n e
    have eq : ((B.gen u ^ n : H) : Equiv.Perm E) = gen u ^ n := by
      rw [Subgroup.coe_zpow]
    change T.node u e = T.node u (((B.gen u ^ n : H) : Equiv.Perm E) e) ∧
      T.delta u e (((B.gen u ^ n : H) : Equiv.Perm E) e) = n
    rw [eq]
    exact power _ _ _
  · intro P one step y
    obtain ⟨y,hy⟩ := y
    refine Subgroup.closure_induction_left (s := Set.range gen)
      (p := fun x m => P (⟨x,m⟩ : H)) one ?_ ?_ hy
    · rintro _ ⟨u,rfl⟩ x xm ih
      have m := step u 1 ⟨x,xm⟩ ih
      rw [zpow_one] at m
      exact m
    · rintro _ ⟨u,rfl⟩ x xm ih
      have m := step u (-1) ⟨x,xm⟩ ih
      rw [zpow_neg_one] at m
      exact m

end
section
variable {I : Type} {M : Board I} {L : ℤ} {A : Frame G} {f : I → G}
    {c : Node G} {u : Bool} {i : ℤ}

theorem Placed.rowOf (t : Placed M L A f) (s : HasRun A u c i) :
    ∃ p, c = line A u (f p) ∧ OnRow M u (M.node u p) i := by
  obtain ⟨x,y,r,e⟩ := s
  obtain ⟨p,rfl⟩ := (t.pins x).mp r.1
  obtain ⟨q,rfl⟩ := (t.pins y).mp r.2.1
  exact ⟨p,e.symm,p,q,(t.runs _ _ _ _).mp r,rfl⟩

theorem Placed.batchOf (t : Placed M L A f) {l : List ℤ} (x : CompositeRun A c l) :
    ∃ p, c = line A false (f p) ∧ Batch M (M.node false p) l := by
  obtain ⟨n,nm⟩ : ∃ n, n ∈ l := by
    cases l with
    | nil => exact (x.1 rfl).elim
    | cons a l => exact ⟨a,by simp⟩
  obtain ⟨p,cp,_⟩ := t.rowOf (x.2.2.1 _ nm)
  refine ⟨p,cp,x.1,x.2.1,?_,x.2.2.2⟩
  intro m mm
  obtain ⟨q,cq,y⟩ := t.rowOf (x.2.2.1 _ mm)
  rw [(t.same _ _ _).mp (cp.symm.trans cq)]
  exact y

theorem transferLaws {I : Type} {M : Board I} {L : ℤ} (h : Pattern M L)
    {A : Frame G} {f : I → G} (t : Placed M L A f) (b : Basics A) : Laws A := by
  refine ⟨b.injective,b.separated,t.unit.symm ▸ h.positive,b.connected,b.joined,
    ?_,?_,?_,?_,?_,?_,b.longArc⟩
  · intro u p q r s n x y
    obtain ⟨p',rfl⟩ := (t.pins p).mp x.1
    obtain ⟨q',rfl⟩ := (t.pins q).mp x.2.1
    obtain ⟨r',rfl⟩ := (t.pins r).mp y.1
    obtain ⟨s',rfl⟩ := (t.pins s).mp y.2.1
    obtain ⟨e,d⟩ := h.unique _ _ _ _ _ _ ((t.runs _ _ _ _).mp x) ((t.runs _ _ _ _).mp y)
    exact ⟨congrArg f e,congrArg f d⟩
  · intro u p q n x
    obtain ⟨p',rfl⟩ := (t.pins p).mp x.1
    obtain ⟨q',rfl⟩ := (t.pins q).mp x.2.1
    rw [t.unit]
    exact h.size _ _ _ _ ((t.runs _ _ _ _).mp x)
  · intro p pm
    obtain ⟨x,rfl⟩ := (t.pins _).mp pm
    obtain ⟨y,n,r,only⟩ := h.column x
    refine ⟨f y,n,(t.runs _ _ _ _).mpr r,?_⟩
    intro q m w
    obtain ⟨z,rfl⟩ := (t.pins _).mp w.2.1
    exact congrArg f (only _ _ ((t.runs _ _ _ _).mp w))
  · intro p pm
    obtain ⟨x,rfl⟩ := (t.pins _).mp pm
    obtain ⟨⟨y,n,r⟩,iff⟩ := h.row x
    refine ⟨⟨f y,n,(t.runs _ _ _ _).mpr r⟩,?_⟩
    constructor
    · intro one
      have si := iff.mp (by
        rcases one with pos | neg
        · exact Or.inl (fun q m d => pos _ _ ((t.runs _ _ _ _).mpr d))
        · exact Or.inr (fun q m d => neg _ _ ((t.runs _ _ _ _).mpr d)))
      obtain ⟨q,m,w,mn⟩ := si
      exact ⟨_,_,(t.runs _ _ _ _).mpr w,mn⟩
    · rintro ⟨q,m,w,mn⟩
      obtain ⟨z,rfl⟩ := (t.pins _).mp w.2.1
      rcases iff.mpr ⟨_,_,(t.runs _ _ _ _).mp w,mn⟩ with pos | neg
      · left
        intro d i di
        obtain ⟨d',rfl⟩ := (t.pins _).mp di.2.1
        exact pos _ _ ((t.runs _ _ _ _).mp di)
      · right
        intro d i di
        obtain ⟨d',rfl⟩ := (t.pins _).mp di.2.1
        exact neg _ _ ((t.runs _ _ _ _).mp di)
  · intro u c d e i j x y z
    obtain ⟨p,rfl,s⟩ := t.rowOf x
    obtain ⟨q,rfl,v⟩ := t.rowOf y
    obtain ⟨r,rfl,w⟩ := t.rowOf z
    obtain ⟨one,two,three⟩ := h.addition _ _ _ _ _ _ s v w
    exact ⟨one,(t.same _ _ _).mpr two,(t.same _ _ _).mpr three⟩
  · intro c d l m ne x y
    obtain ⟨p,rfl,s⟩ := t.batchOf x
    obtain ⟨q,rfl,v⟩ := t.batchOf y
    have z := h.independent _ _ _ _ (fun e => ne ((t.same _ _ _).mpr e)) s v
    refine ⟨z.1,?_⟩
    intro w bad
    obtain ⟨r,_,b⟩ := t.rowOf bad
    exact z.2 _ b

end
section
variable {A} {p q : G} {i j : ℤ} {u : Bool}

def Middle (A : Frame G) (y : G) : Prop :=
  ∃ i j : ℤ, i < 0 ∧ 0 < j ∧ A.gen false ^ i * y ∈ A.pins ∧ A.gen false ^ j * y ∈ A.pins

theorem Runs.rev (w : Runs A u p q i) : Runs A u q p (-i) := by
  refine ⟨w.2.1,w.1,by have := w.2.2.1; omega,?_⟩
  rw [w.2.2.2,zpow_neg,inv_mul_cancel_left]

theorem verticalUnique (h : Laws A) (x : Runs A true p q i)
    {r : G} (y : Runs A true p r j) : i = j := by
  obtain ⟨s,_,_,eq⟩ := h.column _ x.1
  apply h.injective true
  exact mul_right_cancel (b := p) (x.2.2.2.symm.trans
    (((eq _ _ x).trans (eq _ _ y).symm).trans y.2.2.2))

theorem middleBottom (h : Laws A) (w : Runs A true p q i) (pos : 0 < i) :
    Middle A p := by
  have no : ¬ SingleDirection A false p := by
    intro si
    obtain ⟨r,j,s,neg⟩ := (h.row _ w.1).2.mp si
    have := verticalUnique h w s
    omega
  have neg : ∃ n : ℤ, n < 0 ∧ A.gen false ^ n * p ∈ A.pins := by
    by_contra x
    apply no
    left
    intro r n t
    by_contra bad
    have := t.2.2.1
    exact x ⟨n,by omega,by rw [← t.2.2.2]; exact t.2.1⟩
  have inc : ∃ n : ℤ, 0 < n ∧ A.gen false ^ n * p ∈ A.pins := by
    by_contra x
    apply no
    right
    intro r n t
    by_contra bad
    have := t.2.2.1
    exact x ⟨n,by omega,by rw [← t.2.2.2]; exact t.2.1⟩
  obtain ⟨n,hn,m⟩ := neg
  obtain ⟨k,hk,l⟩ := inc
  exact ⟨n,k,hn,hk,m,l⟩

theorem interiorFinite (h : Laws A) : ∃ Y : Finset G, ∀ y, y ∈ Y ↔ Middle A y := by
  classical
  let I : Finset ℤ := Finset.Icc 0 (4*A.unitLen)
  let T := Finset.image₂ (fun (n : ℤ) (p : G) => A.gen false ^ n * p) I A.pins
  refine ⟨T.filter (Middle A),?_⟩
  intro y
  rw [Finset.mem_filter]
  refine ⟨fun k => k.2,fun m => ⟨?_,m⟩⟩
  obtain ⟨i,j,l,r,x,z⟩ := m
  have run : Runs A false (A.gen false ^ i * y) (A.gen false ^ j * y) (j-i) := by
    refine ⟨x,z,by omega,?_⟩
    rw [← mul_assoc,← zpow_add,sub_add_cancel]
  have size := (h.size _ _ _ _ run).2.1
  rw [abs_of_nonneg (by omega)] at size
  apply Finset.mem_image₂.mpr
  exact ⟨-i,Finset.mem_Icc.mpr (by omega),_,x,by rw [zpow_neg,inv_mul_cancel_left]⟩

theorem middleStep (h : Laws A) (m : Middle A p) (k : ℤ) (l : -1 ≤ k) (r : k ≤ 1) :
    ∃ e : ℤ, 0 ≤ e ∧ e ≤ 4*A.unitLen ∧ ∃ w, Middle A w ∧
      A.gen false ^ k * p = A.gen true ^ e * w := by
  obtain ⟨i,j,il,jr,x,y⟩ := m
  let z := A.gen false ^ k * p
  by_cases mid : Middle A z
  · exact ⟨0,le_rfl,by have := h.positive; omega,z,mid,by rw [zpow_zero,one_mul]⟩
  have zm : z ∈ A.pins := by
    by_cases eq : k = i
    · dsimp only [z]
      rw [eq]
      exact x
    by_cases eq' : k = j
    · dsimp only [z]
      rw [eq']
      exact y
    exfalso
    apply mid
    refine ⟨i-k,j-k,by omega,by omega,?_,?_⟩
    · dsimp only [z]
      rw [← mul_assoc,← zpow_add,sub_add_cancel]
      exact x
    · dsimp only [z]
      rw [← mul_assoc,← zpow_add,sub_add_cancel]
      exact y
  obtain ⟨q,n,w,_⟩ := h.column _ zm
  have neg : n < 0 := by
    by_contra bad
    have := w.2.2.1
    exact mid (middleBottom h w (by omega))
  have size := (h.size _ _ _ _ w).2.1
  rw [abs_of_nonpos (by omega)] at size
  exact ⟨-n,by omega,by omega,q,middleBottom h w.rev (by omega),w.rev.2.2.2⟩

variable (A) in
theorem frameCovered (h : Laws A) (ne : A.pins.Nonempty) :
    ∃ Y N, Covered (A.gen false) (A.gen true) Y N := by
  obtain ⟨Y,mem⟩ := interiorFinite h
  refine ⟨Y,4*A.unitLen,?_,?_,by have := h.positive; omega,?_⟩
  · intro eq
    have bad : (1 : ℤ) = 0 := h.injective false (by
      change A.gen false ^ (1 : ℤ) = A.gen false ^ (0 : ℤ)
      rw [zpow_one,zpow_zero,eq])
    omega
  · obtain ⟨p,pm⟩ := ne
    obtain ⟨q,n,run,_⟩ := h.column p pm
    by_cases pos : 0 < n
    · exact ⟨p,(mem p).mpr (middleBottom h run pos)⟩
    · have := run.2.2.1
      exact ⟨q,(mem q).mpr (middleBottom h run.rev (by omega))⟩
  · intro y ym z zm
    obtain ⟨k,l,r,eq⟩ : ∃ k : ℤ, -1 ≤ k ∧ k ≤ 1 ∧ z = A.gen false ^ k := by
      rcases zm with eq | eq
      · exact ⟨1,by omega,le_rfl,by rw [zpow_one]; exact eq⟩
      · exact ⟨-1,le_rfl,by omega,by rw [zpow_neg_one]; exact eq⟩
    obtain ⟨e,ep,es,w,m,ew⟩ := middleStep h ((mem _).mp ym) k l r
    exact ⟨e,ep,es,w,(mem _).mpr m,by rw [eq,ew]⟩

end
section

variable {I E : Type} {M : Board I} {T : Board E} {o : E} {L : ℤ}
    {A} {B : Shifts E G} {F : I → E} {f : I → G} {p q : I} {u : Bool}
    {x y : G} {n : ℤ}

def Labels (M : Board I) (T : Board E) (B : Shifts E G) (p : I) (f : I → G) :=
  ∀ F, Chart M T F → ∀ q, B.act (f q) (F p) = F q

theorem shiftInChart (dev : Developed M T o) (act : Acts T B) (c : Chart M T F)
    (eq : M.node u p = M.node u q) :
    B.act (B.gen u ^ M.delta u p q) (F p) = F q := by
  obtain ⟨l,d⟩ := act.step u (M.delta u p q) (F p)
  apply dev.slot u _ _ (l.symm.trans ((c.nodes u p q).mpr eq))
  have d := d.trans (c.delta u p q eq).symm
  have sub : ∀ a b c : ℤ, a-c = b-c → a = b := by intros; omega
  exact sub _ _ (T.loc u (F p)) d

theorem labelsExist (h : Pattern M L) (dev : Developed M T o) (act : Acts T B) (p : I) :
    ∃ f, Labels M T B p f := by
  have all : ∀ q, ∃ x, ∀ F, Chart M T F → B.act x (F p) = F q := by
    refine h.connected (fun q => ∃ x, ∀ F, Chart M T F → B.act x (F p) = F q) p ?_ ?_
    · exact ⟨1,fun _ _ => act.one _⟩
    · rintro u i j e ⟨x,w⟩
      refine ⟨B.gen u ^ M.delta u i j * x,?_⟩
      intro F c
      rw [act.mul,w F c]
      exact shiftInChart dev act c e
  choose f hf using all
  exact ⟨f,fun F c q => hf q F c⟩

theorem chartInjective (h : Pattern M L) (c : Chart M T F) : Function.Injective F := by
  intro p q e
  have eq := (c.nodes true p q).mp (by rw [e])
  apply h.slot true _ _ eq
  have d := c.delta true p q eq
  rw [e] at d
  unfold Board.delta at d
  omega

theorem labelsPower (dev : Developed M T o) (act : Acts T B) {base : I}
    (lab : Labels M T B base f) (eq : M.node u p = M.node u q) :
    f q = B.gen u ^ M.delta u p q * f p := by
  apply act.faithful
  intro e
  obtain ⟨F,c,rfl⟩ := dev.filled base e
  rw [act.mul,lab F c,lab F c,shiftInChart dev act c eq]

theorem evalPower (act : Acts T B) (eq : y = B.gen u ^ n * x) (e : E) :
    T.node u (B.act x e) = T.node u (B.act y e) ∧
      T.delta u (B.act x e) (B.act y e) = n := by
  rw [eq,act.mul]
  exact act.step _ _ _

theorem labelsReflect (act : Acts T B) (c : Chart M T F) {base : I}
    (lab : Labels M T B base f) (eq : f q = B.gen u ^ n * f p) :
    M.node u p = M.node u q ∧ M.delta u p q = n := by
  have t := evalPower act eq (F base)
  rw [lab F c,lab F c] at t
  have e := (c.nodes _ _ _).mp t.1
  exact ⟨e,(c.delta _ _ _ e).symm.trans t.2⟩

theorem framePlaced (h : Pattern M L) (dev : Developed M T o) (act : Acts T B)
    {base : I} (lab : Labels M T B base f)
    (gen : A.gen = B.gen) (len : A.unitLen = L)
    (pins : ∀ r, r ∈ A.pins ↔ ∃ p, f p = r) : Placed M L A f := by
  obtain ⟨F,c,_⟩ := dev.filled base o
  have inj : Function.Injective f := by
    intro x y e
    apply chartInjective h c
    rw [← lab F c x,← lab F c y,e]
  refine ⟨pins,len,inj,?_,?_⟩
  · intro u p q
    constructor
    · intro e
      obtain ⟨i,eq⟩ := onLine e.symm
      rw [gen] at eq
      exact (labelsReflect act c lab eq).1
    · intro eq
      have step := labelsPower dev act lab eq
      rw [← gen] at step
      exact (congrArg (line A u) step).trans (linePower _ _ _ _) |>.symm
  · intro u p q n
    constructor
    · rintro ⟨_,_,ne,eq⟩
      rw [gen] at eq
      obtain ⟨e,d⟩ := labelsReflect act c lab eq
      refine ⟨e,?_,d⟩
      intro same
      subst q
      exact ne (d.symm.trans (sub_self _))
    · rintro ⟨e,ne,rfl⟩
      refine ⟨(pins _).mpr ⟨p,rfl⟩,(pins _).mpr ⟨q,rfl⟩,?_,?_⟩
      · intro bad
        apply ne
        apply h.slot u _ _ e
        unfold Board.delta at bad
        omega
      · rw [gen]
        exact labelsPower dev act lab e

theorem frameFree (dev : Developed M T o) (act : Acts T B) (gen : A.gen = B.gen) :
    (∀ u, Function.Injective (fun n : ℤ => A.gen u ^ n)) ∧
    ∀ i j : ℤ, A.gen false ^ i = A.gen true ^ j → i = 0 ∧ j = 0 := by
  rw [gen]
  constructor
  · intro u i j eq
    change B.gen u ^ i = B.gen u ^ j at eq
    have x := act.step u i o
    rw [eq] at x
    exact x.2.symm.trans (act.step u j o).2
  · intro i j eq
    obtain ⟨l,d⟩ := act.step false i o
    obtain ⟨r,e⟩ := act.step true j o
    rw [eq] at l d
    have back := dev.parallel _ _ l r
    rw [← back] at d e
    exact ⟨d.symm.trans (sub_self _),e.symm.trans (sub_self _)⟩

end
section
variable {I E : Type} {M : Board I} {T : Board E} {o : E} {L : ℤ}
    {A} {B : Shifts E G} {F : I → E} {f : I → G} {p q base : I} {u v : Bool}
    {x y : G} {n : ℤ} {P : Route G} {a b : Node G}

theorem incidenceSwap (A : Frame G) (u v : Bool) (x : G) :
    ∃ Q, Links A Q (line A u x) (line A v x) ∧ Pass (fun r => r = x) Q := by
  by_cases eq : u = v
  · subst v
    exact ⟨_,linksStay _ _,passStay⟩
  have st : Stroke A (line A u x) (line A v x) x :=
    ⟨u,rfl,by cases u <;> cases v <;> first | rfl | contradiction⟩
  exact ⟨_,st.one,fun _ _ => rfl⟩

theorem genConnect (act : Acts T B) (gen : A.gen = B.gen)
    (u v : Bool) (x y : G) : ∃ P, Links A P (line A u x) (line A v y) := by
  let D : G → Prop := fun z => ∀ w, ∃ P, Links A P (line A u x) (line A w (z*x))
  have all : ∀ z, D z := by
    refine act.generate D ?_ ?_
    · intro w
      rw [one_mul]
      obtain ⟨Q,k,_⟩ := incidenceSwap A u w x
      exact ⟨Q,k⟩
    · intro t i z ih w
      obtain ⟨Q,k⟩ := ih t
      obtain ⟨W,l,_⟩ := incidenceSwap A t w (B.gen t ^ i * z * x)
      have e : line A t (B.gen t ^ i * z * x) = line A t (z*x) := by
        rw [← gen,mul_assoc,linePower]
      rw [e] at l
      exact ⟨_,k.chain l⟩
  have w := all (y*x⁻¹) v
  rw [inv_mul_cancel_right] at w
  exact w

theorem modelConnect (h : Pattern M L) (t : Placed M L A f)
    (u v : Bool) (x : G) (xm : x ∈ A.pins) (y : G) (ym : y ∈ A.pins) :
    ∃ P, Links A P (line A u x) (line A v y) ∧ Pass (fun r => r ∈ A.pins) P := by
  obtain ⟨p,rfl⟩ := (t.pins _).mp xm
  obtain ⟨q,rfl⟩ := (t.pins _).mp ym
  let D := fun i => ∀ w, ∃ P, Links A P (line A u (f p)) (line A w (f i)) ∧
    Pass (fun r => r ∈ A.pins) P
  refine h.connected D p ?_ ?_ q v
  · intro w
    obtain ⟨Q,k,z⟩ := incidenceSwap A u w (f p)
    exact ⟨Q,k,fun j hj => by rw [z j hj]; exact xm⟩
  intro d i j e ih w
  obtain ⟨Q,k,z⟩ := ih d
  obtain ⟨W,l,r⟩ := incidenceSwap A d w (f j)
  rw [(t.same _ _ _).mpr e] at k
  have sub : Pass (fun r => r ∈ A.pins) W := by
    intro m hm
    rw [r m hm]
    exact (t.pins _).mpr ⟨_,rfl⟩
  exact ⟨_,k.chain l,z.chain sub⟩

theorem pointMap (t : Placed M L A f) (x : G) :
    ∃ J : Point → Node G, ∀ u p, J (M.atEnd u p) = line A u (f p*x) := by
  classical
  have yes : ∀ a : Point, ∃ y : Node G, ∀ u p, a = M.atEnd u p → y = line A u (f p*x) := by
    intro a
    by_cases ex : ∃ u p, a = M.atEnd u p
    · obtain ⟨u,p,rfl⟩ := ex
      refine ⟨line A u (f p*x),?_⟩
      intro v q eq
      have uv : u = v := congrArg Prod.fst eq
      subst v
      have e : M.node u p = M.node u q := congrArg Prod.snd eq
      rw [← lineMove,← lineMove A u (f q), (t.same u p q).mpr e]
    · exact ⟨line A true x, fun u p e => (ex ⟨u,p,e⟩).elim⟩
  choose J hJ using yes
  exact ⟨J,fun u p => hJ _ _ _ rfl⟩

theorem nearPath (t : Placed M L A f) (x : G) {J : Point → Node G}
    (pj : ∀ u p, J (M.atEnd u p) = line A u (f p*x))
    {i j : Point} {m : ℕ} (w : Near M i j m) :
    ∃ Q, Links A Q (J i) (J j) ∧ Q.len = m ∧ Pass (InCopy A x) Q := by
  induction w with
  | same a => exact ⟨_,linksStay _ _,rfl,passStay⟩
  | edge p u =>
    rw [pj,pj]
    have step : Stroke A (line A u (f p*x)) (line A (!u) (f p*x)) (f p*x) :=
      ⟨u,rfl,rfl⟩
    exact ⟨_,step.one,rfl,fun _ _ => ⟨f p,(t.pins _).mpr ⟨_,rfl⟩,rfl⟩⟩
  | join _ _ ih jh =>
    obtain ⟨Q,k,n,z⟩ := ih
    obtain ⟨W,l,m,r⟩ := jh
    exact ⟨_,k.chain l,by rw [← n,← m]; rfl,z.chain r⟩

theorem seeEqual (act : Acts T B) (gen : A.gen = B.gen) (e : E)
    (l : a = line A u x) (r : a = line A v y) :
    T.atEnd u (B.act x e) = T.atEnd v (B.act y e) := by
  have uv : u = v := congrArg Prod.fst (l.symm.trans r)
  subst v
  obtain ⟨n,eq⟩ := onLine (r.symm.trans l)
  rw [gen] at eq
  exact congrArg (fun t => (u,t)) (evalPower act eq e).1

theorem seeDistinct (act : Acts T B) (gen : A.gen = B.gen) (e : E)
    (l : a = line A u x) (r : a = line A v y) (ne : x ≠ y) :
    B.act x e ≠ B.act y e := by
  intro same
  have uv : u = v := congrArg Prod.fst (l.symm.trans r)
  subst v
  obtain ⟨n,eq⟩ := onLine (r.symm.trans l)
  rw [gen] at eq
  have d := (evalPower act eq e).2
  rw [same] at d
  have z : n = 0 := d.symm.trans (sub_self _)
  rw [z,zpow_zero,one_mul] at eq
  exact ne eq.symm

theorem seeCircuit (act : Acts T B) (gen : A.gen = B.gen)
    (k : Links A P a a) (pos : 0 < P.len) (st : Straight P) (e : E) :
    Circuit T P.len (fun i => (P.node i).1) (fun i => B.act (P.edge i) e) := by
  have way : ∀ i < P.len, P.node (i+1) = line A (!(P.node i).1) (P.edge i) := by
    intro i hi
    obtain ⟨u,eq,m⟩ := k.2.2 i hi
    rw [eq]
    exact m
  refine ⟨pos,?_,?_⟩
  · have last := way (P.len-1) (by omega)
    rw [show P.len-1+1 = P.len by omega,k.2.1,← k.1] at last
    exact seeEqual act gen e (k.2.2 0 pos).first last
  intro i hi
  have l := way i (by omega)
  have r := (k.2.2 _ hi).first
  exact ⟨seeDistinct act gen e l r (st _ hi),seeEqual act gen e l r⟩

end
section
variable {I E : Type} {M : Board I} {T : Board E} {o : E} {L : ℤ}
    {A} {B : Shifts E G} {F : I → E} {f : I → G} {p q base : I} {u : Bool}
    {x y : G} {n : ℤ} {P : Route G} {a b : Node G}

theorem chartStepBack (dev : Developed M T o) (act : Acts T B)
    (lab : Labels M T B base f) (c : Chart M T F) (gen : A.gen = B.gen)
    (e : E) (ex : F p = B.act x e) (ey : F q = B.act y e)
    (eq : line A u x = line A u y) {d : G} (start : x = f p*d) :
    y = f q*d := by
  obtain ⟨n,en⟩ := onLine eq.symm
  rw [gen] at en
  have t := evalPower act en e
  rw [← ex,← ey] at t
  have me := (c.nodes _ _ _).mp t.1
  have step := labelsPower dev act lab me
  rw [(c.delta _ _ _ me).symm.trans t.2] at step
  rw [step,mul_assoc,← start,en]

theorem traceBack (dev : Developed M T o) (act : Acts T B)
    (lab : Labels M T B base f) (c : Chart M T F) (gen : A.gen = B.gen)
    (e : E) (k : Links A P a b) {i j : ℕ} (_lo : i < j) (up : j ≤ P.len) (z : ℕ → I)
    (arc : ∀ m, i ≤ m → m < j → F (z m) = B.act (P.edge m) e) :
    ∃ d, ∀ m, i ≤ m → m < j → P.edge m = f (z m)*d := by
  refine ⟨(f (z i))⁻¹ * P.edge i,?_⟩
  intro m
  induction m with
  | zero =>
    intro l _
    rw [show i = 0 by omega,mul_inv_cancel_left]
  | succ m ih =>
    intro l r
    by_cases eq : i = m+1
    · rw [eq,mul_inv_cancel_left]
    have first := (k.2.2 m (by omega)).second
    have last := (k.2.2 (m+1) (by omega)).first
    exact chartStepBack dev act lab c gen e (arc m (by omega) (by omega))
      (arc _ l r) (first.symm.trans last) (ih (by omega) (by omega))

theorem liftedCycle (dev : Developed M T o) (act : Acts T B)
    (lab : Labels M T B base f) (gen : A.gen = B.gen) (t : Placed M L A f) :
    CycleLaw A := by
  intro P a k pos st
  let e := B.act (P.edge 0)⁻¹ o
  have start : B.act (P.edge 0) e = o := by
    dsimp only [e]
    rw [← act.mul,mul_inv_cancel,act.one]
  obtain ⟨i,j,lo,up,F,c,z,arc,m,sz,w⟩ := dev.rooted _ _ _ (seeCircuit act gen k pos st e) start
  obtain ⟨d,same⟩ := traceBack dev act lab c gen e k (i := i) (by omega) up z arc
  refine ⟨d,i,j,lo,up,fun l left right =>
    ⟨_,(t.pins _).mpr ⟨_,rfl⟩,same l left right⟩,?_⟩
  obtain ⟨J,pj⟩ := pointMap t d
  obtain ⟨Q,path,len,inside⟩ := nearPath t d pj w
  have left := (k.2.2 i (by omega)).first
  obtain ⟨v,et,er⟩ := k.2.2 (j-1) (by omega)
  have ty : (P.node (j-1)).1 = v := congrArg Prod.fst et
  rw [show j-1+1 = j by omega,same _ (by omega) (by omega)] at er
  rw [same _ (by omega) (by omega)] at left
  rw [pj,pj,ty,← left,← er] at path
  exact ⟨_,path,by omega,inside⟩

theorem placeFrame {I E : Type} [Fintype I] [Nonempty I] {M : Board I} {L : ℤ}
    (h : Pattern M L) {T : Board E} {o : E} (dev : Developed M T o)
    {B : Shifts E G} (act : Acts T B) : ∃ (A : Frame G) (f : I → G),
      Placed M L A f ∧ Basics A := by
  classical
  obtain ⟨p⟩ := ‹Nonempty I›
  obtain ⟨f,lab⟩ := labelsExist h dev act p
  let A : Frame G := ⟨B.gen,Finset.univ.image f,L⟩
  have gen : A.gen = B.gen := rfl
  have t := framePlaced h dev act lab gen rfl (by
    intro r
    change r ∈ Finset.univ.image f ↔ _
    simp)
  obtain ⟨inj,sep⟩ := frameFree dev act gen
  exact ⟨A,f,t,inj,sep,genConnect act gen,modelConnect h t,liftedCycle dev act lab gen t⟩

end

section
variable {I E J : Type} {M : Board I} {T : Board E} {U : Board J} {L : ℤ}
    {S W : Set Address} {F : I → E} {D : E → J}

theorem Chart.trans (c : Chart M T F) (d : Chart T U D) :
    Chart M U (fun x => D (F x)) := by
  refine ⟨fun u p q => (d.nodes _ _ _).trans (c.nodes _ _ _),?_⟩
  intro u p q e
  exact (d.delta _ _ _ ((c.nodes _ _ _).mpr e)).trans (c.delta _ _ _ e)

theorem Chart.inj (c : Chart M T F) (h : ProperBoard M) : Function.Injective F := by
  intro p q e
  have eq := (c.nodes true p q).mp (by rw [e])
  apply h.slot true _ _ eq
  have z := c.delta true p q eq
  rw [e] at z
  unfold Board.delta at z
  omega

theorem Chart.atEndEq (c : Chart M T F)
    {p q : I} {u v : Bool} : T.atEnd u (F p) = T.atEnd v (F q) ↔
    M.atEnd u p = M.atEnd v q := by
  by_cases eq : u = v
  · subst v
    simp [Board.atEnd,c.nodes]
  · simp [Board.atEnd,eq]

theorem liftRooted (o : E) (rt : Rooted M T o) (c : Chart T U D)
    {n : ℕ} {u : ℕ → Bool} {e : ℕ → J} (k : Circuit U n u e)
    (start : e 0 = D o) (pre : ∀ i < n, ∃ y, D y = e i) :
    ∃ i j, i+10000 ≤ j ∧ j ≤ n ∧ ∃ F, Chart M U F ∧ ∃ z : ℕ → I,
      (∀ l, i ≤ l → l < j → F (z l) = e l) ∧
      ∃ m ≤ 40, Near M (M.atEnd (u i) (z i)) (M.atEnd (!(u (j-1))) (z (j-1))) m := by
  classical
  have all : ∀ i, ∃ y, (i = 0 → y = o) ∧ (i < n → D y = e i) := by
    intro i
    by_cases eq : i = 0
    · exact ⟨o,fun _ => rfl,fun _ => by rw [eq,start]⟩
    by_cases lt : i < n
    · obtain ⟨y,ey⟩ := pre _ lt
      exact ⟨y,fun b => (eq b).elim,fun _ => ey⟩
    exact ⟨o,fun _ => rfl,fun b => (lt b).elim⟩
  choose y hy using all
  have ey := fun i l => (hy i).2 l
  have pos := k.1
  have circuit : Circuit T n u y := by
    refine ⟨pos,?_,?_⟩
    · apply c.atEndEq.mp
      rw [ey 0 pos,ey _ (by omega)]
      exact k.2.1
    intro i hi
    obtain ⟨ne,eq⟩ := k.2.2 i hi
    rw [← ey i (by omega),← ey (i+1) hi] at ne eq
    exact ⟨fun h => ne (congrArg D h),c.atEndEq.mp eq⟩
  obtain ⟨i,j,lo,up,G,d,z,arc,last⟩ := rt _ _ _ circuit ((hy 0).1 rfl)
  refine ⟨i,j,lo,up,_,d.trans c,z,?_,last⟩
  intro l left right
  exact (congrArg D (arc _ left right)).trans (ey _ (by omega))

theorem firstLayer (h : Pattern M L) : Layer M {origin} := by
  have one : ∀ x y : ({origin} : Set Address), x = y := by
    intro x y
    apply Subtype.ext
    exact (show x.val = origin from x.property).trans (show y.val = origin from y.property).symm
  refine ⟨rfl,⟨fun i => i+1,by intro i j e; change i+1 = j+1 at e; omega,?_⟩,
    ⟨fun _ _ _ _ _ => one _ _,fun _ _ _ _ => one _ _⟩,?_,?_⟩
  · intro x xm u i
    have e : x = origin := xm
    rw [e]
    change 0 ≠ i+1
    omega
  · rintro p x ⟨q,y,ne,eq,_,d⟩ _
    rw [one y x] at d
    exfalso
    apply ne
    apply h.slot _ _ _ eq
    unfold Board.delta at d
    omega
  · rintro n u e ⟨pos,last,step⟩ _
    exfalso
    by_cases big : 1 < n
    · exact (step 0 big).1 (one _ _)
    have eq : u 0 = (!(u (n-1))) := congrArg Prod.fst last
    rw [show n-1 = 0 by omega] at eq
    cases e : u 0 <;> rw [e] at eq <;> contradiction

def embedAddr (sub : S ⊆ W) (x : S) : W := ⟨x.val,sub x.property⟩

theorem embedChart (sub : S ⊆ W) : Chart (addressBoard S) (addressBoard W) (embedAddr sub) :=
  ⟨fun _ _ _ => Iff.rfl,fun _ _ _ _ => rfl⟩

theorem together (D : ℕ → Set Address) (inc : Monotone D)
    (e : ℕ → (⋃ j, D j)) (n : ℕ) :
    ∃ j, ∀ i < n, (e i).val ∈ D j := by
  induction n with
  | zero => exact ⟨0,fun _ m => by omega⟩
  | succ n ih =>
    obtain ⟨j,w⟩ := ih
    obtain ⟨k,t⟩ := Set.mem_iUnion.mp (e n).property
    refine ⟨max j k,?_⟩
    intro i hi
    by_cases eq : i = n
    · subst i
      exact inc (by omega : k ≤ max j k) t
    exact inc (by omega : j ≤ max j k) (w _ (by omega))

theorem layerLimit (D : ℕ → Set Address) (ok : ∀ j, Layer M (D j))
    (step : ∀ j, Grows M (D j) (D (j+1))) :
    ∃ (E : Type) (T : Board E) (o : E), Developed M T o := by
  let W := ⋃ j, D j
  have inc : Monotone D := monotone_nat_of_le_succ (fun j => (step j).1)
  have sub : ∀ j, D j ⊆ W := fun j _ hx => Set.mem_iUnion_of_mem j hx
  let o : W := ⟨origin,sub 0 (ok 0).root⟩
  have pair : ∀ x y : W, ∃ j, x.val ∈ D j ∧ y.val ∈ D j := by
    intro x y
    obtain ⟨i,xi⟩ := Set.mem_iUnion.mp x.property
    obtain ⟨j,yj⟩ := Set.mem_iUnion.mp y.property
    exact ⟨max i j,inc (by omega : i ≤ max i j) xi,inc (by omega : j ≤ max i j) yj⟩
  refine ⟨W,addressBoard W,o,⟨?_,?_⟩,?_,?_,?_⟩
  · intro u x y a b
    obtain ⟨j,xj,yj⟩ := pair x y
    have eq := (ok j).proper.slot u ⟨x.val,xj⟩ ⟨y.val,yj⟩ a b
    exact Subtype.ext (congrArg (fun x : D j => x.val) eq)
  · intro x y a b
    obtain ⟨j,xj,yj⟩ := pair x y
    have eq := (ok j).proper.parallel ⟨x.val,xj⟩ ⟨y.val,yj⟩ a b
    exact Subtype.ext (congrArg (fun x : D j => x.val) eq)
  · intro u x i
    obtain ⟨j,xj⟩ := Set.mem_iUnion.mp x.property
    obtain ⟨y,n,d⟩ := ((step j).2 ⟨x.val,(step j).1 xj⟩ xj).1 u i
    exact ⟨embedAddr (sub _) y,n,d⟩
  · intro p x
    obtain ⟨j,xj⟩ := Set.mem_iUnion.mp x.property
    obtain ⟨F,c,e⟩ := ((step j).2 ⟨x.val,(step j).1 xj⟩ xj).2 p
    exact ⟨_,c.trans (embedChart (sub _)),congrArg (embedAddr (sub (j+1))) e⟩
  · intro n u e k start
    obtain ⟨j,m⟩ := together D inc e n
    exact liftRooted _ (ok j).rooted (embedChart (sub j)) k start
      (fun i hi => ⟨⟨(e i).val,m i hi⟩,rfl⟩)

end
section
variable {I E : Type} {M : Board I} {T : Board E} {L : ℤ}
    {p q r : I} {x y z : E} {u v : Bool}

abbrev Port := ℕ × ℤ
abbrev Key := Bool × ℕ × Port

def OpenSeed (M : Board I) (T : Board E) (p : I) (x : E) :=
  ¬ ∃ F, Chart M T F ∧ F p = x

def offset (M : Board I) (T : Board E) (u : Bool) (p : I) (x : E) : Port :=
  (T.node u x,T.loc u x - M.loc u p)

def stamp (M : Board I) (T : Board E) (u : Bool) (p : I) (x : E) : Key :=
  (u,M.node u p,offset M T u p x)

def Datum (M : Board I) (T : Board E) (k : Key) :=
  ∃ p x, OpenSeed M T p x ∧ (k.1 = true ↔ Fits M T true p x) ∧
    stamp M T k.1 p x = k

abbrev Hub (M : Board I) (T : Board E) := {k : Key // Datum M T k}

variable {a b : Hub M T} {w d : Port}

def Seed (a : Hub M T) (p : I) (x : E) :=
  stamp M T a.val.1 p x = a.val

def Contact (a : Hub M T) (u : Bool) (p : I) (w : Port) :=
  ∃ q x, Seed a q x ∧ M.node u p = M.node u q ∧ offset M T u q x = w

theorem parallelAt (t : ProperBoard T) (l : T.node u x = T.node u y)
    (r : T.node v x = T.node v y) (ne : u ≠ v) : x = y := by
  cases u <;> cases v
  · contradiction
  · exact t.parallel _ _ l r
  · exact t.parallel _ _ r l
  · contradiction

theorem stampEq : stamp M T u p x = stamp M T u q y ↔
    M.node u p = M.node u q ∧ T.node u x = T.node u y ∧
      M.delta u p q = T.delta u x y := by
  simp [stamp,offset,Board.delta]
  omega

theorem stampDistinct (h : ProperBoard M) (t : ProperBoard T)
    (eq : stamp M T u p x = stamp M T u q y) : p = q ↔ x = y := by
  obtain ⟨l,r,d⟩ := stampEq.mp eq
  unfold Board.delta at d
  constructor
  · intro z
    subst q
    exact t.slot u x y r (by omega)
  · intro z
    subst y
    exact h.slot u p q l (by omega)

theorem sameSeedOpen (t : ProperBoard T) (s : OpenSeed M T p x)
    (eq : stamp M T u p x = stamp M T u q y) : OpenSeed M T q y := by
  rintro ⟨F,c,rfl⟩
  obtain ⟨l,r,d⟩ := stampEq.mp eq
  apply s
  refine ⟨F,c,t.slot u _ _ (((c.nodes _ _ _).mpr l).trans r.symm) ?_⟩
  have e := (c.delta _ _ _ l).trans d
  unfold Board.delta at e
  omega

theorem seedExists (s : OpenSeed M T p x) : ∃ a : Hub M T, Seed a p x := by
  by_cases fit : Fits M T true p x
  · exact ⟨⟨stamp M T true p x,p,x,s,iff_of_true rfl fit,rfl⟩,rfl⟩
  · exact ⟨⟨stamp M T false p x,p,x,s,iff_of_false (by change false ≠ true; decide) fit,rfl⟩,rfl⟩

theorem Seed.data (t : ProperBoard T) (sat : Saturated M T) (s : Seed a p x) :
    OpenSeed M T p x ∧ (a.val.1 = true ↔ Fits M T true p x) := by
  obtain ⟨q,y,op,ty,e⟩ := a.property
  have same := e.trans (show stamp M T a.val.1 p x = a.val from s).symm
  have un := sameSeedOpen t op same
  refine ⟨un,?_⟩
  by_cases eq : p = q
  · subst q
    obtain ⟨_,l,d⟩ := stampEq.mp same
    unfold Board.delta at d
    have ye := t.slot _ _ _ l (by omega)
    subst y
    exact ty
  have side : Fits M T a.val.1 p x :=
    ⟨q,y,eq,stampEq.mp same.symm⟩
  cases v : a.val.1 with
  | true =>
    rw [v] at side
    exact iff_of_true rfl side
  | false =>
    rw [v] at side
    exact iff_of_false (by decide) (fun other => un (sat p x side other))

theorem Seed.extend (t : ProperBoard T) (sat : Saturated M T)
    (s : Seed a p x) (eq : stamp M T u p x = stamp M T u q y) : Seed a q y := by
  by_cases same : p = q
  · subst q
    obtain ⟨_,l,d⟩ := stampEq.mp eq
    unfold Board.delta at d
    have ye := t.slot _ _ _ l (by omega)
    subst y
    exact s
  obtain ⟨op,ty⟩ := s.data t sat
  have side : Fits M T u p x := ⟨q,y,same,stampEq.mp eq⟩
  have ue : a.val.1 = u := by
    cases u
    · by_cases hi : a.val.1 = true
      · exact (op (sat p x side (ty.mp hi))).elim
      · cases e : a.val.1
        · rfl
        · contradiction
    · exact ty.mpr side
  rw [← ue] at eq
  exact eq.symm.trans s

theorem Seed.only (t : ProperBoard T) (sat : Saturated M T)
    (s : Seed a p x) (k : Seed b p x) : a = b := by
  have same : a.val.1 = b.val.1 := by
    have e := (s.data t sat).2.trans (k.data t sat).2.symm
    cases f : a.val.1 <;> cases g : b.val.1 <;> simp [f,g] at e ⊢
  apply Subtype.ext
  exact (show stamp M T a.val.1 p x = a.val from s).symm.trans
    (by rw [same]; exact k)

theorem Seed.center (s : Seed a p x) : M.node a.val.1 p = a.val.2.1 :=
  congrArg (fun k : Key => k.2.1) s

theorem Seed.coord (s : Seed a p x) : offset M T a.val.1 p x = a.val.2.2 :=
  congrArg (fun k : Key => k.2.2) s

theorem Seed.oldCenter (s : Seed a p x) : T.node a.val.1 x = a.val.2.2.1 :=
  congrArg Prod.fst s.coord

theorem Seed.contact (s : Seed a p x) (u : Bool) : Contact a u p (offset M T u p x) :=
  ⟨p,x,s,rfl,rfl⟩

theorem Contact.move (c : Contact a u p w) (e : M.node u p = M.node u q) :
    Contact a u q w := by
  obtain ⟨r,x,s,l,d⟩ := c
  exact ⟨r,x,s,e.symm.trans l,d⟩

theorem Contact.unique (h : ProperBoard M) (t : ProperBoard T)
    (c : Contact a u p w) (b : Contact a u p d) : w = d := by
  obtain ⟨q,x,s,l,rfl⟩ := c
  obtain ⟨r,y,k,m,rfl⟩ := b
  by_cases eq : a.val.1 = u
  · subst u
    exact s.coord.trans k.coord.symm
  have same := parallelAt h (s.center.trans k.center.symm) (l.symm.trans m) eq
  have id := (stampDistinct h t ((show stamp M T a.val.1 q x = a.val from s).trans
    (show stamp M T a.val.1 r y = a.val from k).symm)).mp same
  rw [same,id]

theorem Contact.reflect (h : ProperBoard M) (t : ProperBoard T)
    (c : Contact a u p w) (b : Contact a u q d) (e : w.1 = d.1) :
    M.node u p = M.node u q := by
  obtain ⟨r,x,s,l,rfl⟩ := c
  obtain ⟨z,y,k,m,rfl⟩ := b
  by_cases eq : a.val.1 = u
  · subst u
    exact l.trans (s.center.trans (k.center.symm.trans m.symm))
  have same := parallelAt t (s.oldCenter.trans k.oldCenter.symm) e eq
  have id := (stampDistinct h t ((show stamp M T a.val.1 r x = a.val from s).trans
    (show stamp M T a.val.1 z y = a.val from k).symm)).mpr same
  rw [l,m,id]

theorem Contact.hub (t : ProperBoard T) (sat : Saturated M T)
    (c : Contact a u p w) (k : Contact b u p w) : a = b := by
  obtain ⟨q,x,s,l,rfl⟩ := c
  obtain ⟨r,y,v,m,e⟩ := k
  have same : stamp M T u q x = stamp M T u r y :=
    Prod.ext rfl (Prod.ext (l.symm.trans m) e.symm)
  exact (s.extend t sat same).only t sat v

theorem Contact.realized (t : ProperBoard T) (sat : Saturated M T)
    (c : Contact a u p w) (eq : offset M T u p x = w) : Seed a p x := by
  obtain ⟨q,y,s,l,rfl⟩ := c
  exact s.extend t sat (Prod.ext rfl (Prod.ext l.symm eq.symm))

end
section
variable {I E : Type} {M : Board I} {T : Board E} {L : ℤ}
    {p q r s : I} {x y : E} {u v : Bool} {a : Hub M T} {b w d : Port}

theorem noSquare (h : Pattern M L)
    (l : M.node u p = M.node u q) (m : M.node (!u) q = M.node (!u) r)
    (k : M.node u r = M.node u s) (t : M.node (!u) s = M.node (!u) p)
    (x : p ≠ q) (y : q ≠ r) (z : r ≠ s) : False := by
  let e : ℕ → I := fun i => if i = 0 then p else if i = 1 then q else if i = 2 then r else s
  let v : ℕ → Bool := fun i => if i = 0 ∨ i = 2 then !u else u
  have inv : (!(!u)) = u := by cases u <;> rfl
  have circ : Circuit M 4 v e := by
    refine ⟨by omega,?_,?_⟩
    · exact congrArg (fun j => (!u,j)) t.symm
    intro i hi
    have choices : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases choices with rfl | rfl | rfl
    · exact ⟨x,by simp [v,e,Board.atEnd,l]⟩
    · exact ⟨y,by simp [v,e,Board.atEnd,m]⟩
    · exact ⟨z,by simp [v,e,Board.atEnd,k]⟩
  have := h.girth _ _ _ circ
  omega

def Touch (a : Hub M T) (u : Bool) (p : I) : Prop := ∃ w, Contact a u p w

def Border (a : Hub M T) (u : Bool) (p : I) : Prop :=
  ∃ q, M.node u p = M.node u q ∧ Touch a (!u) q

theorem Touch.move (c : Touch a u p) (e : M.node u p = M.node u q) : Touch a u q := by
  obtain ⟨w,c⟩ := c
  exact ⟨w,c.move e⟩

theorem Touch.center (c : Touch a a.val.1 p) : M.node a.val.1 p = a.val.2.1 := by
  obtain ⟨_,_,_,s,e,_⟩ := c
  exact e.trans s.center

theorem centerTouch (e : M.node a.val.1 p = a.val.2.1) : Touch a a.val.1 p := by
  obtain ⟨q,x,_,_,s⟩ := a.property
  have k : Seed a q x := s
  exact ⟨_,(k.contact _).move (k.center.trans e.symm)⟩

theorem twoTouch (h : ProperBoard M) (l : Touch a u p) (r : Touch a (!u) p) :
    ∃ x, Seed a p x := by
  have step : ∀ v, v ≠ a.val.1 → Touch a v p → Touch a a.val.1 p → ∃ x, Seed a p x := by
    rintro v ne ⟨_,q,x,s,e,_⟩ t
    have eq := parallelAt h e (t.center.trans s.center.symm) ne
    exact ⟨x,eq.symm ▸ s⟩
  by_cases eq : u = a.val.1
  · subst u
    exact step _ (by cases a.val.1 <;> decide) r l
  · have e : (!u) = a.val.1 := by cases u <;> cases z : a.val.1 <;> simp [z] at eq ⊢
    rw [e] at r
    exact step _ eq l r

theorem neighborUnique (h : Pattern M L) (no : ¬ Touch a u p)
    (l : M.node u p = M.node u q) (x : Touch a (!u) p) (y : Touch a (!u) q) :
    p = q := by
  have diff : u ≠ (!u) := by cases u <;> decide
  by_cases eq : (!u) = a.val.1
  · apply parallelAt h.toProperBoard l _ diff
    rw [eq] at x y ⊢
    exact x.center.trans y.center.symm
  have ty : u = a.val.1 := by cases u <;> cases z : a.val.1 <;> simp [z] at eq ⊢
  subst u
  obtain ⟨_,s,_,hs,t,_⟩ := x
  obtain ⟨_,r,_,hr,m,_⟩ := y
  by_contra ne
  have k := hr.center.trans hs.center.symm
  have qr : q ≠ r := by
    intro e
    subst r
    exact no (centerTouch (l.trans hr.center))
  have rs : r ≠ s := by
    intro e
    subst s
    exact ne (parallelAt h.toProperBoard l (t.trans m.symm) diff)
  exact noSquare h l m k t.symm ne qr rs

theorem nearSpoke (h : Pattern M L)
    (no : ¬ Touch a u p) (none : ¬ Touch a (!u) p)
    (l : Border a u p) (r : Border a (!u) p) : False := by
  have centerCase : ∀ v, v = a.val.1 → ¬ Touch a v p → ¬ Touch a (!v) p →
      Border a v p → Border a (!v) p → False := by
    rintro v ve absent out ⟨q,pq,hit⟩ ⟨s,ps,back⟩
    subst v
    simp only [Bool.not_not] at back
    obtain ⟨_,z,_,seed,qz,_⟩ := hit
    have e : p ≠ q := by intro eq; subst q; exact out ⟨_,_,_,seed,qz,rfl⟩
    have f : q ≠ z := by
      intro eq
      subst z
      exact absent (centerTouch (pq.trans seed.center))
    have d : z ≠ s := by
      intro eq
      subst z
      have same := parallelAt h.toProperBoard pq (ps.trans qz.symm)
        (by cases a.val.1 <;> decide)
      exact e same
    exact noSquare h pq qz (seed.center.trans back.center.symm) ps.symm e f d
  by_cases eq : u = a.val.1
  · exact centerCase u eq no none l r
  · have ty : (!u) = a.val.1 := by cases u <;> cases z : a.val.1 <;> simp [z] at eq ⊢
    apply centerCase (!u) ty none _ r
    · simpa using l
    · simpa using no

end
structure Supply (S : Set Address) where
  slot : Bool → Port → ℕ
  own : Key → Point → ℕ
  spare : ℕ → ℕ
  inj : Function.Injective spare
  skip : ∀ x ∈ S, ∀ u i, (x u).1 ≠ spare i
  slotOld : ∀ x ∈ S, ∀ u v w, (x u).1 ≠ slot v w
  ownOld : ∀ x ∈ S, ∀ u k p, (x u).1 ≠ own k p
  slotNew : ∀ u w i, slot u w ≠ spare i
  ownNew : ∀ k p i, own k p ≠ spare i
  uniqueSlot : ∀ u v w d, slot u w = slot v d → u = v ∧ w = d
  uniqueOwn : ∀ k l p q, own k p = own l q → k = l ∧ p = q
  diff : ∀ u w k p, slot u w ≠ own k p

section
variable {I E : Type} {M : Board I} {T : Board E} {L : ℤ} {S : Set Address}
    {p q r : I} {x y : E} {u v : Bool} {w d : Port}

theorem supplyExists (hs : Layer M S) : Nonempty (Supply S) := by
  obtain ⟨b,inj,skip⟩ := hs.spare
  obtain ⟨f,hf⟩ := Countable.exists_injective_nat ((Bool × Port) ⊕ (Key × Point) ⊕ ℕ)
  let g := fun i => b (f i)
  have hi : Function.Injective g := fun _ _ e => hf (inj e)
  refine ⟨fun u w => g (.inl (u,w)),fun k p => g (.inr (.inl (k,p))),
    fun i => g (.inr (.inr i)),?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i j e
    simpa using hi e
  · intro x m u i
    exact skip x m u _
  · intro x m u v w
    exact skip x m u _
  · intro x m u k p
    exact skip x m u _
  · intro u w i e
    cases hi e
  · intro k p i e
    cases hi e
  · intro u v w d e
    simpa using hi e
  · intro k l p q e
    simpa using hi e
  · intro u w k p e
    cases hi e

def putAt (M : Board I) (u : Bool) (p : I) (w : Port) : Port :=
  (w.1,M.loc u p + w.2)

theorem putOld (M : Board I) (T : Board E) (u : Bool) (p : I) (x : E) :
    putAt M u p (offset M T u p x) = (T.node u x,T.loc u x) := by
  unfold putAt offset
  simp

theorem putInj (M : Board I) (u : Bool) (p : I) (eq : putAt M u p w = putAt M u p d) :
    w = d := by
  have l := congrArg Prod.fst eq
  change w.1 = d.1 at l
  have r : M.loc u p + w.2 = M.loc u p + d.2 := congrArg Prod.snd eq
  exact Prod.ext l (by omega)

def elbow (B : Supply S) (M : Board I) (u : Bool) (p : I) (w : Port) : Port :=
  (B.slot (!u) (putAt M (!u) p w), -M.loc u p)

def Layout (M : Board I) (B : Supply S)
    (f : Hub M (addressBoard S) → Bool → I → Port) :=
  ∀ a u p,
    (∀ w, Contact a u p w → f a u p = w) ∧
    (¬ Touch a u p → ∀ q, M.node u p = M.node u q → ∀ w, Contact a (!u) q w →
      f a u p = elbow B M u q w) ∧
    (¬ Touch a u p → ¬ Border a u p → f a u p = (B.own a.val (M.atEnd u p),0))

abbrev Plan (M : Board I) (S : Set Address) := Hub M (addressBoard S) → Bool → I → Port

theorem layoutExists (h : Pattern M L) (hs : Layer M S) (B : Supply S) :
    ∃ f, Layout M B f := by
  classical
  have ex : ∀ (a : Hub M (addressBoard S)) u p, ∃ z : Port,
      (∀ w, Contact a u p w → z = w) ∧
      (¬ Touch a u p → ∀ q, M.node u p = M.node u q → ∀ w, Contact a (!u) q w →
        z = elbow B M u q w) ∧
      (¬ Touch a u p → ¬ Border a u p → z = (B.own a.val (M.atEnd u p),0)) := by
    intro a u p
    by_cases ok : Touch a u p
    · obtain ⟨w,c⟩ := ok
      exact ⟨w,fun _ d => c.unique h.toProperBoard hs.proper d,
        fun no => (no ⟨_,c⟩).elim,fun no => (no ⟨_,c⟩).elim⟩
    have none : ∀ w, Contact a u p w → False := fun w c => ok ⟨w,c⟩
    by_cases near : Border a u p
    · obtain ⟨q,e,w,c⟩ := near
      refine ⟨elbow B M u q w,fun w c => (none w c).elim,?_,
        fun _ no => (no ⟨q,e,w,c⟩).elim⟩
      intro _ r l d v
      have nq : ¬ Touch a u q := fun t => ok (t.move e.symm)
      have eq := neighborUnique h nq (e.symm.trans l) ⟨_,c⟩ ⟨_,v⟩
      subst r
      rw [c.unique h.toProperBoard hs.proper v]
    exact ⟨_,fun w c => (none w c).elim,fun _ q e w c => (near ⟨q,e,w,c⟩).elim,fun _ _ => rfl⟩
  choose f hf using ex
  exact ⟨f,hf⟩

variable {B : Supply S} {f : Plan M S} {a b : Hub M (addressBoard S)}

def traceAddr (M : Board I) (f : Plan M S) (a : Hub M (addressBoard S)) (p : I) : Address :=
  fun u => putAt M u p (f a u p)

theorem Layout.coherent (k : Layout M B f) (a : Hub M (addressBoard S))
    (e : M.node u p = M.node u q) : f a u p = f a u q := by
  by_cases old : Touch a u p
  · obtain ⟨w,c⟩ := old
    exact ((k a u p).1 _ c).trans ((k a u q).1 _ (c.move e)).symm
  have no : ¬ Touch a u q := fun t => old (t.move e.symm)
  by_cases near : Border a u p
  · obtain ⟨r,l,w,c⟩ := near
    exact ((k a u p).2.1 old r l w c).trans
      ((k a u q).2.1 no r (e.symm.trans l) w c).symm
  have none : ¬ Border a u q := by
    rintro ⟨r,l,c⟩
    exact near ⟨r,e.trans l,c⟩
  rw [(k a u p).2.2 old near,(k a u q).2.2 no none]
  simp [Board.atEnd,e]

theorem Layout.seed (k : Layout M B f) {x : S} (d : Seed a p x) :
    traceAddr M f a p = x.val := by
  funext u
  unfold traceAddr
  rw [(k a u p).1 _ (d.contact _),putOld]
  rfl

theorem Layout.atContact (k : Layout M B f) (c : Contact a u p w) :
    traceAddr M f a p u = putAt M u p w := by
  unfold traceAddr
  rw [(k a u p).1 _ c]

theorem Layout.noOccupant (k : Layout M B f) (hs : Layer M S)
    (c : Touch a u p) (no : ¬ Touch a (!u) p)
    (x : S) : traceAddr M f a p u ≠ x.val u := by
  intro eq
  obtain ⟨w,old⟩ := c
  have same : offset M (addressBoard S) u p x = w := by
    apply putInj M u p
    rw [putOld,← k.atContact old,eq]
    rfl
  have s := old.realized hs.proper hs.saturated same
  exact no ⟨_,s.contact _⟩

end
section
variable {I : Type} {M : Board I} {L : ℤ} {S : Set Address} {B : Supply S}
    {a b : Hub M (addressBoard S)} {f : Plan M S} {p q r : I} {u v : Bool} {w d : Port}

theorem Contact.used (c : Contact a u p w) :
    ∃ x ∈ S, (x u).1 = w.1 := by
  obtain ⟨q,x,_,_,rfl⟩ := c
  exact ⟨x.val,x.property,rfl⟩

theorem Layout.classify (l : Layout M B f) (a : Hub M (addressBoard S)) (u : Bool) (p : I) :
    Contact a u p (f a u p) ∨
    (∃ q w, M.node u p = M.node u q ∧ Contact a (!u) q w ∧
      f a u p = elbow B M u q w) ∨
    f a u p = (B.own a.val (M.atEnd u p),0) := by
  by_cases old : Touch a u p
  · obtain ⟨w,c⟩ := old
    left
    rw [(l a u p).1 _ c]
    exact c
  by_cases br : Border a u p
  · obtain ⟨q,e,w,c⟩ := br
    exact Or.inr (Or.inl ⟨q,w,e,c,(l a u p).2.1 old _ e _ c⟩)
  exact Or.inr (Or.inr ((l a u p).2.2 old br))

theorem Layout.existing (l : Layout M B f) {x : Address} (m : x ∈ S)
    (e : (f a u p).1 = (x v).1) : Contact a u p (f a u p) := by
  rcases l.classify a u p with c | ⟨q,w,_,_,eq⟩ | eq
  · exact c
  · rw [eq] at e
    exact (B.slotOld _ m v (!u) (putAt M (!u) q w) e.symm).elim
  · rw [eq] at e
    exact (B.ownOld _ m v _ _ e.symm).elim

theorem Layout.privateTag (l : Layout M B f) {k : Key} {c : Point}
    (e : (f a u p).1 = B.own k c) : a.val = k ∧ M.atEnd u p = c := by
  rcases l.classify a u p with old | ⟨q,w,_,_,eq⟩ | eq
  · obtain ⟨x,m,e'⟩ := old.used
    exact (B.ownOld _ m _ _ _ (e'.trans e)).elim
  · rw [eq] at e
    exact (B.diff (!u) (putAt M (!u) q w) _ _ e).elim
  · rw [eq] at e
    exact B.uniqueOwn _ _ _ _ e

theorem Layout.slotTag (l : Layout M B f) (e : (f a u p).1 = B.slot v d) :
    (!u) = v ∧ ∃ q w, M.node u p = M.node u q ∧ Contact a (!u) q w ∧
      putAt M (!u) q w = d ∧ f a u p = elbow B M u q w := by
  rcases l.classify a u p with old | ⟨q,w,h,c,eq⟩ | eq
  · obtain ⟨x,m,e'⟩ := old.used
    exact (B.slotOld _ m _ _ _ (e'.trans e)).elim
  · rw [eq] at e
    obtain ⟨ty,port⟩ := B.uniqueSlot (!u) v (putAt M (!u) q w) d e
    exact ⟨ty,q,w,h,c,port,eq⟩
  · rw [eq] at e
    exact (B.diff _ _ _ _ e.symm).elim

theorem samePort (h : Pattern M L) (hs : Layer M S)
    (x : Contact a u p w) (y : Contact a u q d)
    (eq : putAt M u p w = putAt M u q d) : p = q := by
  have z := congrArg Prod.fst eq
  have e := x.reflect h.toProperBoard hs.proper y z
  have same := (x.move e).unique h.toProperBoard hs.proper y
  subst d
  have l : M.loc u p + w.2 = M.loc u q + w.2 := congrArg Prod.snd eq
  exact h.slot _ _ _ e (by omega)

theorem Layout.reflect (l : Layout M B f) (h : Pattern M L) (hs : Layer M S)
    (eq : (f a u p).1 = (f a u q).1) : M.node u p = M.node u q := by
  rcases l.classify a u p with old | ⟨r,w,e,c,eq'⟩ | eq'
  · obtain ⟨x,m,t⟩ := old.used
    exact old.reflect h.toProperBoard hs.proper (l.existing m (eq.symm.trans t.symm)) eq
  · rw [eq'] at eq
    obtain ⟨_,s,d,n,y,same,_⟩ := l.slotTag (a := a) (u := u) (p := q)
      (v := !u) (d := putAt M (!u) r w) eq.symm
    have sr := samePort h hs y c same
    rw [e,n,sr]
  · rw [eq'] at eq
    have t := l.privateTag (a := a) (u := u) (p := q)
      (k := a.val) (c := M.atEnd u p) eq.symm
    exact congrArg Prod.snd t.2.symm

theorem Layout.chart (l : Layout M B f) (h : Pattern M L) (hs : Layer M S)
    {J : Set Address} (a : Hub M (addressBoard S))
    (m : ∀ p, traceAddr M f a p ∈ J) :
    Chart M (addressBoard J) (fun p => ⟨traceAddr M f a p,m p⟩) := by
  constructor
  · intro u p q
    exact ⟨fun e => l.reflect h hs (a := a) (p := p) (q := q) (u := u) e,
      fun e => by have z := congrArg Prod.fst (l.coherent a e); exact z⟩
  · intro u p q eq
    change M.loc u q+(f a u q).2 - (M.loc u p+(f a u p).2) = M.loc u q - M.loc u p
    rw [l.coherent a eq]
    omega

end
section
variable {I : Type} {M : Board I} {L : ℤ} {S : Set Address} {B : Supply S}
    {a b : Hub M (addressBoard S)} {f : Plan M S} {p q r : I} {u v : Bool} {w d : Port}
    {x y : Address}

def Used (S : Set Address) (u : Bool) (n : ℕ) := ∃ y ∈ S, (y u).1 = n

def Stem (B : Supply S) (x : Address) (u : Bool) (w : Port) :=
  Used S u w.1 ∧ (∀ y ∈ S, w ≠ y u) ∧ x u = w ∧ x (!u) = (B.slot u w,0)

def Shore (B : Supply S) (x : Address) := x ∈ S ∨ ∃ u w, Stem B x u w

def Pool (M : Board I) (B : Supply S) (f : Plan M S) : Set Address :=
  {x | Shore B x ∨ ∃ a p, x = traceAddr M f a p}

def PrivateAt (B : Supply S) (c : Point) := ∃ k z, c.2 = B.own k z

theorem boolCases (u v : Bool) : u = v ∨ u = (!v) := by
  cases u <;> cases v <;> simp

theorem Used.noSlot (c : Used S u n) (B : Supply S) (v : Bool) (w : Port) :
    n ≠ B.slot v w := by
  obtain ⟨x,m,rfl⟩ := c
  exact B.slotOld _ m _ _ _

theorem Shore.kind (c : Shore B x) (u : Bool) :
    Used S u (x u).1 ∨ ∃ w, Stem B x (!u) w ∧ x u = (B.slot (!u) w,0) := by
  rcases c with old | ⟨v,w,s⟩
  · exact Or.inl ⟨x,old,rfl⟩
  rcases boolCases v u with rfl | rfl
  · left
    rw [s.2.2.1]
    exact s.1
  · exact Or.inr ⟨w,s,by simpa using s.2.2.2⟩

theorem Shore.clear (c : Shore B x) (u : Bool) : ¬ PrivateAt B (u,(x u).1) := by
  rintro ⟨k,z,eq⟩
  change (x u).1 = B.own k z at eq
  rcases c.kind u with ⟨y,m,e⟩ | ⟨w,_,e⟩
  · exact B.ownOld _ m _ k z (e.trans eq)
  · rw [e] at eq
    exact B.diff (!u) w _ _ eq

theorem Stem.only (c : Stem B x u w) (l : Stem B y u w) : x = y := by
  funext v
  rcases boolCases v u with rfl | rfl
  · exact c.2.2.1.trans l.2.2.1.symm
  · exact c.2.2.2.trans l.2.2.2.symm

theorem Shore.atSlot (c : Shore B x) (e : (x u).1 = B.slot v w) :
    (!u) = v ∧ Stem B x v w := by
  rcases c.kind u with old | ⟨d,k,m⟩
  · exact (old.noSlot _ _ _ e).elim
  rw [m] at e
  obtain ⟨ty,same⟩ := B.uniqueSlot (!u) v d w e
  subst v
  subst w
  exact ⟨rfl,k⟩

theorem Shore.same (hs : Layer M S) (c : Shore B x) (l : Shore B y)
    (e : x u = y u) : x = y := by
  rcases c.kind u with old | ⟨w,k,m⟩
  · rcases l.kind u with old' | ⟨w,k,m⟩
    · have cases : ∀ z, Shore B z → Used S u (z u).1 →
          z ∈ S ∨ Stem B z u (z u) := by
        rintro z (m | ⟨v,w,s⟩) present
        · exact Or.inl m
        rcases boolCases v u with rfl | rfl
        · right
          rw [s.2.2.1]
          exact s
        · apply (present.noSlot B (!u) w).elim
          exact congrArg Prod.fst (show z u = (B.slot (!u) w,0) by simpa using s.2.2.2)
      rcases cases x c old with a | a <;> rcases cases y l old' with b | b
      · have eq := hs.proper.slot u ⟨x,a⟩ ⟨y,b⟩ (congrArg Prod.fst e) (congrArg Prod.snd e)
        exact congrArg (fun i : S => i.val) eq
      · exact (b.2.1 x a e.symm).elim
      · exact (a.2.1 y b e).elim
      · rw [e] at a
        exact a.only b
    · rw [e,m] at old
      exact (old.noSlot B (!u) w rfl).elim
  · have eq : (y u).1 = B.slot (!u) w := by rw [← e,m]
    exact k.only (l.atSlot eq).2

theorem Shore.both (hs : Layer M S) (c : Shore B x) (l : Shore B y)
    (e : ∀ u, (x u).1 = (y u).1) : x = y := by
  have stemCase : ∀ a b : Address, Shore B b → (∀ u, (a u).1 = (b u).1) →
      ∀ v w, Stem B a v w → a = b := by
    intro a b lb eq v w s
    have z : (b (!v)).1 = B.slot v w := by rw [← eq,s.2.2.2]
    exact s.only (lb.atSlot z).2
  rcases c with a | ⟨v,w,k⟩
  · rcases l with b | ⟨v,w,k⟩
    · have eq := hs.proper.parallel ⟨x,a⟩ ⟨y,b⟩ (e false) (e true)
      exact congrArg (fun i : S => i.val) eq
    exact (stemCase y x (Or.inl a) (fun u => (e u).symm) v w k).symm
  exact stemCase x y l e v w k

theorem Layout.shoreOf (l : Layout M B f) (h : Pattern M L) (hs : Layer M S)
    (touch : Touch a u p) : Shore B (traceAddr M f a p) := by
  by_cases other : Touch a (!u) p
  · obtain ⟨x,s⟩ := twoTouch h.toProperBoard touch other
    left
    rw [l.seed s]
    exact x.property
  obtain ⟨w,c⟩ := touch
  have slot : f a (!u) p = elbow B M (!u) p w :=
    (l a (!u) p).2.1 other p rfl w (by simpa using c)
  refine Or.inr ⟨u,putAt M u p w,c.used,?_,l.atContact c,?_⟩
  · intro y m
    rw [← l.atContact c]
    exact l.noOccupant hs ⟨_,c⟩ other ⟨y,m⟩
  · unfold traceAddr
    rw [slot]
    simp [elbow,putAt]

theorem Layout.surface (l : Layout M B f) (h : Pattern M L) (hs : Layer M S)
    (clear : ∀ u, ¬ PrivateAt B (u,(traceAddr M f a p u).1)) :
    Shore B (traceAddr M f a p) := by
  by_cases left : Touch a false p
  · exact l.shoreOf h hs left
  by_cases right : Touch a true p
  · exact l.shoreOf h hs right
  have side : ∀ u, Border a u p := by
    intro u
    by_contra no
    have out : ¬ Touch a u p := by cases u <;> assumption
    apply clear u
    refine ⟨a.val,M.atEnd u p,?_⟩
    change (f a u p).1 = _
    rw [(l a u p).2.2 out no]
  exact (nearSpoke h left right (side false) (side true)).elim

end
section
variable {I : Type} {M : Board I} {L : ℤ} {S : Set Address} {B : Supply S}
    {a b : Hub M (addressBoard S)} {f : Plan M S} {p q r : I} {u v : Bool} {w d : Port}
    {x y : Address}

theorem Layout.placeSlot (l : Layout M B f) (hs : Layer M S)
    (eq : (traceAddr M f a p u).1 = B.slot v w) :
    (!u) = v ∧ ∃ q, Stem B (traceAddr M f a q) v w ∧ M.node u q = M.node u p ∧
      M.delta u q p = (traceAddr M f a p u).2 ∧ Contact a v q (f a v q) := by
  obtain ⟨ty,q,d,e,c,port,val⟩ := l.slotTag (a := a) (p := p) (u := u) eq
  subst v
  have old : Touch a (!u) q := ⟨d,c⟩
  have no : ¬ Touch a u q := by
    rintro ⟨s,k⟩
    obtain ⟨x,m,t⟩ := k.used
    have z : (f a u p).1 = B.slot (!u) w := eq
    rw [l.coherent a e,(l a u q).1 s k] at z
    exact B.slotOld _ m _ _ _ (t.trans z)
  have new : traceAddr M f a q u = (B.slot (!u) w,0) := by
    unfold traceAddr
    rw [← l.coherent a e,val]
    simp [elbow,putAt,← port]
  refine ⟨rfl,q,⟨?_,?_,(l.atContact c).trans port,by simpa using new⟩,e.symm,?_,?_⟩
  · rw [← port]
    exact c.used
  · intro x xm
    rw [← port,← l.atContact c]
    exact l.noOccupant hs old (by simpa using no) ⟨x,xm⟩
  · unfold traceAddr
    rw [val]
    change M.loc u p - M.loc u q = M.loc u p + -M.loc u q
    omega
  · rw [(l a (!u) q).1 _ c]
    exact c

theorem Layout.tagged (l : Layout M B f) (mx : x ∈ Pool M B f)
    {k : Key} {c : Point} (eq : (x u).1 = B.own k c) :
    ∃ a p, x = traceAddr M f a p ∧ a.val = k ∧ M.atEnd u p = c := by
  rcases mx with old | ⟨a,p,rfl⟩
  · exact (old.clear u ⟨k,c,eq⟩).elim
  exact ⟨a,p,rfl,l.privateTag (a := a) (p := p) (u := u) eq⟩

theorem Layout.shore (l : Layout M B f) (h : Pattern M L) (hs : Layer M S)
    (mx : x ∈ Pool M B f) (cl : ∀ u, ¬ PrivateAt B (u,(x u).1)) : Shore B x := by
  rcases mx with yes | ⟨a,p,rfl⟩
  · exact yes
  exact l.surface h hs cl

theorem Layout.parallel (l : Layout M B f) (h : Pattern M L) (hs : Layer M S)
    (mx : x ∈ Pool M B f) (my : y ∈ Pool M B f)
    (e : ∀ u, (x u).1 = (y u).1) : x = y := by
  by_cases privateX : ∃ u, PrivateAt B (u,(x u).1)
  · obtain ⟨u,k,c,eq⟩ := privateX
    change (x u).1 = B.own k c at eq
    obtain ⟨a,p,rfl,rfl,rfl⟩ := l.tagged mx eq
    obtain ⟨b,q,rfl,tag,_⟩ := l.tagged my ((e u).symm.trans eq)
    have ba : b = a := Subtype.ext tag
    subst b
    have same : ∀ v, M.node v p = M.node v q :=
      fun v => l.reflect h hs (a := a) (u := v) (p := p) (q := q) (e v)
    rw [h.parallel _ _ (same false) (same true)]
  have clear : ∀ u, ¬ PrivateAt B (u,(x u).1) := fun u t => privateX ⟨u,t⟩
  exact Shore.both hs (l.shore h hs mx clear) (l.shore h hs my
    (fun u => by rw [← e u]; exact clear u)) e

theorem Layout.inChart (l : Layout M B f) (h : Pattern M L) (hs : Layer M S)
    (eq : traceAddr M f a p u = traceAddr M f a q u) : p = q := by
  have left := congrArg Prod.fst eq
  have line := l.reflect h hs (a := a) (p := p) (q := q) (u := u) left
  have right := congrArg Prod.snd eq
  change M.loc u p + (f a u p).2 = M.loc u q + (f a u q).2 at right
  rw [l.coherent a line] at right
  exact h.slot _ _ _ line (by omega)

theorem Layout.atFresh (l : Layout M B f) (h : Pattern M L) (hs : Layer M S)
    (mx : x ∈ Pool M B f) (eq : (x u).1 = B.slot v w)
    (z : (x u).2 = 0) : Stem B x v w := by
  rcases mx with old | ⟨a,p,rfl⟩
  · exact (old.atSlot eq).2
  obtain ⟨_,q,s,e,d,_⟩ := l.placeSlot hs eq
  have same : q = p := by
    apply h.slot _ _ _ e
    rw [z] at d
    unfold Board.delta at d
    omega
  exact same ▸ s

theorem Layout.across (l : Layout M B f) (h : Pattern M L) (hs : Layer M S)
    (mx : x ∈ Pool M B f) (my : y ∈ Pool M B f)
    (eq : (x u).1 = B.slot v w) (same : x u = y u) : x = y := by
  have eq' : (y u).1 = B.slot v w := by rw [← same,eq]
  by_cases zero : (x u).2 = 0
  · exact (l.atFresh h hs mx eq zero).only (l.atFresh h hs my eq' (by rw [← same,zero]))
  have outside : ∀ z ∈ Pool M B f, z u = x u → ∃ a p, z = traceAddr M f a p := by
    rintro z (old | placed) e
    · obtain ⟨ty,s⟩ := old.atSlot (show (z u).1 = B.slot v w by rw [e,eq])
      have m := s.2.2.2
      rw [← ty,Bool.not_not,e] at m
      exact (zero (congrArg Prod.snd m)).elim
    · exact placed
  obtain ⟨a,p,rfl⟩ := outside x mx rfl
  obtain ⟨b,q,rfl⟩ := outside y my same.symm
  obtain ⟨_,r,s,e,d,c⟩ := l.placeSlot hs eq
  obtain ⟨_,t,k,o,j,m⟩ := l.placeSlot hs eq'
  have run : Along M u r p (traceAddr M f a p u).2 := by
    refine ⟨e,?_,d⟩
    intro h'
    subst r
    exact zero (d.symm.trans (sub_self _))
  have run' : Along M u t q (traceAddr M f a p u).2 := by
    rw [same] at zero ⊢
    refine ⟨o,?_,j⟩
    intro h'
    subst t
    exact zero (j.symm.trans (sub_self _))
  obtain ⟨rt,pq⟩ := h.unique _ _ _ _ _ _ run run'
  subst t
  subst q
  have off : f a v r = f b v r :=
    putInj M v r ((l.atContact c).symm.trans
      ((s.2.2.1.trans k.2.2.1.symm).trans (l.atContact m)))
  rw [off] at c
  rw [c.hub hs.proper hs.saturated m]

theorem Layout.same (l : Layout M B f) (h : Pattern M L) (hs : Layer M S)
    (mx : x ∈ Pool M B f) (my : y ∈ Pool M B f) (eq : x u = y u) : x = y := by
  have inside : ∀ z ∈ Pool M B f, z u = x u → ¬ Shore B z → x = y := by
    intro z mz e out
    rcases mz with old | ⟨a,p,rfl⟩
    · exact (out old).elim
    rcases l.classify a u p with c | ⟨r,w,_,_,val⟩ | val
    · exact (out (l.shoreOf h hs ⟨_,c⟩)).elim
    · apply l.across h hs mx my (v := !u) (w := putAt M (!u) r w) _ eq
      rw [← e]
      have t := congrArg Prod.fst val
      exact t
    have name : (x u).1 = B.own a.val (M.atEnd u p) := by
      rw [← e]
      change (f a u p).1 = _
      rw [val]
    obtain ⟨b,q,rfl,be,_⟩ := l.tagged mx name
    obtain ⟨d,r,rfl,de,_⟩ := l.tagged my (show (y u).1 = _ by rw [← eq,name])
    have ba : b = a := Subtype.ext be
    have da : d = a := Subtype.ext de
    subst b
    subst d
    rw [l.inChart h hs eq]
  by_cases left : Shore B x
  · by_cases right : Shore B y
    · exact Shore.same hs left right eq
    exact inside y my eq.symm right
  exact inside x mx rfl left

theorem Layout.poolProper (l : Layout M B f) (h : Pattern M L) (hs : Layer M S) :
    ProperBoard (addressBoard (Pool M B f)) := by
  constructor
  · intro u x y e d
    exact Subtype.ext (l.same h hs x.property y.property (u := u) (Prod.ext e d))
  · intro x y e d
    exact Subtype.ext (l.parallel h hs x.property y.property (fun u => by cases u <;> assumption))

end
section
variable {I : Type} {M : Board I} {L : ℤ} {S : Set Address} {B : Supply S}
    {a b : Hub M (addressBoard S)} {f : Plan M S} {p q r : I} {u v : Bool}
    {x y : Address}

def copyIn (M : Board I) (B : Supply S) (f : Plan M S) (a : Hub M (addressBoard S))
    (p : I) : Pool M B f :=
  ⟨traceAddr M f a p,Or.inr ⟨a,p,rfl⟩⟩

theorem Layout.chartIn (l : Layout M B f) (h : Pattern M L) (hs : Layer M S)
    (a : Hub M (addressBoard S)) :
    Chart M (addressBoard (Pool M B f)) (copyIn M B f a) :=
  l.chart h hs a (fun p => Or.inr ⟨a,p,rfl⟩)

theorem Layout.poolGrows (l : Layout M B f) (h : Pattern M L) (hs : Layer M S) :
    Grows M S (Pool M B f) := by
  have sub : S ⊆ Pool M B f := fun _ m => Or.inl (Or.inl m)
  refine ⟨sub,?_⟩
  intro x xm
  let y : S := ⟨x.val,xm⟩
  constructor
  · intro u i
    let w : Port := ((x.val u).1,(x.val u).2+i)
    have ex : ∃ z : Pool M B f, z.val u = w := by
      by_cases old : ∃ z ∈ S, w = z u
      · obtain ⟨z,zm,eq⟩ := old
        exact ⟨⟨z,sub zm⟩,eq.symm⟩
      let z : Address := fun v => if v = u then w else (B.slot u w,0)
      have eq : z u = w := by simp [z]
      have stem : Stem B z u w :=
        ⟨⟨_,xm,rfl⟩,fun t tm te => old ⟨t,tm,te⟩,eq,
          by simp [z,show (!u) ≠ u by cases u <;> decide]⟩
      exact ⟨⟨z,Or.inl (Or.inr ⟨u,w,stem⟩)⟩,eq⟩
    obtain ⟨z,eq⟩ := ex
    refine ⟨z,?_,?_⟩
    · change (x.val u).1 = (z.val u).1
      rw [eq]
    · change (z.val u).2 - (x.val u).2 = i
      rw [eq]
      dsimp only [w]
      omega
  · intro p
    by_cases no : OpenSeed M (addressBoard S) p y
    · obtain ⟨a,s⟩ := seedExists no
      exact ⟨_,l.chartIn h hs a,Subtype.ext (l.seed s)⟩
    unfold OpenSeed at no
    obtain ⟨F,c,e⟩ := not_not.mp no
    exact ⟨_,c.trans (embedChart sub),congrArg (embedAddr sub) e⟩

theorem Layout.unused (l : Layout M B f)
    (m : x ∈ Pool M B f) (u : Bool) (i : ℕ) : (x u).1 ≠ B.spare i := by
  rcases m with old | ⟨a,p,rfl⟩
  · rcases old.kind u with ⟨y,ym,eq⟩ | ⟨w,_,eq⟩
    · rw [← eq]
      exact B.skip _ ym _ _
    · rw [eq]
      exact B.slotNew _ _ _
  change (f a u p).1 ≠ _
  rcases l.classify a u p with c | ⟨q,w,_,_,eq⟩ | eq
  · obtain ⟨y,ym,e⟩ := c.used
    rw [← e]
    exact B.skip _ ym _ _
  · rw [eq]
    exact B.slotNew _ _ _
  · rw [eq]
    exact B.ownNew _ _ _

theorem Layout.contactSpoke (l : Layout M B f) {test : I → Prop} (old : Touch a u p)
    (accept : ∀ q x, Seed a q x → test q) :
    ∃ n ≤ 1, Spoke M (addressBoard (Pool M B f)) (PrivateAt B) (copyIn M B f a)
      (a.val.1,a.val.2.1) (M.atEnd u p) n test := by
  by_cases eq : u = a.val.1
  · subst u
    have e : M.atEnd a.val.1 p = (a.val.1,a.val.2.1) := Prod.ext rfl old.center
    rw [e]
    exact ⟨0,by omega,.here⟩
  have ty : (!u) = a.val.1 := by cases u <;> cases e : a.val.1 <;> simp [e] at eq ⊢
  obtain ⟨_,q,x,s,pe,_⟩ := old
  have safe : Surface (addressBoard (Pool M B f)) (PrivateAt B) (copyIn M B f a q) := by
    have shore : Shore B (traceAddr M f a q) := by rw [l.seed s]; exact Or.inl x.property
    exact shore.clear
  have first : M.atEnd u p = M.atEnd u q := Prod.ext rfl pe
  have last : M.atEnd (!u) q = (a.val.1,a.val.2.1) := by rw [ty]; exact Prod.ext rfl s.center
  rw [first]
  exact ⟨1,le_rfl,.step (accept _ _ s) safe (by rw [last]; exact .here)⟩

theorem Layout.room (l : Layout M B f) (h : Pattern M L) (hs : Layer M S)
    (a : Hub M (addressBoard S)) :
    Room M (addressBoard (Pool M B f)) (PrivateAt B) (copyIn M B f a) := by
  refine ⟨l.chartIn h hs a,?_,⟨(a.val.1,a.val.2.1),?_⟩⟩
  · rintro u p y ⟨k,c,tag⟩ same
    change (f a u p).1 = B.own k c at tag
    have ta := l.privateTag (a := a) (p := p) (u := u) tag
    change (f a u p).1 = (y.val u).1 at same
    obtain ⟨b,q,eq,tb,_⟩ := l.tagged y.property (same.symm.trans tag)
    have ab : a = b := Subtype.ext (ta.1.trans tb.symm)
    subst b
    exact ⟨q,Subtype.ext eq.symm⟩
  · intro u p outside
    by_cases old : Touch a u p
    · obtain ⟨n,le,k⟩ := l.contactSpoke (test := fun _ => True) old (fun _ _ _ => trivial)
      exact ⟨n,by omega,k⟩
    have border : Border a u p := by
      by_contra no
      apply outside
      refine ⟨a.val,M.atEnd u p,?_⟩
      change (f a u p).1 = _
      rw [(l a u p).2.2 old no]
    obtain ⟨q,e,t⟩ := border
    have test : ∀ r x, Seed a r x → r ≠ q := by
      rintro r x s rfl
      exact old ⟨_,(s.contact u).move e.symm⟩
    obtain ⟨n,le,k⟩ := l.contactSpoke (test := fun r => r ≠ q) t test
    have safe : Surface (addressBoard (Pool M B f)) (PrivateAt B) (copyIn M B f a q) :=
      (l.shoreOf h hs t).clear
    rw [show M.atEnd u p = M.atEnd u q from Prod.ext rfl e]
    exact ⟨n+1,by omega,.step trivial safe k⟩

theorem Layout.stems (l : Layout M B f) (h : Pattern M L) (hs : Layer M S)
    (x : Pool M B f) (old : x.val ∉ S)
    (sf : Surface (addressBoard (Pool M B f)) (PrivateAt B) x) :
    ∃ u, ∀ y : Pool M B f, (addressBoard (Pool M B f)).node u x =
        (addressBoard (Pool M B f)).node u y →
      (Surface (addressBoard (Pool M B f)) (PrivateAt B) y → x = y ∧ y.val ∉ S) ∧
      (x ≠ y → Paired M (addressBoard (Pool M B f)) x y) := by
  rcases l.shore h hs x.property sf with o | ⟨v,w,s⟩
  · exact (old o).elim
  refine ⟨!v,?_⟩
  intro y eq
  have tag : (y.val (!v)).1 = B.slot v w := by
    change (x.val (!v)).1 = (y.val (!v)).1 at eq
    rw [← eq,s.2.2.2]
  have yes : Shore B y.val → x = y := by
    intro shore
    exact Subtype.ext (s.only (shore.atSlot tag).2)
  constructor
  · intro sy
    have same := yes (l.shore h hs y.property sy)
    exact ⟨same,same ▸ old⟩
  intro ne
  rcases y.property with o | ⟨a,p,e⟩
  · exact (ne (yes o)).elim
  rw [e] at tag
  obtain ⟨_,q,stem,_⟩ := l.placeSlot hs tag
  exact ⟨_,l.chartIn h hs a,q,p,Subtype.ext (stem.only s),Subtype.ext e.symm⟩

theorem makePatch {I : Type} [Fintype I] [Nonempty I] {M : Board I} {L : ℤ}
    (h : Pattern M L) {S : Set Address} (hs : Layer M S) :
    ∃ J K, Patch M S J K := by
  obtain ⟨B⟩ := supplyExists hs
  obtain ⟨f,l⟩ := layoutExists h hs B
  refine ⟨Pool M B f,PrivateAt B,l.poolGrows h hs,⟨B.spare,B.inj,?_⟩,l.poolProper h hs,
    ?_,l.stems h hs,?_⟩
  · exact fun _ m => l.unused m
  · intro x m
    exact Shore.clear (B := B) (x := x.val) (Or.inl m)
  intro x no
  rcases x.property with shore | ⟨a,p,e⟩
  · exact (no shore.clear).elim
  exact ⟨_,l.room h hs a,p,Subtype.ext e.symm⟩

end
section
variable {I E : Type} {M : Board I} {T : Board E} {F : I → E}
    {K : Point → Prop} {a b c : Point} {u : Bool} {p q r : I} {n m : ℕ} {test : I → Prop}

def Passage (M : Board I) (a b : Point) (n : ℕ) (p q : I) :=
  ∃ (v : ℕ → Bool) (e : ℕ → I), 0 < n ∧
    M.atEnd (v 0) (e 0) = a ∧ M.atEnd (!(v (n-1))) (e (n-1)) = b ∧
    e 0 = p ∧ e (n-1) = q ∧
    ∀ i, i+1 < n → e i ≠ e (i+1) ∧
      M.atEnd (!(v i)) (e i) = M.atEnd (v (i+1)) (e (i+1))

theorem Passage.left (w : Passage M (M.atEnd u r) b n p q) (ne : r ≠ p) :
    Passage M (M.atEnd (!u) r) b (n+1) r q := by
  obtain ⟨v,e,pos,first,last,x,y,step⟩ := w
  let t := fun i : ℕ => if i = 0 then !u else v (i-1)
  let f := fun i : ℕ => if i = 0 then r else e (i-1)
  have fe : f (n+1-1) = e (n-1) := by simp [f,show n ≠ 0 by omega]
  refine ⟨t,f,by omega,rfl,?_,rfl,fe.trans y,?_⟩
  · rw [fe]
    simpa only [t,Nat.add_sub_cancel,if_neg (show n ≠ 0 by omega)] using last
  intro i hi
  cases i with
  | zero =>
    change r ≠ e 0 ∧ M.atEnd (!(!u)) r = M.atEnd (v 0) (e 0)
    rw [first]
    exact ⟨by rw [x]; exact ne,by cases u <;> rfl⟩
  | succ i =>
    simpa [t,f] using step i (by omega)

theorem Passage.right (w : Passage M a (M.atEnd u r) n p q) (ne : q ≠ r) :
    Passage M a (M.atEnd (!u) r) (n+1) p r := by
  obtain ⟨v,e,pos,first,last,x,y,step⟩ := w
  let t := fun i : ℕ => if i < n then v i else u
  let f := fun i : ℕ => if i < n then e i else r
  refine ⟨t,f,by omega,?_,?_,?_,?_,?_⟩
  · simpa [t,f,pos] using first
  · simp [t,f]
  · simpa [f,pos] using x
  · simp [f]
  intro i hi
  by_cases lt : i+1 < n
  · simpa [t,f,lt,show i < n by omega] using step i lt
  have e1 : e i = q := by rw [show i = n-1 by omega,y]
  have e2 : M.atEnd (!(v i)) (e i) = M.atEnd u r := by rw [show i = n-1 by omega,last]
  simp only [t,f,if_pos (show i < n by omega),if_neg lt]
  exact ⟨by rw [e1]; exact ne,e2⟩

theorem Spoke.enter (s : Spoke M T K F a b m test) (w : Passage M b c n p q)
    (ne : ∀ x, test x → Surface T K (F x) → x ≠ p) :
    ∃ r, Passage M a c (n+m) r q := by
  induction s generalizing n p with
  | here => exact ⟨p,w⟩
  | @step r u m t ok safe rest ih =>
    have big := w.left (ne _ ok safe)
    rw [show n+(m+1) = n+1+m by omega]
    exact ih big (fun x hx _ => hx)

theorem Spoke.exit (s : Spoke M T K F a b m test) (w : Passage M c b n p q)
    (ne : ∀ x, test x → Surface T K (F x) → x ≠ q) :
    ∃ r, Passage M c a (n+m) p r := by
  induction s generalizing n q with
  | here => exact ⟨q,w⟩
  | @step r u m t ok safe rest ih =>
    have big := w.right (ne _ ok safe).symm
    rw [show n+(m+1) = n+1+m by omega]
    exact ih big (fun x hx _ => hx)

theorem Spoke.near (s : Spoke M T K F a b m test) : Near M b a m ∧ Near M a b m := by
  induction s with
  | here => exact ⟨.same _,.same _⟩
  | @step p u n t ok safe rest ih =>
    have back := Near.edge (M := M) p (!u)
    have eq : (!(!u)) = u := by cases u <;> rfl
    rw [eq] at back
    exact ⟨by rw [show n+1 = 1+n by omega]; exact (Near.edge (M := M) p u).join ih.1,ih.2.join back⟩

theorem Room.long {L : ℤ} (room : Room M T K F) (h : Pattern M L)
    {v : Bool} (w : Passage M (M.atEnd u p) (M.atEnd v q) n p q)
    (left : ¬ K (T.atEnd u (F p))) (right : ¬ K (T.atEnd v (F q)))
    (x : ¬ Surface T K (F p)) (y : ¬ Surface T K (F q)) :
    10000 ≤ n ∧ ∃ m ≤ 40, Near M (M.atEnd u p) (M.atEnd v q) m := by
  obtain ⟨a,head⟩ := room.center
  obtain ⟨i,li,s⟩ := head u p left
  obtain ⟨j,lj,t⟩ := head v q right
  obtain ⟨r,big⟩ := s.enter w (fun _ _ sf eq => x (eq ▸ sf))
  obtain ⟨z,both⟩ := t.exit big (fun _ _ sf eq => y (eq ▸ sf))
  obtain ⟨d,e,pos,l,k,_,_,steps⟩ := both
  have := h.girth (n+i+j) d e ⟨pos,l.trans k.symm,steps⟩
  exact ⟨by omega,_,by omega,s.near.1.join t.near.2⟩

end

section
variable {I E : Type} {M : Board I} {T : Board E} {F : I → E}
    {K : Point → Prop} {n i j : ℕ} {e : ℕ → E} {u : ℕ → Bool}

theorem Circuit.ends (c : Circuit T n u e) (k : ℕ) (small : k+1 < n) :
    (!(u k)) = u (k+1) ∧ T.node (u (k+1)) (e k) = T.node (u (k+1)) (e (k+1)) := by
  have m := (c.2.2 k small).2
  have eq : (!(u k)) = u (k+1) := congrArg Prod.fst m
  rw [eq] at m
  exact ⟨eq,congrArg Prod.snd m⟩

theorem Circuit.interval (c : Circuit T n u e)
    (first : ¬ K (T.atEnd (u 0) (e 0)))
    (hit : ∃ k < n, ¬ Surface T K (e k)) :
    ∃ i j, i < j ∧ j ≤ n ∧ ¬ Surface T K (e i) ∧
      ¬ K (T.atEnd (u i) (e i)) ∧ ¬ K (T.atEnd (!(u (j-1))) (e (j-1))) ∧
      ∀ k, i < k → k < j → K (T.atEnd (u k) (e k)) := by
  classical
  let i := Nat.find hit
  obtain ⟨lt,inside⟩ : i < n ∧ ¬ Surface T K (e i) := Nat.find_spec hit
  have start : ¬ K (T.atEnd (u i) (e i)) := by
    by_cases z : i = 0
    · rw [z]
      exact first
    have st : Surface T K (e (i-1)) := by
      by_contra no
      exact Nat.find_min hit (m := i-1) (by change i-1 < i; omega) ⟨by omega,no⟩
    have eq := (c.2.2 (i-1) (by omega)).2
    rw [show i-1+1 = i by omega] at eq
    rw [← eq]
    exact st _
  have stop : ∃ j, i < j ∧ j ≤ n ∧ ¬ K (T.atEnd (!(u (j-1))) (e (j-1))) :=
    ⟨n,lt,le_rfl,by rw [← c.2.1]; exact first⟩
  let j := Nat.find stop
  obtain ⟨lo,up,last⟩ : i < j ∧ j ≤ n ∧ ¬ K (T.atEnd (!(u (j-1))) (e (j-1))) :=
    Nat.find_spec stop
  refine ⟨i,j,lo,up,inside,start,last,?_⟩
  intro k l r
  by_contra no
  apply Nat.find_min stop r
  refine ⟨l,by omega,?_⟩
  rw [(c.2.2 (k-1) (by omega)).2,show k-1+1 = k by omega]
  exact no

theorem Room.read (room : Room M T K F) (c : Circuit T n u e)
    (_lo : i < j) (up : j ≤ n) (first : ∃ p, F p = e i)
    (inside : ∀ k, i < k → k < j → K (T.atEnd (u k) (e k))) :
    ∃ z : ℕ → I, ∀ k, i ≤ k → k < j → F (z k) = e k := by
  classical
  have all : ∀ k, i ≤ k → k < j → ∃ q, F q = e k := by
    intro k
    induction k with
    | zero =>
      intro l _
      rw [show 0 = i by omega]
      exact first
    | succ k ih =>
      intro l r
      by_cases eq : i = k+1
      · rw [← eq]
        exact first
      obtain ⟨p,ep⟩ := ih (by omega) (by omega)
      obtain ⟨t,m⟩ := c.ends k (by omega)
      have old := inside (k+1) (by omega) r
      rw [← (c.2.2 k (by omega)).2,t,← ep] at old
      rw [← ep] at m
      exact room.exclusive _ _ _ old m
  have yes : ∀ k, ∃ p, i ≤ k → k < j → F p = e k := by
    intro k
    by_cases ok : i ≤ k ∧ k < j
    · obtain ⟨p,f⟩ := all _ ok.1 ok.2
      exact ⟨p,fun _ _ => f⟩
    obtain ⟨p,_⟩ := first
    exact ⟨p,fun l r => (ok ⟨l,r⟩).elim⟩
  choose z hz using yes
  exact ⟨z,hz⟩

theorem readPassage (ch : Chart M T F) (c : Circuit T n u e)
    (lo : i < j) (up : j ≤ n) {z : ℕ → I} (arc : ∀ k, i ≤ k → k < j → F (z k) = e k) :
    Passage M (M.atEnd (u i) (z i)) (M.atEnd (!(u (j-1))) (z (j-1))) (j-i)
      (z i) (z (j-1)) := by
  refine ⟨fun k => u (i+k),fun k => z (i+k),by omega,rfl,?_,rfl,?_,?_⟩
  · simp only [show i+(j-i-1) = j-1 by omega]
  · simp only [show i+(j-i-1) = j-1 by omega]
  intro k l
  obtain ⟨ne,eq⟩ := c.2.2 (i+k) (by omega)
  rw [← arc (i+k) (by omega) (by omega),← arc (i+k+1) (by omega) (by omega)] at ne eq
  rw [show i+k+1 = i+(k+1) by omega] at ne eq
  exact ⟨fun m => ne (congrArg F m),ch.atEndEq.mp eq⟩

theorem Room.interval {L : ℤ} (room : Room M T K F) (h : Pattern M L)
    (c : Circuit T n u e) (lo : i < j) (up : j ≤ n) (first : ∃ p, F p = e i)
    (hit : ¬ Surface T K (e i)) (start : ¬ K (T.atEnd (u i) (e i)))
    (last : ¬ K (T.atEnd (!(u (j-1))) (e (j-1))))
    (inside : ∀ k, i < k → k < j → K (T.atEnd (u k) (e k))) :
    i+10000 ≤ j ∧ ∃ z : ℕ → I, (∀ k, i ≤ k → k < j → F (z k) = e k) ∧
      ∃ m ≤ 40, Near M (M.atEnd (u i) (z i)) (M.atEnd (!(u (j-1))) (z (j-1))) m := by
  obtain ⟨z,arc⟩ := room.read c lo up first inside
  have inner : ¬ Surface T K (e (j-1)) := by
    by_cases eq : i = j-1
    · rw [← eq]
      exact hit
    exact fun sf => sf _ (inside _ (by omega) (by omega))
  rw [← arc i le_rfl lo] at hit start
  rw [← arc _ (by omega) (by omega)] at last inner
  obtain ⟨big,w⟩ := room.long h (readPassage room.toChart c lo up arc) start last hit inner
  exact ⟨by omega,z,arc,w⟩

end
section
variable {I E : Type} {M : Board I} {L : ℤ} {S J : Set Address} {K : Point → Prop}
    {T : Board E} {p : I} {x : E} {v : Bool}

theorem fillByPair (h : Pattern M L) (matchV : Fits M T v p x) (_proper : ProperBoard T)
    (together : ∀ y, T.node v x = T.node v y → x ≠ y → Paired M T x y) :
    ∃ F, Chart M T F ∧ F p = x := by
  obtain ⟨q,y,ne,eq,xy,step⟩ := matchV
  have diff : x ≠ y := by
    intro e
    apply ne
    apply h.slot v _ _ eq
    rw [e] at step
    unfold Board.delta at step
    omega
  obtain ⟨F,c,r,s,rfl,rfl⟩ := together _ xy diff
  have model := (c.nodes _ _ _).mp xy
  have same := h.unique v p q r s (M.delta v p q) ⟨eq,ne,rfl⟩
    ⟨model,fun e => diff (congrArg F e),(c.delta v r s model).symm.trans step.symm⟩
  exact ⟨F,c,congrArg F same.1⟩

theorem Patch.saturation (t : Patch M S J K) (h : Pattern M L) :
    Saturated M (addressBoard J) := by
  intro p x l r
  have fit : ∀ u, Fits M (addressBoard J) u p x := by
    intro u
    cases u
    · exact l
    · exact r
  by_cases old : x.val ∈ S
  · exact (t.grows.2 x old).2 p
  by_cases sf : Surface (addressBoard J) K x
  · obtain ⟨u,all⟩ := t.slot x old sf
    exact fillByPair h (fit u) t.proper (fun y e => (all y e).2)
  obtain ⟨F,c,i,rfl⟩ := t.internal x sf
  have privateEnd : ∃ u, K ((addressBoard J).atEnd u (F i)) := by
    by_contra no
    exact sf (fun u value => no ⟨u,value⟩)
  obtain ⟨u,inside⟩ := privateEnd
  apply fillByPair h (fit u) t.proper
  intro y e _
  obtain ⟨j,eq⟩ := c.exclusive _ _ _ inside e
  exact ⟨F,c.toChart,i,j,rfl,eq⟩

theorem Circuit.nextEnd {n i : ℕ} {e : ℕ → E} {u : ℕ → Bool}
    (c : Circuit T n u e) (hi : i+1 < n) :
    T.node (!(u i)) (e i) = T.node (!(u i)) (e (i+1)) := by
  have eq := (c.2.2 i hi).2
  have ty : (!(u i)) = u (i+1) := congrArg Prod.fst eq
  rw [← ty] at eq
  exact congrArg Prod.snd eq

theorem Patch.allOld (t : Patch M S J K)
    {n : ℕ} {e : ℕ → J} {u : ℕ → Bool} (c : Circuit (addressBoard J) n u e)
    (first : (e 0).val ∈ S) (sf : ∀ i < n, Surface (addressBoard J) K (e i)) :
    ∀ i < n, (e i).val ∈ S := by
  intro i hi
  by_contra new
  obtain ⟨v,all⟩ := t.slot _ new (sf i hi)
  by_cases this : v = u i
  · subst v
    by_cases eq : i = 0
    · subst i
      exact new first
    have prev := (c.ends (i-1) (by omega)).2
    have ne := (c.2.2 (i-1) (by omega)).1
    rw [show i-1+1 = i by omega] at prev ne
    exact ne ((all _ prev.symm).1 (sf _ (by omega))).1.symm
  have other : v = (!(u i)) := by
    cases v <;> cases eq : u i <;> simp [eq] at this ⊢
  subst v
  by_cases endp : i+1 < n
  · exact (c.2.2 i endp).1 ((all _ (c.nextEnd endp)).1 (sf _ endp)).1
  have e' := c.2.1.symm
  rw [show n-1 = i by omega] at e'
  have ty : (!(u i)) = u 0 := congrArg Prod.fst e'
  rw [← ty] at e'
  have same : (addressBoard J).node (!(u i)) (e i) = (addressBoard J).node (!(u i)) (e 0) :=
    congrArg Prod.snd e'
  exact ((all _ same).1 (sf 0 c.1)).2 first

theorem Patch.based (t : Patch M S J K) (h : Pattern M L) (hs : Layer M S) :
    Rooted M (addressBoard J) ⟨origin,t.grows.1 hs.root⟩ := by
  intro n u e c start
  have old : (e 0).val ∈ S := by rw [start]; exact hs.root
  by_cases hit : ∃ i < n, ¬ Surface (addressBoard J) K (e i)
  · obtain ⟨i,j,lo,up,mid,l,r,inside⟩ := c.interval (t.old _ old _) hit
    obtain ⟨F,room,x,eq⟩ := t.internal _ mid
    obtain ⟨size,z,arc,w⟩ := room.interval h c lo up ⟨x,eq⟩ mid l r inside
    exact ⟨i,j,size,up,F,room.toChart,z,arc,w⟩
  have surf : ∀ i < n, Surface (addressBoard J) K (e i) := by
    intro i hi
    by_contra no
    exact hit ⟨i,hi,no⟩
  have all := t.allOld c old surf
  exact liftRooted _ hs.rooted (embedChart t.grows.1) c start
    (fun i hi => ⟨⟨(e i).val,all i hi⟩,rfl⟩)

theorem grow {I : Type} [Fintype I] [Nonempty I] {M : Board I} {L : ℤ}
    (h : Pattern M L) {S : Set Address} (hs : Layer M S) :
    ∃ J, Layer M J ∧ Grows M S J := by
  obtain ⟨J,K,t⟩ := makePatch h hs
  exact ⟨J,⟨t.grows.1 hs.root,t.spare,t.proper,t.saturation h,t.based h hs⟩,t.grows⟩

end

section
theorem develop {I : Type} [Fintype I] [Nonempty I] {M : Board I} {L : ℤ}
    (h : Pattern M L) : ∃ (E : Type) (T : Board E) (o : E), Developed M T o := by
  let X := {S : Set Address // Layer M S}
  have next : ∀ x : X, ∃ y : X, Grows M x.val y.val := by
    intro x
    obtain ⟨J,t,s⟩ := grow h x.property
    exact ⟨⟨J,t⟩,s⟩
  choose f hf using next
  let D : ℕ → X := Nat.rec ⟨_,firstLayer h⟩ (fun _ y => f y)
  exact layerLimit (fun j => (D j).val) (fun j => (D j).property) (fun j => hf (D j))

end

theorem buildFrame : ∃ (G : Type) (_ : Group G) (A : Frame G),
    Laws A ∧ ∃ Y N, Covered (A.gen false) (A.gen true) Y N := by
  obtain ⟨I,fin,ne,M,L,h⟩ := patternExists
  obtain ⟨E,T,o,dev⟩ := develop h
  obtain ⟨G,gr,B,act⟩ := actExists T dev.toProperBoard dev.total
  obtain ⟨A,f,t,b⟩ := placeFrame h dev act
  have laws := transferLaws h t b
  obtain ⟨p⟩ := ne
  exact ⟨G,gr,A,laws,frameCovered A laws ⟨f p,(t.pins _).mpr ⟨p,rfl⟩⟩⟩

theorem frameUP (h : Laws A) : UniqueProds G := by
  apply pairCriterion
  intro R S bad
  obtain ⟨u, D, F, H, K, m⟩ := minimalExists A h bad
  by_cases r : HasLeaf A H
  · by_cases s : HasLeaf A K
    · exact twoLeaves A h m r s
    · exact oneLeaf A h m r s
  · by_cases s : HasLeaf A K
    · exact oneLeaf A h (minimalSwap A m) s r
    · exact noLeaves A h m r s

end TripleWork

theorem OMA.solution : type_of% @OMA.S_mo_235062.main := by
  obtain ⟨G, inst, A, h, Y, N, hy⟩ := TripleWork.buildFrame
  obtain ⟨D, F, hd⟩ := TripleWork.makeSlip hy
  exact ⟨G, inst, TripleWork.frameUP A h, TripleWork.noTriple hd⟩
