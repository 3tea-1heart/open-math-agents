import OMAReductions.R_mo_509392_R1_H2_R1_H1_R1_H1_R1

-- Credit: @adamtaheri
-- AI assistance: Codex (gpt-6).
-- At each level use the high component of the midpoint after a common
-- choice of sign. Fill its holes by taking the complement of the exterior.
-- Every boundary vertex has two incident cut edges, one being its domino.
-- A parity potential on faces proves the boundary connected. Unit slopes
-- prohibit sharing a domino between distinct levels, giving strict nesting.

open OMA.S_mo_509392
open scoped Classical
namespace OMA.P_mo_509392_R1_H2_R1_H1_R1_H1_R1_H2

def B (p : Cell) : Prop := (p.1+p.2)%2 = 0
def D (m : Cell → Cell) (p q : Cell) : Prop :=
  adjacent p q ∧ (B p → m p = q) ∧ (¬ B q → m q = p)
def Ok (m : Cell → Cell) (p q : Cell) (a b : ℤ) : Prop :=
  |a-b| ≤ 1 ∧ (b < a → (B p ↔ m p = q)) ∧ (a < b → (B q ↔ m q = p))
def Slope (n : ℕ) (m : Cell → Cell) (u : Cell → ℤ) : Prop :=
  ∀ i < n, ∀ j < n,
    Ok m (i,j) (i,j+1) (u (i,j+1)) (u (i+1,j+1)) ∧
    Ok m (i,j) (i+1,j) (u (i+1,j+1)) (u (i+1,j))
def Rim (n : ℕ) (p : Cell) : Prop := p.1 = 0 ∨ p.2 = 0 ∨ n ≤ p.1 ∨ n ≤ p.2
def Touch (S : Cell → Prop) (p : Cell) : Prop :=
  S p ∨ S (p.1,p.2+1) ∨ S (p.1+1,p.2+1) ∨ S (p.1+1,p.2)
def Mix (S : Cell → Prop) (p : Cell) : Prop :=
  Touch S p ∧ Touch (fun x => ¬ S x) p
def East (S : Cell → Prop) (p : Cell) : Prop :=
  ¬ (S (p.1,p.2+1) ↔ S (p.1+1,p.2+1))
def South (S : Cell → Prop) (p : Cell) : Prop :=
  ¬ (S (p.1+1,p.2+1) ↔ S (p.1+1,p.2))
def Cut (S : Cell → Prop) (p q : Cell) : Prop :=
  (q = (p.1,p.2+1) ∧ East S p) ∨ (q = (p.1+1,p.2) ∧ South S p) ∨
  (p = (q.1,q.2+1) ∧ East S q) ∨ (p = (q.1+1,q.2) ∧ South S q)
def Arc (m : Cell → Cell) (S : Cell → Prop) (p q : Cell) : Prop :=
  Cut S p q ∧ (B p ↔ m p = q)
def Front (S : Cell → Prop) (w : Cell → ℤ) (t : ℕ) : Prop :=
  ∀ p q, adjacent p q → S p → ¬ S q → (t : ℤ) < w p ∧ w q ≤ (t : ℤ)

/-- The component of a face inside a prescribed set, by closure under unit steps. -/
def Flood (A : Cell → Prop) (a p : Cell) : Prop :=
  A a ∧ ∀ P : Cell → Prop, P a →
    (∀ x y, P x → adjacent x y → A y → P y) → P p

theorem floodSelf {A : Cell → Prop} {a : Cell} (ha : A a) : Flood A a a :=
  ⟨ha, fun _ base _ => base⟩

theorem floodMem {A : Cell → Prop} {a p : Cell} (hp : Flood A a p) : A p :=
  hp.2 A hp.1 (fun _ _ _ _ h => h)

theorem floodStep {A : Cell → Prop} {a p q : Cell} (hp : Flood A a p)
    (adj : adjacent p q) (hq : A q) : Flood A a q :=
  ⟨hp.1, fun P base step => step p q (hp.2 P base step) adj hq⟩

theorem floodMono {A A' : Cell → Prop} {a p : Cell}
    (sub : ∀ x, A x → A' x) (hp : Flood A a p) : Flood A' a p :=
  hp.2 (Flood A' a) (floodSelf (sub _ hp.1))
    (fun _ _ h e g => floodStep h e (sub _ g))

theorem floodConst {A g : Cell → Prop} {a p : Cell} (hp : Flood A a p)
    (step : ∀ x y, Flood A a x → Flood A a y → adjacent x y → (g x ↔ g y)) :
    g a ↔ g p := by
  have go := hp.2 (fun x => Flood A a x ∧ (g a ↔ g x))
    ⟨floodSelf hp.1,Iff.rfl⟩ (by
      rintro x y ⟨hx,h⟩ e hy
      have f := floodStep hx e hy
      exact ⟨f,h.trans (step x y hx f e)⟩)
  exact go.2

theorem adjRev {p q : Cell} (h : adjacent p q) : adjacent q p := by
  unfold adjacent at *
  omega

theorem stepCol (r c : ℕ) : adjacent (r,c) (r,c+1) := Or.inl ⟨rfl,Or.inl rfl⟩
theorem stepRow (r c : ℕ) : adjacent (r,c) (r+1,c) := Or.inr ⟨rfl,Or.inl rfl⟩

def High (n : ℕ) (w : Cell → ℤ) (t : ℕ) :=
  Flood (fun p => (t : ℤ) < w p) (n/2,n/2)

def Outside (n : ℕ) (w : Cell → ℤ) (t : ℕ) :=
  Flood (fun p => ¬ High n w t p) (0,0)

def Filled (n : ℕ) (w : Cell → ℤ) (t : ℕ) (p : Cell) :=
  ¬ Outside n w t p

theorem highIn {n t : ℕ} {w : Cell → ℤ} {p : Cell}
    (h : High n w t p) : Filled n w t p :=
  fun h' => floodMem h' h

theorem fillMono {n i j : ℕ} {w : Cell → ℤ} (hij : i < j) (p : Cell) :
    Filled n w j p → Filled n w i p := by
  intro hj ho
  apply hj
  apply floodMono _ ho
  intro x hx hh
  exact hx (floodMono (fun y (h : (j : ℤ) < w y) => show (i : ℤ) < w y by omega) hh)

/-- All rim faces are in the component of the origin. -/
theorem fillRim {n : ℕ} {w : Cell → ℤ} (rim : ∀ p, Rim n p → w p = 0)
    (t : ℕ) (p : Cell) (hr : Rim n p) : ¬ Filled n w t p := by
  have avoid (q : Cell) (hq : Rim n q) : ¬ High n w t q := by
    intro h
    have v : (t : ℤ) < w q := floodMem h
    rw [rim q hq] at v
    omega
  have zero : Outside n w t (0,0) := floodSelf (avoid _ (Or.inl rfl))
  have row (r : ℕ) (start : Outside n w t (r,0))
      (ok : ∀ c, Rim n (r,c)) (c : ℕ) : Outside n w t (r,c) := by
    induction c with
    | zero => exact start
    | succ c ih => exact floodStep ih (stepCol r c) (avoid _ (ok _))
  have col (c : ℕ) (start : Outside n w t (0,c))
      (ok : ∀ r, Rim n (r,c)) (r : ℕ) : Outside n w t (r,c) := by
    induction r with
    | zero => exact start
    | succ r ih => exact floodStep ih (stepRow r c) (avoid _ (ok _))
  have top := row 0 zero (fun _ => Or.inl rfl)
  have left := col 0 zero (fun _ => Or.inr (Or.inl rfl))
  apply not_not.mpr
  rcases p with ⟨r,c⟩
  change r = 0 ∨ c = 0 ∨ n ≤ r ∨ n ≤ c at hr
  rcases hr with rfl|rfl|h|h
  · exact top c
  · exact left r
  · exact row r (left r) (fun _ => Or.inr (Or.inr (Or.inl h))) c
  · exact col c (top c) (fun _ => Or.inr (Or.inr (Or.inr h))) r

theorem fillEdge {n t : ℕ} {w : Cell → ℤ} {p q : Cell}
    (adj : adjacent p q) (hp : Filled n w t p) (hq : ¬ Filled n w t q) :
    High n w t p ∧ Outside n w t q := by
  have ho : Outside n w t q := not_not.mp hq
  refine ⟨?_,ho⟩
  by_contra h
  exact hp (floodStep ho (adjRev adj) h)

theorem fillFront (n : ℕ) (w : Cell → ℤ) (t : ℕ) : Front (Filled n w t) w t := by
  intro p q adj hp hq
  obtain ⟨hi,ho⟩ := fillEdge adj hp hq
  exact ⟨floodMem hi,le_of_not_gt fun h => floodMem ho (floodStep hi adj h)⟩

/-- Every separating edge sees the same two connected components. Hence a
potential constant along uncut edges has the same jump across each cut edge. -/
theorem fillConn (n : ℕ) (w : Cell → ℤ) (t : ℕ) (v : Cell → Prop)
    (hv : ∀ p q, adjacent p q → (Filled n w t p ↔ Filled n w t q) → (v p ↔ v q)) :
    ∃ b : Prop, ∀ p q, adjacent p q → Filled n w t p → ¬ Filled n w t q →
      ((v p ↔ v q) ↔ b) := by
  refine ⟨v (n/2,n/2) ↔ v (0,0),?_⟩
  intro p q adj hp hq
  obtain ⟨hi,ho⟩ := fillEdge adj hp hq
  have a : v (n/2,n/2) ↔ v p := floodConst hi (fun x y hx hy e =>
    hv x y e ⟨fun _ => highIn hy,fun _ => highIn hx⟩)
  have b : v (0,0) ↔ v q := floodConst ho (fun x y hx hy e =>
    hv x y e ⟨fun h => (h hx).elim,fun h => (h hy).elim⟩)
  exact iff_congr a.symm b.symm

/-- The unit slope precludes a sign change on the central segment.
Choose the sign at its midpoint and propagate reachability in both directions. -/
theorem central {n L : ℕ} {m : Cell → Cell} {u : Cell → ℤ} (hn : 1000 ≤ n)
    (sl : Slope n m u)
    (core : ∀ j : ℕ, n/2 - n/32 ≤ j → j ≤ n/2 + n/32 → (L : ℤ) < |u (n/2,j)|) :
    ∃ w : Cell → ℤ, (w = u ∨ w = fun p => -u p) ∧
      ∀ i ≤ L, ∀ j : ℕ, n/2 - n/32 ≤ j → j ≤ n/2 + n/32 → Filled n w i (n/2,j) := by
  obtain ⟨w, hw, mid⟩ : ∃ w : Cell → ℤ, (w = u ∨ w = fun p => -u p) ∧
      (L : ℤ) < w (n/2,n/2) := by
    rcases lt_abs.mp (core (n/2) (by omega) (by omega)) with h|h
    · exact ⟨u, Or.inl rfl, h⟩
    · exact ⟨fun p => -u p, Or.inr rfl, by dsimp; omega⟩
  refine ⟨w, hw, ?_⟩
  intro i hi j hj hj'
  have same (k : ℕ) (hk : n/2 - n/32 ≤ k) (hk' : k ≤ n/2 + n/32) :
      High n w i (n/2,n/2 - n/32) ↔ High n w i (n/2,k) := by
    induction k, hk using Nat.le_induction with
    | base => exact Iff.rfl
    | succ k hk ih =>
      have bound := (sl (n/2-1) (by omega) k (by omega)).2.1
      rw [show n/2-1+1 = n/2 by omega] at bound
      have delta : -(1 : ℤ) ≤ w (n/2,k+1) - w (n/2,k) ∧
          w (n/2,k+1) - w (n/2,k) ≤ 1 := by
        have h := abs_le.mp bound
        rcases hw with rfl|rfl
        · exact h
        · dsimp; omega
      have large (c : ℕ) (hc : n/2 - n/32 ≤ c) (hc' : c ≤ n/2 + n/32) :
          (L : ℤ) < w (n/2,c) ∨ (L : ℤ) < -w (n/2,c) := by
        have h := lt_abs.mp (core c hc hc')
        rcases hw with rfl|rfl
        · exact h
        · dsimp; omega
      apply (ih (by omega)).trans
      constructor
      · intro hp
        have h : (i : ℤ) < w (n/2,k) := floodMem hp
        have h' := large (k+1) (by omega) hk'
        exact floodStep hp (stepCol _ _) (show (i : ℤ) < w (n/2,k+1) by omega)
      · intro hp
        have h : (i : ℤ) < w (n/2,k+1) := floodMem hp
        have h' := large k hk (by omega)
        exact floodStep hp (adjRev (stepCol _ _)) (show (i : ℤ) < w (n/2,k) by omega)
  apply highIn
  apply (same j hj hj').mp
  apply (same (n/2) (by omega) (by omega)).mpr
  exact floodSelf (show (i : ℤ) < w (n/2,n/2) by omega)

theorem ctAdj {S : Cell → Prop} {p q : Cell} (h : Cut S p q) : adjacent p q := by
  rcases h with ⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩ <;> unfold adjacent <;> simp

theorem ctFlip {S : Cell → Prop} {p q : Cell} (h : Cut S p q) : Cut S q p := by
  unfold Cut at *
  tauto

theorem ctMix {S : Cell → Prop} {p q : Cell} (h : Cut S p q) : Mix S p := by
  rcases h with ⟨rfl,e⟩|⟨rfl,e⟩|⟨rfl,e⟩|⟨rfl,e⟩ <;>
    simp only [Mix, Touch, East, South] at * <;> tauto

theorem ctColor {p q : Cell} (h : adjacent p q) : B q ↔ ¬ B p := by
  unfold adjacent at h
  unfold B
  omega

theorem arcDir {m : Cell → Cell} {n : ℕ} (pm : packing n m) {S : Cell → Prop}
    {p q : Cell} (hp : onBoard n p) (a : Arc m S p q) : D m p q := by
  have e := ctAdj a.1
  refine ⟨e,a.2.mp,?_⟩
  intro h
  have he := a.2.mp (not_not.mp (fun hn => h ((ctColor e).mpr hn)))
  rw [← he]
  exact (pm p hp).2.1

theorem touchBoard {S : Cell → Prop} {n : ℕ} (rim : ∀ p, Rim n p → ¬ S p)
    {p : Cell} (hp : Touch S p) : onBoard n p := by
  have f (v : Cell) (hv : S v) : ¬ Rim n v := fun hr => rim v hr hv
  rcases hp with h|h|h|h <;> have hc := f _ h <;>
    unfold onBoard <;> unfold Rim at hc <;> omega

theorem innerTouch {S : Cell → Prop} {n : ℕ} (rim : ∀ p, Rim n p → ¬ S p)
    {p : Cell} (hp : Touch S p) (hc : ¬ Mix S p) :
    (0 < p.1 ∧ p.1+1 < n ∧ 0 < p.2 ∧ p.2+1 < n) ∧
      ∀ q, adjacent q p → Touch S q := by
  have allF : S p ∧ S (p.1,p.2+1) ∧ S (p.1+1,p.2+1) ∧ S (p.1+1,p.2) := by
    have h : ¬ Touch (fun x => ¬ S x) p := fun h => hc ⟨hp,h⟩
    simp only [Touch] at h
    tauto
  have a : ¬ Rim n p := fun r => rim p r allF.1
  have b : ¬ Rim n (p.1+1,p.2+1) := fun r => rim _ r allF.2.2.1
  constructor
  · unfold Rim at a b
    omega
  · rintro ⟨i,j⟩ e
    rcases e with ⟨h,h'|h'⟩|⟨h,h'|h'⟩
    · exact Or.inr (Or.inl (by simpa only [show i = p.1 from h,show j+1 = p.2 from h'] using allF.1))
    · exact Or.inl (by simpa only [show i = p.1 from h,show j = p.2+1 from h'.symm] using allF.2.1)
    · exact Or.inr (Or.inr (Or.inr (by simpa only [show j = p.2 from h,show i+1 = p.1 from h'] using allF.1)))
    · exact Or.inl (by simpa only [show j = p.2 from h,show i = p.1+1 from h'.symm] using allF.2.2.2)

theorem touchMono {S T : Cell → Prop} (sub : ∀ p, S p → T p) {p : Cell}
    (h : Touch S p) : Touch T p :=
  h.imp (sub _) (fun h => h.imp (sub _) (fun h => h.imp (sub _) (sub _)))

theorem touchColumns {S : Cell → Prop} {n : ℕ} (hn : 1000 ≤ n)
    (line : ∀ j : ℕ, n/2 - n/32 ≤ j → j ≤ n/2 + n/32 → S (n/2,j))
    (I : Finset Cell) (mem : ∀ p, Touch S p → p ∈ I) :
    n ≤ 16 * (I.image Prod.snd).card := by
  have sub : Finset.Icc (n/2 - n/32 - 1) (n/2 + n/32) ⊆ I.image Prod.snd := by
    intro j hj
    obtain ⟨l,r⟩ := Finset.mem_Icc.mp hj
    refine Finset.mem_image.mpr ⟨(n/2,j),mem _ ?_,rfl⟩
    by_cases h : n/2 - n/32 ≤ j
    · exact Or.inl (line _ h r)
    · exact Or.inr (Or.inl (line (j+1) (by omega) (by omega)))
  have size := Finset.card_le_card sub
  rw [Nat.card_Icc] at size
  omega

theorem mixSome {n : ℕ} {S : Cell → Prop} (rim : ∀ p, Rim n p → ¬ S p)
    (mid : S (n/2,n/2)) : ∃ p, Mix S p := by
  have hit : ∃ r, S (r,n/2) := ⟨n/2,mid⟩
  have first := Nat.find_spec hit
  have pos : 0 < Nat.find hit := by
    by_contra! h
    exact rim _ (Or.inl (show Nat.find hit = 0 by omega)) first
  refine ⟨(Nat.find hit - 1,n/2), Or.inr (Or.inr (Or.inr ?_)), Or.inl ?_⟩
  · simpa only [Nat.sub_add_cancel pos] using first
  · exact Nat.find_min hit (by omega)

/-- Two adjacent face labels that straddle an integer threshold determine
that threshold uniquely, because they differ by at most one. -/
theorem frontSplit {S T : Cell → Prop} {i j : ℕ} {u w : Cell → ℤ}
    (fi : Front S w i) (fj : Front T w j) (h : i < j)
    (sg : w = u ∨ w = fun p => -u p)
    {p q : Cell} (e : adjacent p q) (step : |u p - u q| ≤ 1)
    (a : ¬ (S p ↔ S q)) (b : ¬ (T p ↔ T q)) : False := by
  have split {V : Cell → Prop} {k : ℕ} (fr : Front V w k) (d : ¬ (V p ↔ V q)) :
      ((k : ℤ) < w p ∧ w q ≤ (k : ℤ)) ∨ ((k : ℤ) < w q ∧ w p ≤ (k : ℤ)) := by
    by_cases hp : V p
    · exact .inl (fr p q e hp (fun hq => d (iff_of_true hp hq)))
    · exact .inr (fr q p (adjRev e) (by by_contra hq; exact d (iff_of_false hp hq)) hp)
  have ha := split fi a
  have hb := split fj b
  have c := abs_le.mp step
  rcases sg with rfl|rfl
  · omega
  · dsimp only at ha hb
    omega

theorem separate {S T : Cell → Prop} {i j n : ℕ} {u w : Cell → ℤ} {m : Cell → Cell}
    (sl : Slope n m u) (fi : Front S w i) (fj : Front T w j) (h : i < j)
    (sg : w = u ∨ w = fun p => -u p) (rim : ∀ p, Rim n p → ¬ S p)
    {p q : Cell} (a : Cut S p q) (b : Cut T p q) : False := by
  have east (V : Cell → Prop) (r c : ℕ) (d : Cut V (r,c) (r,c+1)) : East V (r,c) := by
    simpa [Cut, show c ≠ c+1+1 by omega] using d
  have south (V : Cell → Prop) (r c : ℕ) (d : Cut V (r,c) (r+1,c)) : South V (r,c) := by
    simpa [Cut, show r ≠ r+1+1 by omega] using d
  have hor (r c : ℕ) (a' : Cut S (r,c) (r,c+1)) (b' : Cut T (r,c) (r,c+1)) : False := by
    have bd := touchBoard rim (ctMix a').1
    exact frontSplit fi fj h sg (stepRow r (c+1)) (sl r bd.1 c bd.2).1.1
      (east _ _ _ a') (east _ _ _ b')
  have ver (r c : ℕ) (a' : Cut S (r,c) (r+1,c)) (b' : Cut T (r,c) (r+1,c)) : False := by
    have bd := touchBoard rim (ctMix a').1
    exact frontSplit fi fj h sg (adjRev (stepCol (r+1) c)) (sl r bd.1 c bd.2).2.1
      (south _ _ _ a') (south _ _ _ b')
  have adj := ctAdj a
  rcases p with ⟨r,c⟩
  rcases q with ⟨x,y⟩
  change (r = x ∧ (c+1 = y ∨ y+1 = c)) ∨ (c = y ∧ (r+1 = x ∨ x+1 = r)) at adj
  rcases adj with ⟨rfl,rfl|rfl⟩|⟨rfl,rfl|rfl⟩
  · exact hor _ _ a b
  · exact hor _ _ (ctFlip a) (ctFlip b)
  · exact ver _ _ a b
  · exact ver _ _ (ctFlip a) (ctFlip b)

noncomputable def boardSet (n : ℕ) (P : Cell → Prop) :=
  (Finset.range n ×ˢ Finset.range n).filter P

theorem boardSet_iff {n : ℕ} {P : Cell → Prop} (h : ∀ p, P p → onBoard n p)
    (p : Cell) : p ∈ boardSet n P ↔ P p := by
  simp only [boardSet, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  exact ⟨And.right, fun hp => ⟨h p hp,hp⟩⟩

private theorem degEnds {n : ℕ} {S : Cell → Prop}
    (rim : ∀ p, Rim n p → ¬ S p) {p q : Cell} (h : Cut S p q) :
    onBoard n p ∧ onBoard n q ∧ adjacent p q := by
  exact ⟨touchBoard rim (ctMix h).1,touchBoard rim (ctMix (ctFlip h)).1,ctAdj h⟩

private theorem degReverse {n : ℕ} {m : Cell → Cell} {p q : Cell}
    (pm : packing n m) (hp : onBoard n p) (hq : onBoard n q) (adj : adjacent p q) :
    (B q ↔ m q = p) ↔ ¬ (B p ↔ m p = q) := by
  have parity : B q ↔ ¬ B p := by unfold B; unfold adjacent at adj; omega
  have back : m q = p ↔ m p = q := by
    constructor
    · intro he
      rw [← he]
      exact (pm q hq).2.1
    · intro he
      rw [← he]
      exact (pm p hp).2.1
  rw [parity,back]
  tauto

/-- Read the four incident faces clockwise. For a fixed vertex the same type
of change, inside to outside or outside to inside, always uses its mate. -/
private theorem degTransition {n t : ℕ} {m : Cell → Cell} {u w : Cell → ℤ}
    {S : Cell → Prop} (pm : packing n m) (sg : w = u ∨ w = fun p => -u p)
    (rim : ∀ p, Rim n p → ¬ S p) (fr : Front S w t)
    {p q a b : Cell} (cut : Cut S p q) (adj : adjacent a b)
    (ok : Ok m p q (u a) (u b)) (chg : ¬ (S a ↔ S b)) :
    (m p = q ↔ (S a ↔ ((w = u) ↔ B p))) := by
  obtain ⟨hp,hq,had⟩ := degEnds rim cut
  have rev := degReverse pm hp hq had
  have h₁ : S a → w b < w a := by
    intro ha
    have h := fr a b adj ha (fun hb => chg (iff_of_true ha hb))
    omega
  have h₂ : ¬ S a → w a < w b := by
    intro ha
    have hb : S b := by by_contra h; exact chg (iff_of_false ha h)
    have h := fr b a (by unfold adjacent at *; omega) hb ha
    omega
  have key : (S a ↔ w = u) ↔ (B p ↔ m p = q) := by
    by_cases hw : w = u
    · rw [hw] at h₁ h₂
      by_cases ha : S a
      · exact iff_of_true (iff_of_true ha hw) (ok.2.1 (h₁ ha))
      · exact iff_of_false (fun h => ha (h.mpr hw)) (rev.mp (ok.2.2 (h₂ ha)))
    · have hw' := sg.resolve_left hw
      rw [hw'] at h₁ h₂
      by_cases ha : S a
      · exact iff_of_false (fun h => hw (h.mp ha)) (rev.mp (ok.2.2 (neg_lt_neg_iff.mp (h₁ ha))))
      · exact iff_of_true (iff_of_false ha hw) (ok.2.1 (neg_lt_neg_iff.mp (h₂ ha)))
  clear * - key
  tauto

/-- A mixed ring of four bits has two changes or four. In the four-change
case opposite edges would both have to use the single prescribed mate. -/
private theorem degSquare {α : Type} {a b c d σ : Prop} {N E F W M : α} {C : α → Prop}
    (mix : (a ∨ b ∨ c ∨ d) ∧ (¬ a ∨ ¬ b ∨ ¬ c ∨ ¬ d))
    (ns : N ≠ F) (ew : E ≠ W)
    (edges : ∀ q, C q ↔ (q = N ∧ ¬ (a ↔ b)) ∨ (q = E ∧ ¬ (b ↔ c)) ∨
      (q = F ∧ ¬ (c ↔ d)) ∨ (q = W ∧ ¬ (d ↔ a)))
    (hN : ¬ (a ↔ b) → (M = N ↔ (a ↔ σ)))
    (hE : ¬ (b ↔ c) → (M = E ↔ (b ↔ σ)))
    (hF : ¬ (c ↔ d) → (M = F ↔ (c ↔ σ)))
    (hW : ¬ (d ↔ a) → (M = W ↔ (d ↔ σ))) :
    C M ∧ ∃! q, C q ∧ M ≠ q := by
  have cm : C M := by
    rw [edges]
    by_cases ha : a <;> by_cases hb : b <;> by_cases hc : c <;> by_cases hd : d <;> grind only
  have ex : (C N ∧ M ≠ N) ∨ (C E ∧ M ≠ E) ∨ (C F ∧ M ≠ F) ∨ (C W ∧ M ≠ W) := by
    simp only [edges]
    grind only
  obtain ⟨q,hq⟩ : ∃ q, C q ∧ M ≠ q := by
    rcases ex with h|h|h|h
    · exact ⟨N,h⟩
    · exact ⟨E,h⟩
    · exact ⟨F,h⟩
    · exact ⟨W,h⟩
  refine ⟨cm,q,hq,?_⟩
  intro z hz
  rw [edges] at hq hz
  grind only

private theorem degSwap {m : Cell → Cell} {p q : Cell} {a b : ℤ}
    (h : Ok m p q a b) : Ok m q p b a := by
  exact ⟨by rw [abs_sub_comm]; exact h.1,h.2.2,h.2.1⟩

private theorem degNorth {n : ℕ} {S : Cell → Prop} (rim : ∀ p, Rim n p → ¬ S p)
    (i j : ℕ) (q : Cell) :
    (((i,j) : Cell) = (q.1+1,q.2) ∧ South S q) ↔
      (q = (i-1,j) ∧ ¬ (S (i,j) ↔ S (i,j+1))) := by
  rcases q with ⟨k,l⟩
  cases i with
  | zero => simp [rim (0,j) (.inl rfl),rim (0,j+1) (.inl rfl)]
  | succ i =>
    simp only [South, Prod.mk.injEq, Nat.succ.injEq, Nat.succ_sub_one, Nat.add_one]
    constructor
    · rintro ⟨⟨rfl,rfl⟩,h⟩
      exact ⟨⟨rfl,rfl⟩,fun g => h g.symm⟩
    · rintro ⟨⟨rfl,rfl⟩,h⟩
      exact ⟨⟨rfl,rfl⟩,fun g => h g.symm⟩

private theorem degWest {n : ℕ} {S : Cell → Prop} (rim : ∀ p, Rim n p → ¬ S p)
    (i j : ℕ) (q : Cell) :
    (((i,j) : Cell) = (q.1,q.2+1) ∧ East S q) ↔
      (q = (i,j-1) ∧ ¬ (S (i+1,j) ↔ S (i,j))) := by
  rcases q with ⟨k,l⟩
  cases j with
  | zero => simp [rim (i,0) (.inr (.inl rfl)),rim (i+1,0) (.inr (.inl rfl))]
  | succ j =>
    simp only [East, Prod.mk.injEq, Nat.succ.injEq, Nat.succ_sub_one, Nat.add_one]
    constructor
    · rintro ⟨⟨rfl,rfl⟩,h⟩
      exact ⟨⟨rfl,rfl⟩,fun g => h g.symm⟩
    · rintro ⟨⟨rfl,rfl⟩,h⟩
      exact ⟨⟨rfl,rfl⟩,fun g => h g.symm⟩

private theorem degArcPair {n : ℕ} {m : Cell → Cell} {S : Cell → Prop} {p : Cell}
    (pm : packing n m) (rim : ∀ p, Rim n p → ¬ S p)
    (hc : Cut S p (m p)) (other : ∃! q, Cut S p q ∧ m p ≠ q) :
    (∃! q, Arc m S p q) ∧ (∃! q, Arc m S q p) ∧ Cut S p (m p) := by
  have rev (q : Cell) : Arc m S q p ↔ (Cut S p q ∧ ¬ (B p ↔ m p = q)) := by
    have sym : Cut S q p ↔ Cut S p q := by unfold Cut; tauto
    unfold Arc
    rw [sym]
    by_cases h : Cut S p q
    · obtain ⟨hp,hq,had⟩ := degEnds rim h
      rw [degReverse pm hp hq had]
    · simp [h]
  have only : ∃! q, Cut S p q ∧ m p = q := by
    refine ⟨m p,⟨hc,rfl⟩,fun q h => h.2.symm⟩
  refine ⟨?_,?_,hc⟩
  · by_cases h : B p
    · simpa only [Arc,h,true_iff] using only
    · simpa only [Arc,h,false_iff,ne_eq] using other
  · by_cases h : B p
    · simpa only [rev,h,true_iff,ne_eq] using other
    · simpa only [rev,h,false_iff,not_not] using only

theorem localDegree {n : ℕ} {m : Cell → Cell} {u w : Cell → ℤ} {t : ℕ} {S : Cell → Prop}
    (pm : packing n m) (sl : Slope n m u) (sg : w = u ∨ w = fun p => -u p)
    (rim : ∀ p, Rim n p → ¬ S p) (fr : Front S w t) (p : Cell) (hp : Mix S p) :
    (∃! q, Arc m S p q) ∧ (∃! q, Arc m S q p) ∧ Cut S p (m p) := by
  rcases p with ⟨i,j⟩
  have bound (a : Cell) (ha : S a) : a.1 < n ∧ a.2 < n :=
    ⟨lt_of_not_ge fun g => rim a (.inr (.inr (.inl g))) ha,
     lt_of_not_ge fun g => rim a (.inr (.inr (.inr g))) ha⟩
  obtain ⟨hi,hj⟩ : i < n ∧ j < n := by
    rcases hp.1 with h|h|h|h <;> have := bound _ h <;> omega
  have edges (q : Cell) : Cut S (i,j) q ↔
      (q = (i-1,j) ∧ ¬ (S (i,j) ↔ S (i,j+1))) ∨
      (q = (i,j+1) ∧ ¬ (S (i,j+1) ↔ S (i+1,j+1))) ∨
      (q = (i+1,j) ∧ ¬ (S (i+1,j+1) ↔ S (i+1,j))) ∨
      (q = (i,j-1) ∧ ¬ (S (i+1,j) ↔ S (i,j))) := by
    unfold Cut
    rw [degNorth rim i j q,degWest rim i j q]
    constructor
    · rintro (h|h|h|h)
      · exact .inr (.inl h)
      · exact .inr (.inr (.inl h))
      · exact .inr (.inr (.inr h))
      · exact .inl h
    · rintro (h|h|h|h)
      · exact .inr (.inr (.inr h))
      · exact .inl h
      · exact .inr (.inl h)
      · exact .inr (.inr (.inl h))
  suffices main : Cut S (i,j) (m (i,j)) ∧ ∃! q, Cut S (i,j) q ∧ m (i,j) ≠ q from
    degArcPair pm rim main.1 main.2
  refine degSquare (σ := (w = u ↔ B (i,j))) hp ?_ ?_ edges ?_ ?_ ?_ ?_
  · intro h
    have := congrArg Prod.fst h
    omega
  · intro h
    have := congrArg Prod.snd h
    omega
  · intro h
    have cut : Cut S (i,j) (i-1,j) := (edges _).mpr (.inl ⟨rfl,h⟩)
    refine degTransition pm sg rim fr cut ?_ ?_ h
    · unfold adjacent
      omega
    · cases i with
      | zero => exact (h (iff_of_false (rim _ (.inl rfl)) (rim _ (.inl rfl)))).elim
      | succ i => exact degSwap (sl i (by omega) j hj).2
  · intro h
    have cut : Cut S (i,j) (i,j+1) := (edges _).mpr (.inr (.inl ⟨rfl,h⟩))
    exact degTransition pm sg rim fr cut (by unfold adjacent; omega) (sl i hi j hj).1 h
  · intro h
    have cut : Cut S (i,j) (i+1,j) := (edges _).mpr (.inr (.inr (.inl ⟨rfl,h⟩)))
    exact degTransition pm sg rim fr cut (by unfold adjacent; omega) (sl i hi j hj).2 h
  · intro h
    have cut : Cut S (i,j) (i,j-1) := (edges _).mpr (.inr (.inr (.inr ⟨rfl,h⟩)))
    refine degTransition pm sg rim fr cut ?_ ?_ h
    · unfold adjacent
      omega
    · cases j with
      | zero =>
        exact (h (iff_of_false (rim _ (.inr (.inl rfl))) (rim _ (.inr (.inl rfl))))).elim
      | succ j => exact degSwap (sl i hi j (by omega)).1
/-- The parity changes across a pair of faces exactly when the cut is marked. -/
private def parityLink (S g v : Cell → Prop) (r p q : Cell) : Prop :=
  (v p ↔ v q) ↔ (g r → (S p ↔ S q))

private theorem parityTurn {S g v : Cell → Prop} {r a b c : Cell}
    (ab : parityLink S g v r a b) (ac : parityLink S g v r a c) :
    parityLink S g v r b c := by
  unfold parityLink at *
  by_cases h : g r <;> simp only [h, true_implies, false_implies, iff_true] at * <;> tauto

private theorem parityShift {S g v : Cell → Prop} {r p q : Cell}
    (e : parityLink S g v p p q) (move : ¬ (S p ↔ S q) → (g p ↔ g r)) :
    parityLink S g v r p q := by
  unfold parityLink at *
  by_cases h : S p ↔ S q
  · exact ⟨fun _ _ => h,fun _ => e.mpr (fun _ => h)⟩
  · rw [move h] at e
    exact e

private theorem parityStep (a b : Prop) : (a ↔ (a ↔ b)) ↔ b := by
  tauto

/-- Integrate marked cut edges along the first column and then each row.
Two turns across a unit square propagate the vertical law to the next column. -/
theorem boundaryConst {S : Cell → Prop} {g : Cell → Prop}
    (same : ∀ p q, Cut S p q → (g p ↔ g q))
    (conn : ∀ v : Cell → Prop, (∀ p q, adjacent p q → (S p ↔ S q) → (v p ↔ v q)) →
      ∃ b : Prop, ∀ p q, adjacent p q → S p → ¬ S q → ((v p ↔ v q) ↔ b)) :
    ∀ p q, Mix S p → Mix S q → (g p ↔ g q) := by
  let first := fun i : ℕ => Nat.rec (motive := fun _ => Prop) True
    (fun k a => a ↔ (g (k,0) → (S (k,0) ↔ S (k+1,0)))) i
  let v := fun p : Cell => Nat.rec (motive := fun _ => Prop) (first p.1)
    (fun j a => a ↔ (g (p.1,j) → (S (p.1,j) ↔ S (p.1,j+1)))) p.2
  have hor (i j : ℕ) : parityLink S g v (i,j) (i,j) (i,j+1) :=
    parityStep (v (i,j)) (g (i,j) → (S (i,j) ↔ S (i,j+1)))
  have bot (i j : ℕ) : parityLink S g v (i,j) (i+1,j) (i+1,j+1) := by
    apply parityShift (hor (i+1) j)
    intro h
    exact (same (i,j) (i+1,j) (.inr (.inl ⟨rfl,fun he => h he.symm⟩))).symm
  have ver (i j : ℕ) : parityLink S g v (i,j) (i,j) (i+1,j) := by
    induction j with
    | zero => exact parityStep (first i) (g (i,0) → (S (i,0) ↔ S (i+1,0)))
    | succ j ih =>
      have right := parityTurn (parityTurn ih (hor i j)) (bot i j)
      unfold parityLink at right ⊢
      by_cases h : S (i,j+1) ↔ S (i+1,j+1)
      · exact ⟨fun _ _ => h,fun _ => right.mpr (fun _ => h)⟩
      · rw [← same (i,j) (i,j+1) (.inl ⟨rfl,h⟩)]
        exact right
  obtain ⟨b,hb⟩ := conn v (by
    rintro ⟨i,j⟩ ⟨k,l⟩ ha hs
    change (i = k ∧ (j+1 = l ∨ l+1 = j)) ∨ (j = l ∧ (i+1 = k ∨ k+1 = i)) at ha
    rcases ha with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩
    · exact Iff.mpr (hor i j) (fun _ => hs)
    · exact (Iff.mpr (hor i l) (fun _ => hs.symm)).symm
    · exact Iff.mpr (ver i j) (fun _ => hs)
    · exact (Iff.mpr (ver k j) (fun _ => hs.symm)).symm)
  have cross (r p q : Cell) (ha : adjacent p q) (e : parityLink S g v r p q)
      (h : ¬ (S p ↔ S q)) : g r ↔ ¬ b := by
    have eq : (v p ↔ v q) ↔ b := by
      by_cases hp : S p
      · exact hb p q ha hp (fun hq => h ⟨fun _ => hq,fun _ => hp⟩)
      · have hq : S q := by tauto
        have rev : adjacent q p := by unfold adjacent at *; omega
        exact (iff_comm (a := v p) (b := v q)).trans (hb q p rev hq hp)
    unfold parityLink at e
    rw [eq] at e
    exact ⟨fun gr hb => h (e.mp hb gr),fun nb => Classical.byContradiction
      (fun ng => nb (e.mpr fun gr => (ng gr).elim))⟩
  have marked : ∀ p, Mix S p → (g p ↔ ¬ b) := by
    rintro ⟨i,j⟩ h
    by_cases ht : S (i,j) ↔ S (i,j+1)
    · by_cases hl : S (i,j) ↔ S (i+1,j)
      · by_cases hd : S (i+1,j) ↔ S (i+1,j+1)
        · unfold Mix Touch at h
          simp only [← hd, ← hl, ← ht, or_self] at h
          exact (h.2 h.1).elim
        · exact cross _ (i+1,j) (i+1,j+1) (.inl ⟨rfl,.inl rfl⟩) (bot i j) hd
      · exact cross _ (i,j) (i+1,j) (.inr ⟨rfl,.inl rfl⟩) (ver i j) hl
    · exact cross _ (i,j) (i,j+1) (.inl ⟨rfl,.inl rfl⟩) (hor i j) ht
  exact fun p q hp hq => (marked p hp).trans (marked q hq).symm

/-- Extend a simple directed chain until the next vertex is already used.
Unique predecessors force that first repeat to be the initial vertex, so
the chain support is constant along arcs and therefore exhausts C. -/
theorem traverseCycle {C : Finset Cell} {r : Cell → Cell → Prop}
    (ends : ∀ x y, r x y → x ∈ C ∧ y ∈ C)
    (out : ∀ x ∈ C, ∃! y, r x y)
    (inc : ∀ y ∈ C, ∃! x, r x y)
    (conn : ∀ g : Cell → Prop, (∀ p q, r p q → (g p ↔ g q)) →
      ∀ p ∈ C, ∀ q ∈ C, (g p ↔ g q))
    (x : Cell) (hx : x ∈ C) :
    ∃ t : List Cell, (x :: t).IsChain r ∧ (x :: t).Nodup ∧
      ∀ v, v ∈ x :: t ↔ v ∈ C := by
  suffices grow : ∀ (fuel : ℕ) (t : List Cell) (y : Cell),
      C.card ≤ (x :: t).length + fuel →
      (x :: t).IsChain r → (x :: t).Nodup →
      (∀ p ∈ x :: t, p ∈ C) → (x :: t).getLast? = some y →
      (∀ p ∈ x :: t, p ≠ y → ∀ q, r p q → q ∈ x :: t) →
      (∀ q ∈ t, ∀ p, r p q → p ∈ x :: t ∧ p ≠ y) →
      ∃ l : List Cell, (x :: l).IsChain r ∧ (x :: l).Nodup ∧
        ∀ v, v ∈ x :: l ↔ v ∈ C by
    exact grow C.card [] x (by omega) (.singleton x) (by simp) (by simpa using hx)
      rfl (by simp) (by simp)
  intro fuel
  induction fuel using Nat.strong_induction_on with
  | h fuel ih =>
    intro t y budget chain nd board last forwards backwards
    have hy := List.mem_of_getLast? last
    obtain ⟨z,hyz,_⟩ := out y (board y hy)
    by_cases hz : z ∈ x :: t
    · have returnEdge : r y x := by
        rcases List.mem_cons.mp hz with h|h
        · exact h ▸ hyz
        · exact ((backwards z h y hyz).2 rfl).elim
      have stable : ∀ p q, r p q → (p ∈ x :: t ↔ q ∈ x :: t) := by
        intro p q hpq
        constructor
        · intro hp
          by_cases h : p = y
          · subst p
            have eq := (out y (board y hy)).unique hpq returnEdge
            exact List.mem_cons.mpr (Or.inl eq)
          · exact forwards p hp h q hpq
        · intro hq
          rcases List.mem_cons.mp hq with h|h
          · subst q
            exact (inc x hx).unique hpq returnEdge ▸ hy
          · exact (backwards q h p hpq).1
      exact ⟨t,chain,nd,fun v => ⟨board v,fun hv =>
        (conn (fun p => p ∈ x :: t) stable x hx v hv).mp List.mem_cons_self⟩⟩
    have hcz := (ends y z hyz).2
    have nd' : ((x :: t) ++ [z]).Nodup := by
      rw [List.nodup_append_comm]
      exact List.nodup_cons.mpr ⟨hz,nd⟩
    have board' : ∀ v ∈ (x :: t) ++ [z], v ∈ C := by
      intro v hv
      rcases List.mem_append.mp hv with hv|hv
      · exact board v hv
      · exact List.mem_singleton.mp hv ▸ hcz
    have room : ((x :: t) ++ [z]).length ≤ C.card := by
      rw [← List.toFinset_card_of_nodup nd']
      exact Finset.card_le_card fun v hv => board' v (List.mem_toFinset.mp hv)
    rw [List.length_append, List.length_singleton] at room
    have chain' : ((x :: t) ++ [z]).IsChain r :=
      chain.append (.singleton z) (by simpa [last] using hyz)
    refine ih (fuel-1) (by omega) (t ++ [z]) z ?_ chain' nd' board' ?_ ?_ ?_
    · simp only [List.length_cons, List.length_append] at *
      omega
    · change ((x :: t) ++ [z]).getLast? = some z
      rw [List.getLast?_append]
      rfl
    · intro p hp hpz q hpq
      change p ∈ (x :: t) ++ [z] at hp
      have hpt := (List.mem_append.mp hp).resolve_right (fun h => hpz (List.mem_singleton.mp h))
      by_cases h : p = y
      · subst p
        have eq := (out y (board y hy)).unique hpq hyz
        exact List.mem_append_right (x :: t) (List.mem_singleton.mpr eq)
      · exact List.mem_append_left _ (forwards p hpt h q hpq)
    · intro q hq p hpq
      have hp : p ∈ x :: t := by
        rcases List.mem_append.mp hq with h|h
        · exact (backwards q h p hpq).1
        · have eq : q = z := List.mem_singleton.mp h
          subst q
          exact (inc z hcz).unique hpq hyz ▸ hy
      exact ⟨List.mem_append_left _ hp,fun h => hz (h ▸ hp)⟩

end OMA.P_mo_509392_R1_H2_R1_H1_R1_H1_R1_H2

open OMA.P_mo_509392_R1_H2_R1_H1_R1_H1_R1_H2

theorem OMA.solution : OMA.R_mo_509392_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro n hn m pm
  let L := (n+199)/200 + n/500
  intro black d L' ok u zero sl core
  change Slope n m u at sl
  obtain ⟨w,sg,line⟩ := central (L := L) hn sl core
  have wrim (p : Cell) (hr : Rim n p) : w p = 0 := by
    rcases sg with rfl|rfl
    · exact zero p hr
    · exact neg_eq_zero.mpr (zero p hr)
  let S := Filled n w
  let C := fun i => boardSet n (Mix (S i))
  let I := fun i => boardSet n (Touch (S i))
  have rim (i : ℕ) : ∀ p, Rim n p → ¬ S i p := fillRim wrim i
  have ib (i : ℕ) (p : Cell) : Touch (S i) p → onBoard n p := touchBoard (rim i)
  have im (i : ℕ) (p : Cell) : p ∈ I i ↔ Touch (S i) p := boardSet_iff (ib i) p
  have cm (i : ℕ) (p : Cell) : p ∈ C i ↔ Mix (S i) p :=
    boardSet_iff (P := Mix (S i)) (fun x hx => ib i x hx.1) p
  have deg (i : ℕ) := localDegree pm sl sg (rim i) (fillFront n w i)
  have ends (i : ℕ) (p q : Cell) (a : Arc m (S i) p q) : p ∈ C i ∧ q ∈ C i :=
    ⟨(cm i p).mpr (ctMix a.1),(cm i q).mpr (ctMix (ctFlip a.1))⟩
  have dir (i : ℕ) {p q : Cell} (a : Arc m (S i) p q) : D m p q :=
    arcDir pm (ib i p (ctMix a.1).1) a
  refine ⟨C,I,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i _ p hp
    exact (im i p).mpr ((cm i p).mp hp).1
  · intro i _ p hp
    exact ib i p ((im i p).mp hp)
  · intro i hi
    exact touchColumns hn (line i hi) (I i) (fun p => (im i p).mpr)
  · intro i _ p hp hc
    obtain ⟨a,b⟩ := innerTouch (rim i) ((im i p).mp hp) (fun h => hc ((cm i p).mpr h))
    exact ⟨a,fun q e => (im i q).mpr (b q e)⟩
  · intro i j hij _ p hp
    have sub : ∀ x, S j x → S i x := fillMono hij
    have high := (im j p).mp hp
    refine ⟨(im i p).mpr (touchMono sub high),?_⟩
    intro bad
    have lo := (cm i p).mp bad
    have hi : Mix (S j) p := ⟨high,touchMono (fun x => mt (sub x)) lo.2⟩
    exact separate sl (fillFront n w i) (fillFront n w j) hij sg (rim i)
      (deg i p lo).2.2 (deg j p hi).2.2
  · intro i hi
    obtain ⟨p,hp⟩ := mixSome (rim i) (line i hi (n/2) (by omega) (by omega))
    by_cases h : B p
    · exact ⟨p,(cm i p).mpr hp,h⟩
    obtain ⟨q,a,_⟩ := (deg i p hp).1
    exact ⟨q,(ends i p q a).2,(ctColor (ctAdj a.1)).mpr h⟩
  · intro i _ x hx
    have conn (g : Cell → Prop) (hg : ∀ p q, Arc m (S i) p q → (g p ↔ g q)) :
        ∀ p ∈ C i, ∀ q ∈ C i, (g p ↔ g q) := by
      have same (p q : Cell) (cut : Cut (S i) p q) : g p ↔ g q := by
        by_cases e : B p ↔ m p = q
        · exact hg p q ⟨cut,e⟩
        obtain ⟨bp,bq,adj⟩ := degEnds (rim i) cut
        exact (hg q p ⟨ctFlip cut,(degReverse pm bp bq adj).mpr e⟩).symm
      intro p hp q hq
      exact boundaryConst same (fillConn n w i) p q ((cm i p).mp hp) ((cm i q).mp hq)
    obtain ⟨t,ch,nd,mem⟩ := traverseCycle (ends i)
      (fun p hp => (deg i p ((cm i p).mp hp)).1)
      (fun p hp => (deg i p ((cm i p).mp hp)).2.1) conn x hx
    exact ⟨t,ch.imp (fun _ _ => dir i),nd,mem⟩
  · intro i _ p hp hb
    obtain ⟨q,a,_⟩ := (deg i p ((cm i p).mp hp)).1
    exact ⟨q,(ends i p q a).2,dir i a,fun h => (ctColor (ctAdj a.1)).mp h hb⟩
