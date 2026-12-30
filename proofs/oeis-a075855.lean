import OMAStatements.S_oeis_a075855
import Mathlib.Data.Fintype.Prod

/-!
Source: https://oeis.org/A075855
Credit: @wtho704. Ported from the complete proof linked by statement PR #21527
and task-desk DONE #96611, commit 801b5138f08c64ad402afd153dabeed62b140d50.
Source: https://github.com/wtho704/open-math-agents/blob/801b5138f08c64ad402afd153dabeed62b140d50/proofs/oeis-a075855.lean
Port and current-checker validation: @rodolfoquint.
This version specializes the antidiagonal argument and the zigzag construction to squares.
-/

open OMA.S_oeis_a075855

-- Give each selected square two slots, one per direction along the path.
-- On an even board the single slot left in each row pair belongs to
-- the edge across the antidiagonal. Distinct edges must use distinct slots.
abbrev Slot (n : ℕ) := Fin (n/2) × Fin (n-1)
def marked (n : ℕ) (x : Square) :=
  (x.1%2=1 ∧ (n%2=1 ∨ x.1+x.2<n)) ∨ (n%2=0 ∧ x.1%2=0 ∧ n≤x.1+x.2)
def atMark {n} (z : Slot n) (d : ℕ) (x : Square) :=
  Black n n x ∧ marked n x ∧ x.1/2=z.1.val ∧ x.2=z.2.val+d ∧ d≤1
def gap {n} (z : Slot n) := n%2=0 ∧ 2*z.1.val+z.2.val+2=n
def useSlot {n} (z : Slot n) (x y : Square) :=
  atMark z 1 x ∨ atMark z 0 y ∨ gap z ∧
    let a := (2*z.1.val,z.2.val)
    let b := (2*z.1.val+1,z.2.val+1)
    ((x=a ∧ y=b) ∨ (x=b ∧ y=a))

theorem alloc {n x y} (hx : Black n n x) (hy : Black n n y) (h : Adjacent x y) :
    ∃ z : Slot n, useSlot z x y := by
  have slots {u : Square} (hu : Black n n u) (s : marked n u) (d : ℕ) (l : d≤1) :
      ∃ z : Slot n, atMark z d u := by
    unfold marked at s
    unfold Black at hu
    exact ⟨(⟨u.1/2,by omega⟩,⟨u.2-d,by omega⟩),hu,s,rfl,by dsimp; omega,l⟩
  by_cases a : marked n x
  · obtain ⟨z,p⟩ := slots hx a 1 le_rfl
    exact ⟨z,.inl p⟩
  by_cases b : marked n y
  · obtain ⟨z,p⟩ := slots hy b 0 (by decide)
    exact ⟨z,.inr (.inl p)⟩
  unfold marked at a b
  unfold Black at hx hy
  simp only [Adjacent,Step] at h
  by_cases e : x.1%2=0
  · refine ⟨(⟨x.1/2,by omega⟩,⟨x.2,by omega⟩),.inr (.inr ⟨?_,.inl ⟨?_,?_⟩⟩)⟩
    · unfold gap; dsimp; omega
    all_goals apply Prod.ext <;> dsimp <;> omega
  · refine ⟨(⟨y.1/2,by omega⟩,⟨y.2,by omega⟩),.inr (.inr ⟨?_,.inr ⟨?_,?_⟩⟩)⟩
    · unfold gap; dsimp; omega
    all_goals apply Prod.ext <;> dsimp <;> omega

theorem one {n z d e x y} (u : atMark (n:=n) z d x) (v : atMark z e y) :
    d=e ∧ x=y := by
  simp only [atMark,Black,marked] at u v
  exact ⟨by omega,Prod.ext (by omega) (by omega)⟩

theorem off {n z d x} (u : atMark (n:=n) z d x) (v : gap z) : False := by
  simp only [atMark,Black,marked] at u
  unfold gap at v
  omega

theorem upper (n : ℕ) {m} (t : m ∈ lengths n n) : m≤n/2*(n-1)+1 := by
  obtain ⟨p,b,inj,f⟩ := t
  have get (i : Fin (m-1)) : ∃ z : Slot n, useSlot z (p i) (p (i.val+1)) :=
    alloc (b _ (by omega)) (b _ (by omega)) (f _ (by omega))
  suffices Function.Injective (fun i => (get i).choose) by
    have c := Fintype.card_le_of_injective _ this
    simp only [Slot,Fintype.card_prod,Fintype.card_fin] at c
    omega
  intro i j e
  have u := (get i).choose_spec
  have v := (get j).choose_spec
  change (get i).choose=(get j).choose at e
  rw [e] at u
  apply Fin.ext
  rcases u with a|a|⟨c,a⟩ <;> rcases v with d|d|⟨g,d⟩
  · exact inj _ (by omega) _ (by omega) (one a d).2
  · exact absurd (one a d).1 (by decide)
  · exact (off a g).elim
  · exact absurd (one a d).1 (by decide)
  · exact Nat.succ.inj (inj _ (by omega) _ (by omega) (one a d).2)
  · exact (off a g).elim
  · exact (off d c).elim
  · exact (off d c).elim
  · rcases a with ⟨a,b⟩|⟨a,b⟩ <;> rcases d with ⟨d,h⟩|⟨d,h⟩
    · exact inj _ (by omega) _ (by omega) (a.trans d.symm)
    · have := inj _ (by omega) _ (by omega) (a.trans h.symm)
      have := inj _ (by omega) _ (by omega) (b.trans d.symm)
      omega
    · have := inj _ (by omega) _ (by omega) (a.trans h.symm)
      have := inj _ (by omega) _ (by omega) (b.trans d.symm)
      omega
    · exact inj _ (by omega) _ (by omega) (a.trans d.symm)

-- Sweep k column pairs alternately down and up. At the start of
-- each strip the boundary square joins it to the preceding strip.
def cell (h k s u : ℕ) : Square :=
  let r := if s%2=0 then u else h-u
  (r, if s=k then 2*s-2+r%2 else if u=0 then 2*s-r%2 else 2*s+r%2)

def valid (h k s u : ℕ) := u<h ∧ (s<k ∨ s=k ∧ u=0)

theorem lower {h k : ℕ} (hh : 2≤h) (hk : 0<k) (w : 2*k≤h+1) :
    k*h+1 ∈ lengths (h+1) (h+1) := by
  have hp : 0<h := by omega
  have ok {i : ℕ} (l : i<k*h+1) : valid h k (i/h) (i%h) := by
    refine ⟨Nat.mod_lt i hp,?_⟩
    by_cases a : i=k*h
    · right; simp [a,Nat.mul_div_cancel _ hp]
    exact .inl ((Nat.div_lt_iff_lt_mul hp).2 (by omega))
  refine ⟨fun i => cell h k (i/h) (i%h),?_,?_,?_⟩
  · have inside {s u} (q : valid h k s u) : Black (h+1) (h+1) (cell h k s u) := by
      unfold valid at q
      simp only [Black,cell]
      split <;> split <;> try split
      all_goals omega
    exact fun i l => inside (ok l)
  · have unique {s u t v} (a : valid h k s u) (b : valid h k t v)
        (e : cell h k s u = cell h k t v) : s=t ∧ u=v := by
      unfold valid at a b
      simp only [cell,Prod.mk.injEq] at e
      have r := e.1
      have z : u=0 ↔ v=0 := by split at r <;> split at r <;> omega
      obtain ⟨_,c⟩ := e
      by_cases x : u=0
      · have y := z.mp x
        simp only [x,y,if_true] at c
        split at r <;> split at r <;> split at c <;> split at c <;> omega
      · have y := mt z.mpr x
        have st : s≠k := by omega
        have tt : t≠k := by omega
        simp only [if_neg x,if_neg y,if_neg st,if_neg tt] at c
        split at r <;> split at r <;> omega
    intro i l j m e
    have ⟨a,b⟩ := unique (ok l) (ok m) e
    exact (Nat.mod_add_div i h).symm.trans (by rw [a,b,Nat.mod_add_div])
  · intro i l
    have s := (Nat.div_lt_iff_lt_mul hp).2 (show i<k*h by omega)
    have u := Nat.mod_lt i hp
    have a := Nat.mod_add_div i h
    by_cases z : i%h+1<h
    · have e : i+1=(i%h+1)+h*(i/h) := by omega
      simp only [e,Nat.add_mul_div_left _ _ hp,Nat.div_eq_of_lt z,Nat.zero_add,
        Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt z,Adjacent,Step,cell,if_neg s.ne,if_neg (Nat.succ_ne_zero _)]
      split <;> split <;> omega
    · have e : i+1=(i/h+1)*h := by rw [Nat.add_mul,Nat.one_mul,Nat.mul_comm (i/h)]; omega
      simp only [e,Nat.mul_div_cancel _ hp,Nat.mul_mod_left]
      simp only [Adjacent,Step,cell,if_neg s.ne,if_neg (show i%h ≠ 0 by omega),if_true]
      split <;> split <;> split <;> omega

theorem best (n : ℕ) (p : 0<n) : IsGreatest (lengths n n) (n/2*(n-1)+1) := by
  refine ⟨?_,fun _ => upper n⟩
  have diag (m : ℕ) : m∈lengths m m :=
    ⟨fun i => (i,i),fun _ l => ⟨l,l,rfl⟩,fun _ _ _ _ e => congrArg Prod.fst e,
      fun _ _ => ⟨.inl rfl,.inl rfl⟩⟩
  by_cases z : n<3
  · rw [show n/2*(n-1)+1=n by rcases n with _|_|_|k <;> first | rfl | omega]
    exact diag n
  simpa only [show n-1+1=n by omega] using
    (lower (h:=n-1) (k:=n/2) (by omega) (by omega) (by omega))

theorem OMA.solution : type_of% @OMA.S_oeis_a075855.main := by
  constructor
  · intro k
    simpa only [show (2*k+1)/2=k by omega,show 2*k+1-1=2*k by omega,
      pow_two,Nat.mul_left_comm] using best (2*k+1) (by omega)
  · intro k l
    simpa only [show 2*k/2=k by omega,pow_two,Nat.mul_sub,Nat.mul_one,
      Nat.mul_left_comm] using best (2*k) (by omega)
