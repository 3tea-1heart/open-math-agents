import OMAReductions.R_oeis_a056828_R1_H1_R1

-- Step oeis-a056828.R1.H1.R1.H1: hypothesis H1 of reduction oeis-a056828.R1.H1.R1
-- Credit: @Cameron-Lyons
-- H1 := let L : ℤ := 14875492302093720   let V := Fin 3 → ℤ   let M := Matrix (Fin 3) (Fin 3) ℤ   let r (x : V) : V := fun j => x j % L   ∀ m : ℤ, 0 ≤ m → m < 15*L → m%8 = 7 →     5 ∣ m → ¬25 ∣ m → 3 ∣ m → ¬9 ∣ m →   ∃ b c f : ℤ, ((b = 1 ∧ c = 1 ∧ f = 5) ∨ (b = 1 ∧ c = 2 ∧ f = 3)) ∧     let q (x : V) := x 0^2 + b*x 1^2 + c*x 2^2     ∀ S : Set V, S.Nonempty →       (∀ x ∈ S, r x = x ∧ q x % L = m/f % L ∧         (∀ d : ℤ, 1 < d → d ∣ L → ¬ (∀ j, d ∣ x j)) ∧         ¬ ((c = 1 ∧ 5 ∣ x 0) ∨ (c = 2 ∧ 3 ∣ x 0 ∧ 2 ∣ x 1 ∧ 2 ∣ x 2))) →     ∃ (p : ℤ) (k : ℕ) (a : ℕ → M) (T : ℕ → Set V),       0 < p ∧ p ∣ L ∧ p ≤ 61 ∧ k ≤ 96 ∧       (T 0).Nonempty ∧ T 0 ⊆ S ∧ T k ⊆ T 0 ∧       (∀ i < k, (∀ x : V, q (a i *ᵥ x) = p^2*q x) ∧         ∀ x ∈ T i, (∀ j, p ∣ (a i *ᵥ x) j) ∧           ∀ y ∈ S, r (a i *ᵥ x) = r (p • y) → y ∈ T (i+1)) ∧       (T k = ∅ ∨         let A := ((List.range k).reverse.map a).prod         let N := p^k         ∃ (t : ℤ) (w : V), 1 < N ∧ IsCoprime t N ∧ 0 < q w ∧ f*q w ≤ 1000000 ∧           ∀ x : V, ∀ i j, let h (z : V) := z i*w j - z j*w i           h (A *ᵥ A *ᵥ x) + N^2*h x = t*h (A *ᵥ x))

-- Source: https://oeis.org/A056828
-- Credit: @divmxnd0x for the original statement
-- Credit: @dwilfand-sys for the reduction to the squarefree case
-- Credit: @Cameron-Lyons for the finite rotation reduction and certificate

/-!
A056828, first finite certificate.

Start with a nonempty set of primitive residue classes, all avoiding the
two elementary conversions. If there is no exit, any applicable move
must have some successor in the set. Test only label and incidence data.
When a move divides by p it discards all information at p. A direction at
p can only be recovered from the independent supply theorem and exclusions.
An infinite run along one forced cycle gives the final alternative of H1
directly, since we verify the matrix identity on all three basis vectors.

Positions 0 and 1 are the label and the prime dividing the normalized
norm among 3 and 5. Positions 2 through 5 use 11, 23, 31 and 41.
In the fourteen input lists a negative prime asks for one direction,
a positive one for two. All lookups, matrix relations, references and
arithmetic cases are checked here.
-/

/-!
A056828. Verification of the finite moves.
The graph only retains data which survive multiplication by the
denominator at each other prime. At the move prime it forgets everything.
-/

namespace MWLocal
open Matrix

abbrev Vec := Fin 3 → ℤ
abbrev Mat := Matrix (Fin 3) (Fin 3) ℤ
def level : ℤ := 14875492302093720
def red (x : Vec) : Vec := fun i => x i % level

structure Form where
  b : ℤ
  c : ℤ
  f : ℤ

def Form.q (D : Form) (x : Vec) : ℤ := x 0^2 + D.b*x 1^2 + D.c*x 2^2

def Allowed (p : ℤ) : Prop := 0 < p ∧ p ∣ level ∧ p ≤ 61
def Similar (D : Form) (p : ℤ) (B : Mat) : Prop :=
  ∀ x : Vec, D.q (B *ᵥ x) = p^2 * D.q x
def Fits (p : ℤ) (B : Mat) (x : Vec) : Prop := ∀ j, p ∣ (B *ᵥ x) j
def Takes (p : ℤ) (B : Mat) (x y : Vec) : Prop := red (B *ᵥ x) = red (p • y)

def Bound (D : Form) (A : Mat) (N : ℤ) : Prop :=
  ∃ (t : ℤ) (w : Vec), 1 < N ∧ IsCoprime t N ∧ 0 < D.q w ∧ D.f * D.q w ≤ 1000000 ∧
    ∀ x : Vec, ∀ i j, let h (z : Vec) := z i*w j - z j*w i
    h (A *ᵥ A *ᵥ x) + N^2*h x = t*h (A *ᵥ x)

def Step (D : Form) (S : Set Vec) (p : ℤ) (B : Mat) (X Y : Set Vec) : Prop :=
  Similar D p B ∧ ∀ x ∈ X, Fits p B x ∧ ∀ y ∈ S, Takes p B x y → y ∈ Y

def Exit (D : Form) (S : Set Vec) : Prop :=
  ∃ (p : ℤ) (k : ℕ) (a : ℕ → Mat) (T : ℕ → Set Vec),
    0 < p ∧ p ∣ level ∧ p ≤ 61 ∧ k ≤ 96 ∧
    (T 0).Nonempty ∧ T 0 ⊆ S ∧ T k ⊆ T 0 ∧
    (∀ i < k, Step D S p (a i) (T i) (T (i+1))) ∧
    (T k = ∅ ∨ Bound D ((List.range k).reverse.map a).prod (p^k))

variable {D : Form} {S X Y : Set Vec} {p : ℤ} {B : Mat}

theorem successor (avoid : ¬ Exit D S) (hp : Allowed p) (hb : Similar D p B)
    {x : Vec} (hx : x ∈ S) (hf : Fits p B x) : ∃ y ∈ S, Takes p B x y := by
  by_contra no
  apply avoid
  refine ⟨p, 1, fun _ => B, fun i => if i = 0 then {x} else ∅, hp.1, hp.2.1,
    hp.2.2, by decide, by simp, by simpa, by simp, ?_, Or.inl (by simp)⟩
  intro i hi
  have : i = 0 := by omega
  subst i
  refine ⟨hb, ?_⟩
  simp only [ite_true, Set.mem_singleton_iff]
  rintro _ rfl
  exact ⟨hf, fun y hy h => (no ⟨y,hy,h⟩).elim⟩

def Route (D : Form) (S : Set Vec) (p : ℤ) (X : Set Vec) : List Mat → Set Vec → Prop
  | [], Y => X ⊆ Y
  | B :: l, Y => ∃ Z, Step D S p B X Z ∧ Route D S p Z l Y

theorem impl_route {l : List Mat} (run : Route D S p X l Y) :
    ∃ (a : ℕ → Mat) (T : ℕ → Set Vec),
      T 0 = X ∧ T l.length ⊆ Y ∧
      (∀ i < l.length, Step D S p (a i) (T i) (T (i+1))) ∧
      (List.range l.length).map a = l := by
  induction l generalizing X with
  | nil => exact ⟨fun _ => 1, fun _ => X, rfl, by simpa [Route] using run, by simp, rfl⟩
  | cons b l ih =>
    obtain ⟨Z, first, rest⟩ := (show ∃ Z, Step D S p b X Z ∧ Route D S p Z l Y from
      by simpa only [Route] using run)
    obtain ⟨a,T,eq,sub,steps,ls⟩ := ih rest
    let a' := fun i => Nat.casesOn (motive := fun _ => Mat) i b a
    let T' := fun i => Nat.casesOn (motive := fun _ => Set Vec) i X T
    refine ⟨a', T', rfl, sub, ?_, ?_⟩
    · rintro (_|i) hi
      · change Step D S p b X (T 0)
        exact eq.symm ▸ first
      · exact steps i (by simpa using hi)
    · rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map]
      change b :: (List.range l.length).map a = b :: l
      rw [ls]

theorem no_loop (avoid : ¬ Exit D S) (hp : Allowed p)
    {l : List Mat} (len : l.length ≤ 96) (sm : Bound D l.reverse.prod (p^l.length))
    (sub : X ⊆ S) (run : Route D S p X l X) : X = ∅ := by
  apply Set.eq_empty_of_forall_notMem
  intro x hx
  obtain ⟨a,T,eq,small,steps,ls⟩ := impl_route run
  apply avoid
  refine ⟨p, l.length, a, T, hp.1, hp.2.1, hp.2.2, len, eq.symm ▸ ⟨x,hx⟩,
    by rw [eq]; exact sub, by rw [eq]; exact small, steps, Or.inr ?_⟩
  rwa [List.map_reverse,ls]

end MWLocal

/-! Three-dimensional arithmetic used in the table certificate. -/
namespace MWLocal
open Matrix

structure R3 where
  a : ℤ
  b : ℤ
  c : ℤ

structure Sq where
  x : R3
  y : R3
  z : R3

def R3.vec (v : R3) : Vec := ![v.a,v.b,v.c]
def tab (x y z : ℤ) : R3 := ⟨x,y,z⟩
def R3.dot (x y : R3) : ℤ := x.a*y.a + x.b*y.b + x.c*y.c
def Form.pair (D : Form) (x y : R3) : ℤ :=
  x.a*y.a + D.b*x.b*y.b + D.c*x.c*y.c
def Sq.mat (B : Sq) : Mat := !![B.x.a, B.x.b, B.x.c; B.y.a, B.y.b, B.y.c; B.z.a, B.z.b, B.z.c]
def Sq.val (B : Sq) (x : R3) : R3 := ⟨B.x.dot x,B.y.dot x,B.z.dot x⟩
def Sq.first (B : Sq) : R3 := ⟨B.x.a,B.y.a,B.z.a⟩
def Sq.second (B : Sq) : R3 := ⟨B.x.b,B.y.b,B.z.b⟩
def Sq.third (B : Sq) : R3 := ⟨B.x.c,B.y.c,B.z.c⟩
def R3.row (v : R3) (B : Sq) : R3 := ⟨v.dot B.first,v.dot B.second,v.dot B.third⟩
def Sq.mul (B A : Sq) : Sq := ⟨B.x.row A, B.y.row A, B.z.row A⟩
def ident : Sq := ⟨⟨1,0,0⟩,⟨0,1,0⟩,⟨0,0,1⟩⟩
def prod : List Sq → Sq
  | [] => ident
  | b :: l => (prod l).mul b

theorem ident_mat : ident.mat = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [ident,Sq.mat]

theorem mul_mat (B A : Sq) : (B.mul A).mat = B.mat * A.mat := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Sq.mul,Sq.mat,Matrix.mul_apply,Fin.sum_univ_three,R3.row,R3.dot,
      Sq.first,Sq.second,Sq.third]

theorem prod_mat (l : List Sq) : (prod l).mat = (l.map Sq.mat).reverse.prod := by
  induction l with
  | nil => simp [prod,ident_mat]
  | cons b l ih => simp [prod,mul_mat,ih]

theorem val_mat (B : Sq) (v : R3) : (B.val v).vec = B.mat *ᵥ v.vec := by
  ext i
  fin_cases i <;> simp [Sq.mat,Sq.val,R3.vec,R3.dot,Matrix.mulVec,dotProduct,Fin.sum_univ_three]

def sim (D : Form) (p : ℤ) (A : Sq) : Bool :=
  (D.pair A.first A.first == p*p) && (D.pair A.second A.second == p*p*D.b) &&
  (D.pair A.third A.third == p*p*D.c) && (D.pair A.first A.second == 0) &&
  (D.pair A.first A.third == 0) && (D.pair A.second A.third == 0)

theorem sim_ok {D : Form} {p : ℤ} {A : Sq} (h : sim D p A) : Similar D p A.mat := by
  simp only [sim,Bool.and_eq_true,beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨a,b⟩,c⟩,d⟩,e⟩,f⟩ := h
  intro v
  calc
    _ = D.pair A.first A.first * v 0^2 + D.pair A.second A.second * v 1^2 +
        D.pair A.third A.third * v 2^2 + 2 * D.pair A.first A.second * v 0 * v 1 +
        2 * D.pair A.first A.third * v 0 * v 2 + 2 * D.pair A.second A.third * v 1 * v 2 := by
          simp [Form.q, Form.pair, Sq.first,Sq.second,Sq.third,Sq.mat,Matrix.mulVec,dotProduct,
            Fin.sum_univ_three]
          ring
    _ = _ := by rw [a,b,c,d,e,f]; unfold Form.q; ring

def R3.parallel (v w : R3) : Bool :=
  v.a*w.b == v.b*w.a && v.b*w.c == v.c*w.b && v.c*w.a == v.a*w.c

theorem parallel_ok {v w : R3} (e : v.parallel w) (i j : Fin 3) :
    v.vec i*w.vec j - v.vec j*w.vec i = 0 := by
  simp only [R3.parallel,Bool.and_eq_true,beq_iff_eq] at e
  obtain ⟨⟨a,b⟩,c⟩ := e
  fin_cases i <;> fin_cases j <;> simp [R3.vec,a,b,c]

def evalCol (A : Sq) (N t : ℤ) (v : R3) : R3 :=
  let u := A.val v
  let z := A.val u
  ⟨z.a + N^2*v.a - t*u.a,z.b + N^2*v.b - t*u.b,z.c + N^2*v.c - t*u.c⟩

def checks (D : Form) (N : ℤ) (A : Sq) (t : ℤ) (w : R3) : Bool :=
  decide (1 < N) && (Nat.gcd t.natAbs N.natAbs == 1) &&
  decide (0 < D.pair w w) && decide (D.f * D.pair w w ≤ 1000000) &&
  (evalCol A N t ident.x).parallel w &&
  (evalCol A N t ident.y).parallel w &&
  (evalCol A N t ident.z).parallel w

def err (A : Mat) (N t : ℤ) (v : Vec) :=
  A *ᵥ A *ᵥ v + N^2 • v - t • (A *ᵥ v)

theorem col_val (A : Sq) (N t : ℤ) (v : R3) :
    (evalCol A N t v).vec = err A.mat N t v.vec := by
  unfold err
  rw [← val_mat,← val_mat]
  ext i
  fin_cases i <;> simp [evalCol,R3.vec]

theorem err_split (A : Mat) (N t : ℤ) (v : Vec) :
    err A N t v = v 0 • err A N t ident.x.vec + v 1 • err A N t ident.y.vec +
      v 2 • err A N t ident.z.vec := by
  have h : v = v 0 • ident.x.vec + v 1 • ident.y.vec + v 2 • ident.z.vec := by
    ext i; fin_cases i <;> simp [ident,R3.vec]
  conv => lhs; rw [h]
  simp only [err, Matrix.mulVec_add, Matrix.mulVec_smul,smul_add,smul_sub]
  ext i; simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]; ring

theorem checks_ok {D : Form} {N t : ℤ} {A : Sq} {w : R3}
    (h : checks D N A t w) : Bound D A.mat N := by
  simp only [checks,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨hN,ht⟩,hw⟩,hl⟩,a⟩,b⟩,c⟩ := h
  have he : D.q w.vec = D.pair w w := by simp [Form.q, R3.vec,Form.pair];ring
  have co : IsCoprime t N := Int.isCoprime_iff_nat_coprime.mpr ht
  refine ⟨t,w.vec,hN,co,he.symm ▸ hw,by rwa [he],?_⟩
  intro x i j
  have use : err A.mat N t x i*w.vec j - err A.mat N t x j*w.vec i = 0 := by
    rw [err_split, ← col_val, ← col_val, ← col_val]
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    linear_combination x 0 * parallel_ok a i j + x 1 * parallel_ok b i j +
      x 2 * parallel_ok c i j
  simp only [err,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul] at use
  dsimp
  linear_combination use

end MWLocal

/-! Reduction of a step modulo a second prime. -/
namespace MWLocal
open Matrix

def box (x : Vec) : R3 := ⟨x 0,x 1,x 2⟩
def R3.times (s : ℤ) (x : R3) : R3 := ⟨s*x.a,s*x.b,s*x.c⟩
def CE (q : ℤ) (u v : R3) : Prop :=
  u.a ≡ v.a [ZMOD q] ∧ u.b ≡ v.b [ZMOD q] ∧ u.c ≡ v.c [ZMOD q]
def ce (q : ℤ) (u v : R3) : Bool :=
  u.a % q == v.a % q && u.b % q == v.b % q && u.c % q == v.c % q

def Ray (q : ℤ) (x u : R3) : Prop := ∃ t : ℤ, CE q x (u.times t)
def Hit (q : ℤ) (u x : R3) : Prop := q ∣ u.dot x
def ray (q : ℤ) (x u : R3) : Bool :=
  let t := if u.a == 1 then x.a else if u.b == 1 then x.b else x.c
  ce q x (u.times t)

variable {p q s t : ℤ} {u v w z : R3} {A : Sq} {x y : Vec}

theorem box_vec (x : Vec) : (box x).vec = x := by
  ext i; fin_cases i <;> rfl

theorem prod_box (A : Sq) (x : Vec) : (A.val (box x)).vec = A.mat *ᵥ x := by
  rw [val_mat, box_vec]

theorem ce_ok (h : ce q u v) : CE q u v := by
  simp only [ce,Bool.and_eq_true,beq_iff_eq] at h
  exact ⟨h.1.1,h.1.2,h.2⟩

theorem ray_ok (h : ray q u v) : Ray q u v := by
  exact ⟨_,ce_ok h⟩

theorem CE.symm (h : CE q u v) : CE q v u := ⟨h.1.symm,h.2.1.symm,h.2.2.symm⟩
theorem CE.trans (h : CE q u v) (g : CE q v w) : CE q u w :=
  ⟨h.1.trans g.1,h.2.1.trans g.2.1,h.2.2.trans g.2.2⟩

theorem CE.times (h : CE q u v) (s : ℤ) : CE q (u.times s) (v.times s) :=
  ⟨h.1.mul_left _,h.2.1.mul_left _,h.2.2.mul_left _⟩

theorem CE.dotLeft (h : CE q u v) (z : R3) : u.dot z ≡ v.dot z [ZMOD q] :=
  ((h.1.mul_right _).add (h.2.1.mul_right _)).add (h.2.2.mul_right _)

theorem CE.dotRight (h : CE q u v) (z : R3) : z.dot u ≡ z.dot v [ZMOD q] :=
  ((h.1.mul_left _).add (h.2.1.mul_left _)).add (h.2.2.mul_left _)

theorem CE.val (h : CE q u v) (A : Sq) : CE q (A.val u) (A.val v) :=
  ⟨h.dotRight _,h.dotRight _,h.dotRight _⟩

theorem CE.vec (h : CE q u v) (i : Fin 3) : u.vec i ≡ v.vec i [ZMOD q] := by
  fin_cases i
  · exact h.1
  · exact h.2.1
  · exact h.2.2

theorem R3.tdot (u v : R3) (s : ℤ) : (u.times s).dot v = s * u.dot v := by
  unfold R3.times R3.dot; ring
theorem R3.dott (u v : R3) (s : ℤ) : u.dot (v.times s) = s * u.dot v := by
  unfold R3.times R3.dot; ring
theorem R3.rr (u v : R3) (A : Sq) : u.dot (A.val v) = (u.row A).dot v := by
  simp only [R3.dot,Sq.val,R3.row,Sq.first,Sq.second,Sq.third]; ring
theorem R3.tt (v : R3) (s t : ℤ) : (v.times t).times s = v.times (s*t) := by
  simp [R3.times,mul_assoc]
theorem Sq.tv (A : Sq) (s : ℤ) (v : R3) : A.val (v.times s) = (A.val v).times s := by
  simp only [R3.times,Sq.val,R3.dot];congr 1 <;> ring

theorem Ray.map (h : Ray q u v) (A : Sq) : Ray q (A.val u) (A.val v) := by
  obtain ⟨s,h⟩ := h
  exact ⟨s,by rw [← Sq.tv]; exact h.val A⟩

theorem Ray.trans (h : Ray q u v) (h' : Ray q v w) : Ray q u w := by
  obtain ⟨s,h⟩ := h
  obtain ⟨t,h'⟩ := h'
  exact ⟨s*t,by rw [← R3.tt]; exact h.trans (h'.times s)⟩

theorem Ray.left (h : CE q u v) (h' : Ray q v w) : Ray q u w := by
  obtain ⟨t,h'⟩ := h'
  exact ⟨t,h.trans h'⟩

theorem Ray.cancel (h : Ray q (v.times p) w) (co : IsCoprime q p) : Ray q v w := by
  obtain ⟨u,t,e⟩ := co
  obtain ⟨z,g⟩ := h
  refine ⟨t*z, ?_⟩
  have hmod : 1 ≡ t*p [ZMOD q] := by
    apply Int.modEq_iff_dvd.mpr
    exact ⟨-u,by linear_combination e⟩
  have he : CE q v (v.times (t*p)) := by
    obtain ⟨a,b,c⟩:=v
    simpa [CE,R3.times] using
      And.intro (hmod.mul_right a) (And.intro (hmod.mul_right b) (hmod.mul_right c))
  rw [← R3.tt]
  rw [← R3.tt] at he
  exact he.trans (g.times t)

theorem Takes.at_level (e : Takes p A.mat x y) (hq : q ∣ level) :
    CE q (A.val (box x)) ((box y).times p) := by
  have g (i : Fin 3) : (A.val (box x)).vec i ≡ p * y i [ZMOD q] := by
    rw [prod_box]
    exact Int.ModEq.of_dvd hq (show (A.mat *ᵥ x) i ≡ p * y i [ZMOD level] from congrFun e i)
  exact ⟨g 0,g 1,g 2⟩

theorem Takes.ray (e : Takes p A.mat x y) (hq : q ∣ level) (co : IsCoprime q p)
    (g : Ray q (box x) u) : Ray q (box y) (A.val u) :=
  (Ray.left (e.at_level hq).symm (g.map A)).cancel co

theorem Ray.hit (h : Ray q u v) (k : Hit q v w) : Hit q u w := by
  obtain ⟨s,h⟩ := h
  apply (h.dotLeft w).dvd_iff.mpr
  rw [R3.tdot]
  exact dvd_mul_of_dvd_right k _

theorem Takes.hit (e : Takes p A.mat x y) (hq : q ∣ level) (co : IsCoprime q p)
    (g : Hit q u (box x)) (tr : Ray q (v.row A) u) : Hit q v (box y) := by
  apply co.dvd_of_dvd_mul_left
  change q ∣ p * v.dot (box y)
  rw [← R3.dott]
  apply ((e.at_level hq).dotRight v).dvd_iff.mp
  rw [R3.rr]
  exact tr.hit g

def kills (p : ℤ) (A : Sq) (u : R3) : Bool :=
  ray p A.x u && ray p A.y u && ray p A.z u

theorem hit_fits (h : Hit p u (box x)) (k : kills p A u) : Fits p A.mat x := by
  simp only [kills,Bool.and_eq_true] at k
  intro i
  rw [← prod_box]
  fin_cases i
  · exact (ray_ok k.1.1).hit h
  · exact (ray_ok k.1.2).hit h
  · exact (ray_ok k.2).hit h

theorem ray_fits (h : Ray p (box x) u) (k : ce p (A.val u) ⟨0,0,0⟩) :
    Fits p A.mat x := by
  obtain ⟨t,w⟩ := (h.map A).trans (show Ray p (A.val u) ⟨0,0,0⟩ from
    ⟨1,by simpa [R3.times] using ce_ok k⟩)
  intro i
  rw [← prod_box]
  apply Int.modEq_zero_iff_dvd.mp
  have hh := w.vec i
  fin_cases i <;> simpa [R3.vec,R3.times] using hh

end MWLocal

/-! Read a table of perpendicular covectors on a projective plane.
Every asserted incidence is checked by taking a dot product. -/
namespace MWLocal

def every (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n+1 => every f n && f n
def sweep (n : ℕ) (f : ℕ → Bool) : Bool := every f n

theorem sweep_ok {n : ℕ} {f : ℕ → Bool} (a : sweep n f) {i : ℕ} (h : i<n) : f i := by
  unfold sweep at a
  induction n with
  | zero => omega
  | succ k ih =>
    rw [every,Bool.and_eq_true] at a
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h) with e|e
    · exact e.symm ▸ a.2
    · exact ih a.1 e

def read (u size i : ℕ) := (u >>> (size*i)) % (1 <<< size)
def triple (u i : ℕ) : R3 :=
  let r := u >>> (18*i)
  ⟨(r%64 : ℕ), ((r>>>6)%64 : ℕ), ((r>>>12)%64 : ℕ)⟩
def idx (p : ℕ) (x : ℤ) := (x % p).toNat

theorem idx_lt {p : ℕ} (h : 0 < p) (x : ℤ) : idx p x < p := by
  have := Int.emod_lt_of_pos x (show (0:ℤ)<p from by omega)
  unfold idx; omega
theorem idx_mod {p : ℕ} (h : 0 < p) (x : ℤ) : (idx p x : ℤ) ≡ x [ZMOD (p:ℤ)] := by
  have hv := Int.emod_nonneg x (show (p:ℤ)≠0 from by omega)
  unfold idx Int.ModEq
  rw [Int.toNat_of_nonneg hv,Int.emod_emod]

structure Plane where
  p : ℕ
  dirs : ℕ
  counts : ℕ

def Plane.atLine (P : Plane) (i : ℕ) : R3 := triple P.dirs i
def Plane.need (P : Plane) (v : ℤ) := read P.counts 2 (idx P.p v)
def Plane.offers (P : Plane) (x : R3) (n : ℕ) : Prop :=
  0 < n → ∃ a < P.p + 1, Hit P.p (P.atLine a) x ∧
    (2 ≤ n → ∃ b < P.p + 1, a < b ∧ Hit P.p (P.atLine b) x)

def entry (D : Form) (P : Plane) (proofs i : ℕ) (x : R3) : Bool :=
  let n := P.need (D.pair x x)
  let a := read proofs 6 (2*i)
  let b := read proofs 6 (2*i+1)
  n == 0 || (decide (a ≤ P.p) && (P.atLine a).dot x % P.p == 0 &&
    (decide (n < 2) || (decide (b ≤ P.p) && decide (a < b) && (P.atLine b).dot x % P.p == 0)))

def planeTest (D : Form) (P : Plane) (proofs : ℕ) : Bool :=
  let p := P.p
  entry D P proofs (p*p+p) ⟨0,0,1⟩ &&
  sweep p (fun t =>
    entry D P proofs (p*p+t) ⟨0,1,t⟩ &&
    sweep p (fun u => entry D P proofs (p*t+u) ⟨1,t,u⟩) &&
    sweep p (fun u => t == 0 || P.need (t*(t:ℤ)*u) == P.need u))

variable {p : ℕ} {D : Form} {P : Plane} {proofs i : ℕ} {x y : R3}

theorem entry_ok (h : entry D P proofs i x) : P.offers x (P.need (D.pair x x)) := by
  intro pos
  simp only [entry,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
  obtain ⟨⟨a,b⟩,c⟩ := h.resolve_left pos.ne'
  refine ⟨_,Nat.lt_succ_of_le a,Int.dvd_iff_emod_eq_zero.mpr b,?_⟩
  intro e
  obtain ⟨⟨a',b'⟩,c'⟩ := c.resolve_left (not_lt.mpr e)
  exact ⟨_,Nat.lt_succ_of_le a',b',Int.dvd_iff_emod_eq_zero.mpr c'⟩

theorem pair_mod {q : ℤ} (D : Form) (h : CE q x y) :
    D.pair x x ≡ D.pair y y [ZMOD q] :=
  ((h.1.mul h.1).add ((h.2.1.mul_left D.b).mul h.2.1)).add
    ((h.2.2.mul_left D.c).mul h.2.2)

theorem Plane.need_mod (P : Plane) {a b : ℤ} (h : a ≡ b [ZMOD (P.p:ℤ)]) :
    P.need a = P.need b := by unfold Plane.need idx;rw [h.eq]

theorem plane_invar (h : planeTest D P proofs) (hp : 0 < P.p)
    {t : ℤ} (nt : ¬(P.p:ℤ) ∣ t) (s : ℤ) : P.need (t*t*s) = P.need s := by
  have ht := idx_mod hp t
  have hs := idx_mod hp s
  have row := sweep_ok (Bool.and_eq_true _ _ |>.mp h).2 (idx_lt hp t)
  have e := sweep_ok (Bool.and_eq_true _ _ |>.mp row).2 (idx_lt hp s)
  simp only [Bool.or_eq_true,beq_iff_eq] at e
  have k : idx P.p t ≠ 0 := fun g => nt (Int.modEq_zero_iff_dvd.mp (by simpa [g] using ht.symm))
  exact (P.need_mod ((ht.mul ht).mul hs)).symm.trans ((e.resolve_left k).trans (P.need_mod hs))

theorem offers_scaled (h : planeTest D P proofs) (hp : 0 < P.p)
    {t : ℤ} (nt : ¬ (P.p:ℤ) ∣ t) (eq : CE P.p x (y.times t))
    (hy : P.offers y (P.need (D.pair y y))) : P.offers x (P.need (D.pair x x)) := by
  have val : D.pair (y.times t) (y.times t) = t*t*D.pair y y := by
    unfold Form.pair R3.times;ring
  rw [P.need_mod (pair_mod D eq),val,plane_invar h hp nt]
  have move (v : R3) (u : Hit P.p v y) : Hit P.p v x := by
    apply (eq.dotRight v).dvd_iff.mpr
    rw [R3.dott]
    exact dvd_mul_of_dvd_right u _
  intro pos
  obtain ⟨a,ha,e,f⟩ := hy pos
  refine ⟨a,ha,move _ e,fun k => ?_⟩
  obtain ⟨b,hb,l,g⟩ := f k
  exact ⟨b,hb,l,move _ g⟩

theorem inv_at (hp : p.Prime) (x : ℤ) (hx : ¬(p:ℤ) ∣ x) :
    ∃ u, x*u ≡ 1 [ZMOD (p:ℤ)] := by
  have co : IsCoprime (p:ℤ) x := by
    apply Int.isCoprime_iff_nat_coprime.mpr
    rw [Int.natAbs_natCast]
    exact hp.coprime_iff_not_dvd.mpr (fun d => hx (Int.ofNat_dvd_left.mpr d))
  obtain ⟨a,b,e⟩ := co
  refine ⟨b,Int.modEq_iff_dvd.mpr ⟨a,?_⟩⟩
  linear_combination -e

theorem recover_at (hp : 0 < p) {t u : ℤ} (e : t*u ≡ 1 [ZMOD (p:ℤ)]) (y : ℤ) :
    y ≡ t * (idx p (u*y) : ℤ) [ZMOD (p:ℤ)] := by
  apply Int.ModEq.trans _ ((idx_mod hp (u*y)).mul_left t).symm
  simpa [mul_assoc] using (e.symm.mul_right y)

theorem plane_ok (h : planeTest D P proofs) (hp : P.p.Prime)
    (prim : ¬ ((P.p:ℤ) ∣ x.a ∧ (P.p:ℤ) ∣ x.b ∧ (P.p:ℤ) ∣ x.c)) :
    P.offers x (P.need (D.pair x x)) := by
  have h0 := hp.pos
  have hh := (Bool.and_eq_true _ _ |>.mp h)
  have row (t : ℤ) := Bool.and_eq_true _ _ |>.mp (sweep_ok hh.2 (idx_lt h0 t))
  by_cases ha : (P.p:ℤ) ∣ x.a
  · by_cases hb : (P.p:ℤ) ∣ x.b
    · have hc : ¬(P.p:ℤ) ∣ x.c := fun e => prim ⟨ha,hb,e⟩
      refine offers_scaled h h0 hc ?_ (entry_ok hh.1)
      simpa only [CE,R3.times,mul_zero,mul_one] using
        And.intro ha.modEq_zero_int (And.intro hb.modEq_zero_int
          (Int.ModEq.refl (n := (P.p:ℤ)) x.c))
    · obtain ⟨u,hu⟩ := inv_at hp x.b hb
      have tag := (Bool.and_eq_true _ _ |>.mp (row (u*x.c)).1).1
      refine offers_scaled h h0 hb ?_ (entry_ok tag)
      exact ⟨by simpa [R3.times] using ha.modEq_zero_int, by simp [R3.times], recover_at h0 hu _⟩
  · obtain ⟨u,hu⟩ := inv_at hp x.a ha
    have tag := (Bool.and_eq_true _ _ |>.mp (row (u*x.b)).1).2
    refine offers_scaled h h0 ha ?_ (entry_ok (sweep_ok tag (idx_lt h0 (u*x.c))))
    exact ⟨by simp [R3.times], recover_at h0 hu _, recover_at h0 hu _⟩

end MWLocal

/-! The label is projective at 5 for the first form and at 3 for the second.
The parity is kept separately, so changes at the label prime still have to
preserve the prescribed parity. -/
namespace MWLocal

structure Palette where
  p : ℕ
  parity : R3
  count : ℕ
  data : ℕ
  norms : ℕ

def Palette.color (G : Palette) (i : ℕ) : R3 := triple G.data i
def Palette.accept (G : Palette) (a : ℤ) : Bool := read G.norms 1 (idx G.p a) == 1
def Palette.forbidden (G : Palette) (x : R3) : Bool :=
  x.a % G.p == 0 || (G.p == 5 && (x.b % G.p == 0 || x.c % G.p == 0))

def Oriented (G : Palette) (x : Vec) : Prop := CE 2 (box x) G.parity
def Shaded (G : Palette) (S : Set Vec) : Prop :=
  ∀ x ∈ S, Oriented G x → G.forbidden (box x) = false
def HasColor (G : Palette) (x : Vec) (i : ℕ) : Prop :=
  i < G.count ∧ Oriented G x ∧ Ray G.p (box x) (G.color i)

def someIdx (n : ℕ) (f : ℕ → Bool) : Bool := !(sweep n (fun i => !(f i)))

theorem someIdx_ok {n : ℕ} {f : ℕ → Bool} (e : someIdx n f) : ∃ i<n, f i := by
  by_contra! no
  unfold someIdx sweep at e
  have h : every (fun i => !(f i)) n := by
    clear e
    induction n with
    | zero => rfl
    | succ n ih => rw [every,ih (fun i h => no i (by omega)),Bool.eq_false_iff.mpr (no n (by omega))]; rfl
  rw [h] at e
  contradiction

def paintCheck (D : Form) (G : Palette) : Bool :=
  sweep G.p fun a => sweep G.p fun b => sweep G.p fun c =>
    let x : R3 := ⟨a,b,c⟩
    G.forbidden x || !(G.accept (D.pair x x)) ||
      someIdx G.count (fun i => ray G.p x (G.color i))

variable {G : Palette} {D : Form} {S : Set Vec} {p q : ℤ}
    {x y : Vec} {v u : R3} {A : Sq} {i j : ℕ}

theorem forbid_congr (e : CE G.p u v) : G.forbidden u = G.forbidden v := by
  unfold Palette.forbidden
  rw [e.1.eq,e.2.1.eq,e.2.2.eq]

theorem accept_congr (e : p ≡ q [ZMOD (G.p:ℤ)]) : G.accept p = G.accept q := by
  unfold Palette.accept idx
  rw [e.eq]

theorem paint_ok (hp : 0 < G.p) (hc : paintCheck D G)
    (sm : G.forbidden (box x) = false) (parity : Oriented G x)
    (h : G.accept (D.q x)) : ∃ i, HasColor G x i := by
  let w := box x
  let z : R3 := ⟨idx G.p w.a,idx G.p w.b,idx G.p w.c⟩
  have e : CE G.p z w := ⟨idx_mod hp _,idx_mod hp _,idx_mod hp _⟩
  have nd : D.pair w w = D.q x := by simp [w,Form.pair,Form.q,box];ring
  have f := sweep_ok (sweep_ok (sweep_ok hc (idx_lt hp w.a))
    (idx_lt hp w.b)) (idx_lt hp w.c)
  change (G.forbidden z || !(G.accept (D.pair z z)) ||
    someIdx G.count (fun i => ray G.p z (G.color i))) = true at f
  rw [forbid_congr e,sm,accept_congr (G:=G) (pair_mod D e),nd,h] at f
  have g : someIdx G.count (fun i => ray G.p z (G.color i)) := by simpa using f
  obtain ⟨i,hi,eq⟩ := someIdx_ok g
  exact ⟨i,hi,parity,Ray.left e.symm (ray_ok eq)⟩

theorem Ray.forbid (h : Ray G.p v u) (e : G.forbidden u) : G.forbidden v := by
  obtain ⟨t,e'⟩ := h
  rw [forbid_congr e']
  simp only [Palette.forbidden,R3.times,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,
    ← Int.dvd_iff_emod_eq_zero] at e ⊢
  exact e.imp (fun g => dvd_mul_of_dvd_right g _)
    (fun g => ⟨g.1,g.2.imp (fun a => dvd_mul_of_dvd_right a _)
      (fun a => dvd_mul_of_dvd_right a _)⟩)

theorem mul_cancel_mod {a b : ℤ} (co : IsCoprime q p) (h : p*a ≡ p*b [ZMOD q]) :
    a ≡ b [ZMOD q] := by
  rw [Int.modEq_iff_dvd,← mul_sub] at h
  exact Int.modEq_iff_dvd.mpr (co.dvd_of_dvd_mul_left h)

theorem CE.cancel (co : IsCoprime q p) (h : CE q (u.times p) (v.times p)) :
    CE q u v :=
  ⟨mul_cancel_mod co h.1,mul_cancel_mod co h.2.1,mul_cancel_mod co h.2.2⟩

theorem Takes.orient (e : Takes p A.mat x y) (hx : Oriented G x)
    (co : IsCoprime 2 p)
    (parity : ce 2 (A.val G.parity) (G.parity.times p)) : Oriented G y :=
  CE.cancel co ((e.at_level (show 2 ∣ level by decide)).symm.trans
    ((CE.val hx A).trans (ce_ok parity)))

/-- An output index past the palette means that every successor
would have a forbidden color. -/
def colorStep (G : Palette) (A : Sq) (i j : ℕ) : Bool :=
  let u := A.val (G.color i)
  if j < G.count then ray G.p u (G.color j) else G.forbidden u

theorem colorStep_ok (h : colorStep G A i j)
    (e : Takes p A.mat x y) (hg : (G.p:ℤ) ∣ level) (co : IsCoprime (G.p:ℤ) p)
    (shade : Shaded G S) (hy : y ∈ S) (ori : Oriented G y) (hi : HasColor G x i) :
    HasColor G y j := by
  have hu := e.ray hg co hi.2.2
  unfold colorStep at h
  split at h
  · exact ⟨by assumption,ori,hu.trans (ray_ok h)⟩
  · have := hu.forbid h
    rw [shade y hy ori] at this
    contradiction

end MWLocal

/-! A move reads one token at its own position. It transports all tokens
at every other position. Position zero is the projective label. -/
namespace MWLocal

structure Net where
  g : Palette
  size : ℕ
  plane : ℕ → Plane

def Net.prime (b : Net) (i : ℕ) : ℤ :=
  if i = 0 then b.g.p else (b.plane i).p
def Net.arity (b : Net) (i : ℕ) : ℕ :=
  if i = 0 then b.g.count else (b.plane i).p + 1
def Net.token (b : Net) (x : Vec) (i u : ℕ) : Prop :=
  if i = 0 then HasColor b.g x u else
    u < (b.plane i).p + 1 ∧ Hit (b.plane i).p ((b.plane i).atLine u) (box x)
def Net.alive (b : Net) (S : Set Vec) (x : Vec) : Prop := x ∈ S ∧ Oriented b.g x

structure Arrow where
  a : Sq
  perm : ℕ
  bias : ℕ

def slot (i : ℕ) : ℕ :=
  if i=1 then 17 else if i=2 then 23 else if i=3 then 35 else if i=4 then 59 else 91

def Arrow.send (m : Arrow) (i u : ℕ) := read m.perm 6
  (if i=0 then (if u=63 then 16 else m.bias+u) else slot i+u)
def unitPair (q p : ℤ) : Bool := Nat.gcd q.natAbs p.natAbs == 1
theorem unitPair_ok {p q : ℤ} (e : unitPair q p) : IsCoprime q p :=
  Int.isCoprime_iff_nat_coprime.mpr (beq_iff_eq.mp e)

def Net.tests (b : Net) (m : Arrow) (j : ℕ) : Bool :=
  if j = 0 then sweep b.g.count (fun v => colorStep b.g m.a v (m.send j v))
  else
    let P := b.plane j
    sweep (P.p+1) fun v =>
      let w := m.send j v
      decide (w ≤ P.p) && ray P.p ((P.atLine w).row m.a) (P.atLine v)

def Net.fitsTest (b : Net) (m : Arrow) (i u : ℕ) : Bool :=
  if i = 0 then ce b.g.p (m.a.val (b.g.color u)) ⟨0,0,0⟩
  else kills (b.plane i).p m.a ((b.plane i).atLine u)

def arrowCheck (D : Form) (b : Net) (i u : ℕ) (m : Arrow) : Bool :=
  let p := b.prime i
  decide (0 < p) && decide (p ∣ level) && decide (p ≤ 61) &&
  sim D p m.a && b.fitsTest m i u &&
  unitPair 2 p && ce 2 (m.a.val b.g.parity) (b.g.parity.times p) &&
  sweep b.size (fun j => i == j ||
    (decide (b.prime j ∣ level) && unitPair (b.prime j) p && b.tests m j))

variable {b : Net} {x y : Vec} {m : Arrow} {D : Form} {S : Set Vec}
    {i j u v : ℕ}

theorem Net.bound (h : b.token x i u) : u < b.arity i := by
  by_cases e : i = 0
  · subst i
    exact (show HasColor b.g x u by simpa [token] using h).1
  · simp only [token,arity,if_neg e] at *
    exact h.1

theorem Net.carry (shade : Shaded b.g S) (e : Takes (b.prime i) m.a.mat x y)
    (hy : b.alive S y) (h : b.token x j v)
    (dl : b.prime j ∣ level) (co : IsCoprime (b.prime j) (b.prime i))
    (hcheck : b.tests m j) : b.token y j (m.send j v) := by
  by_cases eq : j = 0
  · subst j
    simp only [prime,token,tests,if_true] at dl co h hcheck ⊢
    exact colorStep_ok (sweep_ok hcheck h.1) e dl co shade hy.1 hy.2 h
  · simp only [prime,token,tests,if_neg eq] at dl co h hcheck ⊢
    obtain ⟨a,c⟩ := (Bool.and_eq_true _ _ |>.mp (sweep_ok hcheck h.1))
    exact ⟨Nat.lt_succ_of_le (of_decide_eq_true a),e.hit dl co h.2 (ray_ok c)⟩

theorem Net.hit (h : b.token x i u) (k : b.fitsTest m i u) :
    Fits (b.prime i) m.a.mat x := by
  by_cases eq : i = 0
  · subst i; simp only [token,fitsTest,prime,if_true] at *
    exact ray_fits h.2.2 k
  · simp only [token,fitsTest,prime,if_neg eq] at *
    exact hit_fits h.2 k

def Valid (D : Form) (b : Net) (S : Set Vec) (i u : ℕ) (m : Arrow) : Prop :=
  Allowed (b.prime i) ∧ Similar D (b.prime i) m.a.mat ∧
    ∀ x, b.alive S x → b.token x i u →
      Fits (b.prime i) m.a.mat x ∧
      ∀ y ∈ S, Takes (b.prime i) m.a.mat x y →
        b.alive S y ∧ ∀ j < b.size, j ≠ i → ∀ v, b.token x j v → b.token y j (m.send j v)

theorem arrow_ok (h : arrowCheck D b i u m) (shade : Shaded b.g S) : Valid D b S i u m := by
  simp only [arrowCheck,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨lo,div⟩,hi⟩,iso⟩,fit⟩,unit⟩,par⟩,other⟩ := h
  refine ⟨⟨lo,div,hi⟩,sim_ok iso,?_⟩
  intro x hx use
  refine ⟨Net.hit use fit,?_⟩
  intro y hy e
  have live : b.alive S y := ⟨hy,e.orient hx.2 (unitPair_ok unit) par⟩
  refine ⟨live,?_⟩
  intro j hj neq v hv
  have r := sweep_ok other hj
  simp only [Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at r
  obtain ⟨⟨d,co⟩,check⟩ := r.resolve_left (Ne.symm neq)
  exact Net.carry shade e live hv d (unitPair_ok co) check

structure Atlas where
  b : Net
  D : Form
  options : ℕ → ℕ
  edge : ℕ → ℕ → ℕ → Arrow

def atlasCheck (t : Atlas) : Bool :=
  sweep t.b.size fun i => sweep (t.b.arity i) fun u => sweep (t.options i) fun a =>
    arrowCheck t.D t.b i u (t.edge i u a)

theorem atlas_ok {t : Atlas} {a : ℕ} (h : atlasCheck t) (shade : Shaded t.b.g S)
    (hi : i<t.b.size) (hu : u<t.b.arity i) (ha : a<t.options i) :
    Valid t.D t.b S i u (t.edge i u a) :=
  arrow_ok (sweep_ok (sweep_ok (sweep_ok h hi) hu) ha) shade

end MWLocal

namespace MWLocal

def p1_3 : Plane := ⟨3, 0x82041081081041041, 0x21⟩
set_option maxHeartbeats 9000000 in
theorem coverage1_3 (x : R3) (h : ¬ (3 ∣ x.a ∧ 3 ∣ x.b ∧ 3 ∣ x.c)) :
    p1_3.offers x (p1_3.need ((⟨1,1,5⟩ : Form).pair x x)) := by
  apply plane_ok (proofs := 0xc00810000030020400010000c20800c1000) _ (by decide) h
  decide +kernel

def p2_5 : Plane := ⟨5, 0x44044101003040081041044041, 0xa1⟩
set_option maxHeartbeats 9000000 in
theorem coverage2_5 (x : R3) (h : ¬ (5 ∣ x.a ∧ 5 ∣ x.b ∧ 5 ∣ x.c)) :
    p2_5.offers x (p2_5.need ((⟨1,2,3⟩ : Form).pair x x)) := by
  apply plane_ok (proofs := 0xc21010000001400000000050040000400c01031430c1003102080081142002000001000000144141000000100000) _ (by decide) h
  decide +kernel

def p1_11 : Plane := ⟨11, 0x20a0432812880412011c70441c11c40441012830410c1201043041, 0x22a021⟩
set_option maxHeartbeats 9000000 in
theorem coverage1_11 (x : R3) (h : ¬ (11 ∣ x.a ∧ 11 ∣ x.b ∧ 11 ∣ x.c)) :
    p1_11.offers x (p1_11.need ((⟨1,1,5⟩ : Form).pair x x)) := by
  apply plane_ok (proofs := 0x1c40002422c000000028120300018500000010300b20600000024700a1420000402840000002411831c22000000002c50000090000800002872c60000c10000081441412c80000070000000060002891000c20002851c30002012400001822c40000000001c02450002c22830002041810000002c70810000050000000040000c02862480030002880001401010002c90000021c61800000002c32442052820000001c10000002460011020000001430002070002ca2020001842800000002c11c5000243000) _ (by decide) h
  decide +kernel

def p1_41 : Plane := ⟨41, 0x7a804ba018e70469c15660549819e30428c16e204e88102006878105e0626c11db05a6813da0665410d50665010d405a3c13cf0623811ce0682c104b0402416c704e1c19c60421815430540c18c204608178104b041800049001801009040, 0x28a0a80088a22002a0a29⟩
set_option maxHeartbeats 9000000 in
theorem coverage1_41 (x : R3) (h : ¬ (41 ∣ x.a ∧ 41 ∣ x.b ∧ 41 ∣ x.c)) :
    p1_41.offers x (p1_41.need ((⟨1,1,5⟩ : Form).pair x x)) := by
  apply plane_ok (proofs := 0x7ce6937118ca0000009095d600000100078f0000009c6a4400000000000080d84c000000000000a0598700000075000000000061594800000088b6d26540c20000000004480000005c795b0c04d00297590000000000008e134a0009d699500030b8a000000000000079a02850f08191c60600000048900000000014400044c000a200000270000004c36c80000006569632850000007800003c64070007410000002c4922695000000709502000000026000a6100048d0006170000000000000005867989933c30008c46ca000641000848000000a0d025024a4c00000080900068000070b8850004029d475754700000000000000049154c490000745801000a538c72830000000000006d89190000000009c900000098800000000095a7170000000000002c2886a1400084078400044f58d0000000000004809e34ca000a1590300000000040900085d6d90000001855cd60c1c400000071a81e0003c8000000000942a5600050b9a244100000000000000002390a0004c68122440009830000000005c000079500064fa5b000000000000a1c6900007560006010000000009c200020585150700094b02200034c889000a657930005cf0004851c30000000000000210000000009d95816cc70d54099a000000000020000000000000182444000610000754a240008c82ca60d0004cb9e240800081d000943481000a160000000000000001847190000006da1c5000000000000000a5500044090200085e0003c99a350a0005cc0007c17d37c47c67d67cb89f7d87c399f7c87d285fa5f95f7d07dc7dd7cc7d97da7cd7de7db7cf91fa1f81f7d17c99df7c27d78df7ca7d57c77c57d47c001fa1354d0000000000000008002c388700078500048f7180009c800000091a9590000009890006d74500007440008c628284100000000000000058ca5400001e0009cf00000000000000054300000084b89c904000a121803096970000006583481c1a510009458db80a00000058200000000000000099000001d513505000346000000000000910803a5d99c5c90000002c18950006920000000000006510008d62800000006089dba1e84294f0000000000003070004c4000000914000000a172410000007030008470000000000009c568c58b8907927518cf54a64d9840000000000008060006c2000000200a580000009530000000009d850094d00000001c00078380458f0000000000006860000008d1a0aa4b89200000064700000000000055084574200001b00000090c4c1997000248000746000594705a4800000060396100098000000001a8cc44a00000000000000000048b88d0190000009c10009205c2000000a096c455300078700040f00000071500050d000000000a030008102078dd68a9d195800000000014110000000000091799264b89e24684f000a420000000004cc0006d60000000009dc0000000000005040000008438d5281000691000306000a5e5c890f000000950609a1d0003470006520002c08968020000004c500000000000099b0006c6a4100000000078d8d43ca1430005d181a9a40000000005490000000000000000005880000000009e585961200010240b89374c000000000a007070000000006d08d774a000900854443000689000a079cc00000058400000000000000000054500000098da4600064800048281394100078b89870f0000000009232840180006c900044d000503696000000a604060007400000000000000000000000007810003c7a210000006554c200048c0007080000172c59629e62c8a2201600095100085b00068361400000030599e0003c10000000000000000000000004000009dd3440000005d364200081c000912000015a632891c600000079154b88f00020168d6c30009540009c4807000000a18000000000000000000a5700000084698500091300070264c2400008d058a75200000000099114000000000085068b89da430006d550c2060000000009570000000000000000009180000000002474cd716000a028de64a80f0000000001019d2000487000000000000a1a0000003435cb8800006d40009a00004059157480000007899563c40009e10007130008c160a302000000a590000000000004460000000005d200085a00000000010300078c9e43cb8946c7589000000000a40a010000000005487068d340a9a574d00014200000000081900061100000000000098f000698a5290500000058334900018100000001480b89b0000000000000000008dc84a0130000001c0000308542000000944a116570009d000079d000587681849000000012000403a0c7580000000000009940000006cb8848c570a0000009d3000000000000797a4d3c20000110000008086405460009640006880000005449400000004830009cd000000000000a478148d878a7106cf74b897853a0600000000000098c000442000000901585000000649000000a5a0009a10000000000007883033c54869550000008c05ca0007140000000000006d300060b8810000009164474043427490000000000009e0000a190000100007470000000000000005c30000008cd48aa080007049819605540000005939219c06c5000a4944b88c00000060200000000000000078600000f6996448570000000000000003018c39ca000a5000075c5920009070000005084c900000094600055179b000a0f00098b88234000000000000000081868500038064ea0e98e60e8ce38a58e38338690e70e38d38538978e48e3ce80e4ce50e84e40e44e74e38838438c6ce94e38738254e38b88e5ce9cea4e68e38100e8560008d928791e0003cc000243700000604000000000000000a264d2000000511a670000000000000005c50006c120200040d00095d2c689a00081500094a000245650000755000a5c9c300000000000000d0000000004c76008118525c150600000000000c000000000000982a1b00079600068f20400090b8e200000b88800099970ca250001830000000005410005d000075344500000000000048479400060f0005800000000001c2000a646cd9da0008c900a0008600000000007012c78990005c420300000000095e0003cd4d1000000a66855816a2700000051240c00091d0000000002426050008da2866c000000000000081779c000a4f3000006459cb8830000000000005914c80000000009470000009060000000005095520000000000008c298a684000341a1000075b858000000000000000000998590646743000a0b8910004c000090d00000084400900880500000094c0005010008d2a4a00078268754f9d700000000000000071b00081b0003040000070000006439110000006132c9a6200000040100099d9de0003c0000000a232885d400000095268200000000600034500085c00059500000000091b0000009d54490c17990054cf00000000000034b8a10006075c60008e030a00000000000051000475a08048899600000095c000000000a6874f94980c0000006d19860000030006530000005d5a040000000000008cb88a000000000000a456160000006940000020009c771200000084d908790040) _ (by decide) h
  decide +kernel

end MWLocal

namespace MWLocal

def p1_23 : Plane := ⟨23, 0x3d504854145404650131304b4c151104344154f0423c14cc0443014cb0442c154804220150604318130404b1014430460c13c2048081, 0x2a88a0a08801⟩
set_option maxHeartbeats 9000000 in
theorem coverage1_23 (x : R3) (h : ¬ (23 ∣ x.a ∧ 23 ∣ x.b ∧ 23 ∣ x.c)) :
    p1_23.offers x (p1_23.need ((⟨1,1,5⟩ : Form).pair x x)) := by
  apply plane_ok (proofs := 0x44630b3c80005c00004850000005035420000004c400058100038934a40700000000000030100000018454f20358a4d00000004915cb24250e1c50000003400000000000000003c220651200000001714100044b40a00010001600000055324738300000034c3855c64cd0000000150002c044300000000000040228100001400000048c5873c424800008000058938b50d44400000000001301200000000040554c3ca5c80000c10001c60002c700048155100000024538d5830000005c23cc2040000005104c00002860000002820000114c70000005d40000003c13083493800000005950000004860100002c31445d100000054a0003c72003040000004834c200000034524138600050b00000059000040000f48800058c0002855070000000000000000005462c40005cd0004c900e4410c224438c5500004c10000000000002875825c32c60000000000004800005113cd2050003430000000004095ce00000050448b1811c04ca54500000058f44800000000030200000055200000d00014040b0002463820000003c320700044a10100000c0005130005d600010300000b00059334600040f50800000054944e0003075d200000a00014200004054b0000000003c62010000004823445d05913054c300000024038700000000050a00048f2881830005c500000000000044c50054140d0000000000005840001c22c94ce0005860093840002800004cc44200000000000000000040348d0002c10003c50085c75541c100000030300044958e48a0000005445050000004cb5cf40800034200000018000050c0000074450000000810000005c938a3cb5880000000c000000040400600054d4d200044d0005c41c30000004cf2c854000000050128948e00000018258500040c0000000005940003c03482c24870000000000050040000000004c62833093810005d50004504c84012c500000000300058d5470000000000005065cc0000020000002844404893ce00000050940e1020000000015d300034730600059200000000014344f5480000002ca0000005ca00000049024354e3001850000001c434150f2024d100000058b0000000000004c558050200030a0004060000003c938800000044700034b0005435c1484000000) _ (by decide) h
  decide +kernel

def p1_31 : Plane := ⟨31, 0x49b04d6c165a04668169904564151704b5c15d404850145304e4c16d20444814d104c4414ce04c3816cd04434144c04e3015cb0482c150804b20168604518164504614148404d101, 0x28a2a8088a802081⟩
set_option maxHeartbeats 9000000 in
theorem coverage1_31 (x : R3) (h : ¬ (31 ∣ x.a ∧ 31 ∣ x.b ∧ 31 ∣ x.c)) :
    p1_31.offers x (p1_31.need ((⟨1,1,5⟩ : Form).pair x x)) := by
  apply plane_ok (proofs := 0x40f68574200050b0000004cc6465c87810000007c058960748d00000054a0007036c444e0000000000007057d934b0001810000000004090006c35130005cf00000058e0005526820004480000000001c000030a7987440005d300000050440a00070700020060f00000000034279a7db30300000000064e24100074600044b5450000005920007900000005490003cc00008164469200058670a00000000000074b5c70006d36050c000038d0005080000007d10000003c261100068d5c00000000004cb00075501f20400000024501e71400048a0000000005816cc0006503830001c648838b00078300001d5910000000005011c500000060c64d0000001845400000000005d001c0007c20003ca4c96da00000050064c01b38a1850000007c35d14890000000000000000004c85907820000001c43cb01a60d54100000075c00058500000054770878d6130006ce0000000002814424032c000000000068f0006527cc7495060000005c40000000000004840000000007c90002c200001971054c3866d66973c750d7510180002830007880000000004c500000004060b3065c200000000000040400079468800074f4800000004c170e0006c97d500044500000000000058334764a0000005090c17d000069374a0003cd5870000006040000000000006450000005c638c00070b6d200079108054800000075a00000000048f6550000171830003000007850002892c80007c40003410001c20160006144ce00000000071b4507cf0002076d17166010002c50000000000000000154c348201400000000000000028400064075769024600078e34c0000003850130000000004406d424270d0006570007c778600061600074c2036954010000000000123c40000002ca65478400018200000048e28830100000001100075b00000071a0000100000003402c94cf0000001c30007c56155d600034300000024000054474700000060e7da59300040b44a0005d279b64f00000070650500020100000030200000000075300000079700068b64300000040610134800054e50f0003091404470000006026ca0007d600000071200000028768000071800000040c5947d200000000f00014300000010200000e0000007935d544d0000007590006c12c62480000006d000d00000000078f2857174c20002470006416000002060004837562c47ce00000000000c6910000005544410006563c52027c60006d500000000000000000b74d70c00a0000000000000006940007872433846170004004d210300000000044c2c70000097580007920006c00005d45950006810007d300071900800028640d0000000001423ce0005ca7dd3810003445030004d16480000006860000000000006c70000006094900005423050003c079c58b00000054661270900000000000068e00028058400044378c0000007cd4020005c52c10006cf00000000000074865350700000000068c0000000005c100071500000738248b6102052446514ca3c30060007540005800000000006cd0000007de0006c800000064b5824c03460004050000000007d470f74e7950000000004440003074815c360a00000068900000000000078a4870055106d80000007413c95cc00000000000000000058d3887000000006995510044c67cb0000000c258c5500007400000033c80000000007ca6d90000004864c700000069878b0000000003890020007010005115cd1440007113c60004c478900000000054d0002c30016960000006d700028200050c0000000007c84850003877500006583800000005cb0004910007dc6873040006085020000000000005436490003456c679d0004d000058a0000003c100034900000068a50e0006420007964460000000007131001417520000000004077d700060300054f6cb0000003080006c21c15530007d80000000005ce00074534a00044900000040800030b70400058f0000000007990005121806830000000000005887436c500048c00000054b78040e64700000060644f7c150a0000004cd0006847025c9000000000000) _ (by decide) h
  decide +kernel

def p2_11 : Plane := ⟨11, 0x4904a24114604618114504614104204a0810c00480010c1008040, 0x80a89⟩
set_option maxHeartbeats 9000000 in
theorem coverage2_11 (x : R3) (h : ¬ (11 ∣ x.a ∧ 11 ∣ x.b ∧ 11 ∣ x.c)) :
    p2_11.offers x (p2_11.need ((⟨1,2,3⟩ : Form).pair x x)) := by
  apply plane_ok (proofs := 0x2072850000010000000000002c42460c22040002c60c000000008128700024500000000010118300b00a1c21400000002482400000002831841c52c20000002010000002890001431c01811020002c80000000001410091c30000001820081000002ca0002c00072430000002020062810001440001c40002c32412002820001850000001c10000001032882c91420000001800000000002802030050042422c10000001c62860002050c10000000802440002c70002c5206000003000000002000247284040) _ (by decide) h
  decide +kernel

def p2_23 : Plane := ⟨23, 0x4550465411d405050125304e4c13d104844134f04a3c10cc0543010cb0542c134804a2013c604818124404e1011c30500c1442046081, 0x2a88a0a08801⟩
set_option maxHeartbeats 9000000 in
theorem coverage2_23 (x : R3) (h : ¬ (23 ∣ x.a ∧ 23 ∣ x.b ∧ 23 ∣ x.c)) :
    p2_23.offers x (p2_23.need ((⟨1,2,3⟩ : Form).pair x x)) := by
  apply plane_ok (proofs := 0x48534a4070005035c00003c800000038900058154200044630b4c400000000000049124334100050f0001840000005ca58b0000001c500054e0003002024d000000055300001738200000044a00000020710014124600000040b0000003c301600051234c0000002804cc5870000000153c50004024430003840140000005c648d2c100000024838b0000000000c140501350c0005c900000058800054d0124440800000000003ca1c65105c22050002c60000000000004c038d3cc4810000000000002870002445835510000003c00000110005953490002c24860000004c72830003085d40000100003810001440000003440000002014833875d150a00000054b5903c64c22400000003050000000005cc00050748900f2840000004000000000000004410000002c500e4c854600058d0c248028600055038c0005820002040000000000002450005c30003cd5110002c74c10004494cb0000000000001815cf30300054550400034258e1c000000000000048a40800000038300000051344b00014000000d24720600c00010100040a5520000003c20005d600054800000014234700059300000b44f40e00a0005d20003061030000005090000403c73450000000000005d024154a0004c348200050b20059100000000000030438600058440c00018328800050000048e0000000000004cf0005410002c91c200044d5c50002810004423c400948c0000005860000000000005c70000004cd0083854030002c055400000048b0000005ce5444481c130200000034318040950558f0000004ca0000000000005890000070000c03cb00050d40400000044554c00038a0810000060005c80004d21825014ce00040d0000000000005852c82895c400000000000044c00048f5401c30003480000000005d54c60052820003c10000003800002c300448759400000000030945000000058c2854400000000034c90005065470004880020000004012c45cd0000003ce14300000150800000030700000044e5925d340f0000003460000005490000001022ca0001c454f5cb0002420004900000003013400000004d100020300058a50e18500000000000040658048400038834b00054300000050200030a3c90004c55c1447000000000) _ (by decide) h
  decide +kernel

def p2_31 : Plane := ⟨31, 0x2db0546c145a04e68125905664115705a5c17540425014d304c4c105205e4810d105c4410ce05c38104d05e3414cc04c30174b0422c114805a20124605618144504e1412c4054101, 0x28a2a8088a802081⟩
set_option maxHeartbeats 9000000 in
theorem coverage2_31 (x : R3) (h : ¬ (31 ∣ x.a ∧ 31 ∣ x.b ∧ 31 ∣ x.c)) :
    p2_31.offers x (p2_31.need ((⟨1,2,3⟩ : Form).pair x x)) := by
  apply plane_ok (proofs := 0x54a00000000000078174200000058968500048d60740f44e6464cc0006c45c80000007037c000000000000050b00000000000074444958f0007990000001c130a6825130000005526c334b1800000007d80005ce40870500000000000000079a7065d220134200000060e00040a00000000050454500000000044b00064f0000003032405937477db0000000c00000007d16450003cc0006d370a0000000005c754850958600000000074b69200038d00060479000000008100000000000000000024458038348a01f68d6100007550000007140006516cc01e4cb3c25c12050000000000000001c600064c5d14c800000001d3ca0000000000005401857837c21c450100000000000038b01c00000048959060d0006da0000001c500000000038a00078200001b5415d048860c64d4c959150001a0007c30003cb00000000018400000075c61244278d00000028170958468f0005460000000000000000000000005070006ce5c57482c00000007cc4036530000006d77c800028338700000000054c0004c501971000000075101848400050d0000000003c62c200078969600004044500000060a0004800003467d574f0005c36c800000000000068958200070e7943070004c100064b00000040400000000074a00038c0006935495876440000800000007d07910000000c10006055c65086d20003cd00070b00000000001728800071b18200061500000078548f0003410000000000003000004ce7c40000006540001c375a0002c90164502844c300078e0000156410000000007172070000006d16900000002467560000000006000140007cf0004822c534c4017c60000006950000000002436160003c474c00001301200070d3850006572020000000006d40000007874402ca2c800048e65534075b0007c50000000000000000111c218301000000000000000078400071a3016144cf0002895d670740b5440000000000003020005d320000060f7da00000079b64e00024159200034300000000000050544a74600064254e68b0000000000007120003497960004461010000001404070007d73080007530000000000006ca50f60300059500040c2c77931430006c100000000000000000f71975800e0000000000000006800001027d228644d0005d42487ce6010000002c400000000075720600069148300000d00c0004c26d000024771600000000028500000064078f55469474d00040000000b7c70000000002426560000003c538400000061720300000000078600a00044100070c6d54d20095940001427180002c60000006c044c0007d300000000000079200040d6810000002870007591030005d50083ce0000005030004900003445cb64868700079c0000003813c00000007dd0006c660958a3050004d10005420000000006cf00000050600078c0006132c14430007495850000000000005c47080004022806520007cd00054700000068e00000024558100075465000000000048b0006cd0073820000003c300668c0004ca0000000006117150005c02040007de30670f4c00000007d45c268844400060b00000000000000000000000064a0004056c958379500000048174e3470000000006d90000000005100007000000057cb38958c4864c75cd3c878a0040007410005510000000006980000000c20004873c958d00000000351100000000000078b6d87407016997ca0000000000005500020000005cc3884c600014400000000000000069778875050c0014c43860002c30000002820003c748500054d7117c96d600000000000000065879d0000003c16c700049100034550200000000064958b5ca6080000000005433040004d00006863800000007dc0000001006023097d671300000040600050e00000000068a6cb00000000054f0004470000007527973486431410000000000000006835cf4480001c00000007d951270434a00000030b74555379800000018100040958e6c20000000000004cd0000000000006066c500000040e74300050a7805c95887c154b00070244f00000068464700000000000048c000) _ (by decide) h
  decide +kernel

def p2_41 : Plane := ⟨41, 0x5e8052a015670549c176604c9811e30628c186204888102005178161e0656c111b04968181a05f54129505f5012940493c180f06538110e0512c160b0402418470481c11c606218174304c0c15420540815c10520412c005e0012c101e040, 0x28a0a80088a22002a0a29⟩
set_option maxHeartbeats 9000000 in
theorem coverage2_41 (x : R3) (h : ¬ (41 ∣ x.a ∧ 41 ∣ x.b ∧ 41 ∣ x.c)) :
    p2_41.offers x (p2_41.need ((⟨1,2,3⟩ : Form).pair x x)) := by
  apply plane_ok (proofs := 0x7ce0006150009878ca84c00000078f909000693000000001a446d2000000000000000000711a0500000000065400094875000000080d88b9c60005d60000c28e060650f0000009d644900002900034b00000091b0c000000000000079a75900000000000008195c00000030a0000280004889950000004d05c78a1144000000708922000406a206960000277810000000005032c548d00000000000000000044c2844c2000000000740026000655a613c70009636c90000006170007970006400000250000008845860000008089d3403000000a4c00070a6cb000a0d0000003c29948490000005478c5000000024000681000758000491000a530006d700000074500000000000058c00088628395944f9c980000000084198849091a2c28c700054d000000000000784000000718000a140000000000000000000005cc4813c900050a00000071aa1690385d0001849a20000009e31c500081e942a556d90000004cb00040844060d00000000000000000069020400000090a0000005c0000851a5b0000000009837960230004c70000005060000227559c2000000000a1c81200060100000094b00000024564f34c000000000021a2570d7930000005d09998c80004851c30000005810000000000005400000001824440008899da60f0000007546cca640200000000002ca00081d44100050b0009a30000000001c45cd0000009430000006da409a56a153c871900000090200000060c1850000000009e20004ca00048085e0000007db8df99fa5f7c57da7c781f7c97cb7dd7c07cf7d77c391f7d47cd7d57d17d27d67cc7d395f7c27d87d07c17de7ca7c885f7c67d97c4a1f9df89f7dc01f9c800088748f000919000000000000000a130008012c371754c00000074478500000058d6d8282840000a5400000000000000095a0004508c60009890001800000009449d000000089b00000030801ea5100054300000065700080b84a000698000000582000a1201d3490000008dc00000098f9050000001c1513000000a1e0003060000000009dc0006925058959508432800000000005c96080000000002c180290f8d64c465100099b000000000347000a5d00000000064d00000000000075100000084624154a0009c40006c300091388fa18000000a578d095400070200098500058b20080700000079200000000000068c00000001c8450004c0a4a90d00054f0000000006460007430009d88d200000000000089199700078200068700000000059000094ca0b50100080401b00024848a000960000000000554000000a080000008cd00060301a7860007059809c16c40007470195c200088c000000a4900000059300000000092100044b40f00000000068b6d51010008de810000000000958000a4399100000050d2072464cc0000009d2a0200091700000000084f89d00014071664a000000000000a1d0008d50000000000006522c04c560999c00000080330700091000000000000094f0003468420000009db5c8504281691000000000000896000a5e0005498940000000000000009a461174c0006c70003cb103000a0100000085981a000000a4000014240a00070600078d5d29e50000000000000008d358800058594100098c70f000898a4768800000000000085448300000000074b00000078a000000000442813000000000000649a068d70006d09cd00090054400000044d656407018000000a210000000009627800004c30002850006c80000007090002c4000502000741923000000000a600000000173c669548c0009e600085b6139de016000000344000000000289401000643000a62000911000000952000a230006820003c02c800000000030500000001599d5d481c0001c6a5824000080675200058a9c591400000000000068d7030000000008cf0000008900000000006c264c00000000000095398454b000791847000201a1700095768a0000000000000002066d680f0009d10008dda030001000000004cd50c000000141000a4289e00099200085071524700000000000000064b9180003c40005cb0000000000007138c1a599564860000003039e00007880000000000007490009a1342000000447915a1a8806d400000000000060a0004050000000000008d45d1a0000040b78c0000000005890001436c600000085a9e49a581900000070710200054800000000074d3ca000a4161289300000000000089c00030900000000069700000090400000084b000583014990000a521811c0a110009cf01354200080a0000009450000006580000000003480008db79d000012a4d0006418858480007570000000009930003c300058770b0000000000006ca5460004020009d40000000007980008098c4680000a0c0110009648530000000000006cf00000098d940897000a0700044300064874a58400000054578b689000482000a460008d89019cc0000007100000000000008140000000004040009a0000000000487000714a5a5ca7893438810000000009559160000000008c030274860ba196d30004460000000009e10003c5000000000981000000a0978700000044a0000009200106c50005c30000005530008cc88d00059400000060200070400f96100000048b000000746a480000009c06999070009ca75c0004c80000000000000006440003008c3552817000000a0fa5000000085859188234100068500000000000000050900079b98b00094600044e38b386385a4e50e9ce38c94e8ce3ce38174e54e38338868e84e5ce6ce70e60e80e64e38938258e78e38040e88e90e38d98e4cea0e38438738a48e00e0003cc6c00008da0002c6000000000a2785500000024300000051195e6055c491d4d2000000202000000816a6600000000028700089900070140d00000000000000000d2448526500000007954c690b000a5c9c30000006000000000000005c1000000982a1b00094a50775600000068f81120500c0000000008e2794a240000008880000005410006cd44500000000018361000b0009d900000099a00000a5cf1c200000000048470c0005800000008c9000000a6575386000000000000000081570095d00089a0000005126042033cd000a262860000002c7a6700040c2425c54d10000008d900091e6c1856000000000000000000000645000551000000a4f00000000000081800098a8834c975b94730100000034090679c5088c29cb000857000000000000a100000005920006840000000005500004c1000009000000a0a99800000090c6477830000008050008928d100084400000074268694d0000009d7a4b00000000800050000058f00071b00000091228800099e304614000007400000000000683a6385c00000000000000000081ba226420000000003c10060005d33459dd0002c995100000059530b99675a00000060795b0000050008e10000004480c10000000000005104cf0000000000000804890000008a000000400091c5c60000007999d534aa680009c700061684d8cb00000065371200074f000000003a04949000000000000000000908a450020000007900006d169400000088a80c5d5000986000040) _ (by decide) h
  decide +kernel

end MWLocal

/-! Changes of signs and permutations of equal coefficients.
Each change used here is checked as a move of denominator one. -/
namespace MWLocal

structure Changes where
  n : ℕ
  act : ℕ → Arrow

def checkAuto (t : Atlas) (m : Arrow) : Bool :=
  sim t.D 1 m.a && ce 2 (m.a.val t.b.g.parity) t.b.g.parity &&
    sweep t.b.size (fun j => decide (t.b.prime j ∣ level) && t.b.tests m j)

def checkChanges (t : Atlas) (g : Changes) : Bool :=
  sweep g.n (fun i => checkAuto t (g.act i))

variable {b : Net} {x y : Vec} {m : Arrow} {t : Atlas} {S : Set Vec} {g : Changes}
    {i j u v : ℕ}

theorem auto_ok (h : checkAuto t m) (shade : Shaded t.b.g S)
    (no : ¬ Exit t.D S) (hx : t.b.alive S x) :
    ∃ y, t.b.alive S y ∧ ∀ j < t.b.size, ∀ v, t.b.token x j v → t.b.token y j (m.send j v) := by
  simp only [checkAuto,Bool.and_eq_true] at h
  obtain ⟨⟨iso,par⟩,other⟩ := h
  obtain ⟨y,hy,e⟩ := successor no (show Allowed 1 by unfold Allowed;decide)
    (sim_ok iso) hx.1 (fun _ => one_dvd _)
  have ori : Oriented t.b.g y :=
    e.orient hx.2 isCoprime_one_right (by simpa [R3.times] using par)
  refine ⟨y,⟨hy,ori⟩,?_⟩
  intro k hk a ha
  have hh := sweep_ok other hk
  simp only [Bool.and_eq_true,decide_eq_true_eq] at hh
  obtain ⟨dv,chk⟩ := hh
  by_cases eq : k = 0
  · subst k
    simp only [Net.prime,Net.token,Net.tests, if_true] at dv chk ha ⊢
    exact colorStep_ok (sweep_ok chk ha.1) e dv isCoprime_one_right shade hy ori ha
  · simp only [Net.prime,Net.token,Net.tests, if_neg eq] at dv chk ha ⊢
    obtain ⟨a,c⟩ := (Bool.and_eq_true _ _ |>.mp (sweep_ok chk ha.1))
    exact ⟨Nat.lt_succ_of_le (of_decide_eq_true a),e.hit dv isCoprime_one_right ha.2 (ray_ok c)⟩

def Net.own (b : Net) (x : Vec) (a : ℕ) : Prop :=
  a/64 < b.size ∧ b.token x (a/64) (a%64)
def Arrow.push (m : Arrow) (a : ℕ) := 64*(a/64) + m.send (a/64) (a%64)

theorem Arrow.small (m : Arrow) (i u : ℕ) : m.send i u < 64 :=
  Nat.mod_lt _ (show 0 < (1:ℕ) <<< 6 by decide)

theorem own_mk {a : ℕ} (ha : a < 64) (hi : i < b.size) (h : b.token x i a) :
    b.own x (64*i+a) := by
  have e : (64*i+a)/64=i := by omega
  have f : (64*i+a)%64=a := by omega
  exact (show b.own x (64*i+a) from by simp only [Net.own,e,f]; exact ⟨hi,h⟩)

theorem change_ok (h : checkChanges t g) (shade : Shaded t.b.g S)
    (no : ¬ Exit t.D S) (hx : t.b.alive S x) (hi : i < g.n) :
    ∃ y, t.b.alive S y ∧ ∀ z, t.b.own x z → t.b.own y ((g.act i).push z) := by
  obtain ⟨y,hy,tr⟩ := auto_ok (sweep_ok h hi) shade no hx
  exact ⟨y,hy,fun z hz => own_mk (Arrow.small _ _ _) hz.1 (tr _ hz.1 _ hz.2)⟩

theorem Valid.next {D : Form} (h : Valid D b S i u m)
    (hx : b.alive S x) (src : b.token x i u)
    (hy : y ∈ S) (e : Takes (b.prime i) m.a.mat x y) :
    b.alive S y ∧ ∀ z, z/64 ≠ i → b.own x z → b.own y (m.push z) := by
  obtain ⟨alive,tr⟩ := (h.2.2 x hx src).2 y hy e
  exact ⟨alive,fun z ne hz => own_mk (Arrow.small _ _ _) hz.1 (tr _ hz.1 ne _ hz.2)⟩

end MWLocal

/-! A word lists simultaneous incidence requirements.
A letter is the number 64*i+v for a token v at position i.
Masks are an efficient way to test that all letters have been supplied. -/
namespace MWLocal

def letter (w i : ℕ) := read (w >>> 4) 9 i
def single (z : ℕ) : ℕ := 1 <<< z
def collect (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => collect f n ||| f n
def emit (w : ℕ) (f : ℕ → ℕ) : ℕ := collect (fun j => f (letter w j)) (w%16)
def mask (w : ℕ) := emit w single
def includes (s w : ℕ) : Bool := sweep (w%16) (fun j => s.testBit (letter w j))

def Net.has (b : Net) (x : Vec) (w : ℕ) : Prop :=
  ∀ j < w%16, b.own x (letter w j)
def Net.sound (b : Net) (x : Vec) (s : ℕ) : Prop :=
  ∀ z : ℕ, s.testBit z → b.own x z
def Net.excludes (b : Net) (S : Set Vec) (w : ℕ) : Prop :=
  ∀ x, b.alive S x → b.has x w → False

variable {b : Net} {x y : Vec} {S : Set Vec} {s w a n z : ℕ}

theorem no_bit (b : Net) (x : Vec) : b.sound x 0 := by
  intro i h
  simp at h

theorem one_bit (h : b.own x z) : b.sound x (single z) := by
  intro i hi
  have : z=i := by simpa [single,Nat.shiftLeft_eq,Nat.testBit_two_pow] using hi
  rwa [← this]

theorem Net.sound.join (h : b.sound x s) (g : b.sound x a) : b.sound x (s ||| a) := by
  intro i hi
  rw [Nat.testBit_or,Bool.or_eq_true] at hi
  exact hi.elim (h _) (g _)

theorem collect_ok {f : ℕ → ℕ} (h : ∀ i<n, b.sound x (f i)) :
    b.sound x (collect f n) := by
  induction n with
  | zero => exact no_bit _ _
  | succ n ih =>
    rw [collect]
    exact (ih (fun i g => h _ (by omega))).join (h n (by omega))

theorem Net.has.emit_ok {f : ℕ → ℕ} (h : b.has x w)
    (e : ∀ u, b.own x u → b.sound y (f u)) : b.sound y (emit w f) :=
  collect_ok fun i hi => e _ (h i hi)

theorem Net.has.bits (h : b.has x w) : b.sound x (mask w) :=
  h.emit_ok (fun _ u => one_bit u)

theorem Net.sound.select (h : b.sound x s) (k : includes s w) : b.has x w :=
  fun _ hi => h _ (sweep_ok k hi)

structure Trial where
  t : Atlas
  g : Changes
  req : ℕ
  width : ℕ

def Trial.need (r : Trial) (i : ℕ) := read r.req 2 i

def Trial.canSkip (r : Trial) (i e : ℕ) : Bool :=
  decide (i < r.t.b.size) && decide (0 < r.need i) && (e == 63 || decide (2 ≤ r.need i))

def Supply (r : Trial) (S : Set Vec) : Prop :=
  ∀ x, r.t.b.alive S x → ∀ i e, r.canSkip i e →
    ∃ v < r.t.b.arity i, v < 63 ∧ v ≠ e ∧ r.t.b.token x i v

structure Context (r : Trial) (S : Set Vec) : Prop where
  valid : atlasCheck r.t
  group : checkChanges r.t r.g
  shade : Shaded r.t.b.g S
  no : ¬ Exit r.t.D S
  get : Supply r S

/-- A reference packs the index of a strictly earlier exclusion
and a signed permutation from its symmetry group. -/
def Claims (r : Trial) (S : Set Vec) (words : ℕ → ℕ) (n : ℕ) : Prop :=
  ∀ i < n, r.t.b.excludes S (words i)

def link (r : Trial) (words : ℕ → ℕ) (n ref : ℕ) (give : Arrow → ℕ) : Bool :=
  let g := ref % r.g.n
  let k := ref / r.g.n
  decide (k < n) && decide (g < r.g.n) && includes (give (r.g.act g)) (words k)

variable {r : Trial} {words : ℕ → ℕ} {ref i u : ℕ}

theorem conflict (ctx : Context r S) (prev : Claims r S words n)
    (hx : r.t.b.alive S x) {f : Arrow → ℕ} (ok : link r words n ref f)
    (tr : ∀ (m : Arrow) (y : Vec), (∀ z, r.t.b.own x z → r.t.b.own y (m.push z)) →
      r.t.b.sound y (f m)) : False := by
  simp only [link,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨kn,gn⟩,sub⟩ := ok
  obtain ⟨y,hy,step⟩ := change_ok ctx.group ctx.shade ctx.no hx gn
  exact prev _ kn y hy ((tr _ y step).select sub)

/-- Output mask of an ordinary step composed with an allowed change
of signs and order. The entire move position has been dropped. -/
def giveStep (w i : ℕ) (m g : Arrow) : ℕ :=
  emit w (fun z => if z/64=i then 0 else single (g.push (m.push z)))

def stepTest (r : Trial) (words : ℕ → ℕ) (n w z a ref : ℕ) : Bool :=
  let t := r.t
  let i := z / 64
  (mask w).testBit z && decide (a < t.options i) &&
    link r words n ref (giveStep w i (t.edge i (z%64) a))

theorem stepTest_ok (ctx : Context r S) (prev : Claims r S words n)
    (ok : stepTest r words n w z a ref) : r.t.b.excludes S w := by
  intro x hx hw
  simp only [stepTest,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨src,op⟩,lnk⟩ := ok
  have h := hw.bits z src
  have m := atlas_ok ctx.valid ctx.shade h.1 (Net.bound h.2) op
  obtain ⟨y,hy,take⟩ := successor ctx.no m.1 m.2.1 hx.1 (m.2.2 x hx h.2).1
  obtain ⟨alive,map⟩ := m.next hx h.2 hy take
  apply conflict ctx prev alive lnk
  intro g v act
  apply hw.emit_ok
  intro k hk
  split
  · exact no_bit _ _
  · exact one_bit (act _ (map k (by assumption) hk))

end MWLocal

/-! Branches over a single position. To eliminate a word we may skip
one direction if there are two, since the other one must still occur.
For a move in a cycle, the same argument forces the next direction. -/
namespace MWLocal

def Provided (r : Trial) (x : Vec) (f : Arrow → ℕ) : Prop :=
  ∀ (m : Arrow) (y : Vec), (∀ z, r.t.b.own x z → r.t.b.own y (m.push z)) →
    r.t.b.sound y (f m)

def gates (r : Trial) (words : ℕ → ℕ) (n i s t refs : ℕ) (f : Arrow → ℕ) : Bool :=
  sweep (r.t.b.arity i) (fun v =>
    v == s || v == t ||
    link r words n (read refs r.width v) (fun g => f g ||| single (g.push (64*i+v))))

variable {r : Trial} {S : Set Vec} {words : ℕ → ℕ} {x : Vec} {f : Arrow → ℕ}
    {n i s t w refs : ℕ}

theorem gate_forces (ctx : Context r S) (prev : Claims r S words n)
    (hx : r.t.b.alive S x) (hf : Provided r x f) (h : gates r words n i s t refs f)
    (skip : r.canSkip i t) : s < 63 ∧ r.t.b.token x i s := by
  obtain ⟨v,hv,lt,ne,hits⟩ := ctx.get x hx i t skip
  by_cases e : v = s
  · exact e ▸ And.intro lt hits
  have ok := sweep_ok h hv
  simp only [Bool.or_eq_true,beq_iff_eq,e,ne,false_or] at ok
  have bound : i < r.t.b.size := by
    simp only [Trial.canSkip,Bool.and_eq_true,decide_eq_true_eq] at skip;exact skip.1.1
  exfalso
  apply conflict ctx prev hx ok
  intro m y act
  exact (hf m y act).join (one_bit (act _ (own_mk (by omega) bound hits)))

def give (w : ℕ) (g : Arrow) : ℕ := emit w (fun z => single (g.push z))

def splitTest (r : Trial) (words : ℕ → ℕ) (n w i t refs : ℕ) : Bool :=
  r.canSkip i t && gates r words n i 63 t refs (give w)

theorem splitTest_ok (ctx : Context r S) (prev : Claims r S words n)
    (h : splitTest r words n w i t refs) : r.t.b.excludes S w := by
  intro x hx hw
  have hg : Provided r x (give w) :=
    fun m y act => hw.emit_ok (fun z hz => one_bit (act z hz))
  obtain ⟨a,k⟩ := Bool.and_eq_true _ _ |>.mp h
  exact (Nat.lt_irrefl 63) (gate_forces ctx prev hx hg k a).1

structure Leg where
  u : ℕ
  a : ℕ
  s : ℕ
  t : ℕ
  refs : ℕ
  dst : ℕ

def direct (w i : ℕ) (m : Arrow) :=
  emit w (fun z => if z/64=i then 0 else single (m.push z))

def forced (i s t : ℕ) :=
  single (64*i+s) ||| (if t=63 then 0 else single (64*i+t))

def legCheck (r : Trial) (words : ℕ → ℕ) (n i w : ℕ) (l : Leg) : Bool :=
  let m := r.t.edge i l.u l.a
  decide (l.u < r.t.b.arity i) && decide (l.u < 64) && (mask w).testBit (64*i+l.u) &&
    decide (l.a < r.t.options i) && r.canSkip i l.t &&
    (l.t == 63 || r.canSkip i l.s) &&
    gates r words n i l.s l.t l.refs (giveStep w i m) &&
    includes (direct w i m ||| forced i l.s l.t) l.dst

def region (r : Trial) (S : Set Vec) (w : ℕ) : Set Vec :=
  {x | r.t.b.alive S x ∧ r.t.b.has x w}

theorem leg_ok {l : Leg} (ctx : Context r S) (prev : Claims r S words n)
    (h : legCheck r words n i w l) :
    Allowed (r.t.b.prime i) ∧ Step r.t.D S (r.t.b.prime i)
      (r.t.edge i l.u l.a).a.mat (region r S w) (region r S l.dst) := by
  simp only [legCheck,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨hu0,small⟩,src⟩,op⟩,sk⟩,sk'⟩,gate⟩,contain⟩ := h
  have hi : i < r.t.b.size := by
    simp only [Trial.canSkip,Bool.and_eq_true,decide_eq_true_eq] at sk
    exact sk.1.1
  -- Get the first two conditions even when the source region is empty.
  have hu : l.u < r.t.b.arity i := by assumption
  have m := atlas_ok ctx.valid ctx.shade hi hu op
  let f := r.t.edge i l.u l.a
  refine ⟨m.1,m.2.1,?_⟩
  rintro x ⟨hx,hw⟩
  have token := (hw.bits _ src).2
  rw [show (64*i+l.u)/64=i by omega,show (64*i+l.u)%64=l.u by omega] at token
  refine ⟨(m.2.2 x hx token).1,?_⟩
  intro y hy e
  obtain ⟨live,push⟩ := m.next hx token hy e
  have fwd : Provided r y (giveStep w i f) := by
    intro g z act
    apply hw.emit_ok
    intro a ha
    split
    · exact no_bit _ _
    · exact one_bit (act _ (push a (by assumption) ha))
  have out : r.t.b.sound y (direct w i f) := by
    apply hw.emit_ok
    intro a ha
    split
    · exact no_bit _ _
    · exact one_bit (push a (by assumption) ha)
  have first := gate_forces ctx prev live fwd gate sk
  have second : r.t.b.sound y (if l.t=63 then 0 else single (64*i+l.t)) := by
    split
    · exact no_bit _ _
    · rename_i ne
      have g' : gates r words n i l.t l.s l.refs (giveStep w i f) := by
        have he : ∀ v : ℕ, ((v == l.t) || (v == l.s)) = ((v == l.s) || (v == l.t)) := fun _ => Bool.or_comm _ _
        simpa only [gates,he] using gate
      have ht := gate_forces ctx prev live fwd g' (sk'.resolve_left ne)
      exact one_bit (own_mk (by omega) hi ht.2)
  exact ⟨live,(out.join ((one_bit (own_mk (by omega) hi first.2)).join second)).select contain⟩

end MWLocal

/-! The exclusion log is verified from the first row upwards.
Each reference points backwards. A cycle is justified in a single row. -/
namespace MWLocal

def legMat (r : Trial) (i : ℕ) (l : Leg) := (r.t.edge i l.u l.a).a

def walk (r : Trial) (words : ℕ → ℕ) (n i dst : ℕ) : ℕ → List Leg → Bool
  | w, [] => w == dst
  | w, z::zs => legCheck r words n i w z && walk r words n i dst z.dst zs

structure Spin where
  i : ℕ
  steps : List Leg
  trace : ℤ
  axis : R3

def spinCheck (r : Trial) (words : ℕ → ℕ) (n w : ℕ) (s : Spin) : Bool :=
  let l := s.steps.map (legMat r s.i)
  decide (0 < l.length) && decide (l.length ≤ 96) &&
    walk r words n s.i w w s.steps &&
    checks r.t.D (r.t.b.prime s.i ^ l.length) (prod l) s.trace s.axis

variable {r : Trial} {S : Set Vec} {words : ℕ → ℕ} {n i w v : ℕ}

theorem walk_ok {l : List Leg} (ctx : Context r S) (prev : Claims r S words n)
    (ok : walk r words n i v w l) :
    (0 < l.length → Allowed (r.t.b.prime i)) ∧
    Route r.t.D S (r.t.b.prime i) (region r S w)
      ((l.map (legMat r i)).map Sq.mat) (region r S v) := by
  induction l generalizing w with
  | nil =>
    simp only [walk,beq_iff_eq] at ok
    subst v
    exact ⟨by simp, by simp [Route]⟩
  | cons z l ih =>
    rw [walk,Bool.and_eq_true] at ok
    obtain ⟨hp,step⟩ := leg_ok ctx prev ok.1
    have tail := (ih ok.2).2
    refine ⟨fun _ => hp,?_⟩
    rw [List.map_cons,List.map_cons,Route]
    exact ⟨_,step,tail⟩

theorem spin_ok {s : Spin} (ctx : Context r S) (prev : Claims r S words n)
    (ok : spinCheck r words n w s) : r.t.b.excludes S w := by
  simp only [spinCheck,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨pos,len⟩,go⟩,calcOk⟩ := ok
  obtain ⟨hp,run⟩ := walk_ok ctx prev go
  have cert := checks_ok calcOk
  rw [prod_mat] at cert
  rw [List.length_map] at pos
  have sub : region r S w ⊆ S := fun _ h => h.1.1
  have empty := no_loop ctx.no (hp pos) (by simpa only [List.length_map] using len)
    (by rwa [List.length_map]) sub run
  intro x hx hw
  have : x ∈ region r S w := ⟨hx,hw⟩
  exact Set.notMem_empty x (empty ▸ this)

structure Book where
  row : ℕ → ℕ
  refs : ℕ → ℕ
  spins : ℕ → Spin

def Book.word (b : Book) (n : ℕ) : ℕ := b.row n % (1 <<< 72)

def recordOK (r : Trial) (b : Book) (n : ℕ) : Bool :=
  let w := b.word n
  let code := b.row n >>> 72
  if code % 4 = 0 then decide (r.t.b.g.count ≤ 63) && (mask w).testBit 63
  else if code % 4 = 1 then
    stepTest r b.word n w ((code >>> 2) % 512)
      ((code >>> 11) % 2) (code >>> 12)
  else if code % 4 = 2 then
    splitTest r b.word n w ((code >>> 2) % 8) ((code >>> 5) % 64) (b.refs (code >>> 11))
  else spinCheck r b.word n w (b.spins (code >>> 2))

variable {b : Book}

theorem record_ok (ctx : Context r S) (prev : Claims r S b.word n)
    (ok : recordOK r b n) : r.t.b.excludes S (b.word n) := by
  unfold recordOK at ok
  dsimp only at ok
  split at ok
  · intro x hx hw
    obtain ⟨lt,e⟩ := (Bool.and_eq_true _ _ |>.mp ok)
    have k := Net.bound (hw.bits _ e).2
    change 63 < r.t.b.g.count at k
    exact (not_lt.mpr (of_decide_eq_true lt)) k
  · split at ok
    · exact stepTest_ok ctx prev ok
    · split at ok
      · exact splitTest_ok ctx prev ok
      · exact spin_ok ctx prev ok

def block (r : Trial) (b : Book) (start len : ℕ) : Bool :=
  sweep len fun i => recordOK r b (start+i)

def Checked (r : Trial) (b : Book) (endAt : ℕ) : Prop :=
  ∀ i < endAt, recordOK r b i

theorem emptyBook (r : Trial) (b : Book) : Checked r b 0 := by
  intro i hi;omega

theorem extend {start len endAt : ℕ} (pre : Checked r b start)
    (h : block r b start len) (e : start+len=endAt) : Checked r b endAt := by
  intro i hi
  by_cases k : i < start
  · exact pre i k
  have a := sweep_ok h (show i-start<len by omega)
  simpa only [Nat.add_sub_of_le (Nat.le_of_not_gt k)] using a

theorem book_ok (ctx : Context r S) (all : Checked r b (n+1)) (last : b.word n = 0)
    (x : Vec) (hx : r.t.b.alive S x) : False := by
  have elim : ∀ i, i < n+1 → r.t.b.excludes S (b.word i) := by
    intro i
    induction i using Nat.strong_induction_on with
    | h i ih =>
      intro hi
      exact record_ok ctx (fun j hj => ih j hj (by omega)) (all i hi)
  apply elim n (by omega) x hx
  rw [last]
  intro j hj
  change j < 0 at hj
  omega

end MWLocal

namespace MWLocal

def atCheck (t : Atlas) (i : ℕ) :=
  sweep (t.b.arity i) fun u => sweep (t.options i) fun a =>
    arrowCheck t.D t.b i u (t.edge i u a)

theorem six_steps (t : Atlas) (h : t.b.size = 6)
    (a : atCheck t 0) (b : atCheck t 1) (c : atCheck t 2)
    (d : atCheck t 3) (e : atCheck t 4) (f : atCheck t 5) : atlasCheck t := by
  change sweep t.b.size (atCheck t)
  rw [h]
  simp only [sweep,every,a,b,c,d,e,f,Bool.and_self]

/- Signed entries of a matrix occupy seven bits each, biased by 63.
The rest of a packet contains a six-bit index for each direction.
Index 63 denotes a forbidden label. The two sets of colors in positions
0 through 11 and 12 through 15 share the same action on the planes. -/
def cells (z i : ℕ) : R3 :=
  ⟨(read z 7 i : ℤ)-63,(read z 7 (i+1) : ℤ)-63,(read z 7 (i+2) : ℤ)-63⟩
def recover (k z : ℕ) : Arrow := ⟨⟨cells z 0,cells z 3,cells z 6⟩,z>>>63,k⟩
def bank1 (i u : ℕ) : ℕ :=
  match i with
  | 0 => ([0x72240e3331aed9e21a10b0ab227116d12c19407052f24b14a4f34ae3e83a002b204168b093413e606532dbc08832ae2603a29a39ca2e7926a281e212b2aa0ab9858090610272640e31420248c01019628450e000080185f8000000000000000000000004378fde3b7efdfba,0xc04238f0ca2a5a27991114013cb04908331349b1a05249ace8e2b6b8673ed32d9c9b05803aa22ef988844ba438806f1a2ac328502932d1e2101ac980aa231469c61e396a2090212e29248230650858a384400000086005f8000000000000000000000003f88fe1bf78f1fbb,0x91c312d0ec4483828664024ab46a3252e4526c21508ba5ab32724efb6f1e0028ae512ca0da6f0611ac16fb4280a0e93ae0260878cb2a41c81872240aa2e22a6ac09412600691e31258e00a390482504188316000080185f8000000000000000000000004384fe13b7efdfba,0x1aed8a3bab269148466d24cc0c32412ce05044461e896aa833ce08130f9cd327b4ca4094a0cb0a6bc1a0e10e9212263eb88a8e016c2673648ab840a482858e79871a50c8aa026b0640801010e29621418c092000100183f8000000000000000000000003f74fddbf7909fbb,0x91c312d0ec4483828664024ab46a3252e4526c21508ba5ab32724efb6f1e0028ae512ca0da6f0611ac16fb4280a0e93ae0260878cb2a41c81872240aa2e22a6ac09412600691e31258e00a390482504188316000080185f8000000000000000000000004384fe13b7efdfba,0x6989a924a28849072ec1458203af0e34d3a488613f4d0db90c0b2b1c481ed3282251692628830e412d36f3e69879ce3aa2ab2ecb008018438ca2a61a106288926080490bac79c82259438c412594288002106000002107f8000000000000000000000003a7efdfc378fde3b,0xc04238f0ca2a5a27991114013cb04908331349b1a05249ace8e2b6b8673ed32d9c9b05803aa22ef988844ba438806f1a2ac328502932d1e2101ac980aa231469c61e396a2090212e29248230650858a384400000086005f8000000000000000000000003f88fe1bf78f1fbb,0x6989a924a28849072ec1458203af0e34d3a488613f4d0db90c0b2b1c481ed3282251692628830e412d36f3e69879ce3aa2ab2ecb008018438ca2a61a106288926080490bac79c82259438c412594288002106000002107f8000000000000000000000003a7efdfc378fde3b,0x1aed8a3bab269148466d24cc0c32412ce05044461e896aa833ce08130f9cd327b4ca4094a0cb0a6bc1a0e10e9212263eb88a8e016c2673648ab840a482858e79871a50c8aa026b0640801010e29621418c092000100183f8000000000000000000000003f74fddbf7909fbb,0x6989a924a28849072ec1458203af0e34d3a488613f4d0db90c0b2b1c481ed3282251692628830e412d36f3e69879ce3aa2ab2ecb008018438ca2a61a106288926080490bac79c82259438c412594288002106000002107f8000000000000000000000003a7efdfc378fde3b,0x72240e3331aed9e21a10b0ab227116d12c19407052f24b14a4f34ae3e83a002b204168b093413e606532dbc08832ae2603a29a39ca2e7926a281e212b2aa0ab9858090610272640e31420248c01019628450e000080185f8000000000000000000000004378fde3b7efdfba,0x6989a924a28849072ec1458203af0e34d3a488613f4d0db90c0b2b1c481ed3282251692628830e412d36f3e69879ce3aa2ab2ecb008018438ca2a61a106288926080490bac79c82259438c412594288002106000002107f8000000000000000000000003a7efdfc378fde3b,0x72240e3331aed9e21a10b0ab227116d12c19407052f24b14a4f34ae3e83a002b204168b093413e606532dbc08832ae2603a29a39ca2e7926a281e212b2aa0ab9858090610272640e31420248c01019628450e000080185f8000000000000000000000004378fde3b7efdfba,0x1146aad042e37452f841a294f30c3bce80096530b9c41220b2c8a2661a7a0d32106002c32bacaa8eb871e61afbcdb449038c20a9a45948a05168a071eb2e4120029a420a184698aa830e18408020a51649030e000184081f800000000000000000000000447efdfbb78fe13b,0xc04238f0ca2a5a27991114013cb04908331349b1a05249ace8e2b6b8673ed32d9c9b05803aa22ef988844ba438806f1a2ac328502932d1e2101ac980aa231469c61e396a2090212e29248230650858a384400000086005f8000000000000000000000003f88fe1bf78f1fbb,0x1146aad042e37452f841a294f30c3bce80096530b9c41220b2c8a2661a7a0d32106002c32bacaa8eb871e61afbcdb449038c20a9a45948a05168a071eb2e4120029a420a184698aa830e18408020a51649030e000184081f800000000000000000000000447efdfbb78fe13b,0x1aed8a3bab269148466d24cc0c32412ce05044461e896aa833ce08130f9cd327b4ca4094a0cb0a6bc1a0e10e9212263eb88a8e016c2673648ab840a482858e79871a50c8aa026b0640801010e29621418c092000100183f8000000000000000000000003f74fddbf7909fbb,0x1146aad042e37452f841a294f30c3bce80096530b9c41220b2c8a2661a7a0d32106002c32bacaa8eb871e61afbcdb449038c20a9a45948a05168a071eb2e4120029a420a184698aa830e18408020a51649030e000184081f800000000000000000000000447efdfbb78fe13b,0x91c312d0ec4483828664024ab46a3252e4526c21508ba5ab32724efb6f1e0028ae512ca0da6f0611ac16fb4280a0e93ae0260878cb2a41c81872240aa2e22a6ac09412600691e31258e00a390482504188316000080185f8000000000000000000000004384fe13b7efdfba,0x1146aad042e37452f841a294f30c3bce80096530b9c41220b2c8a2661a7a0d32106002c32bacaa8eb871e61afbcdb449038c20a9a45948a05168a071eb2e4120029a420a184698aa830e18408020a51649030e000184081f800000000000000000000000447efdfbb78fe13b,0x91c312d0ec4483828664024ab46a3252e4526c21508ba5ab32724efb6f1e0028ae512ca0da6f0611ac16fb4280a0e93ae0260878cb2a41c81872240aa2e22a6ac09412600691e31258e00a390482504188316000080185f8000000000000000000000004384fe13b7efdfba,0xc04238f0ca2a5a27991114013cb04908331349b1a05249ace8e2b6b8673ed32d9c9b05803aa22ef988844ba438806f1a2ac328502932d1e2101ac980aa231469c61e396a2090212e29248230650858a384400000086005f8000000000000000000000003f88fe1bf78f1fbb,0x72240e3331aed9e21a10b0ab227116d12c19407052f24b14a4f34ae3e83a002b204168b093413e606532dbc08832ae2603a29a39ca2e7926a281e212b2aa0ab9858090610272640e31420248c01019628450e000080185f8000000000000000000000004378fde3b7efdfba,0x1aed8a3bab269148466d24cc0c32412ce05044461e896aa833ce08130f9cd327b4ca4094a0cb0a6bc1a0e10e9212263eb88a8e016c2673648ab840a482858e79871a50c8aa026b0640801010e29621418c092000100183f8000000000000000000000003f74fddbf7909fbb] : List ℕ).getD u 0
  | 1 => ([0xbc0aacec53d09b858ca1e48adb41c264824afc6c9089d30009548483c6a4c0ee14a3c93638a09c18c22ad180226b0592eacb9eca01109be5161a221c48ab9a398a84b1e9a00103240a858e50a08810040c192000000001fffffe090505f86216301f93fc182fa03d7af603d,0x118d34f0b54ab29e6a0ba29c8282e95108d9ce3d024f9212c606050ca8416c0e688ca4128e82b8e0349b858648cf9489878ab1c43c836c2ab2e992a8e30609400841ca1692211880a79a41419610200848e30a000000001ffff83f9611237e47e00657e23d82fa0c07af9ebd,0xa33400198b044be940f3873624453a08b2268ae81a7caad2d433cc346590c0eab0da0f1072c29e62253e312196e26d003ae0baa0493221a69e2a06048a45a871020050218c3aa4a6bac28c392200084586510000000001ffe0fff89f94181f91f8c4845c17af9ebe7b020bd,0xf2015250204c7224331bf289219086d362927a8316e2744f13ab2b02e91ac0efa64048327aeb3a496c1a880634a8830670228eda4f28538a0290c4008267ac12a60e6ae292708886594486310004202294396000000001f83fffffe4fe00c5881fe11443d7af9f417b05f3d] : List ℕ).getD u 0
  | 2 => ([0x14a910c24ed3108abb882693c39d22329ad84fad3184331d0006096e9e4c052ac90128b3c614e1aaa2c3e81ebb633a21600298628e7244b401e11c4142a899818220c4a03aa6ae92c5a2000000000000000000000086101fffffe106093f90380297f85fc56d05c3973160b6,0x9d03c730abb2240c1eda2a0ceca74893863e1cea9ad134c410250083d090b164b0a86fae59a63a828f32722d2ce0e50a00212430899ed90702786592a886a400438a890a0cb18ba6814000000000000000000000100087ffff87f802103fe37e5040fe2c590f633972e60b6,0xdaacc4725180a06450f404ba60a0cc10ce08d268428be3952c8bd27cec1ab16c8eb8819ee826a48acc10a0a8144b6734584600aa6f8cf3891020c10a1a60944985ac7207ae00eaa86a2000000000000000000000006103fffffe18c089f84280395f91fc872f5cb873062b6,0xb391b489c0c41264bb49109af002073b63b229ea40fa458d2c943132062e52a3302ac704038998ba04b222a5a2d10d9e19409a9283bcebe4a638a206904580690b9489eb1c302aa8818000000000000000000000102007ffff85f804842fe1fe5900fe3c88b062b872f62b6,0x112a04b31a0d272230ec84b26e967b740ad19010bc3224c06220f3ea125391cebbaf20690998f8e914caa0b871edb02a8034b06588304892990724ba80866aa79838402c58828c814892000000000000000000000002107fffffe012217f8a30e507f83fbd90e643d72e5cb8,0x40ec02d96f0060452914870a9893206b4ea4892ab902cfcb41e1d2bb308d1cedb259a33c03eb267028ae2a4a144ba7b8198d0e120210c2a01a58239e81c8a62ae328490524118206b2a000000000000000000000100183ffff81f8e58257e4fe18a27e3367ae60c87315cb8,0xcaf4867d12beb40e2a4a293ad1a84c22629d244a1411803c5b60b03903431ceab04088043b4606e1ee9252890aba209c9acf80f0c696cb6aac188604914412a0cb8a9a272078e096680000000000000000000000086005ffe07ff8df88287f93f940963c882e5eb672e62b8,0x4a8fbc8081b09490ae4406342d0d9e5ba9ac13238c89d4826cd280ac4e151ce4a210c2161acd00a0ac3679ce02ab25243be62641a83ceae4a252030a216b0010e61ea9a182a2e91c426000000000000000000000184081f81fffffe0fe19438c2fe5884c16ce5b4173162b8,0x84cc5124a31693f02878ac8edce18803c6c2452e92985102722d46e2cb9852afbaf0ea246825067b6434896a88c9282e626e0011cb0ac0c620a2a08c72c7a252e41a01612418828e992000000000000000000000180085ffe17ff8ff82417f87f8a1120367305cc67305cb6,0x139f4af24a50efa30a09b4238305302298e9303d4101a804691d132ab66b0b16e3c33e9aa018116d1cd925202a8430b2291a0ba78622e3b289aa2a380b9e81cb16612502986284308424000000000000000000000084181f87fffffe47e50e00a17e2023368af62c672f5cb6,0xf200140851524b46ab386f98e2521d2ba3288b67b1008cae2cd18f426442b164367a620c9040802943b8b3489ccbca20e98696bbe1aac125209ae62c32842228e10091a22a49619e09c000000000000000000000182005ffe1fff8bf82115f8df8e4080396cf5c457315eb6,0x7ba582181446c9064cb3e1366ca8c870ef249a0e2e2c2c35388344a5301252ad1291c38a1a6080588e8cdae7a0fb08aa6b8518f2ca04432896b24b9aa8e812308086626a0a510704780000000000000000000000004183f85fffffe17e58a00e47e4821b9910634572e5eb6] : List ℕ).getD u 0
  | 3 => ([0x626f9a3b8b8ad46c1c2074cecd082328110d01e5a8f15242936b2b31213a09068a23ad9e5a0400b8e982b18f22124528c384beab233470600000000000000000000000000000000000030058621250408e40a000002185fffffe18230ff8050420bf91fa98b0a15162e592d,0xa1a63ed8c231132b8a75013531f4c89460c23948265bb04ae22b2a44ef06480218e0a73489409232c0246ae83e986a96eb2f10c28d8e11e00000000000000000000000000000000000008e11440a196300212000002185ffff85f920160fe47e1062fe3a972f1e51631592d,0x2005c4ed061cd8228702851a4b52cc89e30f4a0c3f224c90bab0c69ad384e3c880134724e30b1ec9a09462af9098c188f2ea0e2928365ba00000000000000000000000000000000000038c284086212500590000100183fffffe100491f8258a185f8ffd1630992d7316129,0x8b1954bc71a038242116990648ca538e85032e7be8ca4b4b31140aa81cceb60a0d8699ecba72e630580a1a4bc3a4284b3e32a408d22e1400000000000000000000000000000000000038c18810040a096494000086005ffff87f8c09407e3fe28817e4519af262d72e6129,0x12099918c2a442c1b0ea34b341602a242715337139212d4af8f01e6af3bc0a862013a41a8ae486c027ac5162b2324734228a8ee00dbc9be00000000000000000000000000000000000008829458e100486310000006085ffff81f9428c4fe3fe0885fe1c2aae68b964c5e2d,0x7866a83c4888a9213cbd0952d0250ab1d04e5c6e3644b23233e842c18ecc98089ae06612b20110032b9c516c0898ed9ea8a3280bafb4f2400000000000000000000000000000000000028058831408611048e000102181fffffe084591f8c494181f89fc253156b96535e2d,0x11e6b4cce54098d30aa3929883cc52b10380882a865d11c52247130ae23eeb60247881a2bbeeaa6bc814c0460a0b8a12c8c72cdb499058e00000000000000000000000000000000000021631400a110392182000184081fffffe18e103f8840c00bf95fcd5af16b2730a2a9,0x806c993350963a93a6248d9e6aeeab40c4a40ac0054951c48ca41cc40f8ae3c98229c804f2ca38f985a21b221ae8042a3b0b9edb44a431400000000000000000000000000000000000050a58e20248640c004000184081ffff85f8a40e1fe07e1024fe5cda30a8b272f22a9,0x720c4b4a4faa10e19b3b2ecc08c8b6e351c45a843d44262c7c8240294ba6480906d2828e4b2510bbe61eb1632a2046a08bc0bae3673002600000000000000000000000000000000000050039229640608810c000084007fffffe110281f86392085f97fb9aaf28c262c9cad,0x79d22e8d0b3e30614c63cd013a43b6e44c951929bb052a9b2a108a588a30090126ab6308c10496f2c71a52ea0e18a898fa0e00d3ac9e90200000000000000000000000000000000000009640c508112280386000180103ffff87f8439027e0fe28037e53953096c26331cad,0xbb823252ca429173066132b5044f8e35272a41ec3b44e6a008a8c8f4613698070e4ba1b440a8285886a4c9e0368bc530b0c12ae3e602ba600000000000000000000000000000000000021000e506302292584000080107ffe0fff93f96301f85f862105297915cd164f18ad,0xdb0d0aa9702652339a148442cbf18e31d412b2e83d3527982012a513ae060a831ee10d84212aa2294998730d02fa0c963aea06f3a01a92c00000000000000000000000000000000000048a30211600e408194000080107f81fffffe37e09250627e2963a984e62d165098ad,0xec494a00861f4ccf20bac4d070c3c6fb30912046ce8949c05aa2b4c361b80a8b24680ebc1a8b8e5b283e0b4c1c62650a8aa48813643878c00000000000000000000000000000000000050621038058408c292000184003fffffe00e58bf88194483f8dfd578e5cad64f26ad,0x11bd22228281b3d0eb0790a9d48c3bf140d4a4981cc5a50a8b14c88e2ed849809ae098fb8a8432cc14f22d807b291a216a20290d06e9239c00000000000000000000000000000000000011648a08c194380408000184003ffff83f944081fe17e00c5fe4d585162ad650a6ad,0x2162c284a6ab4c0ea64c6533138d8e94e034f1930418cfad422bc871ec280900a47b2eb403883e6222863a8b9469cb3c59243020cdaa98400000000000000000000000000000000000018e00a484214310582000084007ffe1fff95f8c00bf83f8840e145ab0a8bc62ca2ad,0x50b00921eb190d0f10a17146d38da230333acce686384abe9532b081c9ae480980c1cdb8e82f2281a108a8c5ac798fae414c9238aa341a400000000000000000000000000000000000030420219058a48e014000180103f85fffffe5fe10248e1fe00a44552f16bc63322ad,0x10307112a3146552100b02912350abab9a7b72089cea0e5c2d4c6321a02bee3c50c912d367aec0ea9003a688c8689663ee28b3c12070a0a6000000000000000000000000000000000000100310192088396294000002107ffe17ff97f92085f81f863902b15b096cc7309ca9,0xbc249c9491474161aa0a200e42d4b0f2064ae282cc3270153b2d1a784f88eb6396426d36b1c3324a8e02298130520f1aabafae88621e90000000000000000000000000000000000000008648e40428050c588000002107f87fffffe57e28031027e0843b1a2f28cc72f1ca9,0x6310a0f8ccc9290db91973c072c2940b54a542ef044aa22310ea1a19f33a98093cd3ee82a0c2aa7b63a623059472ec8040482c4981b86a200000000000000000000000000000000000039240418250c21600a000006085f83fffffe27e00651237e41613cab168c564c612d,0xb9a7c03bf2b44c8e44dcc51d088a805d0cd28bac06b1090a346626804f4e0a8fa6f360383aaa08d1c90cc8a594b1e0b0192ba2690e8481800000000000000000000000000000000000040c19200439650a202000102181ffe07ff87f96203f8ff9230a53c52e56c5653612d,0xa2b044c2cd132a2f9eb8d4203ce933218426585088e0069cf52546283306eb65388b4210a8cfac10a90ef126a8016c18b9ceb27a61b680200000000000000000000000000000000000051258229000420630e000100183ffe1fff91f8420bf8ff8050232d62f19517315e29,0xb271c2aae432948fb085238c7a334ad12694a4018a0b671943b11600814ee3ce96da048a3a8bbc20632643ea985026b27acc3891cd0402200000000000000000000000000000000000041601448818210a30e000086005f85fffffe3fe1062960fe41202d9b0a65172e5e29,0x1390aac8b92c0e969a050f0831a52527ccd0541c2aecc4c08336f986a81bc4807843b6a3043ccba5aa1a6fa0b9a900b0c482522d1c2b860800000000000000000000000000000000000048800c586290504382000106081ffe17ff8ff8a185f91f825804d58af212d62e662d,0x4ccaacda50c853ca167c034404a8a14333d21887311b42aee0e6be998e8409019cd0ccaaf92e30a149048bc62c0a63ae0108167b6e8829a00000000000000000000000000000000000029038211448819600c000106081f87fffffe47e28811407e38c0d57309e2d631662d] : List ℕ).getD u 0
  | 4 => ([0xb14f28644902296436c06f9e1334c31af4400393aa3a23489b421d33b29a4a0000000000000000000000000000000000000000000000000886a8ca12b2681a90a79640eb8811801409c49640428600839408c000004183ffff87f8439027e0fe28037e5248ac66d45b154aa,0x5aa9bb19a0225084aee3e106850d45052c030ccdac90d28eca870af4e6487900000000000000000000000000000000000000000000000001203a842a92e62222651c3122ac68658278051019210828258c380000182005fffffe110281f86392085f97fa473358d45ae54aa,0x13508c4ba4384c2ad1d2332a81a70bf49269e08cf4e594220e2cdc660029103a0000000000000000000000000000000000000000000000006a60a071201439891e30a184b10aae222a1618a10c488396414080000182005f8210018e20248450030a5901dd7311d217316221,0x14cf1a48b018cb2ecca748d049c0a50f9840083a3cc59478aab713809a488f4200000000000000000000000000000000000000000000000091888041e58268c72620e1844aeb2880a52a20438629050c592080000004183f8600408641628c0141120883dd8aea22172e6221,0x70e30aa3e938d2024e6ae526430da2a8462c5d20932011c505019f2bacccf420000000000000000000000000000000000000000000000003040ae98e00a62a7a842c9148a070859268619210040c294202396000102007f8008610009031238628421654542e90ba73122a1,0x31c20efa6da27b2299316c12a38bac91a194a814100cb1c54c2804f493b503a00000000000000000000000000000000000000000000000018eb00324202a1aa9cb925a68a029e41411840408639258800a50c000006103f80086100090312386284216545bb12eba72ea2a1,0x113059a19d1d2038b84ec052c8d0fb48243a8caa2493113b609898a31f2bc4c200000000000000000000000000000000000000000000000069258c00a11e806b90a8eb1852890272222608648e40428050c588000004087ffff83f8631217e57e21647e02463158d15515529,0xbc6614705444d82c3c1970a4abf49ec8c8b498ab4a4cee4c68022880eec90100000000000000000000000000000000000000000000000004183942027061224ac3286aea9602681e90a100310192088396294000182101fffffe012217f8a30e507f83fa49ae66d154e5529,0x1ad14d4b25290a72463833aa88401c6a43364ae83a5b4608f9f438f0ac4b0100000000000000000000000000000000000000000000000008ae196b2851e60a0a62004243a048c72a11a41601448818210a30e000080185ffe07ff8df88287f93f940963cdb4e68b154aa2a9,0xa853c6d50996a4128d14c024b0219870e890e1ec3cc9429a83edd223b22e4c2000000000000000000000000000000000000000000000000b20504aae71621a90008a99288c390a1e60651258229000420630e000080185f83fffffe4fe2041805fe31054d49156b155522a9,0x3cc4508a61b0eb4bbd0aa2c0944f8ce212332a81160887004cf4acd9919e6940000000000000000000000000000000000000000000000002aab0c89499c3a00040a44127a8b8621859a19400e40808c584292000184003ffe17ff97f8600ff83f9210a429a8e6a5162e58a4,0x138d492a24b84cbcc40e88b230bf1b63ca7c8d0699428009d310ad06b8844598000000000000000000000000000000000000000000000000a083ae5a07a488c182980412a9c12c68a614584302292380194408000184003f87fffffe57e40220a37e00e129551555163158a4,0xe3688ed40e8a14322b388320c1aa46c87494916f18f8299d44404abcc4ac790000000000000000000000000000000000000000000000000892bac99ca02800a8641a11e39621490a60c48c40020210a50e196000084181ffe17ff8ff8a185f91f825804b9b536a4d5aa62aa,0xe363250b223d0072ccb0e2ae7a66351501225ba51a03e7291d32033b0a904a0000000000000000000000000000000000000000000000000420bac7a402a0a212861270650c58a22639a39009200a206316504000180085f87fffffe47e28811407e38c0b948c554d5b562aa,0xea611d18e4d0b3510ce3c0427a44293232b22ce6a02494aafb6b83006c1459800000000000000000000000000000000000000000000000031291c080b8a21482c584a1839a1a67aa89009410848028e590306000102181ffff87f880140fe17e40c3fe2aaab168d462c5ca4,0xa3c706345490cab1b6382ea10128ce9c8908d1931f28ab50e3e0301425ae69400000000000000000000000000000000000000000000000040e7a608022c58aba21946aa60c904a1c4a058028609030849410e000006085fffffe10218bf8059048ff85faa52e56d46335ca4,0x1084c00fb942c2ca7cc6342252273a24c083a08edc6ab245310c19cf28b96694000000000000000000000000000000000000000000000000812728124318a9a5068ae296b0800299e39038451220c40218a016000102181f85fffffe17e39241607e2860d4aae68aa62c62a4,0x1c00aedbead320881b38acca8cca1091f080f38344d2d4123c67049ba530598000000000000000000000000000000000000000000000000422a9e98668e628116b205082ae00272448c18c41638a012204502000006085ffe1fff8bf8e311f85f8250025453156aa63362a4,0xc4e0c94c6a1cf80694e96885444d1899eb8a3ad34a1c0f08cc290cdb842a4a000000000000000000000000000000000000000000000000068e98829631419c498a04882a8091eb2e81011458c18828048240e000102007fffffe18230ff8050420bf91fc5b4c6a315aa5caa,0x132f2811507260be63c5a45521b31a86b080c24eac90842bb0343a2db8b127900000000000000000000000000000000000000000000000003182a450858e7846901aa0200a8726b2e4a2586394284088010312000006103ffff85f920160fe47e1062fe3c549355315b55caa,0xe1b42a44c70200a5261b521f28edc6fc28ac23b030f3212e9284d234f12059800000000000000000000000000000000000000000000000051829ab0472a49002608632291e816b8e22821050600e48a08c116000080107fffffe184381f8c288091f95fd5a916a2d62e66a4,0x636b5339201c202584a4acc883833f12500aac2f2ed3ac069a341130e7c66940000000000000000000000000000000000000000000000006966081aea1e49090210080e72652232ca8a48a116302210380506000080107ffff85f902844fe0fe3801fe5d554e552d63166a4,0xe894b6fa068a532f307b842239c6060ac90134434b0285a74351ce12abc84c20000000000000000000000000000000000000000000000001987a840e3224a628202468859cbaa11482c38c18810040a096494000106003fffffe09440df96006109f93fb1b5168cd54a9ca9,0x2bce507be218d16ea0b92d8c91a700122ace08f1c89c2a14cd3344b072b1010000000000000000000000000000000000000000000000000684a9c31280e910008982298794a2c586ba238c284086212500590000106003ffff81f8e58257e4fe18a27e33148e56cd5551ca9,0x3a0a0801b3393932ac2a6d223327d2faa942586f300b715011c5191af23b0100000000000000000000000000000000000000000000000002a47a09805aab9aa0cb1288419c08850e61050a58e20248640c004000004087f81fffffe0fe19438c2fe5884da62e58ad5516a29,0x78c2a6602dce44d208ab2a0e920d3f422b1503a12ee014c6706696c44f4a4c200000000000000000000000000000000000000000000000098889c0a4a1462c3aa42e1a078428031649a21631400a110392182000182101ffe0fff81f90589f95f8448c1da9b166ad54e6a29,0x123c1210d314728245002a5066a4b2ee284b05cc60ac9e8b69be38870cd4f03a00000000000000000000000000000000000000000000000060451078a8229964ae72a6a808890c02c38631428021648e182110000084181f8418201458810a18e48c40203943110c47311ca1,0xeca787441146048483496b1812a8b6c10994b9b388834e24fa828c39d332f4200000000000000000000000000000000000000000000000019a49621c822524b10a1ea982803a6b8210c58e08850a310004486000180085f8418201458810a18e48c402039baeaec472e9ca1,0x682e44daa29e51730eea001063f42902613521d2b2bac306c229473d2212f42000000000000000000000000000000000000000000000000a942a0a2cb9210638899c31a09679002262400249631440a18e108000086101f8210018e20248450030a5901a172e9d5d7315d21,0x191b6b388085173bc30279a4d2fc2986a4acc8734ab010e92f12344c40b03a0000000000000000000000000000000000000000000000005a8888baa42c10628c7a460e50049c80299a00251058e212304286000100087f8600408641628c0141120883a18b1225d72e5d21,0x13bc29ca323ca324b373420b14c1135420184fb8b922148806c6ea6a9721879000000000000000000000000000000000000000000000000001e09619ab0a48c714988898ba4a90a0e80400e31608a204486414000100087f85fffffe5fe10248e1fe00a45a8b366aa5b16aaa,0xecc708d2720c88eacee01050bc70d2c847be1b0d9058a0a5118a3c52c6ca4a000000000000000000000000000000000000000000000000070250060422e39059e2a46a09ac4a832a1a230250e20018a110592000086101ffe1fff95f8c00bf83f8840e15a72c58aa5ae6aaa] : List ℕ).getD u 0
  | 5 => ([0x136026f24522a2032ee34c2c48e28643279672a68263e23aa1a22e11e718922b2038230a59242a02650640829608449400c386000080185f8608401229640809438600c16790fe4177efdf96,0xd069029be8168aab0edbabb2310108c1251ca1e018f1ae0a62ab0a70669e8268ae00c20e414a1290211629250818059038210c000080185f8010218430018e50221058a4e76cfdb177efdf96,0x300810b9cd06616e08928cbcc3e9aae8a694d84b1e8923822985aa39cb22904480402986ba031e52821a50a304480402386588000100183f8018211018030a58248450e23f2cfcbbf6d21f97,0x8e4a27ac13651a2baaa6fb0f32a242385981b472e42000c688a1478c82e1a60900121248ac70ea9660a21618e09001210c294000086005f8408600839411209628c00643fd0ff3bf6cd9f97,0x9800a85be72e2bcaac31821a838134eb619240e8b27b09143ae118300b20a1419688240a4a478899c6aa39620229440c100192000004087ffff87f880140fe17e40c3fe2d7bedab274e9e41f,0xa4a80f14b1ef88ba868e60aea2d86d38404312c20c9c5a6b0c68608e8ae5aa50402021299029c7a4a1850c00a588392086404000182101fffffe10218bf8059048ff85fd73f214274f5e41f,0x73abb43a608a1a0f0c488124c00a1e6b2894e18590fb6b2a10cb202942269285aa18260e4ae6807a271041609210050c388286000182005ffe1fff91f8420bf8ff805023573d0d027672e198,0xe1edac90c2008843be2909860b272ac185a06ba494d3ca2e3868ae58890aaa6a1400431ab1009881c49e51240008639628c108000004183f85fffffe3fe1062960fe412057c0eef2766ce198,0x51c6b848c2a090803ed840a63ba41ed32c3cb2aa181a2b9622c3100261141a239e91c696b9260aaa80a030858a08600e490504000006103ffe0fff93f86109f8df96014466970e5a04eeeb9e,0x796e983908882a6f021b4900e0c712c36fb2a2e6aa80452cb8a48e90258680470c7a651842c21aaa888028e214100302490196000102007f81fffffe37e18a20257e48e5e666ed9a04f0eb9e,0x42a314b3c12003a1b27aef983b0e2898221a896db491229c99a290504b9c19e2185823928a0a0092ca8c00c48819608e50440a000102007ffff85f8a40e1fe07e1024fe5e04eed3a0670e598,0xa1258efae886e02c04b1c6bcc8caba02460a520db44267886244881967ac70468a01440c8a00aaba63a8382290504300196212000006103fffffe18e103f8840c00bf95fe0af0eba066ee598,0x3b82b6a1cf1492631611821ee92ba0006422d306beb2ac8291032e2a070238601a7a812622c5185a2a9250610e08840a480316000184081ffff85f8218e47e4fe58a07e13bcccf03b4e9d9a0,0xe8cd087aa5be92650e68670a4388ac102812cb6f18a2e0304a6b0e88801e10c602a9c906b8a69681442811630628021209050e000184081fffffe18800df8e402115f8bfbb312cf3b4f5d9a0,0x9a4b2e8a0698db4c3238ceb8288080fbc10651649079caa89a4bac41251620a30e79c698a2a08082218438c59441208020a184000184081f8200418200e48c40810a1945e87efdf976cfe417,0x38652001c2047922a2926a38bb409663ab0cf90ab2f306b6a92b901201a431839c08ab2869e5008a658828630421258e510002000080185ffe17ff97f8600ff83f9210a41f4f213d64f2139f,0x10c89678218a41c808926eaadac500e1a3ae4bcc28cbed184284ac88698468e78c200aae71809692029410818e40a314496002000080185f87fffffe57e40220a37e00e11faedabd64ed939f,0x1aca9822e992fb62b8330382504e807105b2920d287bc6a230678a09c3949a821689a490b2062a02e12419058e012288114302000100183ffe1fff91f80395f89f8428c098872dde04ecd3a0,0xb846a8b0a424d3ce88c8e00c1960b849ec148a6ab6f9c81810e21c78058caa450a6204908aea1ab0298648431440228858600e000086005f85fffffe3fe5900842fe18049876ce1e04f2d3a0,0xeb441e81611cdbe3322a4022f2618e4aabb8c08b1a614a020a83929ae2106aa8ac52478018c5a010a71851058608420039228c000084181f81fffffe1fe08858c4fe3942d7aea241f4e7e427,0x18ab20610bb6c04f00a3a48cab20b49a221ce3e51e6963a479a18852210e7025a682e62829292c31002a396294202004310486000182005ffe07ff8df94483f8bf8818e5a7aea2fc84ed8fa7,0xd1242a6049b222e00c5ac0b6f307949388a82beea039a19c1181ac3263a828009a908ba24aa71e59081451039600210c286212000086101ffff81f8848c2fe5fe1943fe0b330ed04b4f5dd9e,0x436a1219ac24b0a382b94d00cbe59cea6aa0f088b860c784686b8490ea8c0886002a682ca1071e4945a249650c00238610840a000100087fffffe08c195f84490589f81fb3cd0ef4b4e9dd9e,0x11e318e2223c82a9ba716fb203452e08e2ac9306864a8d9089651279c428b2098a01820232a3a412e19a29020418e080314592000182005f83fffffe07e21641217e50634b310d0334f5e19e,0x70668e83af8aa22e2451ec3cd82b16300b88ca6118a904b452041679ca928ae22468200aa0e98cb0660448818a30408058e414000004183ffe07ff83f8e507f97f8a31224bcceef334e9e19e,0x90e59a794fb87088a6d02caa312ea803c130dae41882c286a8040cb2448aa18ba099609c38489420669e19240c10008850a58e000100087ffff81f9638627e2fe09257e3574ea0fb64f22fa7,0xa85186ac230e2ea923869bc88090ac8cfb67045a0790d3a61c28481630601e914b22a9a408ba648ea0230a48e008102196414000006103fffffe00a50ff92316203f87fa74ea1b5f4f7db27,0x62073edaa9a2530792e025863003b223af349102aca1a12e1a60ac6a8ba241281829492a31601e70838438019620a09050c112000100183fffffe112007f8a102417f8ffe686cdd9e4eceba0,0x89af1ea34824c9641c03a11408ec0ce0adbe4a6b8862ab06904b80a9882c4126a2588a2650e70229e18c08c50420a480396406000086005ffff87f8230a17e27e50e07e466772e19e4f2eba0,0x634fb2a30f12b8e6b8014b36aba9a422071028609e5a230450a82458261cbaa00831e39a1261a2b12a1008059250c290386204000106003fffffe184381f8c288091f95fdf4ed93a84f22b9f,0xd9ac3ccaa43e32ce98582d2ee289a488a49e10870081418e2169a201479aa2c28270e60c90680442e4aa08041439648810c18a000106003ffff85f902844fe0fe3801fe5dfaf22ba84edab9f,0xa2a71e412594184f3e00220ae3a30ecb0d3661a822bac9261068a0002aa861a71e38c288594490b2e92610628800249051630e000002107f861000965062842103123800967efdfe76cfdb17,0xc00ba863cdb24a0084b22e1029c19a3949a4f96a9e23433aa1052059a2ae1a472a0983047802223ac99239440248800a18c584000002107f87fffffe2fe5040903fe300243cd2f0434e9e5a0,0xb2aacf9ac3489018082e4ba78860458c9a453c728d8ae0e4aa896614b08984a1e68018e09c80ab8c42458c012290202384194000002107ffe17ff85f80297f93f903860c330ccf434f5e5a0,0x21e990d36814298900eaa332f1a72c1300b81a2bbe3964a8a0e9aea8282231050029a11cb1e58621291848858600c11440a08e000084181f87fffffe57e28031027e08439e4f0d3de670d998,0x70a4a4d365a26880a6a38c0e63eb9ec86e80804f2c50ca9032ab2402882248e09660878672e11440a6a6290114382586212300000180085ffe17ff97f92085f81f8639029eaeeebde66ed998,0xb14120a9aba8cbedb049c338024d060bc98a22240e63a59e022a2a688b1061499e31c1201960a43922ae58641208c00450838a000180085fffffe016393f94088287f8df9896ee5de4eed39e,0x5ae886628aacf30cb4790e8e982136f8022480a312e1a714802a2a2984ae59a72478e88650498040cb0811441238018229620c000084181ffff83f905005fe37e2041fe498670d9de4f0d39e,0xba8f34512e9a816630a9cc821a640af8e122008324b367b879272060242c68c1005289aa2a4216ba218e20430a58e182010494000086101fffffe100491f8258a185f8ffa73ced057672dd98,0xaacdbe416638522c9a7a803090421233c80628298ed2ee9c41c89e01ab92398086a96a2498850a82c30418a20e314004482590000100087ffff87f8c09407e3fe28817e427c10ef5766cdd98,0x99673283048c110e341b68ba29839aa2e23e7ac53c02a90262891e70a426488800114a96ba238219a32c11018248e216280314000004087f85fffffe17e39241607e2860a7bf22b574e9db1f,0x524c1eca2390486dbad04e2068860cb2af0ab9cf96a02026a9a72621e9122900a258652882c00c604b8e48600431050a08858e000182101ffe1fff8bf8e311f85f825002273ed94574f5db1f] : List ℕ).getD u 0
  | _ => 0
def autos1 (j : ℕ) := ([0x14d13cd2c91c50c0fbceb8db4cb0bacaa89a48a079c69859449038c288184080fbceb8db4cb0bacaa89a48a079c69859449038c288184080bacaa89a48a079c69859449038c28818408059449038c288184080000184081f8610201651240e30a2061020407efdfc07efdfc0,0x145334f24b147042fbaf36e32d2ec2ab26a2291e81c61a51641230e20a106002f3ee3ad36c32b2ea2a92682271e61a51641230e20a106002b2ea2a92682271e61a51641230e20a10600251641230e20a106002000106003f8418009458c3904841882800be7efdfc07efdfc0,0x28838c4905946987207a48a89acab0bb4cb8dbcebf0c11c52c93cd4d018400208018428838c49059469879c8a09a4aa8baccb0db4eb8fbc08018428838c49059469879c8a09a4aa8bac08018428838c490594000080185f8200610200a20611240e3165407efdfbe7efdfc0,0x20a30e41251661a71e822926a2ab2ec32d36e3af3f04314724b34f45210608000210620a30e41251661a71e822926a2ab2ec32d36e3af3e00210620a30e41251661a71e822926a2ab2e00210620a30e412516000002107f8008418008418828c3904945be7efdfbe7efdfc0,0xf21196c2d38ee241d22c26b4a4a4c84329c0650204da330cbab114e9ef9c00299ad8ae86b92c8e89ef82a96a14f0081cc0cb10e04d0891879288e696a86b8298a908b00a0461480c71048658238a308500404000182101f8608401229640809438600c13f80fe03f7efdfc0,0xe9f114bab30cda21502406329c844a4b4a426d2286e2538ec2d196f20f9c080918d08e04b10c0c81cf00a14a96f8289ec8eb92e86d8a99a71080c614a04b0090898ab82a8669688e79240450030838a582486000100183f8400608c1143860164080922bf7cfe03f7efdfc0,0x83c5c6b303ce93818b49b0a8d13291226c990094048b634caae5447ba73e0806a62b61ba4ae3b27a20be5aa52803c72033042c13823462449e3a259a1aa0ae2a622402c12851832041c19209628e20c014110000086005f8218010a48221058018e50433f80fdf3f7efdfc0,0x7ba544aae34c8b6109419026c912132a8d1b08b4869383ceb305c683c73e00262423413842c33072003c5285aa0be7a23b24ae1ba2b66a641c32051812802c2242a60ae1aa59a3a249e11001420c28e096192000004087f8010218430018e50221058a4bf7cfdf3f7efdfc0,0x1452aace37043146732d4b23af0e34d3a07904a89be5946988a4c2e288080184c32288106f3e71e9a4aa8490b2e51661a8a0080eb8d3638c51671e8a09a4a2a080b2e18420a30e49069851630e412184288080000106081f8418201458810a18e48c4020407efdfbf80fe03f,0x14d0b2adb90c11c4734cc92bce8c3cf31e812426a3e51661a922bb020a002106cb020a184fbc79c926a2a412bac594698822002e3adb430e59479c822926aa8002bac10628838c41261a59438c49010620a002000184003f861000965062842103123800be7efdfbf80fe03f,0x20abb092261a516fa6a1241e84f30c3bcec92b4c9d1c50c0db8b2b4d000218430edb4e3a002822698594bac412a2a92679cfbc18420acb061a41238c288106bac002aa892682279c59400220a10649038c594000002185f800861000903123862842165407efdfbf7cfe03f,0x288c2e8a4698594fa89904a07cd38e33af4b232d1d147042e36aad45208010638cd36eb80808a061a516b2e490aa89a471ef3e106288c3269849030e20a184b2e080a2a9a48a071e51608028818441230e516000080107f8200418200e48c40810a1945be7efdfbf7cfe03f,0x83c44909a9383ce128d30b0b4c45171d022abb298730cda2641292e9e002f9c4aee042346a6528f8289ec0c3b272003ca96918d8a1bab102240aea866963a271049e80c518128b0098a19228e096500308404000086101f8218400a48e01418858240c13f7f0203f7efe03f,0x7ba4cb0188b634c1a6caea894465951522acc34a0538ee246c3210f20080f9c42ce862b66245aaf0081cc8e3307a20bea1499ad08138b922a602ca0461432079241c88e59a1aab8290811020c01458238a486000004183f801060843100962065003922bf7efa03f7efe03f,0xf212106c2e2538e134a2cc5229514658942eaa6c8634c8b70184ca7ba08073eb92138d0899aa140be7a2330c8e81cf005aa6242b6e8642c908b821aa59a88e41c792320614a0402c2a648638a58201420c110000182005f8608011228650039009620433f7f01f3f7efe03f,0xe9f292640da330c1b29aabd02171c450b4b0b28d043ce93909a44883c00273eb101bad8a918a9603c7203b2c0c89ef825286a6234e044ae98ab0012851880c49e7103a2696a860ae22440430850009628e192000100087f8400218c10858240e01418a4bf7ef9f3f7efe03f,0xca901a3ccab12900d02c45ba8388b693c7c6552201212b2e34f098d2673e106a9413a2b4722f024acc0e99891ac8c42ef807a02361b8a16a069880ac71251a88c80e59879002e90aa8430a502406484580388000102181f8408600839411209628c00643f80fdfbf8101fbf,0xd2709834eb2f21205224653c7b69388ba8445d0283290ab03cd01aca873e184a161b82367a0f8042ec8c91a998c0e4acf027222b413aa94a8490a02e79059880e88c51a7120ac988a0638858048440650230a000180103f8600408641628c0141120883bf7cfdfbf8101fbf,0x9b464338cbac4c800949519ef24da2e20e9710b40244ac2b30e6c0a32f9c1065a8e06d8881e03eb903326a46263b0b120bc89cd0ae8452a12a2a4b8041e6163a032269449cb022261a820e01611219009428c000006085f8018211018030a58248450e23f80fdfbf7d01fbf,0xa326c130ec2a44a08b417120ea2e24d9ef151894804c8bad38c6429b4f9c18452ae84d0a89c0bcb123b06266a4332b9003e81ed88e065a81a8226b0249c6943223a061641eb802a412a28c09419011201620e000084007f8210018e20248450030a5901bf7cfdfbf7d01fbf,0xa3293711644ac2a020e8f30b44261b05224e33c782b2f212546e22d2610673e89c236e0652a6a4c0e4acf800bcb90332998a1613ad0a7a03a06947120ac226a841a890ab8041e59888c28c190094580484388000084181f8210600e20a01631250210643f7f01fc07f01fbf,0x9b48b91944c8bac09ef0d3894c06990d02cc3ba800ab12905c4da4ca818473e81e2b4e845a8626c8c42ef0203eb123b091aa941b8d8872232261679002e2a4a0612a988b0249c51a80e20e11201650240630a000006103f8018409018409448c5802883bf7ef9fc07f01fbf,0xd26e22547212b2e0bc7ce35221b04260b40f320e80c2a44b116936a32106f9c7a0d0a13aa16998332b900bcf804acc0e6a452ae0623689c88c59841eb8090a1a8a842260ac7126943a038848458009419028c000180085f8600210641250210a01630e23f7f01fbe7f01fbf,0xca8da45c5290ab003a84c3d02990c068948d39ef02bac4c91948b89b4184f9c722d881b8a9491a3b0b1203ef0242ec8c6265a8e842b481e80e51a49cb0298812aa062a402e79061632230a40650201611220e000102007f8408018838c5802840944901bf7ef9fbe7f01fbf] : List ℕ).getD j 0
def pal11 : Palette := ⟨5, ⟨1,1,1⟩, 12, 0xc40421011030430c10830410c11020430810820410810c1042041, 18⟩
def net11 : Net := ⟨pal11,6,fun i => [p1_3,p1_11,p1_23,p1_31,p1_41].getD (i-1) p1_3⟩
def at11 : Atlas := ⟨net11,⟨1,1,5⟩,fun i => if i=0 then 2 else 1,
  fun i u a => recover 0 (bank1 i (if i=0 then 2*u+a else u))⟩
def grp11 : Changes := ⟨24,fun i => recover 0 (autos1 i)⟩
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 2600 in
theorem arrows11 : atlasCheck at11 := by
  refine six_steps at11 rfl ?_ ?_ ?_ ?_ ?_ ?_
  all_goals decide +kernel
set_option maxHeartbeats 5500000 in
theorem group11 : checkChanges at11 grp11 := by decide +kernel
def pal12 : Palette := ⟨5, ⟨1,1,1⟩, 4, 0x104041101101041041, 12⟩
def net12 : Net := ⟨pal12,6,fun i => [p1_3,p1_11,p1_23,p1_31,p1_41].getD (i-1) p1_3⟩
def at12 : Atlas := ⟨net12,⟨1,1,5⟩,fun i => if i=0 then 0 else 1,
  fun i u a => recover 12 (bank1 i (if i=0 then 2*u+a else u))⟩
def grp12 : Changes := ⟨24,fun i => recover 12 (autos1 i)⟩
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 2600 in
theorem arrows12 : atlasCheck at12 := by
  refine six_steps at12 rfl ?_ ?_ ?_ ?_ ?_ ?_
  all_goals decide +kernel
set_option maxHeartbeats 5500000 in
theorem group12 : checkChanges at12 grp12 := by decide +kernel
def bank2 (i u : ℕ) : ℕ :=
  match i with
  | 0 => ([0x13a94b863e6ba41523514cb3c2849361d07ae3969931ca840742888c8cab000250a9acc82d903b8028ea07246a27845be1b0b88f0c498d2a5040a442859220e00c8ae82671819e2aca9a40649620c10e50a002284088181f8000000000000000000000004082fe1be7efdfbc,0x9ccdd0f9af185932c6cab388ea2184e2148cc2851124509f01c2a43b4bac002216ba40304b4e8ca828b899e81819cf14c842ac3be690a36196980a9241430a382b2092269e704b8862811251038a30621600210800a087f800000000000000000000000407afddbe7efdfbc,0x13a94b863e6ba41523514cb3c2849361d07ae3969931ca840742888c8cab000250a9acc82d903b8028ea07246a27845be1b0b88f0c498d2a5040a442859220e00c8ae82671819e2aca9a40649620c10e50a002284088181f8000000000000000000000004082fe1be7efdfbc,0xeb00903aee411a6dd0a3f11a84b4922c2f1c508d225b29193aa0487ac18434ce9c3bca1e904aaed2cc1a08afb6326210592638522c801a021882602aa1258eb9009c6a211eb0630a91430a20050241618448e10200818bf8000000000000000000000003e7ef5fc27f0dfbe,0x9ccdd0f9af185932c6cab388ea2184e2148cc2851124509f01c2a43b4bac002216ba40304b4e8ca828b899e81819cf14c842ac3be690a36196980a9241430a382b2092269e704b8862811251038a30621600210800a087f800000000000000000000000407afddbe7efdfbc,0xb1f200ace624c968b421473d08a4d32a06c4fa94369c7038b8e402c3a10634c806032894e1849640898cdbe2826b0b34baa1247a8f0e73a52428c1ac78489a70242e3964a8a809a060859009400828c10648e286200085f800000000000000000000000407ef5fbc7eedfbe,0x9ccdd0f9af185932c6cab388ea2184e2148cc2851124509f01c2a43b4bac002216ba40304b4e8ca828b899e81819cf14c842ac3be690a36196980a9241430a382b2092269e704b8862811251038a30621600210800a087f800000000000000000000000407afddbe7efdfbc,0xeb00903aee411a6dd0a3f11a84b4922c2f1c508d225b29193aa0487ac18434ce9c3bca1e904aaed2cc1a08afb6326210592638522c801a021882602aa1258eb9009c6a211eb0630a91430a20050241618448e10200818bf8000000000000000000000003e7ef5fc27f0dfbe,0x13a94b863e6ba41523514cb3c2849361d07ae3969931ca840742888c8cab000250a9acc82d903b8028ea07246a27845be1b0b88f0c498d2a5040a442859220e00c8ae82671819e2aca9a40649620c10e50a002284088181f8000000000000000000000004082fe1be7efdfbc,0xb1f200ace624c968b421473d08a4d32a06c4fa94369c7038b8e402c3a10634c806032894e1849640898cdbe2826b0b34baa1247a8f0e73a52428c1ac78489a70242e3964a8a809a060859009400828c10648e286200085f800000000000000000000000407ef5fbc7eedfbe] : List ℕ).getD u 0
  | 1 => ([0x180b96dc433ec1c62b2c323934681a382ca8484e9494eb107a30274522bc234236312b82e861327aab245b8d3cc1853e29a42602239ca208842801a849e3985aa91032e0a681a50872c01440218e10849628c000000001f80001f8000000000007e20613c7af61c076ee1be,0x845311b8f8e72e6c8b4b04ed9f10c6340109bc1973224aa920a43452e88c8ad0a40e02c138c06a1c9aee94fb66b2f1660891280278c8aa1a0088a8471068ca144a6b0e900622296b9e582012304286510388000000001f80001f80000000001f802060bc8305dc0770e1be,0x51681ee3620a8a4f8e3186841b2d30baab1240009d45324b14734f0429a8f3a490698a2ae3a080822184c32516bac20a9a471ef3e30ed3620a71e00249038c8a0698106594a2a926b2e08018449051638c20a000000001f80000080000000000084207fba7efdfbc76fe1bc,0x10c13cd1c52c94d07020104acaaec34c8611a60c3be922288db87a0594a26f3adb438cfbc79c926288b2e594cb01068a0002eb8aa861a412bac9a4aa851618461a82230e41208079c28859441210600230e20a000000001f80002000000000000188103fc47efdfc276fddbc,0x14d10a8824a928cc586f26400d183447b73c12ad21ab9c3bee46c1410223ac8aaa231e0a04a42185bcc9adbe53aba67281b0e04b003902b47ae58a8980243ac99252831a41c12a20280618a10c480096414388000000001f8007e00000000000018807e0c27b061be76eddbe,0x14d09c089e42d3a453a112a3208e6a11cce490caa98730f8d1365ae006f0a23482870e88099068af94630f34e1692ca9ec841ba0ae48cd88b1c2146a0982b8c424a9660e792a0600a12220438609050059228c000000001f8007e000000000000189f8014282f5dbe770ddbe] : List ℕ).getD u 0
  | 2 => ([0x12cf43f4b611ec33316ba7223042ea061ae12d2d10ea2af0690870a310546002e1cc3e910cba2927985b6094abc2289a0b3410cb9a00e88640229488499601c18e8284ae608a8c6a4b1e000000000000000000284088181f8000008000000000010220604672fd9b87efdfb4,0x1348fd2e50806d2f3b054aa4293d01a7b6632446a8cb2613a2a221c48f1160027baf324a6e3040869cd14580fa8a8a8a4dae38662c3021200125881a0524782304aa2b1029a3a899872e00000000000000000010800a087f800000800000000001022060468afe5b87efdfb4,0xab65a8e1e3bc026c4444b40c63e29d4cd01221522c0b33a093b1b4ba21066c2f8a79400e22c9b0604b9619cea04aa93868cd10f328a80b691c6a88ae99232ca9419880029e382584210000000000000000000188282101f800000800000000000841880467ee5fb47ecdfb8,0x8aed46ea484ec82b485084c135270af98351291130980f0e7b8a16daa1846c2d82a22cbc43431ae24a9283a7065ae118c26b0838051e2be40811608e78a02060652ab0c4a6ba2a1a72400000000000000000000408a207f800020000000000002061020387ee5fca7f2dfb8,0x8bb0841d0601116d274c82b683ec2ac9cbc0a4622c3b8f1a0a534e79048c54ad12bb02b2d9403c98c724a1ab38598a9e1a2204382fa0e900a2690294724a0498819e60e02a58c812b2e000000000000000000108086281f8007e08000000000010207e23676f63ba6eee3b8,0xf241c148409a546cd0a0929ee2efb4b3072708b12ad8c63a88134e4a0391216436cacc085b4f823a499e62aeae69472880418a00c8bc4b880049858899e1aa2a470431aa02394422b2e000000000000000000284006089f8007e080000000000103f801b68705bba6f0e3b8,0xe3533ee96a92a4684e748152614030bbc282210c8e1c509a8d031f2a6940dac1881000a0d1c6aa9a86103b02aef14592da27b832ccbe93a320b265100242aa216698a2e0a238671211e000000000000000000282206101f80001f8000000000007e1880b67b0ddb86ede3ba,0xcb6fce53c42d12679d30729b4025b0b88e8a03448d1846414a480ea490a2ab82840868807b6a18aa449ac8cb085be414834e9cb8ef30e2688e92e496982a0850a698b2a80010c41e706000000000000000000008286085f80001f80000000001f8018813682ee1b86f1e3ba,0x12283a0953018146312d002ba22ec160d06ca1cc71e9c4b10f153bedb28c2ab89b8c3c3ae73ad20510f9622c33269292a628d9e02218210a19c790304020aac61a2942280a6592ba43a200000000000000000010218a201f8007e00000000000020607e1487aeddc66eddbba,0x9ca78d4226c31063b240808af2ec0051948521d3a11a84aa5bafccd39024dacea4fb2b0ce1e8b649653cb8ac0e418a26a9a73480200420678449c18e882ba861a588a8a9004149ac80c00000000000000000000418808bf8007e000000000000207f800c8830e1c66f1dbba,0x8133cc022e98336ac42c299cc2cd3ebb87ca22943319468215300693c40f216e12f22300286120a1c51abbaa987a690e0bed16230b32d90bac89050e0a868c11c90aa867a621661202000000000000000000020218010bf80003f8000000000007e0841c877063c46eedbb8,0x41f3cc9026bce0eb091a902e732ab0fa0d8b2529b45c4019406142ea231254a43a83e08e1088867aa616e2c6a891c326f00536c8ac2e4b4bac4a0316a8039878622612891c50a41a88200000000000000000000a182205f80003f80000000001f8008424886f5bc46f0dbb8] : List ℕ).getD u 0
  | 3 => ([0x71e816446f8ea8420a3329a50980c5222f4ae50d14028b92c373cce866d2b4012401850e30ab9a236192b3ca3e0b083a7109b4c96e2a7a200000000000000000000000000000000000020601210e59440a08c20408600bf80000080000000000102189fb266e53ce772e1aa,0x81c51f11233e1ac28e228d408806cb1ba937233496982430e2f3cc13d4190aa98668231620e62cd0a404faef2ac80e2249eda4530a3a81c00000000000000000000000000000000000010a40230659421238010a006203f80000080000000000102189fb29716bce76ce1aa,0x1c98c19a218d83197312d2e93c7be5052b02b912d448840aceeb34a23c2428a92110c8298eeb660cfb8786c2eb2483c89cd1a016a1428800000000000000000000000000000000000058218e10a48c21440020600408bf8007e00000000000018807e0bc7abedca76be9be,0x7023a860468a03914e532422c20e96fc8188bc6dab2d309f32cd3c95100c992428486030324d3839aebc11cb329aefa27a06365025aa28800000000000000000000000000000000000001430420639058a09218a084201f8007e000000000000189f8013c833d1ca773e9be,0x10d27c9032e9d104c4eb1af4c8a8e4af8e0d09ab188510ba00243065b6d12298a1a612c9088a9a0e8290eaaeb1e5b0e3410050cf3e19cd8800000000000000000000000000000000000010a01650c19048e08808800610bf8007e08000000000010207e2429adddb4577ddbe,0x14412a0d4273c1c6bab33a6253b69bf2003294c4b0a4967b088210ee1443268862a41a4b02208a4038326b2872ec94dba086396f3e7842b4000000000000000000000000000000000000206502396484310280280086205f8007e080000000000103f801c2631e1b4567ddbe,0x11d0d9c532040fb422c444f2b302ba6e43392106c0e3286a27d322129858a93ae90cb0d2c524b9c02830ad8e4aa20663c99e138816fa268200000000000000000000000000000000000050c08a40010e48658808a100207f8007e08000000000010207e23c6f34fbe770d5b4,0x14c4738d17082cbe292abb1ceb30036a4d00642e10c98e9194207ca6c8214f224b8cb0bb69967aca8220e334a1010af9a724e8652283c01800000000000000000000000000000000000039620009230611029420010218bf8007e080000000000103f801bc8ec6fbe76ed5b4,0x13e71a93a1ca58930c482518b3cd1ebc122b3b6042a454b828e9b24508231b002a60e91a8267bc23209642c10a4b0728bb4eb88b6f8c19400000000000000000000000000000000000040021418e09610a312284180203f8007e00000000000020607e13c9f057c0576e1b4,0xf8661cf2320429539039602a6b2eb084b0ccb02e411a6dd0308d2949291ebc4a0231a626922f9cc0a500b92206c90a9edaceb8d203bc58400000000000000000000000000000000000009258a30450020640e10818200bf8007e000000000000207f800bc5ef67c0568e1b4,0x321152b819e3a22b44c833d4266aab08c25011118b9c0ccea10b6fa91ce5d2a0460250cb127b23be40859cba01ba8b6c26ab42a46bce0000000000000000000000000000000000000018a01030e502584212282004207f80002000000000000206085fcc8ace5aa769ddb0,0xd02586dc880490c210c8f2d2e98a2ab2e2c28c649a7313807bce409bf3454141aa01a39642ec1cf0c2927948ace04d20932da8988f980ba00000000000000000000000000000000000020448230e01619440a00808418bf80002000000000000206085fcc732d9aa775ddb0,0xfa7038f1e04ec1c6931a308abacaa863b4ca3b24083241212361960b514d414e8263e226a36ca4834138b2251e48a33c730b9058e680a8600000000000000000000000000000000000058038c09210850640a286102201f80000080000000000102189fb28b2e5d4769e1b0,0xa3edc283b30272e64444093022ca9a9d0f0d212d0a88e786e4a504c813c65d2038f1a90ad2a9b0da2e8682e716210f8ec9e4ac31409812800000000000000000000000000000000000009438c40028611621218810008bf80000080000000000102189fb272cd9d4775e1b0,0x4d2a3420d4369c70380ad3432a0c3ac9aa8058e44e50a1488bc7181be7a4bc4116f0e834e3ab367aa4321884ae0142b073e8a499868c0a800000000000000000000000000000000000001410c29648218840e280086205f80001f8000000000007e1880c29ef57be576ddb4,0x1410ca638ae53129080dceac902e7b4f2c61409234c217286ea469cf848a11b050633eda2e3ad2ea1cc12284b10582c88f1e9a06a4398a8000000000000000000000000000000000000058238650801028431208800610bf80001f80000000001f801881425f067be568ddb4,0x121b29e8506243a6304b901c1328d80c2d3c6eaa48afb20c25b4e1d152508f22600f208941ba91c6be284428d0c3880aab1e5a6daec32e1200000000000000000000000000000000000018c48200858e404294286084009f80003f8000000000007e0841c26ec4fc0770e9b4,0x64a84949e89aa0c3b01844cf0b89ae0ccabd110b08d3f000c9473744629693a09a8be5a0e047a6f18188a923b628ca0072e914b34c3243a000000000000000000000000000000000000384010282314192588188004283f80003f80000000001f800842428f36fc076ee9b4,0x5383840a2c1e5922ad152a0c048fa6dce918eccaaf186f1d0b484b050c90688d0a11efbc58e182eb6532b9ca2c98ce00922808c12690a9800000000000000000000000000000000000011258e09418840c28010818200bf80003f8000000000007e0841bc9b1ddca577e1be,0xd9618c90082e414246aa74023bf2b8a2333c6ad3b014473acc121f4c24b4298236706fbc314004d38c167acbaa3a40ba8262a24324986a8000000000000000000000000000000000000406314580284392088284180203f80003f80000000001f8008423c62de1ca567e1be,0x1424f34b4c7c34caab71ae20723e5ba830890c953c4e0029a118a0e09c34099220aa96094d9881e8beba6cac704f3a68ee3490cc00192a1000000000000000000000000000000000000040e18810c500296092008102287f80001f8000000000007e2061427b3edb476bd5be,0x8d2cbb3ab021250b44e0ac4a114f9ef24bb44cc5c60b660868632670108e42820a5285806b4722f2092cbb019ee3e318dba3a60b24044aa000000000000000000000000000000000000312284386096508400282100189f80001f80000000001f802060c282bd1b4773d5be,0xf0534ebb8c100a65d2cc8da4ec729a023034a0838ab06f8c4c47947206510aa720ea8c149367928b8032abcbbe1102b4b1838858c09a1a600000000000000000000000000000000000051618c090284488380088180285f80002000000000000206085fcc67153b0772ddaa,0x1bb34edb04aea005354392bc8c9102642926c8c28812a3bf1905a079d49ab4089eab85b2d2641cea0c02fa8f2c486d886ae28c39460090400000000000000000000000000000000000051638448018829008c280182109f80002000000000000206085fcc96e6bb076cddaa] : List ℕ).getD u 0
  | 4 => ([0x88321a4d0b0653e91cbb47d22a664434223900058ed8484ec46eca42acbca4c000000000000000000000000000000000000000000000000110b8e89a58a79402c09822a48ca069a481c59228c01440220438608800610bf8007e08000000000008407e1d47abd1cc56bd1b8,0x2464b49012af968b0720c8941aa0f18b042d9408c1b931f12f23cb12eb53a600000000000000000000000000000000000000000000000048632c62021459cb82680a0a39012a9a47a241438858201218a10c280086205f8007e080000000000085f80254833edcc573d1b8,0x91f41b14af48d8c98042eaac09c3850c04a34873945b3330f88e2883a2b464600000000000000000000000000000000000000000000000028419639471eaa0b024ae6a2a0899062400c19601448831038a102088284007f80003f80000000001f801021aa8f34fb8570edb2,0x8226532472ba3b8a120acc00a8c7401910d094c116d14bce2be9b6f1ec8911a00000000000000000000000000000000000000000000000018850458c71e8a802eb108182aa4a499a38250458229048e20c006280204183f80003f8000000000007e10222a6ec6fb856eedb2,0x9b2a9c2cb09ebccf365d2fb00891ba486e1a90e1408a8b1138c015234645420000000000000000000000000000000000000000000000000696b884a0328b0e72252401e0a610629062a19240229431610020e18a084201f8007e00000000000020607e12a9ade1b2477e9b8,0xd2872d2088413b0e94e3f400bc4290f361226063429a44aa3cc582ccb19a7d20000000000000000000000000000000000000000000000005182ac890a8e32e81e996702900106488a1a40401258850e08630a20600408bf8007e000000000000207f800aa631ddb2467e9b8,0x12846ac834fc008ea8b43621d3a49a31c2199352548cb040059313c338bbaa1e000000000000000000000000000000000000000000000000b16084880b88998286a1c30e49eaa481051a48650459038a08800c20018a085f8007e00000000000020607e12a5ef67b8468e9b2,0x1c8a98c9f0be300b5220ae4c7288c490504e69744abb4092414ec6d8ef3082600000000000000000000000000000000000000000000000052e1800a02ac6a41087aa30e7109a84a261611019649420c28038208a188101f8007e000000000000207f800aa9f057b8476e9b2,0x61094429a01e2130160c6326fb33d01ab33d24ada87423a2e3ad2cb854b0814000000000000000000000000000000000000000000000000b885920a272aa06b0492032668a61e40e50040010e21619231408a08020a107f8000200000000000018808403a66b53d6678e5b2,0x49b1a260880240b08050f13ea4cd054ceb4aeb922701c90cf36ab21b0bd059e0000000000000000000000000000000000000000000000002ac414800a1e12a1ae8a690e21871a31209609230650a40458e200080288185f8000200000000000018808403a9746bd6666e5b2,0x320228682e4f31122a2a6d2239ecbf4ac942504f2e037446706617130eca4c000000000000000000000000000000000000000000000000058a82450269eaae20070c60e1261a2b10a1230621039250008a11610800a087f8007e08000000000008407e1a486d63a8574e9ac,0x78e98a0193364cf288b32a0c934850fa2a9703a1b0e0315211c51abc723d0900000000000000000000000000000000000000000000000002149a2016718b2808a39e31a9068044ae42a10e48a40c096200506284088181f8007e080000000000085f802247725ba856ae9ac,0xb32f8af20e2ec133caac610d443152ea80027483a22181910147b531a5b692600000000000000000000000000000000000000000000000090661012e58238a4aa8806a878870cb2681458848608a31440038410008a189f8007e00000000000020607e12492ee9d256dd5a8,0xd2a23e7bac3642f32d2071523c703d40299c00d2a468a4845c2ca064ee14a2200000000000000000000000000000000000000000000000012649ab0601420ca100a0a9829c39e92e5a229411020058e09218c084008287f8007e000000000000207f800a46b0d5d2571d5a8,0x8eb3adb4fc4b931ab3332c8e110cef1a1085a071ea0688b03140052462748c00000000000000000000000000000000000000000000000059022008e02810a314b981ac91a72a49e9a209418800a31048458e10620a003f80000080000000000084188044a2cf1b2669d9a8,0x300f2acb91be43114eb48d372c04bb30661429c7a0126224bc20d2896a1a3d000000000000000000000000000000000000000000000000049488a300a8220658e6acb84626a1e71082458028420248e190314184288003f800000800000000000841880445b2cdb2675d9a8,0x5a34830ae90898481e70a5181cce9304adb522d3c4c10fc6e32abc00c6a83d000000000000000000000000000000000000000000000000092041c7a899812eb1a3961880aa00c2a251239208810a01640631408020a107f8000200000000000020610203aa32f1cc669e5a8,0x914050c402a21a879c8162046bd3c243924acccac64af13ed36eac38299948c0000000000000000000000000000000000000000000000008a6792a9c6a4b0662e50c284a0038280841640c28020650211258e080288185f8000200000000000020610203a5accdcc675e5a8,0x139883309611229a94a3007260d0f4118f4c41c8b4cb90db0e9ef88ab4538a22000000000000000000000000000000000000000000000000896ba478e70a62a8024283085001ac69298439600840450a48218c18a200103f80001f8000000000007e1880da930e9ac56de9a8,0x6ccd1e54040660888f21c080a3b4c50d03051ab2ce4b0bb883c2becacd969260000000000000000000000000000000000000000000000005209ac31c21ea1a022a9228e096b844181a450c282192216010384206282005f80001f80000000001f8018815a6aed5ac571e9a8,0x11ae6947054c40b8c06ec05aa8bf420d24328cac24b392dcc6002a639ef49090000000000000000000000000000000000000000000000000a90b921201a468c78e282a2c61c5808a650858231029238400850600620210bf80003f8000000000007e10225a87263d6574d5ac,0xc4459819d1d0d80bbc1150a4b52fb278e8b498aac844d3b809aa0880d2ba4c00000000000000000000000000000000000000000000000004a842c88698439831c008baa79a09492029601448e40818c282116182280205f80003f80000000001f801021da76d5bd656ad5ac,0xc06caadbc3247409c8e3b2ad3d2135328fc43940422900a02188c669342e59e00000000000000000000000000000000000000000000000058248c69c6083a49a2b86a847a8020510b0a11029418c48239620010620a003f8000008000000000010220604467453a8678d9b2,0x12eb34eb888f09ca372c8f4ca8744ecbe98d1825c048878068b124418c5281400000000000000000000000000000000000000000000000001439079829a98c82412c1a8a9c88249622e48658838401050c08a184288003f8000008000000000010220604496b6ba8666d9b2,0x3b71ba510482d2f2d059b3c0125122a1d3382894ac00cfc27b262b206c3c826000000000000000000000000000000000000000000000000598892a2641c38ca9e20491ab0a802006b9430851258640400a382004206283f80001f8000000000007e1880d45f067c6468d5b2,0xe0cf44496010c332154cc6070c68a694e708dd02aa38303ed20b1a14aeaea1e00000000000000000000000000000000000000000000000069442092a79238c72818a62622e0221025ac28e41611419220200c102286009f80001f80000000001f801881549ef57c6476d5b2,0x12b209730ea9292708c198884dbc40b12e050fb853ac4f020248b1ca346c67d20000000000000000000000000000000000000000000000006a821218402409c5a67a0b8c3aa422b0a61439421648011018230a282100189f80001f8000000000007e1880d49b1e1cc477d5b8,0xd4850034e42ca230043a46b8192ec6202c3f496dbd32e7c328a72aca7119420000000000000000000000000000000000000000000000000a9840a18498278091489c3aca0c81222e59a58c50a09048600420e008102287f80001f80000000001f8018815462dddcc467d5b8,0x7bcda6f8b3ae53458532544240701c32a030b024a8e0eecb1c94988a023311a00000000000000000000000000000000000000000000000008e6a6912a8a62042cb80a2279c31611420639240a09611430800608610800bf8007e080000000000085f802548ec4fc6570d1b2,0xea0a3823ec4cc9654e1d289304210e702b2ab9002633723d2c46d07a4d0a64600000000000000000000000000000000000000000000000030091842622889ab920ac82a79c50e58610a40c21250058628e10218010a203f8007e08000000000008407e1d46f36fc656ed1b2,0x4acf48bc47cce063025370c02c63a86d023281cc225bea84453298900d3b3a600000000000000000000000000000000000000000000000089e926a8440e2a801a0ae716508818b0c19248009620e51028610c10818200bf80003f8000000000007e10222a7b3d1b256bedb8,0xa912bb1b13a0136396040e0908d11898b49ed2e724f941ad4126c80a2f32a4c0000000000000000000000000000000000000000000000007209261a8312a88602b0051e2966a23ae40409050030a496108386284180203f80003f80000000001f801021aa82bedb2573edb8] : List ℕ).getD u 0
  | 5 => ([0x712aae39e608e02ea432800ad3e5b2684f06da6830414b2249e32059a128b0090898ab821aa5183a241c384308592190294002182280205f80002000000000000188084056aeff7a87efdf96,0x41eb2870c29a03a9b8a8e202f36c1419813e934ca259282e71088e614a860ae2a622402ca0469680c79218c28e41448458800200620210bf800020000000000001880840564efc7a87efdf96,0xa06b0291c49ee0cf1ad1628edb222a026130ba262043e53a32269471202e90a1a8a84226b0241e59880e41650220030a184392206282005f800000800000000001022060287e9dfe87fbdfa8,0xe94f908188aec04980a88cb638a5b46bc3387927240ac1a83a06167900ac98812aa062a4b8049c51a88c28c00809459010639210008a189f800020000000000001880840567e9df967e3dfa8,0x49cf081968aea00c0afb80a498c7a042ca8e534cba6b611849651892889eb801021ac98ea8c21c2a069000e58a19448c110088002184289f80001f8000000000007e1880b6a74f3d85e5e7a6,0x7902be504b200aa232ebc9803a489cb92328d96e30d18686510696aa67200ac006b843243a878a888498302214584390486280002184289f80001f80000000001f8018813656acbd85f9e7a6,0xeb45a879a42cf0e1be2222ae636e30c8470caa48000a65121900a678e21230091a5222aa628116720b2e18848038451629030208a206005f8007e080000000000103f801986eee7a83edefa6,0xdb8a9461cb9233ef0480ab08d1acba1b039e9a80a290041648490031c40a08e626816a08a9a50689eb2e28409018c51648800e200286103f8007e08000000000010207e2188f0d7a83f1efa6,0xfb8f3a33452e29a826782700a044b2218b16d8ec109221aab0a80e40860c88269612499402848679caae31009638448a194008204182281f80002000000000000188103fa05ae65c22e6efbc,0xebce3ed8eb1660892201c09e1aac1068a52e3344b2826a0422e32229239a0205189865a4a8211079cb2848e50018c21058428210a180089f80002000000000000188103fa0a3159c22f8efbc,0x99c782f8e486c88830b36f18a1a03ab90e24296894a8c13488e18a314090b18912a1a7087845a0026baa50600831009629210e008102287f80003f8000000000007e0841b6768fbb86f1f3b8,0x7a401c33c1102b0ca2d2e6be62ae024ac9ba5085a03a8d8632020458e4806ae42662a29e19c894902a2c11628248e500408306282100189f80003f80000000001f80084236876c3b86edf3b8,0x21c9ac6be416a18e2002ed1410289ecb632a2bac123bc1a4b10b98a9402681c69290a58e08819e12232858819201010e28250c202284181f80001f80000000001f802060c846ee3c62e1dbb8,0x78aba4f185126aa8bab025b6006720d30a0ee08432f8c9844ae6ac5a89027a2418226314280704806a8e29440448230600839600a204087f80001f8000000000007e206148b70dbc62fddbb8,0xaa879c412594184fbc080288eb830ecb0d3661a8a0bac9a48a0594106bac30e20aaa800271e61a92641241251600218428830e080106289f80002000000000000188103fe87efdfc82efcbb6,0x42a9287b2f18f88280706bac98ed0cd925b80a253081a13a5267a030e1ae282588122724a98400a126ac20e19609201030a50418200a109f80001f8000000000007e20611e6b351e26ead79c,0xa12aa6c1c6be2bc08811ebac3243b6434e94800c96622e0691689c30eb0400829480699e6a809242ab9830a50440048220e196006088285f80001f80000000001f8020609e92c6de26f4d79c,0x61cfa04aac0a9b4b0e42869ee1653af2232e936c8810008642291a00810c98a51c58eaa8486798ba0b0250248a58830419000e188004283f80002000000000000206085fa072b71c23ecf3bc,0x79a8bca10232da432ea9271853ae1683eb0ed262b0086100812626282386224796314aa811069c8ac02e01621029418e484302286084009f80002000000000000206085fa08b44dc23f2f3bc,0x32a980a2e79a5bc4081b2d24384738fba822d8a518092b3078a81471a9a418862c00ea105aab9230488219458438a48040220c286008103f80003f8000000000007e0841e0632559c5f6e39c,0xa0e0a4b2a61cf94292c049b618ce9ee3c822234696400cae21c5a261e9a4284b9a3024aaa1442c18e02058419420c09001238a18808a005f80003f80000000001f800842609ad699c5e8e39c,0x51aa1291872688603428233cf9020e12cab8dba5b0bb27a0b0c4a042e09e20472a69850e1a48a899600a11400e49028220658c20408600bf80001f8000000000007e18809886de3a63f3efa8,0x61642a6a691e120d82008f8e4bc30ab86ea8e34c94c2c89c3ae890b1270018aa1e698316984aa052420258630249000810a39410a006203f80001f80000000001f80188118771dba63ebefa8,0x722b30532d38a3a1ae28cf123be2000b68047a499aa9059808891482a12658c61a7a828601c4ac422b8e20041208c196284394088180285f8007e00000000000020607e166871e3d83f3cfa8,0x81ecaec16eb6e2ab0438843ef0c08ad001a299c6244a86942805a6a2290639461aa9c108782b9081232c08a41238050418858c280182109f8007e000000000000207f800e676ddbd83ebcfa8,0xbb201059ad088a0f387ba306da613048a53e718aac9023a8800386b10528a9208c6ae10a92679889670840230850611648038a100282207f8007e08000000000010207e21e62d55e25f6db9c,0xc2c4826142b68a0ebee1c10e934c86210f1669eba8026a8c0a210c4aea96428380b1820692669c52029e01228e11650609020c08420018bf8007e080000000000103f8019e9b269e25e8db9c,0x4182c0a9b43acfa05b8e9461c4aab8c936c88428f2269eb80b2271a404a2a50c59e90818e08a9984a038650a40858011230220010218bf80000080000000000102189fde73471bc3eccbbc,0x182004232da4b8c8bce945b879aa103acd262b0a9283e7180ac82e61e192a2a3967142a63042006a489010c21629209440600e08a100207f80000080000000000102189fde8ab4dbc3f2cbbc,0x1b88985b202053ad10d8e90cb2e784202f0af9a7309aa4a862ea90482a1a7a61a050a20012c38c7225a409201011428c38819610a202181f8007e00000000000018807e0e06ac519c6eae79c,0xe846a0c14882e164b63343a6b2e19c00a23e63cc9ea24a90b1a4a801062a91c88421608ab8638c81e99440048258638828c504204280087f8007e000000000000189f801609336d9c6f4e79c,0x926b2e822698db4c3238ce3a20a002f3e10651649071ea2a4909a469879c080a2a28838cb2e18451682210608059449020a30e20a184003f80000080000000000084207f967efdfb62eff3b6,0x12633ec902383a8c3481c180d960acea2a9a49463c92e29e3aa1a011c00a50c98861089e0a4a16b1ab9218c09211050a200396182108281f8007e000000000000189f80136470e3b82e1e3b8,0x906f0e4b0e8aa8cdb27a2084534b80838628590f9ab26708a0c8847862023962a449a72098052a62e42c38440048621608a50c00610a089f8007e00000000000018807e0b6b6edbb82fde3b8,0x1b6a0e816214ea6b120b8a98f9abb48b2c0a404f0c70091eb280a452270678aa98990b9a01239610880c01439208a58421030620600408bf8007e08000000000010207e248776fbc66f1cbb8,0xd0432a52258a93842ee806a863cdacc202321923be09e726aae98081611e21c6a84a462c40250c2863a258240c20019448a10e18a084201f8007e080000000000103f801c8868c3c66edcbb8,0x1289a0c92d0cb9429a430a867827008a42185ac3b6fb8f3aa2c71e4040aa9161a661480068e48a88cb88408306014392116282202006285f80000080000000000084207fde5b165bc2e6cfbc,0xa868a44303b65ac608c9212801c09e9a068ab94d0cebce3ebaa71e192a0052690459a0a23182103a02ac29210e58240c50600800a086109f80000080000000000084207fdea2e59bc2f8cfbc,0x590024882a2678ec06eb26b422c2a013cf8c4ae71852ae36bac7a21946aa2285a099838229070c02411259430640210a21200e08418a009f80003f80000000001f800842666f0e7d63edcfa6,0x49498202092a31c132c38d98b8a888f863bcb1069ea16d3abac81c584a18a8a8946a400c48839e98240659410e01220640a302100188283f80003f8000000000007e0841e68eed7d63f1cfa6,0x19a634c385b6a0c4ae72290e026f3ac88a8282c114f8a41e61222229ea0e90c12e180b0281c9aa59a41440e11650808c19228020a106081f8007e00000000000020607e148a6af3a65e5d7a6,0x604d9aeb2d143aab1081e326902e3e2b0028ba258623c71241a80a70832a3a6b0608402e7a2a2461459231250629638040408820a106081f8007e000000000000207f800c8574cba65f9d7a6] : List ℕ).getD u 0
  | _ => 0
def autos2 (j : ℕ) := ([0x14d13cd2c91c50c0fbceb8db4cb0bacaa89a48a079c69859449038c288184080fbceb8db4cb0bacaa89a48a079c69859449038c288184080bacaa89a48a079c69859449038c28818408059449038c288184080288184081f800020000000000002061020407efdfc07efdfc0,0x145334f24b147042fbaf36e32d2ec2ab26a2291e81c61a51641230e20a106002f3ee3ad36c32b2ea2a92682271e61a51641230e20a106002b2ea2a92682271e61a51641230e20a10600251641230e20a10600220a184003f8000200000000000018808403e7efdfc07efdfc0,0x28838c4905946987207a48a89acab0bb4cb8dbcebf0c11c52c93cd4d018400208018428838c49059469879c8a09a4aa8baccb0db4eb8fbc08018428838c49059469879c8a09a4aa8bac28838c490594184002080106289f800000800000000001022060407efdfbe7efdfc0,0x20a30e41251661a71e822926a2ab2ec32d36e3af3f04314724b34f45210608000210620a30e41251661a71e822926a2ab2ec32d36e3af3e00210620a30e41251661a71e822926a2ab2e20a30e41251610608000210620bf8000008000000000008418803e7efdfbe7efdfc0] : List ℕ).getD j 0
def pal21 : Palette := ⟨3, ⟨1,0,0⟩, 5, 0x2081042042041041040001, 2⟩
def net21 : Net := ⟨pal21,6,fun i => [p2_5,p2_11,p2_23,p2_31,p2_41].getD (i-1) p2_5⟩
def at21 : Atlas := ⟨net21,⟨1,2,3⟩,fun i => if i=0 then 2 else 1,
  fun i u a => recover 0 (bank2 i (if i=0 then 2*u+a else u))⟩
def grp21 : Changes := ⟨4,fun i => recover 0 (autos2 i)⟩
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 2600 in
theorem arrows21 : atlasCheck at21 := by
  refine six_steps at21 rfl ?_ ?_ ?_ ?_ ?_ ?_
  all_goals decide +kernel
set_option maxHeartbeats 5500000 in
theorem group21 : checkChanges at21 grp21 := by decide +kernel
def pal22 : Palette := ⟨3, ⟨1,0,0⟩, 2, 0x2040041, 4⟩
def net22 : Net := ⟨pal22,6,fun i => [p2_5,p2_11,p2_23,p2_31,p2_41].getD (i-1) p2_5⟩
def at22 : Atlas := ⟨net22,⟨1,2,3⟩,fun i => if i=0 then 0 else 1,
  fun i u a => recover 12 (bank2 i (if i=0 then 2*u+a else u))⟩
def grp22 : Changes := ⟨4,fun i => recover 12 (autos2 i)⟩
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 2600 in
theorem arrows22 : atlasCheck at22 := by
  refine six_steps at22 rfl ?_ ?_ ?_ ?_ ?_ ?_
  all_goals decide +kernel
set_option maxHeartbeats 5500000 in
theorem group22 : checkChanges at22 grp22 := by decide +kernel
end MWLocal

/-! Packed hints for the checker. A zero digit indicates absence.
Each other digit chooses one direction or color. The decoder only
supplies possible certificates, whose validity is checked afterwards. -/
namespace MWLocal

def addDigit (i u w : ℕ) : ℕ :=
  if u=0 then w else (w >>> 4 <<< 13) + 16*(64*i+(u-1)) + (w%16+1)

def getRow (wordAt : ℕ → ℕ) (raw : ℕ → ℕ) (bits i : ℕ) : ℕ :=
  if i=0 then 1009 else
  let z := raw i
  let w := wordAt (z%(1<<<bits))
  let t := z >>> bits
  let c := if t%4=1 then 1 + 4*letter w ((t>>>2)%8) + ((t>>>5)<<<11) else t
  w + (c<<<72)

def getLeg (wordAt : ℕ → ℕ) (bits u : ℕ) : Leg :=
  ⟨u%64,(u>>>6)%2,(u>>>7)%64,(u>>>13)%64, u>>>(19+bits),
   wordAt ((u>>>19)%(1<<<bits))⟩
def turn (wordAt : ℕ → ℕ) (bits i n w a : ℕ) (t x y z : ℤ) : Spin :=
  ⟨i,(List.range n).map (fun j => getLeg wordAt bits (read a w j)),t,⟨x,y,z⟩⟩
def blank : Spin := ⟨0,[],0,⟨0,0,0⟩⟩
end MWLocal

/-! From a primitive vector to the available local directions.
Only the residue of its norm and general properties of the tables
are used in this step. -/
namespace MWLocal

def Locked (D : Form) (m : ℤ) (P : Vec → Prop) (S : Set Vec) : Prop :=
  ∀ x ∈ S, red x = x ∧ D.q x % level = m/D.f % level ∧
    (∀ d : ℤ, 1 < d → d ∣ level → ¬ (∀ j, d ∣ x j)) ∧ P x

def Wins (D : Form) (m : ℤ) (P : Vec → Prop) : Prop :=
  ∀ S : Set Vec, S.Nonempty → Locked D m P S → Exit D S

def Covered (D : Form) (p : Plane) : Prop :=
  ∀ x : R3, ¬ ((p.p:ℤ) ∣ x.a ∧ (p.p:ℤ) ∣ x.b ∧ (p.p:ℤ) ∣ x.c) →
    p.offers x (p.need (D.pair x x))

def usable (t : Atlas) : Bool :=
  decide (0 < t.b.g.p) && decide ((t.b.g.p:ℤ) ∣ level) &&
    decide (t.b.g.count ≤ 63) && paintCheck t.D t.b.g &&
    sweep t.b.size fun i => i == 0 ||
      (decide (1 < (t.b.plane i).p) && decide ((↑(t.b.plane i).p:ℤ) ∣ level) &&
        decide ((t.b.plane i).p + 1 ≤ 63))

structure Basis (t : Atlas) (g : Changes) : Prop where
  valid : atlasCheck t
  group : checkChanges t g
  tests : usable t
  lines : ∀ i, 0 < i → i < t.b.size → Covered t.D (t.b.plane i)

def Adequate (r : Trial) (m : ℤ) : Prop :=
  r.t.b.g.accept (m/r.t.D.f) ∧ r.need 0 ≤ 1 ∧
    ∀ i, 0 < i → i < r.t.b.size → r.need i ≤ (r.t.b.plane i).need (m/r.t.D.f)

def Prepared (D : Form) (m : ℤ) (P : Vec → Prop) (G : Palette) : Prop :=
  ∀ S, Set.Nonempty S → Locked D m P S → ¬ Exit D S →
    Shaded G S ∧ ∃ x ∈ S, Oriented G x

variable {D : Form} {S : Set Vec} {x : Vec} {P : Vec → Prop} {m : ℤ}
    {r : Trial} {p : Plane}

theorem Locked.norm (h : Locked D m P S) (hx : x ∈ S) {a : ℤ} (d : a ∣ level) :
    D.q x ≡ m/D.f [ZMOD a] :=
  Int.ModEq.of_dvd d (show D.q x ≡ m/D.f [ZMOD level] from (h x hx).2.1)

theorem Locked.offers (h : Locked D m P S) (hx : x ∈ S) (co : Covered D p)
    (lt : 1 < p.p) (dv : (p.p:ℤ) ∣ level) : p.offers (box x) (p.need (m/D.f)) := by
  have prim : ¬ ((p.p:ℤ) ∣ (box x).a ∧ (p.p:ℤ) ∣ (box x).b ∧ (p.p:ℤ) ∣ (box x).c) := by
    rintro ⟨a,b,c⟩
    apply (h x hx).2.2.1 p.p (by exact_mod_cast lt) dv
    intro j
    fin_cases j
    · exact a
    · exact b
    · exact c
  have e : D.pair (box x) (box x) = D.q x := by simp [Form.pair,box,Form.q];ring
  rw [← p.need_mod (h.norm hx dv),← e]
  exact co (box x) prim

theorem provides (basis : Basis r.t r.g) (enough : Adequate r m)
    (h : Locked r.t.D m P S) (shade : Shaded r.t.b.g S) : Supply r S := by
  have ok := basis.tests
  simp only [usable,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨pos,dv⟩,cnt⟩,paint⟩,rest⟩ := ok
  intro x hx i e sk
  simp only [Trial.canSkip,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq] at sk
  obtain ⟨⟨bound,act⟩,skip⟩ := sk
  by_cases eq : i = 0
  · subst i
    have hq := enough.1
    rw [← accept_congr (G:=r.t.b.g) (h.norm hx.1 dv)] at hq
    obtain ⟨v,hv⟩ := paint_ok pos paint (shade x hx.1 hx.2) hx.2 hq
    have k := hv.1
    have f := enough.2.1
    exact ⟨v,k,by omega,by omega,hv⟩
  have loc := sweep_ok rest bound
  simp only [Bool.or_eq_true,beq_iff_eq,eq,false_or,Bool.and_eq_true,decide_eq_true_eq] at loc
  obtain ⟨⟨lt,dl⟩,small⟩ := loc
  have supplies := h.offers hx.1 (basis.lines i (by omega) bound) lt dl
  have lower := enough.2.2 i (by omega) bound
  obtain ⟨a,ha,hit,more⟩ := supplies (lt_of_lt_of_le act lower)
  simp only [Net.arity,Net.token,if_neg eq]
  by_cases eqa : a = e
  · obtain ⟨b,hb,ab,hit'⟩ := more (by omega)
    exact ⟨b,hb,by omega,by omega,hb,hit'⟩
  exact ⟨a,ha,by omega,eqa,ha,hit⟩

theorem victory (basis : Basis r.t r.g) (enough : Adequate r m)
    (init : Prepared r.t.D m P r.t.b.g)
    (close : ∀ {S : Set Vec}, Context r S → ∀ x, r.t.b.alive S x → False) :
    Wins r.t.D m P := by
  intro S ne h
  by_contra no
  obtain ⟨sh,x,hx,par⟩ := init S ne h no
  exact close ⟨basis.valid,basis.group,sh,no,provides basis enough h sh⟩ x ⟨hx,par⟩

end MWLocal

/-! The starting parities for the first two forms. -/
namespace MWLocal

def D1 : Form := ⟨1,1,5⟩
def D2 : Form := ⟨1,2,3⟩
def good1 (x : Vec) : Prop := ¬ 5 ∣ x 0
def good2 (x : Vec) : Prop := ¬ (3 ∣ x 0 ∧ 2 ∣ x 1 ∧ 2 ∣ x 2)

theorem square8 (z : ℤ) : (z^2%8 = 1 ∧ z%2 = 1) ∨
    ((z^2%8 = 0 ∨ z^2%8 = 4) ∧ z%2 = 0) := by
  have h : z ≡ z%8 [ZMOD 8] := by simp [Int.ModEq]
  rw [(h.pow 2).eq,(h.of_dvd (show (2:ℤ) ∣ 8 by decide)).eq]
  have lo : 0 ≤ z%8 := by omega
  have hi : z%8 < 8 := by omega
  generalize z%8 = r at *
  interval_cases r <;> decide

theorem ones (x : Vec) (h : D1.q x%8 = 3) : CE 2 (box x) ⟨1,1,1⟩ := by
  have a := square8 (x 0)
  have b := square8 (x 1)
  have c := square8 (x 2)
  simp only [Form.q,D1,one_mul] at h
  change x 0%2 = 1 ∧ x 1%2 = 1 ∧ x 2%2 = 1
  omega

theorem opposite (x : Vec) (h : D2.q x%8 = 5) :
    CE 2 (box x) ⟨1,0,0⟩ ∨ CE 2 (box x) ⟨0,1,0⟩ := by
  have a := square8 (x 0)
  have b := square8 (x 1)
  have c := square8 (x 2)
  simp only [Form.q,D2,one_mul] at h
  change (x 0%2 = 1 ∧ x 1%2 = 0 ∧ x 2%2 = 0) ∨ (x 0%2 = 0 ∧ x 1%2 = 1 ∧ x 2%2 = 0)
  omega

def xy : Sq := ⟨⟨0,1,0⟩,⟨1,0,0⟩,⟨0,0,1⟩⟩
def xz : Sq := ⟨⟨0,0,1⟩,⟨0,1,0⟩,⟨1,0,0⟩⟩

variable {D : Form} {m q : ℤ} {G : Palette} {S : Set Vec} {x : Vec}

theorem permute (A : Sq) (simA : sim D 1 A) (no : ¬ Exit D S)
    (hx : x ∈ S) (dv : q ∣ level) : ∃ y ∈ S, CE q (A.val (box x)) (box y) := by
  obtain ⟨y,hy,e⟩ := successor no (show Allowed 1 by unfold Allowed; decide)
    (sim_ok simA) hx (fun _ => one_dvd _)
  exact ⟨y,hy,by simpa only [R3.times,one_mul] using e.at_level dv⟩

theorem prep1 (h8 : m/5%8 = 3) (g : G.p = 5) (v : G.parity = ⟨1,1,1⟩) :
    Prepared D1 m good1 G := by
  intro S ne h no
  constructor
  · intro x hx _
    obtain ⟨y,hy,e⟩ := permute xy (by decide +kernel) no hx (show (5:ℤ) ∣ level by decide)
    obtain ⟨z,hz,f⟩ := permute xz (by decide +kernel) no hx (show (5:ℤ) ∣ level by decide)
    have e1 : x 1 ≡ y 0 [ZMOD 5] := by
      simpa only [xy,box,Sq.val,R3.dot,zero_mul,one_mul,zero_add,add_zero] using e.1
    have e2 : x 2 ≡ z 0 [ZMOD 5] := by
      simpa only [xz,box,Sq.val,R3.dot,zero_mul,one_mul,zero_add,add_zero] using f.1
    have a : ¬ 5 ∣ x 0 := (h x hx).2.2.2
    have b : ¬ 5 ∣ x 1 := fun t => (h y hy).2.2.2 (e1.dvd_iff.mp t)
    have c : ¬ 5 ∣ x 2 := fun t => (h z hz).2.2.2 (e2.dvd_iff.mp t)
    simp [Palette.forbidden,box,g,a,b,c]
  · obtain ⟨x,hx⟩ := ne
    refine ⟨x,hx,?_⟩
    unfold Oriented
    rw [v]
    exact ones x ((h.norm hx (show (8:ℤ) ∣ level by decide)).eq.trans h8)

theorem prep2 (h8 : m/3%8 = 5) (g : G.p = 3) (v : G.parity = ⟨1,0,0⟩) :
    Prepared D2 m good2 G := by
  intro S ne h no
  constructor
  · intro x hx ori
    unfold Oriented at ori
    rw [v] at ori
    have a : ¬ 3 ∣ x 0 := fun t =>
      (h x hx).2.2.2 ⟨t,Int.dvd_iff_emod_eq_zero.mpr ori.2.1.eq,
        Int.dvd_iff_emod_eq_zero.mpr ori.2.2.eq⟩
    simp [Palette.forbidden,box,g,a]
  · obtain ⟨x,hx⟩ := ne
    rcases opposite x ((h.norm hx (show (8:ℤ) ∣ level by decide)).eq.trans h8) with e|e
    · exact ⟨x,hx,by unfold Oriented; rwa [v]⟩
    obtain ⟨y,hy,f⟩ := permute xy (by decide +kernel) no hx (show (2:ℤ) ∣ level by decide)
    refine ⟨y,hy,?_⟩
    unfold Oriented
    rw [v]
    exact f.symm.trans ((e.val xy).trans (ce_ok (by decide +kernel)))

end MWLocal

namespace MWLocal

theorem basis11 : Basis at11 grp11 := by
  refine ⟨arrows11,group11,by decide +kernel,?_⟩
  intro i lo hi
  change i < 6 at hi
  interval_cases i
  · exact coverage1_3
  · exact coverage1_11
  · exact coverage1_23
  · exact coverage1_31
  · exact coverage1_41

theorem basis12 : Basis at12 grp12 := by
  refine ⟨arrows12,group12,by decide +kernel,?_⟩
  intro i lo hi
  change i < 6 at hi
  interval_cases i
  · exact coverage1_3
  · exact coverage1_11
  · exact coverage1_23
  · exact coverage1_31
  · exact coverage1_41

theorem basis21 : Basis at21 grp21 := by
  refine ⟨arrows21,group21,by decide +kernel,?_⟩
  intro i lo hi
  change i < 6 at hi
  interval_cases i
  · exact coverage2_5
  · exact coverage2_11
  · exact coverage2_23
  · exact coverage2_31
  · exact coverage2_41

theorem basis22 : Basis at22 grp22 := by
  refine ⟨arrows22,group22,by decide +kernel,?_⟩
  intro i lo hi
  change i < 6 at hi
  interval_cases i
  · exact coverage2_5
  · exact coverage2_11
  · exact coverage2_23
  · exact coverage2_31
  · exact coverage2_41

end MWLocal

/-! A pair of planes supplies a total of two directions.
The two can belong to the same form. -/
namespace MWLocal

def together (A B : Plane) : Bool :=
  sweep A.p (fun u => A.need (3*(u:ℤ)) + B.need (5*(u:ℤ)) == 2)

theorem together_ok (A B : Plane) (pos : 0 < A.p) (eq : A.p = B.p)
    (test : together A B) (u : ℤ) : A.need (3*u)+B.need (5*u) = 2 := by
  have e := idx_mod pos u
  have f : (idx A.p u : ℤ) ≡ u [ZMOD (B.p:ℤ)] := by rw [← eq];exact e
  have v := sweep_ok test (idx_lt pos u)
  rw [← A.need_mod (e.mul_left 3),← B.need_mod (f.mul_left 5)]
  exact beq_iff_eq.mp v

variable {m : ℤ}

theorem label1 (hm : ¬ m/5%5 = 0) : pal11.accept (m/5) ∨ pal12.accept (m/5) := by
  change (read 18 1 (idx 5 (m/5)) == 1) = true ∨ (read 12 1 (idx 5 (m/5)) == 1) = true
  have h : 0 < idx 5 (m/5) := by unfold idx;omega
  have k := idx_lt (show 0<5 by decide) (m/5)
  generalize idx 5 (m/5) = j at *
  interval_cases j <;> decide

theorem label2 (hm : ¬ m/3%3 = 0) : pal21.accept (m/3) ∨ pal22.accept (m/3) := by
  change (read 2 1 (idx 3 (m/3)) == 1) = true ∨ (read 4 1 (idx 3 (m/3)) == 1) = true
  have h : 0 < idx 3 (m/3) := by unfold idx;omega
  have k := idx_lt (show 0<3 by decide) (m/3)
  generalize idx 3 (m/3) = j at *
  interval_cases j <;> decide

theorem ram1 (hm : m/5%3 = 0) : 1 ≤ p1_3.need (m/5) := by
  rw [p1_3.need_mod (b:=0) (show m/5 ≡ 0 [ZMOD 3] from hm)]
  decide +kernel
theorem ram2 (hm : m/3%5 = 0) : 1 ≤ p2_5.need (m/3) := by
  rw [p2_5.need_mod (b:=0) (show m/3 ≡ 0 [ZMOD 5] from hm)]
  decide +kernel

theorem total11 (h5 : 5 ∣ m) (h3 : 3 ∣ m) :
    p1_11.need (m/5) + p2_11.need (m/3) = 2 := by
  rw [show m/5=3*(m/15) by omega, show m/3=5*(m/15) by omega]
  exact together_ok p1_11 p2_11 (by decide) rfl (by decide +kernel) _

theorem total23 (h5 : 5 ∣ m) (h3 : 3 ∣ m) :
    p1_23.need (m/5) + p2_23.need (m/3) = 2 := by
  rw [show m/5=3*(m/15) by omega, show m/3=5*(m/15) by omega]
  exact together_ok p1_23 p2_23 (by decide) rfl (by decide +kernel) _

theorem total31 (h5 : 5 ∣ m) (h3 : 3 ∣ m) :
    p1_31.need (m/5) + p2_31.need (m/3) = 2 := by
  rw [show m/5=3*(m/15) by omega, show m/3=5*(m/15) by omega]
  exact together_ok p1_31 p2_31 (by decide) rfl (by decide +kernel) _

theorem total41 (h5 : 5 ∣ m) (h3 : 3 ∣ m) :
    p1_41.need (m/5) + p2_41.need (m/3) = 2 := by
  rw [show m/5=3*(m/15) by omega, show m/3=5*(m/15) by omega]
  exact together_ok p1_41 p2_41 (by decide) rfl (by decide +kernel) _
end MWLocal

namespace MWLocal

/- 1 2 -3 -11 -/
def trX0 : Trial := ⟨at12,grp12,21,8⟩
def decX0 (u : ℕ) := addDigit 0 (u/1%5) (addDigit 1 (u/5%5) (addDigit 2 (u/25%13) (0)))
def wrX0 (i : ℕ) := read 0x3f1001fcc01bf501800a650028cce921f00282c00000 22 i
def rfX0 (i : ℕ) :=
  if i<1 then read 0x93929190 32 i else
  if i<2 then read 0x241c1878 32 (i-1) else
  read 0x6c64744c5470683c60344830 96 (i-2)
def cyX0 (_i : ℕ) : Spin :=
  blank
def bkX0 : Book := ⟨getRow decX0 wrX0 9,rfX0,cyX0⟩
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 4000 in
theorem tableX0 : Checked trX0 bkX0 8 := by
  have h0 := emptyBook trX0 bkX0
  have h1 : Checked trX0 bkX0 8 := extend (len:=8) h0 (by decide +kernel) rfl
  exact h1
theorem closeX0 {S : Set Vec} (ctx : Context trX0 S) (x : Vec) (hx : trX0.t.b.alive S x) : False :=
  book_ok (n:=7) ctx tableX0 (by decide +kernel) x hx

/- 1 2 -3 -23 -/
def trX1 : Trial := ⟨at12,grp12,69,8⟩
def decX1 (u : ℕ) := addDigit 0 (u/1%5) (addDigit 1 (u/5%5) (addDigit 3 (u/25%25) (0)))
def wrX1 (i : ℕ) := read 0x1f8800bf7002fe606800a05a6141f0028fc00519400a19800000 23 i
def rfX1 (i : ℕ) :=
  if i<1 then read 0xabaaa9a8 32 i else
  if i<2 then read 0x847c7860 32 (i-1) else
  read 0x54402458283c2c345c1c2098444c389450a4a048309c1890 192 (i-2)
def cyX1 (_i : ℕ) : Spin :=
  blank
def bkX1 : Book := ⟨getRow decX1 wrX1 10,rfX1,cyX1⟩
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 4000 in
theorem tableX1 : Checked trX1 bkX1 9 := by
  have h0 := emptyBook trX1 bkX1
  have h1 : Checked trX1 bkX1 9 := extend (len:=9) h0 (by decide +kernel) rfl
  exact h1
theorem closeX1 {S : Set Vec} (ctx : Context trX1 S) (x : Vec) (hx : trX1.t.b.alive S x) : False :=
  book_ok (n:=8) ctx tableX1 (by decide +kernel) x hx

/- 1 1 -3 -11 -41 -/
def trX2 : Trial := ⟨at11,grp11,1045,13⟩
def decX2 (u : ℕ) := addDigit 0 (u/1%13) (addDigit 1 (u/13%5) (addDigit 2 (u/65%13) (addDigit 5 (u/845%43) (0))))
def wrX2 (i : ℕ) := read 0x18fe2000032fcc000269fa800a0f7fb019a1e7f602f33bfec046075fd807bce7fb00d71c7f600aa33fd400366ffd8088cdbfb00f11aff6011fd08028a7061f894f5f3c00921b17fe246a30000ecb920000e0dfb3000c5a6177e2345bca802acf85bf89f3e72400abfa967e27a96c7802748057f8836a5bdb0c6eb4a1c18a89b1603014587805daecabf128455990162edb194297a55bc04b876c68093c1d4de11d9ca67831b2acbe86292249f0bce3d0b0144f79f2027cbb3ec04d1d9d49093a1444e11a0ea658226e948c04409ebe60866d58a01898577c02f20927b05d6de6d60b78eaff615168b2802959c53f8965b6c400a3c0947e22150af84267664ff88ec71be00968cd6a011fe526fc508ad3e7847262ac008ca592fe27dbca98021ec849f88e1aea010846511fe25c1e5e002af834b8851d008bf10409d22013d5921fc51357458847e9083f10df0d0a01190a1ffc4ff893ac0449c27c0087918f7e23a739d54217ad39804222477f102d1cda217f1c1cfc4d32733805d4d46ff12824c7ac16e9b85a02c2cec87055e025800a8730d7e27498751828dff2788497f467f12795c920122b018fc48cc50e304705996e08917c7a217e1817fc4d1a0d4685ddfa01f0b6cbbd66160636bf829fc4e7705252208609e0a3f001322d8880257262df89063e1c108f2f8afe21ce585802152229f8997798ad083a238781862b61482eb5503805af0c4ff1087b402214ac112fc4e624d79050369f8109ec688fe28d7a674824ce4b99048c95d5c08fec3d2011c8b10fc50260d49043029972082b83ba2175690ffc493e0ce605c871d400abda077e27c9e73802a8ce1bf89120584c0a88d32181473370802813219f88b599bc109b5905fe278266a30245c8d76047129a2c08c7eb5a0185270afc43eded3805aafc27f1091db4201677208fc45fe0cd8050c8c1ff12a1fb2a01393c06fc41ddcc7804d7bc17f13753b120132a204fc518b8c1804b0200ff12038afa21256e02fc49c00bb88460e807f12f40ae2010b0600fc4c98037b15c0851162ac83210c5526c1428a90bc18d14d2406c6290748d2c513b50ca8a19e83db1427381c42c0309bcc5767a12c0adf72172158ab0f662ac6289e05520436d8a9722260152074374296ee0480523ce1000a410221a14756c3f0284b307fc58cab0938afeee277158708bde4ac01199c93d9a45d8a4cfe49b148cc8414289451abc90c170970b18d468f262510cbe4bfae865c5789c29f92eaec77f25bb70d7e4b0d4179c9512733b9238ae1fd1630a45624c4818bb4978820c18aa55a28d25293021a4a1d90a949333114c92592e275143aec4122841098cc587ff0918b086025e15d0284f42b83109cc569c80c50accf61931517504ec2a143896c53edf0fd8a708a26214d3e0ab62927c82acd21ac1058a35d652e245f1424c288820210d0dde1010a06ea19215c90c5042b42e09a85548e2538aa2b62ef251dd04be2a206861c536d915912674c10224b4301ee48c9f05dc585ea1030ad6d018e15a06c4de2a533087c543e60f78a7a9824f14e7fc4fc299a5883c52cb11330a4c2e0e7147e5c37e285e48a1c505151430b0ee00a735d2981926b8ac899c56d081038abfa80001571b40002ac900194956d705b9aa7480712540f40002a5f601a4949a304d1a8ce012e14fef012269e4480005279d03192440e0a4347b5013068dc38000513cf00f12213801f241ad40c84822901a8502b20318a04e20331404b00de281730000500c401f8a013a00014010800028007000000000 35 i
def rfX2 (i : ℕ) :=
  if i<50 then read 0xda5ed2b69fb54dab6d3769db57daaed33693b4805907e8174024bb30a0737618f02a80717b20180590968174024b9b09773a612f02a80719320188a5198aa5402404f040418c53e79680701020188b100cab1402404f019418c06f7de807010201800d81e803e06cb638255ee60cf012819240203056581e883406caaf82560c60cf38281921920300590f6817402454707050bca7e02a80702820182ed27c8bc402405b091415c89e08a807009201813d2a683fe02405b08b415c83e0ca807009201800d80c803e4042f3819421c06f0129f00ba2b3051526486e402405b0b5415c80e0ba80700920183052708d7402405b085415c35e1568070092018131192824e02405b0be415c5fe132807009201830d80c892412c3d7819474606f46689716b225800d8c0803e03c33b9b741ecb1f01281c0a5206809181884d45042fb00d4c9c07613699005e296800d908803e29c4e71e1469cb070129a204327703050188d7451c0cb80d43fc07615696604f2938131192824e0243a30be55cc5fe132807079201806d81892fe02433700d4a5c0761c280701e201800d812803e1d413302b424c0b7012a2004c2a400fd830850435403b822406c0a60c6a7100c22100c183084140243070224d5c0a613e807055201800d812803e18c41382b42ac0b70128a014121f83290308bf402403b822406c0a617e80700c201800d818803e4bc05380d41160760129b4018292013980c832402404f019418c06f102807010201800d818803e29c05380d41160760129a2018277031d17492e402404f043418c5e6286807010201800d81e803e06c13782544d60cf01281902420302e100c91c402404f019418c06f26e80701020182ad80c895402404f019418c06f256807010201800d81e803e06c30b82545660cf0128190d520300591f881740240c706a45069ee02a80703f20180b5818944e19405380d41160761b687f018227800d818803e11405380d411607601297801825d800d8a8803e44405398141166b701296c01828f0059060817402452f0824f9c27f02a807058201800d89ec03e08401f07f40e619601283400d20984458ba84a408401f17b40e665750283400d209800d944803e08401f24d40e659701283400d20981ed87e838408401f0a040e618f53e83400d209800d83ec03e08401f19940e653701283400d209800d914803e0843bfa41451c57f0128340cf209800d848803e08401f09a40e626e01283400d209800d8a2803e08401f19f40e677701283400d20980351da80e402453f8a6438668e01e80707b201803505cc0e40243bb0d94cfca2f01e807051201800d920803e0842ffa2f45f66270128340c92098 156 i else
  if i<51 then read 0xd9c6cc3510018 52 (i-50) else
  if i<53 then read 0xd8c6c001800a8d746b43570068048018354003004001e34c1a78d386963490068d200180090030 156 (i-51) else
  read 0x31b18c035408031502785386240cf0b703301922a11860138525d6b07685a050b7090b28d1418013905e82e82c403118300c060633f0af8c0028a27deae04c02b21560528bf45f40d5128054c37daf70a8033c29a0cc06489b4a942c5753b51c1da14401f850427c2f40600bc417a0ba1770d132761df37584e026a1321740cfb5ca2e216f84bc14a12c16e03544d0d290cdeb645ac0cf1698330192189c9307544135230768b4035bacd163824c18012005e82e858225975d888fa3a11a15c0ac855e02408b8aa42282a3052844421c0d5162f42c3bb508082833c2040cc06489be9fe25099e2a741da0fc1a121ec53433b4600a5017a0ba03780c40d81bc4348ce151c0f91440a9fd0427f13c89d814a0f6079835408027002783c04d40cf13203301922a193081384fae5e076896c07e0ea12a839c18002e05e82e81c828727080c04a424c01b891808629272183780380db0528ccc1b00d50eac900446e3a069033c46e0cc064862d468268e258cb41da23112cf8b818c0c306008ac17a0ba11406bd44a19d45b82d043e0b1057081c9560a810c884c14a05e02e8840449c520d6a15441a0a202a082813e04c0288969c1172704e0264336a0404b024c3fc1fb190824011a1d604509a5bea1f20f787b010e189410807c3cc01e0f181780ba084020014809e0550f007680a808103f0a4d8a228633f375c3a21cb01f81ec3900780e281d40e41bf03780c40d803003486e40cc1b60d98a8a04201f03180780c005e02e86c03bc45202781540b405702a06a834833dc288d0f550c48022810837b83c01c867806c0330cc06483182c66c3094430002d015009c2f426da10807c2e801e00d8 546 (i-53)
def cyX2 (i : ℕ) : Spin :=
  match i with
  | 0 => turn decX2 16 0 6 191 0x36bd200f8a1017f75d027000004a18405488020dfbf12000cc0340679160bd803a65b01381b5c105f1000229c7e00505907e8174024bb30a0400018f02a80717b201853ddfc50721b035b7fcbe8026038807807e00032600645e1190ff872c0000aabb5009040c04d0c982f97ca01c13880618257f2c28bac0345ef03a381803a00001399540692210300a5f7e284 24446 2 4 1
  | 1 => turn decX2 16 0 6 191 0x36c9200f899017f72d027000004a12405489819727f12000cc0340679520ab803a6bb01381b5b50609000121b7e0050590968174024b9b097400012f02a807193201846a9fc507293035b67cc18026038807807e0003560064550f173f872c0000aab9d00904cc04d09302f994a01c13080619cbff2c28a8c03460703a369803a0000139ad406929903017937e284 24446 2 4 1
  | _ => blank
def bkX2 : Book := ⟨getRow decX2 wrX2 16,rfX2,cyX2⟩
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 4000 in
theorem tableX2 : Checked trX2 bkX2 293 := by
  have h0 := emptyBook trX2 bkX2
  have h1 : Checked trX2 bkX2 84 := extend (len:=84) h0 (by decide +kernel) rfl
  have h2 : Checked trX2 bkX2 168 := extend (len:=84) h1 (by decide +kernel) rfl
  have h3 : Checked trX2 bkX2 252 := extend (len:=84) h2 (by decide +kernel) rfl
  have h4 : Checked trX2 bkX2 293 := extend (len:=41) h3 (by decide +kernel) rfl
  exact h4
theorem closeX2 {S : Set Vec} (ctx : Context trX2 S) (x : Vec) (hx : trX2.t.b.alive S x) : False :=
  book_ok (n:=292) ctx tableX2 (by decide +kernel) x hx

/- 2 2 -5 11 23 -/
def trX3 : Trial := ⟨at22,grp22,165,10⟩
def decX3 (u : ℕ) := addDigit 0 (u/1%3) (addDigit 1 (u/3%7) (addDigit 2 (u/21%13) (addDigit 3 (u/273%25) (addDigit 3 (u/6825%25) (0)))))
def wrX3 (i : ℕ) := read 0x1f88000009f980001d3fb80010d0b381897ce6380dedcc5b80cdcadfaa720bca43809a9abfa80454a9fa8f445c81380343a7fa86de7c60380121a5fa80abaa3fa80898a1fa806769ffa86bc5c5fb8000dc2b3818949dfaa986c9bfa80deac043809a699faa897e97fa97ee495fa9643b93fa91440be338078491faa6cb38ffa97cc28dfa962198bfa9121e89fa8dcccbc238056287fa97aa085fa95ff783fa8a558ba038011e81fa9765c7ffa95bb37dfa8f10f7bfa8866b79fa83670b9fb8000ab66380de777fa98325b45380bc575fa94bb1b2338078173fa9621671fa8dcc9b0238055f6ffa9454b6dfa8a555ae138033d6bfa95dd269fa9288067fa8a33365fa86de163fa8011b2982658472a016579f07f9a27ff603aa220e5e5aa0dcb5c32a0ba65a32a9315580aa7a8e563a99ba7541aa3b9d520aa3fe12781622f505f9a5d9023e260e5e24726918623a260bbb23e269108239269411240267b75245263c99249259bfb25016403503f995c7950129d2134e1aa431d4c32a0dc84a5aa70ef480aa7533465aa7b990009e5d9c0008e75db0007dd2bb0006e71970005cdb280004e7bc320425775020f2576fc2092576a820225767e443aa3ed9421aa243040529acbd3e029c7661c72624d81cd263f2d1db2645e71d52645931dc25c84d1d225acd21c825d73b1c225d6693c5aa30f33a3a990fd381a92659360aa6645341a980fe325aa3ed0303a99eda2e0aa742215525d2fa13a267b3615025275514c26674117325270115e2666ed15925915116826314714625912714a26311d1402581fa1772581a613c26751e1672674ca161259f2e16c263f24133259f04137263efa2c3a982182a3aa3cb728129676f2612a0765243a9d435221a9eede2032a5dc61e1aa28741c52a5fe81a52a17611852a675c16029fcb81402a82051252a264f1052a764a0e329f0fd0c0aa28710a0aa786c0003c1aa20002c1a8d0001c0ea70000c0ebc086140e26028140e47102140eb902e140c1010a140c2e02d140c3a00e240c9702b1407cc0402407ff0631405b306b14063104714003401d1401510122401ed01c1418b20112418fd01f14194503724196602d140e080a8140e5300c240e680991407990a114080202114056b0ac14063407814014804c14004c00824019c0221401cf021140f19039240b2601d1409c40851409eb020140a0302f140a570382407b403c2407c90342407f302b1408350651405920611405a70211405bf06914062505914051403924037002d14037301c14039d02a1403f104d1400280281402620441400670451400910001400a90052400e50001400fd02914023002c14111e022140ef901f14178101f14022700014044600014055702314066b00014088a000140aac006240cd1005240de200724122600624144800724199d000140007000000000 36 i
def rfX3 (i : ℕ) :=
  if i<1 then read 0xe4b90 20 i else
  if i<5 then read 0xe378cd42ec01005018079d64512877018078d034228531222a480e801005 60 (i-1) else
  if i<87 then read 0x11045868491304d87851858551761211045184491304d194511a4551746d11045184491304d294511a4551746d110451c4491304d194511a4551746d11045254491304d2645127455174a111045214491304d224512345517491110451d4491304d1e4511f4551748111045184491304d19451164551746d11045360d91304d384e02d4b4390e511045481241304d330d02d4b4350a911045374d91304d384982d4b4280e511045495211304d344cd2d4b4280d511045481241304d330d02d4b4280a911045254941304d264982d4b4280a111045360841304d310e02d4b4390c811045495211304d310cd2d4b42a0c811045481241304d310d02d4b4350c811045254841304d311e62d4b4788c811045214841304d310c52d4b4324c8110452f1211304d344cd2d4b42a0c0110452f1241304d330d02d4b4350c0110452f0bd1304d1e4782d4b4304c011045495211304d2c0cd2d4b42e0d511045481241304d2c0d02d4b42e0a9110459ccac1304d2c0982d4b42e26b110452f0ac1304d2c0782d4b42e0c0110452b4ac1304d2c0b12d4b42e0b911045451151304d465184751c3c0f111045411051304d4350c441113c0f111045450841304d3f1184011c3c0f111045214841304d3f0fd401013c0f1110453d1051304d434783e1113c0f1110453d0f51304d1e4783e0f93c0f111045450601304daac64a9d1c3c0f111045410601304d4210c440683c0f1110457d8f51304d1e4647c8f93c0f111045184601304d194641a4683c0f1110453a0ac1304d4ad2f164ec3c0f146e7c1384f001171184747cfb3ccf2000ff1384f3da74118473e9033ccf226c7a1384f2f800118472dcb628e6c990c71384f21c00118472dcb62eccb2ca601384f6e0bf118472dcb6000ba29c531384f0004b11847960572ac5f970531384f1cc4b11847000572ac5f29c531384f1cc4b11847950570005f3f9bc1384f8b1171184747c003ccf28d4ff1384f21c6211847001033ccf2898c71384f2f800118472dcb6308cb000531384f8a04b1184716c572ac5f29c531384f8c04b1184716c570005f000531384f1cc4b1184716c578805f43d0b1384f00107118477e1133ccf243d0b1384f7f10711847000fb3ccf238c001384f37cdb118472dcb639de838dec1384f37cdb118472dcb632800000531384f1cc4b11847680576605f29c531384f0004b11847690576705f6d0531384f6b04b11847000572ac5f6c0531384f6a04b1184716c570005f650531384f6404b11847000572ac5f000531384f1cc4b11847600575e05f29c531384f0004b11847610575f05f630531384f6204b1184716c570005f43d0b1384f001171184747d133ccf246c661384f001171184747c6a3ccf246d0e1384f419171184747c003ccf246c7a1384f3d9171184747c003ccf243d0b1384f0010711847409133ccf243cff1384f21d0711847001133ccf219cff1384f21c00118471ad033ccf21ecff1384f21cf711847000fb3ccf21ec001384f18cf7118471acfb3ccf238c001384f37cdb118472dcb639cc338c001384f37cdb118472dcb639cba38c7a1384f2f8db118472dcb639c0038cb31384f37cdb118472dcb62ec0026c001384f25cbf118472dcb628cc32c8001384f25cae118472dcb628cba26cc71384f25c00118472dcb628ccb1ecc71384f21cbf118472dcb6000cb2c8c71384f21cae118472dcb6000cb 120 (i-5) else
  read 0xcb880b82f0982a088230781f06b84e0016d8378d7012d600edd36c02b640c8000b82f0982a088230781f069d6df016d81dad7012d600edd1de029d20c9d60b82f0982a088230781f0680073816d828ad7012d600edd28602a420cb7c0b82f0982a088230781f069ce00016d81c6d7012d600edd1ca029c20c9da0b82f0982a088230781f06a8a71816d8000d7012d600edc28202a3e0c9de0b82f0982a088230781f06a8672816d8282d7012d600eda00002a3a0c9d20b82f0982a088230781f06a4270816d823ed7012d600ed523a02800d374c0b82f0ac2a088230781fd17440e83bd0740cb72cc57140d837c1704d20000b82f0ac2a088230781fd17440e83bcf60780f2852d530d83753d47cf2070b82f0ac2a088230781fce3340e83bcc000c753ba5d430d8374fef880b280b82f0ac2a088230781fc93200e83bc713bc600091d370d8374ce93529530b82f0ac2a088230781fc430c0e83ba594391937c20000d837a3ef4539470b82f0ac2a088230781fc02fc0e83b4faf84ca93a3af40d837bc000108430b82f0ac2a088230781fba6e8b86e00f83fb66d8b36ccb06c0ab6ac108430b82f0ac2a088230781fb90005bd770f83f93ed45ae9f5cebcab6ac108430b82f0ac2a088230781f5b977b70000f83f59d63b260b83eb8ab6ac108430b82f0ac2a088230781f93ad4599630f83fb4000a6d5b92d5fab6ac108430b82f0ac2a088230781f5aa9fb220b0f83fa695bb1000ad557ab6ac108430b82f0ac2a088230781f5cabc83ab80f83f9295fad157ac000ab6ac 240 (i-87)
def cyX3 (i : ℕ) : Spin :=
  match i with
  | 0 => turn decX3 18 2 2 157 0x44114000004c134cc340b52d0d42a40ebc248102208a000002609a6899a5a968541aa07dc12409 82 (-1) 2 0
  | 1 => turn decX3 18 2 2 157 0x44114000004c134cc340b52d0d42a40ea7248122208a000002609a6899a5a968541aa07e692408 82 1 (-2) 0
  | 2 => turn decX3 18 2 1 157 0x2709e579d62308e778b4799e40d469650a 18 2 1 0
  | 3 => turn decX3 18 2 1 157 0x2709e579d62308e778b4799e40d511650b 18 (-2) (-1) 0
  | 4 => turn decX3 18 2 6 157 0x14c4e13c7312c4611c5b15c0017e7bc32c10a2208a568002609a001625a968649726bfa90287318001384f00086118472dcb6328ba9e00ca1c58002989c278e62588c238b62b8002fcf92a5820444114bc0004c134991e0b52d0003011026201102208a5e0002609a4c8f05a96800180885c90081 (-3027598) (-6) (-1) (-7)
  | 5 => turn decX3 18 2 12 157 0x110452f0001304d000c52d4b4324c036ca081439644d09c278004b08c2396e5b0005d4ebc23820444114480004c1345029054160001710cf92010e7f0002709e001ee2308e811f6799e514059438411045185151304d19400474003c0f15e7d440810a40009c278943908c238ac000bc554af325041044114002f44c134c4000b52d0c1320c17b2440c4d9662709e4b8002308e5b96c5d80148c30c00011045000491304d2945116455174003c49c90030007f89c279ec0008c239f4819e67941cbc58c291b0004e13c6345c4611d1f000f33ca584728206000a62709e398962308e000ae558bf1df896185 3044697193442 (-10) (-10) (-3)
  | 6 => turn decX3 18 2 4 157 0x531384f0004b1184716c572ac5f9c65cb1c51640009c27b705f88c2396e5b0005d4f6ea5020444114481c04c1345029054000001710f1b081062208a8a0002609adf9fa00238781e2b1bd90187 (-29218) 4 4 (-7)
  | 7 => turn decX3 18 2 4 157 0x3f9bc1384f001171184747c003ccf274aec70810882289038098268a0520a8000002e21e6010204b20004e13db82fc4611cb72d8002ea7ab8281082208a240002609a280002a0b0540b8bbee10207 (-29218) (-4) 8 (-5)
  | 8 => turn decX3 18 2 12 157 0x29c531384f0004b1184716c570005f9d76c70408882295a00098269325896a5a0005ca19e64021cc60004e13c002fc4611cb72d8ca30e2808287082208a240e02609a280002a000540b8bcff0810246c001384f18d171184747c003ccf295e7ca082088228007a898269f8002007c9e078982f048818522984e13c4a0004611c561685e0029183180002208a001582609a581305a9685c000789212006000c71384f2f800118472dcb6308cb8396cb1850a40009c278943908c238ac000bc554b0825040c004684e13d161884611c00478f33ca3bfa2c30a2208a7a0002609a001fa7c202781e26d9290287 3044697193442 (-14) 2 3
  | 9 => turn decX3 18 2 6 157 0xfe0004e13c632184611d02000f33ca5d9c282042208a240002609a281482a000540b8c01d1010746c001384f001171184747cfb3ccf288ad8a1c2088228007a898268f20023a7c9e078af82e48818522984e13c4a0004611c560005e2a9b7f718206001fe2709e438c42308e00206799e521b89618a (-3027598) 7 6 (-5)
  | _ => blank
def bkX3 : Book := ⟨getRow decX3 wrX3 18,rfX3,cyX3⟩
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 4000 in
theorem tableX3 : Checked trX3 bkX3 230 := by
  have h0 := emptyBook trX3 bkX3
  have h1 : Checked trX3 bkX3 84 := extend (len:=84) h0 (by decide +kernel) rfl
  have h2 : Checked trX3 bkX3 168 := extend (len:=84) h1 (by decide +kernel) rfl
  have h3 : Checked trX3 bkX3 230 := extend (len:=62) h2 (by decide +kernel) rfl
  exact h3
theorem closeX3 {S : Set Vec} (ctx : Context trX3 S) (x : Vec) (hx : trX3.t.b.alive S x) : False :=
  book_ok (n:=229) ctx tableX3 (by decide +kernel) x hx

/- 1 1 -3 -11 -23 -/
def trX4 : Trial := ⟨at11,grp11,85,12⟩
def decX4 (u : ℕ) := addDigit 0 (u/1%13) (addDigit 1 (u/13%5) (addDigit 2 (u/65%13) (addDigit 3 (u/845%25) (0))))
def wrX4 (i : ℕ) := read 0xe7e200008bf5000143f981662bfdc0c0157ee05e683f3020953fb811828fdc088cffe603909ff701ef4dfb80f11efcc04152fee027293f7011f3bf98041a3fdc02ab900120686ff11e51e10044cd1afc45edc000f3a560005b0f90001db9b000064b9f60018f0267f1351ed5004e4c18fc428d748018ee85ff13545cf004e4596fc429733001a47057f12ed2bd106775db8c2d20f08019722f670c1aa8cc05a3b60c028fd4a7e27e8d0a809d5bbd00656713fc4e1ae9861886951b0c0e7b70054e612fc49faacc8181b56510bd8d23f8a5bb57502c166b821537e43f12dc1ab0068938ffc4c232a00187e63bf112d7a50860530dfc4131a466187cd2f30bd4c9f005cff8cfc52c6df9c152fd0fc09c4a8ef05cab4bc02d8245fe28de32910b2bc15f89338c8c0288ec4fe280af1d0087d311f88c5dc5c4334283fe23f94fea0c67087005e4486fc536961021517617f12cfe810043dc84fc46355f801645a0ff116a67b00577002fc54841e001435807f1418f750046ef00fc482351d05973c2802be364ec15d8e8880ade7135054804888293813b2169159250b2110380589a02702b1021081553406c0a9c6ce085204eb762d16858b159d9ad18ac19837c54cb02942a30b0ea1479e8878b37d0ac89884e27e2ba2651f15b7988d0a4a28a089117a1cc2ca6614f159a58d792a62c65c94c7c26e49c571461477e1878b373445858e3252e2c09924f15b5917b8ac0603bc5249223e2886214f1681e91b1334903bc5934656e4bca311c153e891f929620a1c91cda22c2c3090e615fde0459ae4f063896bde23c2b19e11f1579d8a70a91a84b89370e28c291860ee146a78e58b252052c58ba82d62c2ae0de15f9d0a10aee484ec5708a1c42b4f810e1540f8651a6c480005279e216290a9000144f406d8a1b080005069c07e282e603c1411e8220a07f006c5025804e2809d000140070000a03100005008400000000 33 i
def rfX4 (i : ℕ) :=
  if i<29 then read 0xfc3fc2fc7fccfcefc5fc6fcffcdfc4fc1fc0183c832820bc056e0504e8971350b80490601b3c6b2b20bc056ded04e8671050b8049060112c320df0540bf8d50bba7e14d04c061048c52692aaa0540bf25d0bb4ae83504c06104804b0c204f03cbcf07db230a60550347f901804b0c204f03cb9f07db6b0a605503476901863334a2470bc0561a904e23e44d0b804906013b1220ea5b403e2750361961155800191c812a1431920540bf10d0bb0ee27d04c0610480e266213f0540bf3050bb4f611d04c06104810b01a14a0540860350a303f0e504c0c904834b01a1aa0540860350a303f23d04c0c90483330326c705411f01d13e04641504c0e10481ba03210205411601d0eb0462b504c13904804b45204f0241c73292a671e0550400f103804b22a04f50408f19d0d335e0551f00995f046b0aa2fa6b40560ad04e06f65d4840492c003a08304218c05609504e0cf02512404927013b0aa0ea6240560ad04e06f1154b40492d81b30aa2b20ec0560ad04e06f10510c04914003a3830420541a63c535b72f02504c2310483c30da38a0cc02611904314773509403908034b3b31aa05474f3dd3736ff23d04c3f104804b54204f0cc02658d0431770550940390801a201a34f0540860350a303f23504c0c90480db0f211a0540862a50a31c614504c0c904813b1220ea0540862750a319611504c0c904820201a5ca0540860350a303f52504c0c9048 144 i else
  if i<34 then read 0xf90f780c00480a8f48f30048090f00ee8048eb8078ea0048e78e70060048 48 (i-29) else
  if i<35 then read 0xfb0fa8f20f68f60f18ed8038ed0030e88018 144 (i-34) else
  read 0xcd8ca87381881b81a07207086f0c900f80e03486306d8110128abdc1b6c0e58108e28a8d6a8350c78690678c601b0198180c486608f8648630c3092fc00bd2138120618d8b0f0b7b600350be8d98bb8ba01b01981805e85d00e0b885b85a0876d68140b371205887bf0f078f2785702a8d38558b58b405405282a0b10b3faf8270230797d087c71385102281084f8872ac83504e0438a98a681b01981804c8e0ad8f4b0498df2110480b7f91b1204688ec0f0be62784502a8438a38420a20a084082a03f00e09d8270230c2f9c0a891383d82281083c0ab93a83903781881b81a03609a89909600f8c1f348330930a95128140138240318ac59000d82788d02a88a03002e88882d02b82a02880e0858270230b83258d938f0240228bd6828927dcc3502101f81e01c81b01981807f87c87bb168db4798b3315078b8821207681080f00d8 288 (i-35)
def cyX4 (i : ℕ) : Spin :=
  match i with
  | 0 => turn decX4 15 0 4 178 0x7b1a30c7da405634d04e23709d000049d1025cff85148c8128d6823345813400015c694343684261a1d7e2851a207a34f054da60c500009f23504cd110482cd7f8b0812c8cc13f45023cd6434c69c154000267681ba87e102 1151 (-1) 3 (-1)
  | 1 => turn decX4 15 0 4 178 0x7b0320c7d7431701d67304609d0004e9d406e6df85140ccc0807c2335199940013bc1143435c4260b42fe28503307a01f314d760c500009f045670d414e86841f8b08c0c0c999f51023c07434c1193b40002675c0980fe102 1151 (-1) 3 (-1)
  | 2 => turn decX4 15 0 6 178 0x4b85a04f2ac0b6c650660000551c00b10f861f3f89009cc5a849e5b047d5444f96786368c03840018b57e0050ab0f20af054c6e2a50001c606d04c861048a121f8a0e5a862e89c3905fc4c5518a180005216244205e67e1cb0000b3c720540fe0651b60b786d04c2a90488c5bf961444964c37c4d28b85e400153c534a02584601ae07e284 24446 2 4 1
  | 3 => turn decX4 15 0 6 178 0x4b88a04f27c0b6c7d0660000551900b11283a57f8900a8c80c3de6d053d7243794986f67a044400121b7e0050ab1220af054c8627500019606d04c891048801ff8a0e6c86ee77c4508184056f8ad80003a14444e0ad9fe1cb0000b3c8a05412e0651860b789d04c279048998ff961450946c43c4127987f400171c3b4ac26a46c1e2d7e284 24446 2 4 1
  | _ => blank
def bkX4 : Book := ⟨getRow decX4 wrX4 15,rfX4,cyX4⟩
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 4000 in
theorem tableX4 : Checked trX4 bkX4 170 := by
  have h0 := emptyBook trX4 bkX4
  have h1 : Checked trX4 bkX4 84 := extend (len:=84) h0 (by decide +kernel) rfl
  have h2 : Checked trX4 bkX4 168 := extend (len:=84) h1 (by decide +kernel) rfl
  have h3 : Checked trX4 bkX4 170 := extend (len:=2) h2 (by decide +kernel) rfl
  exact h3
theorem closeX4 {S : Set Vec} (ctx : Context trX4 S) (x : Vec) (hx : trX4.t.b.alive S x) : False :=
  book_ok (n:=169) ctx tableX4 (by decide +kernel) x hx

/- 2 2 -5 11 -31 -41 -/
def trX5 : Trial := ⟨at22,grp22,1317,11⟩
def decX5 (u : ℕ) := addDigit 0 (u/1%3) (addDigit 1 (u/3%7) (addDigit 2 (u/21%13) (addDigit 4 (u/273%33) (addDigit 5 (u/9009%43) (0)))))
def wrX5 (i : ℕ) := read 0x3f1000009ff9000013bf301eee9bf501f0097f501efdfffb01f7bfbfb01f51f7fb01f1293f501efa37f3018888ff50189af3fb01957effb01903ebfb018d933f3012228bf50122be7fb012fde3fb012e8dffb0127f2ff30100087f50100fdbfb010e1d7fb0108dd3fb010242bf300dde27f300bbc23f30099a83f5009a6cffb00a24cbfb00a0fc7fb009bb1ff3007787ff50078a7bf50078477f500781c3fb0083ebffb007d5bbfb007c01bf30055673f500568b7fb00625b3fb005a7affb005926ff5005656bf50055f17f30011267f50012463f50011eabfb00187a7fb00148a3fb001335ff50011b3c0293da287c29ea9781c2a10d159a2a9b6a41a2abdb455a2c881856a2d380d4222d5a5784c28677c8d428f46a40e295df48e429a4353ce2a311a8942a775b3de2a9aad4a64d375990c28446091428d12486429810487429c7669042a310e7942a54368fc2a9aa17844d374472c2863c23f428a99166448f08c73c29c3ac5442a9d3e62e48d36d54c297cbd55429e6505cc2a9cea5ec2adce65bc2b463a3f62c195a89428634459c28ccc880648d34384c29c32e5ac2a4fe35fc2ab98b6042adcbc5842bf62f56c2d32e85e42d561955c2d794a7a42957f7406297a9566829c1966182a2b296782afe4f7d42c17cb63028a77b6d828ee314444957b86b82a07656d02a947d7002afe1050c2bf4076e82c179872028848974028caac7102957af72829e4347382ab75a7502ada8b5944c17837302c80d73e2483cbf47e28b0fc86e29a75348a2a063343a2a4c954da2c7fa54ca2d2f9a46428242347428b0e73c62978737c849bfc579029e2ed3e829ed973c22a33f94342b072882c2b2a597f04c7f997804d2f8e4c64823663ec285eeb41e288ccf3d648b02a3f428ebaf3f62955423c4296016404299ba44b649a68157c4a28713ee2a6eca3d64a92044864ab5354262ae3103f42b29933f62bfc9850c2c664c5266d2ed144e4d51d84042d7fb36b2487cb23cc2b185c3f22bda5a4742bfd8e4e2487c5e41a294edc40c29fed45362b06e365a4bec274fc2c0f5b43c28355750a28c2184ac28e54c3e829953e5142a68673dc2a8b984cc2af52b52c2c0edd48c2d283b4542d4b6c4dc2d91ce41e28799442c494cc63c429931c41c29fcaf4062a1fe03ec2a89734bc4ad07d4944be9694444c0d364e0286a34556289d5858a28b09665828d3c759e294d4d3f42983b058629b6e05e629da1163829ed4f3c62a7a073c62aaca43c42ac0695964c0d2d6482c66c16082d5d185322d80494002846704b24869f5512289d1942a48b05740a28e37b57e496ff740029a6a24c249c9df4202a103550a2a564f3c22a9cf93f42af3064182b29754a24c0cee4da2c76753ea2d16233e82d5ccd4624850e447a4d20972808d43ce2cc68509050829afe74f62a56dc4e62ae3a03ec2d16aa58c2d39e13ea2d66123f42846a33c028965f0ae68b99642228dcc10a269698b50c29a68d3f029d31850e29ecb60446a3cb14002aa63e0726ac9753c22b330250a2be2f73e82c06284062d16562988d432641c2d5cb825a69f0df4642a34114442ac0d5418286cc800029198a2f4693ff126a69f0373ea2a33661488a59cd0de4ac02a3f02b096b0666bdc943e82826663c62846673ec2869bf3c4288cc940228b32a08468d65e114693ce8406295fef42029865042429a65141e29c9a942429ecda3ee2a0fe44262a333c1508a59a33c02a7ca741c2a9ca83f62ac0003f22ae63a4062b06623f42b296c0002b6fcb0002bb62d0da4bd9880084bffc20002c42f13f62c66250002cac840002cf2e60446d194d00a4d3c7b03a4d5c7c3c22d82dd0002dc60c3a62802863962803043a028028013f301d753902802fe0ff301d213722808ad3622809163702808aa0bf30207d36028091307f302014000f806b8000d80736000b806af00098072d00078047300058208c000380479000182089588500ab4545500cdc501500cd94c9500efe482500ef844050112040450133f3c25019ab2902802472a02802b003428028c21228030100c28026228e2802aa0322802e002e2806910ae4806c401c2806d000e2806e50644807420ca2808ec10228096a01c2808b30d02809670162808f2146280910010280946098480acc07c480b7402c280aea01a280aff1b4280b1d1bc280b32020280b7d18a280cf1182280d30140280cee170280d42178280d5702a280d8a022280d9f130280f13128280f52096480f4c024280f5802c280f6d086480fb50a4480fca0d228116206c48117403428118f01a2811e300c28134802428135d0b44813fc0564814110c628003405c4813900884813a502e2813b10504819d500e281a02012281a560142819ae0da2800cd0d828003a0c228004f0222820530c02800790b84820350da2800610a24820740002800a901a2820bc0082820d10002800fd010282114020281cd6030281aae01828188c03028188f02028166a01628167302a28144803228144e01828122c02628122f00a28100401028100702a2809a400c2809a702c280341000280014000280445000281555000281777000281bbb000281ddd000282221000000000 36 i
def rfX5 (i : ℕ) :=
  if i<1 then read 0x33b674 22 i else
  if i<15 then read 0xcd99a32c02203c07f281710540980f01f05c0c8bae3c03c07cbce280740d80f01f3021081f17d03c07cc484a30a1180f01f09c14b0618d03c07efc056be97c00f01fbb97302d5c803c07ee005eb796b00f01f038074d185811e6ac0e01d34e1d8439af0fa660c802303c07c4499e32c2b40f01f 66 (i-1) else
  if i<39 then read 0xc0184468650d81b43e9b910a204d88890c01843488c0d81b73207ccc02104465c0c0184348650d81b4389b90e81d4d88790c018446e4c0d81b43ee4810b910488890c01871c6340d81b4528a1c602a4560ad0c01871208c0d81b71007c19a2104461c0c01848e9090d81b7046040e81d490e000c0184469390d81b43e9c110a4f4e28890c0184929310d81b4969b50e81d4de9350c018492dec0d81b496929bd1790560ad0c018446dd80d81b43e94510b752e80890c0184e908c0d81b4a487c394210441510c0184e91410d81b4a4945394534560ad0c0184469d90d81b43e96910a774b68890c0184aa9610d81b4b2db80e81d6da5b00c0184aa9cd0d81b4b29592ba754560ad0c0184840000d81b486110228460560ad0c01847608c0d81b40007c200210441040c0184760f00d81b47a0f80e81d4000fc0c01840008c0d81b46c07c1c8210440e80c0184680d40d81b46c0dc1c0000560ad0c01846008c0d81b46207c190210440000c0184580b40d81b4500000e81d45c0bc0c0184468940d81b43e89810a0004e089 132 (i-15) else
  if i<40 then read 0x801738e700100240600dcab9500801102805720e40c5b8b30ce18c2b85308e10bfb7f2f0de0030066e2dc4 352 (i-39) else
  read 0x4a495943287494a092124652cafd1b4635248991521e51c8593721242683907a067ec809019fe3f47ecfb1f73dc7c8f31ea3c478d2d28a4cc9892925650ca1d25282484b1d3f2bf46c9d93d226454879392164dc84909a0e41e819352024067f8fd1fb3ec7dd519f25367a8f11e34b4a296da624a49594328749493921246474afd1b22e4648991521e4448590d21242683907a06414809019fe3f47ecfb1f73dc7c8f31ea3c478d2d25e4cc989672d250ca1d6524b5e490d5f2c246ebb95d2b644eba9ad2ae42e84909a0e41ea99552024067fcfd1fb3ec7dd712e63d6b78f11e35ac96d31af659cb494328759492d7924357cb091ba938c4ad913a8f564ab90ba1242683907bf7554809019ff3f47ecfb1f75f4bf8f5ade3c478d6b25b4c6c09672d250ca1d6524b58c90d5f2c246e9ed5d2b644e9cd592ae42e84909a0e41ea99552024067fcfd1fb3ec7dd4f2a23d6a68f11e35ac96d31ada6feded43287664e99b9ba273cd9dcd322646d8dcb35b724c598ba1242683907b8a71c80901b533f47ecfb1f7616c29a7b4b3c478dc3baa68ed19bd37e50ca1d993a66dcdc9cf36a734c8991b5e6c4c69ad31662e84909a0e41ed59c7202406d48fd1fb3ec7dd85b0a694d38f11e3704ea9a3b4666cce943287664e99972c773cca993322646c79cb31a4e4c598ba1242683907b1271c80901b0e3f47ecfb1f7616c294db063c478d9f3aa68ed19e73d250ca1d253ea484f29f32bf46cf1977a26a76d6d75a167c484909a0e41ef69ef2024067f8fd1fb3ec7dd73ae375c7a8f11e34b4fb9eb26279cf4943287494fa9213ca7ccafd1b463524899e13be51c859fd21242683907bf27ec809019fe3f47ecfb1f7764ed9d71ea3c478d2d3fe7ac989e73d250ca1d253ea484f291d2bf46cf1919226784ef91121643484909a0e41eee9052024067f8fd1fb3ec7ddd93b675c7a8f11e34b4979eb26287d24943287b570ea4743291519ed1c6390d07a1141a83717e2da1242683907c1282680901c823f47ecfb1f780d1fa014033c478e2344792d12a1f47650ca1e395aa8dd0ca3346ab4509a3141e84506a0dc5a8bc84909a0e41f04a09a02407158fd1fb3ec7de0345280500cf11e388d11e3d44a87d1094328786d0ea174324748fa1542646507a1141a8370590d21242683907c1282680901c0e3f47ecfb1f780d02a014033c478e2344789d129bd37e50ca1e754ee9ccdc9b34aa9c4c8991ca66c5379ad31662e84909a0e41f36a5f202406d48fd1fb3ec7dd85b0a694d38f11e39ace19a3b469a4ce9432879d5339972c7994ca993322646c7a634c24e4c598ba1242683907cba97c80901c9a3f47ecfb1f7616c294db063c478e6b34268ed199dcb250ca1e754ae58ccbd95caa64ec8991ca663e9ce5131662e84909a0e41f27a5f202407268fd1fb3ec7dd85b0a60ea68f11e36872d9a3b46a8545943287a6492e9f24357d4b91baeea154e913aea6b4f8d0ba1242683907d1e9fc809019ff3f47ecfb1f75c4b98f5cf23c478ea325b4c752a9b51650ca1e9924b58c90d5f52e46e9ee8552a44e9ce9352242e84909a0e41f47a7f2024067fcfd1fb3ec7de7b2a23d6a68f11e3a8c96d31adaa254594328749e92e8724357c8ed1ba33a1541913a23a0486d0ba1242683907a0b9fc809019ff3f47ecfb1f79ed3e8f5cf23c478d2fa5b4c746a49c7650ca1eb15aaabd23e335a6b455da3159ab3d06a0dc5a8bc84909a0e41f04a09a02407658fd1fb3ec7dec759280500cf11e388d11e3d58a88759943287ac50deaf42f47e8eead233aad66aa941a83686e0ba1242683907c1282680901c0f3f47ecfb1f7b1d53a014033c478e23447ad513ec344250ca1e1b58285d5f91d23eaf55d91959aae506a0dc1643484909a0e41f04a09a02407038fd1fb3ec7dec756e80500cf11e388d11e2758a 462 (i-40)
def cyX5 (i : ℕ) : Spin :=
  match i with
  | 0 => turn decX5 19 2 4 170 0xc0184320680d81b4000700e81d43c00004112280003f8000dc1bc4793b0c418c4393f1160000d63140040c0184348650d81b4388000e81d40007903ec6202040007e0dc1bc9d08e0c418c9f0860002280df496085 (-6782) (-1) 2 (-3)
  | 1 => turn decX5 19 2 4 170 0x1c83706f0cc1a8310630ec1dc0007a008f258214300612702303606d0001f09e084110000048b0a0000e60003706f0d619c310630ec1dc3d800006a6500103006111a4e43606d0fa0004293d00022403f988081 (-6782) (-1) (-2) (-3)
  | 2 => turn decX5 19 2 4 170 0xc01843208c0d81b40007c100210440000411828000978000dc1bc939330c418c3b07726e0000d64940040c0184468650d81b43e80010a2040008903ed2202040012e0dc1bc991260c418c3b0770004d80df796085 (-6782) (-1) 2 (-3)
  | 3 => turn decX5 19 2 4 170 0x1f83706f0cc238310631042180008a008e658214300612604903606d0004b03a07526800004898a0000fe0003706f11e19c3106310e20c45800006a0500103006124a4c43606d25a0003a0750004d403f688081 (-6782) (-1) (-2) (-3)
  | 4 => turn decX5 19 2 4 170 0xc0184a00000d81b4a2148298000560ad00e5a4040c300610002303606d2d01f0000841105b001431218628c5283706f2840003106329c000578ae03cfa304083006111a0003606d0fa5a4428002da22400b190108 (-6782) (-2) 1 3
  | 5 => turn decX5 19 2 4 170 0xc0184a00000d81b4a2148298000560ad00d5e404203006111a0003606d0fa5a4428002da22400f0901030c0184001410d81b4a4945000534560ad00b66486183f96b0dc1bc478000c418c438001165bc10d50c102 (-6782) 2 (-1) (-3)
  | 6 => turn decX5 19 2 4 170 0xc0184468000d81b43e94810a000a808900e6c4040c300610005503606d2b05900015c1582b40140121860fe5283706f11e0003106310e0004595203cee30408300612aa0003606d2ca564ae8001582b400ad10108 (-6782) (-2) 1 3
  | 7 => turn decX5 19 2 4 170 0xc0184468000d81b43e94810a000a808900d7040420300612aa0003606d2ca564ae8001582b400ec101030c01840008c0d81b4a487c0002104415100b7248618b395b0dc1bcab8000c418caf80015e2b810d80c102 (-6782) 2 (-1) (-3)
  | _ => blank
def bkX5 : Book := ⟨getRow decX5 wrX5 19,rfX5,cyX5⟩
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 4000 in
theorem tableX5 : Checked trX5 bkX5 415 := by
  have h0 := emptyBook trX5 bkX5
  have h1 : Checked trX5 bkX5 84 := extend (len:=84) h0 (by decide +kernel) rfl
  have h2 : Checked trX5 bkX5 168 := extend (len:=84) h1 (by decide +kernel) rfl
  have h3 : Checked trX5 bkX5 252 := extend (len:=84) h2 (by decide +kernel) rfl
  have h4 : Checked trX5 bkX5 336 := extend (len:=84) h3 (by decide +kernel) rfl
  have h5 : Checked trX5 bkX5 415 := extend (len:=79) h4 (by decide +kernel) rfl
  exact h5
theorem closeX5 {S : Set Vec} (ctx : Context trX5 S) (x : Vec) (hx : trX5.t.b.alive S x) : False :=
  book_ok (n:=414) ctx tableX5 (by decide +kernel) x hx

/- 2 1 -5 -11 -41 -/
def trX6 : Trial := ⟨at21,grp21,1045,13⟩
def decX6 (u : ℕ) := addDigit 0 (u/1%6) (addDigit 1 (u/6%7) (addDigit 2 (u/42%13) (addDigit 5 (u/546%43) (0))))
def wrX6 (i : ℕ) := read (if i<1216 then (if i<608 then 0x12f00adc114ff158e612e00ba8d14bf1439212d008511147f1041412c00c72f143f119680f8d08422102409976103c09fdc12990bfda13ff1458a12890cec813bf13f240bf908e780e5a087be0e6a098ce0ed509f340cc908bd80ca10c54410540a4f20f450be8a0ec00cf9a0d690c6e8122909e38137f11b600f7f0ad260fd40be360fb40cf4612010d38a133f114fa119208ed20c450975a0b5409b9e0be60c8680b840db9a0d9f0b0c80c960c83e0b340db700cbc090a00cdc0a1b00b560ac5a0b860bf8c11900c3d012ff13b520c140db460d54090220c440dac80c170832c116108bb412bf132a00cbf0aff60b360bee40bd70d2160b37082ae0c9509e680b87082840bd5084a60d7c093940c15095b60be509e3e0b770cd2a0c470825a0d570af240aa60c69a0f7c0998210d809dc6127f152a4103909fe810c00acb4123f123b80f5c0d0f60b420a4020d8b0b7340d420bfbc10910992e11ff11caa10810a1b611bf127540e0a0bf920e5f08c0e0ec4096b80e6f098da105009f40117f14db80fd10857e10380a57c113f11adc0fb10a9c010200d24610ff11cfe10100961010bf121ea10000c4fc107f150d60b430c71e0e0b0828a0ab20ab100c730c6ca0fd008ae8103f10f600fc108d0a0fff1238e0fb0095920fbf120700f6f0a6a20f990b5900f7f1527a0f8808cbc0f3f110740f79099880eff11ce60f6809fee0ebf14e4e0f590aa980e7f1212a0e7a08a700f400973c0e3f120b20f300a1e60dff116080ee30aeb20f190b2f60dbf116560f080bb7e0d7f142d20ed30bda00ef10c6280d3f13cba0ee0098e00cff147400ed009f460cbf14da60ec10bf440c7f146140e0c0a7a40c740c35e0ea109aae0c3f12a060b440c3340d47085060b4709c7c0e7908b420bff131920e68093ca0bbf1498c0e580a91e0b7f134380e0f084880e4008d100b3f137d40c13086620cdb0910c0bd3097720e190c43c0aff158aa0e080dbb20abf156ee0b91084160ba90996a0b130a1f20ad30b0e00af30b7460ac30bb8a0af1090b80b930971e0ac1099400b010b0b60bab0bb600ae10db5e0d990c3940a7f159520d880c5b60a3f14fe00d790bae209ff11e420d680a34209bf12b4a0c630b00e0d510c340097f158fe0d400dab6093f155f20c830ba640b33084e80d200a2c408ff12bc80d100b1b208bf13cd80c43084be0cf80d3a8087f13e280bd1082720b83084940cd90b5a2083f1526e0cc80bc0807ff131860cb90c26e07bf158d40b530d9e40ca00b32b077f13d560c910c43b073f14d580c810ccc306ff11c4a0c700d98f06bf12e680c610bb89067f10c600c510bb5f063f10c8a0c4108e6b05ff1129c0c300a3bf05bf12cc40c200b2ad057f13dd40c1108e41053f112720b73090630bf80ac1d04ff123160b530b8e90be10c39304bf14e2a0bd10d8e7047f154900ad30925b0b130b69d0b030bae10ba90cbf1043f11cc80ae30ce130b910d8bd03ff1543c0b8108ded03bf112480b710b673037f1279c0b610c33f033f14e000b510cde902ff143560b400d89302bf12d6c0b3108dc3027f111ca0b200c97b023f114a60b1108fbb01ff1296a0b01091dd01bf10db00af109ea9017f14fce0ae10b841013f140e00ad10ba6300ff10b8e0ac10cb7300bf11c9e0ab0099e7007f124ba0aa10c26d003f14d2e032c2a420030c2c862031c2d750041c2992206142ac5404442ae76040c2b09804242c80e03bc2a37805b42a7bc03cc2ae2205bc2baee03c42d04207ac28794049428dfa0474298a4049c2a57007bc2b680048c2d23a03642832603542aff0035c2cdcc03842cfee046428b5a064c2b60206442ba4603f428b3003dc293b8039429bc203fc2a4c805e42ab2e02842b11605f42be60025c2844c06a4286c202a428ef604dc2938e02942955c027c2a00602ac2c226050c2d9f005e42864a03f428cb005f4290f403dc29dc004042acae03ec2bfe005342973003042a3fc02b42aea602ec2bd94057c2c3fa032c28a3a03342bd6a031c2c81403142d4e003642adfe035c2b24203742cdfc04dc29cc4050c2a32a06a42a54c05042cdd204f42d4380614284d0041c2a91204442da20049428d2e07ac2a4a404742a8e804a42ab0a07bc2d16e025c2867404c428d04067428f2602ac2978402a42a67202942b56003942b9a406842c25602842c44e027c2d55e02ec28ed8057c29ba405342c86e032c28404033428eae030c2a1e0031c2b0ce03142b2f003bc283da03c42970c008e29b3e03cc2a3d800a82a5e805b42aa3e05bc2d2c4064c29496046429d1e06442d27004242a13804442a35a041c2a79e06142b68c040c2c35802e0485000298493ee049429e9804a42a4fe04742a720049c2ba52048c2cfa602a42889c067428b12068429a0004c429e4402ac2acde06a428482039428f0204f42b14c02842bbcc05042c47e025c2ccdc02942d342027c2d9a806a02910004d829766025a2a63c05082aedc04f02bba805002c652025a2950204c02995e027a29fac051a4aa6e05224bfc20360289f2038028c14028629aea025e2a9d803702c5aa03582d49803502d6ba03c028bea05b829f1c025e2abd005b02ce0802b02899e053029448009229eda02e82a77a00a82aba603002ade005782bef000526872804202a0c002582a93002902d1b604082d612004068d64046029a30005a69e7402902823c02f4486aa025c2935e03d82959803f0299dc03902a23a02644a8ca03f82aaec02a02af0602a82b56c03e82bbfc02a42be0604002c26202582c67c02782cf0402802d9ae039228a8202a22a1f801002b10a02aa2b30801482b77001182bbb402822bdb201102d54c00ea28638029228c7a00e229dae00da2c41200de2d0de0092285ea00942880c009028c5000882a80a01822b2d8018a2c60a00962d09000c2287dc02a628e1e00ba298ec009a2bb0c009c2bd2e02ae2834a01c62903a018c2b03801842c36a02962c568027e2d01201ce2d47a03962d678008828542008c28764008e28dca00962965201142a120008a2bcb6011c2d6720280282cc03902982002782a2ca014e2ad98011e2bc8601062c50e01862892c000029112018e295f80296297f601c429c5e02ae2a07e01cc2a70800244ad4a02a62d3ae027e2d5d0011a2829c0102295ce014a297f002a429c1002ac2a27601122a6de02942af4202842b16400224c496027c288b400922935800ac299be02ac29be600a829e0201ca2a04e01c22a270008a2a46800882a8ac00902aace02842acf600002b33200002b776008e2be0000002bffe00942c68800002c88600002caa8008c2ccee01802cf3a00962d13200002d774006868661006668cc7004c68ee900526acc5003a6cee500506930300446b30100306b967005869b61005e6a60b00406ae9300286b93d0048692af005469f7b00386ae6900666ca23002a6d6ef002449f2d00244b25f00646b4a500466c17100326d6c50074687b1005e68bf5005468e17002049abf00244a34700666a58d002c6c7ad004c69efd00346a341004a6abc9003e6c11d0018491e3006069a8f001049bdf002c6a317003c6b205005c6b42700184b847001c4c73500506cb9d001a4cd9b00f648733000c488ad009228d7500a82b3d900882c2c7000848247007068493008c28ad500a82913b00144979b000029fff00104af1100962b9c100002bddb00002ceeb00164d35300104d9b9001c2805b0024280af002228053001a28125001a280a100222819d0022280c5001a281eb001e2806b00262813d0000281550000281fd000028020000028019000000000 else 0x25f00a16850bf1163225740969425d90bf1a507f1449a25c80d666503f15a1e25b8093f44fff14a5e23f70bc7a25a10c2b64fbf157f625910c4d84f7f13c3c25800d5944f3f159f425700d1084eff145de25600a4144ebf12b7425500db884e7f1561c2540083ec4e3f1060c253009d844dff152d42521085904dbf10f54251008bf64d7f1103825010dae04d3f1406224f008bcc4cff10f9024e10d00c4cbf134bc24d108b784c7f131c824c00da624c3f1574224b10da384bff1408c24a008b244bbf10f3c2490088834b7f136f024810a65f4b3f12d5a2471088594aff132c424600d9654abf12d9624500882f4a7f1371a244108e954a3f112f024310d93b49ff1550e24210d91149bf154ba24100b47b497f129d024000b8bf493f10e1623f00a56348ff11a3a23e00875d48bf136c623d00b1db487f13daa23c00d83f483f12ebc23b00d52e47ff13f5a23a10bd6447bf14b9c1f890db402011089b6238109460477f12f6422130898c236809436473f1490823580bc3e46ff1321022030da1a23400cd2446bf11e0c22b00953822980aed023210c424467f158b01f9e0d5341fdf0a61e20a70d50a2146083d41f160b09e1f9c0b2c022e10a132463f126d022d10c35245ff157de22c00943c45bf1491a22b10add4457f14a1620270b21822990c328453f159042288093be44ff1499822780cd5444bf11ef020840c6c41e840d3901f270d9f620860a47a1e860b14622410d75c447f105881f8b0ac8a1fab0d73222200b2c6443f13d7a22100b70a43ff1082822010ab6443bf142e421f00b1ca437f13da420120b5ba1e920c28621d00c25c433f13a0821c10902e42ff14f4421b10d46e42bf1138c21a10d444427f114b221900a504423f11b7221800d3f041ff13fb421700d37241bf13e3a1f1108884215808eea417f139121f310a43e21410d76e413f1057c1f510885a20cb090e221210aebe40ff1499221110bdac40bf14bb421010d522407f1144020f10d744403f1055220e108e963fff123041ef10a3ea20c90b71c3fbf151f020b90bd823f7f14b8a1fa8085ba20a10b6c83f3f152ec209108e183eff1228620810bd043ebf14b0c207008d9a3e7f13966204b0b620205808d703e3f13894204908f923dff14f7a20380a0783dbf115a21e9008d1c202108f3e3d7f1504c20100af3c3d3f109002000086373cff102ee1fbb090e11fe90860d3cbf104021fd90ac713c7f15b741fc8085e33c3f1043e1fb90b6f13bff127f01fa8085b93bbf103181f990b6c73b7f127c61f880cc1b3b3f140f21f790858f3aff103301ec3090391f610abf33abf15aa21f510b2593a7f107741f40085653a3f102c41f3108bcb39ff13ace1f210adeb39bf1257a1f110b22f397f1079e1f0009ed3393f14e3c1ef108b7738ff13a7a1ee10ab7538bf15a781ed10ad97387f125261ec10b61f383f127481eb10c95137ff11a7c1ea10d61d37bf13c9c1e9008d1b377f137ec1e8108f3d373f128ec1c8c09b981bd50bb961bb50db941a790bf861a990d6fc1b370b044195109f0a19310b01a1c3b0a98a1ab70adce1cf30da981b850d6001aed082a81c7b0890e1d130ba1c1bf7088e41ba70a8e21cb40b5ae1d7a0d0f01a4c086201dd109b7436ff1299a1d890bfb61da2097061947089bc1d690a9ba1da10a99036bf1219019ce0a2ac1d880cf76367f145541d790be3c363f145fc1d680958c35ff1206a19f50aae01d500d14435bf11c261ca1086501ba4097601bf40b75e1d2909d9c357f1388e1ad70c8441d100d2ee353f11c801d0008e8434ff139361cf00bb4e34bf143e01cd90d7081cd808386347f105341c590a384199b0a7c81a1a0d04e1cb1087a0343f106d81ca008be433ff110321c1909f161c880bad033bf143621c7908722337f1072c1c6909c76333f1383a1c580c2da32ff13b821c4808d3432bf137bc1c390a8ee327f121c01b040be421bd7097b41c180a480323f11a0a1bb70aae61c010865631ff1101a1bf10887831bf107921be108ede317f1234c1bd009544313f14a0a1bc009baa30ff125c81bb00acba30bf123a61ba10bfec307f1456c1b900c430303f13b1c1b800862c2fff102d61b7108eb42fbf123221b6009b802f7f124f61b5009da22f3f151c01b410a84c2eff118781b310c4062ebf158741b130ceb01ac20d2f41b100b2782e7f13c961b01085842e3f10f4819570bcf81ae808bc02dff10f781a7c096161ad00c2e02dbf13b701ac10ba2e2d7f11e601ab1097ba2d3f11d101a03084401a98083982cff1053a19c90a39619b90a7da1a780d0602cbf145361941087b219210b25a1a2b08956196109c881a490d61e2c7f104fe1a39082c62c3f153be1a290870a2bff106f61a180cf8e2bbf1456019e1089021a01095a42b7f156b219f10aebd2b3f125f819e10b5232aff10a3e19ab0c1ef19c908c732abf13b7619b90a3e92a7f1195619a908c492a3f13b2219980a5e129ff11bb419890b91329bf1418819730ce3d19710b895297f1413419610c0f3293f1382e19500a49128ff11a1019410b15d28bf106cc19300b7c3287f10d4419210c6b1283f115ba12e60aca819080aeca27ff158f213160a3cc15620837a18e80a59a27bf11a7013760ac0015320c59814be0a34e160508bae13960987a13a60a32414ee0bede18a008716277f1372614460ab5816100ad7a16300c712158f08d5212c609e6214560a2a614760cf7018580827e273f1047414260ab041304083fe146409d9618310a1da26ff1277818210ac8426bf1433213e60d2e817b30a3d218010ae7c267f1496e175908bde13b609f1017e10a354263f13a0217d10a57625ff10b1617c00891425bf1300017b008d58257f13888146708f7a17980a4ce253f11aac175a088ea17800ad2c24ff157b417700847c24bf1028e148f099d017580bbf0247f1317a17480cd00243f11e4814350d9cc17310a42c23ff13ada15cd0bfe6149a0862615ae09958158c09b7a17010a62423bf10bc416f10bb78237f11ef616450c3d616d90a162233f1285016c90c38222ff1595e16b80c5a422bf14fda16a80d6b4227f15a8415460d60c1690084ac223f1026a1680086ce21ff1359a14020939a1505095bc13d30a4aa16580826021bf104b615260c6a016410a5ac217f10c7e16310a7ce213f1194a16210ac1220ff143f216110c38820bf159461600087a6207f1368415f10ae0a203f148de14070bad615d90d24c1fff1116a15c90a99c1fbf1217e15b90c5561f7f13d3815a80cdde1f3f11e6615980894a1eff130c615890ab6a1ebf142cc13640b1d015700cd8a1e7f11fb61560084dc1e3f1032a1550086fe1dff1365a154008f861dbf10bb2153009c521d7f15214152009e201d3f14d2815100a0421cff115b415010d1501cbf1126613c008ec014e80a8581c7f111dc14d808a521c3f130b414c80a1c81bff1171c14b80c3e81bbf13b5e13800d71a13300ae161498083441b7f104e614890c5621b3f13d4412d0085121470096221aff121f014610b1dc1abf1160e14500c2ec1a7f13b8814400ba3a1a3f1433e143108d4619ff123d614200ba1019bf1426c14100d5ca197f159e21400097c6193f146da13f00a6b418ff1118813e109bb518bf1491413d00b991187f10e6a13c008ebf183f1384013b10a41317ff1192c13a00c41117bf13a6213900cebb177f11ea813800d719173f15b5c13700bb3516ff1443a13600928516bf1275a13500c7d7167f1186c134009f27163f14e1213300ae1515ff158bc13200c14715bf14bf013100c369157f13ae013010853b153f102dc) else (if i<1824 then 0x967f3254038e82a6a8963f31cb838d80b1528c3f13c1838c80b9da8bff1427e38b8289fe95ff3427338a829d3095bf335a738990ae408bbf14a6438890db0a8b7f141dc38780a7868b3f111b238680d4508aff13e7c38580a7328abf1130238480d3fc8a7f13fcc38390ad448a3f14a3a38290da0e89ff141b238184b15e98bf5246a38084c855987f53bda37f84ca77983f50f1037e86ab9f9abfb005237d84d64797ff5489b37c84d86997bf540130001bbfd100019930700017be810001591b700013c0ad00011d2550000fbe0d0000dc02f0000bc1e100009ca6900007b37f00005c04b00003c1b700001ca3f37490c79689bf12b1437380af78897f1099c372909f94893f11a88371808b6688ff110da3709098b688bf11c1436f808b6c887f110c836e80af90883f109a836d80cc4587ff1421836c9090ca87bf14ffe36b809e14877f14d3436a908848873f1078036980b05086ff1097836880b27286bf13ca836780b026867f109cc36680b248863f13cfc36580b9fe85ff142663649089aa85bf10a14363809898857f1470436280932d853f1280236190c21984ff1380436080886684bf136d235f808a34847f1309635e80daec843f1562835d80dac283ff1567c35c80a54683bf11a1c35b808938837f130c035a8086ec833f1365435980a49e82ff119c835890aa8c82bf1213c35790aa38827f120e835680bcec823f1324c35580cff481ff144d6354909c4681bf1380a35380cf4c817f1448235290953e813f130303518099d680ff124b435090ae3480bf14a5834f8089c8807f1301e34e90d222803f1129034d90ad8c7fff1493234c8089207fbf12ff434b80cd0c7f7f11e3c34a808cc87f3f1108c34980a7b07eff1125a3488087347ebf137443478086e07e7f135a0346808afa7e3f10f66345808c9d7dff10fba34480c82b7dbf1193e3438087db7d7f136483428087877d3f135f4341808ba17cff1106233450d4da34010cdf67cbf13e52337d0b656339309a1e325c0b2ea33d90b0207c7f10d38326c0d462327e0b19a33b80c6ee7c3f1188a323e0d36632da0c622337e0c5f833910a0ba7bff1272a322a0a06633780a13e7bbf1168633690b24e7b7f115ae32dc0a11433500ba587b3f143f833400c5027aff150c432970c4843329090647abf150ca33190b0627a7f10eac33080b2847a3f13cae32f80d4a479ff13ed032e90b69e79bf1517232d809cdc797f151ae32ab0b67432bb08fbc32b90b5f6793f1519c32a908f6878ff150a0325b0910b32900b54d78bf12a24326b0b7453279090b7787f12a6632690908d783f12a1232590b64977ff1271e32480a26f77bf12b2032390b5a1777f126ca32280c8d3773f113aa32190caf576ff11c2031030a86430f30aa8630800d30c30dd08c0231e80948a76bf1495c31d90bd10767f14c982fe90bf3230500ba9a305708d7c31b1093e2763f12fb82f9909e8c31980bc6875ff132e230da0a90c302a0a6c031230b9f2313b0d168315a08a64314a08e00315908b3675bf131a431490a258757f13afe313808cb6753f110862f7b0a87031200d31874ff11d5230740973630a7097de310109e1a74bf11b0630f10a8c4747f1216c2fca0cf2830d8087d0743f1363030c80949c73ff149622fec096be30b10bd2273bf14c7a30a009472737f149b6309109004733f1506a30810988c72ff11d3a30710be9c72bf144ee3060095ec727f1210630510ab40723f142a22f9f0bc5030390be7271ff144c4302808aee71bf10f4e30180a486717f119f8300809010713f10b4c2ff90adec70ff14a102fe80cfb870bf146322fd80b5cc707f106b42fc80cf64703f1448e2fb80b76f6fff108042fa90d76d6fbf13c482f980a6356f7f11a642f8808fe56f3f10c1e2f780a5396eff11b0c2e360c5ec2e460ce742e11089e02f500c7ba6ebf1184e2dae0c7902dbe0d45c2dce09a9c2dde0c7662f200c4f06e7f150be2dc90da442e160b5d82e260c4c62d5c0b0f22d6c0cece2d7c09f8e2d8c0ce7a2d6e0d2be2e750a1082d9f0c76c2ded08f502e77099fa2dfd0a0602e2409d242ea10bb006e3f11fb02ddf0a6fc2e880b1a66dff13cc02d9b09dd82e710c65e6dbf13cf02e610b3026d7f116622e510c6346d3f13cc62e40098c26cff147ac2e300a14a6cbf1169e2e200a0cc6c7f117462e100afba6c3f10a7a2d5b086b62df90c4906bff13d1a2de90d37e6bbf114942dd809fcf6b7f14d942dc80cc996b3f140c82db8092d96aff1282c2da809fa56abf14e902d9908c1f6a7f13af82d8909b0d6a3f149e62d790c9f969ff11afa2d6909ab969bf149bc2d590b451697f109c02d4909a65693f149682d390a2ed68ff1185a2d2908ecc68bf1236a2d1909f88687f11a8e2d090bf08683f144b82cf908b0667ff132d62ce90d31267bf1124e2b0e0aa622b3f0d0c62cc808e7e677f139302cb809aa2673f124d82ca908b0c66ff132ca2a8e0a8be2adf0cf222c880c42a66bf13b2e2b2b0aa682be00d0cc2bd00c81a2c61087ca667f108522c500bafa663f1430e2c400bf3e65ff1541e2c310c7c665bf12c942c200968e657f121422c11098b0653f11c2c2c000bf1464ff154722bf10c79c64bf12b1a2be10be96647f145062bd10a6cc643f119382a7a0d1742bb90d58e63ff105b22ba909dcc63bf138a02b980a876637f112962b880ceda633f11f622b790d31e62ff1123c2b680a88262bf112ae2b5908a7c627f109962b4909748623f1565e2b3908c2061ff132ee2b28096ca61bf120f42b19096a0617f155b62b0908b4e613f1319e2af90d5a060ff105a62ae90ce9160bf143fe2ad908805607f1329a2ac90ae3f603f125a42ab80c7835fff118182aa90c0c95fbf138582a990cd955f7f143022a89086b55f3f131742a780cd175eff11e542a690c6405ebf13d022a590d0ea5e7f1347a2a48083ce5e3f105ee2a390d4865dff115242a280adf85dbf1589e2a190cd785d7f13ea62a09097d25d3f11d8229f90c6be5cff12c7029e90a4265cbf13ad4283f0cea429d0085785c7f1036029c0089925c3f12f8229b10ab345bff142b427ae0a03629980842e5bbf105dc29880b0f85b7f10a20282b0c40029710b0a45b3f10dbc2960085a85aff1031229510a5a65abf10c9629400ac0c5a7f1231029310b6b65a3f152f829200afa859ff10a74279a0d5b829090a25e59bf13b0428f90af2a597f10e3a28e80884e593f1360628d8090d658ff10b5e28c90a62a58bf10bac28b90ac90587f1432028a809058583f10b8828980a9c657ff13462288909e9e57bf11a4628790a4da577f10b2e28680aee8573f1591028580ae9456ff1593a28480d4f856bf13fa228390a174567f1284428280d6c6563f15a8a28180a36c55ff12bf228080c4e455bf1500a27f80b2d7557f13d8027e809b37553f1265e27d80c9cf54ff1147c27c80d69b54bf15ade27b80d671547f15a3627a909e2b543f14f5027980ad1953ff157ea277f08caa24010b0ec27780aa3253bf134da25bd0bb4227610d2b8537f1120625f50b6aa26050d6a827410a792533f117ee25df0a9b426de0bac427200d21052ff11c3e27110d65452bf105e2259709a4825a70af9c26f00a6ea527f1121225cd0af7226d908d28523f123e825410d5ac26a908428248608ea825270968826a80bf0e51ff1546c26900da9e2691095e051bf155e624460be6624e708ae224520aa9225320c64c24f20a84626580ac60517f123e226490b60e513f151d224930cf5224130a03c25130d14a24140d54024040d76225920d51625a20d7382600085ae50ff10300 else 0x957f10000977f300029a7f50026a77fb021ea73fb01f4a6ffb01caa6bfb0176a67fb014ca63fb0122a5ffb00cea5bfb00a4a57fb007aa53fb00509a3f5001aa4ffb0212a4bfb01e8a47fb016aa43fb0140a3ffb00c2a3bfb0098a37fb004499ff50014a33fb020ca2ffb01e2a2bfb01b8a27fb0164a23fb013aa1ffb00bca1bfb006899bf5000ea17fb0206a13fb01dca0ffb01b2a0bfb0134a07fb010aa03fb008c9fffb0038997f500089fbfb02009f7fb01ac9f3fb01589effb012e9ebfb01049e7fb00b09e3fb0086973f30001993f500079dffb01ff9dbfb01d59d7fb01ab9d3fb01819cffb01579cbfb012d9c7fb01039c3fb00d99bffb00859bbfb00313c780b6fe953f108103c1c08ff83c6009d7294ff152ce3bfa09a543c4908e0c94bf1227a3c3909ad8947f128e03c282bab896ff339433c190c2c2943f158023c080b4f993ff12a4e3bf80ac4793bf1243c3be80c3bd937f13bb23b44095323b540b7523bc8694de9b7fb005c3bb909ac6933f128fe3ba90bce692ff14b1e3b9809fe292bf14e5a3b8909d6c927f1385e3b7909466923f12f583acc09cee3b600bc4491ff132223b510887291bf107aa3b410bba2917f11f203ab30946c3b280ce32913f11eba3b180d27690ff11c983a3408d8e3b000a72690bf112ea3a93099943ae9089d4907f108ee3ad909d06903f137da3ac90b2308fff116e03a0b0bc5c3ab00bc328fbf1315c3aa04c29898ff535683a910b9e68f7f11f3e3a806a43d9b3fb00ed3a710bbb38f3f10b3a3a600c87f8eff119143a500caa18ebf114d03a406c1c59affb003e3a300a3958e7f12b9e3a1b0bb0b3a19092318e3f10e043a090c3158dff14d8239f80d59f8dbf15a0c39e80d7c18d7f12d4238490ce2038590d26438690cd4e38790d1923954099f439640bc14382e09acc383e0d240388e09a24389e0d19837ec694ea38cf08e0638df09ad2394409cf4393708d883960086a48d3f135c439500b9d48cff1429039410b2248cbf116d439300baac8c7f142a8392028fb096bf3256a381c49a5a37fa4cd60380a4d1a438f828f32)) 36 (i%608)
def rfX6 (i : ℕ) :=
  if i<598 then read (if i<336 then 0x9b9cd0801212c01db4dc0140120aa3ebe3be40a004803c1491a709f002433803b0a180280544dc7af932c444009009bfa210e00a00707200864b30a500260d8ce00e5804462b0dc0020ddc3950c50d400122de14a00900219a314b25d3444010045005899899200f803002c2651b9007811e04600a20686100ac00b81904b48880350058034a921407c340fc01402a09601dc2c600a01546c009200b80d04b6260f4e25bc5d801201302b3c1c2a40090ae3dd09861ca004b4a1ea84cb01280244a0ff88e38094012130022806217c1c91ba0019e5e0110048871f7001815943b429000678986b801302801bb63c54d10d00980182ae2a201143f000c4c300680260f80a68678ac9c6214800300c226c00980a3d11e5646a004804dfc01536b344140460060ab8a88025114003054c0520090ec3db1e46025004c1a01c50d70068dd43900060e5803624a360003072e1cce75009801a3ae011004858009412f00880260980c809fc50801217801b80422f400982a3f41e3e00d004c2300921530068026128cfc6a380288f20130243cfc8440090078211df61560048630076d2f00500a828009f0ab802801c4d067b851c014199019b25dd0e01114484b0008e1b1b70ab40360047159fb851212c00238ec0422910a0001078ee4e00b004c00823372b005802600474da1a801c1400023a4c28400e17c00104a60116a880200d2edb295004801004976fa4f802400803cbb3d25414900400d9dae00d0a680200924370188544010c9d0d18029d5a90802204cc014eb925e011826600a770804c08c00b006a565dd808200580344daee4024002c2c40327600120a4e30a004804d990014008b9c50480066d79ee801c14000336dcf8400e09e0019b2628e007007c00cdc7163003803e0066e7852803c00f00337bcf4c01e0078019bce33e00f003c00c2ff006a175d1800600c0529c221940030061abc36509e0019e3600d004854021802c24d00242a0cbc6b99ce85b202300300c0864009682011c02001540ab98000c4c70c10025a1003b78780a40121e40340b1c01aea51fc0019af600d0968d7000c00c1010025aa80683b3b5f87a2013003257dde400900781a002001540cb99000c353247002401ecb4163b81801c01f003098dbec00e00f8018f56dfe007007c00c1e72270025a4003700a00442a2e48003052c022e6941000180280111c6b97000c0101ef0024270cc06ef9e582a200f0031f2db7c12d0078018296d9e00f003c00cdd73c1007801e00609fb65803c00f0031ecdb4c01e0078019226eb2004854007601814d1f55c400061b7ae5801cae80022d8c42401600980107e62820072b800083bf5b9004802e0040c38da951a01b002050d654a9500d8010916c8e00700212ea14362305c4010036237b1c80240084deafdd8f4012004030c95602d52880200d2bcb018860401007920580443920084dab02c02214900403657cec560e6802006c1b3627289401003617980342a20084f6856d854a1500400e881ec6e00900200a813f018a81401005952d80283924c04e3a9cc01402628c01ed4c600a01331a018000b0b914c40269a600588599020134c7002c2943d5009a6594d600a01308400ac00b52b054402699e005a90899202b4b7096c01400e62e275c016a2e61c80ac0dc00b51f30d405604509d802801cc604e7a9fc01400e096279c016a7a62c803c092a0f005072498003800586b8392bd401a802c01a15120a25f828e00a01530f12ce0100052fe49b80ef265b09801200f4c212dd83c009007815956e2c60110ea000c1cb5532d44046006569aab871a02300300b050400952401580201ca1b0ad6000c14b58700487a80065838cb802438c0030bcc01a1515be00195b600d200ae3000cb1757f054402600600611580121784fa2c9c564b7500980180280115b4852000c1b356500882a000609faea801217801d806058438d5a2001825eba2004a8700760185430af5670006119802918a01330784fc014421007991cd6600a0aa80bc0a667700522640660674298db801c2f4002216c6a400e3a600110e633a148803c0087f71bf05440360041af84b8e4a01b002215c2ac00e15200106fe866007054000813f1b30038ea80043f38e2803412c0021fec6f472900d80102ae7d2152806c0087f30a105d403600446b80442a20082fca38c25c00e00416751ce142007002013a8ab006858401004b0fd8034e1200801ea3ec05a131004011094e02d0968020b4a8832651a1401003a43f93482aa00801d225c06267900401a4d4e00a47e80bc07e13b00523d405e5af35d802829202f05987ec0148ed096171c0160110aa9060c2c19b00521e4280038341802884a1c801c1b2c0148d900981502c600a468804c09200b0a1137513803500580349a28e80491a5c01414925800d001600d26e8ce0b2c00b38f003917012a00589e801c41832b002c25c00e45a18f8016716007229008a00b0bd04f510855e00584c806488c02380400148c10e4010c35e0290048720b0850b0ab0024db805010780940126e40238c2c04a00936c18b09968a20049a6006e3233af20f402600649780340126f802a0a3c5b402240600185e600d0049bb0c6802c1a90024d585b43ad85280243d800300c087c0093301550060442004996007891b0bb002428803b48390280121c801d9d1c5947fd0a0001825e8be004804cc481b301480242a057418384f802484c003135c05200934e15b123e14200485c0af89330128024da803c0061168012710326254c90c009007812d29613e004803c0b054300880242705d04a1804401212c2e60f7c02200909e1760a7e0110049b00bb82c73a500883c8006008092801212c2f600407ac00936817d0a0600d0049c000d04fb0068024df805825b804401221002b091c0220090a6012027e02500485e021050701280242f80461858df8024017002055c76401600980100484ba11c802008a0240a505940101050a180b42e200805a925c05a161004012c84602d09e802010013f00888b40100590a180442e2008072903c01a28100401503ee00d098802008840b018872401005d00805282ca00805e903c06216d00401500204ba106802008a00b10507240260420a1802804c4dc072802c2f413d009831847e00a01312d00a800b0e912d405605400584c89c202b023895c01400e25c011c0161660a480ac0d816300500383d8049005897828200f04f002c2f413d00782003e600a20680bc0ac227005107402604a0ab80280544d0039802c2e400e0a0022401627e00705500a400b0af00c82a004d00a00446ba12c003130c39400900983a03f600d1ae84b000c4bb1a1002401e04400c05082ea38000313ac2a40090ae00dc4663121ae804c00c4c30e50024350037016054801215c05600b083c0090f6012406043a004853009001000a88347800060ab906801218801d804002a35d096001864641e004804c0921e316704f40460060a18a48742023003054c82c00900983c051612e009092000c28b00690144c000618d88186ea01300300302a40090ae047001841e00489b009201000a8dd4390006259852801200f04c004002a13d1b200180200151028d8000c143149003803e0060e58d6801c01f00300500223750e400180280111908ed000c01400884f46c800600a00442923ac003054c82c0090d800dc35e2d6011072000c01011d00242f80461378cc803c00f00304bc51401e00780186ae34200f003c00c353159007801e00614584b803c00f003050c52401e0078018296412004859007601815b04f46c8006 else 0x3e47f22f90fc83ce1d7b005004849807bee192e8024008022f55c01512def200e3abe00a20ef790095d8b3a10d74258006eed80940121600250030294009854751001915e00489c3a79cdf14d00242c004ae71908801213c01da0cf98413d00980106ff11eea0003c0090f70ab754c0360040abba7801dd4100211fc023c6100401e48ee011e2c802013a00b0a1137401fc0200585185f200fe05002c01a4c10e46fc8030182e908e3000c01815574842a0006147abcb992013003055f7e8009e087158020142e5ea0b000c28b09772e4046006e7984f801201302c73bc41c0090098119e76152004803f7f012f008a0e79880060e1f23827a3640035a0c854009e0c00ec2a6416004f080077bf50188554011c54dfa80c4292008e2e350c015bce009811c0161660a4f03806a00b4ff00cb7ec0490058598293bf6e2e6fb001a3fd0a0001b7c800db24852000dbfd2050024390037e02912801214c0246ff401a0090e4045380a00d0048530091bec3b70048280006df20ac80241480036ccc2a415900d80136b638e0070c0000813f016ec840100592058034392008d8c850c015b6126e00e001600d0e4eda008402c14300276500780061178012148d88623f53400e1460013117a9209e806c0098bbd85003801007921780b43fa008d0ceb2c05a14d004012485e01111a8023443ac30088534010049c55eb4829200801d61cf50424d009801b1afaaa004851006f8ebd5d002402604bd39e0b872a150003664c014155009814f2f600a00914d0bc671b005114401f953375802804c204ca184fc01402acfc159f2d600a13c80bcb7e6f7005003b3f805309f8028842033c89e74c0232fdce000126779d6cd8803c0081570088a97370004ce7808734b2cc0020dfc0439ad0a8001263f9c600d667000841b008e6240100e10a580c42d2008c94e5cc0148f10a0027c016011268e7c01c398300523740260430df802b3c214001a002c2ac00e456653801614201922232353abcf50024027938d0580440121c82f213fc01a009378651006018a00499c324136bced00272b003b0d580a40139642c6681c27c009370016278f9f6004803f261383cf300272c003700811c8013998302631eca40090a6012025e35ec0c806c00836709f003b0880049a3e3482c2008025802c0238f99ae011efd600a15e92e008e00b00685249017c2005803720366c02207dc01b895b1e001825e00dc508fd000d90720f002401e049c85d9c801200f0240060575875af2001b1bf34e00484c008b2e3c1b0e4404600697be1a802423800363ce6b400900981283de00dc4cd90000d85f9790914026006c11cb68044398003630c2a40090ae00ec03029ec3ed7b000d8bfb2700242f80460a18a4b10a1980035d0c015769007827ef3e00d00484f2dd178b0ab0026e180500ab802af0202fb59855c0422a5ba4001002037e0a8dd50008024bd107240116e10a1de982e2008b6c8042f6d72500401640217bab8e80200a800bb9b055401e11200585caf3200fb7905ec01577d09e5aec016011bd685001ed59b0055dc40260440a1802aef2013b6186ec01440dbca015801773e0075db00a81df00505249616a3b8b802805578402b002edf41c9bb2010801613a0195d82a8578f0970026b10037bad8c3ac7201300312dc01a009b96015806042e004dc12a90030baf0026e00056bd990b8012013ab80b7ee9d5f5011801827e02900485e2d500100970026b416d00085dd8012178b6404ec015661007846c3ee00ab3c80bc088147005127405f563005d6e801c1ec02480500236251b6001851f5c2007007c00c337ae9003803e006b49804401214405c08ec022009ac8011c9ee00d004d6a008e1ff0068026b600780080056c0a36c003004002b6151e4001838602900484e2aa04db0148024291558b458094012244025944c04a00909c55e00200150a8d8b000c01000ad7f42800060080056c1a324003005002361d0a00018028011b1a8e3000d5db19d007801e006ae584f803c00f00312cc022009a08030027f4f2004803c1404b7a6b00243080560ab8094012240a000d8c0234590e400106ff4a6009054000814b0108ac68800040abd2780240170020092a3415100403f69ce00d14280200f34fb01685240100a90e580b43d20089f0905c01b439004023881e011a1080200a814301885c40113d90e5804683200806a905c2a41590044f443764b6a0480200ac46709f00480113f900854a8442008034d0cc0140260a8040c016206260804e7d400b0a113740273f2a15802804c1c8021d48c81400900983e28f6286007007c00d4730e5003803e0060ab80369923e800354ec81c00900781500301ca1b0d23000c157151525404600600800544434b40030acc01a149a6000182ae2a2a5e804c00c01000a8ee6958006a8984f80121c001b8d3e8c401e007801856746a0a4803c00c1571515204310006a81850801217001dcf0c02200982201249a601100485524192970050048990fc39cb803401217c02341dc014026096489e6fe0290048530090143012802653809c9cd854801215c7f84ccc02215157a00107ce0119828b1000932b0ab2b045480040ef80842932d400200904452a500401a40491ca126802245a12f016c9f4010f9d9b380b44020087d2cd4c01b0b1004048632e14a0b280223fb167006caf4010045217803616a0089268040a7415100448140211ce946802019a00b51b05540571ee00584b988202b8f34abc01400e63200fe56e00a00712c13be00b09707e401f236005804675a15402904fc0144219c200d24ce00a015139007e2335ff002402721428b809401212c90e4e9c04a0090a601205d600d99eccd000d3cb9b1002401e03c9dd804401215c7da00b233c00993a011273e025004c18009200c8a900242c92449db804401217c023092c02200994200f09e6bde004c97006e01815f4c66640006) 65 (i%336) else
  if i<606 then read 0xf8e0023de1ed0f587a43cdfe6e002001bcdbe6c81c77d4008006e8d3e5c2c8008df3be417d850c0b200237ce01f4dd6ba350e008df7807c8c04dc01deed400800665700e0077bb9002001994c038 78 (i-598) else
  if i<618 then read 0xf8c7c53e20013f867c23e0800ff807bf3df1ef4f767ba002e013f727b83a8200ff6e7b60037ed4f667b23d88013f607af003e00ff5c008fd69d20f567aa3d48013013fa83d3800f015fa637ede94f4600bfd10013f427a03cf800ff3c79d3bc8033f347993cc1e5cf2c7953ca1e4c01a7920071e44ea180364e3ab600a80444f4792a71e2bb8e40199fa003404b32d46700469439aa014ef4cab1bf4df0803622142512300472fa02ddecd434063a01dee8036b6b89cd26804676202ddea86b80629f90066ef37597fc00800521216a454fa7c00301770066f03760cc40080052a9a353b2fc960031813 156 (i-606) else
  read (if (i-618)<40 then 0x14404b26aa623ec80a33b3013c0a00a40638cfa0a43f7f26f8a40a80a802a9d521526a219ae32058e6f9c561ac5e0f6fbc648774c3065583916751180ca19e5b27a748b1051012c1024d53acc28c4ed84f0280290108286c2919367ef53d02a02a00aa7548548cd6184514148dbe71586b12ffdbeff106e232af8540e4484bc506aad9333cdb082c414404b0b3534916c0a3157813c0a00a4355ad6c0a460f325daa50a80a802a9d521526c3d9642dcec26f9c5602e0a246fbfa0c1e0813e57c391c94f07ee01a2e2e44c10b1051012c0d406b390828ce4404f0280290d56536029192fc1249082a02a00aa75485481b0d871cc2fadbe715806e13e5bef32507032bd0260e434785a1e0ed343459a4e2c414404b25892926490a334c013c0a00a435382940a40a6323dc680a80a802a9d521520563add171e3c6f9c560eb5754efbcaa5042cbb0af0391c805f4e7b4300ca25dc8b106b812c90c8d8332b0511b204f0281c4dd5ff114290eea1b676902a1db20aa09e2b3a37c5ed507727a3505ce0a0228cc0366ea1d1d41b660e40dd0c5398d1c676b1feb4d01ae04b223036082866506c813c0a044ff57d5740a4306c6d8ce40a82f8c2a959c1f60df3b8d93ca0e2e11826ec719c451d710cdcdb38d00390374cc60980719b9f5c83fd06b812c9088d807982381b204f02817fdd63b314290a451b639f02a12710aa48e2ada37ca7bbf744883d450c2113731e341ee27607c1d650e40dd23262481c609304a14eb1ae04b1a0036033640406c813c0a05ad5da6cb90a45ce46d96cc0a859582a9b48da80df2ccc3207e65591f22ebeea4456c649dcf41a5bd039037411874347196adabe42846b812c1020d8202220c1b204f02816c510816a02916fd1b63e602a08b20aa6ce368037c1843f34b71c90ab2bafe2b5d49ee75af6debd9c0e40dd3a1914e1c63e221402201ae04b1a3a36016c65746c813c0a027c50092590a45f546d9b0d0a8538c2a9268ac28df24822dcc960e703b9aaf320c58fc581e05180e90390374e9cee40718e4069207906b812cac60d832e93d41b204f0280ba70c243c02911731b66e9c2a1dbf0aa062031837c5f9bd03238b340ca6a78d781981c26d7d920b3c0e40dd22d6bc21c63281698bbb58484b081118cbc8bbd30b213c0a06a14819c0e0a4210c4d84140a810602a8278c66c66205db4720e0d42c56280ee85d456324205afd0183904a0590ad5c50842c737d2cd70612c20446118199a0b4704f0280b7b20670382910c04d910502a04180aa6879598e9760a65f88391887e334f8670c2086410809203400e46df282c260dab90b1facd4e64284b0811a0ec2488e2f7c13c0a0768c819c0e0a42b763b24140a810602a91f28be3011737b3720e0f51c8eae5c20f7207b8420868f284391a75b340923b5642c12846013d412c204695b9a820caf584f0281ba8206703829194ad8b10502a04180aa492b4f8e83184444c839c9073dcae9ab3db8e6c1083379e330e42a0716943688590b29d8220a5584b0811af554c6ac199c13c0a063d4819c0e0a42dbc3d84140a810602a9154d3277d85e10fb20e71f36dd83017c71d2f524200fa526c391e380fc2a82c6642c1002ac25c812c20406b3998ec88fd04f0281a6d20670382919cbeda10502a04180aa685b7401b0a6e70d8838bd088186e15a9b1ee6810832dd3270e435d27bd8b071f90b1f44a4e64d04b0811a36870e45995413c0a02be4819c0e0a40a617604140a810602a91285a18561e95a0220e789765f686dc285d176842086c8af0390aede7f4f3830042c5de2d2de6812c2a26ffb3435304d584f02812ddacb92c02909b3136746c2a1dec0aa134343ec8874b661f80c3502a612d12a84dc8e9c324971df00e41302d314171426d58990fd7a3f04b2517bfe9f788e310413c0a037a70f44b00a43cc241740f0a879002a84d0d7e5219317537e030f51bc24b4b9193707b89a325c77a03904c04cd892360024c264577b5f012cd2beffba5651ce9984f028185170f12c0291b17ca594802a144d0aa13424970af7410c8380ce7a29612d12684dc19224e09719bd0e413004618fcbefc428990c7cd7804b0409bfe481883344e13c0a062484204b00a45b7fc0f4ff0a829bc2a84d0915d9186113ffe037241be04b47921373bc16d725c4a6c3904c0a17a70e98cdf82640881e2812c9c66ffaa3f7134b184f028186551d92c0290d890f663902a1ad40aa134348f03b17847af80dc7c6dc12d05f04dcc77b6809712f90e413003f14648de07f099096bc0384b24f7bfe16c2482abe13c0a03a2b0704b00a424933946b70a813b02a84d0d0bb121c6c2dce0344083b84b4d8f93728881e025c65bc3904c0c704f7f5c0e3e264079235012c0d46ffb9c8da9e7404f02809cbc0e12c02904cc9644acc2a18db0aa13426e81b04e9e32380d6e76d892d1ac04dcd7207009707990e413028db43c7846b60991003d09ae0af960a702281100b768f04fcb740ac5ffcd48120093e156b4814c12eacdd0f823dd2c04a025bf1fa16054045aae63a60830238118087d81df580fe3ee07b6a781ae974b08053744c08a04402de16013e84a02b2c429440480249a4fc280537c7e3335b902f047012809762a5118152ea008a0412c6008e046021d8896ac03fda701ee96406ba3f480e517a4f02281100b60c704fb7a40ac0c33f1012009340f6e4814e77952fd7e521931604a025b765bc2054b91d7153269a302381180875cd4cd80fc1a607ba9201aef8ec84d07b94808a04402ddefc13e0e702b747c184048024980ead6053071837e3e6b9ae8b8128096e464b9815135f8407e5be0c08e046021d8092f603fd9f01edfb606b66da7af4af5b702281100b75ea04fe1440ac61f9970120093e0331d814d6020e0925c2bdd0404a0258307bf605407235636e60c50238118086707a1b80fefbe07b9c581ad9d7514d76627808a04402da45c13f89202b4dbd0c4048024d3feba8053b3ff82c1c364652f8128097d2706001534560e50625b5c08e046021b80285e03fa6301ee54606bd19b661fffc2f02281100b608104fe1940ad45cbe9812009208d8f1814f0db1acd23f85d45604a025b3bdb70054ec6f6571deda002381180860a5a2a80fe47e07b98081ac24f4aad7a6e3808a04402db33c13e08802b77fe7ee048024986c118053554e996fc6e2ef0b0128097b6f4dd8153a6fd2f63a5ea008e046021df6d54203fa4901ed56206b7bf81df45ea7702281100b77cf04fa72c0ad82803681200932b3919814e8ea0737b3a78d3a604a025db9c0de0546b04e435c96ef02381180872aba3680fc0fe07b6e081ac0c72c1929817c08a04402daa4413f60a02b6a3b8ba0480248132bf4053e2af15b47f0ea0278128097c5e5098152341a5dd66603408e046021f40f9f603fbf781ed85806b25604b346fbfec8bc38274613c0a054fc3084b00a42433bbf9270a8470c2a84d00c63d2dc4cefce036cb83284b45019373baf50825c43603904c09e7f3fde0100b26430c025a2899114ba451ba7909eb37852214176285258221eda0f054793a1551508a9794a2f1176b065dd22b1df36af37dc2f9ceeaf360a41f5c268725fdc1f90feee7458a2011ae04b2bc03609eae5d46c813c0a03aa9d6d2810a40a606d9cac0a82eb82a8370aa28df1c1191d7a0c126911a9fc8685d36bce143ee0af03903745e1c5a8719cb45dd2cc141165a0e56059514892c07108b4bc19abf2284032c67c20f2f1a1d218a0c710682ac4160a942eb797bc70a5103828513a54904fa039aa2205494258412e72c90b985eb2d else 0x5b284b2148268098526427013c0a005130649b80a405304d9df40a809d02a827839758642b8160ba30593bf82800b863dc2f1d7c54d05f0391af7a54e9605094915593f928ce12c9304dec26078f09c04f0280144bfa36ec29014c8f428a02a1a440aa61bb5af1e00ae0581b14164a2fa8e02e07720bc2582e2017c0e44261b36260b8442726049684e004b1c075bf09808e027013c0a00510f5edf30a405327f8a5c0a848a02a967c536575c2b816012205926d8dd30b854102f1a2453205f0391aefa8b8921bf624c128533789012cb00e9dc261ca309c04f0280144573a5c029014c3a988a02a11f00aa6a5760fc500ae05823b61646a458442e1da10bc207709617c0e468304617c4ed4ecf60b11219f204b04087c6098083027013c0a00510420de20a40532a689880a86bfc2a93bf10c37282b8160d280592d298790b875c02f1881b8c05f039128890051f7c7ed38a93888164612cb10f0e026140409c04f0280144686288029014c0f678602a1adf0aa75a18a78000ae05838801645899d8c2e1c740bc6e543e817c0e460203f14b9dba07f0400e6da1f84b2551c280985fe027013c0a00510f44db20a405303a89d00a840d02a9476c6c48c02b8160e1805903b981f0b846dc2f01e06d505f0391a2c969c9b1a61a486e107927b812c0d406b026132509c04f0280144af8f84029014ceb038d42a1a140aa1a336f01b00ae058036816456386e02e1a6f0bc070038817c0e449e25cd80471eb461498fa0e7e04b1b06aef09866dc27013c0a00510309e270a40533c3ee250a85fc02a81880c673d02b81600c805903292ef0b806602f13a087185f0391a3464c4952011a405a4869141012cac0605826013409c04f0280144bf2284029014c33475302a1a3c0aa75620181580ae05838dc164d469f642e01740bc383603817c0e44942585a380c05fb185eb2d14404b2621314b990a32d3e13c0a00a406890730a43d8c4d83480a80a802a9d52152555def6f53b956f9c5602808496fbe0bf08a2bdc19c3905ca7d93dcc508faa7df0b1051012c9844c3210628c7ad04f02802903be3da829058a7b11e202a02a00aa7548548f7aaab5cadea5be71581e70671bef845c17a0cc3400e4569dee42607d5d6be0f62c4) 546 ((i-618)%40)
def cyX6 (i : ℕ) : Spin :=
  match i with
  | 0 => turn decX6 15 0 5 99 0xedc0120a0001a51ffe244000002882a15001c37d3fc40012f005596406600019fbf80086c75e2000072000845fff0a20000a3c0120040118a7cfe204 26 (-8) (-1) 5
  | 1 => turn decX6 15 0 5 99 0x5640120a4001a0dbfe244000002885368001c0b09fc40158300507240660001e3ff80086de29a000006c008a3d7f0a20001274012004031e636fe204 26 (-8) (-1) 5
  | 2 => turn decX6 15 0 10 99 0x601960048520001012ff00100605540000a80019beefe1410a1804401200004e1d06fc1080000088024260045a4b7f890401800a0aa80000a6dd4bf042000001447d00981ec3f5fe2420ff803400038c0030a6bfc2804d301280242a800069f3f80100000250048580094a94ff122000084400909e00ee591fe200 (-117902) (-14) 9 3
  | 3 => turn decX6 15 0 10 99 0x6018e0048550000cdfff00100603040001c60018478fe141127804401200003c09d4fc10800000880244300506077f890401800a248800008c54cbf0420000014475009827e504fe24217780340001500033957fc28050f0128024290000838bf801000002500484f018f31cff12200005340090b00129481fe200 (-117902) (-14) 9 3
  | 4 => turn decX6 15 0 5 99 0x1a3fd0a0001a534fe244000002882a013ab5b8f9fc40000c0050986d300001d97f80086c6021000072000846a7f0a200012441c500401189fefe204 26 (-8) (-1) 5
  | 5 => turn decX6 15 0 5 99 0x1b6490a4001a0f0fe244000002acd201301f8c2ffc40000c005072498000021dbf80086de0210001cc0008a47ff0a200003c413900400da5b8fe204 26 (-8) (-1) 5
  | 6 => turn decX6 15 0 10 99 0x2ce00a000052195f00bff0a1a0ec00012d0098012d957e1c0115802980a0130002c29fc00000c0054624a98000483ff80086ce13e0000700008603ff0a1107c5bc0000040121f51fe10220d85580000087c6afdffc282af3147004800000629d5f821000093600900201cd292ff1210dfdc140000a80011bf1fe102 50002 1 10 (-4)
  | 7 => turn decX6 15 0 10 99 0x13fe00a00000cc090f837f0a1a0cc00013d009801272f7e1c06a58028292013000439ffc00000c0050545e70000772bf80086be12e0001d000082d0ff0a12f4c3bc00000400da062fe1028cd80b40000080463867fc28214314900480000063ae5f82100004ba009002008b4b4ff12143dc2ac00000d80117adfe102 50002 1 10 (-4)
  | 8 => turn decX6 15 0 10 99 0x116a0802008b4957f1213a7c2ac00000780117ecfe1020db80280009240243e8bfc28602000004f55780049b19f870215600a0a4803c0010bdff00000400141512900001d76fe00200804b80003280020c15fc28512f0cb000001003a808ff840978e031000002009adfa7f0a0850c02282d0000018e7a7e084 50002 11 (-2) (-2)
  | 9 => turn decX6 15 0 10 99 0x2ce00a000052006902b7f0a1808000012d1440012d2c7e1c0139802a2ba00f0002b81fc0000100052fb4a5800046eff800802013e0001dd00086387f0a1107ddfc0000040121f12fe10220d8558000008652af61fc282014008a0d400000628d9f82100000110a2802135b2737f1210dfe23c0000078011c30fe102 50002 1 10 (-4)
  | 10 => turn decX6 15 0 10 99 0x40a004872006e46dff12085fc01402a00001168c97e0800a1802801c4dc0001cbdfc0043df008800027800497cff850c01600001709b0092f703f0c1002c39400020400d6aeefe14301400002fa00802395f4fc38000c26f050401000090f3f801000013e1ee804c00c641ff12080b04dc009000012d3c37e084 (-81998) (-5) 2 2
  | 11 => turn decX6 15 0 10 99 0x44a0048530090fa07f120878c01413d000016e6a77e0800a3802801c2f80001edffc0043e30088000518004a057f850c0160000e4928008443dbf0c1002c29c0002240129489fe14309f80003c200802c9a38fc38000c17d05140100009537f801000028e1f0804c00c530ff120872c9440090000102a287e084 (-81998) (-5) 2 2
  | 12 => turn decX6 15 0 10 99 0xd00487202284c1ff120804001420d00001169327e0800a180285f200f0001c93fc0040200f1000027800496d3f850c01600026680ac092f1c3f0c1002c394000007845ab18fe1431078000024008023971afc3802fb0068504010000909ff801000013e011078000c60d7f120933c052009000012d3997e084 (-81998) (-5) 2 2
  | 13 => turn decX6 15 0 10 99 0xd0048530090ff47f120804001413d000016e7107e0800a380288c200f0001eb5fc0040201d300005180049f5bf850c0160000e480ac0843e9bf0c1002c29c00000781294b3fe14309f800002400802c9b5efc380463006851401000094e3f801000028e0110e9000c4fc7f120872c05200900001029fe7e084 (-81998) (-5) 2 2
  | _ => blank
def bkX6 : Book := ⟨getRow decX6 wrX6 15,rfX6,cyX6⟩
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 4000 in
theorem tableX6 : Checked trX6 bkX6 1994 := by
  have h0 := emptyBook trX6 bkX6
  have h1 : Checked trX6 bkX6 84 := extend (len:=84) h0 (by decide +kernel) rfl
  have h2 : Checked trX6 bkX6 168 := extend (len:=84) h1 (by decide +kernel) rfl
  have h3 : Checked trX6 bkX6 252 := extend (len:=84) h2 (by decide +kernel) rfl
  have h4 : Checked trX6 bkX6 336 := extend (len:=84) h3 (by decide +kernel) rfl
  have h5 : Checked trX6 bkX6 420 := extend (len:=84) h4 (by decide +kernel) rfl
  have h6 : Checked trX6 bkX6 504 := extend (len:=84) h5 (by decide +kernel) rfl
  have h7 : Checked trX6 bkX6 588 := extend (len:=84) h6 (by decide +kernel) rfl
  have h8 : Checked trX6 bkX6 672 := extend (len:=84) h7 (by decide +kernel) rfl
  have h9 : Checked trX6 bkX6 756 := extend (len:=84) h8 (by decide +kernel) rfl
  have h10 : Checked trX6 bkX6 840 := extend (len:=84) h9 (by decide +kernel) rfl
  have h11 : Checked trX6 bkX6 924 := extend (len:=84) h10 (by decide +kernel) rfl
  have h12 : Checked trX6 bkX6 1008 := extend (len:=84) h11 (by decide +kernel) rfl
  have h13 : Checked trX6 bkX6 1092 := extend (len:=84) h12 (by decide +kernel) rfl
  have h14 : Checked trX6 bkX6 1176 := extend (len:=84) h13 (by decide +kernel) rfl
  have h15 : Checked trX6 bkX6 1260 := extend (len:=84) h14 (by decide +kernel) rfl
  have h16 : Checked trX6 bkX6 1344 := extend (len:=84) h15 (by decide +kernel) rfl
  have h17 : Checked trX6 bkX6 1428 := extend (len:=84) h16 (by decide +kernel) rfl
  have h18 : Checked trX6 bkX6 1512 := extend (len:=84) h17 (by decide +kernel) rfl
  have h19 : Checked trX6 bkX6 1596 := extend (len:=84) h18 (by decide +kernel) rfl
  have h20 : Checked trX6 bkX6 1680 := extend (len:=84) h19 (by decide +kernel) rfl
  have h21 : Checked trX6 bkX6 1764 := extend (len:=84) h20 (by decide +kernel) rfl
  have h22 : Checked trX6 bkX6 1848 := extend (len:=84) h21 (by decide +kernel) rfl
  have h23 : Checked trX6 bkX6 1932 := extend (len:=84) h22 (by decide +kernel) rfl
  have h24 : Checked trX6 bkX6 1994 := extend (len:=62) h23 (by decide +kernel) rfl
  exact h24
theorem closeX6 {S : Set Vec} (ctx : Context trX6 S) (x : Vec) (hx : trX6.t.b.alive S x) : False :=
  book_ok (n:=1993) ctx tableX6 (by decide +kernel) x hx

/- 1 1 -3 -23 41 -/
def trX7 : Trial := ⟨at11,grp11,2117,14⟩
def decX7 (u : ℕ) := addDigit 0 (u/1%13) (addDigit 1 (u/13%5) (addDigit 3 (u/65%25) (addDigit 5 (u/1625%43) (addDigit 5 (u/69875%43) (0)))))
def wrX7 (i : ℕ) := read (if i<521 then 0x30a8840c7ee33fe201577f07834073a23c2d6001730ee95807e67c0c0598a6a0dff9a913cdc000d0263d4ed2d8001183aa760200300004e9eae90000f51d7380002e465ebbdc0170c4c0cdf8aca563bd00137cd64cbf8a076a8bc40126be34c9f8ab65f9bb801b60b98c7f89024a1bac017c0614c5f8a022deba001b35e0cc3f89004e4b94010d09f8c1f8a00321b880170317cbff8a7ee10b6cc16fcbeedd8061645e2f7e25282c6da8055a9ed2efe26c9882d7806157ac2e7e23ce39ed480559d3b2dfe26bcd62d18065d7232d7e26760f6ce8064c6302cfe2787024e84d8003b639936000ac80001c06cd50000301b14de3d84110da5f8a103ab11659840e46ba70c10195ddddb04058c55d4c100fd85c8a84039085b0c100652e334040bdd36fdc102ab227400408b0b6a9c1012e460d704045388d9c10095edb3704018c9abc010049c0b1f8800ab7a49010426faaa8040ea012bfe203a286a78040e3a82b7e20271d68df0409dd5a0d01022b2aa1804064b42afe2043ade9e804058022a7e201f2e29b8840384529fe200b0869880401ee1297e201c01a958040188828fe2030a2e500041097da440103d9c8a1f8802dc15e8c103a7028c8840bd5127fe200f9a68988409d94277e2035b0589304090e25dc21022a258f30406473a0801012c3c9bf88047259fc0100e01099f880f8e194c01007a827a804011ee25fe2001eae3080410f959d8010424f095f88074d99cc0103d8c493f8802f068ce01024285a7b04083ef9b40101dcf491f88106d886901012b3a13f04024b899c210388888ff8808ea5747c10355c1f4c040bc0c9840102a4048df880ec7070bc1018cb9eec040437173bc100dafe59884010a922fe202b98a4b30410e5095421041fdc89f88016cd94801018bb487f88110bf93c0101262485f8804bf860fc100d9fa4a88401d1a20fe2018be5ab7041077591801039ee081f880e79d8650103857e418040d4ad1ffe201a2a5c068409b8c6d1c1023b6a20c0408881839c101d5da3888402fa31f7e202d4f635884022f11efe2007396328040163f1e7e203061e2f80400fe61dfe20025c9d19840f4297f4a10351b1958040a7fd6e901026d2dce984055786766100f05171c0402f62760c100715e208040e0dd1d7e20274e216a840d42b87001029ef073f880efbd86401021ffc71f880445a8580100bc846ff880f61684c210089bc6df8801ba0665c10419c5c53040f36683421039ad06bf8808ad68282103816c69f880912f81c21034ea467f88077cb68901026a22028040877d197e2010129ff88403b5118fe200e145fc80402e9f187e203c819c230401b947e021042f185ff8809fa8746c1034a95f380408cd2177e202b6e5724040802075ec101cdb9ed8040606316fe20433c17448402d9b7a401006a4059f8806e3f790810371fdddf840a9b778c2101a8f457f880ea2778021018f9055f880718c7740100c47053f880f74176801002c1851f88012bd75c01033e304ff880258775021028c744df880f5d5744010240484bf880b12d738010226e449f880454472c0101f41c47f880584f7202101dab845f8810f397140100f63443f88103b270801005ddc41f880c4386fc010389583ff8809de16f0010323c83df8805e676e421028b703bf880f30a6d8010225e039f88045036cc0101d9b437f88109ca6c001018d8835f88110236b401015ac033f8807e246a80100f53031f881037169c0100dbcc2ff880fd1869001005cd82df880c3f7684210287602bf880f490672e101bc419c804068b70a7e20352e595304055ac6600100f12027f88101286542100be5825f880b516648010364c823f880b70463c0103320021f88025056300103189c1ff8805e26624010280441df880843c618010234181bf880b0ab60c01021ab419f88044c26000101e7ec17f88057cd5f42101825c15f8806c785e801011ccc13f8804b1b5dc01001ee411f88011fa5d0010315900ff8805ad95c42102310c0df880d9655b80101e4e00bf88054805ac0101cb7c09f881063c5a021017f5007f8806d7c5940100cd9405f880f98a58801004ea003f880c06957c01001bd801f8800ead390c5042a04e13140be553a2c5027a602b91408b6609e45021434d9b1404c1336cc500cabce731401fa4396c5004bc87ba14109ff1ca8503dbd0742140ea42468c5038fa42b8140913d0800502122d24b1407800060050193382c01403eb81f48500e2188021401f220af45043fc02e1140f68c08245035b3c1fd140bd6b31ec502aa1cbd31404b500f8850113dc3ca140253a11c850048bc58b1410fd63aec5038d9c4fb140d6b5132c50210c04b314031ab138c50093e4f3314018474288503a5fcb98240d6740a00502f3a517a140aa05452850190c8aa824057802bc090111d50ba1403e1c44c8500df0c1fc1401e3829e090046b4280141081127cc503d4b42d4140e854082050270a09db1408f9d2e8c5022510a3b14082eb2bec501d8e42e014049a309d0500c0fca5314023b42d6c500756ccab140f4ec061c503a04c9e2140e1e10b285035420a42140bbcb2ea8502a300a5a1403cd7330c500c0942e2140234c2c085005b042bf140104125a85043738206140f4432248502ed248f21408228242850156e48aa1403c5509f850071c4a9a24107340ae85039d40203140e0f709ec50239c818214088193868502079c2db140750e29a890188a8da214048c6270890109b42d2140359407e85008a2424a14106f306885039cd81d2140bac72e289026c28a9a2408e5829a890187a4b42240488507a8500ef4c203140355309c8500565833a1400f640b08504328c31b240a73a054c901d1c815a24061671a6850152d466a14041aa1b28500d3e020214021c60d2c90054ec2cc1410546060c503f840164240e5b00a105037cc02da140d7fa0b4c5032d20202140c4ef0b70502e4681fb1409ed90d7090266102fc24086790aec501e30c2731406c110b0850196e018c14046d8081050101fc2f424033f40d5090083a42e414014100b1050036dc27a1400681135c5040a544ef140e2d812fc5033f34206140c95a141c5028d782c614090390a1c5020e1c20f1407d2e09f8501db545971407096171c5015cc82de1404a660b9c501103418e1403db416bc500ddd42cf140179e075c50409501ef140e2970a0c503709024f140a9760b8c50272a82cb140703b069c501a7f01fe14063890cfc5010f982d6140371a0af8500c3041861400aab0f3c5036ff439f140cf4b0630502a46c27c1409c690b905020c142c41407cac111c501c05028414069a1117c50127f847714043a50f9c500c2683b71400a840d7c904043c356240e1520b785036b7c2e7140ce2d0638502a05c2f62409b7f0bfc9023b3416724088740c98901ef0832f24075690b18501891028714048e00b3c5010a1c20f14035d5057890058c817624009800634503fcb827d140df710b34502994009534099b802ecd0201501183406d490b745019b5820d14053cb0b94500e99c285140340e01c4d00b73c117340146b0b985041170287140fe6b0b1c5034650129340cbbd09fc502e0c0000140b1bd0000502ad90119340a5a703fcd027d380001409200028cd01fe440402406c6c01d0d0198b41243405322000050130b404b24046560208900fff413434039be00d4900b3c8000140261700789007f6001f2400ccd014850017fc08214004ba01ec50011e403a1400438012c50005b403314000aa01785000fa808e14002e60000500061c046140011f000050003100001400042000050000380000000000 else 0x377e2000000e1f9800001397ee0000a12acd8006404a23601e20927fd8005be497f60014f123fd8004fb48196000fdd1e45803d1847056005c091bfd80033446536000bcd16e580bb08450560057f9120d800fa5443960008c10e0d800ee2433360004b10a658053b14211600e934e3fb80001b41bd60011b1049d80836040996015bc50055804a3f3fcf60010acfcad808fd13ea76000c9cf84d8001603dc56000274f50d80d86f3ca960217ab24084091e636fe203652f21006cdddc367e2816fff1e085efb2c35fe2741c1b1b006190cd357e26c198f07e340f776c47a13865bf0093410e91c36217be9a70b8040f262c4221385a90d3f89475c8c3601acd724d1f89d084b) 42 (i%521)
def rfX7 (i : ℕ) :=
  if i<111 then read 0xd56f55ad57f564d59b55dd57b567d59755cd567558006c203007dbbc01582d5010c28600971a801e60c0392813ac22c0249f98071c5b811e111401c5a64018006c2db007c18ca13c275c07820e00942bc97842b8006c272007c2848abc2e1c28c20700942d4c1e0200006c2ea007c03c8f3cb45c0ecaef00940887b04048006c04a007c18cb39c089c00c03f00942bcad442b8050a2ca04680240a1d81d0b5b08f01d401c0804018060ced20b28024017c83901f8b860b3401c00e40180b4ca6a0828024a9b816d8a18a7e09f401c63640180448a6a05280240b9c16d07f8a7e01b401c09e4018380813aa96802429d807129b811e639401c05a4018392813a502802429d807129b811e111401c05a4018380813aa6c80242cd8071271811e5fd401c0544018392813a50280242cd8071271811e111401c05440180b4e6420828024045972d04fa81e09f401c01a4018006c062007c2848abc10d5f2c14700942d4a804200006c272007d734899c2e15f2c2070096908a9865d0006c062007c2840b7810d0a0c14700942d407e4200006c272007d6d40b782e10a0c20700968c007e65d0006c2f3007c0442d5cae50becb4f009404c2b84080006c2f3007c044b1bcae5706cb4f009404c8044080038808304080242cd804d2718046027401c054401801481fa00dc02404b828103182df023401c02a40180148d2200dc02404b85390319276023401c02a4018014818200dc02404b82c903182ce023401c02a40180148d5200dc02404b85e103191ce023401c02a4018006c032007c2cc0f98059199808700942c836841800148b1200dc02404b83590318a96023401c02a40180148a6a00dc02404b816d0318a7e023401c02a401804a827b034802401581fd010c2e602f401c01e4018006c07a007c0bc341c04115d805700940d047a4128006c07a007c0bc2bdc0410bb805700940d02d0412804a8803034802401584b5010cb0702f401c01e401804a87d3034802401584e5010ca4702f401c01e401804a918a03480240158485010cd1e02f401c01e401853c82d240c8024023c20900d827f255401c014401852a827b4068024023c1fd00d82e621f401c0144018060c0f20b28024023c0a100d80ee0b3401c0144018006c03b007c32c081807d0b8c05e0094aa809c4b90044890b05280242d383412b9915601b401c0bc4018006c03b007c18c2edc07d1f0c05e00942bc16242b8006c49a007c0b4017d21d01f8c9f009413000e40c800cc18201680242c782c92a182ce021401c0d2401800cc0c201680240b780ad0a0c136021401c07e4018006c5a2007c0b4017d1a501f8cb7009413000e40c800e81fa01fc02403f828103782df017401c024401800e82c301fc02403f818503782c7017401c0244018006c092007c05c50fc0dd268c0ff009407c3fc4038006c092007c05c509c0dd262c0ff009407c3de403800e8a6a01fc02403f816d0378a7e017401c024401800e8f6201fc02403f8851037946e017401c024401801ec0da010802453180954158106015401c218401801ec0da01080242d380952b98106015401c0bc401801ec0da0108024455c0950d0c106015401c242401801ec0da0108024083c09509d8106015401c0b64018006c15b007c09c011cb2d01389cf009410002040e0006c04a007c0a43e9c089247803f00940e852240f8006c04a007c0a408180890b8c03f00940e809c40f8006c04a007c0a42e7c0890c7803f00940e82a640f80b693e209dc02405183a10438e86083401c0184018006c04a007c0a40758089229803f00940e844c40f82a8936a2e68024083c38909d8df60c9401c0b64018006c272007c03c3bfc2e11db820700940882b2404829c90fa29e802404582a504f933605d401c01a40184d6818238e802404582c904f82ce107401c01a40180b08b12061c024045835904f8a960b1401c01a4018012c1fa022802457382812fb82df00f401c1c44018012cb12022802456183592f58a9600f401c1ac4018006c032007c824083c05909d80870094a300b64f20006c032007c7942cfc05905580870094a002704ec0006c062007c2340b3c10d0b2c14700952e806050880208c02013c024083c62909d9576011401c0b64018006c062007c18c3adc10d100c14700942bc4e642b8006c062007c21c3a7c10d11ec14700952d01a650d0006c062007c1a40a1c10d0b5814700948ec08050b80208182013c0242c782c92a182ce011401c0d24018006c062007c1bc0b9c10d07f8147009530009e5118006c062007c2c42a5c10d0d6c14700941842c442c0006c04a007c0a42d5c0890bec03f00940e82b840f8006c04a007c284069808923b803f00942d442e42002a8810a2e68024083c06509d814e0c9401c0b64018006c04a007c0a4413c08924d803f00940e851040f8006c04a007c0a40938089259803f00940e845e40f8006c04a007c0a43fbc089235803f00940e854040f8006c04a007c0a43efc08922f803f00940e851c40f8006c04a007c0a40b9c08907f803f00940e809e40f8006c04a007c2e42abc0890cac03f00941fc2e24278006c04a007c2c42a5c0890d6c03f00941842c442c00508dca0468024083c42509d939601d401c0b64018006c1eb007c0742bdc8990bb90a700941182d04140006c293007c0740b9d30d07f9167009411809e41400508e1204680242bb83c52d186cf01d401c0ba4018006c07a007c27c335c04116f8057009420849242d0006c07a007c0bc0b3c0410b2c05700940d00604128006c07a007c284353c041145805700942d44804200006c07a007c0bc2eb8041163805700940d01ee4128006c07a007c18c365c041151805700942bc48c42b8006c07a007c0bc35fc041157805700940d04744128006c07a007c0bc0a1c0410b5805700940d008041280b08b12061c0240218359016ca960b1401c00c4018006c07a007c0bc0b780410a0c05700940d007e4128006c07a007c0bc2cfc041055805700940d02704128006c7fa007c04456fcafd190c4bf009404c3064080044820305280242e582d52a7828601b401c0c64018006c31a007c0440a1ca9d0b58b97009404c0804080006c16a007c044569ca6d1baca77009404c31e40800b08b12061c02419dc3593678a960b1401c0f64018006c73a007c0442abca550cac4d7009404c2e24080006c79a007c0442a5ca0d0d6cf0f009404c2c44080006c722007c0442cfc9dd0558507009404c2704080 168 i else
  if i<113 then read 0xd523540cde0018045c027bf098d7 56 (i-111) else
  if i<115 then read 0xd4a0138d3e3079d3834c8048010803c34b0b340038d1a3450b2e0050cfc008001e00d8cf00048030003002632d802c3308c03b368c01b360cc000a8caa0038cb4009001a0050cb0008001e32b80180048ca80030 336 (i-113) else
  read 0xb1c15d82e20278c9302d8b162c402d00e902ca0b100b01e410b402b80000ae05d54270c96159055e0a98d440a8029a2c280802c1007e1d563862bf8af815480600da054c2bc854609c0b1c15d82e20278c9302d8b162c402d00e902ca0b100b01e410b402b8be20ae05d54270c96159055e0a980000a8029a2c280802c1007e1d563862bf8af815480600da054c2bc854609c045e1b012e202789dac2d853422192d011482ca0b100b02bb00b402b8ae60ae042802705282b805220a986b44a8029a145808010b807e2b68ad414408e751300602b388db6b20ac209c07d3a9402e20278a4a02d8a3e19862d01c5c2ca0b100b028e00b402b825a0ae0a2c0270a20286875f0a982240a8029a285008008a807e283823c0908a021cec06012a89f612909f009c09e427782e202789d202d849e08002d02a8e2ca0b100b012480b402b86184ae01d002709c607b89c00a989ba0a8029a255608018c107e26b8a325831a7f87d006026a046807289ea89c0c5a11702e2027866482d845026882d026582ca0b100b026400b402b898a0ae044a02707161f3a4380a9873a0a8029a25f8080000007e10b0978349897210980601d7841a348096c09c0c5a11702e2027866482d845026882d026582ca0b100b026400b402b898a0ae044a02707161f3a4380a9873a0a8029a25f8080318007e10b0978000097210980601d7841a348096c09c0c5a11702e2027866482d845026882d026582ca0b100b026400b402b898a0ae044a02707161f3a4380a9873a0a8029a25f80802f5807e10b09782f2897210980601d7841a000096c09c03d224902e202783cc02d891e24482d024302ca0b100b01dd80b402b81620ae090002708fa23d058c8a988ee0a8029a04f80801f9507e04e01320ed012c23a006023703ae23408c409c00001d252e202788b802d83a20e702d030aa2ca0b100b034380b402b88ac0ae08a602703960e407b9ca983840a8029a0df8080228007e1fde684a26836c22500600d9888e3420d0209c0bbe1d252e202788b802d83a20e702d030aa2ca0b100b000000b402b88ac0ae08a602703960e407b9ca983840a8029a0df8080228007e1fde684a26836c22500600d9888e3420d0209c0c8a1d252e202788b802d83a20e702d030aa2ca0b100b02ec80b402b88ac0ae08a602703960e407b9ca983840a8029a0df8080228007e1fde684a26836c22500600d9888e0000d0209c0ba61d252e202788b802d83a20e702d030aa2ca0b100b031f80b402b88ac0ae08a602703960e407b9ca983840a8029a0df8080228007e1fde684a26836c22500600d9888e2e6800009c031e21182e2027884002d883a32482d020882ca0b100b000000b402b83180ae0816027011c20400f80a983120a8029a0c30080174107e03c8750a01078d5fe00600bd07ec0bb8cf609c031e21182e2027884002d883a32482d020882ca0b100b031500b402b83180ae0816027011c20400f80a983120a8029a0c30080174107e03c8750a01078d5fe00600bd07ec0bb800009c07e60ba02e20278c4e02d82dc0b582d01f682ca0b100b00af80b402b80000ae07e042707d40ab07c80a987c20a8029a1ef008033a807e0a5028e33907771ec006016267aa09f027609c07e60ba02e20278c4e02d82dc0b582d01f682ca0b100b00af80b402b8b8e0ae07e042707d40ab07c80a987c20a8029a1ef0080000007e0a5028e33907771ec006016267aa09f027609c07e60ba02e20278c4e02d82dc0b582d01f682ca0b100b00af80b402b8b820ae07e042707d40ab07c80a987c20a8029a1ef0080312007e0a5028e00007771ec006016267aa09f027609c00d4034820a02780bc02d80c81de41fe031876200000b002e80b402b81f81d581f2027074a1cf8cd21cc872607b05888780080333007e33187e15c681d4073806001680561c3805407200d4034820a02780bc02d80c81de41fe031876231c80b002e80b402b81f81d581f2027074a1cf80001cc872607b05888780080333007e33187e15c681d4073806001680561c3805407200d4034820a02780bc02d80c81de41fe03187622df00b002e80b402b81f81d581f2027074a1cf8b701cc872607b05888780080000007e33187e15c681d4073806001680561c3805407200d4034820a02780bc02d80c81de41fe03187622d900b002e80b402b81f81d581f2027074a1cf8b581cc872607b05888780080304207e00007e15c681d4073806001680561c3805407200d4034800002780bc02d80c81c0878e43181bc1bd80b002e80b402b81b632541b00270cba1b781aa06906d206781981b180801ae807e06485d35ab86a21d4e06001680561a5805406000d40348c3c02780bc02d80c81c0878e43181bc1bd80b002e80b402b81b632541b002700001b781aa06906d206781981b180801ae807e06485d35ab86a21d4e06001680561a5805406000d4034817a02780bc02d80c829f616e031816830c00b002e80b402b81621a28a33427060d58650002a8663159f867804f808019b007e04e0132199812c19680600168056255205427ae0d4034811a02780bc02d80c8045064e031864218d80b002e80b402b810e18a8685827061e18487bbf0aec241d1d0f617e808003c007e17b800003a80e41fd60600168056036005417880d403480cc02780bc02d80c80000ca203180c017580b002e80b402b87cf998ac0602705ca327009616f85b2024076016980801cf007e01e00721c6059a01980600168056163805416080d403480cc02780bc02d80c8304800003180c017580b002e80b402b87cf998ac0602705ca327009616f85b2024076016980801cf007e01e00721c6059a01980600168056163805416080d403480cc02780bc02d80c82d30b4003180c017580b002e80b402b87cf998ac0602705ca000009616f85b2024076016980801cf007e01e00721c6059a0198060016805616380541608ab653f909e4b890b653e1aa46ac14f24b412ca42c12c442d14ec5d100ae6a612b8400009c4669a9270602a64a692a06a31a80420168941f91a65fcb1b269d17b88181a5c69a12705339ab653f909e4b890b653e1aa46ac14f24b412ca42c12c442d14ec5d100ae6a612b86fe509c4669a9240002a64a692a06a31a80420168941f91a65fcb1b269d17b88181a5c69a127053390b25e4d8e7c8a500009350a05ded0b548ed211434d05b431d6b4de6524742e121d42f922342bdbfa1e7d082435906141610bb490526b62189da02750ca41fd2595b038dbde1d0555dbd0b25e4d8e7c8a5beb09350a05ded0b548ed211434d05b431d6b4de6524742e121d42f922342bd0001e7d082435906141610bb490526b62189da02750ca41fd2595b038dbde1d0555dbd96025682e2027888342d840e276f2d010082ca0b100b023890b402b86c54ae006802700ce0248b244a980740a8029a253808001e807e25080000fc09361ae50600f9093023593d809c02ea18752e202782c002d861162202d021f02ca0b100b029ea0b402b88760ae06354270a9ea1a8b2a4a982900a8029a27be0800a5807e28dd0000cd8330217806021482780ca895889c0 588 (i-115)
def cyX7 (i : ℕ) : Spin :=
  match i with
  | 0 => turn decX7 22 5 8 629 0x962657109e43310b663902d25011410676595042c16c482d1885cb190ae5ae29384b9109c4a712a240003f240000904b31944420107841f92a841c90664ae93e641812724f698d824c901b14d2408b0e25d0550413c53e416c43f05a44450c20cf750f0058057c05a015c16306644300138172054414e067000010d80000598040146c83f0528147055015d0c6883010a84acc4e413b065800e6f689ea02ce000239f075e51e41382df0000286069cf762c98a7e2e79ad39658fa6081d01e2d581ef063e57e93b827f2a582c72758af60cfcfd688627680838aae0b9824f6c0e36f9358b3e953810557a220c546163867205c85a6041855253ec666172865a436816215d813e03185da44594668408c1ab0cb0aa550cc62c3c800013d8142430816e149853243f8586000016614e84e64aa459a4f5c017cf1e30f95c25880cc02788e442d84040b489d9d0409501b110b022150b402b82c624e06b842702e40a8829c0fc800002400000b30080251007e01e00720aa02ba01980600f983da09c8932236101991d13c91742c3904f354185b34f996930fcb085114cf72160c3c216895f258c85730c099925c884e2538951200019c20004362598d1b410094a20fc954251cb1a4574c2a20c093932b299624ec80f30e920a40000b341d58e7104d94740000b741a50a14f7529f4b256b48b9d3e96595407420507b4b5595f418d09f64ed0b14a95275433d2bd621b3f5420d9da42e52ab5b0209364d58db254d2cf410b7ba630e58f151c17399cc107969d4fa154c5cb199c65b058d0db04fc577176e0c7519f117306e10342acc33b18f54200010f313df0c3050e52785bd0ff14ce000161e53b059f2a9939d3d6166c01ad420390 504640160642 1 (-4) (-2)
  | 1 => turn decX7 22 5 8 629 0x2e8587209e6a830b669f32d261f9610a2299ee42c187842d12be4b190ae61813324b9109c4a712a24000338400086c4b31a36820129441f92a84a396348ae98544181272656532c49d901b3552408cae12c4066013c472216c20205a44ece8204a80d88858110a85a015c163127035c2138172054414e07e400001200000598040128803f00f0039055015d00cc03007cc1ed04e449911b080e5f289ea02ce00029fc291e8cb60cc2df0000286630e5572c98a7e2e7a18e2ebe15e081e2062d58a5f063d863335827f2a582c72758af6aa30cee2c1e2360838aae0b9a1be87b8cbe279cb3e9ea010598a220c54616387e605c85a60418552472b27217291b284a816215d813e03192c64ee728a04088224ae87ce06880d6360a000499814235aa16e03b80fa2029108800016614e84e61ed859a4a88018921e30f61c4ba0aa08278a7c82d887e0b4888a18419eea1e00b00af80b402b82c60cc886002702e40a8829c0ce000021b00000b3008028d907e0a5028e0aa02ba18d1060215095989c82760cb0019b2513c94b132b884f219885b31c81692808a0833b2ca82160b624168c42e58c8572d7149c25c884e253895120001f920000482598ca2210083c20fc95420e483325749f320c093927b4c6c126480f20a920a40000b34a45a7fd832a3280000b758c20a1655529f4b258634b9d8574bad88142052974b55618818d09f4cd50b14a952756a8f2bd4b0533b420d88d42e52ab61ed86f49e532f67a92cf410c3ea630e58f151c1739f9c107969d1cb954c5cb49cd1b3858c12b84fc5774b1c0c74a2d3b8208c1031f3d2bb035e1a38000d83c99cd6b850e0ef85bc80b03ee000442053b059e7b7139d2a3166c01b9720390 504640160642 1 (-4) (-2)
  | 2 => turn decX7 22 0 7 209 0x59b40195754012059e02c8596043800000e030200c48cbd7f8700ae301282fab190026022401e00fcb5580500190002b370efc00a00d85b600f831942784ea000041c01285792f08570e83867e2c508089c20b5c024a8f81550000b3e0a1401c5e240188cf67bf14280d400d027e59e2ffe00e8000013822a0aa53524e022330bf8a1001b5a8c01f01d140f9f7443e00000250460e4105015b578fc406d2d803561781180af003a59d804e00000684e480a06739e7e183 (-156248) 1 (-38) 22
  | 3 => turn decX7 22 0 12 209 0x6c2ea007c03c8f3cb450000aef00940887b0404851d73bf1658000025393e5a6004c044803c01fc82a572003217852c2bff961401b09ec01f09f28f707f40000b9802508225c90b41e0b4dfc506b99003547f841803b803a08d804e00004e80a085b13d1427e1837b280538f280242d380352b9808e000001c0bc4018a023fbf0c1c8f65a5ba7402e004c578803c17b800003e003201c319e27f872801b000001f0a102dea034283993c0250b501f90800f3668fca0409d85a40395178013041200f04fe08e800000cad90bf3e1fe1498eecaeb000005c0098b5100782fe7b5407c0064038ad85fbf2410036019003ee5615ee02c85dc043804a000168320446c3a1f84102da992c2770810026a06401e000020d0b8001909c18c672fc48c085d20603385c8013000000f2e7c0a683f800c84f14f4d9fe305 (-241854046) (-1) (-17) 1
  | 4 => turn decX7 22 0 7 209 0x2851650234012050ec0e85ac00000ea00e040200c53d5d3f890003a032c07fb31002604c401e02dc05d9c10019000218f88fc00a00d84e400f850953b85c2000040e01285a91408400d81effe2840149fa300dc2c4009a3e10078000023418400642c080819bf12283f600d050402a35fe00e800001385ba0203fd203c4be33bf8a142bb014c2bf009212600d4000023818d0071b790061a199efc5072499d14e8500b801308da00f0d3e00000f800c807067a72fe184 (-156248) 29 8 32
  | _ => blank
def bkX7 : Book := ⟨getRow decX7 wrX7 22,rfX7,cyX7⟩
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 4000 in
theorem tableX7 : Checked trX7 bkX7 571 := by
  have h0 := emptyBook trX7 bkX7
  have h1 : Checked trX7 bkX7 84 := extend (len:=84) h0 (by decide +kernel) rfl
  have h2 : Checked trX7 bkX7 168 := extend (len:=84) h1 (by decide +kernel) rfl
  have h3 : Checked trX7 bkX7 252 := extend (len:=84) h2 (by decide +kernel) rfl
  have h4 : Checked trX7 bkX7 336 := extend (len:=84) h3 (by decide +kernel) rfl
  have h5 : Checked trX7 bkX7 420 := extend (len:=84) h4 (by decide +kernel) rfl
  have h6 : Checked trX7 bkX7 504 := extend (len:=84) h5 (by decide +kernel) rfl
  have h7 : Checked trX7 bkX7 571 := extend (len:=67) h6 (by decide +kernel) rfl
  exact h7
theorem closeX7 {S : Set Vec} (ctx : Context trX7 S) (x : Vec) (hx : trX7.t.b.alive S x) : False :=
  book_ok (n:=570) ctx tableX7 (by decide +kernel) x hx

/- 2 2 -5 -31 23 41 -/
def trX8 : Trial := ⟨at22,grp22,2437,12⟩
def decX8 (u : ℕ) := addDigit 0 (u/1%3) (addDigit 1 (u/3%7) (addDigit 3 (u/21%25) (addDigit 4 (u/525%33) (addDigit 5 (u/17325%43) (0)))))
def wrX8 (i : ℕ) := read (if i<561 then 0x1c0854677839f0a6e2c017d14e72a8ea429527a1d3852a62f0020a0599871a145f6900122816121c48502c6921d0a2a8446fe140b444dc62b2086074c5641963798aa65046f7154cbac0ce2a403b8ec85467483490a878d401b140b2dcdde2a11d206dc54242e35f8a738e843a14dc73002e281646919852ea723558a0566266b140b1b0da62968a19a9c502b4623f0a2a6a600f140b03c020281627006c502cf623b0a2a8c85f7168cff463c2bc7ba18ac563cda0598ac79d261f158f464bbe2ab8ca042c5571e230d8aa0de05c31541db810e2a536d84345354260060a0506827414d5194032281391964c5027fb0688a2f4d64421454e90b9e28146685685a7750179134efde11a16276540ce2c3b838af8989e3407192a95ee2d6155c8301be2a836a8b38952e6b0490aa0f784a014ed2001b649da74862893b5670058a050e6026240a34c88029969303bc9354860090a0513a14e24b330c17e496696002c5027e03328a2a6d6022240a05803028140f80505028b23308a2a87a006140a3c4aa42bd5c28f4c57cf5b22d0af156a13815e2bc40ca2bb4148528578b452bb0aa96064c2140921886c28117b866c50eecd2b70a1de483fa140926c1544d28ad824057aac50468af57ac46615eb168a662bd64c84c09789fb0728aed14e24b25e2f246e22b1c5284a49639291278ac72c4135156c72406048123a090c9394a61c2926a078144146e45c2302898de804c5023db01792047ec01914090bc090481225050451334c0068a0495a56714442d049c2cf4350fc859e8a913e8b12b6a256262584890e2c3bc70a7455f0f313112be2a063b14dc6dc8de29969189e4534c313630a65b9666314a9ac014629317d0abc5172221f30a2e6120382407ed452a4853bc0164902048026120418c0041407b68020280f77958850449f1498a0c6dc02b240802409848102e83785045a70ef8b4de0e382169be6873c4d3807872c57ca451ab0af95b019725eb22811e2aa5368d789569cf21e0a65a2200f14080a81bc2996cc0268532dad02292040ea39a14d33100cc29970b10b05000380f7922e43204c2407f3406e480ff1011c901ff72740a002bc0e71454fc803228103f00dc90209f0bd122a8a421e16a9998c0c2d4a1987b09aa6d20680b54e9a09816833589462d0681883899db620f2133b74252b15747281222ae90307d0944e9a02892027e80ec24f1ef842c297de6947852e9ee0728a5d47e1f8245980422248aa1a013890128f0da0a0ae941f02415ddc082480a0f024050457d00b8a028b42e61687c842264d06a281905a0d7e04b9341b5c1c81676a88a042ce482870859dc070460b393a208f16727ec1be2ac79580b49013e22b30a90028576142217801a2809c400105013b201b920279a00914050c0148284dcf90ac5001eb1550a1379208c1552b041b82aa56b0254954b421d98a90b1a2ed25217901422a401c028c543bb90ca92878204eb14006500c82a1e45828453b4b30728a769902a024eed6c84e28001785e8926201110924d0ce22d249a2440aa4803d303705262d004c8b49f0e09116942b46342d2b74856c5a57130720b392a61532673efc1984bb6a283a89768590ab92edd540b425852f46142b0e0c82845507290300a882460562401da89b42a1e1e90fc5197511048a33b0e000140015885c280077817890074000f120025c0991443fc441a488b198c589116482138a0030409314441140a64803f400645007f704b13391e649f167251c1ce2ce4b40c6859cfa407d1339336397154339c6122a869d828855073e04d0aa0ea6127154363c14029fba78f0c93fe3c0320a7f0c02f624ffae811c29fc5a024453b3a20470a768be09214ed3c814429da8381f052ab1504d8a54b5609524a98201be29532982209267711e5924d05c319149a1e412429313e02485262a60569232c8639b146747815848cbaa028c5197750738a32f140de1465e7c02028031f01c0508dad0000a0010000014002a800028006a0efc908e7300b8a00e4a01f24004c460228475f00f890078204d0a111822d61423bf418648447a005c5007cd00f92003b2016140203000e280410837c5509f20738adc75a37015fc9c011e2c1b070d205901241940b5b5be29d1422e0411c293298028c52a8dd1548ad40182b515fc9b455a2c3ce389c459012113a8b2899c27916621ec5222ce61403985a0fc913e8b63d120921433c88136288967826851ddd61a78a4431806714fecf81262bb5838cdc57aebd1958b2899633316c7a181ea488d8a8194526d6408892e5f400c425edbe81f24bfd538284583e4207e9318b5c0991424ea425a29589004945512350a08acc92c11916c9b001ba286bab069091e6130500a4536e0dc15339e43124b75f50694972f970bc93103f018826316940c82c84a482605990a30728b3a8a009016b8c101422938bf034456f00a0328ae67500e515ffabc14a2ca88f81845ae72d0488a0a82c0981425f0c1082b3456824056ac4e0300b21ade068168708c0e02d956b861c50db790cd8a3d45a1771501e541ba2a694981905516400d18ade00817315ddd781c82bdd8102345886090c18b1937e17f16435b02be2ca88c826459d86a0b58b655a809914160c0140284dee83e09275a40488a8174c06515ac1a01e84bbdbd838497bf280508b005920c126228bc2204caa9b02605998d710b0a463e8202154698c1202b7a0a88785737cb0720b19ba00e516772101b82d101883745aeb3804d0a1c7481c114af5b81bc2a6d638744573beb0e48aeff301cd165654c36a2d77b086b0505c5606f8a13fee17c149e6f82e82a07e606c056b48e0ae0b1a3ec17016bbd78120285208828052c1790a40a9bde01581613ae42782c8ce004e059e4c70508a1cf7c0f9244add013028fb39044494deea06c12a452e065162495c1fa4cd08a02645a28650460b5e6d80d1141924010a28fd4f042456bcc80588ae00ea0a515f2df021a2c0794835458da300510b34a4a093168b1fc0c22d7bcc019850a82b06f8a503cc08e14b164c12e4ba20f82485787bd055130a5a6096267a3840ce2d9d998190567d2304c0b026620d92615ba81342843b2037050eff20488a2673e08d147fa9814629526603d4941c1705a12a559609315a6fbc1ba2b823e8394578bd70500af9f08066160c7f41322c4d45824058de3807413243dc0e4166a4fc1804cf67a83f49a30a20508b5f74008f144ffb40726b886e8144d7dbe40231b03f2209b168f39c1cc287e20028c524ea10510a9e6c6067154dc401ce2b44b882ac97548704d0af304a0972618cec1be2c971981985971e004b133f29208e16c1fb815e4da5d5039450876d0490a298760e71485d0804469712d80ccd5437006e8acb09609015d9bfc11a2ca05d0108db144e06112189e00e51443b1000028cb07828451d9cb0000a6df9401f24fdccc11c2a7fd8801c971d1905b12ec1aa033360af701402c3ad8019458b95d0221b2fc7a041368165c1302d05df02885081340480a21d8209914875d4146294f4e0000532c1d041928696c000151f9f803c4a82f20000558d320000aba1be02a35a572c0184b6cb6007497234c00392fd04002f360af640866c37c30014993a810241b2fc7400f267076c0002d498480209b57e90040a07f30010140dda80302819a50030502f3000c0a05e66010140ac5801628158f80545026fc00c8a04e0400c1408ba00262811758014501ec80040a03d960151404a0000c28094180585006350000a0002800014020d40002814828000502d1f0000a06aa6000140e5b40002820d08000000000 else 0x1f8800002b3f900000887e603b7ae9fec0771957fb9b5dc6abf727edb54fee21547e8fec0771351fba80e2b9ffb01dc353feeb55e8a6fdc0fe661ff980bcb39bfb0179f52fee29053a4fdc0e5d7cbfd80bcee8ff7343b9d17ee2d3fda1fdc520a141fb89328e7ff705b4a877e6022dee4fec045cf3dfba69cec37f300f6271ff601ed39dfdc9c1fa19f9806aab8bfb00d5e4e7ee99f109bfdcf8aab35fb9be93a67f735b50cc7ee1f4770bfcc02d21c3fd805a8a5ff7511284b7ee8cfef95fdd0912b29fba013a24ff735943c97ee4d8cc91fdc3e0ba15f98049db83fb00941487ee8cbcf8ffdd0019013f98039737ffb00737477ee8c7bb8dfdcd54a719fb87a0a77bfb0073445fee90b628afdcff95dbbfd80399627f759463847e600a42dcfec014a911fb9ed3b61ff7396c9c37ee6e9e6dbfec014a30bfb998a2613f7135b36d7f600a4b83fdd5c20105fb8355481ff3001076cff60022081fdd30ce901fb9a7815fff70ededec7f60021a7efdd638f9affd80085df7f74a15f3e7ee6e1a97560acaac20df9879a75cec4d4230ba249a77e972992bca4ce5c2587125ece70637abd16e654297951d594d8f08b971255dd470a100bb2eea82ae7541cc8782e8bb80bce5cca70158e3924e5b4307159c04e0ae08b9176c9bce701172b72ce01ece6d5dd4dc58d8ab956ff9ad272cfd7351ee440fc6949c881ffacb581064f556b0204d6a4f60391dd352c071bda53580d127466b01aa5e82d60309bcf0ac060419cb580b1fb356b016546621602cabcb9ac050c994a580a1ab24fb0122e642b6013cac752c028198c7d801df3156b003bfb58510c8ed6b623597ccd7d4571939b0288a17eb5991644bd6f6128d604d1fb8b0e41bc82a35b582fe608a256ae2358650dd8140ad0c13f30105e374057939403fcd1b0a0d8a452abedb268b209b36151a77c56de0a0254e05f98030e9b68284db300fe66ea136bba28849ece5b820d2d997707f2d32a0ea32ad6445c1dbd2c6bb95a15588f717d74b09ee484a9c45ac081b386a580de47094b01c9060cd60350cc00ac0620f7e8580b206f94b014085ea9602894bc3ec04811773580927ae90b01187dcab601fcab802c0403d6f35808182d93b009d05a9f6007520007ee5fe2000ed71adc001b8652a800333589d0005e730ba000ac51788001396246000232c4e00003ead3c80006d4db78000b97e07800131307e0001f23c5c0002cf61e80003a42e7800032c0656031cfd468be6396247d78c71722eae98e191fc5c2dca0390b65b8fcc5168c73f51d2ca8e436c45851c7e62eaeab8ebda958c717231aaaae1d5af5435cf3ca0a66b8a61e548d70c4e2a89ae07b115005c96bc89e0b8d8e0d392745686a69ae79e594c49ca7a88969b93e65d29371b1c4a49ae298824805d3f69c8e0b94e49118172370ea282e185ae4405d3f6a28673a2a3c1081729c93a09ee35f6c4039c6377e7e7b872578f97718de11eaee294683c2dd3ee6e765b86065ce9773ece91caee4265c3845c27bda6e0ba8db1cd8172dc251aaae17d7a3429ca61e666bb9197b0c8a72111f9898e78deb3031c94af85e7b85e580b96744e529696e570892c59c5978e566b9f35eca8d72b6331482e5b0162805c69e024ebb86e3cc98b74f3679296e8946e244dc14c5046bb9f25a889770b899109ae44d4a2035c78be03e5385936c781750f158e82e490fa1c35ca9f60366b8ee68868174e7180c82e50c061805c3387a2e0b84538c58174e7198a82e50c091445c7faaa26838ee6a049071557a08a2e26747b40ec06167662580b39ec8fb0168a588960284fb04ec050035e2d809376b81b0103956896013615738b52062ae316a42bd5f62b2aef801c5040fa1a40ab15a43a814db3084d829b676099052e5925758a54d06aa7141025c2ec28c9f72b7c50c8065338a082d2087159541c02c282087a5885655cd4b30acac189721540db12ec2a81d58d5853f4af4a70a3ad268ea141065802a281fd50060503fbf00c0a081ca95614214b94c02bf590a97057ebde52c0afd864a4015628d94602ac5649324554b600bf0ab1622a9814fe1086602a1c4305785438b01d00a7e8381a214fd40d4e029d83da9b05371900050a08248a5014ca82150829730e28f050409d5220a0818ea6414106107562d66068dd09a008b0df93401be1bb25e7f281ce2bb449074c5609b91f78ac13c632815716e0ba42ac76d017890393212292316fc057240dde4066481c5a0f8c907cb5124920f99458a140e3d8afc2ac15c96185582e32dd0aa7ad05b2154fbdcb5c2a83eb802450389c2e50a6c9a60dc14cb7b01b82c3b640e2c98aeb12428b0eef82c6262bc148d82bb43a0fbc579fdc2288aed190350254f9a87da2a9f830b78953f3c1960a9f56209b1530eec1322996a2004c5039440ef8a533e03a914a6910584294d3706949153951690a3177400f140e120024281c2e80505038721980a2071c013140e3187662881fb81189039261d08a2086c2ca24411b0a0c2d41f194985649132910ac93224b61541c684622a9d6b8290546f520070a069ac30814e8ce846a29d26493b85186aa2610a06a8a4fe14508ac83c281a4e92ac59fc4d2538b3f99649b167f4d092e2c3aea89c858a9e30380b1546e4b3154e9888662a372509d8546f1320b8a8df3444b14f9f088e629afcb0c00531be015b0a6396445714ba72886e2819b2907c5034372018a06a9068816a0e54d182d4214004c5034eb1a70b5090a0b314c74c0cf8294aa79a005295e232c0a39688142143fcd4cd0281a2780205034580080a068da01a140d2b0012281a8a82cc59f8d209d0b3f22230625912a0056481843035c56455c0930ac8b3603f240bd2c81e2a1e15842c546ba1016120625c2d214e7f7407a48185800a8902f600040a060d012a2460de8fe22d61dd86105ac4031930afb55a21e15f6d008f02a836611d454c4063f28a7f0307e91509f582d02a140f060053a0c418f0a304ea821144fb50f2228186e9f64513fbb2d20a221747bd140c0d402a28181f1e5450305f3d08a0613c674143323c00c28185e1eb45030f23c48a06238736169ef646ac2d3dfe9cb85a7c421f30b4704c1b115e4f341322b0b2d9ca855b9d9) 39 (i%561)
def rfX8 (i : ℕ) :=
  if i<1 then read 0xfeafe8 24 i else
  if i<17 then read 0xfe0fd0fc802201e01ffb8fac02a02601e01f02e032e66f9001e01fe6af8403a03601e01ff7804203ee7201e01ff5c04ae7a04601e01f04e052f38e7e01e01ff28056f18f0c01e01ff00ef005aee401e01fed405eec4ebc01e01fe434cf05b35001e01f11005ed9263f01e01fd6a54603a65201e01fd6e0c03ff03601e01fd8e54605a65201e01fd8a5723ffa3601e01f 72 (i-1) else
  if i<172 then read (if (i-17)<76 then 0x7cdb683fc3fdb6cb10b78ba4b505014184190007d542442542842942c42d4e84e9b54b58b5c8693fc3fdb64b10b78ba4b5055041841900047c42442542842942c42d4e84e9b54b58b40afc73da81b44b10b78ba463c63db00000b04b4842442542842942c42d4e84e9650651b24afcb28000485b10b78ba463c63db00b2cb0492042442542842942c42d4e84e9650651b1cafcb15000b64b10b78ba463c63db00b20b0447c42442542842942c42d4e84e96506517c1afc000b14475b10b78ba463c63db00b1847d7c942442542842942c42d4e84e96506516c5afc531b08451b10b78ba463c63db00000b0446c42442542842942c42d4e84e965065162dafc00078d639b10b78ba463c63db00a55b0479d42442542842942c42d4e84e9650651581a64ad473cae8558aec4cd74daa40004dd4e5a4c42442542842942c42d4e84e9544751581a64ad45304655588b14cdac8aa40004dd4e5a4c42442542842942c42d4e84e9544acc581a64ad4ad04395584414cdac8aa40004dd4e5a4c42442542842942c42d4e84e9544acc581a645d0ac0ac455840d4cdac8aa40004dd4e5a4c42442542842942c42d4e84e9544acc884580555564559abc4cca3c55daa44dca44a484e442442542842942c42d4e84e9000545654580a9c5ed5596604cca3caa0aa44dca44a484e442442542842942c42d4e84e9000545a8ca64a90a34a940007e5a3c63c63da98a44a48a4c42442542842942c42d4e84e9650651679a64a8073cae8a84a88a3c63c63d000a44a48a4c42442542842942c42d4e84e9650651a74a64a78a34a6d00049ca3c63c63da7ca44a48a4c42442542842942c42d4e84e96506517cda64924a34000a6c4a1a3c63c63da70a44a48a4c42442542842942c42d4e84e9650651654a64a9c5ed000660664a3c63c63da68a44a48a4c42442542842942c42d4e84e9650651a58a64a5c530465450a60a3c63c63d000a44a48a4c42442542842942c42d4e84e96506515a85809785c1559a104cc97c51c6154dc9845b44e442442542842942c42d4e84e9000545a00580978a18559a104cc97c500a1c4dc9847d44e442442542842942c42d4e84e9000545a00580978554559a104cc97c9f8a144dc9849d44e442442542842942c42d4e84e9000545a0058097889c559a104cc97c9f87f84dc984a044e442442542842942c42d4e84e90005455a89ec3fc3fd9a4a109f097c51c4b84184199f49b442442542842942c42d4e84e90009b89b06e43fc3fd9a4a107e597c9e00004184199e49b442442542842942c42d4e84e99e89b89b07cc3fc3fd9a4a1049c97c5009dc4184197d49b442442542842942c42d4e84e90009b86548613fc3fd9a4a1066497c0009bd4184196d49b442442542842942c42d4e84e99c89b89b06553fc3fd9a4a1099c97c9bc0004184199c09b442442542842942c42d4e84e99c49b89b083d3fc3fd9a4a1043c97c00044441841984d9b442442542842942c42d4e84e944c9b8000655978a9d9a4a1099c97c63c63d9809849887b542442542842942c42d4e84e96506510006c49785309a4a1099497c63c63d98098446d99842442542842942c42d4e84e96506515a89703fc3fd9748e89484b451c9404184190004bc42442542842942c42d4e84e994495c95093c3fc3fd4398e844143d96894041841900084c42442542842942c42d4e84e994495c0008e073d8e49088e8bd08f063c63d8f48f88fc93042442542842942c42d4e84e96506510008e09188e44858e8bd08f063c63d8f48f88fc92042442542842942c42d4e84e96506519008e09048e49088e80008f063c63d8f48f88fc90c42442542842942c42d4e84e96506518985805c08ac5595c44cc8d08a08444dc8a48484e442442542842942c42d4e84e90005455a4580bcc8ac5598c44cc76d5798444dc8a48484e442442542842942c42d4e84e90005458985800008ac5596384cc43d8a08444dc8a48484e442442542842942c42d4e84e98a8545bc88403fc3fd87888c8644a050084441841984800042442542842942c42d4e84e985085c0008403fc3fd87887c86488085884441841984856042442542842942c42d4e84e985085cbc88403fc3fd87848486487448d84441841984800042442542842942c42d4e84e94944957885807f47905598344cc51074d80c4dc0008004e442442542842942c42d4e84e980454578858055579055959c4cc814bc480c4dc0005614e442442542842942c42d4e84e98045457885807f47905596384cc43d00080c4dc7fc8004e442442542842942c42d4e84e98045457880007b87907ac7e07bc7e463c63d794a99bc07a042442542842942c42d4e84e96506517885a57b87907ac7d87bc7dc63c63d7947980007a042442542842942c42d4e84e96506517880005317907ac4647bc7a463c63d794798bc07a042442542842942c42d4e84e96506515817806fc7587685585114cd70874c0004dd4e578442442542842942c42d4e84e95447645815a56fc75876855876c4cd7085780004dd4e567442442542842942c42d4e84e95447645a45806fc7285597244cc7047085754dc70c7104e442442542842942c42d4e84e90005456545806fc5ed5596604cc70470871c4dc70c7104e442442542842942c42d4e84e90005450005806fc5e55594384cc4407084f04dc70c7104e442442542842942c42d4e84e97185455a86f03fc3fdbb86946b066851c6984184190006b842442542842942c42d4e84e96a46a86ac6e43fc3fdbb86947e56686ec6984184190006b842442542842942c42d4e84e96a46a86ac6913fc3fd0006946b06686b46984184196a16b842442542842942c42d4e84e96a46a800067873d63465cae967c66863c63d64064464868042442542842942c42d4e84e965065100062c63063443963844166863c63d64064464864c42442542842942c42d4e84e96506515815cc5655885d45585fc4cd6005900004dd4e556042442542842942c42d4e84e95445e05815cc5f85885d45584784cd54c5900004dd4e547c42442542842942c42d4e84e95445e05815cc5e45884395584414cd4f15905e84dd4e500042442542842942c42d4e84e95445e05bc5805c05885595c44cc5a058c5904dc5945c84e442442542842942c42d4e84e900054588458055558855959c4cc5a058c5904dc5945614e442442542842942c42d4e84e90005455813f84c05704005585344cd5745780004dd4e567442442542842942c42d4e84e95444345813f84c05484005584784cd54c5500004dd4e547c42442542842942c42d4e84e95444343f45804c05c15595184cc4b451c4f84dc61941c4e442442542842942c42d4e84e90005453f45804c04c45598184cc4a05004f84dc4e041c4e442442542842942c42d4e84e90005453f45804c04c45594384cc4404ec4f84dc4e041c4e442442542842942c42d4e84e90005453f45804c04c45594c84cc4d04d44d84dc4e041c4e442442542842942c42d4e84e90005453f43f83fc3fd4004ac4b04b451c4b841841941c4bc42442542842942c42d4e84e90004343f43f83fc3fd40049849c4a05004a441841941c4a842442542842942c42d4e84e90004343f43f83fc3fd40048400048848d48c41841941c49042442542842942c42d4e84e94944343f43f83fc3fd40047447800054c55041841941c47c42442542842942c42d4e84e94804343f43f83fc3fd40046445500041046841841941c46c42442542842942c42d4e84e94704343f43f83fc3fd40045000045441045841841941c45c42442542842942c42d4e84e9460434 else (if (i-17)<152 then 0x5464364ea4eb42e42f42a42b4264274e7542d564dfe0e45a5364cf40255a4c25325833fa44e4364ea4eb42e42f42a42b42642741e44a41a41b41244643e44240243a3fe3ff3f63fa4324364ea4eb42e42f42a42b42642741e42241a41b41241640a40e4024063fe3ff3f63fadc25474ea4eb42e42f42a42b4264275b64e64de59651e5924ce4b655be125ae58a5aa582dc25474ea4eb42e42f42a42b42642759a4e64de59658e5924ce40e55be1258658a57e5825465e24ea4eb42e42f42a42b4264274e7bb66064dfe165925fe4cf5d655aea258a5835ce5465e24ea4eb42e42f42a42b4264274e7bb661a4dfe165924b74cf5d655a5c258a5835ce5465e24ea4eb42e42f42a42b4264274e7bb6d5a4df51e5925fe4cf5d655a5ae58a5835ce54652f4ea4eb42e42f42a42b4264274e7bb6d5a4dfe165925fe4cf5d655a61e58a5835ce5465e24ea4eb42e42f42a42b4264274e7bb6d5a4dfe1659240f4cf5d655a5d258a5835ce6526534ea4eb42e42f42a42b42642764a66ea6a64663e63f66666a65e662a9e63665665a5467534ea4eb42e42f42a42b4264274e777ed724df70a776e1a4cfaea55a6fe73e5837478065474ea4eb42e42f42a42b4264278024e64ded7abc680e4cee2255b662a9e79278a5828065474ea4eb42e42f42a42b4264277d64e64ded7a50280e4ce4a255b81a7f679278a5828065474ea4eb42e42f42a42b4264278024e64ded7a57680e4cee2255badb7f679278a5828065474ea4eb42e42f42a42b4264278024e64de607bc680e4cee2255b82a8ca79278a5828065474ea4eb42e42f42a42b4264278024e64ded7a52a80e4cee2255bea67f679278a582dde5474ea4eb42e42f42a42b42642784a4e64de8a68a28464cee2e55b4665338ae6c7582dde5474ea4eb42e42f42a42b42642784a4e64de8a65538464ce47b55be2abce8ae89a582dde5474ea4eb42e42f42a42b42642784a4e64de8a68a28464cee2e55be2a5578ae886582dde5474ea4eb42e42f42a42b42642784a4e64de8a68a28464cee2e55be2a5678ae89a582dde5474ea4eb42e42f42a42b42642784a4e64de8a68a28464cee2e55be2a8ca8ae89a582dde5474ea4eb42e42f42a42b42642784a4e64de8a674f8464cee2e55be2abce8ae89a58252e5474ea4eb42e42f42a42b42642784a4e64de8a652a8464cee2e55be2abce8ae89a5829464834ea4eb42e42f42a42b42642747f94e41a41b55394294a47b4778ea3fe3ff9526da94695e4ea4eb42e42f42a42b426427df256241a41b96a94294ae369568ea3fe3ff952887a0e5474ea4eb42e42f42a42b42642747f4e64de98655354f4ce97e55ba1297aa0aa0258250a5474ea4eb42e42f42a42b426427e3e4e64de9869faa264ce97e55ba1297aa22a0258252e5474ea4eb42e42f42a42b426427e3e4e64de98652aa2a4ce97e55ba1297aeaaa025824829ba4ea4eb42e42f42a42b4264279ce47e41a41b54e55247a97e9a6a123fe3ff9b286b9da9ba4ea4eb42e42f42a42b4264279d656241a41b95aa169d297e9a6a123fe3ff9b28876526534ea4eb42e42f42a42b42642798a79f98298663e63f43e97e9a6a1297ad86e3a992dbc5474ea4eb42e42f42a42b426427a4a4e64dea46502aa64cea3e55babea7ad8aaaa582dbc5474ea4eb42e42f42a42b426427a4a4e64dea4657baa64cea3e55babe573d8a5a6582dbc5474ea4eb42e42f42a42b426427a4a4e64dea46576aa64cea3e55babeabad8aab6582546ace4ea4eb42e42f42a42b4264274e7a4e6064dfacaaa6e424cfae255aad68cb583a66546ace4ea4eb42e42f42a42b4264274e7a4eaf64df51eaa6e424cf5c755a5ae5c3583a666526534ea4eb42e42f42a42b426427a4aa4ea56a4663e63f443a3e43b63a78ea36a52a666526534ea4eb42e42f42a42b426427a4aa4ea42a4663e63f8eea3e4cba3aa32a36a2ea66b565474ea4eb42e42f42a42b426427b8e4e64deb9eb52b9a4ceba655bb12a9e5ef656582b565474ea4eb42e42f42a42b426427b8e4e64de607b52eb24ceba655bb128cabaae4e582b565474ea4eb42e42f42a42b426427b8e4e64de627b52bb24ceba655bb12b82baee4e582b56b5a4ea4eb42e42f42a42b426427e4ab6241a41bb52d92b7aba663bb123fe3ffb5e83f6526534ea4eb42e42f42a42b426427b067b7b02a6b63e63fb7aba6663b125eea9fb0e6576526534ea4eb42e42f42a42b426427b06676b02b3e63e63fb7aba6b3ab12b36ba2b325a7e4c580b805d1559b104ccba4b500004dcb84b8c4e442442542842942c42d4e84e9b54545b5cb703fc3fdb74b10b78ba4b50d90418419000b7c42442542842942c42d4e84e9b54b58581a64ad4000af8558e404cdac8aa46244dd4e5a4c42442542842942c42d4e84e954452d581a64ad4e44ad85580004cd579aa4adc4dd4e5a4c42442542842942c42d4e84e9544acca00580978000559a104cc97c9f84d84dc984e3c4e442442542842942c42d4e84e99fc5450009a0978d849a4a109a897c63c63d9809849889ac42442542842942c42d4e84e96506519509603fc3fd9648e8948000968940418419df496c42442542842942c42d4e84e994495c0008e0d808e49088e8bd08f063c63d8f48f88fce3042442542842942c42d4e84e9650651bc88403fc3fd878e24864d7c85884441841984800042442542842942c42d4e84e985085c7885807f47905590004cce2057980c4dcd786754e442442542842942c42d4e84e98045457880007b87907acd747bce1c63c63d794798bc07a042442542842942c42d4e84e96506515818856fc5547685580004cd70855cd704dd4e556042442542842942c42d4e84e9544764bbc5806fcd6c5597244cc7047080004dc70c7104e442442542842942c42d4e84e9dda5456ac0003fc3fdbb86946b0668d60698418419d646b842442542842942c42d4e84e96a46a800068463063465cd5c68866863c63d64064464868c42442542842942c42d4e84e96506515815cc0005885d45585fc4cd574590d584dd4e567442442542842942c42d4e84e95445e05a45805715885590004cc5a05795904dc5946754e442442542842942c42d4e84e9dc05455813f84c05544005585344cd00055cd544dd4e556042442542842942c42d4e84e95444343f45804c05545590004cc4f4e084f84dc4e041c4e442442542842942c42d4e84e94fc5456c56c83fc3fd451464455668d60698418419d6446c42442542842942c42d4e84e96a46a8690b4c3fc3fd405b10b78ba4b50d904184190006a042442542842942c42d4e84e9b54b58000901978d849a4a108ec97c63c63d98098498898c42442542842942c42d4e84e96506517885805c07905595c44cc000bc480c4dcd788004e442442542842942c42d4e84e98045455816f96fc7584c95580004cd70875cd704dd4e576042442542842942c42d4e84e95447640005a563063465cd5c67066863c63d64064464867442442542842942c42d4e84e96506515815cc5ec5886615585fc4cd000590d584dd4e5bb442442542842942c42d4e84e95445e05813f84c05644005585344cd000568d544dd4e556c42442542842942c42d4e84e954443474458073d748559b104ccba4b5074c4dc000b8c4e442442542842942c42d4e84e9b54545b30580b80ba0559b104ccba4b505784dc000b8c4e442442542842942c42d4e84e9b545456c5580531b90559b104ccba4b50b944dc000b8c4e442442542842942c42d4e84e9b54545b88580b8089c559b104ccba4b507f84dc000b8c4e442442542842942c42d4e84e9b54545 else 0x50a5474ea4eb42e42f42a42b42642741e4e64de607e0a4fa4ce50655be9e4c24c63f65825165474ea4eb42e42f42a42b42642741e4e64de4e274f7764ce51255b50e4c273e3f658252e5474ea4eb42e42f42a42b42642741e4e64de4e252a4fa4ce52655b5224c24c63f6582)) 288 ((i-17)%76) else
  if i<173 then read 0x4005fe5fe400800900c00dfbdfbc010011014015f95f94f89f88f7df7cf61f60f3df3cf2df2cf05f04018019ed9ed8 384 (i-172) else
  read (if (i-173)<43 then 0xce6389064065cea3b138deb8cf2ceecf61781793953913edeb418818908d08c090091cfa3f10980993990dd0dc0a00a11941953a139d0e40e53a93a51a41a50e60e70e37543d75a80a20a30df0de0db09a09b7443f309209308f08e0000fe5a4d0c3970fa8843e70c70c33e36540f66c50b70660673dfd043ab0ebe041120e60e70aa0ab3d73d30a20a30df0de39b09a09b09609709209308f08e0003cf0820837d4d005613e73c7cfc47d6d43bb3b746d06606784d3af0ae0af6a1dac0e60e70000e25ad5c10a20a30df0de0da09a09b34b73c09209308f08e0ff8c9dfc5700fb37b5645540c636f0c20f7a9d0b653006606732bcd80ea387113cd40e60e7e000e24b5af00a20a30df0de0da09a09b34bce009209308f08e0ffae400076c0fb4a14f53730c64780c20f73330b68b106606743c4410ea38711340d0e60e70e30003275b40a20a30df0de0db09a09b2e72e309209308f08e6090fe67531f7d40fa561ca80c70c347d3170f62c30b7066067313ca4df80eb30b1120e60e72ef0001961970a20a30df0de2eb09a09b2e72e309209308f08e18a18b5a431f2db7cd17a17b2d32cf7c1654c886c5c8406606762d2bf900da81a71a60e60e70aa0ab2b34b40a20a30df0de7e409a09b09609709209308f08e0002ab0820834a049d29fde829b27f47929766527b45406606744043d0ae0af40c2bb0e60e7de028f1961970a20a30df0de2af09a09bc7828b09209308f08e18a18b2876749287d517a17b92047c7c966c29346c277066067273910c700001a71a60e60e70e38dcc6c4b40a20a30df0de0db09a09b26751009209308f08e0000fe76d2634a00fadcc4f40c70c34795f10f68b00b706606744043d26f0eb40c1120e60e70e38d85c426b0a20a30df0de0db09a09bae9dd409209308f08e0000fec68ad98180fa59c8c00c70c38bc6600f64640b70660674386384c80eb24f1120e60e70aa0ab24b4ac0a20a30df0de24709a09b09609709209308f08edc8243082083c60a6c00087c48447486c6606cd4644500660674386380ae0af24f2530e60e70e3000da44b40a20a30df0de0db09a09b22f51009209308f08e82c0fe76d8204a00fac504f40c70c34795f10f68b00b706606744043d21f0eb40c1120e60e7217dc41961970a20a30df0de7e409a09ba8920f09209308f08e18a18b0007dc4a049d17a17b20b7c44797b0665c4045406606744043d21f21b1a71a60e60e71f70e24b51cb0a20a30df0de0da09a09b51177009209308f08e0ff1f31ef76c0fb4a14f50000c64780c20f71df0b61db06606743c4410eada011340d0e60e76200e261451c0a20a30df0de0da09a09b77574d09209308f08e0ff0005795740fba1d14fc140c654c0c20f7d980b614b06606711b4f10ea4d91135d80e60e70e31435c45b00a20a30df0de0db09a09bae913b09209308f08e1370fe000ad912f0fa59c12b0c70c31276600f64640b70660674386384c80ebdb81120e60e710b0e20a751c0a20a30df0de0da09a09b77574d09209308f08e0ff0875795740fb07fd940000c654c0c20f706b0b65380660677f90630ea4d91130b30e60e70e35280a751c0a20a30df0de0db09a09b77574d09209308f08e0000fe5795745000fa55ddb00c70c35510bf0f60bb0b7066067bf0063bec0eb0ef1120e60e70aa0ab51d3d30a20a30df0de39b09a09b09609709209308f08e0003cf0820833975019593e748c55054d9bd3bb4683b30660674443af0ae0af3dbd490e60e70e352c3833670a20a30df0de0db09a09b75036309209308f08e5080fe000d4dab00facd03730c70c3337ccc0f632f0b706606732b35b3570eb36b1120e60e70e334f5ad5c10a20a30df0de0db09a09b34b73c09209308f08e35f0fe000d53aac0fa5645540c70c33375ed0f632f0b706606732b89c3570eb5d11120e60e72ef0001961970a20a30df0dea9109a09b2e773c09209308f08e18a18bb3531f9252d717a17b2d32cfb145eda9d2c353006606778d2bf2f3d3d1a71a60e60e793428f1961970a20a30df0de2af09a09b73da8009209308f08e18a18b287b34d2c92417a17bc7427f914a9c5ec53127706606727378cc700001a71a60e60e70aa0ab24b4b40a20a30df0de7e409a09b09609709209308f08e8942430820834a049d000c5cc5823f479d4466585445406606744043d0ae0af40c2530e60e70e3625d166190a20a30df0de0db09a09b22fc5409209308f08e6050fe00082481c0fac5022b0c70c32278100f62230b70660671ffc4c21f0eb2371120e60e72177ec1961970a20a30df0dec4809a09bae920f09209308f08e18a18b000c447d0a6c17a17b484474d406602074644500660674386384c821b1a71a60e60e76240e26181cb0a20a30df0de0da09a09bc3c77809209308f08e0ff6041efc380fb81d1e70000c61e30c20f71df0b61db0660671d71b70ead271131fb0e60e70e30005ad5c10a20a30df0de0db09a09b74873c09209308f08e7300fec341c71c30fa5645540c70c3d235ed0f6b900b70660675e51b77000eb5d11120e60e70e352c1cf1cb0a20a30df0de0db09a09b75074009209308f08e5080fec341c71c30fa0001bf0c70c3d1dc300f68b40b7066067c2c1b77140eb1d31120e60e70aa0ab4bdc280a20a30df0dec2409a09b09609709209308f08e1b30000820837d417f5611ab17717347d6d416bd3846d06606715f6c00ae0af6a169c0e60e70aa0ab4b951c0a20a30df0dec2409a09b09609709209308f08e1b36e008208350017f1af95848d54c5516d016bd3446906606715f4450ae0afc200000e60e719b0001961970a20a30df0de19309a09bae918f09209308f08e18a18b187d30183a6c17a17b48447416f66016b4644500660674386384c819f1a71a60e60e76240e261860c0a20a30df0de0da09a09b13f13b09209308f08e0ff6041570000fb81d14fc140c6c100c20f7d280b614b06606711bc0c0ea15b1135dc0e60e710b0e26181070a20a30df0de0da09a09b0d710309209308f08e0ff6040d3c000fb07fd180000c6bfc0c20f706b0b653c0660670f30630ea10f1130b30e60e793828f1961970a20a30df0de7e509a09b92ca8809209308f08e18a18b28728349c4a117a17b91c4787c566429345527706606743c4410008ec1a71a60e60e70e38d45c05ac0a20a30df0de0db09a09b73d8cc09209308f08e8c80fe57126325f0fa5555650c70c38b8a9c0f65310b706606725700026f0eb24f1120e60e70aa0ab24b5a80a20a30df0de6e509a09b09609709209308f08e8902430820838887cd8840008706d98686548606c56c906606723b83c0ae0af24f6900e60e70e352883851c0a20a30df0de0db09a09b77574d09209308f08e8300fe5795745000fa55d22b0c70c35518080f62230b70660671ff00021f0eb2371120e60e72177f01961970a20a30df0de7e809a09b21320f09209308f08e18a18b6750007d492917a17b20b7c847d7b466d7a846d0660671ff79c21f21b1a71a60e60e70e37541cf5a80a20a30df0de0db09a09b74473809209308f08e72c0fe5a41c71c30fa8841bf0c70c37206540f66c50b70660670001b76f80eb1d31120e60e70aa0ab4ad6f40a20a30df0de6e809a09b09609709209308f08e1b36dc082083a6d17f1af1ab4851734756cc6614514650660676394390ae0af0004050e60e76280e25b56100a20a30df0de0da09a09b13f13b09209308f08e0ff6081576740fb7d514f5600c647c0c20f75f40b614b06606711b0000ea15b113599 else 0xbf20610640650b90b50bd0f40c10710c50c9e52bf60f80d10cdfdc0fc08d08c0900910d5fd80980990d90dd0dc0a00a10a5bfa0e1fd40e40e5bee0e91100ed0f10610640650b4fcc0f5069bfe0c00c4d96e560f907d0d1c020fd08508d08c0900910d51010980990d80dd0dc0a00a10a51051090e00e40e50e810d0b1111fc4061064065bdabd606d069bde071be2079075be607d08008108908508d08c09009109409509809909d0dd0dc0a00a10a5bea0a80a90e40e50ac0ad0b1fc011911506406511d0b51210f40c11250c5c0612912d0f8e5a1311350fc08d08c09009113d1390980990d90dd0dc0a00a1c0afb40e11410e40e51450e9110fb0119c0e0640650b41490f5d9ac120c00c414dc160f9151155e5e0fdfa808d08c09009113d1390980990d80dd0dc0a00a1fa4fa0f9c0e00e40e50e8159f9811115dc1a064065165161f8c16917116d17517817918117d185d9e18818908d08c090091c1e18d0980991910dd0dc0a00a1194195199e620e40e51a119d1a41a51d51b50640650b41d90f51dd1e10c00c41e5e6e0f91e91edc3a0fd1f108d08c090091c3ef800980990d80dd0dc0a00a11cd1c91f50e00e40e50e8da21f91111fdc4e0640652210b5f740f40c12250c5c52229f700f8e76f6cf680fc08d08c09009122dc560980990d90dd0dc0a00a1da62310e1f640e40e521d0e9110235255c66064065f580b52590f40c1f540c5f50f4c25d0f8c6a261f480fc08d08c090091265f440980990d90dd0dc0a00a1c6e2690e1f400e40e526d0e911024d271c7e06406527927529529127df3429929df302a52a1080081e822a908d08c0900910940950980992ad0dd0dc0a00a12b1c820a80a90e40e50ac0ad2b92b5311ca60640652c10b53150f40c1f240c5319caacae0f832131df200fc08d08c0900912e52e10980990d90dd0dc0a00a1325cb20e1f1c0e40e5e8a0e9110309c8e2f50640652c12f9c96c92f142fd2d1319f10c9a2d508008130530108d08c090091094095098099c9e0dd0dc0a00a1325ca20a80a90e40e50ac0ad30d309f082bd0640652c1c862c5c8a2cd2c92d11781792d92d52dd31d18818908d08c0900912e52e10980992e90dd0dc0a00a11941952ede860e40e52f1daa1a41a532935906406532d0b5cce0f40c13350c5cd2371efc0f8ef8ef435d0fc08d08c0900913493610980990d90dd0dc0a00a13813650e134d0e40e53550e9110369329cda0640650b4cde0f533136d0c00c43753710f9379e8e37d0fdeec08d08c090091349ce20980990d80dd0dc0a00a1381ee8e920e00e40e50e8385cd6111329ee006406532dcb6cba33133933533d178179cc2cbe34534118818908d08c090091349cc6098099cca0dd0dc0a00a119419535134d0e40e5355edc1a41a53ddd06064065d0a0b5ed00f40c13e10c53e93e53950f83edd0eecc0fc08d08c090091d123f10980990d90dd0dc0a00a13d53d10e1ec80e40e53a90e9110e9aec03ad0640653b53b13bd3b9cfe3c13c53c93e5395d02080081e963cd08d08c0900910940950980993990dd0dc0a00a13d53d10a80a90e40e50ac0addae3d9) 504 ((i-173)%43)
def cyX8 (i : ℕ) : Spin :=
  match i with
  | 0 => turn decX8 20 3 2 327 0x201951d3a93ad0b90bd0a90ad09909e009399378002f1a03933800156d719709e49e29608b0194a18421baa3a75275a17217a15215a13213ab7a7326f0002b580026729baada01ab3a619fdac14164e1440a 410 14 (-11) (-5)
  | 1 => turn decX8 20 3 4 327 0x5813f84c05644005585344cd0005680004dd4e556c42442542842942c42d4e84e9544434485cf3cd0ea8d00e9d49d685c85e85485684c84e9cf0060009bf01f78e00099eb8eab4f26b86b06f164fd0658e30fe56015953055650053314d55a40013700015b53910910950a10a50b10b53a13a50d551511074e3034032a3a75275a17217a15215a13213c0127326f0005e34072670002adae32e13c93c52c1160089430d (-391582) 2 5 (-13)
  | 2 => turn decX8 20 3 4 327 0x581bbd0006fd7255584784cd54c70970d4dd4e571142442542842942c42d4e84e95440003d87a5400aa8c0009d49d685c85e85485684c84e9ceb36b2e9beb26b1e81e99e000ab4b16b0eb06afe17240b0a06ef1601bf0001565c913311e5c21535371c31c413910910950a10a50b10b53a13a4001514e4b6140420002a3a75275a17217a15215a13213acd27326f2cb2c72c92672072ad8002c32c52bf2c1039aa2e200 (-391582) (-5) (-2) 13
  | 3 => turn decX8 20 3 4 327 0x5460004ea4eb42e42f42a42b4264274e771370f4df54e70b47a4cf72755a0006ff583bbf91e2e5832ca8c0009d49d685c85e85485684c84e9ceb36b2e9beb26b1e81e99e000ab4b16b0eb06afe1750ab0a0800151d3a93ad0b90bd0a90ad09909dc49399379c39c2953d3391ed56dc99bf8002ef960a36189708b8002a3a75275a17217a15215a13213acd27326f2cb2c72c92672072ad8002c32c52bf2c103a71ae203 (-391582) (-5) 2 13
  | 4 => turn decX8 20 3 2 327 0x1d9d51d3a93ad0b90bd0a90ad09909dd8d399378001d7dc2d33800156d329d6dbfdbe96084c1f8a1842f1aa3a75275a17217a15215a13213ddba7326f0002c98002672ffaadb312c5af7ae7ac14db2e1440a 410 14 (-11) (-5)
  | 5 => turn decX8 20 3 4 327 0x5815cc5ec5886615585fc4cd0005900004dd4e5bb442442542842942c42d4e84e95445e02fc0f3cd0ea8cecc9d49d685c85e85485684c84e9ceec40009bee14ebc00099e996ab4dfceb4b06df61d50458e317356016257b55659813317f5644001370002ed53910910950a10a50b10b53a13a5785514d06dce3033b3aa3a75275a17217a15215a13213bb1a7326f0003afb85a670002ada653adb7fb7d2c1098151430d (-391582) 2 5 (-13)
  | 6 => turn decX8 20 3 2 327 0x1f300023929b63a12712818f18f63d23e1f524a10910950a10a50b10b53a13a59419454db797540329329a75275a17217a15215a13213b3bb25b23b21b1f31fb35b3980032fb1bb19ad30003a4240a015 410 (-14) 13 1
  | 7 => turn decX8 20 3 2 327 0x16958c18d19700019c19a18f18f59019119219d10910950a10a50b10b53a13a59419455a791748b8003e6000472536c7424e25031e31ec7a47c3ea494212212a14214a16216a74274b28328a9b842ea92 410 (-10) 5 (-11)
  | 8 => turn decX8 20 3 4 327 0x6c56c83fc3fd45146445566800069841841900046c42442542842942c42d4e84e96a46a82c4e03cb192bf28e9d49d685c85e85485684c84eac60008348372872d60012971d72ae7fc7ff10d2a708f2660e39b25b10ff0ff51951419a5151a640010610651b40010910950a10a50b10b53a13a5aa5a94a0cace286ca34af275275a17217a15215a132138002b120d20dcb54a14a50004ab4751ff1ffca9443c00f71a30f (-391582) (-13) 14 (-1)
  | 9 => turn decX8 20 3 2 327 0x1b15b20ff0ff51451911559a0001a610610640011b10910950a10a50b10b53a13a5a91aa0b1230f2c84a84429fe1fecaa4744a40004b44a020c20c8002b0212212a14214a16216a74274ca24ae235b5a058b (-410) (-13) 14 (-1)
  | 10 => turn decX8 20 3 2 327 0x24000000025e68466965f63b58f18f66166066366250910950a10a50b10b53a13a5941944517896540b29329a75275a17217a15215a13213bd1a3f3cdbcbb1f31fa3d3df8003d7bc9bdd8003c5c8cf20a095 410 2 11 11
  | 11 => turn decX8 20 3 2 327 0x1e20001ee1e41eb0001ef11e58f18f5e51e611f5e810910950a10a50b10b53a13a5941944e6175648b4800000004bcd08cd2cbec76b1e31ecc2cc0cc6cc4a12212a14214a16216a74274b283288a2fbaca92 410 (-2) 19 (-1)
  | 12 => turn decX8 20 3 2 327 0x1952100ff0ff61e19821900021621110610661200010910950a10a50b10b53a13a6142170d627502855a6b489fe1fed88a025d2dbc8005a8a0c20cb50800212212a14214a16216a74274dacdaa864f61e510 (-410) 19 (-2) (-1)
  | 13 => turn decX8 20 3 4 327 0xb4d6913fc3fdb11404ba5b79000b514184196a100042442542842942c42d4e84e9b59b550ca553ca1b0bf0a69d49d685c85e85485684c84e00109683483708f0b60010cecc70f67fc7ff086caf2b4ec68e39a42d30ff0ff5016c42de2e92d40001061064001a810910950a10a50b10b53a13a6d52d6021218e2c642942f275275a17217a15215a13213c2500020d20dc2d42343300043d3311ff1ffb2b4214ce009830f (-391582) (-11) (-2) (-11)
  | 14 => turn decX8 20 3 4 327 0x581ab5000ab9abd558a3d4cdaa5575a454dd4e5a4942442542842942c42d4e84e95440005c6b75400aa8c0009d49d685c85e85485684c84e9cf09714e9bf08ee9ca2699e000ab515f79eb07136a3e02b0a06ad1602ae0001566af13328f15d2a913729129213910910950a10a50b10b53a13a40015156045540420002a3a75275a17217a15215a13213c2527326f4533a7c232672892ad8005e745744d2c126c9aae200 (-391582) (-5) (-2) 13
  | 15 => turn decX8 20 3 4 327 0x5460004ea4eb42e42f42a42b4264274e7a4ba474dfaa7577a3f4cfabf55a000abb583ab772ff15832ca8c0009d49d685c85e85485684c84e9cf09714e9bf08ee9ca2699e000ab515f79eb07136a40ccb0a0800151d3a93ad0b90bd0a90ad09909e92939937a9195daa9933a8f956eafaae8002ad9609ba895708b8002a3a75275a17217a15215a13213c2527326f4533a7c232672892ad8005e745744d2c126d622e203 (-391582) (-5) 2 13
  | _ => blank
def bkX8 : Book := ⟨getRow decX8 wrX8 20,rfX8,cyX8⟩
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 4000 in
theorem tableX8 : Checked trX8 bkX8 1020 := by
  have h0 := emptyBook trX8 bkX8
  have h1 : Checked trX8 bkX8 84 := extend (len:=84) h0 (by decide +kernel) rfl
  have h2 : Checked trX8 bkX8 168 := extend (len:=84) h1 (by decide +kernel) rfl
  have h3 : Checked trX8 bkX8 252 := extend (len:=84) h2 (by decide +kernel) rfl
  have h4 : Checked trX8 bkX8 336 := extend (len:=84) h3 (by decide +kernel) rfl
  have h5 : Checked trX8 bkX8 420 := extend (len:=84) h4 (by decide +kernel) rfl
  have h6 : Checked trX8 bkX8 504 := extend (len:=84) h5 (by decide +kernel) rfl
  have h7 : Checked trX8 bkX8 588 := extend (len:=84) h6 (by decide +kernel) rfl
  have h8 : Checked trX8 bkX8 672 := extend (len:=84) h7 (by decide +kernel) rfl
  have h9 : Checked trX8 bkX8 756 := extend (len:=84) h8 (by decide +kernel) rfl
  have h10 : Checked trX8 bkX8 840 := extend (len:=84) h9 (by decide +kernel) rfl
  have h11 : Checked trX8 bkX8 924 := extend (len:=84) h10 (by decide +kernel) rfl
  have h12 : Checked trX8 bkX8 1008 := extend (len:=84) h11 (by decide +kernel) rfl
  have h13 : Checked trX8 bkX8 1020 := extend (len:=12) h12 (by decide +kernel) rfl
  exact h13
theorem closeX8 {S : Set Vec} (ctx : Context trX8 S) (x : Vec) (hx : trX8.t.b.alive S x) : False :=
  book_ok (n:=1019) ctx tableX8 (by decide +kernel) x hx

/- 1 1 -3 -23 31 -/
def trX9 : Trial := ⟨at11,grp11,581,14⟩
def decX9 (u : ℕ) := addDigit 0 (u/1%13) (addDigit 1 (u/13%5) (addDigit 3 (u/65%25) (addDigit 4 (u/1625%33) (0))))
def wrX9 (i : ℕ) := read 0x2a7e200002afe600012bfee002834ff20640347f205be33ff2057d337f2053c32ff204fb327f2033431ff202f32b7ee001b317f2032730a1204ad30192017a9dcc183a19bb8d625e9cec1bb3c9c48d56ca9d801c2b329fe23e909cc21bfe8297e27f902f932046c2f272042b2eb9201602e3f2009d2db7205cb2d37202bf2c87201392c07200b70002f600b0002b8cd400027967b0002393210001f932e0001b966e000178f46000138d3e0000f93010000b88ae000079b0a000039c0e948213dce28fe297a28df01b66991681a976906e1b62892a011632287e29b9891e2122e427fe2100c9122113a8277e2a69d906011a0126fe287488ea014b9e8f421c439267e280128e801554425fe290938dc01ae22257e2a39e5250117b88c1e11e117bb81b0108be01c97424fe271f477f0124297b6e130db8a6213d8d247e2969e7d881705554861afcf88e01cf8c23fe297c948ec11736476c123e887601309a237e25e6786a013d4c22fe2c3f785e0143a5227e20be279b61766d482c1a93546ac1cf4b78661a83178681ae8a83401b4e321fe275827d5c1c7ee822011ac4217e28a9581601211d20fe2647f43ac12dcf6ab013a816630173a27f801a011207e2b0ab65701b31c57061cc807e021205a1ffe20e457d4212d0c1f7e286e0580c139be7c20172df1efe2b3b77b601b8b21e7e24e277a461c5647a4210ca61dfe266ef798011fb11d7e288f576fc12c63786015f2b1cfe2301777a0172361c7e2c86f76e21788f1bfe240d94c401b80970181c4bb756010c651b7e24426478811f70503a14bdf73e0152381afe2bcc14dc015891729e1784e7260185001a7e24a7f71a01be2119fe250d849821c47a70801d12c197e296ab6fc211f2f18fe279b96f00171b4187e2c9326e421780d17fe240986d82184bf177e2736055781917151801bde064c812add5e0a150f36b401574c16fe291976a82163fe167e2bdc5451e1770965881906d42581b02a5d3c1b6835dfc1c33559dc1cfe745dc12a9c445c14a5966c015d6415fe2321f6600163bd157e2256d65401afe914fe2a46164801b642147e277f263c01bc9b13fe251dc63001c2f4137e23ed162421507112fe2c6a845c2176875a8218feb44421afa842021b60150e81bc5a5fa21c90c127e26118561c1cf655e8010a5d11fe2411a5dc011d68117e286ed5d0012a1a10fe2346843a0149d75be215689107e21c495b221a2b50ffe28e8b5a601af670f7e2a05159a01bc190efe24dcc525c1095953fa1558557dc1623757c216ee90e7e2c29857001a1b10dfe2abbe549c1b4bc55e01bb150d7e24c8755201ce200cfe2925a5460128d50c7e237b553a0161f60bfe224aa52e216ea80b7e2c0905220181b30afe24ac0516018e650a7e2577250a01cddf09fe296ec4fe0107d3097e244a84f201279008fe237f64e60140f4087e20b874da01474d07fe284224ce014da6077e2bd434c22173bc06fe240164a981806e4b001cc9a067e2972d4a401274f05fe2352b49801470c057e2815748c01b2f504fe274a548001b94e047e24e8f47401bfa703fe23b8446801c600037e26e4c45c01071002fe2415b4500126cd027e234a944401403101fe2083a43801533c017e28d8742c01ac1a00fe2a09242001b8cc007e24e0d2f985246a08d8531022f38563e42ed8576ef2ff85905308fc59ceb2e785a9b730b85cfcd069c51777093c563a3087c59cc409fc5bc81375c58fd113bc59c8311dc5af8e387c5b5e7141c5bc4012fc5c8f22afc50980339892f96285c542a127fc56f1033bc98ecd2a3c5a1d822bc507b90814514511f5c540da207c5805408d45999e225c5a66a273c506f623dc540170838545ee0bf8552a0249c55fd4243c598f526dc5a5a7237c5ac0008f85be891910552791a905658418b05a4fe0ba45be2e08045cae018505d16d281052c220bbc54552287055eea0be85650f08bc571c108285917e08e85a48907fc5b13b2b105b7c82a505cad31050551f70d5055ea90db0565020ff05b12e0f305ca9211105d0eb081850aec0d1c91e2b0bfc5440d0b9c94a9a0c5c95da507dc970b00cbc983bb0bd85a344083c5bca8071c9c98e0bec50aab08b851db61b50544001eb0550b21bb05570b1d905706f1af0576c808ec58346082c58ff80bb85a30307f85c9191d305cfa6083050a6a0bf051d7508f052a2711f0543bf131054a180bd055cef08d05634814305702e13d05833908105a2c20b809437e0bb054ffc070095ce207c09633b082056fb907f0576120ca0982f80c4098faa0d009b5c008b05c23e0be05c89708e05cef008cc51c300cc8929160b489427a0c08948d308a854ef8080c55baa0ba85750e0c689ae6307889c16e06c89c7c703e8d5b9d02d8dbad40514dc12d02dcdc78602f0d1ade0208d5a580254d60b10bf456d2f08f458cec02b0da02b08345aca9036cdb3360218db98f0bd45c60d06b05079208d05407f0ad054d6508305538a08f0559e30a1056d220bf05734708905802d095058cdf0a7059fea0bd05ac6808105cc250bf051340083051ff208f052ca40000532c9081053956071c9468a019c94caf083c5596108d856c6c0210d72f9081857f7700005854e012098c2900005920000749988d0310d9f6800949a53f012c9b23f0454dbf25027cdc57e034cdcbd70174502bd01d4503c1011450588011c5011d01dc5015e01bc5019f00fc502e4017c50366015c5046a0000504df0000505a200005062400005000e000000000 36 i
def rfX9 (i : ℕ) :=
  if i<85 then read 0xa44e912a45e91ca47a915a45a91fa476914a446910542804993dd64c0878072283803c74d54201d0659a0265e320464a940099805007a589033a6c800666d001214db01c402418be2cd11edd1f00f801c2064018006df2b007c11f08d9a210bb9b8e00940c707e40930240c9b03100246fbcde56c4c867047801c7dc401803002ea025002461dc1fd778c23e045801c7fe4018006cd6a007c04755b81f1868c1c6009404f4be406b62c8b2a81480a700989dd0078d4778340d3006410b01813520104354009960d007a2060158c2800649200180302010548400982d50078d5f0159cd80066258006c031007c9d4135805a3d3806c009441819a4bd001a45030130024305c8b115ac63f011801c3de4018006c109007c23418bc0d211ec0a500942ec20641f8006c049007c13709f80722ad803c009407f1e840f3006c049007c1370cf807233ac03c009407f0c840f30d2c049247c137081807208ec03c309407f0bc40f3006c203007c11f0c3822d358c2f700940c70b64093006cd6a007c14f0d581f130ac1c600940af24840db006c061007c14f0bd804208b805400940af08040db006c061007c14f0c98042337805400940af0ce40db0300a130250024203c221334c74e045801c38a40180300a5b02500241f7cd311818aef045801c1384018006cce3007c04717d83293cac346009404f152406b006c902007c04717183c53d0cbb6009404f14c406b0b680c135882f4009809600781140c3422c006420018cc09113fc2fc00980c6007811d22b4208006422831a8091373cb5400980c6007811d20d4a480064da00bc809108e8b2400980c6007811d0814a780064d1007ec0c10bbc7f40098096007811408d4c580064df801a4079013025400980f6007812c01186b80064a8001a407901301ac00980f6007812c01186e800649f001a407901301c400980f6007812c01181f00064d6801a4079013031400980f6007812c01182e00064d5801a4079013023400980f6007812c01182ec00641f821287a337080a70098ab5007827f32d40d3006410b0bc806808e8bfc009804e007804508143f400648d007ec1e20bbc0a700981b50078d7708d40d3006410b07a820335bc0a7009822d00782f706f40d3006410b02c403104f08fc009805a007806c03984480064bb8012033201c40bf321831d388cce700f80eb21e4143012037a01c40bf00989950078e6e00f80eb00641430ce8362337c0bf00989ad0078b970c940eb0064143012030201c40bf00982d50078d5f00f80eb006414307a820335bc0bf009822d00782f706f40eb0064143012039201c40bf31b8935376ce5600f80eb20c414301201fa01c40bf00982ed007823700f80eb006414303849c20524047009840d0078be602d804f006406b038494a052404700984250078eaf02d804f006406b07ec0d90bbc05700980ae007814d08d4043006406325a80d939dc0571f7c0ae181814d1174043138406323080d93a3c05700980ae007814d0ed404300640630c8803833a81070098066007805d0cf408b00641230a4803840081070098066007805d1b3408b00641230bac0d907fc05700980ae007814d08f4043006406308ac0d9082831400980ae007814d0bf42e00064d58014436b00d032c0098b8d00789b701d83400064cd8176831a3bbc06f281c3351b78cee129405b066403308acbba0828314009844900788fe0bf42e00064d5818282d21f3c06f00983050078d6613b405b006403301801b2010423c1ebc1e50a0cd7e01581fc2ae42e80ce84b2337c5840098695007889e0c94b800064f680324a9a043032c0098afd0078d0602783400064cd8018022a01041c4009820900782fe01581f00064d68018023301042e400982f9007820e01583100064d5001802d2010423400983050078d6601582ec00641f802041e2049073400981b50078d7703f8160006502802041b2049023c10581e52f8cd7e03f81fc27242e8020406104907640098042007805403f82b00065058020406104907c40098042007805403f81d8006501002043320490704009831d0078ce703f8190006507002641e20464a3400981b50078d770338ad80064d8002042d2049023400983050078d6603f82ec00641f803e41b204c407700981e50078d7e0218037006405303e478204c4077009816d00790470218037006405303e420304c4077009822d00782f70218037006405303e470a04c4314237825d2fb8fcf02182e00fe4d5803e41fa04c407724382ed2e9823702180370f2405303e476a04c407723d82bd2ef8fe70218037110405303841e2052404718f81b522ccd7702d804f140406b03841b2052404700981e50078d7e02d804f006406b03848d2052404700983f50078bfe02d804f006406b038497a052404700983dd0078ec702d804f006406b0384302052404718982d5208cd5f02d804f11c406b0384902052431400983c50078bb602d82e00064d58 168 i else
  if i<86 then read 0xa4028f8a0e0018 56 (i-85) else
  if i<88 then read 0xa38009ba3228b0a262880038c0cb03ee6c099e003ba1a28509a400539fe006b018c0839aa004b02cc03304ae828050e708a042720a0227189c0013b9b6003ba080123044c0539bc006b018e6e8042c04b9b40033 336 (i-86) else
  read 0x57801b81a003200ce0698170156858a1496982d57b97dc23019a02d86f5c1e81940638590062018216105199658176159817c15b00bc03085ba01b85d803200ce17901b206b01dc123a1ca12d01c413d81ee02d847681e85cc07a05c607881d0075870917c01b816885ae06f885e43081f401b821e03200ce089060217d82061b931fa022861a24bd21802d877fc1e821218b09e6083062008007a808a89e0182061418380bc030828401b86c803200ce0aa02781a186b01dbb28a20d669e1b6e2a202d879901e829c1b086bc0a586a40a409128ab868c09f86981a48891030823c01b868003200ce09b023608c066817a3248166b242192e26602d881641e867a098025a19d024e09505a6c9c8638191065c194063383082ea01b830e03200ce1d482d81c402fc151c72e02282f0023030802d808001e874c1d1873a0c087340bd850b1d787161c882e40b780bc030832601b879403200ce1e8031a0c5032c24a998ede94989dba718002d808001e81860cc818c1e387761e080ba1eb07640c801a41da877ac3082ea20b833627a883a21008460e402fc169f396205d2f018d63080e7059be7c035c0d503560d683a20bd85e9cea033824902e424c064d8eb83f0231033609f094223283f60a083fc1c2040211e29f6217d40800004b2103835c0d503560d682a02538490905033810688d023584f40ab04b604689d2048012604b006c04c807801f8138148a4bc145a4c804f8080051014a00004d413804ec02d06f2c3004f803181500330562d41089408d03360f60936226893c08e83de01f824002282460230991228050c0f9035c0d503560d6800022b00ba22c833822e026a0fa854809c084c0ed03360ee83c00f1885207c83cc146e3d21bcf000023085825a255fc81035c0d503560d6886421c0527a1f0338220822222200bc08a07ec046833600007f204b036c1ff837201f813802283781def80404f87a4258635c0d503560d6837e202892b604033820708280e106e7ce280001ec03361ef00660cf0342266b34820da08422480901e687c802709158d3835c0d503560d683601f386dc9f683381f9890c2460771cd982b20ae08fa1b300000af806c06b007822386d21dcb6de245a6ea1bd86d88b102ca07a02d024001d002d079d03001b803187020330839a5c2510055815c0588000238806c035007801f851c152c528143c11014d0080150016823b810403f80f202d00ba030054c03180da03300bc25da0d211b847a1218492036006c037807818c20e417b30ea16ab0f003d8648a5700fc0408108127810e02d081a43004aa0318000033059ec4500540168060109806610c806c01c8078218908412360901c3409602704f525580a210f80a802b844a02d04758300456031800003304b31188 448 (i-88)
def cyX9 (i : ℕ) : Spin :=
  match i with
  | 0 => turn decX9 16 4 2 483 0x1d006e11600c80338000017005600004f3024870c021848f91300b6218d07a02c00aa11000a4026009e12c4464018842810d006811de0c227039a5ceaf582188000914865292cb2661f486b223085c20f88382188ad48200877220c87130330892c69a392b3a00001e8a5721b886828fc8742944df753a397 578 (-4) 1 2
  | 1 => turn decX9 16 4 2 483 0x38006e12b00c8033800011c00d4000064a83b05abc3985edc4400b618ca07a128010a04100fe03c80f8167f11611f04880368494206d0c226c29a5cea488158800085486520d4a79414082c28cc85c20f88382188b85614c84a288483b28f222730c302f29610000134a2d286c86820c88442164e017ba397 578 (-4) 1 2
  | 2 => turn decX9 16 4 6 483 0x1de935544b581d400038541fd80b5ffd81144fd000046d38b422d35b44e53585fb56e960157a54db592acdcd37f4cdd8295fcd33a4de535e622b9b50183dc9df067c247097c19325fc29b29289c72af4973041e997061c26b037cdea0a0c28f08eca0f26bc2770000a3227dc25300002a705bc1030fbb8e1974169247944a33227e8ce22ae93cb000102a35acd5a354cd723fe9c2a9508a8a479d01286100004b0d0423f2a31a8d2a36241c8cdb3f88a1299d05ca206bd9eb6675c46679599bd0b990461771dc6a31c346a498fb66b180006b7045d101c2b67a1c3a6459c2860002b18789c43677d91366ab3784dbd480e5c80d6e7888561740000d158bd92b80001fd41c50c542e507d58157a4c8b55f95dec21b42fd1f7423520f5875215489d60b58450cb48256236765db5c21af65e599d7077173666f1d1c5fdaf4508f2cd4615b2585d99ac672f1add02c1d7d05f000073b1d4c72317c6b4d498c000492d0831aacc66128596214 (-1680334462) (-17) 4 (-2)
  | 3 => turn decX9 16 4 6 483 0x149b87ecf233c2cce33bcc2ea22ae16b0000d5b35a8d73354946b3cee19b872cf536f1800008a881b5610edb84ee22b224ccda884c7d3854e4c0562c8a0306bc46d067419b919c209081846409e61520e18143091f00006b0431a6b61fd08304a908001fa0560258800020f128c46a050023bc6aa3afd22316081c50e13193f60d1800052713664c180000c581c607d82e655f847e4bb94264f1820e1379bcc14f946c4e584f612585560cb84ae4cd852694c26960a6f21af0fe619d066e41486e61bf86da495300a3d28fda374e2721ac01161ad82361c5827e0000ffe40880fe40580001c2825a40e8ef59aa8521650a54d57633e497841e4c70000be25a60ea7391c00039dcebf82fcd6f8168d62397d92f2ec966830a97a0847ce8f2fe8b9a337ccea83bcd7a2f2a3541a54110c80f6304819e0648c2a10683f61099254afb8f4a3108dd38fa818605e80de10384021158c0630d8c5a0478000307843e11280003bd616e0b030c116 (-1680334462) 7 8 14
  | 4 => turn decX9 16 4 4 483 0x891c2df705e3f700006ee91207ae6d5cb4f0000aef2c7dbe779941bf1af830f6eddb6d2b5e0d7903ddb92cddb870c9cb076cfc33f1d381ef8d3e6d5060dc8692190aa721b08672a248ac20fcaa12a1da952a95a8f216c87820f4840220487e22d4c782a6c887200005d22c88af2000472218485e234ba3865cb527719b4270680000ca9bea6dc00002b681f20b883120708b3a915c79f6e29e6a1abe24a1cfe0d82bc9bba2c88b0a1b7e3fa0d0a4126d6a7981b5c203dc1eb867c2cb472c193295c2d72a3c20385fea27041e227861c1af837c17b29bca870acc000083ea3f478ca172a7c0000afc1bb85bc103116214215 (-1361233) 13 1 (-11)
  | 5 => turn decX9 16 4 4 483 0x81c2df0dd857f000153f50b63c751fc41e0000567543d4df0bdc1bf0d7830f113820e513c2fe101951d16bd4af0c9e397165c33f0f581ef8f466d5060dc8d521908db2e08867256895d2db5963322eb702ee636a216c8e720f4c4825a4c8125988f32df0b76200041c2d9cc7e20001602184bce63b543865c40f548859a0d9c0000ca94e207fc00051481f20b8831207085b250ca3ca52c82fa0d3c20a0f1c2ef15a843f544a39a55085820d083f7520a6a45b5c203dc3a7867cd9f160c193370c59b3b7520741a856b36d8ddb061c35f837cf3337cc58f15dc000169cdab0f5f2258dde00047ece0b05bd123126614215 (-1361233) 13 1 (-11)
  | 6 => turn decX9 16 4 2 483 0x2dd6f005dd1a7468556d5645563863d00005c5597561558b41bd0bd430d5795490183546055b4235195400018945f50c9433d56741ed19b659b961cbb78216f8d3e2efab6e343ab1ab23800031facbe2e3ac5eb0b85ee0dfabce1878c1ea48aadea308cae11b8c4e000064e2fbab3e19f8cde0f7ce7e2e316 (-553) 3 1 1
  | 7 => turn decX9 16 4 2 483 0x161d526068d17f45e50d1464508f564d00001c50c542e507d45cd51a166555d5bc419d42fd57b558618b400019746a556955bd0cb563518564cb961cba936b0f0bfc347068c2f3047c3230000b27062c0e303ec17328d62e72aecb330cecde32bdc17f0c5cac20cbc0002b4c353065cadf0c2cb1b4caa2e316 (-553) 3 1 1
  | 8 => turn decX9 16 4 2 483 0x2dd0815d957a15e5576b46457a88ccd0000c6d7ad5e0d32d41bd77f830d32764bc77742fd3155b9018b400078f46a50c9433d32141ed18564c8561cb840e16fbd0eecbbb5ef2bbd423230000667bd6e637996ef07bbfa0df993e187bbbf25f98ae17f0c5cdc8bc7e000064e353190e19f8c2c0f7cc96ae316 (-553) 3 1 1
  | 9 => turn decX9 16 4 2 483 0x1e1592d1e5d1a75d9d0d14cd56e5063d00001c50c542e507d4c750bd5ebd317420d1835df63295e9a79140001895e8d3235db50cb4cbd779659ed61cbc96cf0b0d3ef2f068cecf372c66b000031f862c0e303ec17305ee63b18bcf5f0c1e107194cefa3c8cf4d8c4e000191cf47065cedb3bcc65f4e91ae316 (-553) 3 1 1
  | 10 => turn decX9 16 4 8 483 0x2470d789370ce833709ac3df000093d02ec000143889515282410d6008b0d6c23509c48a10f9423b22cc07f22b43d90fac89b22e408e0d548cd4615006cdbb8d231c866fcd99c4fb5b6e0f9d9b066b59ab46a99ae469dc8ae139be46f350487125042706c1a460001a166798336f7999b6f61800018c63801cd5708e8f7226ea4ea8bca29250bc9d28988f8a8b0a2da9408d6f08bcd6224a82fa23e820a000151f23880003e8a27a337ccea3ee8d7a2448d8e4a1c7c8a21431a0c673c8ec677447a6af84ac6b33efc68f1a6cfa73b80f6b00006d71b2d06e8000db39aeef379afc1133e0d2233f5c0d73e6c6a733db9e59435ec91e33ae4de26b8cde0000f7e0bba4f650ec00054ae256358c90635b822e27188d63e5a2868b388ee8ad81fe3eb8f668b9a26e355823b864a65402ee21b3521948c4671bf34db9bed46c13e746ad9ad46b99aa522a9a74f9104e41213cd6109449269141b268500000cd19e466d3de40003d8426123021823935549b93dc62f193a542d8a4626127462c13e265018b6422d35b492935848f90be400008248e15474fa10000cdd89e4fb933a491135e4c044b187050b22819ca68299db23a9abb11f9aca12a9a3afbebe9a69abdaaee09b5a00041be6cab6ca0003cda6ba844a6bec88af82835afd69a9af9ab0879c515 147173205407 1 17 1
  | 11 => turn decX9 16 4 8 483 0x7d160e7339643d33b41a53575e75359421d7b34da509f4d453455b617dd40009161f2d772400088ecd750934d7d33f5fa591b5efd34b4d8d600b38a2a4881af07dc19d066e44f07d000004702a38000041047c05f04941ac01161ad928045b11601f1113013a0a16452117849d04dc1ee011c1aa91db8c2a01f726ddc1a233e9efa3388da276f027a7ca8d6b3568d5335c8d2a8345f42362a24d0869e63092a44d35080007b2a43a91a9fa2336cd120000255c70039aae11d45cf1379f5e7b3c56e0ffc59e4779f2f143938e46b9ade1179ac4483aa5512ba87400005df27b80007bf935e66f99d526f9af448f9c209438f8391f4790fcce7069ccee79d8d5f087cd66369decf351c27f6d80d170001f777cbe45b0001dca35de23a35f824f7e9ccff7bfe46f363cd2f66b33cb286bd92266759f7713d99bc0001f46a8f11c6105800017d91f66b192566b7045d16dca067c5c5864e9c4c7149a85d275c5e67b993766ab047710a4ca805b747dcccfb068cce37beddbe368df2b09ecd5b35a8d73354a0d034acd8b7d0c21b893824b7988d43913decb000246b90eccda7e8c000344c3ff4604304726aac4db1729eca7d683fb15a91db166c50a7ca91aa4e2845a6b6920a6b0c4aaa948000a1cc9ea1769efa00019ba4d6c9ba674923a6bc990c9630e 147173205407 7 (-11) (-11)
  | _ => blank
def bkX9 : Book := ⟨getRow decX9 wrX9 16,rfX9,cyX9⟩
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 4000 in
theorem tableX9 : Checked trX9 bkX9 440 := by
  have h0 := emptyBook trX9 bkX9
  have h1 : Checked trX9 bkX9 84 := extend (len:=84) h0 (by decide +kernel) rfl
  have h2 : Checked trX9 bkX9 168 := extend (len:=84) h1 (by decide +kernel) rfl
  have h3 : Checked trX9 bkX9 252 := extend (len:=84) h2 (by decide +kernel) rfl
  have h4 : Checked trX9 bkX9 336 := extend (len:=84) h3 (by decide +kernel) rfl
  have h5 : Checked trX9 bkX9 420 := extend (len:=84) h4 (by decide +kernel) rfl
  have h6 : Checked trX9 bkX9 440 := extend (len:=20) h5 (by decide +kernel) rfl
  exact h6
theorem closeX9 {S : Set Vec} (ctx : Context trX9 S) (x : Vec) (hx : trX9.t.b.alive S x) : False :=
  book_ok (n:=439) ctx tableX9 (by decide +kernel) x hx

/- 2 1 -5 11 23 -/
def trX10 : Trial := ⟨at21,grp21,165,12⟩
def decX10 (u : ℕ) := addDigit 0 (u/1%6) (addDigit 1 (u/6%7) (addDigit 2 (u/42%13) (addDigit 3 (u/546%25) (0))))
def wrX10 (i : ℕ) := read (if i<644 then 0x2820182b943f892e42800187f541f8929000017cc800004f2f60000f75ec0002dd51000074b940000d291278017bf93ff882c4276217ef93df8b44a2740145e13bf8a046272216f2139f8934a27001835d37f89266878aabc4a1c0aa6788694a88d21802aab68594a225a1422a88d242e1c18885b06f3c22cc17aa899485c5e4d7e24f0898c05ae44cfe29eb88c305a66227c1390884f24d70229a1347086684662235e10b1892b0658225a01941131f8972e258016b612ff8a7962560169692df8a83e21621383089d0450625001a1189380681c250218b712bf89a5e24e218a2129f89b5a24c217a6127f8b3f624a014b2125f8a1c024641b16889506b0a24601992123f896e62252195d88dd8610824201822921f892242400162a91ff8b46e23e0160091df8b44422121563087d04e0023a0135611bf8899c2194128e88dc848ea467e242a88d4043fe45fe27a708cc061aa457e24ae888c0610223001710113f88ff022e01629111f8b45c22c015ff10ff8b43221b0126308a486e9f437e20f7889c06a0742fe2bb20894868b7427e2570088c0610141fe2465088485267417e27d1087c84c0140fe21f38874049b5407e237e086c0498b3ffe23540864847e73f7e230f0849247bd216011a5cfbf8b1688496acd121002a89a8386a915a0c4aa0128296ac45a080aacd220e01c6c8f9f8878620c01c620f7f886b420761a940824869543d7e2be9881c868583cfe2b760814867b03c7e2b4c06af060a21a9c181e06f78525c1bfe146d07fc044943bfe2bd9064f84416191e10fb07ec8429c3b7e264b0752874461cbc1cdd073a872781d0c1c69879f062e21f4018990ebf88b0a1f2013788e9f889121d6a127207bc8499e39fe241b87b484488397e2a7707ac074e838fe264e07a487272387e2769879c86eac37fe2af0879486e82377e2ae6078c06c0c36fe25088748869421e0219890d9f8966e1de019698d7f896441dc218588d5f892fc1da018198d3f891581d8015840d1f8a62e1d60156f0cff8a48a1d4211940cdf8a9ca1d2011898cbf8afb21d0011400c9f8b0d81ce210f68c7f898661b1410a2872c04260317e279387240736830fe25f8871c870c8307e2955862325cee189c971186ec857301c2215c18bff89ec61b7215a206fc046202f7e2beb06f40447c2efe2bd606ec042ae2e7e27bc06e4042842dfe278786dc0425a2d7e279206d48745e2cfe22c886cc874342c7e231206c48723c2bfe270c86bc86e762b7e2ae786840664219f0196686ac056042afe298586a4055b02a7e291c869c852bc29fe21d7069485196297e21c2068c06e4b28fe2aa1068406641287e25b5067c0659927fe258b0674856ab277e2a7b866c8568126fe2a66866405531267e2b0a065c0548925fe2ae006548530f257e279c864c852bb24fe27f0864485195247e27fb06298509918e213fc48ff8a35e18c2137e48df8a11218a2135448bf8a20e8186a77da04329bd418621c2d889f8a526113a1be4044686f6618201a35887f8ad42117e1a208529066de138417fe85f405c34217e23cf04cd05aba17a214cb883f8879e178214b6881f8874a122a148c84838516017401c3507ff884f810141be105c406e341f7e2a5905bc86d621efe2acb05b406d0e1e7e2a3985ac86c901dfe20c903fc86c1216801a7c075f8ada816621a67073f8b06c16401a47871f8add21620198a86ff896081584196b043f864080d3418d8054105fc4152417d184db05f1c0f9217bc84e285e201582176886df894340e54173404c685c7c10741714841505bfe152216e006bf885461502168c069f884c81098129c04ce8494a14c01d1a867f898ba14a01cdb865f897e814801b4c863f8a8ce0d9a1aa484bc869c014401a1c061f89b300f3819e785040648017fe257183b68635a13e2189785df89b0613c0188285bf892a813621791039605b7a13821680059f886061360164b857f8b4f21312160c84cc05736157e294204c4052f214fe283104bc04482147e2bd784350442e0df01bb4037406ea60dd61b5584a406d2c13fe2a32049c06cae137e253103ad06c840e741af7048106a3812201a6e84bf8ae0812021a64049f8b07e11e01a2f847f8ad360eb01953039c8647a11161881044d061da0d7215f6045c04e7e117e229104548499210fe2420044c84914107e23e10444848c00ffe2415843c872660f7e276b04348716a0efe2760842c86eca0e7e2afc842486d7a0dfe2add041c061560d7e247a04140605a0cfe2450040c05fdc0c7e20e8840405f340bfe20be83fc05e8c0b7e20fd83f405e380afe209483ec85d120a7e254903e40597609fe2d2c03dc05826097e2d4103d48493808fe23ee83cc04422087e27d703c40437a07fe27ad03bc042d2077e27ec03b40427e06fe278303ac86a85067e257a83a486a3105fe25ce839c869dd057e25af0394061d304fe246f838c85729047e2a908384856ff03fe2a9b037c856d5037e2a8603748562d02fe2a51836c0506f027e276e036404ecb01fe2282035c84ea1017e286e835404ca900fe28e8034c04961007e238880e21730203785ca100ac170e002c05c0e00ca169a802cc5a0b80c81621c0344585d00e015fd002b8576b80b215c0a028856e3009e15b0e0274516e80d214398032c50bc01cc1747007405cf201c01724e07105c5481901705606505bcc024816eb206e05b2e81b016be806905a5201a0168ca08205a1302041677a08305956014c15fee054057490180158e00620560381e014d1005c052a681141406e0480506f82421751209285ce601c216c6007385a8f81d2169ea05b859c80172166a20898599381621657c062858e10176161e005e8582e820e15ba408685695020615982082855f781a61568e04585044015e151cc0478515f81de144040488502481ba1743a09085b9f024a16d0206885aa3003516a5606985a448036168dc089859878162164ce083858ff021a1628205d8586c017a1606000e8580a814e15cc405285707001115b3e05c856a8816e159fa00d85671002d1594600a855e8811a1575a04785578005924ea801589341019614a8e0648526f01e21464a0778517d800e1454200e8512681221415e0458502d80371748200e05cf681a6172ba00305c83002c171b806885c650039170e606485bfc002816f9606585bdc806726e2200bc5b7c801216dc801dc9b54007326c0000445ae9803716b2801889ac1002f167b605b859e4802f166e405c859b0000d165e800b8592600351641a003c58f1802226324019098b4002b16126004857e0808b25f0a054857b8002b15e5c00a4576d001315d60007c964880552575401dc95a0806b2526801b09470007b249b6016892390116141d6047850f380001417c00ec50d2800f14320000050350083242a80028900c806b26ec9020c9b68c04e26a5b01089a62404d265c30100995bc08c261a901649855403e25435021c9502c00c153b1003c54d740242523d024c947a40121513b01bc943b402b14fc1005093dcc05524e230080933f404a24c7f01f09315403914c25003452ca408824a3301449282401114907004c522cc006240af00189016c00e1735600405b3c001316ace0034591a000f16246004455e700121557a0030522b80281601800d0555b80381512a00b0508f003a16f0000d856f3802a14ce000b8522700361711c00e8599c802a15dea00b85447802a1688e00b85668000015334000053bc000424cd4000052ab000014668002c9113000826ef3002c9aabc00b2666b00249889c0001577700005088c0001402000005004c00000000 else 0x787e2000203f98002b87ee009ab1fa9be0abfea44daadfa8cf2b7fee006aabfab34aaa7ea99faa7fa9790b77ee0052a5faacdea8feaaaf2a1fa978aa7fea55a29dfa9124b6fee003a9bfaacd8a67eaa25297faa450a57ea88ba93faa00ca47ea669a8ffa8cdaa37ea114ad9fb8008a2fea99b289faa228a1fea779285fa9bc2a0fea5dfa81fa88909ffea08aa01f98001b5fee001e7dfa866d3d201b8b9dff8a9763d001b619ddf8aa729e84aa2b2785a99be9d8ea1162741a82369c94a3bd6d45b821e3c341aa90f1c15a3c7ffe6c244f048570c3bb4d5ae0f0c045fc76fe2c2b8f0404386767e27b30efc14dd67f7e672ea702a97849b94a223ed22b8206b40ce055c001adcde00067277ece8b8200b322e06b0ed4169fc7efe6925cecc169d27e7e696f4ec415d307dfe6a36cebc15d067d7e6a804ea606ed63a781b420e96057603a3815648ea40634e75fe22f58e9c0627c757e22b68e9405ce874fe24068e8c05c16747e23c78e8434a88b2fee00c4e7c24a349b7eaab340018d01b0005f3c7c0016cbd7000572b6e6a32b1349a0ca780a6632b122990ca77c2620ab3389802abbd25e5aaab09716a4460e0a2715e3818978b0e240714c38381b2d0e3086be238c017869cff88294385814c70e248524a737e21b60dff274dc380c9c260e1406bd672fe25178e0c0523e727e284aa5a4ab33e9612abbea5642a0059510a4ce40014f1410004f84ac0012ecfd00047517cdcf067a4375c19c98dbe858b6371a160e0dd4872f071fe27350dcc87176717e275f0dc406c8a70fe24fe0dbc06b10707e24deac8bb81dcb1aee04d2c4ab808cb0aae00e00010e2ac0003f8960000edb74000376b30d9404eea6ffe22898d6d0588c35d018ca8d8485b9e6f7e21608d7c14a877cfe65e8cd74848656efe22d00d6c0483b6e7e2c6f2522aa23ab00ae01eabe8b8044349896848d22272c634b09ad90d4c173bc7c7e62818d4414d2e7bfe67438d3c867146dfe2b658d3485c6a6d7e24ffa5002a68a9384a11aa4c1a8ce69280a228a483aacd1af1ee0262ba7b8158ae18e0410cfd16786341459cc8d0415cdc7b7e6a954cfc15c887afe6a9fccf484ec06cfe2c870cec046386c7e2bee0cbd0638a3334127c8cc53492032ec9c080cb52592832d899da0ccc062a66bfe22eb0cc4349e0adfee0364cbc0490e6b7e2373a4632845e9110a334eb42b81e8aca8e0214000cc4350002f373c000acda5000272eb40008cb830001f1bacc8c845786afe2a3c8c84044d06a7e2c0024232af069006aab08c74152867a7e689d4c660518a31809c008c6406aec69fe24e4a3e5a955b0001b5614c5405f52697e20c60c4c0530468fe28328c440602f687e245aa3c52a0248e8aa5572382aa4492f8098330c2c851de67fe21c80c228687630801cc699df887fe30621ab999bf883903040149d199f8a0ee30221d4c197f88bf430021576995f89e7e2fe2145b193f8882e2fc21931d91f899862fa2157658ff8aa968d96ab3923412a44a2f60138618df889d22f40116418bf8b0362dd21b630b69259882f0017d0189f883122ed01bfd8bb485a2461fe21368bac0701a617e215c0ba406c5460fe25370b9c06570607e25a00b94865465ffe25bc8b8c057005f7e297b0b8406df75efe2a6c8b7c856575e7e2a710b74055075dfe2ad58b6c047935d7e2c8ea325aa8a02d181ccb0b1a872d82c2a18720b2284e962d42137b973f8b29a2c0a11838b44069c65c7e2b7f0b3c844dc5bfe2a428b30875362cc018d516df88be82ca21ad616bf882ee2c821b9d569f884082c62197b567f8995c2c401946d65f896aa2c221537563f8a84a2c021204561f88c902be0184815ff891b22b7813668ab924ede2ba0138d95df889662af491958adc045ae56fe2bf28acb073b62b421c11159f8a6342b2215ab157f89fce2b0211cfd55f88b6a8c16a91722e5a99b22a8c19218aac85b0254fe21860a7484d642a801453951f8a0702a1e193c8a94058ce53fe2d020a8c1587a79fe64ed0a8405214537e28208a7c16dcd797e60a8ca740476952fe2c648a5305e56290091448a64064da527e25970a5a85aae296217fa147f8b474294015f4945f8b3608b16a09222a0a95628a16a08c22612a00628e0509c9e3f9a78b28b09d508a2c27518897eacd2ca20258da2880962c223fa9bd7285095978a14243d4887ea3beca00061fe) 34 (i%644)
def rfX10 (i : ℕ) :=
  if i<241 then read 0xfdbfdafd9fd8f58ef312a0890080baf03116f29248c9adb7cca08d008ee6ee912ad0900801308b00a1d902ce7008b242d4910ce6c33700a1d9034e78d3317604510ce74dfa10e80100800cdf210e075008d2208300a1d9038dec07b00a1d9a40df4da33ea115008012d9fa9a121148012daba0e07900809ada741ad650080961abcde009074d23d5b856065cb8006d5725ed29d1c0acd2f00ad51844098cc31d600908ccafcd31d6009038cafcaa06685526c00402b1d60099bcc9708b00a11502cc9c24b00a115030ca405b02ec692b800602b056be5c6c00600bc4210d038c5dc0f0521e1a4c00cc071d6009c34bef08700a035bfc0945cfbce25d0280a11db842075008b8a1231cabd500800c20312a081008b7abab12200902c01f3e3bba00915009bbb31da00902802311726e54dbc800605b26e5b1b680066c3122009074b2702b9ae00933cb07b3b12a1e100800c1c325e065b40006b6300a1d902400d08300aa49038b0cb5f00a1d913c670423b360090780ef80b00a04d178b1cb5b00a1d90409a805b1225a9b480b202f00a245b2c098b4f00a1d96c800eae30667b112000400b122ad51a4021af700a1d50409a82ab852aed02c006adb1d600930c00c26f116ae506400626f05eab920800612316e039acc67826f116abd2dc00626f852af102c006a9f04e00980409b00b3420299aca7900b076841114a81a8b116009084a16a9311614d32801325f78aaa902c0061c700aa4512800da4b10e0810080dea4f00a05111400f07b00a1d5a400e2a6f00a1d51bc00e00b082115a1c0e5a1b02634500800fa3f1de05110c00f08700a0351289ec08700a0351209e81cf05200997409b8db02611500800f8f703a0812240969b784a06d03800608700a0351388887db07276525c0e003704600981864300b08203971066900b1226b504c68100b1166b904c68971740207d00809a71b40a07d2180116f302683d1cc09a70703a0810086627775022b506c0067875161150680c973f1227e13080062637561157e80067a30621157c000650f77e0692b400625f27e55562400608718a1216a065082300a04503463c7f700a1d96d800f7fb00a0516d000f5377aa1212b400607700a72143010876f4fe0392b80dd0871821d569864812321a62157400606379a7c502800682f00a1d903063482b1921d503062c79351a2b51200b01df00a72943809412b4b600902802310f4aa00902802302b53a25d06000453f02a06126c0042bb02a06152400402b44a0096100975732ce1214dc00400b60e10d02c0bd00b61602945009918b00a04512037012300a4950403a004b3f21210080102171165fd00801202f03211519436a02f12a33900836217312a07900839a46b17211500801646f12a03900801647711603500801a47317e0350080960471166050080ca0470366010080964631220890080b202b3da08d1b009a02b11608d00835204b12a5f100801046710e3210080134ef05e20d2b80064cb0361152d400627b4ea55d62400625f0565c11b000602b0565b92b809e20b28262156c0062074e62b956800627720e5512b800618f47e00902c09719b48e00912001f03f2060095f809702f1fa00908835b5df00a04d1280ca5db00a04d10c0d31bb4b20091140231b34ae00902809b11700a4990403b032f00a03912038033300a03911437805b02e2e95a400605b02e11559c00602f00a49112001c02f00a48511401c4d725e55962400626f11662157800611726e5652d000603b12207157c0064d303a11507000611726e58107000606b03626d11400412f02a00908c09710f17600903401b2b71220550280041bb2f226d11400400b0921111d400d00b02e19511401d02f00a1d519001c00b02e10d24001d09300a11511800c00b02a1b511402102b00a25512002000b02a1151a002100b0820391d40e108300a1150380e834b00a11502400d1c300a1d502400d04b12231900801004b10e20d0080101f702e0890080961db15a07d00801122b10e03900801612315e07d0080111db18603500801a0531d212100800d11f02612100800f04703618100809a1ff03a08100809a02b10e08d00809e05b02e2b92e000628f1622b51200060571222f91a400602b0562b512000605702a2f52b80061a70621212b400618b2922b512000629f25e06903400612317a06903400603f11600932401203f1da00914801202f1220090880b702f1d60090880af08700a0351140d408700a03510c0d009300a1e512000c09300a1e111400c09300a1e912800c09300a1dd10c00c16b11600903801731300a05112000f11b00a05112800f1831d600903401b07f00a14912001307f00a22111401307f00a14d12801307f00a21d10c01328725e03906c00626f11603906c00612316e03906c00608700a03513409805b02e1212b400626f1162ed24800605b02e2b512000625f02e1912e400611700a04914c01208f00a0291200a427303a1212b400603b00a22d12001412300a02d0300c0 60 i else
  if i<258 then read 0xfd4008fc4fb4f9cf78f57f56006004f55f54b73ee65eb004691020ee83ea27abca07e00a097e76006004e8509488be7a0060040190f8097e6ec8c004e850940c3e7237cb3201d8a03b7d5d2b94e503d211cdebb2062c8233e364cda1464de2b607e7aeca7c9a38400401d100ca3c9ebe800401d3b0097c5e006004c4909490ea4225e0728125899e0a6d9517450251d56439ea0068df681018 72 (i-241) else
  if i<345 then read 0xf28324148120ec8ec0d08114d009985f83205ecc505e4962c788085dc95ac30804c705d8d98cf8b587b7984bdcb5468faf4980d6497ca34a302b41201d03087e81141cc3042b87e4c282dc2b4120188de82d871dde4d1c2b8d60bc8cb02b41202c8de0d90114ddc2c42b8d60eb87a0798120f4c1a426c114f4425c524eb4e3cdc82a8120790e3826c114d5425cdc0c1c2782084dc887a28a2426c6474d425c274204eb04d0f1863af1427026c62b76425c75ceace2c4c892c120c14e2826cb0a26825c9d4aa44b44b02541201d8db41a05a01d44ac4a825024cdb8490c0a1d848c4845c41d424424047c91c23c1781201d89144741141d4238174470ef023416c1201d8b34d8c1141d4da8230da446c46822c1201d8db49103ee1d490c228dacd88da02181201d8d9c214aca1d4bb8210dacef01f846042e1d88f0f00ccd1d48ecd481f41e87001e41201d8c901e05ad1d4c881dc6f8ee0128edc120d18184cd4772d4018017c10cee0128edc354d18ea8168114164cd0ea010c410128edc3cc4081581543c44001503f810cee0128edc5323f0e98d14114d388c4e9010c3e8128144120a988bca907a63e08b4a5410ce88128e80364cc81308ac7423d8cc012c10c3d012812440c3c811cd144043c01103b810cd78d70b04868860b70a78ac4098c9409485cf2424882c34fed8ed033879d828000d6460c00031c2187ad3189905f036f988f20d5c20c75474cf1090200026426c11474425c1dc4c04b826073c120f0811c26c11400025c7347300cc000640370eece7863ccc40980c4094e74eeadb8cd81201d890400043e1d48fc464dacd800000a80a4ee4878870350098cac094e84c9bc9fe738830b30b70bb35bcaf09b097e6fb64348b604d93440001c49d91c083c834e485fc32815cdcdc580009e4dd599c150a70e44c24dd8d58b507a800026cb221c025cdd0e40a5c9dc15c120bc400026cbf393425c4ece34c0c128e203e4d186d86d0a941ccad800010c1b8128e1c598ad4bb01b45911b01ac00010c000128ba8664198e18d1465cb2c19018c10c0001286a0a00138e10a8841c134698bfc10cb38db8000c1b1d8db42581141d4d50df97281b8720000bda1d8cdcbbcadc1d4db0df1daca043980f00000ecdf48909c4098cac094c48668b78b0c000660dec0e80e4098cac0940dc1705802b435dce857c0006317d8d1c2b87d4604820334120188818d10114d0c180600000978cf0b4c120314bd41e0114a6c0001dc800af0cb02b4120aec9547cc114000aa82b82c02bc53c2b4120ce47c47c0114538ce02b80001088a8b24690000b88a80104098cac09409fae4ca92b48a5ae00001e0114950b402b87b83683600b10000c0634ca4ca009862c0940bc1b85d42b44802f8000c6c1141b05cc2b82f42ec5b02b438d5a82e819466d0001902b8c68000390388380678670b80378098bec094c5c330000b5cb1332c160afc114c3481080c224140128b90684acc13c00067c6b0c046a810c6880cab1c0f86800f4000b14098bf40940d30002f02b45ea5c81a41a0114bcc5c02b85b86b81281781206b4ba0b98114a9c00017410c0002482b437c5a4b4859c1142e45942b82e000058c2b41205849702d411496ca682b8ab400054c2b4120ab0964a6011495c5442b820c0007f87f44e131011c11811430c9747f0a3c20071070c1201d8704a1c5611d41fc0008f40008d8a181201d811c1185491d46f06e86e0a101288d01204201608c8114a0c00041810c9f99fd1212b53017e18f81c57dd1c12fd2b964d26f9f49f07ee21b4eb28325f27f4e720f9ed6599e96510d98890d50c86490990d10951b834061c1209a433c0001141b06146109a051494c94844718850c26c11429c25c00029817000016c12028c50026c3a694425c93c4fc4a04989241201d84941941141d41909200001f00008e41201d81ec4581141d44508e04483b01003a88a03a00b20fc0000980ae0948980002b07b01201d053426c1141cc25c2ac52c51c2482a41202a051826c11478825c24000029478417812077c29026c61800025c1745084f428800039f77416026c11428425c76c2240001281c81204406c81c41141c01bc43810c4301286c01201a81a41a011442819c00010c2d05782b412057457056c1140001502b856814c5642b41202cc00055c1145585542b8550 144 (i-258) else
  read 0x90e689bc08c088f3cd30084080c40e64fd0f3807c078038fcc034fc802c074028d2ca4cfc0a2dc80be4c7cb68fbcabcd68070624620ab8fb806c038068034d2802cd24028cb8064854e60060fb0fac8509b884c9b4848e5c05ca23fa8fa4038fa003405802c054028f34f30e08050e04f989b0f9404cf90f8cf880489ccf84ef8a48038044034f8002c9ac028f7ca44e58844e54840e50040f74be0f70a40f6cf6803cf64c3c038e4c03403002cf60028024f5c00f00e020d2001c9a8018c38014e00013012011010c60dfca15f2ccb4e7fef4f5000d00c090b649bc08c088f246040840803305fc14c00007c0780385ec771d9865f074592978a4cb38050e044b44a024c04c91c17046c0489ccd88eea200038044a090007971f00281e8a444e200e020d2001c3a00186800140ec93a7ae011dce6786608880000c0880ee48604da00cc0c844e54430e500400006b8170a1041014c03c3e8140969e4c0340306bfe880280243d0e201c8e1c6c0ba8040000be016c8d015c14803c144b90ba46a098f03042fe80bd3024124a50e32020d2001c898018c38014c483b452a72e010c5cdfca15e740bce6c09c85c00d3f40000507204b049824804c23c2344680489ccda02087100380440341f879f9ac0287008d8000050cdc1a449448c04c914b34160048718d9c904704b110449c18f034d1ec028c90a44d500500004ac9b024404c238da890c048714bb88fc1fc0380443958ec02c45074bc886f07280500002509b047c04c470da42240489cc20c2048f4038044c451f402c44860a6f86e009083461008c08824060008408080ca705f8d5c07c078038c707690006d4074028d2c7f07e42fc2f45b8c682e0000ab47d4070568550ab820406c8950680342c002cd248167b80643047dc5cc5c0c7c594180a680000706245545442c406c03806844caa802cce0827b400641d0440ad41a81980401886b40004204083f003ca98acc92a13803403002ccc80280243c86d08441b4840194040cd4b981688c815400003ca90c3c560a888c0030ccc8acae9024118a9400e02010401c9a8018b140149c43c40120117a63780e40d40c8ca0c98350ac400d404a309f85d42f05b0b682dc58c58007057856454c20806c03806861a000b0053c028ca9064b2ba7402000001c9a8018bf40140e2013012011010bec0e06480c462c0ac0a0c945405d1 288 (i-345)
def cyX10 (i : ℕ) : Spin :=
  match i with
  | 0 => turn decX10 14 2 4 177 0x6580006500008880d80c90d40986480940d04a44a2058002b18ed3833870911013890eb0ff47b000488058000001fe1fd1384c40470460450c325d1fc00002722c0151b200024200023a3b2a90232de23aadc2dd230d94408 22558 3 (-2) (-4)
  | 1 => turn decX10 14 2 4 177 0x6580006500008880d80c90d40986480940d04b94a20446c80009080008e8ecaa408cb788eab70b748b8e5102c001fe1fd1384c40470460450c325d1fc00004402c000000ac63b4e0ce1c244404e243ac3fd1ec0011391600a 22558 (-3) 2 4
  | 2 => turn decX10 14 2 2 177 0x19349bc000001fb886d3aca0c97c9fd39c83dd5124812c884de0000011089be4164f64be9ae4ee40efce92408 82 1 (-2) 0
  | 3 => turn decX10 14 2 2 177 0x19349bc000001fb886d3aca0c97c9fd39c83dd7b24810c884de0000011089be4164f64be9ae4ee40efb992409 82 (-1) 2 0
  | 4 => turn decX10 14 2 2 177 0xad0481f80c007123e4701f70ae0bf32f62ca1400000024256a6123a222afd260a39afca57397b9650a 82 2 1 0
  | 5 => turn decX10 14 2 2 177 0xad0481f80c007123e4701f70ae0bf33202ca1600000024256a6123a222afd260a39afca5739909650b 82 (-2) (-1) 0
  | 6 => turn decX10 14 2 10 177 0xe40e20e019e19c2e00de0262fb02500015852c01422e0000005f690656ebae376b9e3665765ee425944861e87001e41201d80001e05ad1d40001dc6f815e060819762d815a1c6ad41740ca3368000c815c00056d41800177a56000202979a5817bb14b0ca01976800269e2400d8a2bdb2c6bcb0120012b6bbb00b862bb200081a8c00066e1972eb5ab38e2b75b32ef1930002bb0002bac2001ad70f18000ed8918f3b818f58000eb8efb7de3b24862445c000000bed20cadd75c6ed73c6ccaecbdc82128916000720710700cf0ce17006f01317d8128000ba996000 27388232878 (-4) (-9) (-3)
  | 7 => turn decX10 14 3 6 321 0x2cae9d00800000726a0062fd005038804c048044042fb03819203118b02b02800015017446eb502260000cca7c0540016040d4c300dc074a9c414af4accb040e45bcb1cb656d4bac5e54653f55c82e98034909108d341249089085821c4108132532907d31d3ed079035c515c70005a30757f900010ec4001d3ad95000010cd480edfa80c87180a809809008808070df6862b24856b16800050ae82a0927aa864819c0000ad4fec0c0018641ac0ec1bc82d53d59d5ec1cd60d63cb7edad6ccbcd75e7ee8ce999592021206906801181104910401081018806506486380f80f07d98a0068000b8c0e8b44000ff031c0a082 (-135542878) (-2) 0 3
  | 8 => turn decX10 14 3 5 321 0x152801c040208039350031628029388788024022f4c6f01c81a81900000006a158801a8085c18a2027dd3055c15cd595c7da691810710005556252c554503906d44d06902daa9826000065b411ca4e083187d3781583bade57b9ebe1981d83d83fcc58004cfe1b841843800415845847cdf8e18499eee58c2c46c09ebaa2bc0bc0ce30ea2d58f0fea4c0fc00055e32c5aee6c00010c65e10c6de11db4db8f2c61079604e05600005e06606e27725359f53607e7e6816846000d6e3160863363575ae8863a6a6aa8404 12862886 (-1) 6 0
  | 9 => turn decX10 14 3 5 321 0x116001c0415000381f803187002912002602487f5977001d142ac780000010e14f0a90b585d68a2027e11d15c92f95a55a95851890710002cd5752c9ab103906d44506902daed87d000065ae11e9ce0835278f1c1d83b817dab81baefbbd03d83faf98004f3d7f84184380019d845847cdf8e3849a18e58c2cf0c09df28f6c0bc0cd3344dd315accf8c0fc00100e83c59ea7c00010ecbd0ac6ce11c73da3f2c61022604e05600084806606ed36b1580f16e07f18e2a74860017c630608632633e35e37f5b6a01a8404 12862886 (-1) 6 0
  | 10 => turn decX10 14 3 5 321 0x152801c040208039350031628029388788024022f4c6f01c81a81900000006a158801a8086d28a2031d0440ad41a81980401886b40004204083f003ca98acc92a13803403002c0000280243c82780f0c381308d45757581901754546161f2b101f5490ab0000b54650005cd0cb0210db421369423265450e2a9b8c381d80aabd96f70c8f581e80ea6281fa67800020b0d800021822a0aa6f823824870982e287136840cc00104b55405c0d489c0dc074a8c58cc4caac0000e43054d58fcb2cb9cb8460cfbcaf42a485 12862886 1 (-6) 0
  | 11 => turn decX10 14 3 5 321 0x116001c0415000381f803187002912002602487f5977001d142ac780000010e14f0a90b586e78a203ad81bc1ac19c190040180be0000a401508c403c8b4c045896980340304270000280241102438f0c38131e11ed3e581901709b26635926201f1f12010000b350700054f5970210d92150e742323b450e2878a9381da0ead580b97780d81e9ded7c81fa79800020abf8000218228cea6f823824871997e287135c40cc0010fd5dc05c0d488c0dc075564594aec59c0000e4314b0cb54b4c5f4b943a4fc4b872a485 12862886 1 (-6) 0
  | 12 => turn decX10 14 3 6 321 0x27e68c4bc5756da56c5634b741c56055955e48255340e41b586c1a6c040000a54f419400043510006ba4a8600014615ec5e18ec961c77de0260240220201c202f7ee03735603e0000474ef6504aaaa1927fb0005a10775c5000037c533ef07b07f31f32732bc4308308782324b08b08f34334b093a6356480d184fc2ea1782d85b416e2c62c00382bc2b22a610403601c03430d00058029e0140000320c582820950974c2880018b82b992831afb838804c04804404005838006afd807a6a8088002ca69d870350226000ff40ecb40000b898a406c0f47dc63c0fc65464c10588504410c11449468411c1246955c52e980 (-135542878) (-2) 4 (-1)
  | 13 => turn decX10 14 3 4 321 0x50cdc1a449448c04c914b34160048718000904704b110449c18f034d1ec028c90a446b3172c00ef39b02b37a82d2524eb01b3af01d27313b27702f49f3b74dd42700042903129315700004d028055ca01400009426c11f01311c00008901227308308123d00e01131147d00b1121829be1b82f2454f206026137cb9036925d32e20000e2afac42ae20012ca7380da06a0d36632aa052f8a0cb9732d6a058b (-538622) 4 4 7
  | 14 => turn decX10 14 3 4 321 0x507204b049824804c23c2344680489cc0002087100380440341f879f9ac0287008d86dd172c03a713102b64282d01726501b26901d2751054ef02f4db1454a73c30004290313d11590000620280575401400012b26c09101308e0002430121c52ee23f07f00e0110e563b00b1141d2f221bc2f7854f2145839b79b9025cb8fb2da0000e2fb2ab2c4a0012ba7580da06a0d3583a52052a720cb2a326da058b (-538622) 4 4 7
  | 15 => turn decX10 14 3 8 321 0x7280500002509b047c04c4700002240489cc20c2048f4038044c451f402c44860a6f86e0896153c9000156a92830c28800426cdcbb6c9e82ea7693aa7281cbae81aceaa5382cb7b02ab9a8eed18aba45c000143370691251230132452cd0580121c60002411c12c441127063c0d347b00a32429134645cb199740ccf8c0552ad6640d406c0dc73f2cc000ae4c44afc0e40012e45d56959057cc614604ea51838e05172925100047d9b147104d2250009cd04920520d0398f5c4404502d1f560b4496e16f9816d43899560000302920004284dc42649e3b627602e27213a3ae01c4ea01a02c25302a37b8ee39a5620b2658144000697375235256454134586cd5c64126414002c41c16700114d323c40a47b691724726758a1a0cf976056f8f6672ae06e0d673c0de0012cec46ae60e6aff2e60016965d77cf906606616fcb9a30f 133491688322 (-8) (-8) 1
  | 16 => turn decX10 14 3 8 321 0xd500500004ac9b024404c23800090c048714bb88fc1fc0380443958ec02c45074bc886f08ab153c9000158bd0830c288003c2ca6944cda82ecee904a7481ca6881aa6481682ce4302a930ba6d526ba45c000141c812c12609201308f08d11a0122730000821c400e01100d07e1e7e6b00a1c0236350c5cb192a40cca74055a555840d406c0dc75f2bc000c4cab4fb40e40012dd8fc5cd90579c39d45ee3c1838e051d514ad0002459b123904d90d0007150498fdbb90391fd39404502d8ed74a4516f1c8982bd43899580000303d00004284a63c24da1444ee02e27410426801c26401a02c01602a643ba61305914b26581440012c5c849252648f41351a48d67341248240000e5c440d4115e787e40a66b6365c0730f58a1a0cf2a6056a77587a5606e0d675c0de0012beab6c4e0e6fb72de0005cf8ff79f90745c39ef389a30f 133491688322 (-8) (-8) 1
  | 17 => turn decX10 14 2 7 177 0x3345bc58600033000007407204c65604a06e28be40c21c846e6f6c003374766b76ef76c47576b4002e4d20001bad3ce0018b7b9c2be656bfe2a733f4e6000bd592006000128ba8664198000d1465cb2c19018c10caf58b18293758460b00049709100026513512f5534eb4ef840a209bac81ea800356ad4b09b7687089780037483b8201038182500007c9a30db0da15283995b00002199c612086 (-19000570) 7 0 (-3)
  | 18 => turn decX10 14 2 7 177 0x3908dcded80066e8ecd6eddeed88eaed680059fa4001c39c3ac00198c002c3eded9af2bc26c25c37e395247138182500007c9a30db0da15283995b0000219a6e1208126eb207aa000d5ab52c26dda1c225e000dd20a488043a64800090c9680060ad8593692e934d52ceaa0a650e1197f45c00066d99eeac4ac00064ecbc63c43cba524413bad3ce0018b7b9c2be656bfe2a733f4e6000c9292000 (-19000570) (-1) (-4) (-5)
  | 19 => turn decX10 14 2 7 177 0x5021cc0780000760004484e204c65604a624425640c236e6ce70680036d4764454967544755ca4003291200013b438e00068e9b56c66976cf07e38706e00023c920060001286a0a00138000a8841c134698bfc10c48f8b18293708b3c90001550910006e56ab12f60f6e11bc840a209bafc6f1800057848a97a77a4d89780013b9b2e20102370250000b315a9760368b223603580002197a412086 (-19000570) 7 0 (-3)
  | 20 => turn decX10 14 2 7 177 0x6dcd9ce0d0006da8ec88a92cea88eab9480062824001e71e24c0003bc0003cce6e81f2bc26c25f12d6c924712370250000b315a9760368b2236035800021984c1208126ebf1bc600015e122a5e9de93625e0004ee68208043ee48000909548003c888a93692eeaae0eee0d3d650e1107ea2c0004ee80da8c4ac001a6c4deffc43e53d244133b438e00068e9b56c66976cf07e38706e0002f992000 (-19000570) (-1) (-4) (-5)
  | 21 => turn decX10 14 3 10 321 0x29438c80834800722600630e0053120ed14a9cb80431737f28540002f0000272170034fd0adb1841184b0aa0000c2a3bc7a52aa2a9eb36a0bb4ba4f2502c66000e3fc5acde0b20520aa972eaaa8aaa405a4fbd702b077c0bbdf03780b03b07b07f993000e67c4308308781b00008b08f33fe6b09339ecb14636c3645d842070c0200c25d00005200ac00001e45e09e70a70801a01801609801401208e39d07981c098f480000a80c9af79380d850a5ac0f8fa90485385ca848001aeb94810b9590cb03a11922e5470bc674a3a4204313203b87203389202aa5676a022e5fbfb8ba00142800017b0ba13a7ea0186968e289854c24060000e3c51c5142949b44f4a5c05c280278000632e2c71e05866e0540287544b85d8142425eb52703b0155ef60540501b03d01d4c903f73300004162140d04304500019f047049735186850835b25b66106ec4107866e846169040000005662f40f78544f40d78440b40c40a44c4474095f3b38d0c7a604e056000d7806606fc9f2d42867d607e29e8274262e6d76000087ca6867caf08f81e7f4a8304 (-8327544868702) 14 9 3
  | 22 => turn decX10 14 3 10 321 0x22e2db0082e200726a00603d00537d14480490dc0419c37b03600018d00021e2dc2eb0030bd718411c82a5a0000c30a383aa125330929fa0bbc6a40b44407200006b54b91e0b28f60aae629829cdaa405313317598077664987037c7b35407b07f31b000c5b32f083087d3300008b08f9a73470933944b14672c21c72a4200c60200be5f000020c1fc00001e52a3544e95fe3ad0182910963ff8121dc382c7981c098498002f440c90b5a8a636e4ae980f85185785285ba348002f8aea810b879b0b8887292825470b6db17371204335203a1ea033bea02a026a2602286dbdace20001b2000c6b6e30f201b75a7148e28952ce40060000c1c8502985084fc848e3405ca23204000038aa4034058c8e05447a4c07305649424218b18903b2cccc3332e3d01b03d1aa98d03f62d0000411976990430450004d30470491a318bc508350e7966107954104636f845f5064000000fe69540f674daa5d6eff548c0c5ff84b4ee4095e1538d0c24e04f7a0000858067318d4774f72628e07e2962bf1a62df7c6000087756d87c3e397c4681ea8304 (-8327544868702) 14 9 3
  | 23 => turn decX10 14 3 10 321 0x29438c80834800722600630e0053120ed14a9cb80431737f28540002f0000272170034fd0f1f184287a604e056000d7806606fc9f2d42867d607e29e8274262e6d76000087ca6867caf08f81f6e2a830811f02702b13302f033037e13e1713f8bf03f00015ba43000ba3187043e1b843bb36cb6db53fcb205d27deb81583be05def81bc0581d83d83fcc9800733e21841843c0d80004584799ff35849b68e58a09d592e81580a81699b38b9c700018c0a089ea97817a6d93d9458a5b8f947818800215b09877e3c20fc674a3a4204313203b87203389202aa5676a022e5fbfb8ba00142800017b0ba13a7ea0188b88e2950263d200002a0326bde4e03614296b03e3ea41214e172a120006bae52042e56432c0e846c02951c481308f09901501901770901b09f70b01f45f0ad0000005210c35d170d0215d942136d3652de05122af5a9381d80aaf7b02a0280d81e80ea6481fb99800020b10a068218228000cf823824b9a990028406976eae0560aecda0b6e3bc5ec620004f65060bf4be9ef36e52ea2ea3fc7e0000c784f0ae4bb9c186 (-8327544868702) (-14) (-9) (-3)
  | 24 => turn decX10 14 3 10 321 0x22e2db0082e200726a00603d00537d14480490dc0419c37b03600018d00021e2dc2eb003101b1842824e04f7a0000858067318d4774f72628e07e2962bf1a62df7c6000087756d87c3e397c4770ca83083bb0277fc12f521033759bff9d16aba5703f0003fb41b000be317f04318f843e5743be5b4ebcb20598998bacc03bb324c381be3d9aa03d83f98d80062d997841843e99800045847cd39a3849b63a58a09309cc81591e016b232a980d80000ea88481b8d81793fa128a6942b07a1481880014bb9086d63c20f6db17371204335203a1ea033bea02a026a2602286dbdace20001b2000c6b6e30f201b75a9368e295026126000bd103242d6a298db92ba603e14615e14a16e8d2000be2baa042e1e6c2e221cac17951c48131dd0973fe8192905ff3ac3554e801f52b1fd00000020d0bf5f10c702172b42172d21d2b4051228c58c481d96666199971e80d81e8d54c681fb168000208cbb4c8218228002698238248d1992a28406e669868f20af91a0b606f54e07600040f4400bfc6f0969fea165370a783e0000c7c86a5e4679c186 (-8327544868702) (-14) (-9) (-3)
  | 25 => turn decX10 14 2 10 177 0x36000002a02900021e21c0d402632b0253a109df28709b720002439b320a3b287e0011fa3abb5a8cad399420b00024882c34fed8ed033879d828000d6460caa90b08108b93788f800091b9f931a5d92f80039bb99e7964042045c9bc69c00048de6de8faec97c00149fadca1f20204000638430f5a631320be06df310001ab8418d1e16105000ccf1da8f246242c0001fa1d68ee1f6d4aaf30b142e63b1ff3d8001b9b2180006786384d84bf3bcf0a40a1c9b8458000998002401d59d39d1897930877b49c2470c9a3d62c760004e2000c544da4baecbd5aebaa3690307 49706314322 (-8) (-3) 9
  | 26 => turn decX10 14 2 10 177 0x10f076a41b3684880036e875a3fb6b9199cde2c50a6a70e70f600014e156001b0795e13612fd0f6f59028726e629000272000638eb24d276625eeae75e8e3091c33a6baac8180013280008a93692eba2a608ee86ba40c1c330001900dc00039e18f33102603102539d1045287083f200085e8c31e23b39980011da3aa3eba925c29420b00031c2187ad3189905f036f988000d5c20c6ed8b08108b9378d3800091bcdbd1f5d92f800293f5b92464042045c9bc47c00048dcfc98d2ec97c001cddccf4c72020400049105869fdb1da0670f3b050001ac8c1949516105 49706314322 4 11 7
  | _ => blank
def bkX10 : Book := ⟨getRow decX10 wrX10 14,rfX10,cyX10⟩
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 4000 in
theorem tableX10 : Checked trX10 bkX10 1016 := by
  have h0 := emptyBook trX10 bkX10
  have h1 : Checked trX10 bkX10 84 := extend (len:=84) h0 (by decide +kernel) rfl
  have h2 : Checked trX10 bkX10 168 := extend (len:=84) h1 (by decide +kernel) rfl
  have h3 : Checked trX10 bkX10 252 := extend (len:=84) h2 (by decide +kernel) rfl
  have h4 : Checked trX10 bkX10 336 := extend (len:=84) h3 (by decide +kernel) rfl
  have h5 : Checked trX10 bkX10 420 := extend (len:=84) h4 (by decide +kernel) rfl
  have h6 : Checked trX10 bkX10 504 := extend (len:=84) h5 (by decide +kernel) rfl
  have h7 : Checked trX10 bkX10 588 := extend (len:=84) h6 (by decide +kernel) rfl
  have h8 : Checked trX10 bkX10 672 := extend (len:=84) h7 (by decide +kernel) rfl
  have h9 : Checked trX10 bkX10 756 := extend (len:=84) h8 (by decide +kernel) rfl
  have h10 : Checked trX10 bkX10 840 := extend (len:=84) h9 (by decide +kernel) rfl
  have h11 : Checked trX10 bkX10 924 := extend (len:=84) h10 (by decide +kernel) rfl
  have h12 : Checked trX10 bkX10 1008 := extend (len:=84) h11 (by decide +kernel) rfl
  have h13 : Checked trX10 bkX10 1016 := extend (len:=8) h12 (by decide +kernel) rfl
  exact h13
theorem closeX10 {S : Set Vec} (ctx : Context trX10 S) (x : Vec) (hx : trX10.t.b.alive S x) : False :=
  book_ok (n:=1015) ctx tableX10 (by decide +kernel) x hx

/- 1 1 -3 11 -31 -/
def trX11 : Trial := ⟨at11,grp11,293,13⟩
def decX11 (u : ℕ) := addDigit 0 (u/1%13) (addDigit 1 (u/13%5) (addDigit 2 (u/65%13) (addDigit 4 (u/845%33) (0))))
def wrX11 (i : ℕ) := read 0x1dfc400012ff900012cfcd574d2bf555ed2bfcd4a1927f552ba48fd54a80abf3420547fd5087ca7f3318446fd4c6e117f5319e28fcc9e749ff3245044fd492110ff5247726fcc840d0bf5213741fd484a903f5211d25fcc76d893f313cf3ffd4500c8ff310823efd442a48bf30d353dfd435a4f3f50d5c3bfd4353c87f309e83afd4283c83f3034e39fd40e08e3f503680005664f80013857000046b8c4000f884b0003634bc000b957f99002670073f130f49780370486ff1531437214ac78d8555c87352558cee48b098bc8bd42b7a618e4af6f91802c5dc6bf1187a9000af28c7ff33cf98a742f7a22e60bd9a8d00afa787bf318ad8b843439867f113c18a043793863f128ee888139610d3f5668885a93ad3a1a04ec9333194e0e0c8555fd431215a7540009e8d10001fa4480005ece10000f730400019f97301d4ac44bc8538522e055234cb41548c6614825f15338098c97b002693c5ff12f88666c2b0892860ab9378002b25c5bf149af76842b77057f10dea50002bbb57320afe452a02c4a5cb00b16a14fc461b55a20b8d468042eb7121a0bb1d65242e901b900bd5913fc57b09a0c0bd0b66b02f7396300cb9e532032a355a10ca3f4a3032b0522c0cb436780343644bf10b1f66003456c47f10a5c64843477443f112555930369618900dbde0ffc554a58300dc600efc54f917d10da3e0dfc415895190dac04b3836c057100dd230cfc4f93d6b00df2b0bfc4f8395120dfad588038ae42bf128384cb038be95910e1dc09fc555752640e6475400392d023f11ec65280393d41ff1200b51003a54c1bf138b94f8039dc817f139d74e043a0d413f132d54c843a3e00ff133574b003a9280bf14ec349803b01007f14de648003b11403f14ea922d0a652c91429a0e4578a60e804c298e31d20aae806e82ada84218ab36008a2adf60ba0ac2d009a2b0c10c60ac4d8a342aee001f0abff89a42b0663ca0aed780be2b9221e78ae6f87ce2ba810ee0afaac06c2bbed1850af4600302be360c78af2243ae2bd4c0bb8af6340522bdf53120b2d74c442ca4c2ed0b2b38c142cb9102e8b2eac07c2c9a32bf8b2a000402cae82898b3f889c62d1680280b481005e2d03d0761344682264d19c09d93707c09c2d9a2093136b340542db2801c0b6da45ee2dbc4059937db00ac2dd712330b7a3c0602deb603f137c447382e0701b60b83c819a4e19b0240b880c0822e2440521390fc0562e3890621394d80402e5d20771398e81ba4e70a08a939e3007a2e96000e8b9f682324e87604993a2dc27a4ea571020a06ec1744ec5f07d93b280374282710d98a0ac819c4ecd40000a01080ca4809d0238baa940002814605713ad040be2eb680278baea40dc483270220b57ac0bc2c2370138afba80362b4f601e0a77380a4290a70110a356808c28a1a0258a1b00000280400000a69a40002c5520000b2fb000000000 34 i
def rfX11 (i : ℕ) :=
  if i<30 then read 0xb71db8adcf6ecb775b96dcd6efb76db92dc36e0030356c0c858412bc3943ccdef0374450482810025bde803e06f0e3c364386f57022819c3f206384508cd9bf0140368a340ca15f762c0000c41b003007880c80a75bf091607624f037034d5720b312535a84a406f042b6d41d105f0f6819c2240631251a0c4a406f07e86742907470f6819c2440633dd08a8b9418c0df05543fc29716e9bd037260003005480c84f40e388b438629e03713303f251812509ec4a406f0239ba403c6460f6819c09206305886ec1a23ec28307f4a761bf0530e509624500300f080c809f0df0dc43fc49603702ec3720cb030056c0c809f27b8a6499c23703702eca320cb14586c847437406686d415a2070b292401343c80dd04e43fe61403684080ca12c0de9c000c418802588cc03e2040368a340ca15f02286d00c41b00d981e436e06f01304380860e4102819c0a206307087e823223403687040ca1c60470a600c4158070808c2321dc03680d40ca05704718700c4690019986805424c0369a540ca1d702e89100c41e002587e803e06f14f870445c1c6022819c2a206306c08a811206f0df05543fc29708f019c37206306c06ec11206f33707f44d61bf08f019cd92063011164c06e24c0369f640ca2fe02a89100c41e0030152c0c816410320e436c34603708e036228812503c44a406f02b04c806c1440f6819c04206314583c447406f02b04c806c1440b2819c04206339507e82f406f14f870445c1c62ee819c2a206303006c80c815c3fb86d45962070370a30b422300301dcc0c803c12ba3543cc8860370130482018 156 i else
  if i<45 then read 0x41c462d60063b404282cd00637e43f82c70063b04038ebe00638084b80256063ad45640226063ab05522a6006307dbfe21a0063a744ac0136063059d2e2170063a4451c28b0063065d0a25900639fc050e7c00630b208920c8ad403026ca0e4232 52 (i-30) else
  if i<75 then read 0xa805613c02d816026c14201b017806e03c12f1874086031017012408c05101b088006e1300a010a805603101704a824803a0c180d006e03c01f80a80560be0d402ec34a0c101b06ac27f43c01f82c84e5e7525a812408c05112fd8c806e0b801f80a80560ac0ce02a432c0af01b068806e03c01f874839e0fa07b812408c051130575406e0fd01f8400494045024041820624d01b014806e1d801f837c4701bd11d812408c05101b038827e4e501f837c1d004502408f81a62440c1c14806e0e501f80a80560d906b06d01a60dc01b06dc2a043c0bfb1b40d414e038012408c05101b055006e07301f85982c004502401f00f208201b014806e08501f89884d9e6f24e812408c0510d012803268a301f829830e045024026831a19001b014833c4a30ca60a805617804e826812e1810c965ec06e03c0cfd2502d2045024022c2de09101b01483779750ed146c3e011508f012408c05101b07cc24f9f60ad20a805611513d09d84d0118096e94c48e03c01f842049e10e000012408c05101b07a42b691109460a8056087045023445600001b024006e03c01f85580d8000112812408c0510dd21d43b847201f818028e20d108012408c05101b018c06e06601f80a805620507506fc0000ed0ad63c024e83c01f80a805607803d85700fc0000edd81f06e03c0dce82809604e000012408c0510beb0e406e0540a8d4203ba04502400002161e3097614806e1e601f83cc3841c5000012408c05101b03c006e1c8096a30c3600cf05d012408c05101b030006e0000c2c30c18c045024032435a0cc0a911482fdc0001f8 156 (i-45) else
  read 0xb505b42a114d8a2452a2d91698b140062cb0030b2800e2b015200105882b915e0aec5702af15180245062a014d0a5051000a1410 416 (i-75)
def cyX11 (i : ℕ) : Spin :=
  match i with
  | 0 => turn decX11 15 2 4 190 0xa80560000e003ac0000f109323b82b383c01f83f2e48c2448a1c100027f830a1b50b6800042a97d1168a6587d922066e6878c37400076e00007e6ae31ed8f0c2b41531e5c40c2046c29f41f800101eecf103000037c8270e3893a72490206 23618 (-13) (-13) 4
  | 1 => turn decX11 15 2 4 190 0x1ee87042c2dc81fabb9d5ca0000aa879478a000b9822001048a1c100027f830a1b50b6800042a97d1168a657db1220a3bd80003cc1563c99d8d2680000ff058d596e0b3ada5081046c29f41f800101eecf103000037c8270e3893a6a290200 23618 7 16 7
  | 2 => turn decX11 15 2 6 190 0x9604e000012408c0510beb0e406e0540a8dd9c25900039c276153000051c2535f688ed52c25e0e18001f929000324611100004740f605702c820400006f08b81c42a1e48608de27390001a444622490d88a2584c0000fc9c85c849210239107e8000c2714506c84962333490000e746f26b704840838a45d0de800040a1650ae87b48ea0002229236cf99010b (-754222) (-1) 4 13
  | 3 => turn decX11 15 2 4 190 0x18028e000000012408c05101b018c06e06601f8d2244902156036000000004902301443748750ee11c807e32c21240a37c0001bd000012408c05101b038827e4e501f848045102c000ad100024f44721b51288a3508a88d43abd374c016489 23618 (-13) (-8) (-11)
  | 4 => turn decX11 15 2 4 190 0x18028e000000012408c05101b018c06e06601f8d1a249029080000438000049023014406c1e90ada44425196f49440b00028000001fd11c86d44a228d3809cc5be271934905922556036000000004902301443748750ee11c807e32e292408 23618 13 8 11
  | 5 => turn decX11 15 2 2 190 0x67b093593e000102cc5400051d276941446a29d2afe40a2053622e28b00009fc4e664a00003fd30e67f891862190205 158 2 4 (-1)
  | 6 => turn decX11 15 2 2 190 0x143c4ae29698f949c40c00067808fd94a4f71a5e5881053622e28b00009fc4e664a00003fd30e67f891859f9020b 158 (-2) (-1) (-4)
  | 7 => turn decX11 15 2 2 190 0x97d893437a00010296540005c52d6c65446a29d109640a2053622e2df000231c5a60db00003fc58e978091aa7090205 158 2 4 (-1)
  | 8 => turn decX11 15 2 2 190 0x467c4ae2962cf973c40c00098108fc38e5b75c625881053622e2df000231c5a60db00003fc58e978091a9ee9020b 158 (-2) (-1) (-4)
  | 9 => turn decX11 15 2 4 190 0xa805611500000004d0118096e94c48e03c01f80ae040e0c3f61e34b2a2ee467293451800000133b0ad054eb84881860ac85440008a99a080012d88c191cca643f21e110e048c292c20000ff858a46e8a794b80003ce15745fccfe91394207 (-9118) (-1) (-1) (-2)
  | 10 => turn decX11 15 2 4 190 0xa80562670000000228252123045c25983c01f8327c40e0c3f61e391d4a692de8c29a100000008aa0ad054f56b881860ac854400133945080024632914b222e43f21e1387c48c2a4840000ff85892ef34a46500003ce15795122ca27994207 (-9118) (-1) (-1) (-2)
  | _ => blank
def bkX11 : Book := ⟨getRow decX11 wrX11 15,rfX11,cyX11⟩
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 4000 in
theorem tableX11 : Checked trX11 bkX11 246 := by
  have h0 := emptyBook trX11 bkX11
  have h1 : Checked trX11 bkX11 84 := extend (len:=84) h0 (by decide +kernel) rfl
  have h2 : Checked trX11 bkX11 168 := extend (len:=84) h1 (by decide +kernel) rfl
  have h3 : Checked trX11 bkX11 246 := extend (len:=78) h2 (by decide +kernel) rfl
  exact h3
theorem closeX11 {S : Set Vec} (ctx : Context trX11 S) (x : Vec) (hx : trX11.t.b.alive S x) : False :=
  book_ok (n:=245) ctx tableX11 (by decide +kernel) x hx

/- 2 2 -5 -11 23 41 -/
def trX12 : Trial := ⟨at22,grp22,2197,12⟩
def decX12 (u : ℕ) := addDigit 0 (u/1%3) (addDigit 1 (u/3%7) (addDigit 2 (u/21%13) (addDigit 3 (u/273%25) (addDigit 3 (u/6825%25) (addDigit 5 (u/170625%43) (0))))))
def wrX12 (i : ℕ) := read (if i<521 then 0x9c78d260001fa08c400005eabd910000f1eacec00018eb17e3c1ab764a00f32a87a7df3d02b6bdeacf0ca8a420c3c72b22f7e8eeaa99e0e83bc2b4c9efcf2aab3e9b33e7ab95e878f7eae0451c3d32b8b09f8f6cadd8d7c3e12b32abacf50ad715823dd2b32adfaca2b026faab14ac099c8ac28b0141dfafa2c09ce6ab88b0167efad86c050eb6b08b027370ab86c09a31aaa9b014383a9a6c09bbb6a22b0149aaa74ac05048a9a3b011287a56ec0a1ad2900b011176a392c03e26e888b026662a17ac0359ee824b012e929f0ec03694e7a0b008a589d46c06050a719b017adc9b72c022768cc2aed3186308ab4c9524ec86853f7d2afdd76ea5ca4675dc20e332abb4972cea86b18541282dd621810cb2aed31323a41a5e1e789d675b203132eabb09a60c5cac78f4839c1a1f4d109bf75886012515d62319cbcea8a42f333cabbf2e24e486c659dc242dc3e7fecd02aefc1f038c1b6249488cb73177f7338abbf2d28e186db384f2259c5dbab8ceaaeea2d43801b42db5485770f9fa4310aa19d890c3eacb71143781b8bdc4c80e71ca43e336ab472098dc8682b48f1f5dd57ac5cc4eac9f7923142a677188da86db295e1efdd8bc014746762f77c32aaa0e4c70d886d0ce481c59db56530c60a9845042f7ab85fbccd6868a76861b29d76ebacbd6ae12ef83541b2e1ae4694724741833f2b1b57ccc30ab057ee34c1b0ef47864a76abef230a2ac01fccd186d5ef2e18fdd2e04945c474b867a335aa2165766a8b016843997ac059442628b015c8897a2c099b3a5a8b015c34956ac01466a502b01649293a6c0527a64a9b00f38891a6c09a21e429b00f3498f06c0144c6397b0180b28d5ec059826317b017e908b5ec058f9e298b017b5d8962c0582d2218b01782a8762c05760619bb02815f857ac02f09a11bb00a17d8322c09aede080b00f6798122c0284a6024b0167177f92c058f91f9ab0160b17d1ac05df4df06b00bd347b1ec028a2de87b006d39791ac05db09e06b00bc23771ec0285e9d87b006c287546c05f3f9d11b012d03730ac02fcb0a322e06e0e28e8b627a2ca4a2aef67b24a12538390a022e0629216e8abbaf0826229a09dd2648a538b1ca42287e8ec27e8b6cb988a12287de420e08b817c4456a2d88f8e0d00b430d342c02ce1c002868b239bf83502b186432628b1931f43202aedef627c8a5354a42922ed59fd0d60b42de482a82c3b1fc0920af9f3e83a02976f6b0ef0b6cb7fc94a2c8f37625e8afa54b498229a166419c8a685dd431e2db23552388b8154cc96a2db2cfd2408a15097090a2c664b02328b19681895a2c8e73d2208af9f6dc5ee2aedd911718a5dc0646bc2eac25b2248b621b0462a2ce1bac2268b0ec6a08aa2b178211828a53525865628536920e00b81b6042e02d0ce7b0ea0ac641bc6a22aef5ee0bc12c617503284aeeb5309e8a68257c3202d0bf8d09693239a002e82aee6ac0c20a5de1dc27a2be7f4c1f20bb59dac9622be8a050f8138160f07782c64f320ec12fa25207902b17b2a0a613aafc343c84e05ea20e213623c7c2ea2d5eab117a0b045aa43782be860617a8a14d55c6d62c8f2fe1b78a53b29468e49778470f70a5dedac292294dda21800a6830f86522c8e95f0c30a6857b05fe4e054ca18d936c8bec2622d350300a48b2e02b436029a12b31c80a1f3ea02422829a911ab8a15367c6be2c6587d1800b76e8d08482c655440da0ac604f02942aedd2817a8a9c367c6f64976fbf1718a14fac466e4ed5a6011e0baafb382782e2ef361818b6214e069e4c64ef317b0b0ec4c06a62b17adc13a0a5dc73063e294d7510980a48e65c24028a6a142168b8bbfc03682ddc8bf17a0b6c818484a2d0c49a0918a0aa5c07f04e0634c16e8b6cb63482a2d0c4460d80a0aa4707e22d5f94809e8a9c39347ca2d5f3f31e08afa08dc60028535c01ec8a0a828036a2ed68250d88a6860145ba2ed67c51f48b2e3d101b869a17a50b80bb592487a22c12150176934d43a86d02d0b87f18693386fa06062c11f221e48bb57d245902d5ed811de8b42eef81826be7ef81ae0a0a75846e22ed59a00c80b6ca9683d82d5f5581b48b2e2d506da2a727341968a9c51ac67a282a26e1aa8b433d1062229770101a88b76ed082462ce1b881848b045c3c60a2be7c8e18e8a9c3ab4692297756518a8a14d5e031a2ed62d01640b8be3302962d5eab70988b4da2a024429a11930cc8b57d11c37a2d359c609f8b2e249830a29a12b01800a0acc245ee2e05b0c1948b2e1c4011c6c8e7430ee0bb569205682e2f04413b0b42fd386562c8efcb176125de0bc3a82d5ebbf03b9b4d451c60629a0a1c1148baafb2c46a2ddba461810b4d5a1c5c22d0bc121810b386cd01446c8ec981800b0ec49c5ee2c116af09f8af9f0b80002b9471717a8ac5de804422a70db10000a8762384d829a0f7d09e8a53505429028a6a1100c1a14d4900904829b9309f0b8bf4103dc2ddc80b0df0b4d781c3d42b186370c10b0efef80944ddc2ad09e8b6cad7c3442c3bd9c0fd0ac603882422c8e6da09f8b76fde835c2c3b7360950a48e9382d04d355220cf0b195d803c42d3596f0930a53533c2422db23e80ab0a1f41283362ddc91c0c78b23d4503862c65af30b98a29e5702844c653850cb1229c7b82642e2f1490bb8b76f11c36c2ddc0f40a50b23a0fc3964ed5b560a79357b3343bc2c8ea6a1290a538d804762aede9612512536fc82ec2923fee1238b19347c3924923dd51151229adfc4444ed5aa509f8baafc4c40c2e2f0a10910b81543c4146ddbba808d936c80582642d8858c1011357b0702942d3508a097132e04404246c8e7a01038b19371c4062c3b18d09712bb7cf829e4a70e020910a29b09c2ee287cfed0421bab368428c2e2fe540c38b6250683262b1868b0910bab18843a64e2f6dd01e1ac5fc501506a71cbd0990b6229e02684a719540918bab0ffc2ec2ddba640d98b62328c2ee2ce1b280d58b0ee26c2442b17ce90bb0a9c541c0286ed59730269357e64013e4cb8f8c0d50a29ba20266287de7208c13b593bc33c28a75ff0ba0a1f6cfc2662ed60a209a138bcdd02962e05c1d0a50b57c8640264d350600990b2e20542d648a71bb09b93b57a242324eac2f70000ba090a42962e059fb09a9376f9c827c2db1fe308c136225c02642d0b5df0980b387d8c2442c8e65c00713192f6c23c2c3b5680a50af9f0880002b6ac960900ac5ef600aa6aee1600000ab10a480984a711d40918a87625c00029ca38c002925dba4c024494d4480071248e71c00028d04860241229bd680084829a8b0288a002df406028007480268a00145c058280041504f0a002ca41ba2800a270488a00245809028007870288a00159409228019a80268a003bf80e82800b0e01e920023b00aa48006ca04f8a0037cc0a02800bcb04b120022b40b0280068b0540a0011a413828002320608a006988090280194505c8a001cc013a28001cf0508a0063f41322800f640488a0023f813c28005bf0448a000a6009428019ae0000a0048880a62800f0400212002f200962800ac00270a001e34024480056b0240a000d00034680024401d0a003ed40842800d930268a0020d4064280072d0150a000ba409c2800e470298a0034d807e4800c2e02b120023ec096280039d0278a00624400028016660000a005110000280100000f9a0038980204800d0c0021200268c01c48008c800712001a9802048003730079200098802648001510060a00033402228000790080a00013c01a280003a0068a00013000028000e80000a00025000c480001f0000a0000100000000000 else 0xfc400000037f300000116fd4000041c9670000e27131c003afdc0b7000daedcfec09cb75bc87000a7bdbfec05299db8070001f3dafec03c791b56700008e6c31c0039adacb7000d5ad9fec09ca25a8270003c1d8fec09a3c35ffb015e566959c000191a0c7000e41672dc0034c35bfb02725fd5fec059f1598870009fd6509c000e5f53fb015e2c6459c0000958cb7000cf1d3fec09c88188870009be6109c000d618007000136d2fec09999747fb00f12715fd40000357cd70000ca5e31c003a9f43fb0183e55d25c002dd17077000952cffec044fb16c4700061fcefec0442e737fb00db675a05c000bb333fb010d86cbfec0360d165770000765825c002c832bfb028af85719c001fb727fb0287c55615c001b7323fb00c17b5501c00061d51670000225321c0026ed48770008aac7fec09b76544570006885001c0004cf1bfb00f12414fd40000293cc70000c74e29c003209347700094f4c11c00187317fb012b5fc4fec036d912c3700050bc3fec04a93928d70000734919c001fa920570006d9c2fec05f05f07fb00c178470dc0012df03fb0179f5bffec02fd5afbfb00a4ad4605c000a551407000184bdfec00db5910d70000494329c00301108670007c04111c00167af3fb012ae1400dc001236effb0179cb4ae0b71a82833f31b8a434aa0a2467a82ff34f9c574a60b6bb8482bf3315f374a20a1e77c827f346333fba72c0220e6e65b017d2849a134875904ff5617e36496126359384bf54caa2e4921322c80047f53089cf48e12cf77e043f51bb5c748a1b42fbc4fff71a092a3e41c686d2cf4f71a1a3a3c05c682d31200682a3d33bfdcbb74c8e8f72eee423905cbb7d511e0a9a9143b8fec09bba91d02e041e908fcd95e74d1c029c90cf07fcd2dc3251b02d5eb6806fccc5df511a02aeddd905fcc5dbb29190ab05a3ab7fec04a7411806c6527438fdcc5df80dd57318f563649cc6308cd4c73185bd4561a29c374d157176ed63331c5df2cc0017e2c38f0005737be1c0013e17e750004732a9b51204bf90040ffd5067855110493b6af0efd5aa104110028273ee04fcc0a2b090f0281434403fcc049f3d0e06c11cb832fdcdab658c5670019883051cdb0fecbcd736bc8442e0a0430840bf300c01f42a1a5362fcbbf7464c622d31d1968fcb0474651b72b0dd194299080280c03d01fcc095b5ada8b01418bb50ac09bcb2d00b00dbd0b392c057e80000fc29a7e00036fffff4000b984a59) 42 (i%521)
def rfX12 (i : ℕ) :=
  if i<1 then read 0xac6ac4 24 i else
  if i<14 then read 0xac1ac0a409d000500493101c01412d00500493901c0141c80050049210182fd00900500492901830c0090050044a10188a50090050044950188a10090050040070068c001650701e0070068ac01645b01e83901c01403d00500486f0200940600050040d10188350090050040070068320870ef026 72 (i-1) else
  if i<23 then read 0x11010abc02400d00ca9c020a8001c018a60011010a3da3c00d00ca0da0c0150149ed9ec0110109cd9cc00d00c9ad9ac97d97c00900801101010c6bc00d00c0592340318d200900801101010c7dc00d00c0590600318da0090081066fa00f00e0c32ba0130120170160a29001067ee00f00e0c30c60130120170160a29140110100b987400d00c3890a80150143050880ab85a00f00e10e07201301203303600a00b 144 (i-14) else
  if i<115 then read (if (i-23)<76 then 0xf07ac05105004d04c09d09c0490480ec0dc7a80d80900000d40f80d00f40cca500c8a4c0f065c05105004d04c09d09c0490480ec0dc87c0d80906580d40f80d00f40cc0000c8a4c0f0a4805105004d04c09d09c0490480ec0dc7a40d8090a440d40f80d00f40cc6540c80000c40c005105004d04c09d09c049048000a38095094a30115a2c0740bca24085084a180b80c40c005105004d04c09d09c049048a34000095094a30115a2c0740bca24085084a180b80c40c005105004d04c09d09c04904865064c095094000115a2c0740bca24085084a180b80c40c005105004d04c09d09c049048648644095094a281150000740bca24085084a180b80c40c005105004d04c09d09c04904864063c095094a20115a1c0740bc000085084a180b80c40c005105004d04c09d09c049048638634095094a14115a100740bc9400850840000b80000b405105004d04c09d09c0490480b0068095094a081050aca009f80a80850840a49f0a040b405105004d04c09d09c0490480b00680950940001050aca009f80a80850840a49f09fc0b405105004d04c09d09c0490480b00680950947a01050ac0009f80a80850840a49f079c0b405105004d04c09d09c0490480b00680950947981050ac9f40000a80850840a49f06300b405105004d04c09d09c0490480b00680950948601050ac62c6280a80850840a40000a000005105004d04c09d09c0490480980dc0950940909e89e408c9dc0880850840809d80a08f005105004d04c09d09c0490480980dc0950940900009e408c9dc0880850840809d80a09e005105004d04c09d09c0490480980dc09509409079400008c9dc0880850840809d80a062405105004d04c09d09c0490480980dc09509409062085d08c0000880850840809d80a079005105004d04c09d09c0490480980dc0950940909d478c08c61c08808508408000005505405105004d04c09d09c04904807c0000789c803d03c9c40740709c09b410d06c0b805505405105004d04c09d09c04904807c61807800003d03c9c40740709c09b410d06c0b805505405105004d04c09d09c04904807c61407878803d03c0000740709c09b410d06c0b805505405105004d04c09d09c04904807c6100789bc03d03c9b80740700009b410d06c0b805505405105004d04c09d09c04904807c8420789b003d03c78407407078000010d06c0b805505405105004d04c09d09c04904800006806406003d03c05c9a89a40a899805898898405505405105004d04c09d09c04904893c06806406003d03c05c0009a40a899805898898405505405105004d04c09d09c0490489a006806406003d03c05c99c0000a899805898898405505405105004d04c09d09c04904899406806406003d03c05c99098c0a800005898898405505405105004d04c09d09c04904860c06806406003d03c05c6086040a860005800098405505405105004d04c09d09c0490485fc06806406003d03c05c5f85f40a85f005898000005505405105004d04c09d09c04904800004404097803d03c03897403497096803002c02805505405105004d04c09d09c04904877c04404000003d03c03897403497096803002c02805505405105004d04c09d09c0490485ec0440405e803d03c03800003497096803002c02805505405105004d04c09d09c04904877804404096c03d03c03884403400096803002c02805505405105004d04c09d09c0490489640440408c803d03c0385e403477400003002c02827a08308708608b35308f91090c0930970960df09b04b04a09f09e04f04e0530529080a327a08308708608b35308f0007970930970960df09b04b04a09f09e04f04e0530529080a327a08308708608b35308f7970000930970960df09b04b04a09f09e04f04e0530528f30a327a08308708608b35308f7e78f30930970960df09b04b04a09f09e04f04e0530520000a326e08308708608b34f08f35f8fc0930970960df09b04b04a09f09e04f04e0530528f80a326e08308708608b34f08f35f0000930970960df09b04b04a09f09e04f04e0530528f30a326e08308708608b34f08f35f8f30930970960df09b04b04a09f09e04f04e0530520000a302e02a8bc0320368b803a18603f03e0428b41b204604b04a09f09e04f04e05305205705602e02a00003203677603a18603f03e0428b41b204604b04a09f09e04f04e05305205705602e02a77603203600003a18603f03e0428b41b204604b04a09f09e04f04e05305205705602e02a89a0320367d603a18603f03e0420001b204604b04a09f09e04f04e05305205705602e02a00003203617203a19203f03e0428a82df04604b04a09f09e04f04e05305205705602e02a89e03203617203a19203f03e0420002df04604b04a09f09e04f04e0530520570560ca86c05b8680ab0f60fe0fa1061028640da0ee55604b04a09f09e04f04e0530520f255a0ca00005b66e0ab0f60fe0fa10610283e0da0ee67204b04a09f09e04f04e0530520f26760ca66e05b0000ab0f60fe0fa1061027be0da0ee55604b04a09f09e04f04e0530520f255a0ca83e05b7be0ab0f60fe0fa1061020000da0ee7c204b04a09f09e04f04e0530520f255a05505405105004d04c09d09c04904807c8500782a403d03c1c507407084c84810d06c0b805505405105004d04c09d09c04904807c0000782a403d03c1c507407061084210d06c0b805505405105004d04c09d09c04904807c6100782a403d03c1c507407000078010d06c0b805505405105004d04c09d09c04904807c8420782a403d03c1c507407078000010d06c0b805505405105004d04c09d09c04904829006806406003d03c2c87602700a816c05827423005505405105004d04c09d09c04904829006806406003d03c2c80002700a816c0582745f80f05dc05105004d04c09d09c0490480ec1b50000d81145b00750f81100f410c1080c83c90f000005105004d04c09d09c0490480ec57c5600d81041000fc0f80a90f40595680c82750c10c505105004d04c09d09c0490484111b50950941143b10754097341dc0850840b93c90c10c505105004d04c09d09c04904863d1b50950941143b10754090001dc0850840b93c926a24254305a1d70aa1ef19a03f03e06606200006a04b04a09f09e04f04e0530520570560f051c05105004d04c09d09c0490480ec5140000d85014740e40f80e00f40314e00c802d0f000005105004d04c09d09c0490480ec0dc4b40d80904b80d40f80d00f44ad4440c84680000ba0870861d73ce1ef0763e61170970963fa3f204b04a09f09e04f04e0530520c60c20bb2770870862b70bf0772cb11600009709643341e04b04a09f09e04f04e0530520c30c70000b405105004d04c09d09c0490481b40680950943b01050ac18c1dd0a80850840a43300c10c505105004d04c09d09c0490484212dc0950941143740756d01713510850840b93400c10c505105004d04c09d09c0490486452dc0950941143740750001713510850840b93400a000005105004d04c09d09c0490480980dc0950940903781ed08c1d508808508408034405505405105004d04c09d09c04904807c2d82c500003d03c2c80740702b416c10d2740b822726705b0000ab1de18f05f03f03e06306706b1b704b04a09f09e04f04e05305205705605505405105004d04c09d09c0490481fc04404000003d03c0381ec0341d417803002c02805505405105004d04c09d09c04904806928d06106503d03c35c1840a968805926121926d05505405105004d04c09d09c04904806928d06106503d03c35c1840a90000592615f526d else 0xf000005105004d04c09d09c0490480ecab8ab40d8114aac0750f81100f410c1080c8aa40f088405105004d04c09d09c0490480ec000ab40d8114aac0750f81100f410c1080c8aa40f0ab005105004d04c09d09c0490480ec6800000d8114aac0750f81100f410c1080c8aa40f07d005105004d04c09d09c0490480ec67caa80d81140000750f81100f410c1080c8aa40f07cc05105004d04c09d09c0490480ec6787c80d8114aa00750f81100f410c1080c80000f000005105004d04c09d09c0490480eca98a940d81041000fc0f80a90f4059a8c0c886e0f07c405105004d04c09d09c0490480ec000a940d81041000fc0f80a90f4059a8c0c886e0f0a9005105004d04c09d09c0490480ec7c00000d81041000fc0f80a90f4059a8c0c886e0f0a8805105004d04c09d09c0490480eca847bc0d81041000fc0f80a90f40590000c886e0f000005105004d04c09d09c0490480eca7ca780d80e8a6c0e40f80e00f4031a680c802d0f07b805105004d04c09d09c0490480ec000a780d80e8a6c0e40f80e00f4031a680c802d0f0a7405105004d04c09d09c0490480eca700000d80e8a6c0e40f80e00f4031a680c802d0f088105105004d04c09d09c0490480ec6686640d80e80000e40f80e00f4031a680c802d0f07b405105004d04c09d09c0490480eca647b00d80e86600e40f80e00f40310000c802d0f000005105004d04c09d09c0490480ec0dca5c0d8090a540d40f80d00f40cca500c8a4c0f0a5805105004d04c09d09c0490480ec0dc0000d8090a540d40f80d00f40cca500c8a4c) 288 ((i-23)%76) else
  read (if (i-115)<43 then 0x1b86981741751f82dd1d01681f41b41881c91c81b015815469c14d14c3013001481491f000013c13d1d82f52f413113012d12c1281241211201a019c1191181b81d41741753511701d01681dc1b41881c91c81b015815400014d14c3013001481491c06a013c13d1e02f52f413113012d12c12812412112011c1a81191181b81d41741753511701d01681dc6901881c91c800015815415014d14c30130014814914414013c13d1382f52f413113012d12c12812412112011c6841191185900001741754585d047c5bc1b54d04985ac5a84941b159c5884cc5843013001481495a05cc13c13d46c2f52f41311305c85805d443c1211204385b84254885903e51741754585d047c5bc1b54d04980005a84941b159c5884cc58430130014814947450013c13d46c2f52f41311305c85804b043c1211204385b842548859000017417545827947c2751b54d049858c5a84941b159c5884cc5843013001481495a059813c13d46c2f52f41311305c858059443c12112043820542548823d00017417545827947c27553c4d04983915384945505585344cc54c30130014814953054813c13d46c2f52f413113032854452c43c12112043820552848823d00017417545827947c2751b54d04983915384941b15545344cc4f030130014814953054813c13d46c2f52f413113032854452c43c12112043820542548823d54017417545827947c27553c4d04983915384945500005344cc4f830130014814953054813c13d46c2f52f413113032844452c43c1211204382055284884f44dc1741754585d047c1d11b54d04985081614941b14781554cc4f030130014814947450013c13d46c2f52f413113050c4fc12543c1211204380004c44880004dc1741754584d847c1d14d44d04985081614945044781554cc4c830130014814947450013c13d46c2f52f413113050c4fc12543c1211204381a14c44880004dc1741754584ec47c1d14d44d049815d1614945044781554cc4f830130014814947414513c13d46c2f52f413113050c44412543c1211204381ad4c448800045c1741754584a047c49c4544d049815d3144944a845044c4cc30430130014814944847013c13d46c2f52f41311304ac44444043c12112043848c48448800045c1741754584a047c49c4544d049815d3144944a847844c4cc30430130014814947447013c13d46c2f52f41311304ac4444b043c12112043848c46448846045c17417545827947c2754544d049815d31449455045044c4cc30430130014814944847013c13d46c2f52f413113032844459443c1211204382050004883f85911741754342dd41d42c3651b43dc4283d41b02b830d30c3e00003013001481492fc2fd13c13d40c2f52f41311303355c92ec2ed1211202e82e94004243e45911741752dc37543042c1b53b03dc4183d43ac2b830d30c3e00003013001481492fc2fd13c13d40c2f52f41311303355c92ec2ed1211202e82e94004141ed5911741751912dd2c842c18d1b43dc4283d435c2b830d30c3d00003013001481492fc2fd13c13d40c2f52f41311303685c92ec2ed1211202e82e94004241ed5911741751914202c842c18d4083dc4183d435c2b830d30c3d00003013001481492fc2fd13c13d40c2f52f41311303685c92ec2ed1211202e82e94004143f85911741753511702b442c1dc1b431d4283d41b02b830d30c0004043013001481492fc2fd13c13d40c2f52f41311303f45c92ec2ed1211202e82e94004243f05911741753511702b442c1dc41031d3c43d43ec2b830d30c0004043013001481492fc2fd13c13d40c2f52f41311303e85c92ec2ed1211202e82e94004143f85911741752782dd27442c3311b43dc4283d41b02b830d30c0003c03013001481492fc2fd13c13d40c2f52f41311303f45c92ec2ed1211202e82e94004243f059117417527834127442c1b53c83dc3d83d43ec2b830d30c0003c03013001481492fc2fd13c13d40c2f52f41311303e85c92ec2ed1211202e82e94003bc3b823c17417534023439427522833022039c39026d00030d30c38c3883013001481492fc2fd13c13d3842f52f41311303283982ec2ed1211202e82e93552e019823c17417534023439427522818c22000039026d35d30d30c38c3d13013001481492fc2fd13c13d1bc2f52f41311303283692ec2ed1211202e82e937c2e01d523c1741751712343942752281dd22031839026d00030d30c38c3883013001481492fc2fd13c13d3842f52f41311303283982ec2ed1211202e82e937c2e01d53241741751713503202b545437031c31831434c31030d30c3083043013001481492fc2fd13c13d2f82f52f41311302f00002ec2ed1211202e82e92e43541d53241741751713503202b545437031c31831434c3ad30d30c3083043013001481492fc2fd13c13d2f82f52f41311302f03342ec2ed1211202e82e92e40001d532417417517127932027545437031c31831426d34830d30c3083043013001481492fc2fd13c13d2f82f52f41311303280002ec2ed1211202e82e92e42e01a45911741752dc0002d842c1b51f52d41c91c828d2b82a42c014d14c3013001481492d01f113c13d40c2f52f413113012d12c29c2ac1211201a919c1191181ed5911741751910002c842c18d1cd2d41c91c835c2b81c52cc14d14c3013001481492bc1e513c13d40c2f52f413113012d12c29c2ac1211201a929411911817c5911741753511702b442c1dc1f531d1c91c828d2b80002b014d14c3013001481491c01f113c13d40c2f52f413113012d12c2512ac12112011c29411911826823c17417527823427422c2281b42201c91c81b026c21421014d14c30130014814954920c13c13d2082f52f413113012d12c25c00012112020420011911819823c1741752782342742c922818c2201c91c818426c21421014d14c30130014814954920c13c13d1bc2f52f413113012d12c2540001211202042001191181d523c1741752782342742b52281dd2201c91c821c26c21421014d14c3013001481495491c113c13d2082f52f413113012d12c00025012112020420011911826823c1741752782342742982282642201c91c821c26c21421014d14c30130014814954920c13c13d1382f52f413113012d12c00024812112020420011911824023c1741752382342902752281b42201c91c826d28c28821014d14c30130014814954925813c13d2082f52f413113012d12c25c00012112024420011911819823c17417523823423027522818c2201c91c826d35d24c21014d14c30130014814954925813c13d1bc2f52f413113012d12c2540001211202442001191181d523c1741751712342702752281dd2201c91c826d21824c21014d14c3013001481495491c113c13d2082f52f413113012d12c00025012112024420011911824023c17417519423416c2752282242201c91c826d26024c21014d14c30130014814954914013c13d1382f52f413113012d12c0002481211202442001191181981ec1741751e81901d01681cc18c1881c91c81841581541c414d14c3013001481491e400013c13d1bc2f52f413113012d12c1281241211201801a81191181981ec1741751e81901d01681cc18c1881c91c81841581541c414d14c3013001481491e400013c13d1bc2f52f413113012d12c12812412112018019c1191181981ec1741751941901d016816418c1881c91c818415815415014d14c30130014814914414013c13d1382f52f413113012d12c1281241211201ac000119118 else (if (i-115)<86 then 0x1d523c1741751712342702b52281dd22031839018435d30d30c38c3d13013001481492fc2fd13c13d1bc2f52f41311302f03692ec2ed1211202e82e937c3a01ed1991741751919172c87e045437036c6c831435c18530d30c3083043013001481492fc2fd13c13d1bd2f52f41311303686dc2ec2ed1211202e82e92e43546c432417417534027932027545437036033c31426d3ad30d30c3083043013001481492fc2fd13c13d2f82f52f41311303283342ec2ed1211202e82e92e42e017c5911741753511702b442c1dc8dc31d1c91c86ac2b88542b014d14c3013001481491c08d413c13d40c2f52f413113012d12c2512ac12112011c19c1191181ed5911741753511702b442c1dc8dc31d1c91c835c2b88542b014d14c3013001481491c08d413c13d40c2f52f413113012d12c2512ac12112011c2941191181a45911741751949346b442c1648dc2a81c91c892c2b885415014d14c3013001481491448d413c13d40c2f52f413113012d12c29c2ac1211206b819c1191181d523c1741751712347642b52281dd2201c91c81b068d28821014d14c3013001481495491c113c13d2082f52f413113012d12c25c2501211202842001191181d523c1741751712347642b52281dd2201c91c818435d8c421014d14c3013001481495491c113c13d1bc2f52f413113012d12c2542501211208b020011911872623c1741751942347642982281b42201c91c81b068d28821014d14c30130014814954914013c13d1382f52f413113012d12c25c24812112028420011911819823c17417519423476429822818c2201c91c818435d28021014d14c30130014814954914013c13d1382f52f413113012d12c85824812112027c2001191181d523c1741751712347642982281dd2201c91c821c68d8c421014d14c3013001481495491c113c13d1382f52f413113012d12c8582501211208b020011911872623c1741752782342742752286ab2201c91c826d26c21421014d14c30130014814954920c13c13d2082f52f413113012d12c81f81b1211202042001191181b81d41741753518d21d01681dc7d81881c91c88da15815469c14d14c3013001481491c069413c13d1d82f52f413113012d12c12812412112011c19c1191181b86981741751948d21d01681641b41881c91c88da15815415014d14c30130014814914414013c13d1382f52f413113012d12c1281241211201ac1a811911870259117417527817027442c1dc73931d3d83d40002b830d30c8743c03013001481492fc2fd13c13d40c2f52f41311308f45c92ec2ed1211202e82e94003bc19823c1741750002347642c922818c2201c91c818435d28821014d14c3013001481495498cc13c13d1bc2f52f413113012d12c25c88c1211202842001191186c43241741753748e93206d845437036c33c3148e13ad30d30c3083043013001481492fc2fd13c13d2f82f52f41311303583342ec2ed1211202e82e92e43541b86981741751948ae1d01681646901881c91c88c215815415014d14c30130014814914414013c13d1382f52f413113012d12c1281241211201ac19c11911823d00017417545827947c27553c4d04983915384945508205344cc54c30130014814953054813c13d46c2f52f413113032854452c43c1211204382055284888134dc17417545852447c1d14d44d04985081614945044781554cc4c830130014814971850013c13d46c2f52f413113050c4fc12543c1211204380004c44881d51991741751713502c82b545437031c31831435c18530d30c3083043013001481492fc2fd13c13d1bd2f52f41311303688242ec2ed1211202e82e92e40001fd5911741752dc0006b442c1b51f52d41c91c828d2b881415014d14c30130014814914414013c13d40c2f52f413113012d12c29c2ac1211201a92941191185903e51741754585b447c0007544d049876c5a84945a459c5884cc58430130014814947450013c13d46c2f52f41311305c85804b043c1211204385c076848859075c17417545827947c2757544d049858c5a84945a459c5884cc58430130014814900059813c13d46c2f52f41311305c858059443c1211204382053bd48859000017417545827947c2757544d049858c5a84945a459c5884cc58430130014814975859813c13d46c2f52f41311305c858059443c1211204382053bd48823d00017417545856447c7481b54d04983915384941b15545344cc4f030130014814953054813c13d46c2f52f413113056c74c52c43c12112043828542548823d74417417545856447c7481b54d04983915384941b15545344cc4f030130014814953054813c13d46c2f52f413113057000052c43c12112043828542548823d54017417545856447c7480004d04983915384944a87405344cc4f830130014814953054813c13d46c2f52f41311304ac44452c43c12112043873c55c4884f44dc1741754585d047c1d11b54d04985201614941b17281554cc4f030130014814971851813c13d46c2f52f413113050c00012543c1211204387304c44887204dc17417545852447c1d10004d049815d1614945044e81554cc4f830130014814971814513c13d46c2f52f413113050c44412543c1211204381ad4c44880004dc1741754584ec47c1d171c4d049815d1614945044e81554cc4f830130014814971814513c13d46c2f52f413113050c44412543c1211204381ad4c448800045c1741754584a047c7104544d049833c31449433847844c4cc30430130014814947447013c13d46c2f52f413113049070c4b043c12112043848c46448870845c1741754584a047c0004544d049833c31449433847844c4cc30430130014814947447013c13d46c2f52f413113049070c4b043c12112043848c46448846045c17417545827947c2754544d049870431449455048044c4cc30430130014814900047013c13d46c2f52f413113032870c59443c1211204382056fc48819823c1741756f42340002c922818c2206ec39018435d30d30c38c3d13013001481492fc2fd13c13d1bc2f52f41311303353692ec2ed1211202e82e937c3a01d523c1741751712342702b52281dd22031839034c00030d30c38c3883013001481492fc2fd13c13d3a82f52f41311302f03802ec2ed1211202e82e93556e81d523c1741751712342702b52281dd22031839034c6e030d30c38c3883013001481492fc2fd13c13d3a42f52f41311302f03592ec2ed1211202e82e937c0001ed1991741751910002c86d845437036033c31435c18530d30c3083043013001481492fc2fd13c13d1bd2f52f41311303683342ec2ed1211202e82e92e46cc6c432417417534027932027545437036c6c831426d34830d30c3083043013001481492fc2fd13c13d2f82f52f41311303280002ec2ed1211202e82e92e42e01ed1991741751912792c827545437032c00031426d18530d30c3083043013001481492fc2fd13c13d1bd2f52f41311303286c02ec2ed1211202e82e92e42e01ed5911741751910002c842c18d1cd2a01c91c835c2b81c52c014d14c3013001481492bc1e513c13d40c2f52f413113012d12c29c2ac1211206b819c1191181ed5911741751916b02c842c18d1cd2a81c91c835c2b81c515014d14c30130014814914414013c13d40c2f52f413113012d12c29c2ac12112000029411911817c5911741753511702b442c1dc00031d1c91c86ac2b86a415014d14c30130014814914414013c13d40c2f52f413113012d12c2512ac12112011c294119118 else 0x5907701741754585e047c80c7544d04985ac5a84945a459c5884cc5843013001481497585d813c13d46c2f52f41311305c85805d443c1211204385c08084885903e51741754585b447c9607544d04985ac5a84945a459c5884cc58430130014814947450013c13d46c2f52f41311305c85804b043c1211204389587684885903e517417545827947c2757544d049858c5a84945a459c5884cc58430130014814947450013c13d46c2f52f41311305c85804b043c1211204382053bd48823d75017417545856447c7488044d04983915384945788725344cc57430130014814953054813c13d46c2f52f413113057074c52c43c12112043880055c48823d54017417545856447c7489504d04983915384944a88725344cc4f830130014814953054813c13d46c2f52f41311304ac44452c43c12112043873c94848823d54017417545856447c7481b54d04983915384941b18725344cc4f830130014814953054813c13d46c2f52f41311304ac44452c43c12112043828542548872c4dc17417545852447c1d171c4d04985201614948db7fc1554cc4e430130014814971851813c13d46c2f52f413113050c7f812543c1211204381a14c44884f44dc1741754585d047c1d11b54d04989551614948db7281554cc4f030130014814971851013c13d46c2f52f413113050c95d12543c1211204381a14c44884f44dc1741754585d047c1d11b54d049815d1614948db4e81554cc4f830130014814971814513c13d46c2f52f413113050c44412543c1211204381ad4c448871445c1741754584a047c7104544d04987f43144944c048044c4cc3043013001481497f047013c13d46c2f52f41311304a470c5d443c12112043848c48448846045c17417545827947c2754544d049870431449455094544c4cc30430130014814994d47013c13d46c2f52f413113032870c59443c12112043820548448846045c17417545827947c2754544d049833c31449455047844c4cc30430130014814947447013c13d46c2f52f413113032870c4b043c1211204382054644887025911741752dc2dd6f342c1b51b43dc4283d41b02b830d30c82c8283013001481492fc2fd13c13d40c2f52f41311303f45c92ec2ed1211202e82e94004241ed5911741751916d52c842c18d7393dc9183d435c2b830d30c3d08943013001481492fc2fd13c13d40c2f52f41311303685c92ec2ed1211202e82e94009047025911741753511702b442c1dc73931d3c43d43ac2b830d30c3e04043013001481492fc2fd13c13d40c2f52f41311303355c92ec2ed1211202e82e94003fc1ed5911741753511702b442c1dc73931d3c43d435c2b830d30c3d04043013001481492fc2fd13c13d40c2f52f41311303685c92ec2ed1211202e82e94003fc7025911741752786d527442c3317393dc3d83d43ac2b830d30c3e03c03013001481492fc2fd13c13d40c2f52f41311303355c92ec2ed1211202e82e94003bc1ed5911741752786d527442c18d7393dc3d83d435c2b830d30c3d03c03013001481492fc2fd13c13d40c2f52f41311303685c92ec2ed1211202e82e94003bc3b823c17417591e2347e83b42286e422039c3903ac92630d30c38c3883013001481492fc2fd13c13d3a82f52f41311303353592ec2ed1211202e82e93556e819823c1741756f42348ec2c922818c22039c39018435d30d30c38c3d13013001481492fc2fd13c13d1bc2f52f41311308e43692ec2ed1211202e82e93553a0)) 504 ((i-115)%43)
def cyX12 (i : ℕ) : Spin :=
  match i with
  | 0 => turn decX12 23 5 4 546 0x12312243f1264ff50f1331322f72f646f13e13f50371b14a14b3033024cb4cf15647b50749716252349b4d34d71d247f52745b1761774df00000043b4c748b1d62fc2060c48c48849c4ac4bc4b84cc4c8bdcbd86fc4f84fc00070c52852cc0cc0853c53871c55c56c61c72c72862c63c77c5ac74c64cd485d85dc7bc66c00047c46846c64966381a41fd5911741752dc0006b442c1b51f52d41c91c828d2b800015014d14c30130014814914414013c13d40c2f52f413113012d12c29c2ac1211201a9294119118c3688b234740016445d05d57451656f51f53446d12656a40006c1255625675615334c04c005205257356844f04f51b4bd4bd04c44c16057250f57144844816e50e52250928555a52e84 1080478 17 22 (-9)
  | 1 => turn decX12 23 5 4 546 0x1fd5911741752dc0006b442c1b51f52d41c91c828d2b800015014d14c30130014814914414013c13d40c2f52f413113012d12c29c2ac1211201a92941191188f56772347048c48849c4ac4bc4b84cc4c8bdcbd86fc4f84fc00070c52852cc0cc0853c53871c55c56c61c72c72862c63c77c5ac74c64cd485d85dc7bc66c00047c46846e6d4b2b81820004dc17417545852447c1d14d44d04985081614945044781554cc4c830130014814971850013c13d46c2f52f413113050c4fc12543c1211204380004c4488147d5f4841048c4897190f97296084cc4c8bdcbd91b84f84fd68973852852cc0cc093396196796292586cc0016a92686dd3491f96f91697485d85dd6480010e970922909c715c32021a 1080478 17 14 (-15)
  | 2 => turn decX12 23 5 1 546 0x48c4880000004bc4b84cc4c8bdcbd882c4f84fc83d52852852cc0cc0853c53884c85c9bc9b872c72888daa08ac9d89dc8dc9ec5d85dc8fdc9480c81c46846f55ec8cf327 78 (-2) (-1) 0
  | 3 => turn decX12 23 5 1 546 0x48c4880000004bc4b84cc4c8bdcbd882c4f84fc83d52852852cc0cc0853c53884c85c9bc9b872c72888daa08ac9d89dc8dc9ec5d85dc8fdc9480c81c46846f411884f326 78 2 1 0
  | 4 => turn decX12 23 5 8 546 0x23d00017417545827947c27553c4d04983915384945500005344cc54c30130014814953054813c13d46c2f52f413113032854452c43c1211204382055284888f1a4d4341448c4897590f92b9c384cc4c8bdcbd91b84f84fd1291c852852cc0cc09338c192091392592a857cc592691593491f92791692885d85dc0011790e92392280008ef000a0001231222ee2ef00036b1331322f72f61be13e13f2fe2ff14a14b30330230730b30f30e18635f31731b31f3734572b62cb35319217617719a1ee2ea2eb2e7000094e9b2804848c488bb8bbcd68cac4cc4c8bdcbd8e1c4f84fcbf8bfc52852cc0cc08e2ce3cc3cc380009b8e4c00088db9c8ac9d8e5c8dcd0c5d85dc8fceecba8bacdfcb8da0438a479900023c17417527845927447d4d153d49953939055149553500054d4cd30130014814954953113c13d46d2f52f413113054532943d52d12112020443948952989b1f74b21048c4890fd75dc3d2bc4cc4c8bdcbd91bc4f84fd1cd12c52852cc0cc08c1d33d13d20d2ad25cc5c57926d34d15d27d1fd28d16c5d85dd17c00123d0ec00122c7ae82880811231222ee2ef36a0001331322f72f61bf13e13f2fe2ff14a14b30330230a30630f30e35e18731a31631e4563722ca2b71933521761771ef19b2ea2eb0002e60ebb3b2024448c488bb8bbcca8d6c4cc4c8bdcbd8e184f84fcbf8bfc52852cc0cc08e38e28c3cc389bc000000e488888a9b98e589dcd088d85d85dcee88f8ba8bacb88df98aa21a281a (-14802417749758) 2 (-7) (-21)
  | 5 => turn decX12 23 5 8 546 0x1d51991741751713502c82b545437031c31831435c18530d30c3083043013001481492fc2fd13c13d1bd2f52f41311303680002ec2ed1211202e82e92e40003094b2400011740005d05d52851652751f5345155264c545712a5255135204c15334c04c005205251c51244f04f51b4bd4bd04c44c1c352b50f57544844812350e52240001e222d002823d00017417545827947c27553c4d04983915384945500005344cc54c30130014814953054813c13d46c2f52f413113032854452c43c121120438205528488d80069434748f4ee45d05d48d4d049d0e55b948a4884e440000009b0c34c30e24e34c04c00520524bf0bf44f04f4e14bd4bd04c44c0d60ca4bb0bb4484480ba0ba4b84df6786de3ae091981d41741753511702b42c937145531d31531918435d30d30c3053093013001481492fc2fd13c13d1bc2f52f41311300003692ec2ed1211202e82e90002e535926a482040011705d05d51612811f1271151341260574c512512a1201131330c10c04c005205251211c04f04f51b0bd4bd04c44c12b1c317510f04844810e123000122033c23520a900023c17417527845927447d4d153d49953939055149553500054d4cd30130014814954953113c13d46d2f52f413113054532943d52d121120204439489529dd02174b278ee08f05d05d4d008d0e509d48a1b90880000e409b4000c34c30e30e20c04c00520524bf0bf44f04f4e10bd4bd04c44c0ca0d64bb0bb4484480ba0ba4df0b828e0e03cd88 (-14802417749758) 22 1 15
  | 6 => turn decX12 23 5 2 546 0x7025911741752dc2dd6f342c1b51b43dc4283d41b02b830d30c0000003013001481492fc2fd13c13d40c2f52f41311303f45c92ec2ed1211202e82e94004247ffffac2e61641c0c5d05d4b70b750b5bc86d46d0f74f550a4ae46c4c34c30000000c04c00520524bf0bf44f04f5034bd4bd04c44c1720fd4bb0bb4484480ba0ba509500614d49b0b97 2722 (-1) 2 0
  | 7 => turn decX12 23 5 2 546 0x7025911741752dc2dd6f342c1b51b43dc4283d41b02b830d30c0000003013001481492fc2fd13c13d40c2f52f41311303f45c92ec2ed1211202e82e94004248534fcc2e5d641c0c5d05d4b70b750b5bc86d46d0f74f550a4ae46c4c34c30000000c04c00520524bf0bf44f04f5034bd4bd04c44c1720fd4bb0bb4484480ba0ba50950060000930b98 2722 1 (-2) 0
  | 8 => turn decX12 23 5 6 546 0x1b86981741751940001d01681646901881c91c800015815415014d14c30130014814914414013c13d1382f52f413113012d12c1281241211201ac19c1191189954db238446608f05d05d40008d1d90b248a0630880724720610d74a20840534530c04c005205255240004f04f46f0bd4bd04c44c04b44b0972230484480a1080046446182d1d4a89b1231222532ae12f12e1331322f72f640e13e13f1c200014a14b30330214f14e8562c26ae2ba1cb1ca31f1de0002b642e3531721761771a659311e19e11a11b95de4ad988cf916445d05d56d51640011f5345d552656a56b5695255625675615334c04c005205254051d44f04f51b4bd4bd04c44c16057250f52c44844800010e5225da6f7570c61831d523c1741751712347642982281dd2201c91c821c68d00021014d14c3013001481495491c113c13d1382f52f413113012d12c858250121120000200119118161d62d064048c48849d0f94380004cc4c8bdcbd91b84f84fdc6944852852cc0cc093393c9ca855d2586cc00058d2686dd3491f874d1697485d85dd3d93790e868d2293196e1f1c881c 9312108482 (-19) 22 (-10)
  | 9 => turn decX12 23 5 6 546 0x1b86981741751940001d01681646901881c91c800015815415014d14c30130014814914414013c13d1382f52f413113012d12c1281241211201ac19c119118c2fceb2389048c48849d0f94380004cc4c8bdcbd91b84f84fdc6944852852cc0cc093393c9ca855d2586cc00058d2686dd3491f874d1697485d85dd3d93790e868d22931b0eafbc881a1d523c1741751712347642982281dd2201c91c821c68d00021014d14c3013001481495491c113c13d1382f52f413113012d12c8582501211200002001191188de090d060cf916445d05d56d51640011f5345d552656a56b5695255625675615334c04c005205254051d44f04f51b4bd4bd04c44c16057250f52c44844800010e5225da45cd60c618c1231222532ae12f12e1331322f72f640e13e13f1c200014a14b30330214f14e8562c26ae2ba1cb1ca31f1de0002b642e3531721761771a659311e19e11a11b47c32cd982048c48a23c97c4bc4b84cc4c8bdcbd86fc4f84fc00152852852cc0cc0853c53884ca2cd786cc72c72888c6dc8acb29d9c8dc0005d85dc8fc66c80ca1c46846ccad9838424 9312108482 19 (-22) 10
  | 10 => turn decX12 23 5 12 546 0x6c43241741753740003206d845437036c33c3140003ad30d30c3083043013001481492fc2fd13c13d2f82f52f41311303583342ec2ed1211202e82e92e43549bdf0f238451751845d05d49e11649d11f5345155264c55c15545255134000c15334c04c005205251c40004f04f51b4bd4bd04c44c1c34ca50f56544844808110e52252158afa4b288f1231222ee2ef5ca36b1331322f72f640f13e13f2fe2ff14a14b3033028973d330f30e2bb35f3d70003df73a18e42f2cb6d61921761775921ee2ea2eb40300056fbf67800048c4894b90f92b91184cc4c8bdcbd91b84f84fd4c952852852cc0cc093393ea1c14d92592a8e4d4e92680013491f9d291695985d85dc8fd5090e9cf9228000266381a00b1231222ee2ef00036b1331322f72f61be13e13f2fe2ff14a14b30330238e3d330f30e18635f39e39222222a18e0002cb6f623617617719a23e2ea2eb6ea357420cb32964848c488bb8bbc00172c4cc4c8bdcbd90384f84fcbf8bfc52852cc0cc0a1d8f08c3cc38000ae8f68f58c7c779cecad90b8d4c5c85d85ddc0164cba8bacef9009a06264a91b3256c51741750003756d932137145536d31533d3ac00030d30c3053093013001481492fc2fd13c13d2f92f52f41311303353592ec2ed1211202e82e93552e596e1ab2b6491811705d05d51609e51f09d5151341261c10c51251540001131330c10c04c005205240011c04f04f51b0bd4bd04c44c0ca1c316510f04844810e08152112219eefc349101231222ee2ef36a5cb1331322f72f640e13e13f2fe2ff14a14b3033023d289630f30e35e2ba0003d63de18f73b2ca42e1936d71761771ef5932ea2eb0004025c68428020448c4890fd4bd11d2bc4cc4c8bdcbd91bc4f84fd52d4cc52852cc0cc093ed33d4de1c52ad25d4ece4926d34c001d2d1fd59d16c5d85dd50c8f9cfd0ec00122c3c14c9808a1231222ee2ef36a0001331322f72f61bf13e13f2fe2ff14a14b3033023d238f30f30e35e18739339f22318f22b2ca0002376f717617723f19b2ea2eb3566eb3d0b0b2144448c488bb8bbd7280004cc4c8bdcbd903c4f84fcbf8bfc52852cc0cc08f0e1dcc3cc38aec000f5cf6cc79ce877d0bcadc5ccd485d85dd649c04ba8bad00cefd8ac244889c 41588383779803972162 22 (-19) (-10)
  | 11 => turn decX12 23 5 12 546 0x6c43241741753740003206d845437036c33c3140003ad30d30c3083043013001481492fc2fd13c13d2f82f52f41311303583342ec2ed1211202e82e92e4354c5871f23825c096445d05d49e05c09d10b0771ce4c74f60f50000ae0c34c321d0f00c04c00520524bf0bf44f04f5030bd4bd04c44c0001724bb0bb4484480ba0ba5000ef0d48a1b848919823c1741756f42340002c922818c22039c39018435d30d30c38c3d13013001481492fc2fd13c13d1bc2f52f41311300003692ec2ed1211202e82e93553a039219f1923048c4890fd4bd11d2bc4cc4c8bdcbd91bc4f84fd52d4cc52852cc0cc093ed33d4de1c52ad25d4ece4926d34c001d2d1fd59d16c5d85dd50c8f9cfd0ec00122d21312180811231222ee2ef36a5cb1331322f72f640e13e13f2fe2ff14a14b3033023d289630f30e35e2ba0003d63de18f73b2ca42e1936d71761771ef5932ea2eb0004020e4d248024c48c4890fd65dc3ccac4cc4c8bdcbd91bc4f84fd1cc00052852cc0cc08c1d33d13c00154d25cc5dc1d26d34d15c9d91fc9e916c5d85dd17d18c8190ed21d22db4a15b69a53256c51741750003756d932137145536d31533d3ac00030d30c3053093013001481492fc2fd13c13d2f92f52f41311303353592ec2ed1211202e82e93552e5caf3bf2b621641c0c5d05d45c49e50b49d5ce0774c70f54f64ae4000c34c30f061d4c04c00520524bf0bf44f04f5034bd4bd04c44c1720000bb0bb4484480ba0ba4ef5004c0837b640823d1991741752356f52c800018d22922139139d35c18530d30c3d038d3013001481492fc2fd13c13d1bd2f52f41311303680002ec2ed1211202e82e93a135433b9971103448c4894b90f92b91184cc4c8bdcbd91b84f84fd4c952852852cc0cc093393ea1c14d92592a8e4d4e92680013491f9d291695985d85dc8fd5090e9cf92280013527e9a0001231222ee2ef5ca36b1331322f72f640f13e13f2fe2ff14a14b3033028973d330f30e2bb35f3d70003df73a18e42f2cb6d61921761775921ee2ea2eb40300008e0d87805048c4896590f8ca9c384cc4c8bdcbd91b84f84fc0011c852852cc0cc09338c18001139259549c18c592691593491f89dd1689ec5d85dd1891790e881d229219c898238a24 41588383779803972162 (-22) 19 10
  | _ => blank
def bkX12 : Book := ⟨getRow decX12 wrX12 23,rfX12,cyX12⟩
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 4000 in
theorem tableX12 : Checked trX12 bkX12 691 := by
  have h0 := emptyBook trX12 bkX12
  have h1 : Checked trX12 bkX12 84 := extend (len:=84) h0 (by decide +kernel) rfl
  have h2 : Checked trX12 bkX12 168 := extend (len:=84) h1 (by decide +kernel) rfl
  have h3 : Checked trX12 bkX12 252 := extend (len:=84) h2 (by decide +kernel) rfl
  have h4 : Checked trX12 bkX12 336 := extend (len:=84) h3 (by decide +kernel) rfl
  have h5 : Checked trX12 bkX12 420 := extend (len:=84) h4 (by decide +kernel) rfl
  have h6 : Checked trX12 bkX12 504 := extend (len:=84) h5 (by decide +kernel) rfl
  have h7 : Checked trX12 bkX12 588 := extend (len:=84) h6 (by decide +kernel) rfl
  have h8 : Checked trX12 bkX12 672 := extend (len:=84) h7 (by decide +kernel) rfl
  have h9 : Checked trX12 bkX12 691 := extend (len:=19) h8 (by decide +kernel) rfl
  exact h9
theorem closeX12 {S : Set Vec} (ctx : Context trX12 S) (x : Vec) (hx : trX12.t.b.alive S x) : False :=
  book_ok (n:=690) ctx tableX12 (by decide +kernel) x hx

/- 2 1 -5 -23 41 -/
def trX13 : Trial := ⟨at21,grp21,2117,14⟩
def decX13 (u : ℕ) := addDigit 0 (u/1%6) (addDigit 1 (u/6%7) (addDigit 3 (u/42%25) (addDigit 5 (u/1050%43) (0))))
def wrX13 (i : ℕ) := read (if i<1773 then (if i<591 then 0x36016275c0cb0a61aa1ba8578e902b02a8e581b616a8e01700b34aa160852ae8038a28ebd814b15b66c32e8a08f2135451108025e292fa028816153c3230abd1c025059a6407602a19e82ba15421c3d18a2cbc0308594a604422b592888115c4681f20b143210f05a8e903682945406eb15e8081768a36880e7c589bd11062af0682581588ac2fa8aab7c19e45879802922ac4d86af14e91c1a08a112209a452b0706102ab4803fc1568a01290ad44219d85430d06ee2b1bb84ee15beb40648a49341e7c554630c8c2974b882316a80c2058a8582032c5a39307c629d9986dc162d7806812b6fe0f7c513fb03fa2bf08049115107c0db0a487a09cc5a9ea04442aeaf858016990416013532e037855f2b0d6a2a49a86781494744208aaeba02905605202242a62f8097162bdc20b0a4126029450860067c2c01f83a514f7bc0960a0dfe029c506bb04422c92e82781494f43c38b36f212385497e088a2d4d180a01448e01928a6d2810fc52cdf018029c250221149e380560ae4c417dc57bb308182bc56023d1633f41538a2a1a0370580780da62cf2d0223150d1804b8a5d8613e8572160d0e28476051915320c0508b058602bc58c32057829936832e142b1c3840a93961ba45331c0c1e28c1305af1439bc06f8ae2c408885155701b828262058b16480c3458b3f780318553ed01f64c4c5015f24a7b00530a641c03f4966e907d42857801692510ec36e0b311a04ac50a97088a2d61e83ea1526e42f80a6096025c545e808c24d63f03c915cd041970a2038052c5140504b62b822815a15310c1858afaac0d605ad4b05602c48d83281580702f70a78d20bb4588f10cba2ac9302842671283420aea400b2c9462203f22b61681bc25546c28c0a25a218545353c0388294b081af1583dc0568a52941874583a90c1a2c811827a1638cc19f8aa67a12045182b05dc287c880c81678a82040b47e8031c57fff012e2a7620579145f6016092e888052c54fe9039e2abd6061f14e8e40ff0a775e12fc52d8103f62c6eb00d024adb404b8a218013e05318301722ba5404ec148d9405c8a752e0324512e10c042d435040e1684680c28b2a7c0c94527e704782a00800a714b5dc05d0ab28217ac5a4e9075e2bb5701ad15367c0d68b4d10029856cca04dc2b05e02bc15452c05d8a3a180f4050bea02942b6a282ee14cd2c05c8ae3bc06e498812047e29fb782b8156dbc0610b433816fc53520042e4bcb302db26ad441aa8abc9a077893f87039a2b994031a15f3d430f8a81c80258505ea01462c39a02b314cc840d78b39ba1774512a7012e28bd1844b1448880bd0a5a0602e459401041448dc580f82633080d70a2712028c55abf01742bcca80a41580a012f92b4dc0c88544d9012c2aa1780be25a3fc0d60b1bda0f885239208ae2a510845b15cc940d70afdaa0554961e201442d01103b614bd8c1350afd3e08909689e01842d45580d325e4d408a92b51e0520504ed08fc2adc9816a25406021c8b1b100c9458db803982d3aa00c915944c1798a8ee402ec52ef105c828d72022116ae840508b386803fc967cf04ae2901b03d61689442370a997004a05229001ce2d49e0543161f140528a7c100ca85169507382abf402de24648c0cc8aeb9606bc57331043628c73834515755821592e38c0b789ad9c01282bfa901432468482898a7f4e0650587ca099c4d24a80cb1561202050aa5e2088858bf5065c2be1580ba167de80ab125c0e03389a76c01a829e1e81af1485e40ab12bb6a11bc5660701402b52904e2149c5010b9208b4037457382033e4873d84931684c80658a31940b38586f604442b55a01b8260a9820e0b5e2c10d4537a702902b35b0198144f141140b57a60784522d1027e4d553814025b5b007d13513e0fbc56bab02ac4cf288108251e780ee12a00402845817602962961280bf25939017a8b022203245a85701762d40284491554bc0be930090099c5930f014c2c4d500a31624081d60b0994028853d95028a48a3980a5167d440a40a50be049c9428d076c2c32400de15c97806e0b5d7e0ec854b3b019429a2c00de16ac880518b43900458904df01722c4aa00c81473481ab8a1d2202e85522b044028986041715678c06f8a483805d8513be01be29ae980c8159cd80b21298260a2c5865001802ad8881d22621f8066128dda0af0577c201922911080bb1525641118b429002985614d01462d7b183621502580600abdae02805827002844827a80a414e5180cf1347f60080d27cf05944b203017814a13405d8a8050032c59a12035829d5e82f814467404a8a82f402b05987801942ba0180d71676c80bf92952c02f8944ba01bc2a4fa82561471dc0e4134e8405d8543ca028c4a756012625043c0520af8ba0214daa9702064ca518267156b0c1110a65bc025453fab049c4a7c580a3144ccc05c0a90620b2498b2802a84ced481692422e40648b255a030051b40029428406013c265120143926cec05549643c01462a497014a1642e40520a9ed806b05a49305142c4d700ca14262405d8a1ce40a2052eb701f44d45980dd1445981108adf78063c95c2503082a1b380b915ecec1100a0dd206b4507b901402d6b7814a14835c04a8a0e72052059010012e28c5480dc15277c0620a45d609945a79d014c2c22000a41558d8112121956025058fa3014e2949981ad14d5f803c9b2982025c5a95402d84a96c8115255b5c0d78a2d52044c5789501f44982181af1410fc0658a20ea02ec5397b04c02b67481481616380600b1f3208a856efc02d44af6200dc15d7400b492f8a806bc53c62012a2abfa00a515240c05c8b468002905706601922948600c2147e140508a713a05285a637014e2b145802535c63c0a1926166037851e08017029f5801d02428900a2935224033c9a5ff01784836401481432901100a6ac40000549d503be483b800b9144f6c04b8a730604f494a75035a28b2a80a414b4b00de924b6a00d4d81c101942ae6e80a115e0700b7123b30018cda3c4031e4b60b014624f0680469b46e0037458ec001842c5c200523458cc0841287ba03705314801742aa6981ad14837c06e8a883603f49613a01922ad2f81ad15cc000640b2b4a03e498cb100002a9060048344a080c612c2ae059c96d8d01442907c00ca1548dc0a50b5256059c94fae02922b14c80753573340141331d805b09231301422af3a809415ea4400a92849400c8d8619000a48842000724a49405d8a41ca0298555a5019628218801724a80805c0afe7a01c8d320500a66cd45000014d55c00513508a029858767014628a4f80f8246a2c06992263a0200d263100324be8380a7150b2c05c8a5a8601b0d134d00e6685398049362d0c002133804025c59a8f02004878780a01494000161a87040294545dc012a2841e0004260d380291a461c016cd4fb400b06838b005334c7a004a0b207400e0d2a9a00002948280d225ad100518aa122001097707012a2884580001516fc00812d0b8000058341000a4b35080001483480139a5e020084d9c9b003a4bbf900042517800000ab4800000593ab00606d23c006c355c3c0000a314200705006f008c28178002914070c00e8a018e004450387002228209001f14080000c8a016600a8500e10056281ea001514049400b0a0576011050064002c2807b801e14024c0140a032a006c5010c0030280fa0047140df40000a07e200ac502150026280a58015140cec00292058c00685019b003c2818e000014054c00a8a03e2004c5014100002807f80001407e40000a074200005027a000e4818100001400640000a0014000000000 else (if i<1182 then 0x1270865fe8befc4c8ac49a2137422f7f136931260055050bcfc4896430741580a24a909b94977f8a5ea87cb42dd7a358016f64248908299975f8a8ec05fb029eee45e815d7924680c2ee173f8a64d8916423c3a5c7e209de24480c64916ff88cf3090e4301065b7e2960024290d82e16bf89efc090642539e5a7e265d024080c829967f89f0508fe02b078597e2499e23e80ae92963f8848788f6028bf0587e233a223c80d72f15ff8957b08ee427c06577e2751e23a80a72815bf8998908e60346ec567e27a2823890b379157f8a7c608de027cf2557e2258619420a72f0f4106111c8d642f6ee54fe216aa20da08e4d11a0050904a8fc4abc0466013e8d29ff114d911900604e8a6fc52ee84620161b3297f10807118084c3fca4fc4f45c45e210f3928ff1087f1170057510a2fc424fc43341a7c622c80a209143f8949586bd820dc4456015303283f1223211508606ec9ffc529843cb4113e922880c02513df8a58c089e0351ea4efe2573020a80947a10560660ac8960257724e7e288a4215e0c0738db8046a4888e435ac64dfe2620a21ae087510d500473d8886028c5e4d7e2586222090c3f7133f894c8887e432a2a4c7e2371421e80bd7f92ff8a8740876423fc44b7e29b761cf40c0220ff904362c86e02abd64afe2422a21a80bbd8129f89794086602b0ec49fe2a85a202b0bb53109b85d27c85e021da6497e25f5e1a770bf770efd866f3c8564313c848fe2537619140bfb690a0842ba090fc43d98426217ab623ff1430e10900660908efc50de8422014f30237f10fae108004fc5c8cfc458d441e0189c322ff116aa0cd8842068836430186457e270ce20c90953e913f8990e082e02ec5c447e25fe820a90b75190ff8a3538826432bc0437e2788a20080b743104005f49c85fc5252840e017805213f1505e1030062dcc83fc45e2040a01734820bf1531c0ef20671c080e03588440fe2a0b020290c697101f8a584880642f1103ffe2863a20090d7800fdf89f4287824336da3fe014e411f7f132700ff00580e07cfc4edcc3fa2153391eff11e780f368535387ee023b0e3d7e215a21fa80b0c10f3f89d9887e602b4143c7e247d01f890a2b88eff8aad687de02eef63b7e2a3c21c02097098fb006306875fc464383ea0197a31d3f11da00f940660947ce02249a39fe25e4a1f280ca758e5f88ee687c602655a38fe2485419f308cde8f8084266070fc43aa43de0116bf1bff1378c0f7005d1846efc54e203da01aa0e1b7f151720f6005d8106cfc4c3c03d60172791aff13fc60f508453a86afc4c3243d22119421a7f121570f4004e4c868fc538cc334c19c1b1e6809beb8cff8a4258796029822337e266e41e0b084130f208569bc65fc53980327e240021e28087518c7f897ef87860333f4317e239e41e080d6848c3f8a946077e420d84307e2a2121c900b0d60ef08539905ffc481603ba011f3317bf10aec0ee00452045dfc4b85c3b60199d1173f143290ed0860f685bfc4e7b43b20124db16bf10ca50ec0053f4459fc43f483ae010a7c163f102b20eb00597a457fc4a224395a1a5311d4809e188adf8a527874e432c8e2afe237c21bc50c3608e9005203c54fc4af143a201a9e414ff1519c0e8006478c52fc46d7439e018e84147f1195c0c6b849bc8736026a26287e28d901cc90acec89ff891b5072e435eb4277e27e8a1ca909fdb09bf892d985fa420bce39201a70d133f13a350e40056c044bfc422e038e01aeb812bf129b50cc186680471602147824fe207ec1c480ce8f091f8a179870e022cd623fe2718e1c290a8b408df8903c8641c2aa6a3822183f0117f13a110e0004997444fc51bf837e01044d10ff105df0df084c01c42fc4871837a01ac12107f151060de005807c40fc4eb8c37601a8e80fff152050c7984b34c5ff433c1a372014acf0fbf111ca0dc006b3943dfc54fd036e219fa00f3f111d60db00675203bfc50b2436a01399f0ebf14da60da08669f839fc4c8dc3662116b90e3f13db30d9085965437fc42448362019ac50dbf11d790d80048efc35fc4973835e0106200d3f105a00d7005df6833fc4b5bc35a012b410cbf143da0d6085274831fc42acc3560170570c3f141400d500596cc2ffc4a3083522165740bbf157e70d400651c82dfc5066834e011bb50b3f136600d3006bab42bfc5488c34a013aa70abf14d430d2084587c29fc4fa38346012f7e0a3f143d10d1086193827fc4eca0342212ad109bf131f20d0085f3a825fc4b16033e014f3c093f10fb40cf0849eac23fc447b833a210c3208bf10ed00ce005f1e021fc4d9ec3360179a0083f150700cd004a82c1ffc47c68332210c3807bf10ed30cc08414541dfc5408832e013ccf073f14db20cb0051dd01bfc4b2c832a013f9906bf1145b0ca00467f019fc4465032621700c063f11e0f0c90852ba817fc461d432201ab4305bf12c1f0c8086467015fc50f9831e010deb053f134f20c7004667c13fc4d6a431a010cef04bf135310c600498e011fc480703162170f7043f13fc00c5005731c0ffc4f02431221854703bf125ad0c4006c1440dfc54bd430e212465033f113140c3005992c0bfc4250830a014a1302bf135100c20842b8809fc43d8c047e2b01018280ac3b80ff891c886060330d0037e23a5018080bdbe80bf8a4cd85fe029fca027e2668417e80d546007f8a85a85f6425de8017e237ec17c80d522003f8a8f685ee032dba007e23cfc06c02c2d3885214de701798aaa680d1c586d312342a5ae840e15d4cc3388ac8fa0c585466a0b442d6d205f31487041290a895e1ff058738097e2ab3087a4141bb01aa8b327022f8505f102c22d0f280e7168c6c1bb8a5180188c554b70ce82b8df8785160f981ad8b53680d9855bb50c002cfc38b28142b402bc0b54340250537ca0ff02a6ad02e014a6043420b45c21070583390ff22bd7003661670504040ad7c2044053370097a2d2b387a41559683f10a3d420f2456688091e2a74a826f15c8ac13c8a4dfc207459dc7029028ad4820f145cbc23e0b1c781ad855a2c0688295a602f814142006792f3de28805a2c8117828800080a16099c1110abf5011a454c480bac2a7ad02f7154e3c17c8a92c8284452e270bbc2a95b80a01426bc2e30b31240e7052ac405622d783016015df945098b49800ac45172b02922d0ba00d714a9c45108b0e5c120850c4c088829c81855414fcf84288a5ba6162856be60aec2a717816314125022c0afc6204a8542a30b8a2843a832014e48433d8b3e2209b454a6106462b0d58159165da43fc8b21ac06545ad0f04322d5c103661672841388af25415e852faf08aa2a76b85bd14daa42df8ab77e1870531070128286ba819a159bd018c8a90880cb45a0de0a162b9fb03ec1644602890ac2fa1d8c581eb06302ac6587a1164dac0bd8a70fc10d855f5f0c1c29eb882fa16818006f0a67b8225457b4b04d22b3f503e614b5c40a48ac14a07e459e8505e02a35102bb1453041ff8a467e2700569e60a1429a9b065714510c2340a374810ec51213091c298918258151f380cb8a0aee0fa850f9f06102a12a86a115c91c0518a0c7e0f48525a00f8c2ce1386a414fd300a58ad5a405f89823604802afee81e315ebe04210a44d220e054ee1030c2a606818415d2102360b54d20c50570a3087028e4a03fc15158430b8a95260bd455a1a10822cae103291675cc0669358000d0450f510a342b0b206031697044050a2c9e0c545ad1d04aa2a8bd00c8164cb41318a2834039059b120aae2a0748622145f0c2708b3b2c162452215035a2b3ae81be26117c1d38b0d3c19c4558d1 else 0x1bac068b5579fc554386e90198005e3f142d51b9c0471a977fc4d6506e5214d6f5dbf142451b8c0616a575fc52ff06e12151f25d3f11f3b1b7c05639d73fc552406dd0107945cbf105ac1b6c04714d71fc4483c6d92130215c3f13ccf1b5c04e6dd6ffc536a46d501a45b5bbf13b341b4c8658716dfc4f5e86d10117fc5b3f10fed1b3c849b656bfc449b06cd0147965abf11aa01b2c06792d69fc46b1c6c90122535a3f10dd41b1c049c8d67fc519706c52194bb59bf11c7a1b0c060ed565fc53c386c1216b41593f13dfe1afc85a5f563fc4327c6bd21220d58bf114311aec05b6dd61fc4354c6b9012361583f10ccf1adc047a695ffc4a1b86b501061b57bf106091acc853a215dfc47d1067b816f38573f1273c1abc85af215bfc493246ad01583656bf124c31aac854ced59fc55de06a9018156563f137fe1a9c058ffd57fc427006a5010f5255bf12fee1a8c8652e955fc4f5ac6a1210cdb553f1099f1a7c048ab953fc436e469d01339854bf123012a3f8969f8d34024ebca87e23ee834c10a09ea9ff89cfc8d2c4315d6a77e2294c34a00d80d29bf895030d24426a7ca67e24ede348008619a97f881338d1c032afca57e23d623460083ef293f882e38d1402f23ea47e2a122344009411a8ff88fcc0d0c0215f8a37e2055234200b98828bf8982e8d04434276a27e2aae834010a952a87f8ab4d0cfc430b7ca17e2744c507f104e619ec04c93940fc48cdc6790133824fff145ed19dc069afd3efc4e814675213a994f7f14d3d1348045f5c78a435c165dc814dbc2b9f094298c72050820cdc4270769e7e2917a1a000d4c399ac8573c13bfc4356443dc14a15334009366275f8a3e08cb8c2ec206650106264e7f105a3193a85d034c3f035c7437c21ac3730860a00c8edb04ad0cc93c32a96441817ec332e109b43a71f8a5c98cb4029ac09bfe223fa1cf10c4b48ddb867cf8833c22cd455b810f4a301f0ae5d158f86889ca7d03085c5fd81a6b817df0ac830dc284977cc9c03375c9b7e283e232610a27226bf89c9b0ab30302c8649215a024d3f146ce0bef04d1c4c8c029a4a99fe26a3e32200a24ea65f88bac08c94279905cdc16b201ad40cedf0cd104b3906fd02125c328610c1630c30b18b0e65055334923829b6854d21478319d40d4fb18dc05b2fd31fc437445d0e1aaeb19c008c6718cc863a7530fc4dcf82ff01112631800d5aba5ff8a869896202fdea4ad61467020660c04917180648dc786c3292e326a1345d184308db68c4b84c0b4681c2fc9e352e17e5d289e0c9cd1586069c788cc831eae428414ded24880d5c9987c863c252efc4d7c44fd618bde2b1e085328c07863194619c220604f28115f530c00ac70a5bf8aa438716c34cec4624162bc1cab09a080c23866084c24423252967e2696030810d254a57f8a6aa8c1c02c8a6957e21356306008952253f896db8ba0832446456e1544419940bd36181c84e8f528fc4aae860501498849ff118de180c06877d26fc555f4601012db3497f1459f17fc06900124fc4f1985fd215aa448ff10dec0fc6047d9091702123a4e2c1311d1b660968e97dc043f2122fc4d35c38ba11db118b40998d13ca842a24be402843490fe255c81fbf0b17017bc05a3c920fc496545b50195e72f610961b23ff8a9f287df022dc43a0419a6b258a09d458e380510d484442167a5b9612c742f200b5e1a3df88655890a02d69433641acf92f000cd54a3bf8a13c0bbc035b248e7e254ba2ee0086dd237f8982a086ec2b2fe5bd0148631d120bb4b0d4a05ba34a43033c0c4ec211c7118720a0050f37862cf48f642764836ee105e12e800b881a35f8a0178659c31e4a5cd013439467f123e5132c861eb4946424ce8417411340228809d6f946a052838b8c033c188c7e23690219f0b440970c86467517fc49edc3a7019c2f2e000b41622df8933687a90294da5bd21494d457f12bb016ec043b0114fc4cdb05b921064744ff1502e16dc85c33112fc473bc5b5216f88447f11d4f10bd05de3080b8316ce5b121848e443f13ac50f1f852d346d10221525ad01264243ff146f80c0d8648a4837428e5e312416541260a09a7c8d320529ec648030fbe3f52186442c380a821168c0569e90efc425a44f0c10cb91d860d760960184db6ca67c24d82344c120bc263808299166c0517b10dfc467144c7e1a6e2290d0cb9895e8054b9c7b182290057521953f223c0a6f60d59064c8cacf82dc165306108bd21010b0ee0f6a8423f8887022ece479817e9929180ad86942186567c82f4235e2589012fa8433f14464161c044fd50bfc4c54053321050d2c200a8b7215f89969881c420a042f9c14d8a26ee0c5e0213f8a4588aae02fae846fc135c02be00a804211f888268af4425c9683fe244582af908d630dea8427d106fc427c0575019376417f11bb415cc84152d04fc546f44abe171511ae008a2a1471858ce8a600297de3d64191fd1c380c06a951406050060bc3600c56901a86b40ff12c46159c86848d02fc555c456521185d407f13f18158c84878900fc40ffc561215be83fff10d86157c04c09cfefc4867c55d0188483f7f114c4156c05cc64fcfc4c180559018c3e3eff11aa3155c046c68fafc4d7f43102129502aa00b63e9f3f88724894f023f1c5510140de3e3f114490c7084d90092a42ffe654d2149893dff12ca9152c041dacf6fc417d043d6199511be20acfe93d104a59c9898209f8545218c863d7f14bc60ec305d4fca8402239e7a7e25cd028b60b3f712d3053f40a7c42c2bc79fe22c941c930974894ec06c084f2fc54958348e16e921e460c67d8e1f862760978425d284cdc18ca51d3a0ca7294cc86ae8cf1fc5407047f216bb6298008d1f1e1f888f58a5c03520677fe258c8238809c6c14ac0630fceefc44bf04b4c1113223430bec0149c04de0cedfc51fdc4b66199591ac008fba948c0593ececfc42310521012ed63aff145210c90050ecc7c183596a33ea1058d28e00d12e9d5f8aa600a34021a6c74fe25ef81fd709a509422049cf8a2c02cb3a747e212181f3a0b9bf91e684e2d0e7fc51e14511016b8c39bf13dd70eb9041a90630824c1c50d013f89397f115ff0ed2048984a1402f5b4727e25c5228410b7e81c7f88f540a060338445050191a938bf13f09140c85e800e1fc50d70481a1a8fb28010bf921c1f895c1883382e8604fd017caf37ff1497d13ec06a9b8defc540d0459213a672134093c993dc056f2cddfc4f4143f58124b927a10abf11b9f8a37189e402f4906dfe2a18827810cf5a9b5f896b189dc427c1a6cfe275b42760087ed1b1f89a6d0848033e5a4e901757135ff12fdc0cb9060de86c542da324a1e1892127200a23f1adf894f289c442aa206afe282b627000a9351a9f8915507a8c3395a4dd017c2534ff1482112860511249b402787c697e2955223df0b9920caa848050741c2b3c836261950f21320ccee8da186a1d89a442149e68fe21e4826810982d9a1f890d8896d42112e4cd01871b33ff14efc132c063020cefc4645c34281127a25fd0b0f4931c8697e0cdfc41560466215f44262008241199f882fb8974c209664c101546832ff120f412fc05b1accafc436f041341614525e00cfe2993f88d78897402e8ce647e2a7281c2a09645100f049e7c96c02f61663fe2a1e825a00ba9f18df897a3061502ed704b12150c3317f1480f122f847cac87e033d744ad216851313f10d0212ac055848c3fc486f430581954a18570cf9c929c055c4cc2fc555b8372e1062723790d0ae128c0449b8c1fc4ba904a121769a303f149350c29044f4493c02d4365ffe20f7e)) else (if i<2364 then 0x4f3f89be2927242ff633c7e2948649b80ce6b4eff8a0f4126a4247733b7e21a8849980ccd3cebf8a1d391bc029868930211f1c9d3f14ddc24b806696e73fc509448e261060349580a8ee4e5f887b0125202240938fe2658249380b2ecce1f88508924a42ce6137fe29cea49180b1764ddf884a71242032e3136fe282d448f8099cf4d9f8917c11f382b29e91c011b509aff135ca246885e4da6afc5098c9182164369a7f1574e2458049d1a68fc47dc48e4c1807548980a41fccff895ca922243328b337e2a61a48780ced44cbf8a19c121a026f1d327e29d0e48580ab5fcc7f8ab0092124346ef317e2054c483809fc64c3f88b04120a433925307e2220e48180bc17cbff8a88d920202ee672f7e2a26047f8092a3cbbf88ff011fa43112d2e7e254c647d80af23cb7f89de811f2422dd32d7e27da047b80c65bcb3f889c611ea023a432c7e2183c47980caba4aff8a09591e2032d772b7e23b7647790d06acabf8aa2d11b09b5f9a8ec2143a7953f154d823a8858d0253fc55af88e8018ec994bf1133e2398061c8651fc53bb48e4218a16943f12a03238805d39a4ffc54ff48e021664693bf1573f23780530de4dfc442308dc21053c933f151e72368853dfe4bfc52319c4876004ce228b007770e6580f6f8612c01a281741932543220c620a34805c9d24afc4ff0c8d0011a7f927f111df2338862cd248fc4a8908a2a171fb39e20c1d8232806121e47fc53d3473661882b46380c89cc8df89f77118a0208a922fe20bb236f80d045230805542644fc487608c0013cd990ff14aa31fbc8619ccfad02bbee77d0144f545d80c91ec85f88da1117202138b20fe2078038e70b6aca2d8861a0640fc49b6477981ae10459909154c7ff88a3b11390226e287c6153a142c90d45322b884c9963efc51c588ac217ccc8f7f12c3a22a8843aba3cfc420b88a821ac7c8eff13e79217c047a3d12382203e8a401a92d8ebf12b6822888512a639fc555a08a0011eee8e3f127332278045e4637fc4e07c89c219e378dbf12e5f2268053c1a35fc43e64898010c0a8d3f1030f211584cca0fd7432ab27f30113a0449809c0d467f8a431912202f4a1197e25dfc3aee0ac991a7084a108e3d42528677981453144590a495463f8852f9112032693187e27b723bad0993a22180413962ffc41284884217d4f8bbf10a7745bf8a7390e564273b48800154c98b3f156c421f804b18a2bfc5163487c01a1d98abf1558c21e806521e29fc478488780178e88a3f12e8c1b5d061a750ea43052d13fe2a86643980d0e644df89eba10e242563f12fe2640243780c4b4449f88b3b90da431a2111fe296a8435809301c45f8a30a0f9803423110fe2560a3c320c0fba19886288a20fc4a82486421625a87ff114fa1ba585eb010c24256e70f7e264fe42f90be77c3bf8861e10ba4334630e7e2a69e42d808530c37f8815190b2021fc70d7e269ba34ff0a1b09a5b0614a10aa02403b0cfe2160e377a08331214885bc3a18fc476986b5a10bcb4279088d1c2ff883f18e4fc2e9c071ae11d7542590962d42df8a914909242c6210afe2ad4c3d600d3771b9d0600f108a02cf990a7e24c7a421908d00427f8908f108242e775097e2904e41f90b0dfc23f8ab41107a4297ab087e284cc41d809fdfc1ff88a920edf8348ba7a6616de539780957320d8047d260efc42bbc834216099837f1565820c805abc60cfc435f467e0160f2417909ae4417f89b73905a42d53b057e21a82415809dffc13f8a54110524234e5047e2443a41390a388c0ff89621904a03192b037e225b6411809ca040bf8a4660e52c2772c82021accf813f12973207804f61603fc52b347fb21929e36ac0b3bc1fb70663f50324277d3017e298d640b90aac7403f8a0a30e6303480f007e2176a40990988b3fff88d9210220250b4ff7e24134407909fe23fbf892d5101a426186fe7e278003a9b08e999f6d05f2150124344b8fdfe228e040380d63b3f5f8a998900a02b35cfcfe2ab5440190ba5e3f1f8a488900202ab3efbfe244e23ff80972dbedf8a2668ffa02e78afafe2a4943fd8094a4be9f8a2b48ec7c28d867f80126877cff147671fd886536df2fc503a46b1815a7b3f990ce88be3f8976e8fe242676af87e28c883f78090acbdff893680fda432398f77e288da3f580ab5b3dbf891ac0fd24356f6f67e2425a38820c6279f98058639ebfc4ecac688e178c83f190d542bd5f891088d7e0243707e021467c7a7f10ad71f788475b1e8fc53200714811db93ed909c30bcff8a5998e840281287d801664179bf127391f58057061e5fc428e076841a9eb360908a639f4886b7d5e4fc4aa647d021749878ff148f01f15868298f9a4302a6f17e26f24787f13bdf1f2884c0e1e0fc471ac7c8012b6477ff11ee71a42041de0f8a42c1c0ef7e22a723e180c2a63bbf8a6b50f8202e6beee7e2a4fa3df908a153b7f884d10f7a435456ed7e2432c396f0d0529ee884dcd5d9fc52f3c7b801424f763f129851ed8849939d7fc4b5b070741432338100cff01ec885314dd6fc50b3c68ec12f903c7c0d1e89eb8860ab1d5fc557207ac215545753f157031ea884fb99d3fc494d47a801a8b574bf12d001e9884cc9dd1fc516c4777c112a13b6c0b7af1e8805d865d0fc4c3b47a021271a73ff12de71e78048621cefc4393079c012087737f10a831e68041491ccfc411e8798018e7772ff1195f1e58062bc5cafc460c0794018543727f14d5e1b44842288f2202548ee47e23fb43c780b80f38ff885b68cee8344e678c0186a371bf14fbf1e28053a0dc5fc4cca87880184c9713f14f6e1e188635edc3fc4d854720e171ff3c180ab03b85f8ab3e0f0203109ee0fe22fd03bf80bc70b81f897490efa0289ecdffe2539a3bd90c23ab7df893548ef2431782defe26b8e3bb908da5b79f89a628eea02baeaddfe2789c3b990a97cb75f8ab380ee2431a7adcfe234683b790bf8fb71f8859a0eda428afadbfe2ab4e39e70b33e9da885a48db6fc436007680143a36d7f12a811d9885d249b4fc523f0700414bbd3b1909c18367f89b198ec2026e68d97e29fea3af90b5cab63f89eea0eba02d7c0d87e27dd03ad90cb0535ff89ec00eb2029a2ad77e224543ab80cfd935bf8a1510eaa430afed67e24a463a990d143b57f881a10ea202879ad57e253343a7809ee0353f88a1a0e9a021678d47e2063038560cdd29cd704b61ce92021962d3fe2608433ec084c59d1886ba09a6fc4f91874401180f697f137771d08858fe5a4fc456107402199d568ff152d41cf8850255a2fc4eb2c73c211e7c687f14d0d1ce88442e1a0fc42490738019b1367ff11e901cd885eb559efc460b4cefe2812439990b7f5b39f885ce8e624291e4cdfe2182439790ba61b35f890650e5a02da26ccfe218d839580a499b31f88d170e5242f0becbfe22ee039380a32bb2df88d440e4a42d68acafe28e5639190a20eb29f88b8c8dcb824d0072021aa5764ff121031c7805e2e192fc4baf071c219743647f11b4e1c6884742590fc4125471801633d63ff127871c58060ff98efc53fe07142142b9637f155f21c488521b98cfc42d30710214ab662ff116ef1c388607698afc5548070c012e75627f144eb1c2885448188fc4828070801171d61ff10f1530df88d068de642137c70401419f617f1157b1c08865ed584fc46e7c7000111f160ff132b81bf884d6bd82fc52bb86fc0137b2607f14e121be8041c1580fc414406f8016e375fff13daa1bd8843aa97efc420ac6a78164cc379808b442fbf887f08de2021626be7e2060c37780855f2f7f881620dda430d44bd7e27308 else (if i<2955 then 0x2e2485ff936afc552ddd70b603e1eb4eb00202df105c7096ff02e7d4b83051b51deff34457ae0414fc737afcd092ab7f011ba0da7f1112b2de9363fe16f8024813b47e21a465bd06a0c8f59fd80c240003efde80001b545c0000bbe9300004d5a140001f558a0000ba6ab000039c2d80000d023d6e0425a21b3fe2a4e85b700bb72ecdf8980c16d8420755b2fe202e25b5108038ec9f8809016d002f583b1fe25c4c5b30098da6c5f8a36a16c8020231b0fe2027c5b10098d06c1f8925d16c0424a51affe25c28eae0b001d754a58084ba946c06e1d4436026fe9d5b013af4c75807bfa586c0117d23b602f3e8c2b01fc7451580737a10ec05c9d02d601815a900a29bebdf8955295e79aafb8b4f014e2ed77f110262d340558675cfc55a14b4b217768d6ff143352d24849cbb5afc4b784b47214376d67f138ac2d140656eb58fc478d8b432133e7d5ff1452d2d04867b0356fc444f4b3f0197b2d57f11da32cf48567df54fc491c8b3b21252fd4ff110e02bf734c85d670433747a97e2a74c57f20ba73acd404a8d751fc47f5cb1361893f59900923cea1f89290164002f2b0b2f017c0fd3ff1481e2cb40592774efc49e34b2b014e39d37f110232ca4854d834cfc4ff90af80d2c1e59300ba75697f8985596480283cba57e23096591009013693f894671640035757a47e2a02c58f109b81e8ff8a4ae1618821ef6b1b011e37d1bf10be82c6485c05b45fc4741cb1721a354d13f112992c5485cafb43fc474acb13217a1fd0bf11878683f8aae5962002e7dda07e25f0a58710c07067ff8aaa51618433bd79f7e25bbc58510946567bf8971916104332539e7e2a5ba583009e72e77f8a5b3160842f9519d7e2592258110ae1ee73f8a75a160002eea39c7e2a39857f10944766ff8974ab9f82c04c1cf2b601d7e753b009ef38fd80f5b9b0ac0539cd3960164e668b0079f313d809ff9716c010bcb17603eee55eb013ef28bd8098f93a2c0603c949602c2e44eb00d9720dd80b4b8f86c0267c7316020857510d2fce6df8a6f414a982d87aae70167e2cd7f107652a51850b3734fc421e4adb010b0557110d018667f889b414cc835b9cadf0126fdccbf120a92b7484646331fc489a0adb010b09cc3f102e229b3858c295b00221f997fe2636651f208791ab54044dfb2efc4c810ad30116cacb7f10f002b440438932cfc4d500a2bc1a75155070cb68ab348538cf2bfc520fd957e2709856500bf32653f89b931590430433947e26f6051306c6c7e4ff88e6d148c82c8beac3016d66c9bf13e282a1e05a1d55800291cf92fe257d255f10d3e3e49f8a63715780345b591fe278a255d0093d2645f8a314957002e43990fe2184255b00d368e41f89d07156842aa978ffe2adfa55910c815e3df88d909560427f678efe2733e55700a41c639f88ca395584296698dfe22db455500b282e35f893d4155042fef38cfe26fb4553108812631f883a21548435dd98bfe27d2855110c52f62df89564954042b0558afe28be054f10be71e29f8862115380228f389fe2633654d10a71a625f88fd6953002f7ad88fe26eb254b00aee6e21f884e6152842769187fe233c654910c95de1df89470152002e0ff86fe281fc52140bed3aa3485856b0cfc4591ca8b01ae8ec2ff129372a2405a5270afc41a64a87016a4bc27f106632a1404c36708fc50f80a832113a5c1ff132192a0404a60306fc5131ca7f018ef5c17f118b729f48640bf04fc4a1a0a7b011747c0ff10ed629b88596014f042e6e3817e2406e53b008c89603f888c414e802096f807e20c0c539108c01dfff89f0f94e002d2d17f7e20e1053700d39cdfbf8abef14d802409b7e7e217c4535108de4df7f89a9714d002375f7d7e26cae53300d4eadf3f8963c94c8031d4f7c7e233005310093cc5eff8a31794c0024bcb7b7e28e3852f00d8225ebf894af14b80315717a7e22cc452d00b81bde7f8a07014b0434f23797e298f452b10baf35e3f8a4c194a84340f7787e2a91452900a6bc5dff8884a94a0421bff777e26180527009879ddbf890e9149842e1bf767e280c4525008a375d7f898cf1490435e19757e27d1652300aff2dd3f883d99488434b77747e2760e52100a194dcff88c0794804278db737e2994851f0089b5dcbf898fd947842d76f727e28f1651d008b955c7f887639470030d21717e2994251b108ac65c3f8988d14680243c7707e24a9a512e6ba8428c485c966dffc500e0a2f019b93b7bf141e228b40472b6ddfc4432ca2b217e75b73f10aa128a406c15edbfc54be1c6af60268e318b0134f171d807038a22c0610a23019309b6bf11aca2743049611252029ff4a1f01ab88b67f151db5b1f89815143842569d6bfe2a59c50d009f8edadf88b1612de820a42a0be1965650b10be035abf895b714280310bb6a7e22dcc4ce808d6fa513858fe942002814169fe22b2048f80acd1a8340424a6d2fc40d98a0b016706b47f12604282485c272d0fc477f4a07011276b3ff1332d2814041b0ecefc412e4a03211235b37f106e124f686649accfc4a9d499d219de846b66d6a3a7f4859ea6cbfc438a09b4213b7f493c0ad9fa7a106533135082922c9f7014be6b2bf111e8273184207d3e802d67364fe21c804adf082e327c404e8dec8fc5296c9ef01a7e5b1ff13a6e23ce055aa5231c2e34e9eb010a48b1bf103f326c205956d3d002d7e562fe27dbe4f300a23c589f894f113c842273b61fe2101a484c082ff27840572eec2fc4f00c9df0163e3b07f1283b24a705d4513b802ace5607e2aa9a4ed00be24d7ff8a47393b0432f0b5f7e238764eb00a83157bf8878613a80313df5e7e22e8046e3095bb274404d2c6bbfc491bd5d7e286ac46cc686d723790461113984332975cfe2a6144cab0b0c1a724066666b8fc4789c9c7015276adff122a42714846d5ab6fc4873c9c3014190ad7f1156f26eb04796130f024fba9298112e54df008c46d69f89bdb1378429d2959fe23e944dd10c1fc565f89d05ab1fc52af89b721395cac3f135be26d40699ceaffc55919577e253a04d900d199d5bf89e9d936002b6d3567e212904d710a7aad57f8a44e13584222f5557e2144c4c1d0a7d4255d05f87135042f0d754fe22ee646ba6c8a4237904610d3310336e69a3019c71aa3f11c9b2684853c02a7fc482d499f215516a9bf1414f2674046b82a5fc4428499b210ef7a93f109b7266485123ea3fc45dfd517e28c7c49ea087d32654850e16a1fc5584096d4135ce4c9009894d41f8909392afc3127898f019796a7ff14098263406120e9efc533e098b01a309a77f13c7e262486318e9cfc4d5d8987217006a6ff11e0c2614855efa9afc51ce8983214b63a67f1429f260406042a98fc52d2c94b6191034bf10a0c252ff892af92f8021fe74b7e261b64bd10d410d2bf8a66a12f042d9674a7e28cf4477a0d28ba44f0470892e8033a3349fe237924b900871b525f89aa191c582a05896f21a2cfa47f1025225b486026e90fc52c0c8f3219571a3ff1513925a40440328efc4c378935c1a1564b310ab3151bf8a35812c8028fc9467e232644b110b530517f8a78592c0033aff457e238be47530c0e1257404aeb689fc5113095b014dcca23f11152256406a06a87fc55c3c95701820aa1bf13837255404d13a85fc51a189532178a4a13f142d22544065d6a83fc5052494f212315a0bf112ab253404ac5a81fc4810c94b215267a03f11dd025248537527ffc45c109470166709fbf1088e2368853df528842e3073efe215ba4a110a3844f9f885cd11e602e49e93f01a7619eff13b4624f4044e367afc4bb6893b011887 else 0x1bcfe20000dfff3000170bfb8009bd8fec0785ebff60176f5bfb003d709fb8006bd5fec076dea7f6038cf4ffb01b17a5fd80ce3d1fec04cde87f6023cf3ffb008b79dfd801bb83fdc0029e6ff6028af33fb0034797fd800fb82fdc001de57f603fef27fb01c0791fd80d5bc7fec0659e37f602d8f17fb0142789fd808c3c3fec016de17f60062e07f70004783fd80e93c0fec06a1dfff60254efbfb005877bfd800cb7efcc0003c07ee0007ef3fb01bcf77fd80c97bafec0357dcff601035e080cc27ef1f88e92977e420185bbfe2012c5de8092cd6edf8a31d977642c5fbbafe22bda5dc80817e6e9f8807fbb84ac05d7dbaf60319ed8ab0142f6a158041fb472c04b7d99960248eca0b01b6f62d5806e17319a85fab974d8a9d5ccb0c75baeb0143c2b7dfcca56aba841362b5d290cacc2ea0847a9b73fc53488ba2218c7b5d290ada2ee5f89e5d1740023c2cba2217e79dc7f137292e8084cbfb70fc4a08cb984d1246df3f325be2e6f0699f5736432037b7fe250c45cc90bc7aeddf88baabb00ac0135d7cb602ba0001bbc898000ce691c0005ea18e0002b797700013a96680008cbabd71e4251a7b6fe224065c6909c846d9f89b5d17164326efb5fe25124))) 37 (i%591)
def rfX13 (i : ℕ) :=
  if i<890 then read (if i<312 then 0x1401f07200b801784622e10007005c0c0005044806bc081002846d0010026052c01b005005b029c24d00202c2028c054004800800a80230acc9f000288af024c19a06b800a0014036004c6441aac2cb2ab002000a4008183823400e801d002800500ac0a706fc03e00b402b0454006037c3aa00ac007023029600140a40638029192001e06b00070148685028800408240172ac452b001000d025cb2a0460293052800601140050e3c0791d2c019025001f014c00625b885200100a701ac17e00501ac001c4ce058008f001002809e822000500ba01d80060ba8094051c016016400a0014036004c0f8030001106b02c922f400a0294004284018f00681542ecc0ca00a400a03209e405584920020148201002000a400800dc00406ec012088402a008c1fb1b5800a06b491b008002900208ca01b800712f004702eca24225c42a002806f05242b9001804600141490a400292994011015c327034400a00c8004175014b05040cc01e8315001801a0288004082498a00685f90a4c028001803d018400406f80a6011c038007c24c02980080a1000416e80a1006419d16f80b9001804500440c90190157002004800100ce2448218052031e013400600600bb005408010a800a06b407a133c00600680111114064025c00802ac0040f440cb2a80abd03f8063001804502502a5001c88b0068101032400700480891168004273401703700a501e8a10001801a028807c1808006011008f001002806b871a025000401b49980110005012425d2b880dd06b401f22682c80028014016c15e1980008082c6c3028000601141bc004003500187090e8c01505a0006037032002e804a00182ea02ec16720d8091002002a008c16402e000a004400428e02620228789042001c00ec00a0014060190c0a1011806810480070c2029600b402b05280060ebc08f0010028025c5ff02941bd001c017021400500d801310782940a48015001c14b20e47f00fac007005c08500a8004061c25c03701bc029004d00180180f24149018c006011402a008c8a2032c00a012000403e455603001ad195803a007400a007820a001c0a12bb80bb072c897001804600a802c001c2db088c04f001078d052c01a02ec16701500120020005029018e005c4f2008802b2bec0d10028005007c0a706fc05e029424f00a0b00002842006b0013001808805dc0150328006276c014032432d055c00800140e400580a10498a4500100132888127158442802e401200202fc0324013001808813ac025001c11400600a21e10007007405c00c800408b40fc20840141e78076001829917180c902a4006011c09400ac2ee215c00a05202150160017002802a02e80072d843ee02ec434001c04c006400513b807f24100471bf02e00160017002809404f4028008400800140c901e47460064011015c13e025c00a00a80a407040bf002002200ac2c0028400a0c2c01f05bc4b900285b1010424c02980080014010153c1ae022c02a032408d00183760248a3502802c10028014072c0760018880097c00e001cba0037cb77001001303f0822028801000d400604940050a140a0009c01a178815500e801d002801e00e424c0298008001405000700cb1b840c8040006300180450198608004c16e00280a201e81b6001801a10801ac018c006011407b06e00071c9001b005005b09300a60020038007ca6a1b78008243c01f014c006037850b2dec04a00180dd0a900040098b72006c8a906b02c9270800a01d0004005825c03706b200100a01a2c04500500cd001c87108641b9007c0530018223020816c2c2c01700200cc06a004d001801806601ac001c4ce011c011032400700d0355082c7670070006017405600400a00b0400a06b4515007003b00282731cdc00700a403c005005b02f840a00201ad14604cf001801b10801ac00700060174148175c0130018088001443401e4a030064014016c814042800800140c92ef40171f1c4bf0290007018804401840041200097011c005014001c0ff4a2c10801ac00a000600f419d216c0b90018018008802b113423e0028014016c5571340008004400402e41c9022801e01cc16800180dc00140a301fc208011c0400b281af177c0080630330001c0a607f80a5162c054004800800141dc01e414b00641b91f2c030001822300a80230b000a100280bb072c016001808416000a3001c04c0064250001002615a401b02ec3210058059002820b01e80a0001801a00a800403e417103000ab001012c032c0180630488001c0a60068b5901f02da001804408500150200ab90028068025400729e83df01680150dfc17900200c8040004d00180181e8801f04f809700280bb001019f07c0045028878400e801d0028225001046f164801906f00a418d000601100050524290130401b0320010001c0a80d5019d07980b900184f9133400406bc07e011800502e8b0d00303ee02ec02b001c08c0bac0a500540be170000805502f90328a1d00280a5007c053001817c28240c9007003b002800501d48df005c0de001405000700a1049878000100a701f804612383bb00e801d002803200103b511840c2029487500a002100203530524007077804600140ba007019e21980bb009400708c4018001401f1180947030808f001002810e82dd21040a4001c04c006402a118c08d00180c00e3800400700710888094001001615ec7e5096002b001c08c2d2c0ef0c6400700a403c2b5800406ec06b088436c10f8007007405c052042e001c6c500681ad14d8028008400802ec01f001c1f60bac1481a940280084008028800408240121f542920094007052c0180320100007000601740050054103032c08706440d30150012002083e035c0540048008001405000703080a5091a06b0028211400a001483203f406c011401100100f927180c0133400406bc919092001e03e800701480c20e701b8001c029088805600405d4052c00a016801505782f1002002403240a9001801902ec1cb0134006006054400ac007023022202ec666001c0620110011067000702e0976199c0ba10ac3c5002802200ac16402e000a013c00403e4288006805a00545090428008031400406f80a600600ab001052d032c04604d816c004c0550020005052429000488e70c9435d001c031088002a0bd415e209400817c00a4001c01702141dd001014a01f8046051809500e801d002801e114c0ca0f4000a138c015001c077088405a005409605140082d7007c03280060110892009400706b801800140ba01fc19e011c011053000700d00df010048504b00cb0020a960a4c14a001804701200040848179088818c0038007029857106b401022f00650020011015c0b9059400a00a8259136c0b8002050310a00b90074008013c00410881ae00680bb059c417007400801d00040058461030819d01a40b90018b9602ec06e001c5bc011c014001020611640df06b401f001c4a31a10117001057718140450014b9b07200b800680110524b6d1ccc00a074400427e460301141ad009400723a801801bc2930528006011801e0ffc0a727f000a01d000400581ae05880bc024c0a713b000a00440571a343b400287b600100ca01f804601a00ac001c2db088c00517bcbc8004822000140ba01e419e00641122b1402000a40080c5c025001c4df00603d6005400701dc8a4010042802e4253002053e00100961358045032012900a00210020214052403a007400a001404925900a1049818c2cf0007029804402ec00e001c3e40bac14800400072db014202ec1cb018c006011451200546530018143 else (if i<624 then 0x1851a27007003b0029e94202a2ad010c00a0051f86032808100280051d8007f770c04711e80690c1400676000051191e2400480c00015c85025802700680057ab002800b80c2001405000720e72cd843502e842b87d400a250401f8bf236200280050239fd000a40de7d480938d70097002800502380fd00a5d2100aa06f061c3c10020429848802000a400802ec1cb8a78006006c0bb01e9a83001801a7c4e0400d8090b002001106b2204001874f01d00040059b9b088ded600400350018a3d001404e0975e84006c0140254076001a087055001f032a36200282140525d897bb400a001407516b00177a900052e003430049c260bb227f02580290028add7220054004800805a80048628078006026d0011cba01e001801f40ba001e0590116346747009605140081b9e3641994006011c0bb024e35c10a800a0a1000467ac0a1006000501800ca35980460f9c02b001c0b8361042006b1556001801b004425e5cbc00603780ab001000d032d6af0014015590c2f1021c0400325480055c00865f12a8001c0120224005023997400a43ad0078073547c006168c678034d57263b00080248108507c80100280115d38064052c00806b400430610d000682c601f15c50018044465404118a00cb00201ad00100161128f5e0044004531c09702290cb17340070e3404600dc00406bc01263cc005004018e4aec08b00c800402e41c93bb0005274c0fd35f00180ca13590b00029002801402900074c9417d05180952810c4700291b0055452d032c00a583415d007003b002813c025409053cc0080014050007179a037800f203409600198a60051881001c22620e0e6100ac007025cb2a0044149019101a002002200ad4fd0f8400a56a069c04f8097002867d001006d3bd804431583bc0150012002007d2d58007614c0450014285028000c3e480050770016052d69d02481ac0b25525002826d06b02c9499000a50f406905a000603713e2004024c0298008129800401b5759011016600414320194008574000400bc0290a6c0bc007c0a74c6800a0518095402c0120028214052446f41fc00a012000431b97e00a5416602e967b02440080014050007095752f401100110c60a8c22046900c901280061f1d208020c01602840083c20083005814500203b7019d986004800a003cd8f05a00060370005025402800b8c8e51f159b02581450020094051c042367400a001401f45781ae01780940104bfb1544008001428500a002e37dc101004000756dc77806b45dd60a56e20021002116c007012c0dd5c40c840b000a1002800506b0070007566058c1419001c04c00657b7123c01c042800800780730328006627402d00acbbb0018d3d05217a5001c01d01700140de4ed7020400a00dc0044ea8012088103c02b001c00ec00a045c00401b570b011004f00102d6654401a001401f631009701783670040035001982c01c801f001d93409a525a0a4c14a001801b0c8000430f80171470048001014a608c6cb00781e0550c14b002800500cc0ca23fd8ea001401506398f6021d579643801c052c0080b6000417293660114037001014a0048eab032189b001c01d017197a0324016016400a00140155a88179088800500413fa5da408b329400400bc0290b74db5061002000a4008004436602800065ac528b00101bb005c22161b416c11706b60020005007ce102f4005e013c0043a100a100689c12c781af438c00a3f9c3f0001c04b088c148005408052d000a03ed1e1187c006011cc65044c02800180dc00a96ba0234006037c16602e93630074008008802b5ddc16e0028cb50324585004800a3eb00040280a170110657001001c01c564e06f00a401280063ad8cae193c0420a2000a007807362100060b7d9cc2358013001808802080d35bf001700201ad0a092b164a00085b3188d052821700200a50054080591000a52480a401500120020005120d35346a004456bc00415e80170b742f2020c0164c3400800141d03a880121f54072007c007519412400a800438193c5037c0050138460396001b001409557940270068014001121214200de3c985e6018c006011400504cd06a00300de00144cc1c70012619c0050c3401616b578800440a31a5d65b002802d00aca1b00191f84f541ac01500120020005005545606e82200b2d76f0c1401d00200052c080a700316a90358004004cf75088cdc4502409600186f3028801f62b843c002813c0254e2065700081e8800418e00973e2c09404f4f6f3df400800a8004327c1ee00fd5b801e81d3001801a4c008bf004c006022070e01f193d00180442bcc3eb012800654f40111f68007032d15506e407c5c8c0060111846005408002e000a001436331300f8006006f3ff438c0018046188c07a3af40060068fec001002f00a41a200140150974c1203757d203f804d0018018001404e5c580c6006c03700101c600497a2018400406bcfd2011c005045849e59f40185fcc0ba00c00060ba8011490c2da0018222001416b5d740270068fa060d861205b800a0050149442c7c200208f3007c053001934434140040328078006001102540643a38008005000445087ac02180fb01f13a3001804402501473d5598b00280a2001020901ad8a862c80a3004c00602200a2024ce7027a400a34b802b085814b00202c2028c01c2f8c0081d840c947c59c000281bc007c053001923c0521725001c02900f00ff63f0007007405c01a13ce001c38d0885522212c0070188044005184f01d80060b7d125025404d00180180b080a30059667002198d2fa004d001801800c800405294e024e0014383807600180c259ac00e001c24025340a200ad4d66284008374971e001c04c006414849b01df00180190014d4c2df80a605fc61a41400a0010c00a375825e2720006011c02408e16ea00180190be076b3f28006011c16d08a968a5afc00800a842802e529600218764d34007013001951e00fe00a000600f4061001067a672804747a562f001c097006463201e943a001801a4d7c0041088017106c4625b2000700a40c0001416b01fd274011c0fb01a51c000180c21839121001c01d017161a001021d01ac5a2007800443c40b8017c00500cc5ec337022336f40150454006037d09d00542da001822202489b403411ba002841500100b901aceaf10a409e3b300b800200a20b0c602461400805202155d482b8002802a04f42b358f4008003d36e089c00613f80140010fb70a440860ec425e39dc006006d14901a4475001826b0250f4c001c017021404800104544dfc0dd025014734d89a30028094001001c01c4c744ffc02b001c08c0884f2963e015e139800846700040070071030800501d5767005c221032009342a8c0b00280c80011538606004500140330258d2712b538f0b281af00a400800a802c001d17d0a58005162d58900489b806e542c018c006011400500ad9595ca003e001402b0bb977e00f80c804017cd001804730d80a409f4091002023d3458028100800a6478a48007000608882bc5560168001804700141ac4e79747006106301a49ac00182210015649005879c0d24225001006d5ccc044007815d492967600280bb001002f00a55a048ec004004c461030815c0c64f8500a400a029583f02f866c002001111158d800182df1b6c0690258006674c1f900380074b2c222309ce5100c00060a6400516dc01662e07c63d1d878230414b0028005023999000a42220044da4019010a002002406d41d30018019025020d013400600602bb01f0227001804400a82f502340060a6400500540a02594087 else 0xbeaefaabea6fa8bc8000505240700076ebabb8800400bc029bb7eed4001001c052c141001402bbba46910372ecf0012d7201e00180014010b950a0d037c0050042e7b0c9822300509d5b98c1ae0028005b5aee5a009c01a001402bb9401fa0886e5f028c365004800a00e001fb7d00b80022e19001000d06babc500e001fb85cd76002000faeeae03001abc70016be6af0c012b7480940010013af0add70144004b5dc01d1a0000517a0079b5cc019af8c02bafbad540022bf2b5b6bb3001801b01000a4af2ad780022d7baf26bf5052c00a00c8004af62d5baf300140400076001ad6700900a4b5a00060064072007c007133aad42b4c015001c077a6d0a7ca73c0160018084001401fa3940f803000050292bc3004aa2baf04010001ebe419740050526bb90032bc40016a8c052800caf12be7001001302e02e8001414901e6a540064005007eb04143c05e099c069af700062ed2b40007c05300182eaab100040098461006ea6d8d7c090ace400801d000400580a1a86aab5001002f00a4221067401502e4006af5aa650cb8007005c0850016a38aee400caf1004800129fa8d6eace00529e72da40810028005ae3007faf48047001401fa9300a1017801e0010196a6b405fa808149001c0170216a098d928c20018047a658149a5dc01d0020005028e93c01b0045007a8de001c0970f7400517c40160da6bd5a8c407a0dc000600680370012bbd004aaaeac580040098a11006ebe70010013af0a914af78004028006b049c0051cb2bb90032bc4abbc0671fec0120028014001019fa594086ae8c02b001c08caeda40201f0115001804400c800431fa8130a5400501d65ab005c2941bac04194e4f1200203a500125fd8d98045847c01f9f963620029c1900100139f3029b06327f9001c01d017278a6558030001870b9708e4f001c02900f238500100a7169c0449fa4069074c0060a78005a0a01af108c01900140498d681ae90ce83e4930007005c08599441496d80006011c00f09d07e1001a5b90014036004c7a6945a4e1123c01c00180df0014036004e550088c005077007000768550050095001e7389a6000f9a942da0018222019a71a004c13f002814801a41df001a3a715024091d600d100280a20010028207e3ca02080a3952c01700226bc5048028236800a91e9795001c01d01728a1a2768230c50008965c025001c0cb006005a00567d639a400828aa35f024014b002009202564f08d7400a92655c00058006021028b001242111840192d1c07c94c80060112794007c5f48d8800a02880109a7c06500200050b6657101b0045001402b032a50e00f805a0056692409800896741ac0b24ba9002a6b551b003a007400a8d940cd001c22801185589b8814a0f2800a5c16464004c00602206bd9fcc14a010c00a00141d001fe642011c0d200ae41207e80085f62503001c01d017002d00ae84500180c295012c10600006006de4f024e35c9f6400a001408e040c02999aa6721a8c01300180880120004025a35b12d4072007c0071d0e7ff001658c029c06c01165e4267689e06b800a06b400400366228c340a2a18800700c431198a2360085801d00200112c80007052e75500141ac005a7b9941c014906800711540dc1f6c010001e57c0800005023a70600a40df0120004a2400a1054c60e8d80144007400897b800411f80b80118005007e72c3f6005e00140c98ed14a600624524dcc00700480898d623ac001c0a67192609055689e032c00a00a802c001e73e0d64038007e68b667000800140a36da000c980800505ae73400480df0016848743001205fc01400127ca052c086014400402e401d9b38037001244800480df02944be02fa3f100226f52ce401600182209151917001c02900f26ed00100f9005c0c0474e42b0058006021013c02540168eec008931c0baa28e89f00281488cfa20902440080051f7e001dfc30bac0a50011f5d01e00186ba80ba10ac0120028005045806a84c00dc06b634e00580590028074001001671de22a89d8025001db410060011015dbc1578800a26a06ae7308043002a0b0004046b019400801f60b9001c0a60115d3b5e7c02000a400825f800e001da9a0d6e24100acb5275e8008005005b6dc1d15002000509641c802e1a0f0252022018c0060115b186a4001c00ec00a00161387e54afe0060aa70010ced8d98045004405785880cb002a2e206b001301540088a600041ade366011636102b001c7fe400801580107d1d012002a0ab6f48007025c01a6d44bf2074c006006c1480011e0a01ae09b48c1af900a0165002a221028c02881d800a032000477e406b8bd401e8b7400701480c000140ba874419e00607fd00ac1b27dc400800140c98d6884d72c5da40011b3901e0018001411601e617b0064074001001623b600b78d9bba007003b002839c72a402000a40087b1c0040281a3c006405100104220075eb68b063640258006011c42006b0030001a2c40e5c0150201ad20029bdd00100261eac01b0a10004004c0a18c800cc74ac06300180458bc80a3001c031049014881f4063001804503edc15018c006011404800100ca8d6dca201bdc6d11f8006011802a008e2c805b800a16000a302d1fba0028005014001c052e306695400401b40970110074001001605d1ee405501d7032a181002800501386e9872c01b8044f330340407002a0cc8d91ac9001804700141490a401e877280050771e64052c3ae795000403e407800607be00ac0070231c3789b6360892c01d002001e00e40be77640087c9c0416c8810a0020037001225300481410521e1f077c006006c0057d940a706fc044001407503f4017851865a75c00a00b0400a02ec004067d9e178e001e01ce100001817c009208a089c00600640a2001002f00a62bc0ec60e2042c922002001e7e8c007014814209cdd92052802900222d0001025202e0019001457e0259ef9006400500d8013108db8211a61b800c000681a9b907564bd80a20008007a1d8001c0527fa87058d7c0907fc4008001632f118000c03082140525bf5010c00a0b080a367c401d00200057c0801685ac2940518095844402900280110255f56218800a005005b2649e2f0020048001040b8d6c4f48d61c99001c04b6c240050a140a000761ec7175a67016001700280947e4c13800180192b0407c750c0060111d61001006d0afc04473f9f6a00a03da002947680a80b9059400a00a9b01023400616780146a2c0760018750)) 70 (i%312) else
  if i<896 then read 0xbe90006be52f70bd82f38bc7ef1e002000abc76f1c8d60420b985fb10014074b64ee4fa262e5e00d8004aeed624b7aadb3001408faeedb95b7aadb3001408f 84 (i-890) else
  if i<902 then read 0x18ad7ebe80077014aed7bbfc08c00d2be4b6a6ee7b5a404cb64c012be70029af7401d012c017be62beab886e1ebe42f8cbe22f84b6c6db0b970065be02f7cb5e2bcb01540120084029bde001dbc00017bdd00918d76daf0206e62b65a362a252de9a26af6cafd0043a28a89fbb10012b6cc02900ec01d0164017bda2f64bd7006cb6d2f58bd52f500032f4cb646f48009ef44b6aeee5aef0012bbf4029b5d801dbd00017bcf2bd2b572366bcd235bbcc006bbba2bb8bb66d90bcb2ed1bb92daaaf08012b58c02901c401dbca001701faf240110045021af18017ef1400febc5022ad90006801b0060019bc42d50aed6efcbc32ecbb596bd40118047 336 (i-896) else
  read (if (i-902)<37 then 0x5140976046bad97a410ab4600a1052c21783ce2a1032e82fb2705df06b824d029830102fc000317dd959f80492055decaa81c46e96d9bfbae243b202e025376f60b54ca248f92d415f1e8ec4802eace105691c5922020a07808bb9d025442c15e8d06e244e78543ff214c1bd029042106b1d69000223003240fa052658023c80a3883a0480672c8c84980950c280cd79b83cf23dec3812c80bb6cc270f082dd980002cff6e912af9c581b983e86718e4a87ab0380a506f01ad10806af5ffc0c804b80fb2f54148028a36a8e6a87543dc19d0252567033080b6b686234fc677007280bb742825f9da47980a48fab118ad23a4e86d291b467169485d806300a500001ad14646af9ef80c80405d5e9744148028a6e7b4a439b9cca9d90252679ad2c80b03fc62302582a63bf4ca3917c11502801d3089c14ab3580ca7529e000b681af17780a7b0a9bd7b2e84cf3225a2e0e31f3a02a400011bc1df7a7028605a284109480b993524639b08c316fa21728f5e3bc7bc6d3e03780dfb2f4126000014003024e8b53822308881639be62fb05fcc2a4f00ae98a4422108826491f1c0c220ede5ea14635603700dd220c2e90b70ec90a507530a6a5bc10e61f007280bb7c3425f981081c0a4a2ee118ab2400002793782cab1bda4a506300a5afe01adb1adadc67780c80405df21ff4148028a55990da9620f9c258025053360e2b5903fc2f4a77809799da7c1206c2bf7ba00a1052e0c22eb0102032e1cc755819b06bab44029818f5bbc98cb3e6d32a9242fbaa9c46168e0291b136050097202402e01c9554217c1ad800003f033c778956307280bb0d3025fb4480000a4a555118ac15aafc0d6413493e2e3ab5506300a516281ad98645ee0c940c804059ff70cc148028a6a034307df96bc6770250970ae7e4a903fd9f505140979d6eaf4b42010a9d4c0a1052c21708fa560032c443aaac91906b824d029928d02fd944a0101fa1591742055e4bb9c923fa707224eb09c18602e0cf18ea82b2000150f0c6c15fa7cdf4d6304dcb03780df049e2590505fb403003567460223088a278957417e1c2c000b0c065fac042210881d778f980c2b1f69831f5600e03700dd0ba2c7007642dda5142952b9029b04fc0972d0c42a1ba0b320b040a1052c0000a21736032c4960345aba06b88420299273ac2c2c84c2282d93222a33488361165a52d69e0d1c97acb2f02e016583217ac05ba48d27467b202582a6a76819f69be728028160010b414a03e40caa9f27bd9d7c1af10880a706f8ffb0001a510a381bb18fe939124ea6811bdffe082676a0ecdd0909480b99dcce3f03392918984b9c0bb1b276f3c0bb975241f70783289c9827392e41549db29f60e72683a0180bc25ec0a509381ad000295faaa40c804a1a690850148028a00004241129d65893025014604890e435ec15c995498002e847d930416b0a15ee907702ba00000aa444c38f873677613329a8ad144be029214e06b02d918b852e0325b13052422407400a30458b9022505be85f409573baa9c8990832682409719d2add045232907480a1052c226688e968032c2db17b46ce06b8589029a0c4a3ea3f5133838d03540a8829246a0778b6c0a1d36b33d416902e0acaae1a3b2043400048beb6f04fc097096c42a907a8080b040a1052c7fe92e07e0032c000034680706b95040298b00a7a82c838e2aa809e89be9aa9a6839f9c97207e7505e1dedc02e0165944443a05ba14168642f7025800086a441788fc11502801d3089c14a552c0ca6c10eb20b681af0c140a721788500ff04cf1f4da480e32b2f02a5b8463481dfacf828605a0159a6f80b93f747a0997c3098dd5b760259aad000019f2405fe60282993175014a03e40ca7f64d836d941af10880a706f9067ad588bc098c1bb7b3107221a03b511ae61d08263d3a63644374080b9639e2d7033ab9c4c719f6ab8de0d7fd295403780df049d6a705061ad030099788d822308881636e7017ea97927ea88e9790aa4221088138a1f1c0c220eda5e6050a8703700dd0ba04f900002dd0868295690429b1db68a902e847daea5d85a7f820a6ffc2ba933647e3504ff106e2a6153a12d2a0701bd029042106b24b0685852e03240fa052609000000a386f1b8e06705be8a980958aa40cd22dc8325a11aad26ca5ac03780df049e9930505c3003000007f64223088865d9b4817e379c1fd1c24d5eae98221088035472400c2955a61d7f225b303700dd0ba22682c942dd9c00295208429b76fe0b79b600bbae2eb8296d1bf9a8148d07b201548c286d229c4671497c0bc00000a509381ad14646af8df00c804ba15f08501480288b4d0425d068a153230250146973c80b1dc015c2cac0000fb9c2203780df86d01260eb8140030231d86842230888b883875ddc05fc1a434281cda6642210882b0f0dd80c2a411b1f5ce290803700dd9f702e90b722030a503590a6ab912b6044502e81cb09780000d99e635a0c293118e90f1f68c4b73e07a4ac4018d6a5e8fb0291e1b06b1dd62698100032646b05247eb28800a3a40c7f817406460d000951071c07adb80fe0d080970678644a3847fa28880a1052e5e103e01c7032eaf023ec42306b81bf0298a6176bc7a612aa03d06ea3e71f60000a60a19e0d9020892fcd2a02e1b29a49844710780cf4589a1e1310097708cf7183b9e21223c0a1052e61508f8102032d6c3000091906b9c01029818f0f86998a5bc1faab6a02fac384616c78291a424a82097018602e01c988082b2a03e8fd03f0ba451c69a78d08ec203780df7f7012600001400300375a720223088955d07392fa05fe4a760c1af36ac022108803f482840c25b503ad981aab903700dd98cc2e90b70b280a50a580a6a424561a84f02ea9db9d3816b0a166e50770e9e0d8c0aa45a838f9ef233b1330000835c8400292a8406b02d916ae217032428a052422407400a30459b0f903e56d0834095109d6f238c09d36bba38102e816738d43b0999d7b98f1846c953049057f28863b1c2ca86697c00001a1002905dd06b262e034e63e03263fd052442e0b0c0a3a009981911842804f409505b1ceb666811d6bba38105980bb669e589999d7d78f1a14b953010764b46d2540c6710b2c0003fdc0a52f081ad14640d297140c804ba3fd991c14802882c21ae190710a40f5025013c1c5016d4a6862391da50a02e816752649850001e0632684680ed9c4e8ad0e499dfc2ca22fe1c566c9e810291df506b0e55034dc3e032686d05245d70b0c0a38e849024d2442804f409505b06a3a0d90a604fc0976ec442a0445e4b0b040a1052c6a7426412b032d3b90344e9206b8f16029a1e145d02c86a9c39f5c018b6339a63b09c23e30cacf9b7dec00002e016563702ef05b9efda05dbc96e89e7b02e81cb0978caa5fac6015810293118dab66f805417ef9e13270018d61604ee029105b06b218e8a041000325f200524f0d1a240a36960b6580c4fbe13500950000756691c0fe065400002e8167819461510f82b5095dfc5653137920b5c2e19ac2ca7792070463e166029065606b06dc034dc5503261df0525fe30b0c0a386c52a70e1842804f409505b127a68ccb14025813e10adec00af9ed102802c021e414a4ce00ca17100d06d341af06680a769c97c786561a50b2502f6e25abc0bea333148c00072707118b3457705900b90e220d327d016f0cf4ccd6d2ddcd07280bb6bdc25f0b843390a4a32411883ea0cbdf30386c0d97a4612906300a558d01ad0ab017a609c0c804045557fbc148028896646f60943e04fe0025000084fd5df03fdb7b else (if (i-902)<74 then 0x5140971059f0587f810a23c00a1052c217189ab77032e784b11030406b824d02983fd02feae602665f93250d5a055e43f078ac559495c8c0560a9302e2c621e868820c22a5b7c7815f0514097533612d1ca010a69380a1052c2170e99dbb032c67b24bd1a306b824d0299a7102fd8cf9c81b4eb322c95055c61ea2355f8495a767b3c653c02e066490be210a4b8228a74c15f04fc09719d042a038a3a20b040a1052d0b0b82a7a1032c326034679b06b85890299f1887182c8a91e77c0354a5044acc611cfcb6c78156284b8513102e01659426e1105b8d93a0d544004fc0976cf842ab718f3d0b040a1052c3ca0e98f58032c67b0345f3406b91c80299fd55fe02c8a8b0c2d737c720720061e6cb5e9ab63189674ce23902e016588b5cb505b82286b5d31404fc097225842a44d5ba80b040a1052d9e51c0452c032eac10345ea206b84bc0299db35a402c8412adbf43edc8142e88297a6c2b874b5c0f42ded8402e016572d222c05b9f5b20c1ad6ade8097067a37bb17c2bfb6780a1052eb1b03e05c5032e282b69442306b81bf029a832924a6276429fbd06e82fb6ad6b7d346ddeb324420815d9bf302e20eb79e26d71ad80cf9eb433c6bf8097067a8b732e5e3125940a1052e8f103e04c8032e8d305e442306b81bf029aa737f32b225e3961406e832c0fa593a6c554b380e42081dddd3c02e056c7316d3797d40cf0bc621f76d40970678264650e1933eec0a1052c33603e03d0032dc62692c42306b81bf0298ef829064736b080ae06e9b079d142ce9d843faacdc208a1a048d02e069a1835a0352380cfa0edb757ea4097067a9ee73953ad1e180a1052e04e03e1fae032c6de3d9042306b81bf029a940ad8aaa27d21a6306eacf4a178ef00954a3010f0208abec61702e1b6d065db7e27740cf54c5c6a61ac097067ab4e7945f1753dc0a1052dc7203e2a40032ccfe2c4442306b81bf029a7830f85da19e981fa06ea8c69e72e07b83d12e6150208bbb018602e154c69f02b26a100cf0c6dbbf8a24097067a70a5ea6ea0729c0a1052c87f03e1343032c32617b442306b81bf029aa0f89c1d8f52e611506ea9327e317544e6cb6c8c082084f9657902e0aca2b35eb3a70c0cfa06574b712c097067a01d704a6347d040a1052d3d103e1aa8032d5bfa33042306b81bf02980c628458e38ac61e606e90473a55e443e52b1f81e82084d5e3dc02e043670edbae3c640cf6f19d3716b40970679ff5a5c94fb091c0a1052c51103e0812032df09138042306b81bf029ac400f5444aa5e1b5706e99ec05d13bd10361fa594c2086d7d57502e287e15ec54994700cf68d879c120409706793dbb90d094297c0a1052c3ca03e2348032c67b595842306b81bf0299e2b2ff97634e111d806e98bf501861e601cdadb8cc20871692f702e0664486902259780cf37f558fb214097a2dac00142045911c40a1052ec673a64102032df99a3487f406b85f3029818fa9c96daac8ddeda531447b29c46155a829135180e60972bfc02e01c9b4d9cc452a914d03f23158054097a7bc264a61c95cb1e40a1052d3ebb4b4102032cdcfb1460bd06b945d029818fa505f49aa8c0ae69890eab3d446148a82914548ea7097048d02e01c91836c6cb1d45f503f0cc7083c09780710a21ba1c13160c0a1052d5d60a20102032d5f6300d20206b8842029818f74962b0b78169424cd5b2b778461528429159b207b097146002e01c96ebdc3a45c911803f1bc716b4097b4fdf3cbc24f41b9c40a1052c51170a8102032e3ec13808ed06baef1029818f0f5444aa32ca8d6b150dd05d0461103429103a28500972ef802e01c915edc52927ab9503f079c9f4809722585bc3e957e752740a1052e68e9a18102032d88b6ed1d1006b84bc029818f78a9253b765a8e4b7d670b79846140dc29154595da0971c5b02e01c96350dee9ac8ee703f133da6e14d022044fb03780df049e9580505fec030267c1f14223088ab29681817e7b6a92b93d016193bc221088271d75f80c2b0723539d22c9003700dd0ba2ccd77382dd0860295a75829b0f71db4b3b8cca03780df049c3440506aca0300887565022308892a2774817e365094a2a2468491c8221088274409a40c261ca76072b2b3603700dd0ba1b4468082dd93e0295168829b8ec699cb08149603780df049e6b805054e503020a70d5c2230889e198fd817e07fad256a54af519782210882a3fa5ac0c21be8d897db87d403700dd0ba2dfdb7c02dd27b0295208829ba6ce2948f0615a03780df049e4e50506ae9030026ab300223088ad4b1a1c17e2524d579fb20817b80221088205e2a700c2bafef050d1ece903700dd0ba1f746b902dd1bbc295168429b0259f82ba4d2e9b36811502801d3089c14a916c0ca04aacb60b681af75180a79ea053977f04cf790c0000e3039102a69e053681df7cb428605a2ca1968c0b90bba054a465a9d85b9bec0b7a0da0fb82eb03780df57be5930eb99db0302b9bbb082230889d479ed66c70001dfd05f41cd734c22108812220dd80c266f414282b812403700dd68ae4d981559b60a583592788298025aa9573dd9492406ea00282e87175014a38940ca040ee7b03cc1af49a00a71ceea0f06388bc098e11571fe9327e304600a40f388c08000961825d07200b9a3b5eb31a810c03c040fda6cc19497700bb05a99c6796c284ba701dd46d200702ae1090e384cd32ce5a622700a592881ad195dc450b600c8a2c9acc089414802881d133501173a2c58f0251eba4a080008b9a864025a4d7ba9d029a109cf0028225f702c14a14980ca040c0002f101af09bc0a717aca10063a93634eae801664381aa484600a4259b06daeab4cd825d07200b946b5e3c0c566c16fac0fdb0e40979016e7504508b307480a1052c2266e96717032c2db477026e06b85ea02980c62846b32133838db9ac0a8735e60f07780000a1c1b72c6016902e0436959ab50b9f831475361500b783dda3ac2eb03780df0d153f4babc0000302544ba30223088a44e8cd50beba69c7905f66df1a14221088026848180c29988142736412403700dd3c1adc384997f50a5aa110b9429804fc097837c42a54a47fa0b040a1052e82783d41c7032d2ed034400006b9aa1029a187a4742c8572e6119465ef51f60ab48aea3960d91488249d9d602e0165855444705baeb61eec77e976a0fd02e81674b98a7584142e03fa9f2a811c32e0fad6d0b22c2ca8189e8aada0e450292e4906b26ca034debe0324554052573f0b0c0a39a5e888247442804f409505b000010c42f305140977546175000010ab91c0a1052c217421def7032e6ae8dbed4606b824d029818902fc26222f47ee767ac3e055c3b487a046a29b6a51254ac0b02e2873ab49ccc47d86a18bac15f02581446006569042ece40282d01085814a8e700ca1710aaa66a81af06680a709300be295dea07cdeac38b601560bea711a85d9e7b7edb3544e45775b9c0b900021d66f646b70578a9a9bfe1d402e9b3f640ac2e993c601a8559e5b7be22505545418b69ea227028da02f424f0292a2d06b2d404b38760032400005242151a240a31e581088f65114051c0956f6df5b0575ad6025813e10ae41730ed2bd02802c05c6c14a08fc0ca50500d0423c1af24600a7a7143e0846d87f0b266eb07ed3958a32dc895dedcc4409580061ce2b05900b90acd2fd99b016fa05c31a1d728bb02eac8086f816b0a14601077000072fc0aa316438fb016d3b1330f9f3cb44ee0292a6306b02d975bc76003264cf052422407400a30459d878e2a94913500958aaea772456318 else 0x79cc09779fa87c045045907480a1052c2262f359ee032c2db7d8dbe506b85f3029840a8911b9f133838d3f0c0a85be68bf0778bdd0a1c0e6115416902e0323783aae0947918869087ceb894097096c3e4045123407480a1052c22694d87e0032c2db67e2c1206bac9a0298b00700ae37133838d09e80a821b969a077ad0e0a1d4dc788816902e0240603c43aad7e80cadcc2f7120409779ddb590451bf107480a1052c2260e99be1032c2db94aa62506b88cf029a5ca948ac5a133838db2c40a869d461e077ab190a1d193b17416902e0664a5f8c1f9e4c22841da7af051409745b02d1142010a602c0a1052c2174241639032cfd593f285a06b824d029840a02fea8923110da5822e2a055e4df7382e384b1c0e61156a3502e03239fd0dde632962154b015f051409784deafd43b410a25940a1052c2171559fa7032e4fd05e6eb306b824d0298f6002fe018aa2096865b032c055e4de4cc9ce124d42e2a8d00b302e2312238e7f5ad993b40bc415f05140975648264658010a141c0a1052c2179bc83d0032e911473513e06b824d029a5f002fd42653280aeb8b5217055c2ce54694509f19921925848d02e2e3d183455ea89c5f55fbc15f05140977e2a8d752bc10a1e180a1052c2179bccf4b032c6dea44065406b824d0299f9c02fe8f7512ae2c80ddcc8055c9590954cbd10f27c73c8861702e0a4e065d8628952a26886c15f051409761724ae1ba010a160c0a1052c2170a2265b032ecc44b5079306b824d0299a1002fe09ca68a62e8e3a63e055c361b34e1c2920208e934cd6d02e28a776a092aaa65ceb274415f051409792bdae2962010a1ec80a1052c217953449a032d5119de026e06b824d02980c602fe9a38276cdf98be923055e3fc659e438823c1b73b7ec3702e04368fa5da973a83149e3815f)) 588 ((i-902)%37)
def cyX13 (i : ℕ) : Spin :=
  match i with
  | 0 => turn decX13 16 5 4 623 0x25813e10ae41730ed2bd02802c05c6c14a08fc0ca50500d0423c1af24600a7a7143e0846d87f0b266eb07ed3958a3000095dc0004409580061ce2b05900b90acd2fd99b016fa05c31a408f38c4600043a8b72817689d8aea000366f50ab3cb38982a817c558316d3d44f9a817852a814a127035a0cc1550cd401902e3473c10a02900515a06084d9ccc01cad604a028cded8d6a54c02b927d34c6a4000942816602ed1324b8962b7818b6f1cf0c6244a0a53035a77fa9102cb8715f1b029458a06b6798034832503227a200010b305200a20b0a3a1038442919dc09404f0d9005b6836510eb816938f812c0a2222f1ed02163ca8140345042c0a500000650ec6966da860d7d45c053849805f51b24e1bd4316c8a840ab444c00033cd50b0c05326585ac80b67805cc3af37e3eb0dec02bcd6ac3a5be70e 5649022 142 (-116) 53
  | 1 => turn decX13 16 5 4 623 0x25813e10ae41730ed2bd02802c05c6c14a08fc0ca50500d0423c1af24600a7a7143e0846d87f0b266eb07ed3958a3000095dc0004409580061ce2b05900b90acd2fd99b016fa05c31a385b38c3f37fc3a805d367ec81585d3278c0350ab3ca000444a0aa8a8316d3d444e051b405e849e052545a0d65a809670ec006480000a4842a34481463cb02111eca2280a3812adedbeb60aeb5ad0700f9c38000942816602ed1324b8962b7818b6f1cf0c6244a0a53035a77fa9102cb8715f1b029458a06b6798034832503227a200010b305200a20b0a3a1038442919dc09404f0d9005b6836510cfd1e939480010ea2dca05da2762ba8000d9bd42acf2ce260aa05f1560c5b4f513e6a05e14aa052849c0d6833055433500640b8d1cf04280a40145681821367330072b581280a337b635a95300ae5642d318c 5649022 (-142) 116 (-53)
  | 2 => turn decX13 16 5 10 623 0x2de00000000bac0de037c7d77db4d8a1be40c0a5a2a3c088c2221974af66a5ad2607f417d8fd5e1a08842200d520a403094e6050a6bb04900dc0375495b08e99f8ec829627bc8210a629aae89c2b01a21c01741213c400b5850aa6f03b96862d3005510d81c784f00000998581380164c0149608035816cb3f43f1019329a029211203a0051822c91b04b21f3000004ad6bb40705eb5b88dd034290051409745b02d1142010a602c0a1052c2174241639032cfd593f285a06b824d029840a02fea8923110da5820000055e4df73800004b1c0e61156a3502e03239fd0dde632962154b015f497040c1404b09009ed033e84a800005014bc1e5829407c81951a4acae33d035e211014e0df17fef15270abb103768eca80ec5f0c3e6d6300c104800097b38b63328172811a4360672cbeac71bf85aa32147055d183800002ec48e92559229f1545354642cd055121400000ad532542502f25f3029424e06b513d473a91203203d39bc421405200a21410109658c267564409405185f6a8917ec0571df6e7713000016f85d400001bc06fbed83eb0df06c5818151ed2d2111844457b8cb9693b52e0be03f8f0dc7e8110844105286aa0610286a73824b35d01b806ed844a4a47674cf13dc14b8532410515ad330410e580c090c0bb05a9e21537c284b4341dd5a6486d02ac2790e384cd0001c012c0c0a5b2641adb0459fb0b600c81f8e535089414802881d148dc1170f9c2580250000a03eb5cadc02f417576441e04b028816822da0858a12050301410b02948488194b1c49fa7ea035f42d814e126017c205918b5442c1286d82ac00049bc00039c2073a58d51a08a819101726efcfeab1031960af2a5a8a5a79a2c481025c19e4f6c0004250a5f028414b0f280f88d200cb19ed656108c1ae06fc0a678acbfe5d8d38447601ba62fd406187980736b40000821c5a4bdc0b8199121a408965e033cdfd563cc66a52cd8c1e2ae01740004928247cf88c91aa30a29059890a82aa0560000a1229912f9017a127814889e0359489a39e1e90193378029210a8a0a051b2c40842b20133028e04ad44a2fb82babf6b9f54cda7 (-8905801659840478) (-4) 9 3
  | 3 => turn decX13 16 5 10 623 0x2de00000000bac0de037c7d77db4d8a1be40c0a5a2a3c088c2221974af66a5ad2607f417d8fd5e1a08842200d520a403094e6050a6bb04900dc0375495b08e99f8ec829627bc8210a62ab1689d30c1e2ae01740004928247cf88c91aa30a29059890a82aa0560000a1229912f9017a127814889e0359489a39e1e90193378029210a8a0a051b2c40842b20133028e04ad44a2fb82babf6d0844cd884085219199c0bb4bd1c59082c00036b9804187540562f01b9476d3875d80bfd78a00a506f01ad108165519e00c88d2c0fb0f241480288a5c425c0004f6019d0250482033165d37f958c28d38881a04b028816822da0858a12050301410b02948488194b1c49fa7ea035f42d814e126017c205918b5442c1286d82ac00049bc00039c2073a58d51a08a819101726efcfeab1031960af2a5a79f279a50000025c25b0f9011448d01d2028414b089a5361f800cb0b6d9f8b0481aeb2680a62c01c0200004ce0e3427a02a086e5a681deb4382875371e2205a40b8090180f10eab5fa032b730bdd5e629514800016f85d400001bc06fbed83eb0df06c5818151ed2d2111844457b8cb9693b52e0be03f8f0dc7e8110844105286aa0610286a73824b35d01b806ed844a4a47674cf13dc14b85324105781d3327157460e00000bb123a495648a7c5514d5190b34154485000002b54c950940bc97cc0a509381ad44f51cea4480c80f4e6f1085014802885040425963099d591025014617daa245fb015ca4f99dc1290c204005d0ccce2c25ea0000414c029b5e30e317aa0223b40dc2ec29c33c525fe037a05208420d60cf2b2a469406481f40a4879052e8146000212c0ce27b2241812ab2e019aac69bfe5a3919230145025d16c0b44508042980b028414b085d09058e40cb3f564fca1681ae09340a610280bfaa248c443696080000157937dce000012c70398455a8d40b80c8e7f437798ca588552c057ce4210309812c00007ca12d246a08a81400e9844e0a54a6e0650fc2cfc85b40d7d826053d936e019602267800013d87184378152b4dda1e0efa9ba14302d0f11848205c8876c07501b5af05ed5b929a7d09a8 (-8905801659840478) 4 (-9) (-3)
  | 4 => turn decX13 16 5 2 623 0x969f4c5bd225d7e63e900a0527268f052a68703281036ed588a06bdd11029c4bd78ac18e00012524b79a8f0001671118029040d95db545dc5a09741c802e4def6354ee69acd33c03f55a154409cfa404b912c2de1f4abf3a93a05082973474d0c0810196c45b768e88035c25e014c0c7bc549298000d4725beb380000230a06e148aa2caed04b8e2d81700e4b1a86f74d6477381f899ea91d26794 482 (-2) (-2) (-1)
  | 5 => turn decX13 16 5 2 623 0x1bad70e00ba072c25e518966e81e54a30a4c46356c00005a589318ac80000635d2721000a448001ac57d0c0104000c90a281495750581028c6ea704601e428020d02551704469bc503f9f499d64f3872dd6039405da8c612fc0f0b378524a5108c40002b624982d2e0004566e93031805290820d6a4026002bea0640202145abaa0a401442c03820375a14300f812810622368b881fede2408ebcd1d 482 2 (-2) (-1)
  | 6 => turn decX13 16 5 2 623 0x20f025e01c42886e8704c583028414b575828804080cb57d8c0348081ae21080a6063dd258ac00005a5093356c800011854a10a4566c81ec25c51800b80725baf70e917244600fc6f1d517133ca012c107214700eb82437481402c12bae0a5051206502066012bee0d7a4060539086e92031c00045624992d2a0002b662300520a5040f4b36a8c212e839005cb876dd722328b9b78c07eac29a8813 482 2 2 (-1)
  | 7 => turn decX13 16 5 2 623 0x18d637b00ba072c25e716551457610350a4c46359c80006a312dd49440000635e2812f80a474481ac6225bb604000c99a101499a3149f028cfa75f9489416fa7d002566b03b9533f03f9fbd1d64f1bdac6b839405db8b012fabb2a8a852481a08c40002ce696e351a00024a0f148318052897e0d6ba26ddbb1100640203342cd1a0a40144a4f2fc87d30b7e44a81293e89dc935881fe99f419fbcd1d 482 2 (-2) (-1)
  | 8 => turn decX13 16 0 10 105 0x28c365004800a2eaffc48203ddae2003800000da60e7e084000019c001c02900f0887ff12080e8002002c00001bd3919f8200148001001c01c40003655fc0041b380200000142004490ffe143001400001e6d730065d2dbf0c1000a01580000cf007d4dd3f850c014000007600180dc2cc2fc38000f00e60a5000c0004560fe004 (-81998) 1 2 (-4)
  | 9 => turn decX13 16 0 10 105 0x6b0016275c00852cdfc48600280000a5003a0a0441e7e182001407500000170370a647f0a1814a0000050003007abf91f860ad7001e8000001801a0ebbfc288000002035000ca004097dfe20000140a400a002e00016e67f001000b6b580000138034f29bf85080050040000082008b2fa3fc280002819200e5aec0002154fe004 (-117902) (-14) (-7) 5
  | 10 => turn decX13 16 0 10 105 0x500400000c982237977fc2840028146000004e00d17bcfe14000140c900a002e00010bf7f002000000804c60328010a937f890c005000014ab5cc0198938fc30400280560000d2206e15eefe143005000001d8006b59d8853f0c1003c0398000003052e1f6ff8510000020c0162588008112dfc400002814800e5aec0002da2fe002 (-117902) 14 (-1) 7
  | 11 => turn decX13 16 0 10 105 0x500ac00007e822150c7fc28600a000003b000d6b39a7b7e1c00078073089c00600023b6ff0020000033924c00900144cf7f89040bbb5c4007000001ba23efc10800003f00038052111bc20fe24101d00040058000b5965163f040044a0020038038800074dff8008924004000001940089a53fc286002800005cdae600c8f4a7e182 (-81998) 5 2 (-2)
  | 12 => turn decX13 16 0 10 105 0x5004000028340df9a47fc286012000005c800c00c8f537e18200b402b000000608854367f0a1802800005c6040801469d5f870001eb5d0007052c0008ee1fc008000141e003802406e9346fe24102ec0040098000006e8883f0420000002005e0148446f047f89042e1020c0160000008946afc100002829200e5aec0001d3afe002 (-81998) (-1) 2 4
  | 13 => turn decX13 16 0 10 105 0x94007b5a40187913fc482008800805000000454b287e0800144004b5dc01d0000e917f001010453a800000b801130b7f850c005000002800b82e91e16fc304002dad6000004e00d2824fe1430288000004c0060220cbfbf0e05aea00f80a600300011d63f8010000005408029dc00a2873fc48201500580038000175d1887e084 (-81998) (-5) 2 2
  | _ => blank
def bkX13 : Book := ⟨getRow decX13 wrX13 16,rfX13,cyX13⟩
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 4000 in
theorem tableX13 : Checked trX13 bkX13 3052 := by
  have h0 := emptyBook trX13 bkX13
  have h1 : Checked trX13 bkX13 84 := extend (len:=84) h0 (by decide +kernel) rfl
  have h2 : Checked trX13 bkX13 168 := extend (len:=84) h1 (by decide +kernel) rfl
  have h3 : Checked trX13 bkX13 252 := extend (len:=84) h2 (by decide +kernel) rfl
  have h4 : Checked trX13 bkX13 336 := extend (len:=84) h3 (by decide +kernel) rfl
  have h5 : Checked trX13 bkX13 420 := extend (len:=84) h4 (by decide +kernel) rfl
  have h6 : Checked trX13 bkX13 504 := extend (len:=84) h5 (by decide +kernel) rfl
  have h7 : Checked trX13 bkX13 588 := extend (len:=84) h6 (by decide +kernel) rfl
  have h8 : Checked trX13 bkX13 672 := extend (len:=84) h7 (by decide +kernel) rfl
  have h9 : Checked trX13 bkX13 756 := extend (len:=84) h8 (by decide +kernel) rfl
  have h10 : Checked trX13 bkX13 840 := extend (len:=84) h9 (by decide +kernel) rfl
  have h11 : Checked trX13 bkX13 924 := extend (len:=84) h10 (by decide +kernel) rfl
  have h12 : Checked trX13 bkX13 1008 := extend (len:=84) h11 (by decide +kernel) rfl
  have h13 : Checked trX13 bkX13 1092 := extend (len:=84) h12 (by decide +kernel) rfl
  have h14 : Checked trX13 bkX13 1176 := extend (len:=84) h13 (by decide +kernel) rfl
  have h15 : Checked trX13 bkX13 1260 := extend (len:=84) h14 (by decide +kernel) rfl
  have h16 : Checked trX13 bkX13 1344 := extend (len:=84) h15 (by decide +kernel) rfl
  have h17 : Checked trX13 bkX13 1428 := extend (len:=84) h16 (by decide +kernel) rfl
  have h18 : Checked trX13 bkX13 1512 := extend (len:=84) h17 (by decide +kernel) rfl
  have h19 : Checked trX13 bkX13 1596 := extend (len:=84) h18 (by decide +kernel) rfl
  have h20 : Checked trX13 bkX13 1680 := extend (len:=84) h19 (by decide +kernel) rfl
  have h21 : Checked trX13 bkX13 1764 := extend (len:=84) h20 (by decide +kernel) rfl
  have h22 : Checked trX13 bkX13 1848 := extend (len:=84) h21 (by decide +kernel) rfl
  have h23 : Checked trX13 bkX13 1932 := extend (len:=84) h22 (by decide +kernel) rfl
  have h24 : Checked trX13 bkX13 2016 := extend (len:=84) h23 (by decide +kernel) rfl
  have h25 : Checked trX13 bkX13 2100 := extend (len:=84) h24 (by decide +kernel) rfl
  have h26 : Checked trX13 bkX13 2184 := extend (len:=84) h25 (by decide +kernel) rfl
  have h27 : Checked trX13 bkX13 2268 := extend (len:=84) h26 (by decide +kernel) rfl
  have h28 : Checked trX13 bkX13 2352 := extend (len:=84) h27 (by decide +kernel) rfl
  have h29 : Checked trX13 bkX13 2436 := extend (len:=84) h28 (by decide +kernel) rfl
  have h30 : Checked trX13 bkX13 2520 := extend (len:=84) h29 (by decide +kernel) rfl
  have h31 : Checked trX13 bkX13 2604 := extend (len:=84) h30 (by decide +kernel) rfl
  have h32 : Checked trX13 bkX13 2688 := extend (len:=84) h31 (by decide +kernel) rfl
  have h33 : Checked trX13 bkX13 2772 := extend (len:=84) h32 (by decide +kernel) rfl
  have h34 : Checked trX13 bkX13 2856 := extend (len:=84) h33 (by decide +kernel) rfl
  have h35 : Checked trX13 bkX13 2940 := extend (len:=84) h34 (by decide +kernel) rfl
  have h36 : Checked trX13 bkX13 3024 := extend (len:=84) h35 (by decide +kernel) rfl
  have h37 : Checked trX13 bkX13 3052 := extend (len:=28) h36 (by decide +kernel) rfl
  exact h37
theorem closeX13 {S : Set Vec} (ctx : Context trX13 S) (x : Vec) (hx : trX13.t.b.alive S x) : False :=
  book_ok (n:=3051) ctx tableX13 (by decide +kernel) x hx

end MWLocal

namespace MWLocal

variable {m : ℤ}

theorem miss0 (par : m/5%8 = 3) (no : ¬ Wins D1 m good1)
    (ram : 1 ≤ p1_3.need (m/5)) (col : pal12.accept (m/5)) :
    ¬ (1 ≤ p1_11.need (m/5)) := by
  intro h0
  apply no
  refine victory (r:=trX0) basis12 ?_ (prep1 par rfl rfl) closeX0
  refine ⟨col,by decide +kernel,?_⟩
  intro i hi lo
  change i < 6 at lo
  interval_cases i
  · exact ram
  · exact h0
  · exact Nat.zero_le _
  · exact Nat.zero_le _
  · exact Nat.zero_le _

theorem miss1 (par : m/5%8 = 3) (no : ¬ Wins D1 m good1)
    (ram : 1 ≤ p1_3.need (m/5)) (col : pal12.accept (m/5)) :
    ¬ (1 ≤ p1_23.need (m/5)) := by
  intro h0
  apply no
  refine victory (r:=trX1) basis12 ?_ (prep1 par rfl rfl) closeX1
  refine ⟨col,by decide +kernel,?_⟩
  intro i hi lo
  change i < 6 at lo
  interval_cases i
  · exact ram
  · exact Nat.zero_le _
  · exact h0
  · exact Nat.zero_le _
  · exact Nat.zero_le _

theorem miss2 (par : m/5%8 = 3) (no : ¬ Wins D1 m good1)
    (ram : 1 ≤ p1_3.need (m/5)) (col : pal11.accept (m/5)) :
    ¬ (1 ≤ p1_11.need (m/5) ∧ 1 ≤ p1_41.need (m/5)) := by
  rintro ⟨h0,h1⟩
  apply no
  refine victory (r:=trX2) basis11 ?_ (prep1 par rfl rfl) closeX2
  refine ⟨col,by decide +kernel,?_⟩
  intro i hi lo
  change i < 6 at lo
  interval_cases i
  · exact ram
  · exact h0
  · exact Nat.zero_le _
  · exact Nat.zero_le _
  · exact h1

theorem miss3 (par : m/3%8 = 5) (no : ¬ Wins D2 m good2)
    (ram : 1 ≤ p2_5.need (m/3)) (col : pal22.accept (m/3)) :
    ¬ (2 ≤ p2_11.need (m/3) ∧ 2 ≤ p2_23.need (m/3)) := by
  rintro ⟨h0,h1⟩
  apply no
  refine victory (r:=trX3) basis22 ?_ (prep2 par rfl rfl) closeX3
  refine ⟨col,by decide +kernel,?_⟩
  intro i hi lo
  change i < 6 at lo
  interval_cases i
  · exact ram
  · exact h0
  · exact h1
  · exact Nat.zero_le _
  · exact Nat.zero_le _

theorem miss4 (par : m/5%8 = 3) (no : ¬ Wins D1 m good1)
    (ram : 1 ≤ p1_3.need (m/5)) (col : pal11.accept (m/5)) :
    ¬ (1 ≤ p1_11.need (m/5) ∧ 1 ≤ p1_23.need (m/5)) := by
  rintro ⟨h0,h1⟩
  apply no
  refine victory (r:=trX4) basis11 ?_ (prep1 par rfl rfl) closeX4
  refine ⟨col,by decide +kernel,?_⟩
  intro i hi lo
  change i < 6 at lo
  interval_cases i
  · exact ram
  · exact h0
  · exact h1
  · exact Nat.zero_le _
  · exact Nat.zero_le _

theorem miss5 (par : m/3%8 = 5) (no : ¬ Wins D2 m good2)
    (ram : 1 ≤ p2_5.need (m/3)) (col : pal22.accept (m/3)) :
    ¬ (2 ≤ p2_11.need (m/3) ∧ 1 ≤ p2_31.need (m/3) ∧ 1 ≤ p2_41.need (m/3)) := by
  rintro ⟨h0,h1,h2⟩
  apply no
  refine victory (r:=trX5) basis22 ?_ (prep2 par rfl rfl) closeX5
  refine ⟨col,by decide +kernel,?_⟩
  intro i hi lo
  change i < 6 at lo
  interval_cases i
  · exact ram
  · exact h0
  · exact Nat.zero_le _
  · exact h1
  · exact h2

theorem miss6 (par : m/3%8 = 5) (no : ¬ Wins D2 m good2)
    (ram : 1 ≤ p2_5.need (m/3)) (col : pal21.accept (m/3)) :
    ¬ (1 ≤ p2_11.need (m/3) ∧ 1 ≤ p2_41.need (m/3)) := by
  rintro ⟨h0,h1⟩
  apply no
  refine victory (r:=trX6) basis21 ?_ (prep2 par rfl rfl) closeX6
  refine ⟨col,by decide +kernel,?_⟩
  intro i hi lo
  change i < 6 at lo
  interval_cases i
  · exact ram
  · exact h0
  · exact Nat.zero_le _
  · exact Nat.zero_le _
  · exact h1

theorem miss7 (par : m/5%8 = 3) (no : ¬ Wins D1 m good1)
    (ram : 1 ≤ p1_3.need (m/5)) (col : pal11.accept (m/5)) :
    ¬ (1 ≤ p1_23.need (m/5) ∧ 2 ≤ p1_41.need (m/5)) := by
  rintro ⟨h0,h1⟩
  apply no
  refine victory (r:=trX7) basis11 ?_ (prep1 par rfl rfl) closeX7
  refine ⟨col,by decide +kernel,?_⟩
  intro i hi lo
  change i < 6 at lo
  interval_cases i
  · exact ram
  · exact Nat.zero_le _
  · exact h0
  · exact Nat.zero_le _
  · exact h1

theorem miss8 (par : m/3%8 = 5) (no : ¬ Wins D2 m good2)
    (ram : 1 ≤ p2_5.need (m/3)) (col : pal22.accept (m/3)) :
    ¬ (1 ≤ p2_31.need (m/3) ∧ 2 ≤ p2_23.need (m/3) ∧ 2 ≤ p2_41.need (m/3)) := by
  rintro ⟨h0,h1,h2⟩
  apply no
  refine victory (r:=trX8) basis22 ?_ (prep2 par rfl rfl) closeX8
  refine ⟨col,by decide +kernel,?_⟩
  intro i hi lo
  change i < 6 at lo
  interval_cases i
  · exact ram
  · exact Nat.zero_le _
  · exact h1
  · exact h0
  · exact h2

theorem miss9 (par : m/5%8 = 3) (no : ¬ Wins D1 m good1)
    (ram : 1 ≤ p1_3.need (m/5)) (col : pal11.accept (m/5)) :
    ¬ (1 ≤ p1_23.need (m/5) ∧ 2 ≤ p1_31.need (m/5)) := by
  rintro ⟨h0,h1⟩
  apply no
  refine victory (r:=trX9) basis11 ?_ (prep1 par rfl rfl) closeX9
  refine ⟨col,by decide +kernel,?_⟩
  intro i hi lo
  change i < 6 at lo
  interval_cases i
  · exact ram
  · exact Nat.zero_le _
  · exact h0
  · exact h1
  · exact Nat.zero_le _

theorem miss10 (par : m/3%8 = 5) (no : ¬ Wins D2 m good2)
    (ram : 1 ≤ p2_5.need (m/3)) (col : pal21.accept (m/3)) :
    ¬ (2 ≤ p2_11.need (m/3) ∧ 2 ≤ p2_23.need (m/3)) := by
  rintro ⟨h0,h1⟩
  apply no
  refine victory (r:=trX10) basis21 ?_ (prep2 par rfl rfl) closeX10
  refine ⟨col,by decide +kernel,?_⟩
  intro i hi lo
  change i < 6 at lo
  interval_cases i
  · exact ram
  · exact h0
  · exact h1
  · exact Nat.zero_le _
  · exact Nat.zero_le _

theorem miss11 (par : m/5%8 = 3) (no : ¬ Wins D1 m good1)
    (ram : 1 ≤ p1_3.need (m/5)) (col : pal11.accept (m/5)) :
    ¬ (2 ≤ p1_11.need (m/5) ∧ 1 ≤ p1_31.need (m/5)) := by
  rintro ⟨h0,h1⟩
  apply no
  refine victory (r:=trX11) basis11 ?_ (prep1 par rfl rfl) closeX11
  refine ⟨col,by decide +kernel,?_⟩
  intro i hi lo
  change i < 6 at lo
  interval_cases i
  · exact ram
  · exact h0
  · exact Nat.zero_le _
  · exact h1
  · exact Nat.zero_le _

theorem miss12 (par : m/3%8 = 5) (no : ¬ Wins D2 m good2)
    (ram : 1 ≤ p2_5.need (m/3)) (col : pal22.accept (m/3)) :
    ¬ (1 ≤ p2_11.need (m/3) ∧ 2 ≤ p2_23.need (m/3) ∧ 2 ≤ p2_41.need (m/3)) := by
  rintro ⟨h0,h1,h2⟩
  apply no
  refine victory (r:=trX12) basis22 ?_ (prep2 par rfl rfl) closeX12
  refine ⟨col,by decide +kernel,?_⟩
  intro i hi lo
  change i < 6 at lo
  interval_cases i
  · exact ram
  · exact h0
  · exact h1
  · exact Nat.zero_le _
  · exact h2

theorem miss13 (par : m/3%8 = 5) (no : ¬ Wins D2 m good2)
    (ram : 1 ≤ p2_5.need (m/3)) (col : pal21.accept (m/3)) :
    ¬ (1 ≤ p2_23.need (m/3) ∧ 2 ≤ p2_41.need (m/3)) := by
  rintro ⟨h0,h1⟩
  apply no
  refine victory (r:=trX13) basis21 ?_ (prep2 par rfl rfl) closeX13
  refine ⟨col,by decide +kernel,?_⟩
  intro i hi lo
  change i < 6 at lo
  interval_cases i
  · exact ram
  · exact Nat.zero_le _
  · exact h0
  · exact Nat.zero_le _
  · exact h1

set_option maxHeartbeats 1700000 in
theorem covers (h8 : m%8 = 7) (h5 : 5 ∣ m) (n25 : ¬25 ∣ m) (h3 : 3 ∣ m) (n9 : ¬9 ∣ m) :
    Wins D1 m good1 ∨ Wins D2 m good2 := by
  by_contra bad
  obtain ⟨no1,no2⟩ := not_or.mp bad
  have odd1 : m/5%8 = 3 := by omega
  have odd2 : m/3%8 = 5 := by omega
  have r1 := ram1 (m:=m) (by omega)
  have r2 := ram2 (m:=m) (by omega)
  have lab1 := label1 (m:=m) (by omega)
  have lab2 := label2 (m:=m) (by omega)
  have stop11 (c : pal11.accept (m/5)) :
      ¬ (1 ≤ p1_11.need (m/5) ∧ 1 ≤ p1_41.need (m/5)) ∧
      ¬ (1 ≤ p1_11.need (m/5) ∧ 1 ≤ p1_23.need (m/5)) ∧
      ¬ (1 ≤ p1_23.need (m/5) ∧ 2 ≤ p1_41.need (m/5)) ∧
      ¬ (1 ≤ p1_23.need (m/5) ∧ 2 ≤ p1_31.need (m/5)) ∧
      ¬ (2 ≤ p1_11.need (m/5) ∧ 1 ≤ p1_31.need (m/5)) :=
    ⟨miss2 odd1 no1 r1 c, miss4 odd1 no1 r1 c, miss7 odd1 no1 r1 c, miss9 odd1 no1 r1 c, miss11 odd1 no1 r1 c⟩
  have stop12 (c : pal12.accept (m/5)) :
      ¬ (1 ≤ p1_11.need (m/5)) ∧
      ¬ (1 ≤ p1_23.need (m/5)) :=
    ⟨miss0 odd1 no1 r1 c, miss1 odd1 no1 r1 c⟩
  have stop21 (c : pal21.accept (m/3)) :
      ¬ (1 ≤ p2_11.need (m/3) ∧ 1 ≤ p2_41.need (m/3)) ∧
      ¬ (2 ≤ p2_11.need (m/3) ∧ 2 ≤ p2_23.need (m/3)) ∧
      ¬ (1 ≤ p2_23.need (m/3) ∧ 2 ≤ p2_41.need (m/3)) :=
    ⟨miss6 odd2 no2 r2 c, miss10 odd2 no2 r2 c, miss13 odd2 no2 r2 c⟩
  have stop22 (c : pal22.accept (m/3)) :
      ¬ (2 ≤ p2_11.need (m/3) ∧ 2 ≤ p2_23.need (m/3)) ∧
      ¬ (2 ≤ p2_11.need (m/3) ∧ 1 ≤ p2_31.need (m/3) ∧ 1 ≤ p2_41.need (m/3)) ∧
      ¬ (1 ≤ p2_31.need (m/3) ∧ 2 ≤ p2_23.need (m/3) ∧ 2 ≤ p2_41.need (m/3)) ∧
      ¬ (1 ≤ p2_11.need (m/3) ∧ 2 ≤ p2_23.need (m/3) ∧ 2 ≤ p2_41.need (m/3)) :=
    ⟨miss3 odd2 no2 r2 c, miss5 odd2 no2 r2 c, miss8 odd2 no2 r2 c, miss12 odd2 no2 r2 c⟩
  have t11 := total11 h5 h3
  have t23 := total23 h5 h3
  have t31 := total31 h5 h3
  have t41 := total41 h5 h3
  have c1 := lab1.imp stop11 stop12
  have c2 := lab2.imp stop21 stop22
  clear lab1 lab2 stop11 stop12 stop21 stop22 no1 no2 bad odd1 odd2 r1 r2 h8 h5 n25 h3 n9
  rcases c1 with a|a <;> rcases c2 with b|b <;> omega

theorem complete : OMA.R_oeis_a056828_R1_H1_R1.H1 := by
  intro m _ _ h8 h5 n25 h3 n9
  rcases covers h8 h5 n25 h3 n9 with f|f
  · refine ⟨1,1,5,Or.inl ⟨rfl,rfl,rfl⟩,?_⟩
    intro _q S ne rest
    apply f S ne
    intro x hx
    obtain ⟨eq,n,prim,g⟩ := rest x hx
    exact ⟨eq,n,prim,fun h => g (Or.inl ⟨rfl,h⟩)⟩
  · refine ⟨1,2,3,Or.inr ⟨rfl,rfl,rfl⟩,?_⟩
    intro _q S ne rest
    apply f S ne
    intro x hx
    obtain ⟨eq,n,prim,g⟩ := rest x hx
    exact ⟨eq,n,prim,fun h => g (Or.inr ⟨rfl,h⟩)⟩

end MWLocal

theorem OMA.solution : OMA.R_oeis_a056828_R1_H1_R1.H1 := by
  exact MWLocal.complete
