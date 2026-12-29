import OMAStatements.S_mo_128145
import Mathlib

namespace Helper
open OMA.S_mo_128145
variable {K : Type} [Field K] {A B : AInfCat K}

abbrev P (A : AInfCat K) := Path A.Obj A.Hom
abbrev T (A : AInfCat K) (x : A.Obj) := ∀ y t, P A x y t → K
abbrev L (A : AInfCat K) (x : A.Obj) := ∀ y t, P A x y t → T A y
variable {x y z : A.Obj} {d t : ℤ}

def shift {V : A.Obj → Type} (a : ∀ y t, P A x y t → V y) (f : A.Hom x y d) :
    ∀ z t, P A y z t → V z := fun _ _ p => a _ _ (.cons f p)

def join : ∀ {x : A.Obj}, L A x → T A x
  | _, a, _, _, .nil _ => a _ _ (.nil _) _ _ (.nil _)
  | _, a, _, _, .cons f p => a _ _ (.nil _) _ _ (.cons f p) + join (shift a f) _ _ p

def prod (a : T A x) (b : ∀ y, T A y) : T A x :=
  join fun y t p z s q => a y t p * b y z s q

lemma pc (a : T A x) (b : ∀ y, T A y) (f : A.Hom x y d) (p : P A y z t) :
    prod a b _ _ (.cons f p) =
    a _ _ (.nil x) * b x _ _ (.cons f p) + prod (shift a f) b _ _ p := rfl

lemma pn (a : T A x) (b : ∀ y, T A y) :
    prod a b _ _ (.nil x) = a _ _ (.nil x) * b x _ _ (.nil x) := rfl

lemma jl (a e : L A x) (c : K) (p : P A x y t) :
    join (fun i j r k l s => a i j r k l s + c * e i j r k l s) _ _ p =
    join a _ _ p + c * join e _ _ p := by
  induction p with
  | nil => rfl
  | cons f p ih =>
    simp only [join]
    erw [ih (shift a f) (shift e f)]
    ring

lemma plin (b : ∀ y, T A y) (c : K) (a e : T A x) (p : P A x y t) :
    prod (fun i j r => a i j r + c * e i j r) b _ _ p =
    prod a b _ _ p + c * prod e b _ _ p := by
  simp only [prod, add_mul, mul_assoc]
  exact jl _ _ _ _

lemma jp (a : L A x) (b : ∀ y, T A y) (p : P A x y t) :
    join (fun i j r => prod (a i j r) b) _ _ p = prod (join a) b _ _ p := by
  induction p with
  | nil => rfl
  | cons f p ih =>
    have e : shift (join a) f = fun i j r =>
        shift (a _ _ (.nil _)) f i j r + (1 : K) * join (shift a f) i j r := by
      funext i j r
      rw [one_mul]; rfl
    rw [join, pc, pc, e, plin, one_mul, ← ih (shift a f), add_assoc, join]; rfl

lemma lc {V : A.Obj → Type} {u : ℤ} (a : ∀ y t, P A x y t → V y) (h : t = u) (p : P A x y t) :
    a _ _ (p.cast h) = a _ _ p := by subst u; rfl

def spl (a : L A x) (p : P A x y t) :=
  listSum ((nonemptySplits p).map fun s => a _ _ s.2.2.2.2.1 _ _ s.2.2.2.2.2.val)

lemma sc (a : L A x) (f : A.Hom x y d) (p : P A y z t) :
    spl a (.cons f p) = join (shift a f) _ _ p := by
  have e {x y z t d} (a : L A x) (f : A.Hom x y d) (p : P A y z t) :
      spl a (.cons f p) = shift a f _ _ (.nil _) _ _ p + spl (shift a f) p := by
    simp only [spl, nonemptySplits, List.map_cons, List.map_map, listSum]
    rw [lc a]; rfl
  induction p generalizing x d with
  | nil => exact (e ..).trans (add_zero _)
  | cons g r ih => rw [e, ih, join]

lemma ls {M : Type} [AddCommGroup M] (l : List M) : listSum l = l.sum := by
  induction l <;> simp_all [listSum]

def D (a : T A x) : T A x := fun _ _ p =>
  listSum ((barDiff A.m p).map fun s => (s.1 : K) * a _ _ s.2)

def hd (a : T A x) : L A x := fun _ _ r => shift a (A.m r)

lemma dc (a : T A x) (f : A.Hom x y d) (p : P A y z t) :
    D a _ _ (.cons f p) = join (shift (hd a) f) _ _ p +
      (sign (d-1) : K) * D (shift a f) _ _ p := by
  rw [← sc]
  simp only [D, spl, hd, barDiff, ls, List.map_append, List.sum_append, List.map_map, Function.comp_def,
    lc, Int.cast_one, one_mul, Int.cast_mul, mul_assoc, ← List.sum_map_mul_left]
  rfl

lemma dl (a e : T A x) (c : K) (p : P A x y t) :
    D (fun i j r => a i j r + c * e i j r) _ _ p =
    D a _ _ p + c * D e _ _ p := by
  simp only [D, ls, mul_add, List.sum_map_add, ← List.sum_map_mul_left, mul_left_comm]

lemma ps (a : T A x) (b : ∀ i, T A i) (f : A.Hom x y d) :
    shift (prod a b) f = fun i j r =>
      prod (shift a f) b i j r + a _ _ (.nil _) * shift (b x) f i j r := by
  funext i j r
  exact (pc a b f r).trans (add_comm _ _)

lemma dp (a : T A x) (b : ∀ i, T A i) (hb : ∀ i j k r, D (b i) j k r = 0)
    (p : P A x y t) :
    D (prod a b) _ _ p = prod (D a) b _ _ p := by
  induction p with
  | nil => exact (zero_mul _).symm
  | @cons i j k n m f p ih =>
    have e : shift (D a) f = fun u v r => join (shift (hd a) f) u v r +
        (sign (n-1) : K) * D (shift a f) u v r := by
      funext u v r; exact dc a f r
    have h : shift (hd (prod a b)) f =
        fun u v r l o s => prod (shift (hd a) f u v r) b l o s +
          a _ _ (.nil _) * shift (hd (b i)) f u v r l o s := by
      funext u v r
      exact ps a b _
    rw [dc, h, jl (fun u v r => prod (shift (hd a) f u v r) b) (shift (hd (b i)) f),
      jp, ps, dl, ih, pc, e, plin]
    have hh := hb i _ _ (.cons f p)
    rw [dc] at hh
    have dn : D a _ _ (.nil i) = 0 := rfl
    linear_combination a _ _ (.nil i) * hh - b _ _ _ (.cons f p) * dn

variable (q : AInfFunctor A B)
def pull (a : T B (q.obj x)) : T A x := fun _ _ p =>
  listSum ((barMap q.obj q.map p).map (a _ _))

def step (a : T B (q.obj x)) : L A x := fun _ _ p => pull q (shift a (q.map p))

lemma pullc (a : T B (q.obj x)) (f : A.Hom x y d) (p : P A y z t) :
    pull q a _ _ (.cons f p) = spl (step q a) (.cons f p) := by
  simp only [pull, spl, step, barMap, ls, List.flatMap_def, List.map_flatten, List.sum_flatten,
    List.map_map, Function.comp_def, lc a]
  rfl

lemma pulln (a : T B (q.obj x)) :
    pull q a _ _ (.nil x) = a _ _ (.nil _) := by simp [pull, barMap, listSum]

lemma pulll (a e : T B (q.obj x)) (c : K) (p : P A x y t) :
    pull q (fun i j r => a i j r + c * e i j r) _ _ p =
    pull q a _ _ p + c * pull q e _ _ p := by
  simp only [pull, ls, List.sum_map_add, List.sum_map_mul_left]

lemma pp (b : ∀ i, T B i) (a : T B (q.obj x)) (p : P A x y t) :
    pull q (prod a b) _ _ p =
      prod (pull q a) (fun i => pull q (b (q.obj i))) _ _ p := by
  induction hn : p.length using Nat.strong_induction_on generalizing x y t with
  | h _ ih =>
   cases p with
   | nil => simp only [pn, pulln]
   | @cons i j k n m f p =>
    have h : spl (step q (prod a b)) (.cons f p) =
        spl (fun u v r w o s => prod (step q a u v r) (fun i => pull q (b (q.obj i))) w o s
          + a _ _ (.nil _) * step q (b (q.obj x)) u v r w o s) (.cons f p) := by
      unfold spl
      apply congrArg listSum
      apply List.map_congr_left
      rintro ⟨u,v,w,⟨h⟩,r,⟨s,hs⟩⟩ _
      change pull q (shift (prod a b) (q.map r)) _ _ s = _
      rw [ps, pulll, ih _ (hs.trans_eq hn) (shift a (q.map r)) s rfl]
      rfl
    have hh : shift (pull q a) f = join (shift (step q a) f) := by
      funext u v r
      exact (pullc q a f r).trans (sc _ _ _)
    rw [pullc, h, sc, pc, pulln, pullc, sc, hh, ← jp, add_comm (a _ _ (.nil _) * _)]
    exact jl _ _ _ _

def ML (a : T A x) : Prop :=
  ∀ {i j k u v w} (p : P A x i u) (f g : A.Hom i j v) (c : K)
    (r : P A j k w),
    a _ _ (p.append (.cons (f + c • g) r)) =
      a _ _ (p.append (.cons f r)) + c * a _ _ (p.append (.cons g r))

lemma mlshift (a : T A x) (ha : ML a) (f : A.Hom x y d) : ML (shift a f) := fun p g h c r => by
  simpa only [shift, Path.append, lc] using ha (.cons f p) g h c r

lemma mlprod (a : T A x) (b : ∀ i, T A i) (ha : ML a) (hb : ∀ i, ML (b i)) :
    ML (prod a b) := by
  intro i j k u v w p f g c r
  induction p with
  | @nil i =>
    have h : shift a (f + c • g) = fun l n s =>
        shift a f l n s + c * shift a g l n s := by
      funext l n s
      simpa only [shift, Path.append, lc] using ha (.nil _) f g c s
    have e := hb i (.nil _) f g c r
    simp only [Path.append, lc] at e ⊢
    rw [pc, pc, pc, h, plin, e]
    ring
  | @cons l m n o s h p ih =>
    have e := hb l (.cons h p) f g c r
    simp only [Path.append, lc] at e ⊢
    rw [pc, pc, pc, e, ih (shift a h) (mlshift a ha h)]
    ring

lemma zeros {I : Type} (l : List I) (a : I → K) (h : ∀ i, a i = 0) :
    listSum (l.map a) = 0 := by
  induction l <;> simp_all [listSum]

abbrev cat (K : Type) [Field K] (O : Type) : AInfCat K where
  Obj := O
  Hom _ _ _ := K
  instAddCommGroup _ _ _ := inferInstance
  instModule _ _ _ := inferInstance
  m _ := 0
  m_nil _ := rfl
  m_add := by simp
  m_smul := by simp
  stasheff _ := zeros (K := K) _ _ fun _ => smul_zero _

abbrev C (K : Type) [Field K] := cat K Unit

def valF (u : AInfFunctor A (C K)) (x : A.Obj) : T A x := fun _ _ p => u.map p

lemma mlu (u : AInfFunctor A (C K)) : ML (valF u x) := fun p f g c r => by
  unfold valF
  rw [u.map_add, u.map_smul]
  rfl

lemma fe (a : T A x) (p : P A x y t) : listSum ((barDiff A.m p).map (β := (C K).Hom () () (t+2)) fun (ε, p') =>
    (show (t+1)+1 = t+2 by omega) ▸ (ε • (a _ _ p' : (C K).Hom () () (t+1+1)))) = D a _ _ p := by
  refine congrArg listSum (List.map_congr_left fun ⟨i, r⟩ _ => ?_)
  simp [eq_rec_constant]

lemma du (u : AInfFunctor A (C K)) (x y t p) : D (valF u x) y t p = 0 :=
  (fe ..).symm.trans ((u.functor_eq p).symm.trans (zeros _ _ fun _ => rfl))

lemma mlzero (a : T A x) (h : ML a) {i j k u v w} (p : P A x i u) (r : P A j k w) :
    a _ _ (p.append (.cons (0 : A.Hom i j v) r)) = 0 := by
  simpa using h p 0 0 1 r

def make (a : ∀ i, T A i) (hn : ∀ i, a i _ _ (.nil i) = 0)
    (hm : ∀ i, ML (a i)) (hd' : ∀ i j k p, D (a i) j k p = 0) :
    AInfFunctor A (C K) where
  obj _ := ()
  map {x _ _} p := a x _ _ p
  map_nil := hn
  map_add p f g r := by simpa using hm _ p f g 1 r
  map_smul p c f r := by simpa [mlzero _ (hm _) p r] using hm _ p 0 f c r
  functor_eq p := (zeros _ _ fun _ => rfl).trans ((hd' _ _ _ p).symm.trans (fe ..).symm)

lemma jzero (a : L A x) (h : ∀ i j r k l s, a i j r k l s = 0)
    (p : P A x y t) : join a _ _ p = 0 := by
  induction p <;> simp [join, shift, *]

abbrev E (K : Type) [Field K] := cat K Bool

lemma dz {i j : Bool} (a : T (E K) i) (h : ML a) (p : P (E K) i j t) : D a _ _ p = 0 := by
  induction p with
  | nil => rfl
  | cons f p ih =>
    rw [dc, ih _ (mlshift _ h f), mul_zero, add_zero]
    exact jzero _ (fun _ _ _ _ _ s => (lc a ..).symm.trans (mlzero a h (.nil _) s)) _

def arrow : ∀ i, T (E K) i
  | _, _, _, .nil _ => 0
  | i, j, _, .cons f p => if (i : Bool) = false ∧ (j : Bool) = true ∧ p.length = 0 then f else 0

lemma pos {i j k l m n} (p : P A i j l) (f : A.Hom j k m) {o} (r : P A k o n) :
    (p.append (.cons f r)).length ≠ 0 := by
  cases p <;> simp [Path.append, lc fun _ _ q => q.length, Path.length]

lemma am (i : (E K).Obj) : ML (arrow i) := fun p f g c r => by
  cases p <;> simp only [Path.append, lc (arrow i)] <;> simp only [arrow, pos (A := E K), and_false, if_false, mul_zero, add_zero]
  split <;> simp

def H (K : Type) [Field K] : AInfFunctor (E K) (C K) :=
  make arrow (fun _ => rfl) am fun _ _ _ => dz _ (am _)

def point (K : Type) [Field K] (i : Bool) : AInfFunctor (C K) (E K) where
  obj _ := i
  map _ := 0
  map_nil _ := rfl
  map_add := by simp
  map_smul := by simp
  functor_eq _ := (zeros (K := K) _ _ fun _ => rfl).trans (zeros (K := K) _ _ fun ⟨_, _⟩ => by simp).symm

lemma kill (u : AInfFunctor (E K) (C K)) (i : Bool) {x y t} (p : P (C K) x y t) :
    compMap u (point K i) p = (0 : K) := by
  change pull (point K i) (valF u _) _ _ p = 0
  cases p with
  | nil => rw [pulln]; exact u.map_nil _
  | cons f p =>
    rw [pullc]
    exact zeros _ _ fun _ => zeros _ _ fun r =>
      (lc (valF u _) ..).symm.trans (mlzero _ (mlu u) (.nil _) r)

def square (u : AInfFunctor A (C K)) : AInfFunctor A (C K) :=
  make (fun x => prod (valF u x) (valF u)) (fun _ => by simp [pn, valF, u.map_nil])
    (fun _ => mlprod _ _ (mlu u) fun _ => mlu u) fun _ _ _ _ =>
    (dp _ _ (du u) _).trans (jzero _ (fun _ _ _ _ _ _ => by simp [du]) _)

def zeroF (A : AInfCat K) : AInfFunctor A (C K) :=
  make (fun _ _ _ _ => 0) (fun _ => rfl) (fun _ => by unfold ML; simp)
    fun _ _ _ _ => zeros _ _ fun _ => mul_zero _

lemma eqpoints (u : AInfFunctor (E K) (C K)) :
    CompEqComp u (point K false) (point K true) :=
  ⟨fun _ => rfl, fun p _ _ => (kill u _ p).trans (kill u _ p).symm⟩

lemma vanish (u : AInfFunctor A (C K)) (h : square u = zeroF A)
    (e : x = y) (f : A.Hom x y d) : valF u x _ _ (.cons f (.nil y)) = 0 := by
  subst y
  simpa [square, make, zeroF, valF, pc, pn, shift, u.map_nil] using
    congrArg (fun v => valF v x _ _ (.cons f (.cons f (.nil x)))) h

lemma single (a : T B (q.obj x)) (f : A.Hom x y d) :
    pull q a _ _ (.cons f (.nil y)) = a _ _ (.cons (q.map (.cons f (.nil y))) (.nil _)) := by
  rw [pullc, sc]
  exact pulln q (shift a _)

end Helper

open Helper in
theorem OMA.solution : type_of% @OMA.S_mo_128145.main := by
  intro K _
  refine ⟨C K, E K, point K false, point K true, ?_⟩
  rintro ⟨R,q,hq,univ⟩
  obtain ⟨u,hu,_⟩ := univ (C K) (H K) (eqpoints _)
  have h : square u = zeroF R := (univ (C K) (zeroF (E K)) (eqpoints _)).unique
    ⟨fun _ => rfl, fun p _ _ => by
      have e : (fun i => pull q (x := i) (valF u (q.obj i))) = arrow := by
        funext _ _ _ r
        exact hu.2 r rfl rfl
      change pull q (prod (valF u (q.obj _)) (valF u)) _ _ p = 0
      rw [pp, e, congrFun e]
      exact jzero _ (fun _ _ r _ _ s => by cases r <;> cases s <;> simp [arrow]; grind) _⟩
    ⟨fun _ => rfl, fun _ _ _ => zeros _ _ fun _ => rfl⟩
  have a : pull q (valF u (q.obj false)) _ _ (.cons (d := 1) (1 : K) (.nil true)) = (1 : K) :=
    hu.2 _ rfl rfl
  rw [single] at a
  exact zero_ne_one ((vanish u h (hq.1 ()) _).symm.trans a)
