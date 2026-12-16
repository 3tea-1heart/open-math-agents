import OMAStatements.S_mo_128145
import Mathlib.Tactic

-- Problem: Cocompleteness of the category of small A-infinity categories
-- Upstream: formal-conjectures statements/mo-128145.lean

open OMA.S_mo_128145
namespace P128145
variable {K : Type} [Field K] {O : Type} {H : O → O → ℤ → Type}
abbrev Cut (H : O → O → ℤ → Type) (K : Type) (x y : O) := ∀ {u i j}, Path O H x u i → Path O H u y j → K
abbrev Loc (H : O → O → ℤ → Type) (K : Type) (x y : O) := ∀ {t}, Path O H x y t → K
abbrev Lft (H : O → O → ℤ → Type) (K : Type) (x : O) := ∀ {y t}, Path O H x y t → K
abbrev Rgt (H : O → O → ℤ → Type) (K : Type) (y : O) := ∀ {x t}, Path O H x y t → K

-- Evaluation over every cut of a path, including its two ends.
def ev {x y t} (p : Path O H x y t) (f : Cut H K x y) : K :=
  match p with
  | .nil _ => f (.nil _) (.nil _)
  | .cons a r => f (.nil _) (.cons a r) + ev r (fun q s => f (.cons a q) s)

@[simp] lemma cut_nil {x} (f : Cut H K x x) : ev (.nil x) f = f (.nil x) (.nil x) := rfl
@[simp] lemma cut_cons {x y z i j} (a : H x y i) (r : Path O H y z j) (f : Cut H K x z) :
    ev (.cons a r) f = f (.nil x) (.cons a r) + ev r (fun q s => f (.cons a q) s) := rfl

lemma ev_congr {x y t} (p : Path O H x y t) (f g : Cut H K x y)
    (h : ∀ {u i j} (q : Path O H x u i) (r : Path O H u y j), r.length ≤ p.length → f q r = g q r) : ev p f = ev p g := by
  induction p with
  | nil => exact h _ _ le_rfl
  | cons b r ih =>
    rw [cut_cons, cut_cons, h _ _ le_rfl]
    congr 1
    apply ih
    intro u i j q s hs
    exact h _ _ (by simpa [Path.length] using hs.trans (Nat.le_succ r.length))

@[simp] lemma ev_add {x y t} (p : Path O H x y t) (f g : Cut H K x y) :
    ev p (fun q r => f q r + g q r) = ev p f + ev p g := by
  induction p with
  | nil => rfl
  | cons a r ih => simp only [cut_cons, ih]; abel

@[simp] lemma ev_mul {x y t} (p : Path O H x y t) (f : Cut H K x y) (a : K) :
    ev p (fun q r => a * f q r) = a * ev p f := by
  induction p with
  | nil => rfl
  | cons b r ih => simp only [cut_cons, ih, mul_add]

lemma ev_rmul {x y t} (p : Path O H x y t) (f : Cut H K x y) (a : K) :
    ev p (fun q r => f q r * a) = ev p f * a := by
  simpa only [mul_comm _ a] using ev_mul p f a

@[simp] lemma ev_zero {x y t} (p : Path O H x y t) : ev p (fun _ _ => (0 : K)) = 0 := by
  induction p with
  | nil => rfl
  | cons b r ih => simp only [cut_cons, ih, add_zero]

lemma ev_rotate {x y t} (p : Path O H x y t)
    (f : ∀ {u v i j k}, Path O H x u i → Path O H u v j → Path O H v y k → K) :
    ev p (fun q r => ev r (fun a b => f q a b)) = ev p (fun q r => ev q (fun a b => f a b r)) := by
  induction p with
  | nil => rfl
  | cons b r ih => simp only [cut_cons, cut_nil, ev_add, ih, add_assoc]

lemma co_cast {M : Type} {x y t u} (p : Path O H x y t) (h : t = u)
    (f : ∀ {t}, Path O H x y t → M) : f (p.cast h) = f p := by cases h; rfl

@[simp] lemma ev_cast {x y t u} (p : Path O H x y t) (h : t = u) (f : Cut H K x y) : ev (p.cast h) f = ev p f := co_cast _ _ (fun p => ev p f)

lemma ev_mark {x y z w i d j} (p : Path O H x y i) (a : H y z d) (r : Path O H z w j) (f : Cut H K x w) :
    ev (p.append (.cons a r)) f =
    ev p (fun q s => f q (s.append (.cons a r))) + ev r (fun q s => f (p.append (.cons a q)) s) := by
  induction p with
  | nil =>
    simp only [Path.append, ev_cast, cut_cons, cut_nil]
    congr 1
    · exact (co_cast _ _ (fun s => f (.nil _) s)).symm
    · apply ev_congr
      intro _ _ _ q s _
      exact (co_cast _ _ (fun q => f q s)).symm
  | cons b p ih =>
    conv_lhs => rw [Path.append, ev_cast, cut_cons, ih]
    simp only [cut_cons, add_assoc]
    congr 1
    · exact (co_cast _ _ (fun s => f (.nil _) s)).symm
    · congr 1
      apply ev_congr
      intro u t₁ t₂ q s hs
      rw [Path.append]
      exact (co_cast _ _ (fun q => f q s)).symm

lemma ls {M : Type} [AddCommGroup M] (l : List M) : listSum l = l.sum := by
  induction l <;> simp_all [listSum]

def ns {x y t} (p : Path O H x y t) (f : Cut H K x y) : K :=
  ((nonemptySplits p).map (fun v => f v.2.2.2.2.1 v.2.2.2.2.2.val)).sum

lemma ev_head {x y t} (p : Path O H x y t) (f : Cut H K x y) :
    f (.nil x) p + ev p (fun q r => match q with | .nil _ => 0 | .cons a s => f (.cons a s) r) = ev p f := by
  cases p <;> simp

lemma ns_ev_pair {x y t} (p : Path O H x y t) (f : Cut H K x y) :
    ns p f = ev p (fun q r => match q with | .nil _ => 0 | .cons a s => f (.cons a s) r) := by
  induction p with
  | nil => rfl
  | @cons x y z d t a r ih =>
    rw [ns, nonemptySplits, List.map_cons, List.map_map, List.sum_cons]
    change f ((Path.cons a (.nil y)).cast _) r + ns r (fun q s => f (.cons a q) s) = _
    rw [co_cast _ _ (fun {_i} q => f q r), ih]
    simp only [cut_cons, zero_add]
    exact ev_head r (fun q s => f (.cons a q) s)

lemma ns_ev {x y z d t} (a : H x y d) (r : Path O H y z t) (f : Cut H K x z) :
    ns (.cons a r) f = ev r (fun q s => f (.cons a q) s) := by
  rw [ns_ev_pair]
  simp only [cut_cons, zero_add]

def delta {A : AInfCat K} {x y : A.Obj} (φ : Loc A.Hom K x y) : Loc A.Hom K x y := fun p =>
  ((barDiff A.m p).map (fun ⟨e, r⟩ => (e : K) * φ r)).sum

@[simp] lemma delta_nil {A : AInfCat K} {x : A.Obj} (φ : Loc A.Hom K x x) : delta (A := A) φ (.nil x) = 0 := rfl

lemma delta_cons {A : AInfCat K} {x y z d t} (φ : Loc A.Hom K x z) (a : A.Hom x y d) (p : Path A.Obj A.Hom y z t) :
    delta (A := A) φ (.cons a p) = ev p (fun q r => φ (.cons (A.m (.cons a q)) r)) +
      (sign (d - 1) : K) * delta (A := A) (fun {_i} r => φ (.cons a r)) p := by
  simp only [delta, barDiff, List.map_append, List.sum_append, List.map_map]
  congr 1
  · rw [← ns_ev a p (fun q r => φ (.cons (A.m q) r))]
    unfold ns
    congr 1
    apply List.map_congr_left
    intro v hv
    simp only [Function.comp_apply, Int.cast_one, one_mul]
    exact co_cast _ _ φ
  · rw [← List.sum_map_mul_left]
    congr 1
    apply List.map_congr_left
    intro v hv
    simp only [Function.comp_apply, Int.cast_mul, mul_assoc]
    rw [co_cast _ _ φ]

def conv {x y} (φ : Lft H K x) (ψ : Rgt H K y) : Loc H K x y := fun p => ev p (fun q r => φ q * ψ r)

def parity {x y t} (p : Path O H x y t) : K :=
  match p with
  | .nil _ => 1
  | @Path.cons _ _ _ _ _ d _ _ r => (sign (d - 1) : K) * parity r

lemma delta_add {A : AInfCat K} {x y : A.Obj} (φ ψ : Loc A.Hom K x y) {t} (p : Path A.Obj A.Hom x y t) :
    delta (A := A) (fun r => φ r + ψ r) p = delta (A := A) φ p + delta (A := A) ψ p := by
  simp only [delta, mul_add, List.sum_map_add]

lemma delta_mul {A : AInfCat K} {x y : A.Obj} (a : K) (φ : Loc A.Hom K x y) {t} (p : Path A.Obj A.Hom x y t) :
    delta (A := A) (fun r => a * φ r) p = a * delta (A := A) φ p := by
  simp only [delta, mul_left_comm _ a, List.sum_map_mul_left]

lemma deriv {A : AInfCat K} {x y t} (p : Path A.Obj A.Hom x y t)
    (φ : Lft A.Hom K x) (ψ : Rgt A.Hom K y) :
    delta (A := A) (conv φ ψ) p =
      ev p (fun q r => delta (A := A) φ q * ψ r + parity q * φ q * delta (A := A) ψ r) := by
  induction p with
  | nil => simp [parity]
  | @cons x y z d t a p ih =>
    simp only [delta_cons, conv, cut_cons, delta_add, delta_mul, ev_add, ev_mul, parity, delta_nil, zero_mul, zero_add, one_mul]
    have he := ih (fun q => φ (.cons a q)) ψ
    change delta (A := A) (fun r => ev r (fun q s => φ (.cons a q) * ψ s)) p = _ at he
    rw [he, ev_rotate p (fun q r s => φ (.cons (A.m (.cons a q)) r) * ψ s)]
    simp only [ev_rmul, ev_add, ev_mul, add_mul, mul_assoc, mul_add]
    ring

def pull {A B : AInfCat K} (f : AInfFunctor A B) {x y} (φ : Loc B.Hom K (f.obj x) (f.obj y)) : Loc A.Hom K x y := fun p =>
  ((barMap f.obj f.map p).map (fun r => φ r)).sum

@[simp] lemma pull_nil {A B : AInfCat K} (f : AInfFunctor A B) {x} (φ : Loc B.Hom K (f.obj x) (f.obj x)) :
    pull f φ (.nil x) = φ (.nil (f.obj x)) := by simp [pull, barMap]

lemma flatSum {α : Type} (f : α → List K) (l : List α) : (l.flatMap f).sum = (l.map fun a => (f a).sum).sum := by
  induction l <;> simp_all [List.sum_append]

lemma pull_cons {A B : AInfCat K} (f : AInfFunctor A B) {x y z d t} (φ : Loc B.Hom K (f.obj x) (f.obj z))
    (a : A.Hom x y d) (p : Path A.Obj A.Hom y z t) :
    pull f φ (.cons a p) = ev p (fun q r => pull f (fun s => φ (.cons (f.map (.cons a q)) s)) r) := by
  have hh := ns_ev a p (fun q r => pull f (fun s => φ (.cons (f.map q) s)) r)
  simp only [pull, barMap, List.map_flatMap, flatSum]
  unfold pull at hh
  rw [← hh]
  unfold ns
  congr 1
  apply List.map_congr_left
  intro v hv
  rw [List.map_map]
  congr 1
  apply List.map_congr_left
  intro s hs
  exact co_cast _ _ φ

lemma pull_add {A B : AInfCat K} (f : AInfFunctor A B) {x y t} (p : Path A.Obj A.Hom x y t)
    (φ ψ : Loc B.Hom K (f.obj x) (f.obj y)) :
    pull f (fun r => φ r + ψ r) p = pull f φ p + pull f ψ p := by simp only [pull, List.sum_map_add]

lemma pull_mul {A B : AInfCat K} (f : AInfFunctor A B) {x y t} (p : Path A.Obj A.Hom x y t)
    (a : K) (φ : Loc B.Hom K (f.obj x) (f.obj y)) :
    pull f (fun r => a * φ r) p = a * pull f φ p := by simp only [pull, List.sum_map_mul_left]

lemma pull_conv_aux {A B : AInfCat K} (f : AInfFunctor A B) (n : ℕ) :
    ∀ {x y t} (p : Path A.Obj A.Hom x y t) (φ : Lft B.Hom K (f.obj x)) (ψ : Rgt B.Hom K (f.obj y)),
    p.length ≤ n → pull f (conv φ ψ) p = ev p (fun q r => pull f φ q * pull f ψ r) := by
  induction n with
  | zero =>
    intro x y t p φ ψ hp
    cases p with
    | nil => simp [conv]
    | cons => simp [Path.length] at hp
  | succ n ih =>
    intro x y t p φ ψ hp
    cases p with
    | nil => simp [conv]
    | @cons x y z d t a p =>
      simp only [pull_cons, conv, cut_cons, pull_nil, pull_add, pull_mul, ev_add, ev_mul]
      congr 1
      simp only [← ev_rmul]
      rw [← ev_rotate p (fun q s r => pull f (fun w => φ (.cons (f.map (.cons a q)) w)) s * pull f ψ r)]
      apply ev_congr
      intro u i j q r hr
      exact ih r (fun s => φ (.cons (f.map (.cons a q)) s)) ψ (hr.trans (Nat.le_of_succ_le_succ hp))

lemma pull_conv {A B : AInfCat K} (f : AInfFunctor A B) {x y t} (p : Path A.Obj A.Hom x y t)
    (φ : Lft B.Hom K (f.obj x)) (ψ : Rgt B.Hom K (f.obj y)) :
    pull f (conv φ ψ) p = ev p (fun q r => pull f φ q * pull f ψ r) := pull_conv_aux f p.length p φ ψ le_rfl

abbrev Z (K : Type) [Field K] (O : Type) : AInfCat K where
  Obj := O
  Hom := fun _ _ _ => K
  instAddCommGroup := fun _ _ _ => inferInstance
  instModule := fun _ _ _ => inferInstance
  m := fun _ => 0
  m_nil := by intros; rfl
  m_add := by intros; exact (add_zero (0 : K)).symm
  m_smul := by intros; exact (smul_zero _ (M := K)).symm
  stasheff := by intros; simp [ls]

abbrev Co (A : AInfCat K) := ∀ {x y t}, Path A.Obj A.Hom x y t → K

def scalar {A : AInfCat K} (obj : A.Obj → O) (φ : Co A)
    (hn : ∀ x, φ (Path.nil x) = 0)
    (ha : ∀ {x y z w i d j} (p : Path A.Obj A.Hom x y i) (a b : A.Hom y z d) (q : Path A.Obj A.Hom z w j),
      φ (p.append (.cons (a+b) q)) = φ (p.append (.cons a q)) + φ (p.append (.cons b q)))
    (hs : ∀ {x y z w i d j} (p : Path A.Obj A.Hom x y i) (c : K) (a : A.Hom y z d) (q : Path A.Obj A.Hom z w j),
      φ (p.append (.cons (c • a) q)) = c * φ (p.append (.cons a q)))
    (hd : ∀ {x y t} (p : Path A.Obj A.Hom x y t), delta (A := A) φ p = 0) : AInfFunctor A (Z K O) where
  obj := obj
  map := fun p => φ p
  map_nil := hn
  map_add := ha
  map_smul := hs
  functor_eq := by
    intro x y t p
    simpa [delta, ls, smul_eq_mul] using (hd p).symm

lemma scalar_closed {A : AInfCat K} (f : AInfFunctor A (Z K O)) {x y t} (p : Path A.Obj A.Hom x y t) :
    delta (A := A) (fun r => f.map r) p = 0 := by
  simpa [delta, ls, smul_eq_mul] using (f.functor_eq p).symm

def zf {A : AInfCat K} (obj : A.Obj → O) : AInfFunctor A (Z K O) :=
  scalar obj (fun _ => 0) (by simp) (by simp) (by simp) (by simp [delta])

lemma path_len_cast {x y t u} (p : Path O H x y t) (h : t = u) : (p.cast h).length = p.length := co_cast _ _ (fun p => p.length)
@[simp] lemma path_len_append {x y z i j} (p : Path O H x y i) (r : Path O H y z j) :
    (p.append r).length = p.length + r.length := by
  induction p with
  | nil => simp [Path.append, Path.length, path_len_cast]
  | cons a p ih => simp [Path.append, Path.length, path_len_cast, ih]; omega

def sel (b : Bool) {x y t} (p : Path Bool (fun _ _ _ => K) x y t) : K :=
  match p with
  | .nil _ => 0
  | .cons a r => if r.length = 0 ∧ x = b ∧ y = b then a else 0

@[simp] lemma sel_cast (b : Bool) {x y t u} (p : Path Bool (fun _ _ _ => K) x y t) (h : t = u) :
    sel b (p.cast h) = sel b p := co_cast _ _ (sel b)

lemma sel_add (b : Bool) {x y z w : Bool} {i d j : ℤ} (p : Path Bool (fun _ _ _ => K) x y i)
    (a c : K) (q : Path Bool (fun _ _ _ => K) z w j) :
    sel b (p.append (Path.cons (d := d) (a + c) q)) = sel b (p.append (Path.cons (d := d) a q)) + sel b (p.append (Path.cons (d := d) c q)) := by
  cases p <;> simp only [Path.append, sel_cast] <;> simp [sel, Path.length]
  split_ifs <;> simp

lemma sel_smul (b : Bool) {x y z w : Bool} {i d j : ℤ} (p : Path Bool (fun _ _ _ => K) x y i)
    (c a : K) (q : Path Bool (fun _ _ _ => K) z w j) :
    sel b (p.append (Path.cons (d := d) (c • a) q)) = c • sel b (p.append (Path.cons (d := d) a q)) := by
  cases p <;> simp only [Path.append, sel_cast] <;> simp [sel, Path.length]

lemma sel_zero (b : Bool) {x y z w : Bool} {i d j : ℤ} (p : Path Bool (fun _ _ _ => K) x y i)
    (q : Path Bool (fun _ _ _ => K) z w j) :
    sel b (p.append (Path.cons (d := d) (0 : K) q)) = 0 := by
  simpa using sel_smul (d := d) b p (0 : K) 0 q

lemma sel_mul {x y z : Bool} {i j : ℤ} (p : Path Bool (fun _ _ _ => K) x y i)
    (q : Path Bool (fun _ _ _ => K) y z j) : sel false p * sel true q = 0 := by
  cases y <;> cases p <;> cases q <;> simp [sel]

lemma dz {x y t} (p : Path O (fun _ _ _ => K) x y t) (φ : Loc (fun _ _ _ => K) K x y)
    (h : ∀ {u v i j d} (a : Path O (fun _ _ _ => K) x u i) (b : Path O (fun _ _ _ => K) v y j),
       φ (a.append (Path.cons (d := d) (0 : K) b)) = 0) : delta (A := Z K O) φ p = 0 := by
  induction p with
  | nil => rfl
  | @cons x y z d t a p ih =>
    rw [delta_cons]
    have he : ev p (fun {u i j} _ r => φ (Path.cons (x := x) (d := d - 1 + i + 2) (0 : K) r)) = 0 := by
      trans ev p (fun _ _ => (0 : K))
      · apply ev_congr
        intro u i j q r hr
        simpa only [Path.append, co_cast _ _ φ] using h (d := d - 1 + i + 2) (.nil x) r
      · exact ev_zero p
    have ht : delta (A := Z K O) (fun r => φ (Path.cons (d := d) a r)) p = 0 := by
      apply ih
      intro u v i j k q r
      simpa only [Path.append, co_cast _ _ φ] using h (d := k) (Path.cons (d := d) a q) r
    change ev p (fun {u i j} _ r => φ (Path.cons (x := x) (d := d - 1 + i + 2) (0 : K) r)) + _ = 0
    rw [he, ht, mul_zero, add_zero]

def sf (b : Bool) : AInfFunctor (Z K Bool) (Z K Unit) :=
  scalar (fun _ => ()) (fun p => sel b p) (by intros; rfl)
    (fun p a c q => sel_add b p a c q) (fun p c a q => sel_smul b p c a q)
    (fun p => dz p (sel b) (fun a b' => sel_zero b a b'))

lemma comp_eq_scalar {A B : AInfCat K} (f : AInfFunctor A B) (g : AInfFunctor B (Z K Unit))
    (h : AInfFunctor A (Z K Unit)) :
    CompEq g f h ↔ ∀ {x y t} (p : Path A.Obj A.Hom x y t), pull f (fun r => g.map r) p = h.map p := by
  unfold CompEq
  constructor
  · intro e x y t p
    simpa [compMap, ls, pull] using e.2 p (e.1 x) (e.1 y)
  · exact fun e => ⟨fun _ => Subsingleton.elim _ _, fun p hx hy => by simpa [compMap, ls, pull] using e p⟩

lemma zf_sel (a b : Bool) {x y t} (p : Path (Z K Unit).Obj (Z K Unit).Hom x y t) :
    pull (zf (fun _ : Unit => a) : AInfFunctor (Z K Unit) (Z K Bool)) (sel b) p = 0 := by
  cases p with
  | nil => simp [pull, barMap, sel]
  | cons c r =>
    rw [pull_cons, ← ev_zero r]
    apply ev_congr
    intro u i j q s hs
    simp [pull, zf, scalar, sel]

lemma sf_equalizes (b : Bool) : CompEqComp (sf (K := K) b)
    (zf (fun _ : Unit => false) : AInfFunctor (Z K Unit) (Z K Bool)) (zf (fun _ : Unit => true)) := by
  refine ⟨fun _ => rfl, ?_⟩
  intro x y t p hx hy
  simpa [compMap, ls, pull, sf, scalar] using (zf_sel false b p).trans (zf_sel true b p).symm

lemma conv_add {A : AInfCat K} (u v : AInfFunctor A (Z K Unit))
    {x y z w i d j} (p : Path A.Obj A.Hom x y i) (a b : A.Hom y z d) (r : Path A.Obj A.Hom z w j) :
    conv u.map v.map (p.append (.cons (a + b) r)) =
      conv u.map v.map (p.append (.cons a r)) + conv u.map v.map (p.append (.cons b r)) := by
  simp only [conv, ev_mark, u.map_add, v.map_add, mul_add, add_mul, ev_add]
  abel

lemma conv_smul {A : AInfCat K} (u v : AInfFunctor A (Z K Unit))
    {x y z w i d j} (p : Path A.Obj A.Hom x y i) (c : K) (a : A.Hom y z d) (r : Path A.Obj A.Hom z w j) :
    conv u.map v.map (p.append (.cons (c • a) r)) = c * conv u.map v.map (p.append (.cons a r)) := by
  simp only [conv, ev_mark, u.map_smul, v.map_smul, smul_eq_mul, mul_left_comm _ c, mul_assoc, ev_mul, mul_add]

def cf {A : AInfCat K} (u v : AInfFunctor A (Z K Unit)) : AInfFunctor A (Z K Unit) :=
  scalar (fun _ => ()) (fun p => conv u.map v.map p) (by simp [conv, u.map_nil])
    (conv_add u v) (conv_smul u v) (by simp [deriv, scalar_closed])

lemma unit_path {A B : AInfCat K} (f : AInfFunctor A B) {x y d} (a : A.Hom x y d)
    (φ : Loc B.Hom K (f.obj x) (f.obj y)) :
    pull f φ (.cons a (.nil y)) = φ (.cons (f.map (.cons a (.nil y))) (.nil (f.obj y))) := by
  simp only [pull_cons, cut_nil, pull_nil]

lemma witness {A : AInfCat K} (u v : AInfFunctor A (Z K Unit)) {x y : A.Obj} {i j : ℤ}
    (a : A.Hom x x i) (b : A.Hom y y j) (h : x = y)
    (ha : u.map (.cons a (.nil x)) = (1 : K)) (hb : v.map (.cons b (.nil y)) = (1 : K)) :
    ∃ (t : ℤ) (p : Path A.Obj A.Hom x x t), (cf u v).map p = (1 : K) := by
  subst y
  refine ⟨_, .cons a (.cons b (.nil x)), ?_⟩
  simp [cf, scalar, conv, u.map_nil, v.map_nil, ha, hb]

end P128145

open P128145

theorem OMA.solution : type_of% @OMA.S_mo_128145.main := by
  intro K _
  refine ⟨Z K Unit, Z K Bool, zf (fun _ => false), zf (fun _ => true), ?_⟩
  rintro ⟨R, q, hq⟩
  obtain ⟨u, hu, huw⟩ := hq.2 _ (sf false) (sf_equalizes false)
  obtain ⟨v, hv, hvw⟩ := hq.2 _ (sf true) (sf_equalizes true)
  have hu' {x y : Bool} {t : ℤ} (p : Path Bool (fun _ _ _ => K) x y t) :
      pull q (fun r => u.map r) p = sel false p := (comp_eq_scalar q u (sf false)).mp hu p
  have hv' {x y : Bool} {t : ℤ} (p : Path Bool (fun _ _ _ => K) x y t) :
      pull q (fun r => v.map r) p = sel true p := (comp_eq_scalar q v (sf true)).mp hv p
  have hzero : CompEq (zf (fun _ : R.Obj => ())) q (zf (fun _ : Bool => ())) := by
    apply (comp_eq_scalar _ _ _).mpr
    intro x y t p
    simp [pull, zf, scalar]
  have hmix : CompEq (cf u v) q (zf (fun _ : Bool => ())) := by
    apply (comp_eq_scalar _ _ _).mpr
    intro x y t p
    change pull q (conv u.map v.map) p = 0
    rw [pull_conv, ← ev_zero p]
    apply ev_congr
    intro a i j l r hr
    rw [hu' l, hv' r]
    exact sel_mul l r
  obtain ⟨s, hs, uniq⟩ := hq.2 _ (zf (fun _ : Bool => ())) (by
    refine ⟨fun _ => rfl, ?_⟩
    intros
    simp [compMap, ls, zf, scalar])
  have same : cf u v = zf (fun _ : R.Obj => ()) := (uniq _ hmix).trans (uniq _ hzero).symm
  have hobj : q.obj false = q.obj true := hq.1.1 ()
  let p0 : Path Bool (fun _ _ _ => K) false false (-1) := Path.cons (d := 0) 1 (.nil false)
  let p1 : Path Bool (fun _ _ _ => K) true true (-1) := Path.cons (d := 0) 1 (.nil true)
  have h0 : u.map (.cons (q.map p0) (.nil (q.obj false))) = (1 : K) := by
    calc
      _ = pull q (fun r => u.map r) p0 := (unit_path q (x := false) (y := false) (d := 0) 1 (fun r => u.map r)).symm
      _ = 1 := by simpa [p0, sel, Path.length] using hu' p0
  have h1 : v.map (.cons (q.map p1) (.nil (q.obj true))) = (1 : K) := by
    calc
      _ = pull q (fun r => v.map r) p1 := (unit_path q (x := true) (y := true) (d := 0) 1 (fun r => v.map r)).symm
      _ = 1 := by simpa [p1, sel, Path.length] using hv' p1
  obtain ⟨t, p, hp⟩ := witness u v (q.map p0) (q.map p1) hobj h0 h1
  rw [same] at hp
  exact zero_ne_one hp