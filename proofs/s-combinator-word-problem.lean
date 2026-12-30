import OMAStatements.S_s_combinator_word_problem
import Mathlib

/-!
右脊对齐与完备性部分改编自 Yixuan Sun 的 Lean 形式化
The word problem for the S combinator is decidable (arXiv:2612.37850)
https://github.com/Lampese/s-word-problem/tree/4aa10cc30c7fca2a797fa5616b51addad2a63b6a
这里直接使用题目的项和单步归约。Starling.Red 表示多步归约，Join 表示有共同归约项。
核心结论 Level.limit_iff_join 把 Join 刻画为所有有限层关系 At n 的交。
第零层是 Böhm 树相同，下一层沿右脊对齐并比较对应的左子项。

Starling.Cert 中另证可计算性。正证书给出共同归约项，负证书给出有限层的失败分支。
对每条推导规则证明可有效核验，并证明两类证书分别可靠且完备。
最后验证波兰码解析器，用 Post 定理得到题目所需的 ComputablePred。
-/
noncomputable section
open OMA.S_s_combinator_word_problem (STerm)
open OMA.S_s_combinator_word_problem.STerm renaming S → s, app → sa
deriving instance DecidableEq, Repr, Inhabited for STerm

-- Term
namespace Starling
abbrev Term := STerm
def size : Term → Nat
  | s => 1
  | (sa f z) => size f + size z
theorem size_pos (t : Term) : 0 < size t := by
  induction t <;> simp only [size] <;> omega
abbrev Step := OMA.S_s_combinator_word_problem.Red
inductive Red : Term → Term → Prop where
  | refl (a) : Red a a
  | cons {a b c} : Step a b → Red b c → Red a c
namespace Red
theorem single {a b} (r : Step a b) : Red a b := .cons r (.refl _)
theorem trans {a b c} (r : Red a b) (s' : Red b c) : Red a c := by
  induction r with
  | refl => exact s'
  | cons h _ ih => exact .cons h (ih s')
theorem left {a b} (r : Red a b) (z) : Red ((sa a z)) ((sa b z)) := by
  induction r with
  | refl => exact .refl _
  | cons h _ ih => exact .cons (.left _ h) ih
theorem right (f) {a b} (r : Red a b) : Red ((sa f a)) ((sa f b)) := by
  induction r with
  | refl => exact .refl _
  | cons h _ ih => exact .cons (.right _ h) ih
theorem app {a b c d} (r : Red a b) (h : Red c d) : Red ((sa a c)) ((sa b d)) :=
  (r.left _).trans (right _ h)
end Red
inductive Eval : Term → Term → Prop where
  | zero : Eval s s
  | one (a) : Eval ((sa s a)) ((sa s a))
  | two (a b) : Eval ((sa (sa s a) b)) ((sa (sa s a) b))
  | push {f a b z u} : Eval f ((sa (sa s a) b)) → Eval ((sa (sa a z) ((sa b z)))) u → Eval ((sa f z)) u
theorem Eval.red {t u} (h : Eval t u) : Red t u := by
  induction h with
  | zero | one | two => exact .refl _
  | push _ _ ih ih' => exact (ih.left _).trans (.cons (.base _ _ _) ih')
theorem Eval.form {t u} (h : Eval t u) :
    u = s ∨ (∃ x, u = (sa s x)) ∨ ∃ x y, u = (sa (sa s x) y) := by
  induction h with
  | zero => exact .inl rfl
  | one => exact .inr (.inl ⟨_,rfl⟩)
  | two => exact .inr (.inr ⟨_,_,rfl⟩)
  | push _ _ _ ih => exact ih
theorem Eval.s_inv {u} (h : Eval s u) : u = s := by cases h; rfl
theorem Eval.one_inv {x u} (h : Eval ((sa s x)) u) : u = (sa s x) := by
  cases h with
  | one => rfl
  | push e => cases e
theorem Eval.two_inv {x y u} (h : Eval ((sa (sa s x) y)) u) : u = (sa (sa s x) y) := by
  cases h with
  | two => rfl
  | push e => cases e.one_inv
theorem Eval.unique {t u v} (h : Eval t u) (k : Eval t v) : u = v := by
  induction h generalizing v with
  | zero => exact k.s_inv.symm
  | one => exact k.one_inv.symm
  | two => exact k.two_inv.symm
  | push e _ ih ih' =>
    cases k with
    | one => cases e
    | two => cases e.one_inv
    | push p q =>
      obtain ⟨rfl,rfl⟩ := STerm.app.inj (ih p) |>.imp_left (fun h => (STerm.app.inj h).2)
      exact ih' q
inductive Head : Term → Term → Prop where
  | root (x y z) : Head ((sa (sa (sa s x) y) z)) ((sa (sa x z) ((sa y z))))
  | left {f g} (z) : Head f g → Head ((sa f z)) ((sa g z))
theorem Head.step {t u} (h : Head t u) : Step t u := by
  induction h with
  | root => exact .base _ _ _
  | left _ _ ih => exact .left _ ih
theorem Head.back {t u v} (h : Head t u) (q : Eval u v) : Eval t v := by
  induction h generalizing v with
  | root => exact .push (.two _ _) q
  | @left f g z p ih =>
    cases q with
    | one => cases p
    | two =>
      cases p with
      | left _ e => cases e
    | push a b => exact .push (ih a) b
theorem head_or_done (t : Term) : (∃ u, Head t u) ∨ Eval t t := by
  induction t with
  | S => exact .inr .zero
  | app f z ih _ =>
    rcases ih with ⟨g,p⟩ | h
    · exact .inl ⟨_, .left z p⟩
    rcases h.form with rfl | ⟨x,rfl⟩ | ⟨x,y,rfl⟩
    · exact .inr (.one _)
    · exact .inr (.two _ _)
    · exact .inl ⟨_, .root _ _ _⟩
inductive Finishes : Term → Prop where
  | zero : Finishes s
  | one (a) : Finishes ((sa s a))
  | more {t x y} : Eval t ((sa (sa s x) y)) → Finishes y → Finishes t
end Starling
-- Confluence
namespace Starling
inductive Par : Term → Term → Prop where
  | s : Par s s
  | app {a b c d} : Par a c → Par b d → Par ((sa a b)) ((sa c d))
  | split {a b c x y z} :
      Par a x → Par b y → Par c z → Par ((sa (sa (sa OMA.S_s_combinator_word_problem.STerm.S a) b) c)) ((sa (sa x z) ((sa y z))))
theorem Par.refl (t : Term) : Par t t := by
  induction t with
  | S => exact .s
  | app _ _ f z => exact .app f z
theorem Step.par {a b} (p : Step a b) : Par a b := by
  induction p with
  | base => exact .split (.refl _) (.refl _) (.refl _)
  | left _ _ ih => exact .app ih (.refl _)
  | right _ _ ih => exact .app (.refl _) ih
theorem Par.red {a b} (p : Par a b) : Red a b := by
  induction p with
  | s => exact .refl _
  | app _ _ h k => exact h.app k
  | split _ _ _ a b c =>
    exact ((((Red.refl OMA.S_s_combinator_word_problem.STerm.S).app a).app b).app c).trans (.single (.base _ _ _))
def full : Term → Term
  | s => s
  | (sa (sa (sa s x) y) z) => (sa (sa (full x) (full z)) ((sa (full y) (full z))))
  | (sa f z) => (sa (full f) (full z))
theorem Par.full {a b} (p : Par a b) : Par b (Starling.full a) := by
  induction p with
  | s => exact .s
  | split _ _ _ x y z => rw [Starling.full]; exact .app (.app x z) (.app y z)
  | @app a b c d f g x y =>
    cases a with
    | S => exact .app x y
    | app a j =>
      cases a with
      | S => exact .app x y
      | app a i =>
        cases a with
        | app => exact .app x y
        | S =>
          cases f; rename_i l _; cases l; rename_i l' _; cases l'
          change Par _ ((sa (sa OMA.S_s_combinator_word_problem.STerm.S (Starling.full i)) (Starling.full j))) at x
          cases x with
          | app r q =>
            cases r with
            | app l h =>
              cases l
              exact .split h q y
theorem strip {a b c} (p : Red a b) (q : Par a c) :
    ∃ d, Par b d ∧ Red c d := by
  induction p generalizing c with
  | refl => exact ⟨_,q,.refl _⟩
  | cons h _ ih =>
    obtain ⟨d,r,g⟩ := ih h.par.full
    exact ⟨d,r,q.full.red.trans g⟩
theorem confluent {a b c} (p : Red a b) (q : Red a c) :
    ∃ d, Red b d ∧ Red c d := by
  induction p generalizing c with
  | refl => exact ⟨_,q,.refl _⟩
  | cons h _ ih =>
    obtain ⟨d,r,g⟩ := strip q h.par
    obtain ⟨t,u,v⟩ := ih g
    exact ⟨t,u,r.red.trans v⟩
def Normal (a : Term) : Prop := ∀ b, ¬Step a b
theorem Normal.eq {a b} (h : Normal a) (p : Red a b) : b = a := by
  cases p with
  | refl => rfl
  | cons r => exact (h _ r).elim
theorem Normal.right {f z} (h : Normal ((sa f z))) : Normal z :=
  fun _ r => h _ (.right f r)
theorem Normal.left {f z} (h : Normal ((sa f z))) : Normal f :=
  fun _ r => h _ (.left z r)
theorem Step.size_le {a b} (p : Step a b) : size a ≤ size b := by
  induction p with
  | base x y z =>
    have := size_pos z
    simp only [size]
    omega
  | left _ _ ih | right _ _ ih => simp only [size]; omega
theorem Red.size_le {a b} (p : Red a b) : size a ≤ size b := by
  induction p with
  | refl => exact Nat.le_refl _
  | cons h _ ih => exact Nat.le_trans h.size_le ih
end Starling
-- Tower
namespace Starling
abbrev Iₛ := (sa s s)
abbrev Jₛ := (sa s Iₛ)
abbrev Kₛ := (sa s Jₛ)
inductive Tower : Term → Prop where
  | base : Tower s
  | succ {a} : Tower a → Tower ((sa s a))
def Wide (t : Term) := ¬ Tower t
theorem Tower.inv {a b} (h : Tower ((sa a b))) : a = s ∧ Tower b := by
  cases h
  exact ⟨rfl,by assumption⟩
theorem Wide.ne {a} (h : Wide a) : a ≠ s := by rintro rfl; exact h .base
theorem Wide.up {z} (h : Wide z) (f) : Wide ((sa f z)) := fun p => h p.inv.2
theorem wide_of_ne {f} (h : f ≠ s) (z) : Wide ((sa f z)) := fun p => h p.inv.1
theorem no_tower_two {x y} : Wide ((sa (sa s x) y)) := wide_of_ne (by simp) _
theorem Tower.no_eval2 {t x y} (h : Tower t) (p : Eval t ((sa (sa s x) y))) : False := by
  cases h with
  | base => cases p
  | succ => cases p.one_inv
theorem ss_info {t u} (e : Eval t u) :
    ∀ b, u = (sa (sa s s) b) → size t = 2 + size b ∧
      ∀ f z, t = (sa f z) → z ≠ s → f = (sa s s) ∧ b = z := by
  induction e with
  | zero | one => simp
  | two a b =>
    rintro j h
    cases h
    refine ⟨by simp [size],?_⟩
    rintro f z h _
    cases h
    exact ⟨rfl,rfl⟩
  | @push f a b z u p q ih iq =>
    rintro j rfl
    obtain ⟨he,hj⟩ := (iq _ rfl).2 _ _ rfl (by simp)
    cases he
    subst j
    have d := (ih _ rfl).1
    refine ⟨by simp only [size]; omega,?_⟩
    intro g w hw
    cases hw
    simp
theorem Eval.has_last {t u} (p : Eval t u) :
    ∀ x y, u = (sa (sa s x) y) → ∀ g z, t = (sa g z) →
      (g = (sa s x) ∧ y = z) ∨ (∃ f, y = (sa f x) ∧ (Tower x → Tower z) ∧ size z ≤ size x) := by
  induction p with
  | zero | one => simp
  | two a b => rintro _ _ h _ _ r; cases r; cases h; exact .inl ⟨rfl,rfl⟩
  | @push f a b z u p q _ ih =>
    rintro x y e _ _ eq
    cases eq
    rcases ih x y e _ _ rfl with ⟨g,yz⟩ | ⟨k,h,kz,sz⟩
    · cases g
      exact .inr ⟨_,yz,id,Nat.le_refl _⟩
    · have := size_pos b
      rw [size] at sz
      exact .inr ⟨_,h,fun hx => (kz hx).inv.2,by omega⟩
theorem Eval.two_of_app {t u} (p : Eval t u) :
    ∀ a b, t = (sa a b) → a ≠ s → ∃ x y, u = (sa (sa s x) y) := by
  induction p with
  | zero => simp
  | one => rintro _ _ p h; cases p; contradiction
  | two => exact fun _ _ _ _ => ⟨_,_,rfl⟩
  | push _ _ _ ih => exact fun _ _ _ _ => ih _ _ rfl (by simp)
theorem Eval.wide_edges {t u} (e : Eval t u) :
    (∀ g z, t = (sa g z) → Wide g → Wide z → ∃ x y, u = (sa (sa s x) y) ∧ Wide x) ∧
    (∀ a b c, t = (sa (sa a b) c) → Wide a → Wide b → Wide c → False) := by
  induction e with
  | zero => simp
  | one =>
    constructor
    · rintro _ _ p h _; cases p; exact (h .base).elim
    · simp
  | two x y =>
    constructor
    · rintro _ _ p h _; cases p; exact ⟨_,_,rfl,fun k => h (.succ k)⟩
    · rintro _ _ _ p h; cases p; exact (h .base).elim
  | @push f a b z u p q ip iq =>
    constructor
    · rintro _ _ r _ hz
      cases r
      obtain ⟨x,y,h⟩ := q.two_of_app _ _ rfl (by simp)
      refine ⟨x,y,h,?_⟩
      rcases q.has_last _ _ h _ _ rfl with ⟨k,_⟩ | ⟨_,_,k,_⟩
      · cases k; assumption
      · exact fun tx => hz (k tx).inv.2
    · rintro _ _ _ r h k m
      cases r
      obtain ⟨_,_,l,w⟩ := ip.1 _ _ rfl h k
      cases l
      exact iq.2 _ _ _ rfl w m (m.up _)
theorem Eval.no_three {a b c u} (e : Eval ((sa (sa a b) c)) u)
    (ha : Wide a) (hb : Wide b) (hc : Wide c) : False :=
  e.wide_edges.2 _ _ _ rfl ha hb hc
inductive TowerDown : Term → Term → Prop where
  | step {t x y} : Eval t ((sa (sa s x) y)) → Tower x → TowerDown y t
theorem tower_edge {t u} (e : Eval t u) :
    ∀ a b z x y, t = (sa (sa a z) ((sa b z))) → u = (sa (sa s x) y) → Tower x →
      Tower z ∧ (z ≠ s ∨ a ≠ s → x ≠ s) ∧
      ∃ p, y = (sa p x) ∧ (a ≠ s → z ≠ s → Tower p) := by
  induction e with
  | zero | one => simp
  | two i j =>
    rintro a b z x y h g sm
    cases h
    cases g
    exact ⟨sm,by simp,b,rfl,by simp⟩
  | @push f i j w u p q _ iq =>
    rintro a b z x y h g sm
    cases h
    obtain ⟨hz,hx,m,rfl,hm⟩ := iq _ _ _ _ _ rfl g sm
    refine ⟨hz.inv.2,fun _ => hx (by simp),m,rfl,?_⟩
    intro _ nz
    by_cases hi : i = s
    · subst i
      obtain ⟨_,rfl⟩ := (ss_info p _ rfl).2 _ _ rfl nz
      have hj := q.two_inv
      rw [g] at hj
      cases hj
      exact hz.inv.2
    · exact hm hi (by simp)
theorem tower_acc {t} (h : Tower t) : Acc TowerDown t :=
  .intro _ (by rintro _ ⟨e,_⟩; exact (h.no_eval2 e).elim)
theorem tower_pair_acc {f z} (hf : Tower f) (hz : Tower z) : Acc TowerDown ((sa f z)) := by
  refine .intro _ ?_
  rintro _ ⟨e,_⟩
  cases e with
  | two => exact tower_acc hz
  | push p => exact (hf.no_eval2 p).elim
theorem tower_arg_acc (f z) (hz : Tower z) : Acc TowerDown ((sa f z)) := by
  refine .intro _ ?_
  rintro y ⟨e,sx⟩
  cases e with
  | two => exact tower_acc hz
  | @push _ a b _ _ p q =>
    by_cases ha : a = s
    · subst a
      have d := (ss_info p _ rfl).1
      cases q.two_inv
      exact tower_arg_acc b z hz
    · obtain ⟨_,hx,m,rfl,hm⟩ := tower_edge q _ _ _ _ _ rfl rfl sx
      by_cases h : z = s
      · have ns := hx (.inr ha)
        exact tower_arg_acc m _ sx
      · exact tower_pair_acc (hm ha h) sx
termination_by ((if z = s then 1 else 0 : Nat), size f)
decreasing_by
    · apply Prod.Lex.right; omega
    · apply Prod.Lex.left; simp [h,ns]
theorem towerDown_acc (t) : Acc TowerDown t := by
  induction t with
  | S => exact tower_acc .base
  | app f z _ ih =>
    refine .intro _ ?_
    rintro y ⟨e,sx⟩
    cases e with
    | two => exact ih
    | push p q =>
      have hz := (tower_edge q _ _ _ _ _ rfl rfl sx).1
      exact (tower_arg_acc f z hz).inv (.step (.push p q) sx)
end Starling
-- Join
namespace Starling
def Join (a b) := ∃ c, Red a c ∧ Red b c
theorem Red.join {a b} (r : Red a b) : Join a b := ⟨_,r,.refl _⟩
namespace Join
theorem refl (a) : Join a a := (Red.refl _).join
theorem symm {a b} (p : Join a b) : Join b a := by
  obtain ⟨c,h,k⟩ := p
  exact ⟨_,k,h⟩
theorem trans {a b c} (p : Join a b) (q : Join b c) : Join a c := by
  obtain ⟨_,h,k⟩ := p
  obtain ⟨_,l,m⟩ := q
  obtain ⟨_,r,s'⟩ := confluent k l
  exact ⟨_,h.trans r,m.trans s'⟩
theorem app {a b c d} (p : Join a b) (q : Join c d) : Join ((sa a c)) ((sa b d)) := by
  obtain ⟨_,h,k⟩ := p
  obtain ⟨_,l,m⟩ := q
  exact ⟨_,h.app l,k.app m⟩
theorem normal {a b} (p : Join a b) (ha : Normal a) (hb : Normal b) : a = b := by
  obtain ⟨_,h,k⟩ := p
  exact (ha.eq h).symm.trans (hb.eq k)
end Join
theorem Red.from_s {t} (p : Red s t) : t = s := by
  cases p with
  | refl => rfl
  | cons k => cases k
theorem redOne {f t} (p : Red f t) : ∀ a, f = (sa s a) → ∃ b, t = (sa s b) ∧ Red a b := by
  induction p with
  | refl => intros; subst_vars; exact ⟨_,rfl,.refl _⟩
  | cons r _ ih =>
    rintro a eq
    cases eq
    cases r with
    | left _ k => cases k
    | right _ k =>
      obtain ⟨_,e,q⟩ := ih _ rfl
      exact ⟨_,e,.cons k q⟩
theorem redTwo {f t} (p : Red f t) :
    ∀ x y, f = (sa (sa s x) y) → ∃ u v, t = (sa (sa s u) v) ∧ Red x u ∧ Red y v := by
  induction p with
  | refl => rintro _ _ rfl; exact ⟨_,_,rfl,.refl _,.refl _⟩
  | cons r _ ih =>
    rintro x y eq
    cases eq
    cases r with
    | left _ k =>
      cases k with
      | left _ j => cases j
      | right _ j =>
        obtain ⟨_,_,e,q,a⟩ := ih _ _ rfl
        exact ⟨_,_,e,.cons j q,a⟩
    | right _ k =>
      obtain ⟨_,_,e,q,a⟩ := ih _ _ rfl
      exact ⟨_,_,e,q,.cons k a⟩
theorem Join.children {a b x y u v} (p : Join a b) (e : Eval a ((sa (sa s x) y)))
    (h : Eval b ((sa (sa s u) v))) : Join x u ∧ Join y v := by
  obtain ⟨_,k,l⟩ := e.red.join.symm.trans (p.trans h.red.join)
  obtain ⟨_,_,rfl,m,n⟩ := redTwo k _ _ rfl
  obtain ⟨_,_,j,q,r⟩ := redTwo l _ _ rfl
  cases j
  exact ⟨⟨_,m,q⟩,⟨_,n,r⟩⟩
inductive Batch : Term → Term → Prop where
  | s : Batch s s
  | app {a b c d} : Batch a c → Batch b d → Batch ((sa a b)) ((sa c d))
  | split (a b c) : Batch ((sa (sa (sa OMA.S_s_combinator_word_problem.STerm.S a) b) c)) ((sa (sa a c) ((sa b c))))
theorem Batch.refl (t) : Batch t t := by
  induction t with
  | S => exact .s
  | app _ _ ih ik => exact .app ih ik
theorem Step.batch {a b} (p : Step a b) : Batch a b := by
  induction p with
  | base => exact .split _ _ _
  | left _ _ ih => exact .app ih (.refl _)
  | right _ _ ih => exact .app (.refl _) ih
theorem Batch.back {a b c} (p : Batch a b) (e : Eval b c) :
    ∃ d, Eval a d ∧ Batch d c := by
  induction e generalizing a with
  | zero => cases p; exact ⟨_,.zero,.s⟩
  | one =>
    cases p with
    | app k r => cases k; exact ⟨_,.one _,.app .s r⟩
  | two =>
    cases p with
    | app k r =>
      cases k with
      | app j h => cases j; exact ⟨_,.two _ _,.app (.app .s h) r⟩
    | split => exact ⟨_,.push (.two _ _) (.two _ _), .refl _⟩
  | push k r ih ir =>
    cases p with
    | split => exact ⟨_,.push (.two _ _) (.push k r),.refl _⟩
    | app f z =>
      obtain ⟨_,g,h⟩ := ih f
      rcases g.form with rfl | ⟨_,rfl⟩ | ⟨_,_,rfl⟩
      · cases h
      · cases h with
        | app l => cases l
      cases h with
      | app l j =>
        cases l with
        | app _ i =>
          obtain ⟨_,e,t⟩ := ir (.app (.app i z) (.app j z))
          exact ⟨_,.push g e,t⟩
theorem Step.back_two {a b x y} (p : Step a b) (e : Eval b ((sa (sa s x) y))) :
    ∃ u v, Eval a ((sa (sa s u) v)) := by
  obtain ⟨_,g,h⟩ := p.batch.back e
  rcases g.form with rfl | ⟨_,rfl⟩ | ⟨_,_,rfl⟩
  · cases h
  · cases h with
    | app l => cases l
  · exact ⟨_,_,g⟩
theorem Red.back_two {a b x y} (p : Red a b) (e : Eval b ((sa (sa s x) y))) :
    ∃ u v, Eval a ((sa (sa s u) v)) := by
  induction p with
  | refl => exact ⟨_,_,e⟩
  | cons k _ ih =>
    obtain ⟨_,_,d⟩ := ih e
    exact k.back_two d
theorem Join.head {a b x y} (p : Join a b) (e : Eval a ((sa (sa s x) y))) :
    ∃ u v, Eval b ((sa (sa s u) v)) ∧ Join x u ∧ Join y v := by
  obtain ⟨_,r,k⟩ := e.red.join.symm.trans p
  obtain ⟨_,_,rfl,_⟩ := redTwo r _ _ rfl
  obtain ⟨_,_,h⟩ := k.back_two (.two _ _)
  exact ⟨_,_,h,p.children e h⟩
end Starling
-- Ray
namespace Starling
def G : Nat → Term
  | 0 => (sa Jₛ Iₛ)
  | n+1 => (sa Iₛ (G n))
abbrev Z (m n : Nat) := (sa (G m) (G n))
theorem G_wide (i) : Wide (G i) := by
  cases i <;> exact no_tower_two
theorem G_not_last_s (i) (p) : G i ≠ (sa p s) := by
  cases i with
  | zero => simp [G,Iₛ]
  | succ i =>
    rintro h
    exact (G_wide i).ne (STerm.app.inj h).2
theorem G_zero_inv {f} (e : Eval f ((sa (sa s Iₛ) Iₛ))) : f = G 0 := by
  cases e with
  | two => rfl
  | push p q =>
    rcases q.has_last _ _ rfl _ _ rfl with ⟨eq,h⟩ | ⟨_,h,_⟩
    · cases eq; cases h
    · cases h
theorem G_succ_inv {f i} (e : Eval f ((sa (sa s s) (G i)))) : f = G (i+1) := by
  cases e with
  | two => rfl
  | push p q =>
    rcases q.has_last _ _ rfl _ _ rfl with ⟨eq,h⟩ | ⟨_,h,_⟩
    · cases eq
      exact (G_not_last_s i _ h).elim
    · exact (G_not_last_s i _ h).elim
theorem z_zero (n) : Eval (Z 0 n) ((sa (sa s (G (n+1))) (Z n (n+1)))) :=
  .push (.two _ _) (.push (.two _ _) (.two _ _))
theorem z_succ (m n) : Eval (Z (m+1) n) ((sa (sa s (G n)) (Z m n))) :=
  .push (.two _ _) (.two _ _)
inductive Settles : Term → Prop where
  | stop {t} : (∀ x y, ¬ Eval t ((sa (sa s x) y))) → Settles t
  | seed (m n) : Settles (Z m n)
  | more {t x y} : Eval t ((sa (sa s x) y)) → Settles y → Settles t
namespace Ray
def Bad (t) := ¬ Settles t
theorem Bad.next {t} (h : Bad t) : ∃ x y, Eval t ((sa (sa s x) y)) ∧ Bad y := by
  by_cases k : ∃ x y, Eval t ((sa (sa s x) y))
  · obtain ⟨x,y,e⟩ := k
    exact ⟨_,_,e,fun f => h (.more e f)⟩
  · exact (h (.stop fun _ _ e => k ⟨_,_,e⟩)).elim
theorem Bad.tail {t x y} (h : Bad t) (e : Eval t ((sa (sa s x) y))) : Bad y :=
  fun f => h (.more e f)
theorem Bad.of_tail {t x y} (h : Bad y) (e : Eval t ((sa (sa s x) y))) : Bad t := by
  rintro (k | ⟨m,n⟩ | ⟨q,r⟩)
  · exact k _ _ e
  · cases m with
    | zero => cases e.unique (z_zero n); exact h (.seed _ _)
    | succ m => cases e.unique (z_succ m n); exact h (.seed _ _)
  · cases e.unique q; exact h r
theorem Bad.wide {t} (h : Bad t) : Wide t := by
  obtain ⟨_,_,e,_⟩ := h.next
  exact fun k => k.no_eval2 e
theorem Bad.fork {f x y z} (h : Bad ((sa f z))) (e : Eval f ((sa (sa s x) y))) :
    Bad ((sa (sa x z) ((sa y z)))) := by
  obtain ⟨_,_,p,r⟩ := h.next
  cases p with
  | two => cases e.one_inv
  | push p q => cases e.unique p; exact r.of_tail q
theorem Bad.drop {x y} (h : Bad ((sa (sa s x) y))) : Bad y := h.tail (.two _ _)
theorem Bad.peel {f b z} (h : Bad ((sa f z))) (e : Eval f ((sa (sa s s) b))) :
    Bad ((sa b z)) := (h.fork e).drop
theorem Bad.turn {f b z} (h : Bad ((sa f z))) (e : Eval f ((sa (sa s Iₛ) b))) :
    Bad ((sa z ((sa b z)))) := (h.fork e).peel (.two _ _)
theorem Bad.noS {z} (h : Bad ((sa s z))) : False := by
  obtain ⟨_,_,p,_⟩ := h.next
  cases p.one_inv
theorem Bad.three {a b c} (h : Bad ((sa (sa a b) c)))
    (ha : Wide a) (hb : Wide b) (hc : Wide c) : False := by
  obtain ⟨_,_,p,_⟩ := h.next
  exact p.no_three ha hb hc
theorem Bad.top {g z} (h : Bad ((sa g z))) :
    (∃ x, g = (sa s x) ∧ Bad z) ∨ ∃ a b, Eval g ((sa (sa s a) b)) := by
  obtain ⟨_,_,p,r⟩ := h.next
  cases p with
  | two => exact .inl ⟨_,rfl,r⟩
  | push e => exact .inr ⟨_,_,e⟩
theorem Bad.tripleTower {a u v} (h : Bad ((sa (sa (sa s a) u) v)))
    (hu : Wide u) (hv : Wide v)
    (du : ∀ w, Wide w → Bad ((sa u w)) → False)
    (dv : ∀ w, Wide w → Bad ((sa v w)) → False) : False := by
  induction a generalizing u v with
  | S => exact du _ hv (h.fork (.two _ _)).drop
  | app f r _ ih =>
    have k := h.fork (.two _ _)
    by_cases hf : f = s
    · subst f
      exact ih k hv (hv.up _) dv (fun _ hw p => p.three hu hv hw)
    · exact k.three (wide_of_ne hf _) hv (hv.up _)
theorem Bad.high {a b z} (h : Bad ((sa (sa (sa s ((sa s ((sa s a))))) b) z)))
    (hb : Wide b) (hz : Wide z) : False := by
  have k := (h.fork (.two _ _)).fork (.two _ _)
  have he := hz.up b
  have hf := he.up z
  have dh := fun w hw (p : Bad ((sa (sa b z) w))) => p.three hb hz hw
  have dk := fun w hw (p : Bad ((sa (sa z ((sa b z))) w))) => p.three hz he hw
  exact k.tripleTower he hf dh dk
theorem Bad.four {a b z} (h : Bad ((sa (sa (sa s ((sa s ((sa s ((sa s a))))))) b) z)))
    (hz : Wide z) : False :=
  (h.fork (.two _ _)).high hz (hz.up _)
end Ray
end Starling
-- Route
namespace Starling.Ray
def Pass (g : Term) := ∀ {z}, Wide z → Bad ((sa g z)) → Bad z
def Shift (g b : Term) := ∀ {z}, Wide z → Bad ((sa g z)) → Bad ((sa z ((sa b z))))
def Double (g : Term) := ∀ {z}, Wide z → Bad ((sa g z)) → Bad ((sa z ((sa z ((sa Iₛ z))))))
abbrev Before := Relation.TransGen TowerDown
theorem before_wf : WellFounded Before :=
  (show WellFounded TowerDown from ⟨towerDown_acc⟩).transGen
inductive Route (g : Term) : Prop where
  | pass : Pass g → Route g
  | shift {b} : Shift g b → (b = s ∨ Before b g) → (b = Iₛ → ∃ n, g = G n) → Route g
  | double : Double g → Route g
theorem routeS {g b} (e : Eval g ((sa (sa s s) b))) (r : Route b) : Route g := by
  cases r with
  | pass h => exact .pass fun w p => h w (p.peel e)
  | double h => exact .double fun w p => h w (p.peel e)
  | shift h d k =>
    refine .shift (fun w p => h w (p.peel e)) (d.imp_right fun l => .tail l (.step e .base)) ?_
    intro eq
    obtain ⟨n,rfl⟩ := k eq
    exact ⟨_,G_succ_inv e⟩
theorem Bad.rotate {g b z} (p : Bad ((sa g z))) (e : Eval g ((sa (sa s Jₛ) b))) :
    Bad ((sa (sa b z) ((sa z ((sa b z)))))) :=
  (p.fork e).turn (.two _ _)
theorem routeJ {g b} (e : Eval g ((sa (sa s Jₛ) b))) : Route g := by
  by_cases hb : Wide b
  · exact .pass fun w p => ((p.rotate e).three hb w ((w.up _).up _)).elim
  have t : Tower b := Classical.byContradiction hb
  cases t with
  | base =>
    exact .shift (b := s) (fun _ p => (p.rotate e).drop) (.inl rfl) (by simp [Iₛ])
  | @succ b tb =>
    cases tb with
    | base => exact .double fun _ p => (p.rotate e).peel (.two _ _)
    | @succ d td =>
      cases td with
      | base =>
        refine .pass fun w p => ?_
        have h := (p.rotate e).turn (.two _ _)
        exact (h.three w (w.up _) (((w.up _).up _).up _)).elim
      | succ => exact .pass fun w p => ((p.rotate e).high w ((w.up _).up _)).elim
theorem route (g) : Route g := by
  induction g using (show WellFounded TowerDown from ⟨towerDown_acc⟩).induction with
  | h g ih =>
    by_cases h : ∃ a b, Eval g ((sa (sa s a) b))
    · obtain ⟨a,b,e⟩ := h
      by_cases ha : Wide a
      · exact .pass fun w p => ((p.fork e).three ha w (w.up _)).elim
      have t : Tower a := Classical.byContradiction ha
      cases t with
      | base => exact routeS e (ih _ (.step e .base))
      | succ t =>
        cases t with
        | base =>
          exact .shift (b := b) (fun _ p => p.turn e)
            (.inr (.single (.step e (.succ .base))))
            (fun he => by subst b; exact ⟨0,G_zero_inv e⟩)
        | succ t =>
          cases t with
          | base => exact routeJ e
          | succ => exact .pass fun w p => ((p.fork e).high w (w.up _)).elim
    · refine .pass fun w p => ?_
      rcases p.top with ⟨_,_,r⟩ | k
      · exact r
      · exact (h k).elim
theorem single_right {z} (w : Wide z) (g) : ¬ Bad ((sa g ((sa s z)))) := by
  induction g using before_wf.induction with
  | h g ih =>
    intro p
    have wz := w.up s
    cases route g with
    | pass k => exact (k wz p).noS
    | double k => exact (k wz p).drop.drop.drop.noS
    | @shift b k d _ =>
      have q := (k wz p).drop
      rcases d with rfl | l
      · exact q.noS
      · exact ih _ l q
def Inert (z) := ∀ {v}, Wide v → Bad ((sa z v)) → False
theorem inert_pair {a b} (x : Wide a) (y : Wide b) : Inert ((sa a b)) :=
  fun w p => p.three x y w
theorem inert_right {g z} (w : Wide z) (d : Inert z) (p : Bad ((sa g z))) : Bad z := by
  cases route g with
  | pass k => exact k w p
  | shift k => exact (d (w.up _) (k w p)).elim
  | double k => exact (d ((w.up _).up _) (k w p)).elim
def Hard (t) := ∀ {u}, Wide u → Inert u → Bad ((sa t u)) → False
theorem high_inert {t z} (w : Wide z) (v : Wide t) (d : Hard t) (b) :
    ¬Bad ((sa (sa b t) ((sa z ((sa b t)))))) := by
  intro p
  have w' := v.up b
  have u := w'.up z
  have k : Inert ((sa z ((sa b t)))) := inert_pair w w'
  by_cases hb : Wide b
  · exact p.three hb v u
  have tb : Tower b := Classical.byContradiction hb
  cases tb with
  | base => exact single_right v _ p.drop
  | succ tb =>
    cases tb with
    | base => exact d u k (p.peel (.two _ _))
    | succ tb =>
      cases tb with
      | base => exact k (u.up _) (p.turn (.two _ _))
      | succ => exact p.high v u
def Cold (z) := (∀ b, ¬ Bad ((sa z ((sa b z))))) ∧ ¬ Bad ((sa z ((sa z ((sa Iₛ z))))))
theorem Inert.cold {z} (d : Inert z) (v : Wide z) : Cold z :=
  ⟨fun _ p => d (v.up _) p, fun p => d ((v.up _).up _) p⟩
theorem Shift.hard {z b} (r : Shift z b) : Hard z :=
  fun w d p => d (w.up _) (r w p)
theorem Double.hard {z} (r : Double z) : Hard z :=
  fun w d p => d ((w.up _).up _) (r w p)
theorem Shift.cold {z b} (r : Shift z b) (w : Wide z) (v : Wide b) : Cold z := by
  constructor
  · intro l p
    exact high_inert v w r.hard l (r (w.up _) p)
  · intro p
    exact r.hard ((w.up _).up _) (inert_pair w (w.up _)) p
theorem cold_right {g z} (w : Wide z) (d : Cold z) (p : Bad ((sa g z))) : Bad z := by
  cases route g with
  | pass k => exact k w p
  | shift k => exact (d.1 _ (k w p)).elim
  | double k => exact (d.2 (k w p)).elim
theorem cold_high {b z} (w : Wide z) (t : Tower b) (a : b ≠ s) (i : b ≠ Iₛ) :
    Cold ((sa b z)) := by
  cases t with
  | base => contradiction
  | succ t =>
    cases t with
    | base => contradiction
    | succ t =>
      cases t with
      | base =>
        exact Shift.cold (b := z) (fun _ p => p.turn (.two _ _)) (w.up _) w
      | succ =>
        exact Inert.cold (fun v p => p.high w v) (w.up _)
theorem tower_bad {b z} (t : Tower b) (h : Bad ((sa b z))) : Bad z := by
  cases t with
  | base => exact h.noS.elim
  | succ => exact h.drop
theorem diagonal {z} (w : Wide z) (p : Bad ((sa z ((sa Iₛ z))))) : Bad z := by
  have v := w.up Iₛ
  cases route z with
  | pass h => exact (h v p).drop
  | double h =>
    have r := (h v p).peel (.two _ _)
    exact (h.hard ((v.up _).up _) (inert_pair v (v.up _)) r).elim
  | @shift b h _ k =>
    have q := (h v p).peel (.two _ _)
    by_cases hb : Wide b
    · exact (h.hard (v.up _) (inert_pair hb v) q).elim
    by_cases hs : b = s
    · subst b; exact (single_right v _ q).elim
    by_cases he : b = Iₛ
    · obtain ⟨n,rfl⟩ := k he
      exact (p (.seed n (n+1))).elim
    have d := cold_high v (Classical.byContradiction hb) hs he
    exact (d.1 _ (h (v.up _) q)).elim
theorem wide_right {z} (w : Wide z) (g) : Bad ((sa g z)) → Bad z := by
  induction g using before_wf.induction with
  | h g ih =>
    intro p
    cases route g with
    | pass k => exact k w p
    | double k => exact diagonal w (inert_right ((w.up _).up _) (inert_pair w (w.up _)) (k w p))
    | @shift b k d _ =>
      have q := k w p
      by_cases hb : Wide b
      · rcases d with rfl | l
        · exact (hb .base).elim
        · exact ih _ l (inert_right (w.up _) (inert_pair hb w) q)
      have t : Tower b := Classical.byContradiction hb
      by_cases hs : b = s
      · subst b; exact (single_right w _ q).elim
      by_cases he : b = Iₛ
      · subst b; exact diagonal w q
      exact tower_bad t (cold_right (w.up _) (cold_high w t hs he) q)
end Starling.Ray
-- Classification
namespace Starling
namespace Ray
theorem Bad.rotate_ne {t b z} (p : Bad ((sa t z))) (e : Eval t ((sa (sa s Jₛ) b)))
    (w : Wide z) (hs : b ≠ s) (hi : b ≠ Iₛ) : False := by
  by_cases hb : Wide b
  · exact (p.rotate e).three hb w ((w.up _).up _)
  have tb : Tower b := Classical.byContradiction hb
  cases tb with
  | base => contradiction
  | succ tb =>
    cases tb with
    | base => contradiction
    | succ tb =>
      cases tb with
      | base => exact ((p.rotate e).turn (.two _ _)).three w (w.up _) (((w.up _).up _).up _)
      | succ => exact (p.rotate e).high w ((w.up _).up _)
theorem Bad.forced {x z u} (p : Bad ((sa (sa x z) u))) (hx : Wide x) (nz : z ≠ s) (w : Wide u) :
    ∃ b, Eval ((sa x z)) ((sa (sa s Iₛ) b)) := by
  rcases p.top with ⟨_,eq,_⟩ | ⟨a,b,e⟩
  · cases eq; exact (hx .base).elim
  by_cases h : Wide a
  · exact ((p.fork e).three h w (w.up _)).elim
  have t : Tower a := Classical.byContradiction h
  rcases e.has_last _ _ rfl _ _ rfl with ⟨rfl,_⟩ | ⟨r,rfl,_,le⟩
  · exact (hx (.succ t)).elim
  cases t with
  | base =>
    cases z with
    | S => contradiction
    | app f g =>
      have := size_pos f
      have := size_pos g
      simp only [size] at le
      omega
  | succ t =>
    cases t with
    | base => exact ⟨_,e⟩
    | succ t =>
      cases t with
      | base => exact (p.rotate_ne e w (by simp) (by simp [Iₛ])).elim
      | succ => exact ((p.fork e).high w (w.up _)).elim
theorem Bad.cold_app {x z} (p : Bad ((sa x z))) (hx : Wide x) (nz : z ≠ s) :
    Cold ((sa x z)) := by
  have w := wide_of_ne hx.ne z
  by_cases d : Inert ((sa x z))
  · exact d.cold w
  have k : ∃ u, Wide u ∧ Bad ((sa (sa x z) u)) := by
    apply Classical.byContradiction
    exact fun h => d fun v q => h ⟨_,v,q⟩
  obtain ⟨_,v,q⟩ := k
  obtain ⟨_,e⟩ := q.forced hx nz v
  exact Shift.cold (fun _ f => f.turn e) w (p.tail e).wide
theorem Bad.lower {g z x y} (p : Bad ((sa g z))) (e : Eval g ((sa (sa s x) y))) (ny : y ≠ s) :
    Bad ((sa y z)) :=
  wide_right (wide_of_ne ny _) _ (p.fork e)
theorem Bad.narrow {g z x y} (p : Bad ((sa g z))) (e : Eval g ((sa (sa s x) y))) (ny : y ≠ s)
    (t : Tower z) (nz : z ≠ s) : Tower x := by
  have q := p.lower e ny
  have wy : Wide y := fun h => (tower_bad h q).wide t
  apply Classical.byContradiction
  intro hx
  obtain ⟨_,f⟩ := (p.fork e).forced hx nz q.wide
  exact (q.cold_app wy nz).1 _ ((p.fork e).turn f)
def Low : Term → Prop
  | s => False
  | (sa a s) => a = s
  | (sa _ ((sa b c))) => Low ((sa b c))
theorem Low.up {t} (h : Low t) (f) : Low ((sa f t)) := by
  cases t with
  | S => exact False.elim h
  | app => exact h
theorem Low.eval {t u} (l : Low t) (e : Eval t u) : Low u := by
  induction e with
  | zero | one | two => exact l
  | @push f a b z u p q _ ih =>
    cases z with
    | S =>
      change f = s at l
      subst f
      cases p
    | app i j => exact ih (((show Low ((sa i j)) from l).up b).up ((sa a ((sa i j)))))
theorem Low.tail {t x y} (l : Low t) (e : Eval t ((sa (sa s x) y))) : Low y := by
  have k := l.eval e
  cases y with
  | S => cases (show (sa s x) = s from k)
  | app => exact k
theorem Low.ne {t} (h : Low t) : t ≠ s := by rintro rfl; exact h
theorem tower_low {z} (t : Tower z) (nz : z ≠ s) : Low z := by
  cases t with
  | base => contradiction
  | @succ a r =>
    by_cases h : a = s
    · subst a; exact (rfl : s = s)
    · exact (tower_low r h).up _
termination_by size z
decreasing_by simp_all [size]
theorem low_case (g) {z} (t : Tower z) (nz : z ≠ s) : Low g → ¬ Bad ((sa g z)) := by
  induction g using (show WellFounded TowerDown from ⟨towerDown_acc⟩).induction with
  | h g ih =>
    intro l p
    rcases p.top with ⟨_,_,b⟩ | ⟨x,y,e⟩
    · exact b.wide t
    have d := l.tail e
    exact ih _ (.step e (p.narrow e d.ne t nz)) d (p.lower e d.ne)
theorem tall_case (g) {z} (t : Tower z) (nz : z ≠ s) : ¬ Bad ((sa g z)) := by
  induction g using (show WellFounded TowerDown from ⟨towerDown_acc⟩).induction with
  | h g ih =>
    intro p
    rcases p.top with ⟨_,_,b⟩ | ⟨x,y,e⟩
    · exact b.wide t
    by_cases ny : y = s
    · subst y
      exact low_case _ (.succ t) (by simp) ((tower_low t nz).up _) (p.fork e)
    exact ih _ (.step e (p.narrow e ny t nz)) (p.lower e ny)
theorem G_s_inert (m) : Inert ((sa (G m) s)) := by
  induction m with
  | zero =>
    intro u v p
    have e : Eval ((sa (G 0) s)) ((sa (sa s ((sa Iₛ s))) ((sa s ((sa Iₛ s)))))) :=
      .push (.two _ _) (.push (.two _ _) (.two _ _))
    exact (p.fork e).three no_tower_two v (v.up _)
  | succ m ih =>
    intro u v p
    exact ih v (p.peel (.push (.two _ _) (.two _ _)))
theorem seed_s (m n) : ¬ Bad ((sa (Z m n) s)) := by
  intro p
  cases m with
  | zero => exact G_s_inert _ (wide_of_ne (by simp [Z]) _) (p.fork (z_zero n))
  | succ m => exact G_s_inert _ (wide_of_ne (by simp [Z]) _) (p.fork (z_succ m n))
theorem base_case {g} (r : Settles g) : ¬ Bad ((sa g s)) := by
  induction r with
  | seed m n => exact seed_s m n
  | stop k =>
    intro p
    rcases p.top with ⟨_,_,b⟩ | ⟨_,_,e⟩
    · exact b.wide .base
    · exact k _ _ e
  | @more t x y e _ ih =>
    intro p
    by_cases h : y = s
    · subst y; exact tall_case _ (.succ .base) (by simp) (p.fork e)
    · exact ih (p.lower e h)
end Ray
theorem settles (t : Term) : Settles t := by
  induction t with
  | S => exact .stop (by intros _ _ p; cases p)
  | app f z a b =>
    apply Classical.byContradiction
    intro p
    by_cases w : Wide z
    · exact Ray.wide_right w f p b
    by_cases h : z = s
    · subst z; exact Ray.base_case a p
    · exact Ray.tall_case _ (Classical.byContradiction w) h p
end Starling
-- NoRayLoop
namespace Starling
theorem Normal.s : Normal OMA.S_s_combinator_word_problem.STerm.S := by intro _ p; cases p
theorem Normal.one {x} (hx : Normal x) : Normal ((sa OMA.S_s_combinator_word_problem.STerm.S x)) := by
  intro _ p
  cases p with
  | left _ k => cases k
  | right _ k => exact hx _ k
theorem Normal.two {x y} (hx : Normal x) (hy : Normal y) :
    Normal ((sa (sa OMA.S_s_combinator_word_problem.STerm.S x) y)) := by
  intro _ p
  cases p with
  | left _ k => exact hx.one _ k
  | right _ k => exact hy _ k
theorem G_normal (n) : Normal (G n) := by
  induction n with
  | zero => exact .two (.one .s) (.one .s)
  | succ n ih => exact .two .s ih
theorem G_size (n) : size (G n) = 2*n+5 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [G,Iₛ,size,ih]; omega
inductive RayPath : Term → Term → Prop where
  | refl (a) : RayPath a a
  | cons {t x y u} : Eval t ((sa (sa s x) y)) → RayPath y u → RayPath t u
theorem RayPath.trans {t u v} (p : RayPath t u) (q : RayPath u v) : RayPath t v := by
  induction p with
  | refl => exact q
  | cons h _ ih => exact .cons h (ih q)
theorem RayPath.change {t u v} (p : RayPath t u) (k : Join t v) :
    ∃ w, RayPath v w ∧ Join u w := by
  induction p generalizing v with
  | refl => exact ⟨_,.refl _,k⟩
  | cons e _ ih =>
    obtain ⟨_,_,f,_,b⟩ := k.head e
    obtain ⟨_,q,r⟩ := ih b
    exact ⟨_,.cons f q,r⟩
def RayLoop (t) := ∃ x y u, Eval t ((sa (sa s x) y)) ∧ RayPath y u ∧ Join t u
theorem RayLoop.advance {t x y} (l : RayLoop t) (e : Eval t ((sa (sa s x) y))) : RayLoop y := by
  obtain ⟨_,_,_,f,p,r⟩ := l
  cases e.unique f
  obtain ⟨_,_,k,_,b⟩ := r.head e
  cases p with
  | refl => exact ⟨_,_,_,k,.refl _,b⟩
  | cons g q => exact ⟨_,_,_,g,q.trans (.cons k (.refl _)),b⟩
namespace Ray
def Higher (n : Nat) (t : Term) :=
  ∃ i j, t = Z i j ∧ n < (if i = 0 then j+1 else j)
theorem Higher.advance {n t x y} (h : Higher n t) (e : Eval t ((sa (sa s x) y))) :
    Higher n y ∧ ∃ k, n < k ∧ x = G k := by
  obtain ⟨i,j,rfl,h⟩ := h
  cases i with
  | zero =>
    cases e.unique (z_zero j)
    simp at h
    exact ⟨⟨_,_,rfl,by split <;> omega⟩,_,by omega,rfl⟩
  | succ i =>
    cases e.unique (z_succ i j)
    simp at h
    exact ⟨⟨_,_,rfl,by split <;> omega⟩,_,by omega,rfl⟩
theorem Higher.path {n t v} (h : Higher n t) (p : RayPath t v) : Higher n v := by
  induction p with
  | refl => exact h
  | cons e _ ih => exact ih (h.advance e).1
theorem one_no_loop (n) : ¬ RayLoop (Z 1 n) := by
  rintro ⟨_,_,_,e,p,r⟩
  cases e.unique (z_succ 0 n)
  have h : Higher n (Z 0 n) := ⟨0,n,rfl,by simp⟩
  obtain ⟨_,_,k,a,_⟩ := r.head (z_succ 0 n)
  obtain ⟨_,lt,rfl⟩ := ((h.path p).advance k).2
  have q := congrArg size (a.normal (G_normal _) (G_normal _))
  simp only [G_size] at q
  omega
theorem pos_no_loop (m n) : ¬ RayLoop (Z (m+1) n) := by
  induction m with
  | zero => exact one_no_loop n
  | succ m ih => exact fun p => ih (p.advance (z_succ _ _))
theorem seed_no_loop (m n) : ¬ RayLoop (Z m n) := by
  intro p
  cases m with
  | succ => exact pos_no_loop _ _ p
  | zero =>
    have q := p.advance (z_zero n)
    cases n with
    | succ => exact pos_no_loop _ _ q
    | zero => exact pos_no_loop _ _ (q.advance (z_zero 1))
end Ray
theorem no_ray_loop (t) : ¬ RayLoop t := by
  induction settles t with
  | stop k =>
    rintro ⟨_,_,_,e,_⟩
    exact k _ _ e
  | seed m n => exact Ray.seed_no_loop m n
  | more e _ ih => exact fun l => ih (l.advance e)
end Starling
-- Cut
namespace Starling
inductive Trace : Term → Term → List Term → Prop where
  | leaf {f h z} : Join f h → Trace f z [h]
  | node {f x y z u v} : Eval f ((sa (sa s x) y)) → Trace y z u →
      Trace ((sa x z)) ((sa y z)) v → Trace f z (u ++ v)
theorem Trace.change {a b z w l} (t : Trace a z l) (p : Join a b) (q : Join z w) :
    Trace b w l := by
  induction t generalizing b w with
  | leaf k => exact .leaf (p.symm.trans k)
  | node e _ _ left right =>
    obtain ⟨_,_,f,x,y⟩ := p.head e
    exact .node f (left y q) (right (x.app q) (y.app q))
theorem Trace.bottom {f z l} (t : Trace f z l) :
    ∃ h us a, l = h :: us ∧ RayPath f a ∧ Join a h := by
  induction t with
  | leaf k => exact ⟨_,[],_,rfl,.refl _,k⟩
  | node e _ _ left _ =>
    obtain ⟨_,_,_,rfl,p,q⟩ := left
    exact ⟨_,_,_,rfl,.cons e p,q⟩
theorem Trace.clash {f x y z l h u v} (k : Join f h)
    (e : Eval f ((sa (sa s x) y))) (t : Trace y z l) (m : h :: u = l ++ v) : False := by
  obtain ⟨_,_,_,rfl,p,q⟩ := t.bottom
  cases m
  exact no_ray_loop _ ⟨_,_,_,e,p,k.trans q.symm⟩
theorem Trace.align {f z u v} (p : Trace f z u) (q : Trace f z v)
    {a b} (e : u ++ a = v ++ b) : u = v ∧ a = b := by
  induction p generalizing v a b with
  | leaf k =>
    cases q with
    | leaf => simp at e; simp [e]
    | node h l r =>
      rw [List.append_assoc] at e
      exact (Trace.clash k h l e).elim
  | node h l r hl hr =>
    cases q with
    | leaf k =>
      rw [List.append_assoc] at e
      exact (Trace.clash k h l e.symm).elim
    | node g j k =>
      cases h.unique g
      rw [List.append_assoc,List.append_assoc] at e
      obtain ⟨rfl,m⟩ := hl j e
      obtain ⟨rfl,n⟩ := hr k m
      exact ⟨rfl,n⟩
inductive Cuts : Term → List Term → Prop where
  | base : Cuts s []
  | app {f z l r} : Cuts z l → Trace f z r → Cuts ((sa f z)) (l ++ r)
def word : Term → List Term
  | s => []
  | (sa f z) => word z ++ [f]
theorem Cuts.self (t) : Cuts t (word t) := by
  induction t with
  | S => exact .base
  | app _ _ _ ih => exact .app ih (.leaf (.refl _))
theorem Cuts.back_step {t u l} (h : Step t u) (q : Cuts u l) : Cuts t l := by
  induction h generalizing l with
  | base x y z =>
    cases q with
    | app j k =>
      cases j with
      | app a b =>
        rw [List.append_assoc]
        exact .app a (.node (.two _ _) b k)
  | left _ p _ =>
    cases q with
    | app j k => exact .app j (k.change (Red.single p).join.symm (.refl _))
  | right _ p ih =>
    cases q with
    | app j k => exact .app (ih j) (k.change (.refl _) (Red.single p).join.symm)
theorem Cuts.of_red {t u} (p : Red t u) : Cuts t (word u) := by
  induction p with
  | refl => exact .self _
  | cons h _ ih => exact .back_step h ih
theorem Cuts.align {t u v} (p : Cuts t u) (q : Cuts t v)
    {a b} (e : u ++ a = v ++ b) : u = v ∧ a = b := by
  induction p generalizing v a b with
  | base => cases q; exact ⟨rfl,e⟩
  | app _ k ih =>
    cases q with
    | app j h =>
      rw [List.append_assoc,List.append_assoc] at e
      obtain ⟨rfl,m⟩ := ih j e
      obtain ⟨rfl,n⟩ := k.align h m
      exact ⟨rfl,n⟩
theorem noWordExtension {t u v} (p : Red t u) (q : Red t v) {a}
    (h : word u ++ a = word v) : a = [] :=
  ((Cuts.of_red p).align (Cuts.of_red q) (h.trans (List.append_nil _).symm)).2
end Starling
-- Spine
namespace Starling
inductive Suffix (w : Term) : Term → Prop where
  | here : Suffix w w
  | up {t} (a) : Suffix w t → Suffix w ((sa a t))
theorem Suffix.trans {w t u} (p : Suffix w t) (q : Suffix t u) : Suffix w u := by
  induction q with
  | here => exact p
  | up a _ ih => exact .up a ih
theorem Suffix.le {w t} (p : Suffix w t) : size w ≤ size t := by
  induction p with
  | here => exact Nat.le_refl _
  | up _ _ ih => rw [size]; omega
theorem Suffix.nf {w t} (p : Suffix w t) (h : Normal t) : Normal w := by
  induction p with
  | here => exact h
  | up _ _ ih => exact ih h.right
theorem Suffix.keep {w t u} (p : Suffix w t) (h : Normal w) (r : Step t u) :
    Suffix w u := by
  induction p generalizing u with
  | here => exact (h _ r).elim
  | up a p ih =>
    cases r with
    | base => exact .up _ (.up _ p)
    | left => exact .up _ p
    | right _ k => exact .up _ (ih k)
theorem Suffix.stays {w t u} (p : Suffix w t) (h : Normal w) (r : Red t u) :
    Suffix w u := by
  induction r with
  | refl => exact p
  | cons k _ ih => exact ih (p.keep h k)
def Occurs (n t : Term) := ∃ u, Red t u ∧ Suffix n u
theorem occurs_iff {n t u} (h : Normal n) (p : Red t u) : Occurs n t ↔ Occurs n u := by
  constructor
  · rintro ⟨v,q,sf⟩
    obtain ⟨w,r,k⟩ := confluent p q
    exact ⟨w,r,sf.stays h k⟩
  · rintro ⟨v,q,sf⟩
    exact ⟨v,p.trans q,sf⟩
theorem above_unique {w f g t} (p : Suffix ((sa f w)) t) (q : Suffix ((sa g w)) t) : f = g := by
  induction p with
  | here =>
    cases q with
    | here => rfl
    | up _ r =>
      have := r.le
      have := size_pos g
      simp only [size] at *
      omega
  | up a r ih =>
    cases q with
    | here =>
      have := r.le
      have := size_pos f
      simp only [size] at *
      omega
    | up _ q => exact ih q
def wrap (xs : List Term) (w : Term) : Term :=
  xs.foldl (fun u x => (sa x u)) w
theorem wrap_suf (xs : List Term) (w) : Suffix w (wrap xs w) := by
  induction xs generalizing w with
  | nil => exact .here
  | cons a xs ih => exact (Suffix.up a .here).trans (ih _)
theorem wrap_red (xs : List Term) {t u} (p : Red t u) : Red (wrap xs t) (wrap xs u) := by
  induction xs generalizing t u with
  | nil => exact p
  | cons a xs ih => exact ih (.right a p)
theorem wrap_append (xs ys : List Term) (w) : wrap (xs ++ ys) w = wrap ys (wrap xs w) := by
  simp [wrap,List.foldl_append]
end Starling
-- Order
namespace Starling
def Proper (a b) := ∃ f, Suffix ((sa f a)) b
def Below (a b) := ∃ x y, Red a x ∧ Red b y ∧ Suffix x y
theorem Proper.suffix {a b} (p : Proper a b) : Suffix a b := by
  obtain ⟨f,h⟩ := p
  exact (Suffix.up f .here).trans h
theorem Suffix.cases' {a b} (p : Suffix a b) : a = b ∨ Proper a b := by
  induction p with
  | here => exact .inl rfl
  | up a _ ih =>
    rcases ih with rfl | ⟨_,k⟩
    · exact .inr ⟨a,.here⟩
    · exact .inr ⟨_,.up _ k⟩
theorem Suffix.compare {a b t} (p : Suffix a t) (q : Suffix b t) :
    Suffix a b ∨ Suffix b a := by
  induction p with
  | here => exact .inr q
  | up a k ih =>
    cases q with
    | here => exact .inl (.up _ k)
    | up _ j => exact ih j
theorem Suffix.add {a b} (p : Suffix a b) : ∃ w, word a ++ w = word b := by
  induction p with
  | here => exact ⟨[],List.append_nil _⟩
  | up f _ ih =>
    obtain ⟨_,h⟩ := ih
    exact ⟨_ ++ [f],by rw [← List.append_assoc,h,word]⟩
theorem Proper.add {a b} (p : Proper a b) : ∃ f w, word a ++ (f :: w) = word b := by
  obtain ⟨f,h⟩ := p
  obtain ⟨w,k⟩ := h.add
  rw [word,List.append_assoc] at k
  exact ⟨_,_,k⟩
theorem Proper.step {a b c} (p : Proper a b) (r : Step b c) :
    ∃ d, Red a d ∧ Proper d c := by
  obtain ⟨f,h⟩ := p
  induction h generalizing c with
  | here =>
    cases r with
    | base => exact ⟨_,.refl _,_,.up _ .here⟩
    | left => exact ⟨_,.refl _,_,.here⟩
    | right _ k => exact ⟨_,.single k,_,.here⟩
  | up _ h ih =>
    cases r with
    | base => exact ⟨_,.refl _,_,.up _ (.up _ h)⟩
    | left => exact ⟨_,.refl _,_,.up _ h⟩
    | right _ k =>
      obtain ⟨_,q,_,s⟩ := ih k
      exact ⟨_,q,_,.up _ s⟩
theorem Proper.red {a b c} (p : Proper a b) (r : Red b c) :
    ∃ d, Red a d ∧ Proper d c := by
  induction r generalizing a with
  | refl => exact ⟨_,.refl _,p⟩
  | cons k _ ih =>
    obtain ⟨_,q,s⟩ := p.step k
    obtain ⟨_,v,w⟩ := ih s
    exact ⟨_,q.trans v,w⟩
theorem Suffix.red {a b c} (p : Suffix a b) (r : Red b c) :
    ∃ d, Red a d ∧ Suffix d c := by
  rcases p.cases' with rfl | k
  · exact ⟨_,r,.here⟩
  obtain ⟨_,q,l⟩ := k.red r
  exact ⟨_,q,l.suffix⟩
theorem no_proper_join {a b} (h : Proper a b) (j : Join a b) : False := by
  obtain ⟨_,r,k⟩ := j
  obtain ⟨_,s,v⟩ := h.red k
  obtain ⟨_,_,e⟩ := v.add
  cases noWordExtension s r e
theorem no_right_fixed_point (t f) (xs) : ¬ Join t (wrap xs ((sa f t))) :=
  fun p => no_proper_join ⟨_,wrap_suf _ _⟩ p
theorem Suffix.toBelow {a b} (h : Suffix a b) : Below a b :=
  ⟨_,_,.refl _,.refl _,h⟩
theorem Join.below {a b} (j : Join a b) : Below a b := by
  obtain ⟨_,r,k⟩ := j
  exact ⟨_,_,r,k,.here⟩
theorem Suffix.replace {a b w} (h : Suffix a b) (r : Red a w) :
    ∃ z, Red b z ∧ Suffix w z := by
  induction h with
  | here => exact ⟨_,r,.here⟩
  | up g _ ih =>
    obtain ⟨_,m,e⟩ := ih
    exact ⟨_,.right g m,.up _ e⟩
theorem Below.trans {a b c} (p : Below a b) (q : Below b c) : Below a c := by
  obtain ⟨_,_,i,j,s⟩ := p
  obtain ⟨_,_,k,l,t⟩ := q
  obtain ⟨_,u,v⟩ := confluent j k
  obtain ⟨_,d,r⟩ := s.red u
  obtain ⟨_,m,e⟩ := t.replace v
  exact ⟨_,_,i.trans d,l.trans m,r.trans e⟩
theorem Below.compare {a b c} (p : Below a c) (q : Below b c) : Below a b ∨ Below b a := by
  obtain ⟨_,_,i,j,s⟩ := p
  obtain ⟨_,_,k,l,t⟩ := q
  obtain ⟨_,u,v⟩ := confluent j l
  obtain ⟨_,d,r⟩ := s.red u
  obtain ⟨_,e,w⟩ := t.red v
  rcases r.compare w with h | h
  · exact .inl ⟨_,_,i.trans d,k.trans e,h⟩
  · exact .inr ⟨_,_,k.trans e,i.trans d,h⟩
theorem Below.antisymm {a b} (p : Below a b) (q : Below b a) : Join a b := by
  obtain ⟨_,_,i,j,s⟩ := p
  obtain ⟨_,_,k,l,t⟩ := q
  obtain ⟨_,u,v⟩ := confluent j k
  obtain ⟨_,d,r⟩ := s.red u
  rcases r.cases' with e | ⟨_,h⟩
  · cases e; exact ⟨_,i.trans d,k.trans v⟩
  obtain ⟨_,m,e⟩ := t.replace v
  exact (no_proper_join ⟨_,h.trans e⟩ ((i.trans d).join.symm.trans (l.trans m).join)).elim
end Starling
-- Finite
namespace Starling
namespace Finite
def Enabled (c : List Term) (z : Term) := ∃ x ∈ c, Join z x
open Classical in
noncomputable def rank (c : List Term) (z : Term) : Nat :=
  match c with
  | [] => 0
  | a :: cs => (if Below z a then 1 else 0) + rank cs z
theorem rank_le {u v} (h : Below u v) (c) : rank c v ≤ rank c u := by
  induction c with
  | nil => exact Nat.le_refl _
  | cons a c ih =>
    rw [rank,rank]
    split <;> split
    · omega
    · rename_i k l; exact (l (h.trans k)).elim
    · omega
    · omega
theorem rank_lt {u v c} (h : Below u v) (n : ¬ Join u v) (e : Enabled c u) :
    rank c v < rank c u := by
  induction c with
  | nil => simp [Enabled] at e
  | cons a c ih =>
    obtain ⟨x,m,j⟩ := e
    rw [rank,rank]
    rcases List.mem_cons.mp m with rfl | m
    · have l : ¬ Below v x := fun k => n (h.antisymm (k.trans j.symm.below))
      rw [if_neg l,if_pos j.below]
      have := rank_le h c
      omega
    · specialize ih ⟨_,m,j⟩
      by_cases k : Below v a
      · rw [if_pos k,if_pos (h.trans k)]; omega
      · rw [if_neg k]; omega
theorem larger {z v} (y) (r : Red ((sa y z)) v) : Below z v ∧ ¬ Join z v := by
  have b : Suffix z ((sa y z)) := .up _ .here
  exact ⟨b.toBelow.trans r.join.below,fun j =>
    no_proper_join ⟨y,.here⟩ (j.trans r.join.symm)⟩
def Active (c : List Term) (f z) := Enabled c z ∧ ∃ x y, f = (sa (sa s x) y)
inductive Fuse (c : List Term) : Term → Term → Term → Prop where
  | keep {a b} : ¬ Active c a b → Fuse c a b ((sa a b))
  | split {x y z p q r} : Enabled c z → Fuse c x z p → Fuse c y z q → Fuse c p q r →
      Fuse c ((sa (sa s x) y)) z r
theorem Fuse.red {c f z t} (p : Fuse c f z t) : Red ((sa f z)) t := by
  induction p with
  | keep => exact .refl _
  | split _ _ _ _ h k l => exact .cons (.base _ _ _) ((h.app k).trans l)
theorem Fuse.unique {c f z t u} (p : Fuse c f z t) (q : Fuse c f z u) : t = u := by
  induction p generalizing u with
  | keep h =>
    cases q with
    | keep => rfl
    | split e => exact (h ⟨e,_,_,rfl⟩).elim
  | split e _ _ _ ih ik il =>
    cases q with
    | keep h => exact (h ⟨e,_,_,rfl⟩).elim
    | split _ a b r => cases ih a; cases ik b; exact il r
theorem fuse_exists (c f z) : ∃ t, Fuse c f z t := by
  by_cases h : Active c f z
  · obtain ⟨e,x,y,rfl⟩ := h
    obtain ⟨p,hp⟩ := fuse_exists c x z
    obtain ⟨q,hq⟩ := fuse_exists c y z
    have d := larger _ hq.red
    have lt := rank_lt d.1 d.2 e
    obtain ⟨r,hr⟩ := fuse_exists c p q
    exact ⟨_,.split e hp hq hr⟩
  · exact ⟨_,.keep h⟩
termination_by (rank c z,size f)
decreasing_by
  all_goals first
    | exact Prod.Lex.left _ _ lt
    | apply Prod.Lex.right; subst_vars; simp only [size]; omega
noncomputable def fuse (c f z) := (fuse_exists c f z).choose
theorem Fuse.eq {c f z t} (p : Fuse c f z t) : fuse c f z = t :=
  (fuse_exists c f z).choose_spec.unique p
theorem fuse_red (c f z) : Red ((sa f z)) (fuse c f z) := (fuse_exists c f z).choose_spec.red
noncomputable def form (c : List Term) : Term → Term
  | s => s
  | (sa f z) => fuse c (form c f) (form c z)
theorem form_red (c t) : Red t (form c t) := by
  induction t with
  | S => exact .refl _
  | app _ _ ih ik => exact (ih.app ik).trans (fuse_red _ _ _)
theorem form_split {c z} (e : Enabled c z) (x y) :
    form c ((sa (sa (sa s x) y) z)) = form c ((sa (sa x z) ((sa y z)))) := by
  obtain ⟨a,m,j⟩ := e
  have h : Enabled c (form c z) := ⟨a,m,(form_red _ _).join.symm.trans j⟩
  have q : ∀ u, fuse c s u = (sa s u) :=
    fun u => Fuse.eq (.keep (by rintro ⟨_,_,_,k⟩; cases k))
  have r : ∀ u v, fuse c ((sa s u)) v = (sa (sa s u) v) :=
    fun u v => Fuse.eq (.keep (by rintro ⟨_,_,_,k⟩; cases k))
  simp only [form,q,r]
  exact Fuse.eq (.split h (fuse_exists _ _ _).choose_spec (fuse_exists _ _ _).choose_spec
    (fuse_exists _ _ _).choose_spec)
def Captures (w : List Term) (a b) :=
  ∀ c, (∀ t ∈ w, t ∈ c) → form c a = form c b
theorem captured_step {a b} (r : Step a b) : ∃ w, Captures w a b := by
  induction r with
  | base x y z =>
    exact ⟨[z],fun _ h => form_split ⟨z,h _ (by simp),.refl _⟩ _ _⟩
  | left _ _ ih =>
    obtain ⟨w,k⟩ := ih
    exact ⟨w,fun c h => by rw [form,form,k c h]⟩
  | right _ _ ih =>
    obtain ⟨w,k⟩ := ih
    exact ⟨w,fun c h => by rw [form,form,k c h]⟩
theorem captured_red {a b} (r : Red a b) : ∃ w, Captures w a b := by
  induction r with
  | refl => exact ⟨[],fun _ _ => rfl⟩
  | cons r _ ih =>
    obtain ⟨w,k⟩ := captured_step r
    obtain ⟨v,l⟩ := ih
    refine ⟨w ++ v,fun c h => ?_⟩
    exact (k c fun x m => h x (List.mem_append_left _ m)).trans
      (l c fun x m => h x (List.mem_append_right _ m))
theorem captured {a b} (j : Join a b) : ∃ w, Captures w a b := by
  obtain ⟨_,r,s⟩ := j
  obtain ⟨w,k⟩ := captured_red r
  obtain ⟨v,l⟩ := captured_red s
  refine ⟨w ++ v,fun c h => ?_⟩
  exact (k c fun x m => h x (List.mem_append_left _ m)).trans
    (l c fun x m => h x (List.mem_append_right _ m)).symm
theorem characterisation {a b} : Join a b ↔ ∃ c, form c a = form c b := by
  constructor
  · intro j
    obtain ⟨w,h⟩ := captured j
    exact ⟨w,h w fun _ m => m⟩
  · rintro ⟨c,h⟩
    have p := form_red c a
    rw [h] at p
    exact ⟨_,p,form_red c b⟩
theorem add_size (c f z) : size (form c f) + size (form c z) ≤ size (form c ((sa f z))) :=
  (fuse_red c (form c f) (form c z)).size_le
end Finite
inductive Inside (a : Term) : Term → Prop where
  | here : Inside a a
  | left {f} (z) : Inside a f → Inside a ((sa f z))
  | right {z} (f) : Inside a z → Inside a ((sa f z))
theorem Inside.form_le {a b} (h : Inside a b) (c) :
    size (Finite.form c a) ≤ size (Finite.form c b) := by
  induction h with
  | here => exact Nat.le_refl _
  | left z _ ih => exact Nat.le_trans ih (Nat.le_trans (Nat.le_add_right _ _)
      (Finite.add_size _ _ _))
  | right f _ ih => exact Nat.le_trans ih (Nat.le_trans (Nat.le_add_left _ _)
      (Finite.add_size _ _ _))
theorem no_subterm_join {a b} (h : Inside a b) (j : Join a b) : a = b := by
  obtain ⟨c,eq⟩ := Finite.characterisation.mp j
  cases h with
  | here => rfl
  | @left f z k =>
    have i := k.form_le c
    have q := Finite.add_size c f z
    have r := size_pos (Finite.form c z)
    rw [eq] at i
    omega
  | @right z f k =>
    have i := k.form_le c
    have q := Finite.add_size c f z
    have r := size_pos (Finite.form c f)
    rw [eq] at i
    omega
end Starling
-- Subterm
namespace Starling
inductive Context where
  | hole
  | left (k : Context) (b : Term)
  | right (a : Term) (k : Context)
  deriving DecidableEq, Repr
namespace Context
def fill : Context → Term → Term
  | .hole, t => t
  | .left c b, t => (sa (c.fill t) b)
  | .right a c, t => (sa a (c.fill t))
def comp : Context → Context → Context
  | .hole, c => c
  | .left k b, c => .left (k.comp c) b
  | .right a k, c => .right a (k.comp c)
theorem fill_comp (d c t) : (comp d c).fill t = d.fill (c.fill t) := by
  induction d <;> simp_all [fill,comp]
theorem comp_ne {d} (h : d ≠ hole) (c) : d.comp c ≠ hole := by
  cases d <;> simp_all [comp]
theorem inside (c t) : Inside t (fill c t) := by
  induction c with
  | hole => exact .here
  | left _ _ ih => exact .left _ ih
  | right _ _ ih => exact .right _ ih
theorem size_ge (c t) : size t ≤ size (fill c t) := by
  induction c with
  | hole => exact Nat.le_refl _
  | left _ _ ih | right _ _ ih => simp only [fill,size]; omega
theorem size_gt {c} (h : c ≠ hole) (t) : size t < size (fill c t) := by
  cases c with
  | hole => contradiction
  | left k u | right u k =>
    have := k.size_ge t
    have := size_pos u
    simp only [fill,size]
    omega
theorem join {t u} (p : Join t u) (c) : Join (fill c t) (fill c u) := by
  induction c with
  | hole => exact p
  | left _ _ ih => exact ih.app (.refl _)
  | right _ _ ih => exact (Join.refl _).app ih
theorem no_fixed_point {c} (h : c ≠ hole) (t) : ¬ Join t (fill c t) := by
  intro j
  have e := no_subterm_join (c.inside t) j
  have k := size_gt h t
  exact Nat.lt_irrefl _ (e ▸ k : size (c.fill t) < size (c.fill t))
end Context
def Sub (a b) := ∃ k : Context, k ≠ .hole ∧ Join (k.fill a) b
namespace Sub
theorem irreflexive (a) : ¬Sub a a := by
  rintro ⟨_,h,j⟩
  exact Context.no_fixed_point h a j.symm
theorem left (a b) : Sub a ((sa a b)) := ⟨.left .hole b,by simp,.refl _⟩
theorem right (a b) : Sub b ((sa a b)) := ⟨.right a .hole,by simp,.refl _⟩
theorem change {a b u v} (h : Sub a b) (p : Join a u) (q : Join b v) : Sub u v := by
  obtain ⟨k,d,j⟩ := h
  exact ⟨_,d,(Context.join p.symm k).trans (j.trans q)⟩
theorem trans {a b c} (p : Sub a b) (q : Sub b c) : Sub a c := by
  obtain ⟨k,_,u⟩ := p
  obtain ⟨l,d,v⟩ := q
  exact ⟨_,l.comp_ne d k,by rw [Context.fill_comp]; exact (Context.join u l).trans v⟩
open Classical in
noncomputable def rank (cs : List Term) (z : Term) : Nat :=
  match cs with
  | [] => 0
  | x :: xs => (if Sub x z then 1 else 0) + rank xs z
theorem rank_bound (cs t) : rank cs t ≤ cs.length := by
  induction cs with
  | nil => exact Nat.le_refl _
  | cons x xs ih => rw [rank,List.length_cons]; split <;> omega
theorem rank_mono {x y} (h : Sub x y) (cs) : rank cs x ≤ rank cs y := by
  induction cs with
  | nil => exact Nat.le_refl _
  | cons z zs ih =>
    rw [rank,rank]
    by_cases k : Sub z x
    · rw [if_pos k,if_pos (k.trans h)]; omega
    · rw [if_neg k]; omega
theorem rank_lt {x y cs} (h : Sub x y) (m : x ∈ cs) : rank cs x < rank cs y := by
  induction cs with
  | nil => simp at m
  | cons z zs ih =>
    rw [rank,rank]
    rcases List.mem_cons.mp m with rfl | m
    · rw [if_neg (irreflexive _),if_pos h]
      have := rank_mono h zs
      omega
    · specialize ih m
      by_cases k : Sub z x
      · rw [if_pos k,if_pos (k.trans h)]; omega
      · rw [if_neg k]; omega
end Sub
end Starling
-- HeadCriterion
namespace Starling
def HasHead (t : Term) := ∃ u, Eval t u
def TwoS (t : Term) := ∃ b, Eval t ((sa (sa s s) b))
def Ready (t : Term) := t = s ∨ (∃ x, t = (sa s x)) ∨
    ∃ x y, Eval t ((sa (sa s x) y)) ∧ Tower x
theorem Eval.unpush {f a b z u} (p : Eval f ((sa (sa s a) b))) (q : Eval ((sa f z)) u) :
    Eval ((sa (sa a z) ((sa b z)))) u := by
  cases q with
  | one => cases p
  | two => cases p.one_inv
  | push k r => cases p.unique k; exact r
theorem has_push {f a b} (e : Eval f ((sa (sa s a) b))) (z) :
    HasHead ((sa f z)) ↔ HasHead ((sa (sa a z) ((sa b z)))) :=
  ⟨fun ⟨_,q⟩ => ⟨_,e.unpush q⟩,fun ⟨_,q⟩ => ⟨_,.push e q⟩⟩
theorem ready_push {f a b} (e : Eval f ((sa (sa s a) b))) (z) :
    Ready ((sa f z)) ↔ Ready ((sa (sa a z) ((sa b z)))) := by
  constructor
  · rintro (h | ⟨_,h⟩ | ⟨_,_,p,r⟩)
    · contradiction
    · cases h; cases e
    · exact .inr (.inr ⟨_,_,e.unpush p,r⟩)
  · rintro (h | ⟨_,h⟩ | ⟨_,_,p,r⟩)
    · contradiction
    · cases h
    · exact .inr (.inr ⟨_,_,.push e p,r⟩)
theorem Tower.accept {a} (h : Tower a) (b c) : HasHead ((sa (sa (sa s a) b) c)) := by
  induction h generalizing b c with
  | base => exact ⟨_,.push (.two _ _) (.two _ _)⟩
  | succ _ ih => exact (has_push (.two _ _) _).mpr (ih _ _)
theorem has_wide {g z} (w : Wide z) : HasHead ((sa g z)) ↔ Ready g := by
  constructor
  · rintro ⟨_,p⟩
    cases p with
    | one => exact .inl rfl
    | two => exact .inr (.inl ⟨_,rfl⟩)
    | push p q =>
      exact .inr (.inr ⟨_,_,p,Classical.byContradiction fun h => q.no_three h w (w.up _)⟩)
  · rintro (rfl | ⟨_,rfl⟩ | ⟨_,_,e,t⟩)
    · exact ⟨_,.one _⟩
    · exact ⟨_,.two _ _⟩
    · exact (has_push e z).mpr ((has_push (.two _ _) z).mp (t.accept _ _))
theorem Tower.ready {g} (h : Tower g) (z) : Ready ((sa g z)) := by
  cases h with
  | base => exact .inr (.inl ⟨_,rfl⟩)
  | succ k => exact .inr (.inr ⟨_,_,.two _ _,k⟩)
theorem ready_wide {g z} (w : Wide z) : Ready ((sa g z)) ↔ Tower g := by
  refine ⟨?_,fun t => t.ready z⟩
  rintro (h | ⟨_,h⟩ | ⟨_,_,e,t⟩)
  · contradiction
  · cases h; exact .base
  · rcases e.has_last _ _ rfl _ _ rfl with ⟨rfl,_⟩ | ⟨_,_,k,_⟩
    · exact .succ t
    · exact (w (k t)).elim
theorem last_s {f x} (e : Eval f ((sa (sa s x) s))) : f = (sa (sa s x) s) := by
  cases e with
  | two => rfl
  | push _ q =>
    rcases q.has_last _ _ rfl _ _ rfl with ⟨_,h⟩ | ⟨_,h,_⟩ <;> cases h
theorem twoS_app {f z} : TwoS ((sa f z)) ↔ (f = Iₛ ∨ z = s ∧ TwoS f) := by
  constructor
  · rintro ⟨b,e⟩
    cases e with
    | two => exact .inl rfl
    | @push _ x y _ _ p q =>
      rcases q.has_last _ _ rfl _ _ rfl with ⟨eq,_⟩ | ⟨_,_,_,le⟩
      · cases eq; exact .inr ⟨rfl,_,p⟩
      · have := size_pos y
        have := size_pos z
        simp only [size] at le
        omega
  · rintro (rfl | ⟨rfl,_,p⟩)
    · exact ⟨_,.two _ _⟩
    · exact ⟨_,.push p (.two _ _)⟩
theorem tower_app {f z} : Tower ((sa f z)) ↔ f = s ∧ Tower z := by
  refine ⟨Tower.inv,?_⟩
  rintro ⟨rfl,h⟩
  exact .succ h
instance decTower (t : Term) : Decidable (Tower t) :=
  match t with
  | s => isTrue .base
  | (sa _a z) =>
    let _ := decTower z
    decidable_of_iff' _ tower_app
instance decTwoS (t : Term) : Decidable (TwoS t) :=
  match t with
  | s => isFalse (by rintro ⟨_,p⟩; cases p)
  | (sa a z) =>
    let _ := decTwoS a
    decidable_of_iff' _ twoS_app
def Basic (f) := Tower f ∨ TwoS f
instance decBasic (f) : Decidable (Basic f) := by unfold Basic; infer_instance
theorem ready_tower {f z} (t : Tower z) :
    Ready ((sa f z)) ↔ Basic f ∨ ∃ p, f = (sa (sa s p) s) ∧ Ready ((sa (sa p z) ((sa s z)))) := by
  constructor
  · rintro (h | ⟨_,h⟩ | ⟨_,_,e,u⟩)
    · contradiction
    · cases h; exact .inl (.inl .base)
    · cases e with
      | two => exact .inl (.inl (.succ u))
      | @push _ x y _ _ p q =>
        have r : Ready ((sa (sa x z) ((sa y z)))) := .inr (.inr ⟨_,_,q,u⟩)
        by_cases h : y = s
        · subst y; exact .inr ⟨_,last_s p,r⟩
        · have e := (ready_wide (wide_of_ne h _)).mp r
          obtain rfl := e.inv.1
          exact .inl (.inr ⟨_,p⟩)
  · rintro ((h | ⟨_,e⟩) | ⟨_,rfl,r⟩)
    · exact h.ready _
    · exact .inr (.inr ⟨_,_,.push e (.two _ _),t⟩)
    · exact (ready_push (.two _ _) _).mpr r
def readyTest : Nat → Term → Term → Bool
  | 0, f, _ => decide (Basic f)
  | n+1, (sa (sa s p) s), z => decide (Basic ((sa (sa s p) s))) || readyTest n ((sa p z)) ((sa s z))
  | _+1, f, _ => decide (Basic f)
theorem readyTest_iff {n f z} (h : Tower z)
    (room : (∀ p, f ≠ (sa (sa s p) s)) ∨ (1 ≤ n ∧ z ≠ s) ∨ 2 ≤ n) :
    readyTest n f z = true ↔ Ready ((sa f z)) := by
  rw [ready_tower h]
  induction n generalizing f z with
  | zero =>
    have k : ∀ p, f ≠ (sa (sa s p) s) := by simpa using room
    simp [readyTest,k]
  | succ n ih =>
    by_cases v : ∃ p, f = (sa (sa s p) s)
    · obtain ⟨p,rfl⟩ := v
      have r : (∀ a, (sa p z) ≠ (sa (sa s a) s)) ∨ 1 ≤ n ∧ (sa s z) ≠ s ∨ 2 ≤ n := by
        rcases room with a | ⟨_,a⟩ | a
        · exact (a p rfl).elim
        · exact .inl (by simp [a])
        · exact .inr (.inl ⟨by omega,by simp⟩)
      simp [readyTest,(ih (.succ h) r).trans (ready_tower (.succ h)).symm]
    · have l : ∀ a, f ≠ (sa (sa s a) s) := fun a k => v ⟨_,k⟩
      rw [readyTest] <;> first | exact l | simp [l]
instance decReady (t : Term) : Decidable (Ready t) :=
  match t with
  | s => isTrue (.inl rfl)
  | (sa f z) =>
    if h : Tower z then decidable_of_iff (readyTest 2 f z = true) (readyTest_iff h (by omega))
    else decidable_of_iff' _ (ready_wide h)
end Starling
-- View
namespace Starling
inductive View : Term → Type where
  | zero : View s
  | one (a) : View ((sa s a))
  | two (a b) : View ((sa (sa s a) b))
  | next {t} (u) : Head t u → View t
def view : (t : Term) → View t
  | s => .zero
  | (sa f z) =>
    match view f with
    | .zero => .one _
    | .one a => .two a _
    | .two a b => .next _ (.root a b z)
    | .next _u p => .next _ (.left z p)
theorem Head.unique {a b c} (p : Head a b) (q : Head a c) : b = c := by
  induction p generalizing c with
  | root =>
    cases q with
    | root => rfl
    | left _ k => cases k with | left _ j => cases j with | left _ m => cases m
  | left _ p ih =>
    cases q with
    | root => cases p with | left _ j => cases j with | left _ m => cases m
    | left _ k => rw [ih k]
inductive HeadPath : Term → Term → Prop where
  | refl (a) : HeadPath a a
  | cons {t u v} : Head t u → HeadPath u v → HeadPath t v
theorem HeadPath.left {t u} (p : HeadPath t u) (z) : HeadPath ((sa t z)) ((sa u z)) := by
  induction p with
  | refl => exact .refl _
  | cons k _ ih => exact .cons (.left _ k) ih
theorem HeadPath.trans {t u v} (p : HeadPath t u) (q : HeadPath u v) : HeadPath t v := by
  induction p with
  | refl => exact q
  | cons k _ ih => exact .cons k (ih q)
theorem Eval.path {t u} (p : Eval t u) : HeadPath t u := by
  induction p with
  | zero | one | two => exact .refl _
  | push _ _ ih ik => exact (ih.left _).trans (.cons (.root _ _ _) ik)
theorem HeadPath.back {t u} (p : HeadPath t u) (e : Eval u u) : Eval t u := by
  induction p with
  | refl => exact e
  | cons q _ ih => exact q.back (ih e)
theorem Eval.done {t u} (p : Eval t u) : Eval u u := by
  rcases p.form with rfl | ⟨_,rfl⟩ | ⟨_,_,rfl⟩
  · exact .zero
  · exact .one _
  · exact .two _ _
theorem Eval.no_head {t u v} (p : Eval t u) (h : Head u v) : False := by
  rcases p.form with rfl | ⟨_,rfl⟩ | ⟨_,_,rfl⟩
  · cases h
  · cases h with | left _ k => cases k
  · cases h with | left _ k => cases k with | left _ m => cases m
theorem Head.has {t u} (r : Head t u) (h : HasHead t) : HasHead u := by
  obtain ⟨_,p⟩ := h
  cases p.path with
  | refl => exact (p.no_head r).elim
  | cons k l => cases r.unique k; exact ⟨_,l.back p.done⟩
namespace HeadCompute
structure Live where
  term : Term
  ok : HasHead term
def smaller (a b : Live) := Head b.term a.term
theorem wf : WellFounded smaller := by
  constructor
  rintro ⟨t,h⟩
  have r := h
  obtain ⟨u,e⟩ := r
  have d := e.done
  have l := e.path
  clear e
  suffices ∀ v, HeadPath v u → ∀ g, Acc smaller ⟨v,g⟩ by exact this t l _
  clear l h
  intro v p
  induction p with
  | refl =>
    intro g
    exact .intro _ fun _ r => (d.no_head r).elim
  | cons k _ ih =>
    intro g
    refine .intro _ ?_
    rintro ⟨_,_⟩ q
    cases k.unique q
    exact ih d _
local instance : WellFoundedRelation Live where
  rel := smaller
  wf := wf
def run (t : Term) (h : HasHead t) : {v // Eval t v} :=
  match view t with
  | .zero => ⟨_,.zero⟩
  | .one _ => ⟨_,.one _⟩
  | .two _ _ => ⟨_,.two _ _⟩
  | .next u p =>
    let k := run u (p.has h)
    ⟨k.1,p.back k.2⟩
termination_by (⟨t,h⟩ : Live)
decreasing_by exact p
end HeadCompute
def witnessedHead (t) (h : HasHead t) : {v // Eval t v} := HeadCompute.run t h
end Starling
-- Bound
namespace Starling
def charge (a b : Term) := if b = s then size a else 0
def debt : Term → Nat
  | s => 0
  | (sa a b) => debt a + debt b + charge a b
theorem size_one {t} (h : size t = 1) : t = s := by
  cases t with
  | S => rfl
  | app a b =>
    have := size_pos a
    have := size_pos b
    rw [size] at h
    omega
theorem Step.same_leaf {a b} (r : Step a b) : a ≠ s ∧ b ≠ s := by cases r <;> simp
theorem Step.debt {a b} (r : Step a b) (h : size a = size b) :
    Starling.debt b < Starling.debt a := by
  induction r with
  | base x y z =>
    simp only [size] at h
    have hz : z = s := size_one (by omega)
    subst z
    simp [Starling.debt, charge, size]
    split <;> split <;> omega
  | left z r ih =>
    rw [size, size] at h
    have eq := Nat.add_right_cancel h
    specialize ih eq
    simp only [Starling.debt, charge, eq]
    omega
  | right f r ih =>
    rw [size, size] at h
    specialize ih (Nat.add_left_cancel h)
    simp only [Starling.debt, charge, (Step.same_leaf r).1, (Step.same_leaf r).2, ite_false]
    omega
end Starling
-- HeadDecision
namespace Starling
theorem HasHead.left {g z} (h : HasHead ((sa g z))) : HasHead g := by
  obtain ⟨_,p⟩ := h
  cases p with
  | one => exact ⟨_,.zero⟩
  | two => exact ⟨_,.one _⟩
  | push e => exact ⟨_,e⟩
theorem impossible_head {t a b c d} (e : Eval t ((sa (sa (sa a b) c) d))) : False := by
  have := e.form
  simp at this
theorem Eval.zero_eq {f} (p : Eval f s) : f = s := by
  cases f with
  | S => rfl
  | app a b =>
    by_cases h : a = s
    · subst a; cases p.one_inv
    obtain ⟨_,_,k⟩ := p.two_of_app _ _ rfl h
    cases k
theorem Eval.one_eq {f x} (p : Eval f ((sa s x))) : f = (sa s x) := by
  cases f with
  | S => cases p
  | app a b =>
    by_cases h : a = s
    · subst a; exact p.one_inv.symm
    obtain ⟨_,_,k⟩ := p.two_of_app _ _ rfl h
    cases k
def extendHead (f z) (guarded : ∀ a, f ≠ (sa (sa s a) s)) (p : Decidable (HasHead f)) :
    Decidable (HasHead ((sa f z))) :=
  match p with
  | isFalse h => isFalse (fun q => h q.left)
  | isTrue h =>
    let k := witnessedHead f h
    match eq : k.val with
    | s => isTrue (by
        have r : Eval f s := eq ▸ k.property
        rw [r.zero_eq]
        exact ⟨_,.one _⟩)
    | (sa s a) => isTrue (by
        have r : Eval f ((sa s a)) := eq ▸ k.property
        rw [r.one_eq]
        exact ⟨_,.two _ _⟩)
    | (sa (sa s a) b) =>
      let e : Eval f ((sa (sa s a) b)) := eq ▸ k.property
      let nb : b ≠ s := by intro eb; subst b; exact guarded a (last_s e)
      decidable_of_iff' _ ((has_push e z).trans (has_wide (wide_of_ne nb z)))
    | (sa (sa (sa a b) c) d) => False.elim (impossible_head
        (eq ▸ k.property : Eval f ((sa (sa (sa a b) c) d))))
def decideHead (t) : Decidable (HasHead t) :=
  match t with
  | s => isTrue ⟨_,.zero⟩
  | (sa f z) =>
    match f with
    | (sa (sa s a) s) =>
      if hz : z = s then
        let _ := decideHead ((sa (sa a z) ((sa s z))))
        decidable_of_iff' _ (has_push (.two a s) z)
      else
        let _ := extendHead ((sa a z)) ((sa s z)) (by simp [hz]) (decideHead ((sa a z)))
        decidable_of_iff' _ (has_push (.two a s) z)
    | s => extendHead s z (by simp) (isTrue ⟨_,.zero⟩)
    | (sa s u) => isTrue ⟨_,.two _ _⟩
    | (sa (sa s a) ((sa u v))) =>
      extendHead _ _ (by simp) (isTrue ⟨_,.two _ _⟩)
    | (sa (sa (sa a b) c) d) =>
      extendHead _ _ (by simp) (decideHead ((sa (sa (sa a b) c) d)))
termination_by (size t,debt t)
decreasing_by
  all_goals subst_vars
  all_goals first
    | apply Prod.Lex.left; simp only [size]; have := size_pos z; omega
    | have eq : size ((sa (sa (sa s a) s) s)) = size ((sa (sa a s) ((sa s s)))) := by simp only [size]; omega
      rw [eq]
      exact Prod.Lex.right _ (Step.debt (.base a s s) eq)
end Starling
-- Sealed
namespace Starling
def Stable (f) := ∀ x y, ¬ Eval f ((sa (sa s x) y))
theorem Stable.red {f g} (h : Stable f) (p : Red f g) : Stable g := by
  intro x y e
  obtain ⟨_,_,u⟩ := p.back_two e
  exact h _ _ u
theorem Stable.split {f z w} (h : Stable f) (p : Red ((sa f z)) w) :
    ∃ a b, w = (sa a b) ∧ Red f a ∧ Red z b := by
  suffices ∀ {t w}, Red t w → ∀ f z, t = (sa f z) → Stable f →
      ∃ a b, w = (sa a b) ∧ Red f a ∧ Red z b from this p _ _ rfl h
  clear h p
  intro t w r
  induction r with
  | refl => rintro _ _ rfl _; exact ⟨_,_,rfl,.refl _,.refl _⟩
  | cons k _ ih =>
    rintro f z eq h
    cases eq
    cases k with
    | base => exact (h _ _ (.two _ _)).elim
    | left _ u =>
      obtain ⟨_,_,e,x,y⟩ := ih _ _ rfl (h.red (.single u))
      exact ⟨_,_,e,.cons u x,y⟩
    | right _ u =>
      obtain ⟨_,_,e,x,y⟩ := ih _ _ rfl h
      exact ⟨_,_,e,x,.cons u y⟩
theorem Join.stable {a b f g} (p : Join ((sa a b)) ((sa f g))) (h : Stable a) (k : Stable f) :
    Join a f ∧ Join b g := by
  obtain ⟨_,r,t⟩ := p
  obtain ⟨_,_,rfl,q,z⟩ := h.split r
  obtain ⟨_,_,e,u,v⟩ := k.split t
  cases e
  exact ⟨⟨_,q,u⟩,⟨_,z,v⟩⟩
theorem Join.left_s {t} (p : Join s t) : t = s := by
  obtain ⟨_,h,q⟩ := p
  rw [h.from_s] at q
  cases q with
  | refl => rfl
  | cons k l =>
    have e : ∀ {f u}, Red f u → u = s → f = s := by
      intro f u r
      induction r with
      | refl => exact id
      | cons a _ ih => exact fun m => (a.same_leaf.2 (ih m)).elim
    exact (k.same_leaf.2 (e l rfl)).elim
theorem Normal.hasHead {t} (p : Normal t) : HasHead t := by
  rcases head_or_done t with ⟨_,h⟩ | e
  · exact (p _ h.step).elim
  · exact ⟨_,e⟩
theorem HasHead.back {t u} (p : Red t u) (h : HasHead u) : HasHead t := by
  obtain ⟨_,e⟩ := h
  induction p with
  | refl => exact ⟨_,e⟩
  | cons k _ ih =>
    obtain ⟨_,q⟩ := ih e
    obtain ⟨_,r,_⟩ := k.batch.back q
    exact ⟨_,r⟩
inductive Sealed (b : Term) : Term → Prop where
  | atom : Sealed b b
  | leaf : Sealed b s
  | app {f z} : Stable f → Sealed b f → Sealed b z → Sealed b ((sa f z))
theorem Sealed.or_normal {b t} (p : Sealed b t) : Inside b t ∨ Normal t := by
  induction p with
  | atom => exact .inl .here
  | leaf => exact .inr .s
  | app h _ _ i j =>
    rcases i with e | a
    · exact .inl (.left _ e)
    rcases j with e | c
    · exact .inl (.right _ e)
    right
    intro w k
    cases k with
    | base => exact h _ _ (.two _ _)
    | left _ r => exact a _ r
    | right _ r => exact c _ r
theorem Sealed.atom_eq {b t} (p : Sealed b t) (u : ¬ HasHead b) (j : Join b t) : b = t := by
  rcases p.or_normal with h | h
  · exact no_subterm_join h j
  obtain ⟨_,k,r⟩ := j
  rw [h.eq r] at k
  exact (u (HasHead.back k h.hasHead)).elim
theorem Sealed.eq {b t u} (p : Sealed b t) (q : Sealed b u)
    (n : ¬ HasHead b) (j : Join t u) : t = u := by
  induction p generalizing u with
  | atom => exact q.atom_eq n j
  | leaf => exact j.left_s.symm
  | app h f g i k =>
    cases q with
    | atom => exact ((Sealed.app h f g).atom_eq n j.symm).symm
    | leaf => exact j.symm.left_s
    | app a r s =>
      obtain ⟨x,y⟩ := j.stable h a
      rw [i r x,k s y]
def sealedDecision {a b c t u} (r : Red a t) (v : Red c u)
    (p : Sealed b t) (q : Sealed b u) (n : ¬ HasHead b) : Decidable (Join a c) :=
  if e : t = u then isTrue (by subst u; exact ⟨_,r,v⟩)
  else isFalse fun k => e (p.eq q n (r.join.symm.trans (k.trans v.join)))
end Starling
-- RayDecision
namespace Starling
def numberG : Term → Option Nat
  | (sa (sa s ((sa s s))) ((sa s s))) => some 0
  | (sa (sa s s) a) => (numberG a).map Nat.succ
  | _ => none
theorem numberG_done (i) : numberG (G i) = some i := by
  induction i with
  | zero => rfl
  | succ i ih => change (numberG (G i)).map Nat.succ = _; simp [ih]
theorem numberG_ok {t i} (h : numberG t = some i) : t = G i := by
  induction t generalizing i with
  | S => contradiction
  | app f z _ ih =>
    unfold numberG at h
    split at h
    · cases h; assumption
    · rename_i e; cases e
      obtain ⟨j,p,rfl⟩ := Option.map_eq_some_iff.mp h
      rw [ih p]; rfl
    · contradiction
def numberZ : Term → Option (Nat × Nat)
  | s => none
  | (sa x y) => do return (← numberG x, ← numberG y)
theorem numberZ_done (i j) : numberZ (Z i j) = some (i,j) := by
  simp [numberZ,numberG_done]
theorem numberZ_ok {t i j} (h : numberZ t = some (i,j)) : t = Z i j := by
  cases t with
  | S => contradiction
  | app x y =>
    cases a : numberG x <;> cases b : numberG y <;> simp [numberZ,a,b] at h
    obtain ⟨rfl,rfl⟩ := h
    rw [numberG_ok a,numberG_ok b]
inductive Advance : Term → Term → Prop where
  | step {t x y} : numberZ t = none → Eval t ((sa (sa s x) y)) → Advance y t
theorem advance_wf : WellFounded Advance := by
  constructor
  intro t
  induction settles t with
  | stop k =>
    exact .intro _ (by rintro _ ⟨_,e⟩; exact (k _ _ e).elim)
  | seed =>
    exact .intro _ (by rintro _ ⟨h,_⟩; rw [numberZ_done] at h; contradiction)
  | more e _ ih =>
    refine .intro _ ?_
    rintro _ ⟨_,p⟩
    cases e.unique p
    exact ih
inductive Inspect (t : Term) : Type where
  | stop : Stable t → Inspect t
  | seed (i j) : t = Z i j → Inspect t
  | next (x y) : Eval t ((sa (sa s x) y)) → Advance y t → Inspect t
def inspect (t) : Inspect t :=
  match h : numberZ t with
  | some (i,j) => .seed i j (numberZ_ok h)
  | none =>
    match decideHead t with
    | isFalse k => .stop fun _ _ e => k ⟨_,e⟩
    | isTrue k =>
      let q := witnessedHead t k
      match e : q.val with
      | s => .stop (by intro _ _ p; cases (q.property.unique p).symm.trans e)
      | (sa s _) => .stop (by intro _ _ p; cases (q.property.unique p).symm.trans e)
      | (sa (sa s a) b) =>
        let f : Eval t ((sa (sa s a) b)) := e ▸ q.property
        .next a b f (.step h f)
      | (sa (sa (sa _ _) _) _) => False.elim (impossible_head (e ▸ q.property : Eval t ((sa (sa (sa _ _) _) _))))
inductive Exit (t : Term) : Type where
  | stop : Stable t → Exit t
  | seed (i j) : t = Z i j → Exit t
inductive Items : Term → List Term → Term → Prop where
  | done (t) : Items t [] t
  | more {t x y l u} : Eval t ((sa (sa s x) y)) → Items y l u → Items t (x::l) u
structure Scan (t : Term) where
  items : List Term
  last : Term
  proof : Items t items last
  result : Exit last
theorem Items.path {t u l} (p : Items t l u) : RayPath t u := by
  induction p with
  | done => exact .refl _
  | more e _ ih => exact .cons e ih
theorem Items.expand {t u l} (p : Items t l u) (z) :
    Red ((sa t z)) (wrap (l.reverse.map (fun x => (sa x z))) ((sa u z))) := by
  induction p with
  | done => exact .refl _
  | more e _ ih =>
    rw [List.reverse_cons,List.map_append,wrap_append]
    exact (e.red.left _).trans (.cons (.base _ _ _) (.right _ ih))
section Computation
local instance (priority := high) : WellFoundedRelation Term where
  rel := Advance
  wf := advance_wf
def scan (t : Term) : Scan t :=
  match inspect t with
  | .stop h => ⟨[],t,.done t,.stop h⟩
  | .seed i j e => ⟨[],t,.done t,.seed i j e⟩
  | .next x y e _lt =>
    let k := scan y
    ⟨x :: k.items,k.last,.more e k.proof,k.result⟩
termination_by t
decreasing_by exact _lt
end Computation
theorem eval_join_iff {t u x y p q} (e : Eval t ((sa (sa s x) y))) (f : Eval u ((sa (sa s p) q))) :
    Join t u ↔ Join x p ∧ Join y q := by
  refine ⟨fun j => j.children e f,?_⟩
  rintro ⟨a,b⟩
  exact e.red.join.trans ((((Join.refl _).app a).app b).trans f.red.join.symm)
theorem G_join {m n} (j : Join (G m) (G n)) : m = n := by
  have hh := congrArg size (j.normal (G_normal _) (G_normal _))
  simp only [G_size] at hh
  omega
theorem Z_indices {m n i j} (h : Join (Z (m+1) n) (Z (i+1) j)) : m = i ∧ n = j := by
  have k := h.children (z_succ _ _) (z_succ _ _)
  obtain rfl := G_join k.1
  refine ⟨?_,rfl⟩
  have l := k.2
  clear h k
  induction m generalizing i with
  | zero =>
    cases i with
    | zero => rfl
    | succ i =>
      have := G_join (l.children (z_zero _) (z_succ _ _)).1
      omega
  | succ m ih =>
    cases i with
    | zero =>
      have := G_join (l.children (z_succ _ _) (z_zero _)).1
      omega
    | succ i => exact congrArg Nat.succ (ih (l.children (z_succ _ _) (z_succ _ _)).2)
def phase : Nat → Nat → Nat × Nat
  | 0, n => (n,n+1)
  | m+1,n => (m,n)
theorem Z_phase (m n) : Join (Z m n) (Z ((phase m n).1+1) (phase m n).2) := by
  cases m with
  | zero => exact (z_zero n).red.join.trans (z_succ n (n+1)).red.join.symm
  | succ => exact .refl _
theorem Z_join_iff (m n i j) : Join (Z m n) (Z i j) ↔ phase m n = phase i j := by
  constructor
  · intro h
    have d := Z_indices ((Z_phase _ _).symm.trans (h.trans (Z_phase _ _)))
    exact Prod.ext d.1 d.2
  · intro e
    have p := Z_phase m n
    rw [e] at p
    exact p.trans (Z_phase i j).symm
theorem normal_join_iff {t u} (h : Normal u) : Join t u ↔ Red t u := by
  constructor
  · rintro ⟨_,p,q⟩; rwa [h.eq q] at p
  · exact Red.join
section Computation
local instance (priority := high) : WellFoundedRelation Term where
  rel := Advance
  wf := advance_wf
end Computation
end Starling
-- Rigid
namespace Starling
def Rigid (f z : Term) := ∀ ⦃a b⦄, Join ((sa a b)) ((sa f z)) → Join a f ∧ Join b z
def Apart (f z : Term) := ∀ x y w, Join ((sa x w)) f → Join ((sa y w)) z → False
theorem Red.last_root {a b t} (r : Red ((sa a b)) t) :
    ∃ u v, t = (sa u v) ∧
      ((Red a u ∧ Red b v) ∨ ∃ x y w, Red ((sa x w)) u ∧ Red ((sa y w)) v) := by
  suffices ∀ {src t}, Red src t → ∀ a b, src = (sa a b) →
      ∃ u v, t = (sa u v) ∧
        ((Red a u ∧ Red b v) ∨ ∃ x y w, Red ((sa x w)) u ∧ Red ((sa y w)) v) from
    this r _ _ rfl
  clear r
  intro src t p
  induction p with
  | refl => rintro a b rfl; exact ⟨_,_,rfl,.inl ⟨.refl _,.refl _⟩⟩
  | cons h _ ih =>
    rintro a b e
    cases e
    cases h with
    | base =>
      obtain ⟨_,_,e,k|k⟩ := ih _ _ rfl
      · exact ⟨_,_,e,.inr ⟨_,_,_,k⟩⟩
      · exact ⟨_,_,e,.inr k⟩
    | left _ m =>
      obtain ⟨_,_,e,k|k⟩ := ih _ _ rfl
      · exact ⟨_,_,e,.inl ⟨.cons m k.1,k.2⟩⟩
      · exact ⟨_,_,e,.inr k⟩
    | right _ m =>
      obtain ⟨_,_,e,k|k⟩ := ih _ _ rfl
      · exact ⟨_,_,e,.inl ⟨k.1,.cons m k.2⟩⟩
      · exact ⟨_,_,e,.inr k⟩
theorem rigid {f z} (h : Stable f) (p : Apart f z) : Rigid f z := by
  rintro a b ⟨_,r,q⟩
  obtain ⟨_,_,rfl,i,j⟩ := h.split q
  obtain ⟨_,_,e,k⟩ := r.last_root
  cases e
  rcases k with ⟨l,m⟩ | ⟨x,y,w,l,m⟩
  · exact ⟨⟨_,l,i⟩,⟨_,m,j⟩⟩
  · exact (p x y w ⟨_,l,i⟩ ⟨_,m,j⟩).elim
theorem Rigid.apart {a b f z} (p : Rigid a b) (q : Rigid f z) (n : ¬ Join b z) :
    Apart ((sa a b)) ((sa f z)) :=
  fun _ _ _ l r => n ((p l).2.symm.trans (q r).2)
theorem Rigid.next {a b} (p : Rigid a b) : Apart b ((sa a b)) := by
  intro x y w h k
  have sub := (Sub.right x w).change (p k).2 h
  exact Sub.irreflexive _ sub
theorem stable_none {a} (h : ¬ HasHead a) : Stable a :=
  fun _ _ e => h ⟨_,e⟩
theorem none_app {a} (h : ¬ HasHead a) (b) : ¬ HasHead ((sa a b)) :=
  fun e => h e.left
theorem Rigid.factors {f z t} (p : Rigid f z) (h : Join t ((sa f z))) :
    ∃ a b, t = (sa a b) ∧ Join a f ∧ Join b z := by
  cases t with
  | S => cases h.left_s
  | app a b => exact ⟨_,_,rfl,p h⟩
def Costs (t : Term) (n : Nat) := ∀ ⦃u⦄, Join u t → n ≤ size u
theorem Costs.one (t) : Costs t 1 := fun {_} _ => size_pos _
theorem Rigid.costs {f z m n} (p : Rigid f z) (a : Costs f m) (b : Costs z n) :
    Costs ((sa f z)) (m+n) := by
  intro u j
  obtain ⟨_,_,rfl,i,k⟩ := p.factors j
  exact Nat.add_le_add (a i) (b k)
end Starling
-- Forest
namespace Starling.BT
open Starling.Ray
def Tall (u) := Tower u ∧ u ≠ s
inductive Chain : Term → Prop where
  | base {a b} : Tall a → Tall b → Chain ((sa (sa s a) b))
  | more {a b} : Tower a → Chain b → Chain ((sa (sa s a) b))
theorem Chain.wide {t} (h : Chain t) : Wide t := by
  cases h <;> exact no_tower_two
theorem Chain.low {t} (h : Chain t) : Low t := by
  induction h with
  | base _ b => exact (tower_low b.1 b.2).up _
  | more _ _ ih => exact ih.up _
theorem gChain (m) : Chain (G m) := by
  induction m with
  | zero => exact .base ⟨.succ .base,by simp[Iₛ]⟩ ⟨.succ .base,by simp[Iₛ]⟩
  | succ _ h => exact .more .base h
theorem towerNormal {a} (h : Tower a) : Normal a := by
  induction h with
  | base => exact .s
  | succ _ h => exact h.one
theorem Chain.normal {t} (h : Chain t) : Normal t := by
  induction h with
  | base p q => exact (towerNormal p.1).two (towerNormal q.1)
  | more p _ q => exact (towerNormal p).two q
inductive Form : Term → Prop where
  | dead {t} : ¬ HasHead t → Form t
  | zero : Form s
  | one {x} : Form x → Form ((sa s x))
  | two {x y} : Form x → Form y → Form ((sa (sa s x) y))
  | pair {x y} : Chain x → Chain y → Form ((sa x y))
  | extra (i j) : Form ((sa (Z i j) s))
def Tame (t) := ∃ v, Red t v ∧ Form v
theorem Form.tame {t} (p : Form t) : Tame t := ⟨_,.refl _,p⟩
theorem Tame.back {t u} (p : Tame u) (r : Red t u) : Tame t := by
  obtain ⟨_,h,q⟩ := p
  exact ⟨_,r.trans h,q⟩
theorem Tame.root {a b z} (h : Tame ((sa (sa a z) ((sa b z))))) : Tame ((sa (sa (sa s a) b) z)) :=
  h.back (.single (.base _ _ _))
theorem Tame.one {x} (p : Tame x) : Tame ((sa s x)) := by
  obtain ⟨_,r,h⟩ := p
  exact ⟨_,.right _ r,.one h⟩
theorem Tame.two {x y} (p : Tame x) (q : Tame y) : Tame ((sa (sa s x) y)) := by
  obtain ⟨_,r,h⟩ := p
  obtain ⟨_,s,k⟩ := q
  exact ⟨_,(Red.right _ r).app s,.two h k⟩
theorem towerForm {x} (p : Tower x) : Form x := by
  induction p with
  | base => exact .zero
  | succ _ ih => exact .one ih
theorem towerApp {x z} (p : Tower x) (q : Tame z) : Tame ((sa x z)) := by
  cases p with
  | base => exact q.one
  | succ t => exact (towerForm t).tame.two q
theorem wide_red {a b} (w : Wide a) (p : Red a b) : Wide b := by
  intro t
  apply w
  clear w
  induction t generalizing a with
  | base => rw [p.join.symm.left_s]; exact .base
  | succ _ ih =>
    obtain ⟨_,_,rfl,i,j⟩ := (rigid (f := s) (z := _) (by intro x y e; cases e)
      (by intro x y z k _; cases k.symm.left_s)).factors p.join
    cases i.symm.left_s
    exact .succ (ih ((normal_join_iff (towerNormal ‹Tower _›)).mp j))
def Dull (f) := ∀ ⦃v⦄, Wide v → ¬ HasHead ((sa f v))
theorem productDull {a b} (p : Wide a) (q : Wide b) : Dull ((sa a b)) :=
  fun _ w ⟨_,e⟩ => e.no_three p q w
theorem deadDull {t} (p : ¬ HasHead t) : Dull t := fun v _ => none_app p v
theorem Dull.tame {f z} (h : Dull f) (w : Wide z) : Tame ((sa f z)) := (Form.dead (h w)).tame
theorem deadBack {t u} (r : Red t u) (h : ¬ HasHead u) : ¬ HasHead t := by
  rintro ⟨v,e⟩
  rcases e.form with rfl | ⟨x,rfl⟩ | ⟨x,y,rfl⟩
  · rw [e.zero_eq] at r; exact h ⟨_, r.from_s.symm ▸ Eval.zero⟩
  · rw [e.one_eq] at r
    obtain ⟨_,rfl,_⟩ := redOne r _ rfl
    exact h ⟨_,.one _⟩
  · obtain ⟨_,_,i,_,_⟩ := r.join.head e
    exact h ⟨_,i⟩
theorem extra_dead (m n v) : ¬ HasHead ((sa (sa (Z m n) s) v)) := by
  have zh : ∃ k i j, Eval (Z m n) ((sa (sa s (G k)) (Z i j))) := by
    cases m with
    | zero => exact ⟨_,_,_,z_zero _⟩
    | succ => exact ⟨_,_,_,z_succ _ _⟩
  obtain ⟨k,i,j,e⟩ := zh
  let w := (sa (Z i j) s)
  have ww : Wide w := wide_of_ne (by simp [Z]) _
  apply deadBack (((e.red.left _).trans (.single (.base _ _ _))).left _)
  cases k with
  | zero =>
    apply none_app
    rw [has_wide ww]
    have p : Eval ((sa (G 0) s)) ((sa (sa s ((sa Iₛ s))) ((sa s ((sa Iₛ s)))))) :=
      .push (.two _ _) (.push (.two _ _) (.two _ _))
    rintro (eq | ⟨_,eq⟩ | ⟨_,_,q,h⟩)
    · contradiction
    · cases eq
    · cases p.unique q
      exact no_tower_two h
  | succ k =>
    have e' : Eval ((sa (sa (G (k+1)) s) w)) ((sa (sa s w) ((sa (sa (G k) s) w)))) :=
      .push (.push (.two _ _) (.two _ _)) (.two _ _)
    rw [has_push e' v,has_wide (wide_of_ne (by simp) _)]
    by_cases h : Tower v
    · rw [ready_tower h]
      rintro ((t|t) | ⟨p,hp,_⟩)
      · exact ww t
      · have d : ¬TwoS (Z i j) := by
          rw [twoS_app]
          rintro (r|⟨r,_⟩)
          · exact G_wide i (r.symm ▸ Tower.succ .base)
          · exact (G_wide j).ne r
        rw [show w = (sa (Z i j) s) from rfl, twoS_app] at t
        rcases t with h|⟨_,h⟩
        · exact (G_wide i).ne (STerm.app.inj h).1
        · exact d h
      · have e := (STerm.app.inj hp).1
        exact (G_wide i).ne (STerm.app.inj e).1
    · exact fun q => ww ((ready_wide h).mp q)
end Starling.BT
-- ForestWide
namespace Starling.BT
theorem shuttle {a u v} (h : Tower a) (w : Wide v)
    (t : Tame v) (q : Tame ((sa u v))) (d : Dull v) (e : Dull ((sa u v))) :
    Tame ((sa (sa (sa s a) u) v)) := by
  induction h generalizing u v with
  | base => exact (t.two q).root
  | succ _ ih =>
    exact (ih (w.up _) q (d.tame (w.up _)) e (productDull w (w.up _))).root
theorem fib {a u v} (h : Tower a) (w : Wide v) (t : Tame v) (q : Tame ((sa u v)))
    (p : Tame ((sa v ((sa u v))))) (l : Tame ((sa (sa u v) ((sa v ((sa u v))))))) :
    Tame ((sa (sa (sa s a) u) v)) := by
  cases h with
  | base => exact (t.two q).root
  | succ h =>
    apply Tame.root
    cases h with
    | base => exact (q.two p).root
    | succ h =>
      have x := w.up u
      have y := x.up v
      exact (shuttle h y p l (productDull w x) (productDull x y)).root
theorem dullApply {b v} (q : Tame v) (w : Wide v) (d : Dull v)
    (k : Tame ((sa b v))) (a) (ha : Tower a) : Tame ((sa (sa (sa s a) b) v)) := by
  have x := w.up b
  have y := x.up v
  have p := d.tame x
  apply fib ha w q k p
  by_cases t : Tower b
  · cases t with
    | base => exact q.two p
    | succ h => exact shuttle h y p (d.tame y) (productDull w x) (productDull w y)
  exact (productDull t w).tame y
theorem dullRight {g v} (f : Tame g) (q : Tame v) (w : Wide v) (d : Dull v) :
    Tame ((sa g v)) := by
  obtain ⟨_,r,f⟩ := f
  apply Tame.back _ (r.left v)
  clear r
  induction f with
  | dead e => exact (deadDull e).tame w
  | zero => exact q.one
  | one a => exact a.tame.two q
  | @two a b _ _ _ ih =>
    by_cases h : Tower a
    · exact dullApply q w d ih a h
    exact ((productDull h w).tame (w.up _)).root
  | pair a b => exact (productDull a.wide b.wide).tame w
  | extra i j => exact (Form.dead (extra_dead i j _)).tame
theorem combine {a u v} (h : Tower a) (w : Wide v) (t : Tame v)
    (q : Tame ((sa u v))) (p : Tame ((sa v ((sa u v))))) : Tame ((sa (sa (sa s a) u) v)) :=
  fib h w t q p (dullRight q p ((w.up _).up _) (productDull w (w.up _)))
theorem rightSingle {g z} (f : Tame g) (q : Tame z) (w : Wide z) : Tame ((sa g ((sa s z)))) := by
  obtain ⟨_,r,f⟩ := f
  apply Tame.back _ (r.left _)
  clear r
  have x := w.up s
  induction f with
  | dead e => exact (deadDull e).tame x
  | zero => exact q.one.one
  | one a => exact a.tame.two q.one
  | @two a b _ _ _ ih =>
    by_cases h : Tower a
    · exact combine h x q.one ih (q.two ih)
    exact ((productDull h x).tame (x.up _)).root
  | pair a b => exact (productDull a.wide b.wide).tame x
  | extra i j => exact (Form.dead (extra_dead i j _)).tame
theorem escape {g z} (f : Form g) (q : Tame z) (w : Wide z) (bad : ¬Tame ((sa g z))) :
    Chain g ∧ ∃ c, Tall c ∧ ¬Tame ((sa z ((sa c z)))) := by
  induction f with
  | dead e => exact (bad ((deadDull e).tame w)).elim
  | zero => exact (bad q.one).elim
  | one a => exact (bad (a.tame.two q)).elim
  | pair a b => exact (bad ((productDull a.wide b.wide).tame w)).elim
  | extra i j => exact (bad (Form.dead (extra_dead i j _)).tame).elim
  | @two a b _ _ _ ih =>
    have ta : Tower a := Classical.byContradiction fun h =>
      bad ((productDull h w).tame (w.up _)).root
    by_cases r : Tame ((sa b z))
    · have h : ¬Tame ((sa z ((sa b z)))) := fun p => bad (combine ta w q r p)
      have tb : Tower b := Classical.byContradiction fun x =>
        h (dullRight q r (w.up _) (productDull x w))
      have nb : b ≠ s := by rintro rfl; exact h (rightSingle q q w)
      have na : a ≠ s := by rintro rfl; exact bad (q.two r).root
      exact ⟨.base ⟨ta,na⟩ ⟨tb,nb⟩,b,⟨tb,nb⟩,h⟩
    obtain ⟨h,k⟩ := ih r
    exact ⟨.more ta h,k⟩
theorem wideApply {g z} (f : Form g) (q : Form z) (w : Wide z) : Tame ((sa g z)) := by
  apply Classical.byContradiction
  intro bad
  obtain ⟨p,c,t,k⟩ := escape f q.tame w bad
  have y := (escape q (towerApp t.1 q.tame) (w.up _) k).1
  exact bad (Form.pair p y).tame
theorem wideRight {g z} (f : Tame g) (q : Tame z) (w : Wide z) : Tame ((sa g z)) := by
  obtain ⟨_,r,a⟩ := f
  obtain ⟨_,u,b⟩ := q
  exact (wideApply a b (wide_red w u)).back (r.app u)
end Starling.BT
-- ForestTower
namespace Starling.BT
open Starling.Ray
theorem lowTwo {x} (l : Low x) (q : TwoS x) : ∃ b, x = (sa Iₛ b) ∧ Low b := by
  cases x with
  | S => obtain ⟨_,p⟩ := q; cases p
  | app f z =>
    rcases twoS_app.mp q with rfl | ⟨rfl,p⟩
    · exact ⟨_,rfl,l.tail (.two _ _)⟩
    · have h : f = s := l
      subst f
      obtain ⟨_,p⟩ := p; cases p
theorem lowCases {x u} (d : Low x) (t : Tower u) (k : Ready ((sa x u))) :
    Tower x ∨ ∃ b, x = (sa Iₛ b) ∧ Low b := by
  rcases (ready_tower t).mp k with (h|q) | ⟨a,rfl,_⟩
  · exact .inl h
  · exact .inr (lowTwo d q)
  · cases (show (sa s a) = s from d)
theorem lowWide {x u v} (d : Low x) (t : Tower u) (w : Wide v) (q : Tame v) :
    Tame ((sa (sa x u) v)) := by
  by_cases k : Ready ((sa x u))
  · rcases lowCases d t k with h | ⟨b,rfl,l⟩
    · exact wideRight (towerApp h (towerForm t).tame) q w
    have r := lowWide l t w q
    have z := wide_of_ne l.ne u
    have p := dullRight q r (w.up _) (productDull z w)
    exact (combine t w q r p).back ((Red.single (.base s b u)).left _)
  exact (Form.dead (fun p => k ((has_wide w).mp p))).tame
termination_by size x
decreasing_by subst x; simp [size]
theorem zDull (m n u) : Dull ((sa (Z m n) u)) := by
  have zh : ∃ k i j, Eval (Z m n) ((sa (sa s (G k)) (Z i j))) := by
    cases m with
    | zero => exact ⟨_,_,_,z_zero _⟩
    | succ => exact ⟨_,_,_,z_succ _ _⟩
  obtain ⟨k,i,j,e⟩ := zh
  intro v w
  apply deadBack (((e.red.left _).trans (.single (.base _ _ _))).left _)
  exact productDull (wide_of_ne (G_wide k).ne _) (wide_of_ne (by simp [Z]) _) w
theorem gQuiet (k) {u v} (t : Tall u) (w : Wide v) (d : Dull v) :
    Tame ((sa (sa (G k) u) v)) := by
  induction k with
  | zero =>
    apply Form.tame
    apply Form.dead
    rw [has_wide w]
    intro h
    rcases lowCases (gChain 0).low t.1 h with p | ⟨b,e,_⟩
    · exact G_wide 0 p
    · cases e
  | succ k ih =>
    apply Tame.back _ ((Red.single (.base s (G k) u)).left _)
    obtain ⟨t,nu⟩ := t
    cases t with
    | base => contradiction
    | @succ x t =>
      apply Tame.root
      have z := w.up ((sa (G k) ((sa s x))))
      exact shuttle t z ih (d.tame z) (productDull (wide_of_ne (G_wide _).ne _) w)
        (productDull w z)
theorem zTower (m n) {u} (t : Tower u) : Tame ((sa (Z m n) u)) := by
  by_cases h : u = s
  · subst u; exact (Form.extra m n).tame
  have zh : ∃ k i j, Eval (Z m n) ((sa (sa s (G k)) (Z i j))) := by
    cases m with
    | zero => exact ⟨_,_,_,z_zero _⟩
    | succ => exact ⟨_,_,_,z_succ _ _⟩
  obtain ⟨k,i,j,e⟩ := zh
  exact (gQuiet k ⟨t,h⟩ (wide_of_ne (by simp [Z]) _) (zDull i j _)).back
    ((e.red.left _).trans (.single (.base _ _ _)))
inductive Linked (u : Term) : Term → Prop where
  | start {z} : Low z → Tame ((sa z u)) → Linked u z
  | up {g z} : Low g → Linked u z → Linked u ((sa g z))
theorem Linked.low {u z} (l : Linked u z) : Low z := by
  induction l with
  | start d => exact d
  | up _ _ ih => exact ih.up _
theorem transfer {t a b} (e : Eval t ((sa (sa s a) b))) {u}
    (l : Linked u t) : Tame ((sa t u)) ∨ (a = s ∨ Low a) ∧ Linked u b := by
  suffices ∀ {t h}, Eval t h → Linked u t → ∀ a b, h = (sa (sa s a) b) →
      Tame ((sa t u)) ∨ (a = s ∨ Low a) ∧ Linked u b from this e l _ _ rfl
  clear l e
  intro t h r
  induction r with
  | zero | one => intro _ _ _ e; cases e
  | two x y =>
    rintro k _ _ e
    cases e
    cases k with
    | start _ q => exact .inl q
    | up d l =>
      right
      exact ⟨by cases x with
        | S => exact .inl rfl
        | app => exact .inr d, l⟩
  | @push f x y z _ p q _ ih =>
    intro k a b eq
    cases k with
    | start _ q => exact .inl q
    | up d l =>
      rcases ih (.up (l.low.up x) (.up (d.tail p) l)) a b eq with k|k
      · exact .inl (k.back (((p.red.left _).trans (.single (.base _ _ _))).left _))
      exact .inr k
theorem linkedTower {u t} (p : Tower u) (d : Linked u t) : Tame ((sa t u)) := by
  induction settles t with
  | seed m n => exact zTower _ _ p
  | @stop t k =>
    cases d with
    | start _ r => exact r
    | @up f z h l =>
      by_cases a : HasHead ((sa f z))
      · obtain ⟨_,e⟩ := a
        obtain ⟨_,_,rfl⟩ := e.two_of_app _ _ rfl h.ne
        exact (k _ _ e).elim
      exact (Form.dead (none_app a _)).tame
  | @more t a b e _ ih =>
    rcases transfer e d with k | ⟨h,l⟩
    · exact k
    have q := ih l
    have w := wide_of_ne l.low.ne u
    apply Tame.back _ ((e.red.left _).trans (.single (.base _ _ _)))
    rcases h with rfl|h
    · exact (towerForm p).tame.two q
    exact lowWide h p w q
theorem chainTower {u g} (p : Tower u) (d : Chain g) : Tame ((sa g u)) := by
  induction d with
  | base x y =>
    exact linkedTower p (.up (tower_low (.succ x.1) (by simp))
      (.start (tower_low y.1 y.2) (towerApp y.1 (towerForm p).tame)))
  | more x y ih =>
    exact linkedTower p (.up (tower_low (.succ x) (by simp)) (.start y.low ih))
theorem chainPairTower {a b u} (p : Chain a) (q : Chain b) (t : Tower u) :
    Tame ((sa (sa a b) u)) :=
  linkedTower t (.up p.low (.start q.low (chainTower t q)))
theorem pairPush {x y u} (_t : Tower u) (ny : y ≠ s)
    (p : Tame ((sa x u))) (q : Tame ((sa y u))) : Tame ((sa (sa (sa s x) y) u)) :=
  (wideRight p q (wide_of_ne ny _)).root
theorem doubleTower {f} (d : Form f) {u} (t : Tall u) :
    Tame ((sa f u)) ∧ ∀ v, Tall v → Tame ((sa (sa f u) v)) := by
  suffices ∀ u, Tall u → Tame ((sa f u)) ∧ ∀ v, Tall v → Tame ((sa (sa f u) v))
    from this _ t
  clear t u
  induction d with
  | dead h =>
    exact fun _ _ => ⟨(Form.dead (none_app h _)).tame,
      fun _ _ => (Form.dead (none_app (none_app h _) _)).tame⟩
  | zero =>
    exact fun _ u => ⟨(towerForm u.1).tame.one,
      fun _ v => (towerForm u.1).tame.two (towerForm v.1).tame⟩
  | one x ih =>
    intro u t
    exact ⟨x.tame.two (towerForm t.1).tame,
      fun _ v => pairPush v.1 t.2 (ih _ v).1 (towerApp t.1 (towerForm v.1).tame)⟩
  | @two x y _ _ ih ik =>
    intro u t
    constructor
    · by_cases h : y = s
      · subst y
        exact ((ih u t).2 _ ⟨.succ t.1,by simp⟩).root
      exact pairPush t.1 h (ih _ t).1 (ik _ t).1
    intro v r
    have low := tower_low t.1 t.2
    exact (linkedTower r.1 (.up (low.up x) (.start (low.up y) ((ik u t).2 v r)))).back
      ((Red.single (.base x y u)).left v)
  | @pair x y p q =>
    intro u t
    refine ⟨chainPairTower p q t.1,fun v r => ?_⟩
    exact linkedTower r.1 (.up (q.low.up x)
      (.start (tower_low t.1 t.2) (towerApp t.1 (towerForm r.1).tame)))
  | extra i j =>
    exact fun _ _ => ⟨(Form.dead (extra_dead i j _)).tame,
      fun _ _ => (Form.dead (none_app (extra_dead i j _) _)).tame⟩
theorem tallRight {f u} (h : Tame f) (p : Tall u) : Tame ((sa f u)) := by
  obtain ⟨_,r,q⟩ := h
  exact (doubleTower q p).1.back (r.left u)
theorem baseRight {f} (p : Form f) : Tame ((sa f s)) := by
  induction p with
  | dead h => exact (Form.dead (none_app h _)).tame
  | zero => exact Form.zero.tame.one
  | one x => exact x.tame.two Form.zero.tame
  | @two x y _ _ a b =>
    by_cases h : y = s
    · subst y
      exact (tallRight a ⟨.succ .base,by simp⟩).root
    exact pairPush .base h a b
  | pair h k => exact chainPairTower h k .base
  | extra i j => exact (Form.dead (extra_dead i j _)).tame
theorem forest (t) : Tame t := by
  induction t with
  | S => exact Form.zero.tame
  | app f z a b =>
    by_cases h : Tower z
    · by_cases k : z = s
      · subst z
        obtain ⟨_,r,p⟩ := a
        exact (baseRight p).back (r.left _)
      exact tallRight a ⟨h,k⟩
    exact wideRight a b h
end Starling.BT
-- Twin
namespace Starling
inductive Twin : Term → Term → Prop where
  | dead {p q} : (¬ HasHead p) → (¬ HasHead q) → Twin p q
  | leaf : Twin s s
  | app {a b c d} : Twin a b → Twin c d → Twin ((sa a c)) ((sa b d))
theorem nohead_wide {p} (h : ¬ HasHead p) : Wide p := by
  intro t
  cases t with
  | base => exact h ⟨_,.zero⟩
  | succ => exact h ⟨_,.one _⟩
theorem Eval.burst {f x y} (e : Eval f ((sa (sa s x) y))) (z) :
    Red ((sa f z)) ((sa (sa x z) ((sa y z)))) :=
  (e.red.left _).trans (.single (.base _ _ _))
theorem Join.after {a b u v} (h : Join a b) (p : Red a u) (q : Red b v) : Join u v :=
  p.join.symm.trans (h.trans q.join)
namespace Twin
theorem refl (a) : Twin a a := by
  induction a with
  | S => exact .leaf
  | app _ _ h k => exact .app h k
theorem symm {a b} (r : Twin a b) : Twin b a := by
  induction r with
  | dead h k => exact .dead k h
  | leaf => exact .leaf
  | app _ _ h k => exact .app h k
theorem s_eq {b} (r : Twin s b) : b = s := by
  cases r with
  | dead h => exact (h ⟨_,.zero⟩).elim
  | leaf => rfl
theorem one {x b} (r : Twin ((sa s x)) b) : ∃ y, b = (sa s y) ∧ Twin x y := by
  cases r with
  | dead h => exact (h ⟨_,.one _⟩).elim
  | app h k => rw [h.s_eq]; exact ⟨_,rfl,k⟩
theorem two {x y b} (r : Twin ((sa (sa s x) y)) b) :
    ∃ v w, b = (sa (sa s v) w) ∧ Twin x v ∧ Twin y w := by
  cases r with
  | dead h => exact (h ⟨_,.two _ _⟩).elim
  | app h k =>
    obtain ⟨_,rfl,l⟩ := h.one
    exact ⟨_,_,rfl,l,k⟩
theorem tower {x y} (r : Twin x y) (t : Tower x) : y = x := by
  induction t generalizing y with
  | base => exact r.s_eq
  | succ _ ih => obtain ⟨_,rfl,h⟩ := r.one; rw [ih h]
theorem wide {x y} (r : Twin x y) (t : Wide x) : Wide y :=
  fun k => t ((r.symm.tower k).symm ▸ k)
theorem eval {a b c} (r : Twin a b) (e : Eval a c) :
    ∃ d, Eval b d ∧ Twin c d := by
  induction e generalizing b with
  | zero => rw [r.s_eq]; exact ⟨_,.zero,.leaf⟩
  | one => obtain ⟨_,rfl,_⟩ := r.one; exact ⟨_,.one _,r⟩
  | two => obtain ⟨_,_,rfl,_⟩ := r.two; exact ⟨_,.two _ _,r⟩
  | push h k ih ik =>
    cases r with
    | dead n => exact (n ⟨_,.push h k⟩).elim
    | app f z =>
      obtain ⟨_,p,q⟩ := ih f
      obtain ⟨_,_,rfl,x,y⟩ := q.two
      obtain ⟨_,j,l⟩ := ik ((x.app z).app (y.app z))
      exact ⟨_,.push p j,l⟩
theorem head {a b x y} (r : Twin a b) (e : Eval a ((sa (sa s x) y))) :
    ∃ u v, Eval b ((sa (sa s u) v)) ∧ Twin x u ∧ Twin y v := by
  obtain ⟨_,p,q⟩ := r.eval e
  obtain ⟨_,_,rfl,h⟩ := q.two
  exact ⟨_,_,p,h⟩
theorem none {a b} (r : Twin a b) (n : ¬ HasHead a) : ¬ HasHead b := by
  rintro ⟨_,p⟩
  obtain ⟨_,e,_⟩ := r.symm.eval p
  exact n ⟨_,e⟩
theorem step {a b t} (r : Twin a b) (e : Step a t) :
    ∃ u, Red b u ∧ Twin t u := by
  induction e generalizing b with
  | base =>
    cases r with
    | dead h k => exact ⟨_,.refl _,.dead (fun p => h (p.back (.single (.base _ _ _)))) k⟩
    | app f z =>
      obtain ⟨_,_,rfl,x,y⟩ := f.two
      exact ⟨_,.single (.base _ _ _),(x.app z).app (y.app z)⟩
  | left _ h ih =>
    cases r with
    | dead n k => exact ⟨_,.refl _,.dead (fun p => n (p.back (.single (.left _ h)))) k⟩
    | app f z =>
      obtain ⟨_,p,q⟩ := ih f
      exact ⟨_,p.left _,q.app z⟩
  | right _ h ih =>
    cases r with
    | dead n k => exact ⟨_,.refl _,.dead (fun p => n (p.back (.single (.right _ h)))) k⟩
    | app f z =>
      obtain ⟨_,p,q⟩ := ih z
      exact ⟨_,.right _ p,f.app q⟩
theorem red {a b t} (r : Twin a b) (e : Red a t) :
    ∃ u, Red b u ∧ Twin t u := by
  induction e generalizing b with
  | refl => exact ⟨_,.refl _,r⟩
  | cons h _ ih =>
    obtain ⟨_,p,q⟩ := r.step h
    obtain ⟨_,j,k⟩ := ih q
    exact ⟨_,p.trans j,k⟩
end Twin
end Starling
-- Signal
namespace Starling.Cancel
open BT
def Loss (g) := ∃ g' r r', Twin g g' ∧ (¬HasHead r) ∧ (¬HasHead r') ∧
  ¬Join r r' ∧ Join ((sa g r)) ((sa g' r'))
theorem Loss.head {g} (l : Loss g) : ∃ a b, Eval g ((sa (sa s a) b)) := by
  obtain ⟨_,_,_,t,_,_,n,j⟩ := l
  apply Classical.byContradiction
  intro b
  exact n (j.stable (fun _ _ h => b ⟨_,_,h⟩) (by
    intro x y e
    obtain ⟨_,_,p,_⟩ := t.symm.head e
    exact b ⟨_,_,p⟩)).2
theorem Loss.alive {g} (l : Loss g) : HasHead g := by
  obtain ⟨_,_,e⟩ := l.head
  exact ⟨_,e⟩
theorem Loss.red {g u} (l : Loss g) (e : Red g u) : Loss u := by
  obtain ⟨_,_,_,t,h,k,n,j⟩ := l
  obtain ⟨_,v,p⟩ := t.red e
  exact ⟨_,_,_,p,h,k,n,j.after (e.left _) (v.left _)⟩
theorem Loss.two {g x y} (l : Loss g) (e : Eval g ((sa (sa s x) y))) : Loss ((sa (sa s x) y)) :=
  l.red e.red
theorem Loss.dull {x y} (l : Loss ((sa (sa s x) y))) (d : Dull x) : Loss x ∧ Loss y := by
  obtain ⟨_,_,_,t,h,k,n,j⟩ := l
  obtain ⟨_,_,rfl,u,v⟩ := t.two
  have a := d (nohead_wide h)
  have b := (u.app (.dead h k)).none a
  obtain ⟨p,q⟩ := (j.after (.single (.base _ _ _)) (.single (.base _ _ _))).stable
    (stable_none a) (stable_none b)
  exact ⟨⟨_,_,_,u,h,k,n,p⟩,⟨_,_,_,v,h,k,n,q⟩⟩
theorem Loss.notDead {x y} (l : Loss ((sa (sa s x) y))) (d : ¬ HasHead x) : False :=
  d (l.dull (deadDull d)).1.alive
theorem Loss.zero {y} (l : Loss ((sa (sa s s) y))) : False := by
  obtain ⟨_,_,_,t,_,_,n,j⟩ := l
  obtain ⟨_,_,rfl,u,_⟩ := t.two
  cases u.s_eq
  exact n ((j.after (.single (.base _ _ _)) (.single (.base _ _ _))).children
    (.two _ _) (.two _ _)).1
theorem Loss.one {a y} (l : Loss ((sa (sa s ((sa s a))) y))) :
    ∃ r, (¬HasHead r) ∧ Loss ((sa a ((sa y r)))) := by
  obtain ⟨_,r,r',t,h,k,n,j⟩ := l
  obtain ⟨_,_,rfl,u,v⟩ := t.two
  obtain ⟨_,rfl,w⟩ := u.one
  have u' := j.after (.single (.base _ _ _)) (.single (.base _ _ _))
  have p := u'.after (.single (.base _ _ _)) (.single (.base _ _ _))
  exact ⟨_,h,_,_,_,w.app (v.app (.dead h k)),none_app h _,none_app k _,
    fun j => n (j.stable (stable_none h) (stable_none k)).1,p⟩
structure ApartDead (a b : Term) : Prop where
  l : ¬ HasHead a
  r : ¬ HasHead b
  ne : ¬ Join a b
theorem ApartDead.app {a b} (d : ApartDead a b) (x y) :
    ApartDead ((sa a x)) ((sa b y)) :=
  ⟨none_app d.l _,none_app d.r _,fun j =>
    d.ne (j.stable (stable_none d.l) (stable_none d.r)).1⟩
theorem separate {x x' y y' z z'} (u : Twin x x') (v : Twin z z')
    (d : Dull x) (w : Wide z) (n : ApartDead y y')
    (j : Join ((sa (sa (sa s x) y) z)) ((sa (sa (sa s x') y') z'))) : False := by
  have h := d w
  have k := (u.app v).none h
  exact (n.app _ _).ne ((j.after (.single (.base _ _ _)) (.single (.base _ _ _))).stable
    (stable_none h) (stable_none k)).2
theorem late {a x x' y y' z z'} (p : Tower a) (u : Twin y y') (v : Twin z z')
    (wy : Wide y) (w : Wide z) (n : ApartDead x x')
    (j : Join ((sa (sa (sa (sa s a) y) x) z)) ((sa (sa (sa (sa s a) y') x') z'))) : False := by
  cases p with
  | base =>
    have r := j.after ((Red.single (.base _ _ _)).left _) ((Red.single (.base _ _ _)).left _)
    exact ((n.app _ _).app _ _).ne (r.after (.single (.base _ _ _)) (.single (.base _ _ _)))
  | succ p =>
    have r := j.after ((Red.single (.base _ _ _)).left _) ((Red.single (.base _ _ _)).left _)
    have tt := Twin.dead n.l n.r
    cases p with
    | base =>
      have k := r.after ((Red.single (.base _ _ _)).left _) ((Red.single (.base _ _ _)).left _)
      exact separate (u.app tt) v (productDull wy (nohead_wide n.l)) w (n.app _ _) k
    | succ p =>
      have k := r.after ((Red.single (.base _ _ _)).left _) ((Red.single (.base _ _ _)).left _)
      have wa := (nohead_wide n.l).up y
      exact late p (u.app tt) v wa w (n.app _ _) k
termination_by size a
decreasing_by simp_all only [size]; omega
theorem Loss.towerCase {x a b y} (l : Loss ((sa (sa s x) y)))
    (e : Eval x ((sa (sa s a) b))) (p : Tower a) :
    a = Iₛ ∧ ∃ r, (¬ HasHead r) ∧ Loss ((sa (sa b r) ((sa y r)))) := by
  obtain ⟨_,r,r',t,h,k,n,j⟩ := l
  obtain ⟨_,_,rfl,u,v⟩ := t.two
  obtain ⟨_,_,q,aa,bb⟩ := u.head e
  cases aa.tower p
  let d : ApartDead r r' := ⟨h,k,n⟩
  have rr := Twin.dead h k
  have ht := bb.app rr
  have z := v.app rr
  have w := nohead_wide h
  have c := (j.after (.single (.base _ _ _)) (.single (.base _ _ _))).after
    ((e.red).left _ |>.left _) ((q.red).left _ |>.left _)
  have m := c.after ((Red.single (.base _ _ _)).left _) ((Red.single (.base _ _ _)).left _)
  cases p with
  | base =>
    exact (((d.app _ _).app _ _).ne (m.after (.single (.base _ _ _)) (.single (.base _ _ _)))).elim
  | succ p =>
    cases p with
    | base =>
      have j' := m.after ((Red.single (.base _ _ _)).left _) ((Red.single (.base _ _ _)).left _)
      have j'' := j'.after (.single (.base _ _ _)) (.single (.base _ _ _))
      exact ⟨rfl,r,h,_,_,_,ht.app z,none_app (none_app h _) _,
        none_app (none_app k _) _,fun l => ((d.app _ _).app _ _).ne l,j''⟩
    | succ p =>
      have j' := m.after ((Red.single (.base _ _ _)).left _) ((Red.single (.base _ _ _)).left _)
      exact (late p ht z (w.up b) (w.up _) (d.app _ _) j').elim
end Starling.Cancel
-- Opaque
namespace Starling.Cancel
open BT
theorem Loss.push {t a b z} (l : Loss ((sa t z))) (e : Eval t ((sa (sa s a) b))) :
    Loss ((sa (sa a z) ((sa b z)))) := l.red (e.burst _)
theorem Loss.root {a b z} (l : Loss ((sa (sa (sa s a) b) z))) :
    Loss ((sa (sa a z) ((sa b z)))) := l.push (.two _ _)
theorem Loss.late {a x y} (l : Loss ((sa (sa (sa s a) y) x))) (p : Tower a)
    (w : Wide y) (d : ¬ HasHead x) : False := by
  cases p with
  | base => exact l.root.notDead d
  | succ p =>
    have v := nohead_wide d
    cases p with
    | base => exact none_app d _ (l.root.root.dull (productDull w v)).2.alive
    | succ p => exact l.root.root.late p (v.up _) (none_app d _)
termination_by size a
decreasing_by simp_all only [size]; omega
theorem Loss.anchor {f u v} (l : Loss ((sa (sa s ((sa f u))) v)))
    (p : ¬ HasHead u) (k : ¬ HasHead v) : False := by
  by_cases w : Wide f
  · exact k (l.dull (productDull w (nohead_wide p))).2.alive
  have t := Classical.byContradiction w
  change Tower f at t
  cases t with
  | base =>
    obtain ⟨_,_,a⟩ := l.one
    exact none_app p _ a.alive
  | succ t =>
    obtain ⟨_,_,_,a⟩ := l.towerCase (.two _ _) t
    exact none_app (none_app p _) _ a.alive
theorem Loss.sandwich {f y r} (l : Loss ((sa (sa f r) ((sa y r))))) (h : ¬ HasHead r) : False := by
  have w := nohead_wide h
  by_cases p : Wide f
  · exact productDull p w (w.up _) l.alive
  have t : Tower f := Classical.byContradiction p
  cases t with
  | base => exact l.notDead h
  | succ t =>
    cases t with
    | base => exact l.root.anchor h (none_app h _)
    | succ t => exact l.root.late t (w.up _) (none_app h _)
theorem Loss.escape {x y} (l : Loss ((sa (sa s x) y))) :
    (¬Ready x) ∧ Loss x ∧ Loss y ∨
    ∃ a r, x = (sa s a) ∧ (¬HasHead r) ∧ Loss ((sa a ((sa y r)))) := by
  by_cases a : Ready x
  · rcases a with rfl | ⟨_,rfl⟩ | ⟨_,_,e,t⟩
    · exact l.zero.elim
    · obtain ⟨_,h,k⟩ := l.one
      exact .inr ⟨_,_,rfl,h,k⟩
    · obtain ⟨_,_,h,k⟩ := l.towerCase e t
      exact (k.sandwich h).elim
  exact .inl ⟨a,l.dull (fun _ w h => a ((has_wide w).mp h))⟩
theorem Loss.top {f z} (l : Loss ((sa f z))) (w : Wide z) :
    (∃ x, f = (sa s x)) ∨ ∃ a b, Tower a ∧ Loss ((sa (sa (sa s a) b) z)) := by
  rcases (has_wide w).mp l.alive with rfl | h | ⟨_,_,e,t⟩
  · obtain ⟨_,_,p⟩ := l.head
    cases p.one_inv
  · exact .inl h
  exact .inr ⟨_,_,t,l.red (e.red.left _)⟩
theorem Loss.second {b z} (l : Loss ((sa (sa s ((sa b z))) ((sa z ((sa b z))))))) :
    Loss ((sa z ((sa b z)))) ∨ ∃ r, (¬HasHead r) ∧ Loss ((sa z ((sa (sa z ((sa b z))) r)))) := by
  rcases l.escape with ⟨_,_,k⟩ | ⟨_,_,e,n,k⟩
  · exact .inl k
  · cases e; exact .inr ⟨_,n,k⟩
theorem Loss.dead {f r} (l : Loss ((sa f r))) (p : ¬ HasHead r) : False := by
  have w := nohead_wide p
  rcases l.top w with ⟨x,rfl⟩ | ⟨a,b,t,h⟩
  · rcases l.escape with ⟨_,_,h⟩ | ⟨_,_,rfl,_,h⟩
    · exact p h.alive
    · exact h.dead (none_app p _)
  cases t with
  | base => exact h.root.notDead p
  | succ t =>
    cases t with
    | base =>
      rcases h.root.root.second with k | ⟨_,_,k⟩ <;> exact none_app p _ k.alive
    | succ t => exact h.root.root.late t (w.up _) (none_app p _)
termination_by size f
decreasing_by simp_all only [size]; omega
theorem Loss.cold {f z} (l : Loss ((sa f z))) (w : Wide z) (d : Dull z) : Loss z := by
  rcases l.top w with ⟨x,rfl⟩ | ⟨a,b,t,h⟩
  · rcases l.escape with ⟨_,_,h⟩ | ⟨_,r,rfl,n,h⟩
    · exact h
    · exact (h.dead (d (nohead_wide n))).elim
  cases t with
  | base => exact (h.root.dull d).1
  | succ t =>
    have e := d (w.up b)
    cases t with
    | base =>
      rcases h.root.root.second with k | ⟨_,_,k⟩
      · exact (e k.alive).elim
      · exact (k.dead (none_app e _)).elim
    | succ t => exact (h.root.root.late t (w.up _) e).elim
theorem Loss.high {t u v} (l : Loss ((sa (sa (sa s t) u) v))) (h : Tower t)
    (p : Wide u) (w : Wide v) (d : Dull v) : Loss v := by
  cases h with
  | base => exact (l.root.dull d).1
  | succ h =>
    cases h with
    | base => exact (d (w.up _) (l.root.root.dull (productDull p w)).2.alive).elim
    | succ h => exact (l.root.root.late h (w.up _) (d (w.up _))).elim
theorem Loss.mirror {z r b} (l : Loss ((sa (sa z r) ((sa b ((sa z r)))))))
    (d : ¬ HasHead r) : False := by
  have w := (nohead_wide d).up z
  by_cases k : Wide z
  · exact productDull k (nohead_wide d) (w.up _) l.alive
  have t : Tower z := Classical.byContradiction k
  cases t with
  | base => exact l.notDead d
  | succ t =>
    cases t with
    | succ t => exact l.root.late t (w.up _) (none_app d _)
    | base =>
      rcases l.root.escape with ⟨_,_,p⟩ | ⟨_,_,eq,_,p⟩
      · exact none_app d _ p.alive
      · cases eq; exact p.dead (none_app (none_app d _) _)
theorem Loss.nested {f z r} (l : Loss ((sa f ((sa z r))))) (d : ¬ HasHead r) : False := by
  have w := nohead_wide d
  have v := w.up z
  by_cases k : Wide z
  · exact (l.cold v (productDull k w)).dead d
  have t : Tower z := Classical.byContradiction k
  rcases l.top v with ⟨x,rfl⟩ | ⟨a,b,p,h⟩
  · rcases l.escape with ⟨_,_,h⟩ | ⟨_,_,rfl,n,h⟩
    · exact h.dead d
    · exact (h.cold (nohead_wide n |>.up _) (productDull v (nohead_wide n))).dead n
  cases p with
  | base =>
    rcases h.root.escape with ⟨e,_⟩ | ⟨_,_,eq,_,e⟩
    · exact e (t.ready _)
    · cases eq; exact none_app d _ e.alive
  | succ p =>
    cases p with
    | base =>
      rcases h.root.root.second with m | ⟨_,n,m⟩
      · exact m.mirror d
      · exact m.dead ((productDull v (v.up b)) (nohead_wide n))
    | succ p =>
      exact (h.root.root.high p (v.up _) ((v.up _).up _) (productDull v (v.up _))).mirror d
theorem no_loss (g) : ¬ Loss g := by
  induction settles g with
  | stop k =>
    intro h
    obtain ⟨_,_,e⟩ := h.head
    exact k _ _ e
  | seed m n =>
    intro h
    have kill : ∀ {i b}, Loss ((sa (sa s (G i)) b)) → False := by
      intro i _ l
      rcases l.escape with ⟨h,_⟩ | ⟨_,_,e,_⟩
      · apply h
        cases i with
        | zero => exact .inr (.inr ⟨_,_,.two _ _,.succ .base⟩)
        | succ => exact .inr (.inr ⟨_,_,.two _ _,.base⟩)
      · cases i <;> cases e
    cases m with
    | zero => exact kill (h.two (z_zero _))
    | succ => exact kill (h.two (z_succ _ _))
  | more e _ ih =>
    intro h
    rcases (h.two e).escape with ⟨_,_,k⟩ | ⟨_,_,_,n,k⟩
    · exact ih k
    · exact k.nested n
theorem opaque_last {f g x y} (r : Twin f g) (p : ¬HasHead x) (q : ¬HasHead y)
    (h : Join ((sa f x)) ((sa g y))) : Join x y :=
  Classical.byContradiction fun k => no_loss f ⟨_,_,_,r,p,q,k,h⟩
end Starling.Cancel
-- Retain
namespace Starling.Cancel
open BT
inductive Collision : Nat → Term → Term → Prop where
  | here {a b} : Join a b → Collision 0 a b
  | more {a b x y n} : Twin x y → Collision n ((sa a x)) ((sa b y)) → Collision (n+1) a b
theorem Collision.after {n a b u v} (h : Collision n a b) (p : Red a u) (q : Red b v) :
    Collision n u v := by
  induction h generalizing u v with
  | here h => exact .here (h.after p q)
  | more t _ ih => exact .more t (ih (p.left _) (q.left _))
theorem Collision.dead {n a b} (h : Collision n a b) (p : ¬ HasHead a) (q : ¬ HasHead b) :
    Join a b := by
  induction h with
  | here h => exact h
  | more _ _ ih =>
    exact ((ih (none_app p _) (none_app q _)).stable (stable_none p) (stable_none q)).1
structure Persistent (z w : Term) : Prop where
  twin : Twin z w
  wide : Wide z
  distinct : ∀ {n}, ¬Collision n z w
namespace Persistent
variable {z w : Term}
theorem dead (p : ¬ HasHead z) (q : ¬ HasHead w) (j : ¬Join z w) : Persistent z w :=
  ⟨.dead p q, nohead_wide p, fun h => j (h.dead p q)⟩
theorem ne (p : Persistent z w) : ¬Join z w := fun j => p.distinct (.here j)
theorem app {a b} (p : Persistent z w) (k : Twin a b) :
    Persistent ((sa z a)) ((sa w b)) :=
  ⟨p.twin.app k,wide_of_ne p.wide.ne _,fun h => p.distinct (.more k h)⟩
theorem carry {a b} (p : Persistent z w) (k : Twin a b)
    (d : ¬HasHead z) (h : Join ((sa a z)) ((sa b w))) : False :=
  p.ne (opaque_last k d (p.twin.none d) h)
theorem late {z w a y y' v v'} (p : Persistent z w) (k : Twin y y') (g : Twin v v')
    (t : Tower a) (uv : Wide v)
    (h : Join ((sa (sa (sa (sa s a) y) z) v)) ((sa (sa (sa (sa s a) y') w) v'))) : False := by
  have j := h.after ((Red.single (.base _ _ _)).left _) ((Red.single (.base _ _ _)).left _)
  have f := k.app p.twin
  cases t with
  | base => exact ((p.app g).app (f.app g)).ne (j.after (.single (.base _ _ _)) (.single (.base _ _ _)))
  | succ t =>
    have i := j.after ((Red.single (.base _ _ _)).left _) ((Red.single (.base _ _ _)).left _)
    have m := p.app f
    cases t with
    | base =>
      exact (m.app g).carry (f.app g) (productDull p.wide (p.wide.up _) uv)
        (i.after (.single (.base _ _ _)) (.single (.base _ _ _)))
    | succ t => exact m.late f g t uv i
termination_by size a
decreasing_by simp_all only [size]; omega
theorem rotate {a b} (p : Persistent z w) (k : Twin a b)
    (j : Join ((sa a z)) ((sa b w))) :
    ∃ c d i l, Twin c d ∧ Twin i l ∧
      Join ((sa (sa c ((sa i z))) ((sa z ((sa i z)))))) ((sa (sa d ((sa l w))) ((sa w ((sa l w)))))) := by
  have step : ∀ {u u' x y}, Twin u u' → Join ((sa u z)) ((sa u' w)) →
      Eval u ((sa (sa s x) y)) → Ready x →
      ∃ c d i l, Twin c d ∧ Twin i l ∧
        Join ((sa (sa c ((sa i z))) ((sa z ((sa i z)))))) ((sa (sa d ((sa l w))) ((sa w ((sa l w)))))) := by
    intro u u' x y r h e t
    obtain ⟨_,_,e',x',y'⟩ := r.head e
    have q := h.after (e.burst _) (e'.burst _)
    rcases t with rfl | ⟨_,rfl⟩ | ⟨_,_,v,wt⟩
    · cases x'.s_eq; exact (p.ne (q.children (.two _ _) (.two _ _)).1).elim
    · obtain ⟨_,rfl,a⟩ := x'.one
      exact ⟨_,_,_,_,a,y',q.after (.single (.base _ _ _)) (.single (.base _ _ _))⟩
    · obtain ⟨_,_,v',l,m⟩ := x'.head v
      cases l.tower wt
      exact (p.late m (y'.app p.twin) wt (p.wide.up _)
        (q.after ((v.red.left _).left _) ((v'.red.left _).left _))).elim
  induction settles a generalizing b with
  | stop k0 =>
    exact (p.ne (j.stable k0 (by
      intro _ _ e
      obtain ⟨_,_,q,_⟩ := k.symm.head e
      exact k0 _ _ q)).2).elim
  | seed m n =>
    have h : ∀ i, Ready (G i) := by
      intro i
      cases i with
      | zero => exact .inr (.inr ⟨_,_,.two _ _,.succ .base⟩)
      | succ => exact .inr (.inr ⟨_,_,.two _ _,.base⟩)
    cases m with
    | zero => exact step k j (z_zero _) (h _)
    | succ => exact step k j (z_succ _ _) (h _)
  | @more t x y e _ ih =>
    by_cases v : Ready x
    · exact step k j e v
    obtain ⟨_,_,e',x',y'⟩ := k.head e
    have h : ¬ HasHead ((sa x z)) := fun j => v ((has_wide p.wide).mp j)
    have m := j.after (e.burst _) (e'.burst _)
    exact ih y' (m.stable (stable_none h) (stable_none ((x'.app p.twin).none h))).2
theorem cold {a b} (p : Persistent z w) (k : Twin a b)
    (d : Dull z) (h : Join ((sa a z)) ((sa b w))) : False := by
  obtain ⟨_,_,_,_,x,y,j⟩ := p.rotate k h
  exact (p.app (y.app p.twin)).carry (x.app (y.app p.twin)) (d (p.wide.up _)) j
theorem retain {a b} (p : Persistent z w) (k : Twin a b)
    (h : Join ((sa a z)) ((sa b w))) : False := by
  obtain ⟨_,_,_,_,x,y,j⟩ := p.rotate k h
  exact (p.app (y.app p.twin)).cold (x.app (y.app p.twin)) (productDull p.wide (p.wide.up _)) j
end Persistent
end Starling.Cancel
-- Cancel
namespace Starling.Cancel
theorem Persistent.liftTower {a z w y y' v v' n} (p : Persistent z w) (t : Tower a)
    (k : Twin y y') (g : Twin v v')
    (ih : ∀ {f f' x x'}, Persistent x x' → Twin f f' → ¬Collision n ((sa f x)) ((sa f' x')))
    (h : Collision n ((sa (sa (sa (sa s a) y) z) v)) ((sa (sa (sa (sa s a) y') w) v'))) : False := by
  have j := h.after ((Red.single (.base _ _ _)).left _) ((Red.single (.base _ _ _)).left _)
  have f := k.app p.twin
  cases t with
  | base =>
    exact ((p.app g).app (f.app g)).distinct (j.after (.single (.base _ _ _)) (.single (.base _ _ _)))
  | succ t =>
    have i := j.after ((Red.single (.base _ _ _)).left _) ((Red.single (.base _ _ _)).left _)
    have m := p.app f
    cases t with
    | base =>
      exact ih (m.app g) (f.app g) (i.after (.single (.base _ _ _)) (.single (.base _ _ _)))
    | succ t => exact m.liftTower t f g ih i
termination_by size a
decreasing_by simp_all only [size]; omega
theorem Persistent.left {f g z w} (p : Persistent z w) (r : Twin f g) :
    Persistent ((sa f z)) ((sa g w)) := by
  refine ⟨r.app p.twin,p.wide.up _,?_⟩
  intro n
  induction n generalizing f g z w with
  | zero => rintro ⟨h⟩; exact p.retain r h
  | succ n ih =>
    intro h
    by_cases q : HasHead ((sa f z))
    · cases h with
      | @more _ _ x y _ a h =>
        rcases (has_wide p.wide).mp q with rfl | ⟨_,rfl⟩ | ⟨_,_,u,t⟩
        · cases r.s_eq
          cases h with
          | here j => exact p.ne (j.children (.two _ _) (.two _ _)).1
          | more b j =>
            exact ((p.app b).app (a.app b)).distinct
              (j.after (.single (.base _ _ _)) (.single (.base _ _ _)))
        · obtain ⟨_,rfl,s⟩ := r.one
          exact ih (p.app a) (s.app a) (h.after (.single (.base _ _ _)) (.single (.base _ _ _)))
        · obtain ⟨_,_,u',l,m⟩ := r.head u
          cases l.tower t
          exact p.liftTower t m a ih (h.after ((u.red.left _).left _) ((u'.red.left _).left _))
    exact p.retain r (h.dead q ((r.app p.twin).none q))
theorem apart {a b} (r : Twin a b) (h : ¬ Join a b) : Persistent a b := by
  induction r with
  | dead p q => exact .dead p q h
  | leaf => exact (h (.refl _)).elim
  | @app a b x y f z ih ik =>
    by_cases p : Join a b
    · exact (ik (fun q => h (p.app q))).left f
    · exact (ih p).app z
end Cancel
theorem Twin.factor {a b x y} (f : Twin a b) (g : Twin x y)
    (p : Join ((sa a x)) ((sa b y))) : Join a b ∧ Join x y :=
  ⟨Classical.byContradiction fun h => ((Cancel.apart f h).app g).ne p,
   Classical.byContradiction fun h => ((Cancel.apart g h).left f).ne p⟩
theorem Twin.iff {a b x y} (f : Twin a b) (g : Twin x y) :
    Join ((sa a x)) ((sa b y)) ↔ Join a b ∧ Join x y :=
  ⟨f.factor g,fun k => k.1.app k.2⟩
theorem Context.twin {a b} (h : Twin a b) (c : Context) : Twin (c.fill a) (c.fill b) := by
  induction c with
  | hole => exact h
  | left _ _ ih => exact ih.app (.refl _)
  | right _ _ ih => exact (Twin.refl _).app ih
theorem Context.injective {a b} (h : Twin a b) (c : Context) :
    Join (c.fill a) (c.fill b) ↔ Join a b := by
  refine ⟨?_,fun j => join j c⟩
  induction c with
  | hole => exact id
  | left c _ ih => exact fun j => ih (((c.twin h).factor (.refl _)) j).1
  | right _ c ih => exact fun j => ih (((Twin.refl _).factor (c.twin h)) j).2
theorem Context.cancel {a b} (p : ¬HasHead a) (q : ¬HasHead b) (c : Context) :
    Join (c.fill a) (c.fill b) ↔ Join a b := c.injective (.dead p q)
end Starling
-- Bohm
namespace Starling.BT
inductive Depth : Nat → Term → Prop where
  | dead {n t} : ¬ HasHead t → Depth n t
  | zero {n} : Depth n s
  | one {n a} : Depth n a → Depth (n+1) ((sa s a))
  | two {n t a b} : Eval t ((sa (sa s a) b)) → Depth n a → Depth n b → Depth (n+1) t
def FinBT (t : Term) := ∃ n, Depth n t
theorem Depth.mono {m n t} (p : Depth m t) (h : m ≤ n) : Depth n t := by
  induction p generalizing n with
  | dead e => exact .dead e
  | zero => exact .zero
  | one _ ih =>
    cases n with
    | zero => omega
    | succ k => exact .one (ih (by omega))
  | two e _ _ i j =>
    cases n with
    | zero => omega
    | succ k => exact .two e (i (by omega)) (j (by omega))
theorem headChange {a b} (j : Join a b) (h : HasHead a) : HasHead b := by
  obtain ⟨_,r,q⟩ := j
  apply HasHead.back q
  exact Classical.byContradiction fun k => deadBack r k h
theorem Depth.change {n t u} (p : Depth n t) (j : Join t u) : Depth n u := by
  induction p generalizing u with
  | dead e => exact .dead fun h => e (headChange j.symm h)
  | zero => rw [j.left_s]; exact .zero
  | @one n a _ ih =>
    obtain ⟨v,h⟩ := headChange j ⟨_,.one _⟩
    rcases h.form with rfl | ⟨b,rfl⟩ | ⟨_,_,rfl⟩
    · rw [h.zero_eq] at j; cases j.symm.left_s
    · rw [h.one_eq] at j ⊢
      exact .one (ih (j.stable (by intro _ _ e; cases e) (by intro _ _ e; cases e)).2)
    · obtain ⟨_,_,k,_⟩ := j.symm.head h
      cases k.one_inv
  | two e _ _ i k =>
    obtain ⟨_,_,h,a,b⟩ := j.head e
    exact .two h (i a) (k b)
theorem Depth.parts {n t a b} (p : Depth n t) (e : Eval t ((sa (sa s a) b))) :
    ∃ k, k < n ∧ Depth k a ∧ Depth k b := by
  cases p with
  | dead h => exact (h ⟨_,e⟩).elim
  | zero => cases e
  | one => cases e.one_inv
  | two q i j => cases q.unique e; exact ⟨_,Nat.lt_succ_self _,i,j⟩
theorem FinBT.change {t u} (p : FinBT t) (j : Join t u) : FinBT u := by
  obtain ⟨_,a⟩ := p; exact ⟨_,a.change j⟩
theorem fin_join {t u} (j : Join t u) : FinBT t ↔ FinBT u :=
  ⟨fun p => p.change j,fun q => q.change j.symm⟩
theorem fin_dead {t} (d : ¬ HasHead t) : FinBT t := ⟨0,.dead d⟩
theorem fin_s : FinBT s := ⟨0,.zero⟩
theorem FinBT.one {t} (p : FinBT t) : FinBT ((sa s t)) := by
  obtain ⟨n,d⟩ := p; exact ⟨n+1,.one d⟩
theorem fin_one {t} : FinBT ((sa s t)) ↔ FinBT t := by
  refine ⟨?_,FinBT.one⟩
  rintro ⟨_,p⟩
  cases p with
  | one h => exact ⟨_,h⟩
  | dead h => exact (h ⟨_,.one _⟩).elim
  | two e => cases e.one_inv
theorem FinBT.eval {t x y} (e : Eval t ((sa (sa s x) y))) (p : FinBT x) (q : FinBT y) : FinBT t := by
  obtain ⟨m,a⟩ := p
  obtain ⟨n,b⟩ := q
  exact ⟨m+n+1,.two e (a.mono (by omega)) (b.mono (by omega))⟩
theorem FinBT.two {x y} (p : FinBT x) (q : FinBT y) : FinBT ((sa (sa s x) y)) :=
  FinBT.eval (.two _ _) p q
theorem fin_eval {t x y} (e : Eval t ((sa (sa s x) y))) :
    FinBT t ↔ FinBT x ∧ FinBT y := by
  constructor
  · rintro ⟨_,p⟩
    obtain ⟨_,_,a,b⟩ := p.parts e
    exact ⟨⟨_,a⟩,⟨_,b⟩⟩
  · rintro ⟨p,q⟩; exact FinBT.eval e p q
theorem fin_normal {t} (p : Normal t) : FinBT t := by
  induction t with
  | S => exact fin_s
  | app f z ih iz =>
    have r := iz p.right
    obtain ⟨_,e⟩ := p.hasHead
    have d := p.eq e.red
    subst_vars
    rcases e.form with h | ⟨_,h⟩ | ⟨x,_,h⟩
    · contradiction
    · cases h; exact r.one
    cases h
    exact (fin_one.mp (ih p.left)).two r
structure Via (t y : Term) (b : Bool) : Prop where
  back : (b = true → FinBT y) → FinBT t
  drop : b = true → ∀ ⦃n⦄, Depth n t → ∃ k, k < n ∧ Depth k y
namespace Via
theorem off {t y} (p : FinBT t) : Via t y false :=
  ⟨fun _ => p,by simp⟩
theorem iff {t y b} (v : Via t y b) : FinBT t ↔ (b = true → FinBT y) := by
  refine ⟨?_,v.back⟩
  rintro ⟨_,h⟩ e
  obtain ⟨_,_,p⟩ := v.drop e h
  exact ⟨_,p⟩
theorem left {t x y} (e : Eval t ((sa (sa s x) y))) (p : FinBT x → FinBT y) : Via t x true := by
  refine ⟨fun h => FinBT.eval e (h rfl) (p (h rfl)),?_⟩
  intro _ n h
  obtain ⟨k,q,a,_⟩ := h.parts e
  exact ⟨_,q,a⟩
theorem right {t x y} (e : Eval t ((sa (sa s x) y))) (p : FinBT y → FinBT x) : Via t y true := by
  refine ⟨fun h => FinBT.eval e (p (h rfl)) (h rfl),?_⟩
  intro _ n h
  obtain ⟨k,q,_,a⟩ := h.parts e
  exact ⟨_,q,a⟩
theorem both {t x y z b c} (e : Eval t ((sa (sa s x) y))) (p : Via x z b) (q : Via y z c) :
    Via t z (b || c) := by
  refine ⟨fun h => FinBT.eval e (p.back fun i => h (by simp [i])) (q.back fun i => h (by simp [i])),?_⟩
  intro g n a
  obtain ⟨k,r,h,l⟩ := a.parts e
  rcases Bool.or_eq_true_iff.mp g with g|g
  · obtain ⟨_,i,j⟩ := p.drop g h
    exact ⟨_,Nat.lt_trans i r,j⟩
  obtain ⟨_,i,j⟩ := q.drop g l
  exact ⟨_,Nat.lt_trans i r,j⟩
theorem trans {x y z b c} (p : Via x y b) (q : Via y z c) : Via x z (b && c) := by
  refine ⟨fun h => p.back fun i => q.back fun j => h (by simp [i,j]),?_⟩
  intro g n a
  obtain ⟨i,j⟩ := Bool.and_eq_true_iff.mp g
  obtain ⟨_,k,d⟩ := p.drop i a
  obtain ⟨_,l,e⟩ := q.drop j d
  exact ⟨_,Nat.lt_trans l k,e⟩
end Via
end Starling.BT
-- Sensible
namespace Starling
theorem Twin.trans {a b c} (p : Twin a b) (q : Twin b c) : Twin a c := by
  induction p generalizing c with
  | dead h k => exact .dead h (q.none k)
  | leaf => exact q
  | app f z i j =>
    cases q with
    | dead h k => exact .dead ((f.app z).symm.none h) k
    | app p q => exact .app (i p) (j q)
def Sensible (a b) := ∃ x y, Red a x ∧ Red b y ∧ Twin x y
theorem Twin.sensible {a b} (r : Twin a b) : Sensible a b :=
  ⟨_,_,.refl _,.refl _,r⟩
theorem Join.sensible {a b} (j : Join a b) : Sensible a b := by
  obtain ⟨_,r,q⟩ := j
  exact ⟨_,_,r,q,.refl _⟩
namespace Sensible
theorem refl (a) : Sensible a a := (Twin.refl _).sensible
theorem dead {a b} (p : ¬ HasHead a) (q : ¬ HasHead b) : Sensible a b :=
  (Twin.dead p q).sensible
theorem symm {a b} (r : Sensible a b) : Sensible b a := by
  obtain ⟨_,_,p,q,k⟩ := r
  exact ⟨_,_,q,p,k.symm⟩
theorem trans {a b c} (r : Sensible a b) (s : Sensible b c) : Sensible a c := by
  obtain ⟨_,_,p,q,k⟩ := r
  obtain ⟨_,_,x,y,z⟩ := s
  obtain ⟨_,u,v⟩ := confluent q x
  obtain ⟨_,i,j⟩ := k.symm.red u
  obtain ⟨_,l,m⟩ := z.red v
  exact ⟨_,_,p.trans i,y.trans l,j.symm.trans m⟩
theorem app {a b x y} (f : Sensible a b) (g : Sensible x y) :
    Sensible ((sa a x)) ((sa b y)) := by
  obtain ⟨_,_,p,q,k⟩ := f
  obtain ⟨_,_,x,y,z⟩ := g
  exact ⟨_,_,p.app x,q.app y,k.app z⟩
theorem least {r : Term → Term → Prop}
    (conv : ∀ {t u}, Join t u → r t u)
    (collapse : ∀ {t u}, (¬HasHead t) → (¬HasHead u) → r t u)
    (compose : ∀ {t u v}, r t u → r u v → r t v)
    (mul : ∀ {t u v w}, r t u → r v w → r ((sa t v)) ((sa u w)))
    {a b} (h : Sensible a b) : r a b := by
  obtain ⟨_,_,p,q,k⟩ := h
  refine compose (conv p.join) (compose ?_ (conv q.join.symm))
  clear p q
  induction k with
  | dead a b => exact collapse a b
  | leaf => exact conv (.refl _)
  | app _ _ x y => exact mul x y
theorem factor {a b x y} (f : Sensible a b) (g : Sensible x y)
    (h : Join ((sa a x)) ((sa b y))) : Join a b ∧ Join x y := by
  obtain ⟨_,_,p,q,k⟩ := f
  obtain ⟨_,_,u,v,z⟩ := g
  obtain ⟨i,j⟩ := k.factor z (h.after (p.app u) (q.app v))
  exact ⟨p.join.trans (i.trans q.join.symm),u.join.trans (j.trans v.join.symm)⟩
theorem iff {a b x y} (f : Sensible a b) (g : Sensible x y) :
    Join ((sa a x)) ((sa b y)) ↔ Join a b ∧ Join x y :=
  ⟨f.factor g,fun k => k.1.app k.2⟩
theorem none {a b} (r : Sensible a b) (h : ¬ HasHead a) : ¬ HasHead b := by
  obtain ⟨_,_,p,q,k⟩ := r
  exact BT.deadBack q (k.none fun x => h (x.back p))
theorem head {a b x y} (r : Sensible a b) (e : Eval a ((sa (sa s x) y))) :
    ∃ i j, Eval b ((sa (sa s i) j)) ∧ Sensible x i ∧ Sensible y j := by
  obtain ⟨_,_,p,q,k⟩ := r
  obtain ⟨_,_,u,h,l⟩ := p.join.head e
  obtain ⟨_,_,v,f,g⟩ := k.head u
  obtain ⟨_,_,w,m,n⟩ := q.join.symm.head v
  exact ⟨_,_,w,h.sensible.trans (f.sensible.trans m.sensible),
    l.sensible.trans (g.sensible.trans n.sensible)⟩
theorem leaf {u} (h : Sensible s u) : u = s := by
  obtain ⟨_,_,p,q,k⟩ := h
  cases p.from_s
  cases k.s_eq
  exact q.join.symm.left_s
theorem one {x u} (h : Sensible ((sa s x)) u) : ∃ y, u = (sa s y) ∧ Sensible x y := by
  obtain ⟨_,_,p,q,k⟩ := h
  obtain ⟨_,rfl,i⟩ := redOne p _ rfl
  obtain ⟨_,rfl,j⟩ := k.one
  obtain ⟨_,e⟩ := HasHead.back q ⟨_,.one _⟩
  rcases e.form with rfl | ⟨_,rfl⟩ | ⟨_,_,rfl⟩
  · rw [e.zero_eq] at q; cases q.from_s
  · rw [e.one_eq] at q ⊢
    obtain ⟨_,g,m⟩ := redOne q _ rfl
    cases g
    exact ⟨_,rfl,_,_,i,m,j⟩
  · obtain ⟨_,_,a,_⟩ := q.join.head e
    cases a.one_inv
end Sensible
theorem Context.cancel_sensible {a b} (h : Sensible a b) (c : Context) :
    Join (c.fill a) (c.fill b) ↔ Join a b := by
  obtain ⟨_,_,p,q,k⟩ := h
  refine ⟨fun j => ?_,fun j => join j c⟩
  exact p.join.trans (((c.injective k).mp
    ((c.join p.join).symm.trans (j.trans (c.join q.join)))).trans q.join.symm)
end Starling
-- Flow
namespace Starling.BT
abbrev q1 (b z) := (sa b z)
abbrev q2 (b z) := (sa z ((sa b z)))
abbrev q3 (b z) := (sa (sa b z) (q2 b z))
abbrev q4 (b z) := (sa (q2 b z) (q3 b z))
abbrev q5 (b z) := (sa (q3 b z) (q4 b z))
theorem h1 (b z) : Eval ((sa (sa (sa s s) b) z)) ((sa (sa s z) (q1 b z))) :=
  .push (.two _ _) (.two _ _)
theorem h2 (b z) : Eval ((sa (sa (sa s Iₛ) b) z)) ((sa (sa s (q1 b z)) (q2 b z))) :=
  .push (.two _ _) (h1 _ _)
theorem h3 (b z) : Eval ((sa (sa (sa s Jₛ) b) z)) ((sa (sa s (q2 b z)) (q3 b z))) :=
  .push (.two _ _) (h2 _ _)
theorem h4 (b z) : Eval ((sa (sa (sa s Kₛ) b) z)) ((sa (sa s (q3 b z)) (q4 b z))) :=
  .push (.two _ _) (h3 _ _)
theorem dull2 {z} (w : Wide z) (b) : Dull (q2 b z) := productDull w (w.up _)
theorem dull3 {z} (w : Wide z) (b) : Dull (q3 b z) := productDull (w.up _) ((w.up _).up _)
theorem dead4 {z} (w : Wide z) (b) : ¬HasHead (q4 b z) :=
  dull2 w _ (((w.up _).up _).up _)
theorem dead5 {z} (w : Wide z) (b) : ¬HasHead (q5 b z) :=
  dull3 w _ ((((w.up _).up _).up _).up _)
theorem finPush {a b z} (p : FinBT ((sa (sa a z) ((sa b z))))) : FinBT ((sa (sa (sa s a) b) z)) :=
  p.change (Red.single (.base _ _ _)).join.symm
theorem finShuttle {a u v} (h : Tower a) (w : Wide v)
    (t : FinBT v) (q : FinBT ((sa u v))) (d : Dull v) (e : Dull ((sa u v))) :
    FinBT ((sa (sa (sa s a) u) v)) := by
  induction h generalizing u v with
  | base => exact finPush (t.two q)
  | succ _ ih =>
    exact finPush (ih (w.up _) q (fin_dead (d (w.up _))) e (productDull w (w.up _)))
theorem finHigh {a b z} (t : Tower a) (w : Wide z) :
    FinBT ((sa (sa (sa s ((sa s ((sa s ((sa s ((sa s a))))))))) b) z)) := by
  iterate 4 apply finPush
  have x := dead4 w b
  have y := dead5 w b
  exact finShuttle t ((((w.up _).up _).up _).up _) (fin_dead x) (fin_dead y)
    (deadDull x) (deadDull y)
theorem tallFin {b z} (t : Tall b) (p : FinBT z) : FinBT ((sa b z)) := by
  rcases t with ⟨t,h⟩
  cases t with
  | base => contradiction
  | succ u => exact (fin_normal (towerNormal u)).two p
theorem transfer3 {z b} (w : Wide z) (t : Tall b) (p : FinBT (q2 b z))
    (h : FinBT ((sa z (q2 b z)))) : FinBT (q3 b z) := by
  rcases t with ⟨t,nb⟩
  cases t with
  | base => contradiction
  | succ u =>
    exact finShuttle u ((w.up _).up _) p h (dull2 w _) (productDull w ((w.up _).up _))
theorem late {z b} (w : Wide z) (d : Dull z) (p : Tall b ∨ Wide b) : FinBT (q3 b z) := by
  rcases p with t|x
  · exact transfer3 w t (fin_dead (d (w.up _))) (fin_dead (d ((w.up _).up _)))
  exact fin_dead (productDull x w ((w.up _).up _))
def strict : Term → Bool
  | (sa (sa s s) _) => true
  | (sa (sa s ((sa s s))) b) => if Tower b then true else strict b
  | _ => false
theorem strict_towerBlock {x b} : strict ((sa (sa s ((sa s ((sa s x))))) b)) = false := rfl
theorem flow {p z} (h : Chain p) (w : Wide z) (d : Dull z) :
    Via ((sa p z)) z (strict p) := by
  induction h with
  | @base a b t q =>
    have f := fin_dead (d (w.up b))
    have l := late w d (.inl q)
    rcases t with ⟨t,na⟩
    cases t with
    | base => contradiction
    | succ t =>
      cases t with
      | base =>
        have k : Via ((sa (sa (sa s Iₛ) b) z)) ((sa b z)) true := .left (h2 _ _) (fun _ => f)
        obtain ⟨q,hb⟩ := q
        cases q with
        | base => contradiction
        | @succ x v =>
          have r := k.trans (Via.right (.two x z) fun _ => fin_normal (towerNormal v))
          simpa [strict,Iₛ,Tower.succ v] using r
      | succ t =>
        cases t with
        | base => exact .off (FinBT.eval (h3 _ _) f l)
        | succ t =>
          cases t with
          | base => exact .off (FinBT.eval (h4 _ _) l (fin_dead (dead4 w _)))
          | succ t => exact .off (finHigh t w)
  | @more a b t q ih =>
    have f := fin_dead (d (w.up b))
    have l := late w d (.inr q.wide)
    cases t with
    | base => exact .left (h1 _ _) fun g => ih.back fun _ => g
    | succ t =>
      cases t with
      | base =>
        have r := (Via.left (h2 b z) fun _ => f).trans ih
        simpa [strict,Iₛ,show ¬ Tower b from q.wide] using r
      | succ t =>
        cases t with
        | base => exact .off (FinBT.eval (h3 _ _) f l)
        | succ t =>
          cases t with
          | base => exact .off (FinBT.eval (h4 _ _) l (fin_dead (dead4 w _)))
          | succ t => exact .off (finHigh t w)
end Starling.BT
-- Chains
namespace Starling.BT
def tip : Term → Term
  | (sa (sa s _) b) => if Tower b then b else tip b
  | _ => s
theorem tip_base {a b} (t : Tower b) : tip ((sa (sa s a) b)) = b := by simp [tip,t]
theorem tip_more {a b} (h : Chain b) : tip ((sa (sa s a) b)) = tip b := by
  simp [tip,show ¬Tower b from h.wide]
theorem Chain.tall {p} (q : Chain p) : Tall (tip p) := by
  induction q with
  | base _ b => rw [tip_base b.1]; exact b
  | more _ b ih => rw [tip_more b]; exact ih
theorem Tall.chain {x p} (h : Tall x) (q : Chain p) : Chain ((sa x p)) := by
  obtain ⟨x,n⟩ := h
  cases x with
  | base => contradiction
  | succ a => exact .more a q
theorem tip_add {x p} (h : Tall x) (q : Chain p) : tip ((sa x p)) = tip p := by
  obtain ⟨x,n⟩ := h
  cases x with
  | base => contradiction
  | succ a => exact tip_more q
def terminal : Term → Term → Bool → Bool
  | (sa s s), _, _ => true
  | (sa s ((sa s s))), _, _ => true
  | (sa s ((sa s ((sa s s))))), (sa s s), _ => true
  | (sa s ((sa s ((sa s s))))), (sa s ((sa s s))), d => d
  | _, _, _ => false
def prefixBit : Term → Bool → Bool
  | s, _ => true
  | (sa s s), _ => true
  | (sa s ((sa s s))), d => d
  | _, _ => false
def gate : Term → Bool → Bool
  | (sa (sa s a) b), d =>
    if Tower b then terminal a b d else prefixBit a d && gate b d
  | _, _ => false
theorem gate_base {a b d} (t : Tower b) : gate ((sa (sa s a) b)) d = terminal a b d := by
  simp [gate,t]
theorem gate_more {a b d} (h : Chain b) :
    gate ((sa (sa s a) b)) d = (prefixBit a d && gate b d) := by
  simp [gate,show ¬Tower b from h.wide]
theorem short3 {a z} (q : Tower a) (w : Wide z) :
    FinBT (q3 ((sa s ((sa s ((sa s a)))))) z) := by
  let b := (sa s ((sa s ((sa s a)))))
  have v := (w.up b).up z
  have d := dull2 w b
  have p := d (v.up z)
  have f := productDull w v ((v.up z).up (q2 b z))
  apply finPush
  apply finPush
  exact finShuttle q ((v.up z).up _) (fin_dead p) (fin_dead f) (deadDull p) (deadDull f)
theorem baseVia {a b z} (t : Tall a) (p : Tall b) (h : Chain z) :
    Via ((sa (sa (sa s a) b) z)) (q2 b z) (terminal a b (strict z)) := by
  have w := h.wide
  have u := flow h ((w.up b).up _) (dull2 w b)
  have fin := fin_dead (dead4 w b)
  obtain ⟨t,n⟩ := t
  cases t with
  | base => contradiction
  | succ t =>
    cases t with
    | base => exact .right (h2 _ _) (fun _ => tallFin p (fin_normal h.normal))
    | succ t =>
      cases t with
      | base => exact .left (h3 _ _) fun k => transfer3 w p k (u.back fun _ => k)
      | succ t =>
        cases t with
        | succ t => exact .off (finHigh t w)
        | base =>
          have l := Via.left (h4 b z) (fun _ => fin)
          obtain ⟨p,nb⟩ := p
          cases p with
          | base => contradiction
          | succ t =>
            cases t with
            | base =>
              exact l.trans (.left (h1 _ _) fun k => u.back fun _ => k)
            | succ t =>
              cases t with
              | base =>
                have g := Via.left (h2 z (q2 Jₛ z)) fun _ =>
                  fin_dead (dull2 w _ (((w.up _).up _).up _))
                simpa [terminal,Kₛ,Jₛ,Iₛ,q2] using l.trans (g.trans u)
              | succ t => exact .off (l.back fun _ => short3 t w)
theorem pairVia {p z} (r : Chain p) (h : Chain z) :
    Via ((sa p z)) (q2 (tip p) z) (gate p (strict z)) := by
  induction r with
  | base t b =>
    rw [tip_base b.1,gate_base b.1]
    exact baseVia t b h
  | @more a b t q ih =>
    rw [tip_more q,gate_more q]
    have w := h.wide
    have d := productDull q.wide w
    have l := flow h (w.up _) d
    have f := fin_dead (d ((w.up b).up z))
    apply Via.trans _ ih
    cases t with
    | base => exact .right (h1 _ _) fun _ => fin_normal h.normal
    | succ t =>
      cases t with
      | base => exact .left (h2 _ _) fun k => l.back fun _ => k
      | succ t =>
        cases t with
        | base => simpa [prefixBit] using Via.both (h3 _ _) l (Via.off f)
        | succ t =>
          cases t with
          | base => exact .off (FinBT.eval (h4 _ _) f (fin_dead (dead4 w _)))
          | succ t => exact .off (finHigh t w)
end Starling.BT
-- Diagonal
namespace Starling.BT
def Short (x : Term) := x = Iₛ ∨ x = Jₛ
def Moves (p x : Term) := gate p (strict ((sa x p))) = true
def Runs (p x : Term) := Moves p x ∧
  ((Short x ∧ Short (tip p)) ∨ (x = Kₛ ∧ tip p = Iₛ))
instance decShort (x) : Decidable (Short x) := by unfold Short; infer_instance
instance decMoves (p x) : Decidable (Moves p x) := by unfold Moves; infer_instance
instance decRuns (p x) : Decidable (Runs p x) := by unfold Runs; infer_instance
theorem monotoneGate {p a b} (r : Chain p) (e : a = true → b = true)
    (h : gate p a = true) : gate p b = true := by
  induction r with
  | @base x y t u =>
    rw [gate_base u.1] at *
    unfold terminal at *
    split at h <;> first | contradiction | exact h | exact e h
  | @more x y t u ih =>
    rw [gate_more u] at h ⊢
    obtain ⟨l,m⟩ := Bool.and_eq_true_iff.mp h
    refine Bool.and_eq_true_iff.mpr ⟨?_,ih m⟩
    unfold prefixBit at *
    split at l <;> first | contradiction | exact l | exact e l
theorem bitAdd {x p b} (r : Chain p) (h : Short x) :
    gate ((sa x p)) b = gate p b := by
  rcases h with rfl|rfl <;> rw [gate_more r] <;> rfl
theorem strictAdd {x p} (r : Chain p) (h : Short x) :
    strict p = true → strict ((sa x p)) = true := by
  rcases h with rfl|rfl
  · intro; rfl
  simp [strict,show ¬Tower p from r.wide]
theorem Runs.next {p x} (d : Runs p x) (q : Chain p) (t : Tall x) :
    Runs ((sa x p)) (tip p) := by
  unfold Runs Moves
  rw [tip_add t q]
  obtain ⟨m,h|⟨rfl,k⟩⟩ := d
  · rw [bitAdd q h.1]
    exact ⟨monotoneGate q (strictAdd (t.chain q) h.2) m,.inl ⟨h.2,h.2⟩⟩
  rw [k,gate_more q]
  have g : gate p true = true := monotoneGate q (fun _ => rfl) m
  exact ⟨by change (true && gate p true) = true; simpa, .inl ⟨.inl rfl,.inl rfl⟩⟩
theorem runsInfinite {p x} (q : Chain p) (t : Tall x) (d : Runs p x) : ¬FinBT ((sa p ((sa x p)))) := by
  rintro ⟨n,h⟩
  induction n using Nat.strongRecOn generalizing p x with
  | ind _ ih =>
    obtain ⟨_,l,e⟩ := (pairVia q (t.chain q)).drop d.1 h
    exact ih _ l (t.chain q) q.tall (d.next q t) e
theorem nextShape {p x} (q : Chain p) (t : Tall x) (h : Moves ((sa x p)) (tip p)) :
    Short x ∨ x = Kₛ ∧ tip p = Iₛ := by
  unfold Moves at h
  obtain ⟨t,n⟩ := t
  cases t with
  | base => contradiction
  | succ t =>
    rw [gate_more q] at h
    have d := (Bool.and_eq_true_iff.mp h).1
    cases t with
    | base => exact .inl (.inl rfl)
    | succ t =>
      cases t with
      | base => exact .inl (.inr rfl)
      | succ t =>
        cases t with
        | succ => contradiction
        | base =>
          right
          refine ⟨rfl,?_⟩
          change strict ((sa (tip p) ((sa Kₛ p)))) = true at d
          have a := q.tall
          generalize tip p = u at *
          obtain ⟨a,n⟩ := a
          cases a with
          | base => contradiction
          | succ t =>
            cases t with
            | base => rfl
            | succ t =>
              cases t with
              | base =>
                have w : ¬Tower ((sa Kₛ p)) := no_tower_two
                simp [strict,w,Kₛ,Jₛ,Iₛ] at d
              | succ => contradiction
theorem diag_iff {p x} (q : Chain p) (t : Tall x) : FinBT ((sa p ((sa x p)))) ↔ ¬Runs p x := by
  constructor
  · exact fun h k => runsInfinite q t k h
  intro k
  apply (pairVia q (t.chain q)).back
  intro s
  apply (pairVia (t.chain q) (q.tall.chain (t.chain q))).back
  intro h
  rw [tip_add t q]
  apply (pairVia (q.tall.chain (t.chain q)) (q.tall.chain (q.tall.chain (t.chain q)))).back
  intro u
  exfalso
  apply k
  refine ⟨s,?_⟩
  rcases nextShape q t h with a|a
  · have l : Moves ((sa (tip p) ((sa x p)))) (tip ((sa x p))) := by rwa [tip_add t q]
    rcases nextShape (t.chain q) q.tall l with b|⟨b,e⟩
    · exact .inl ⟨a,b⟩
    rw [tip_add t q,b] at e
    contradiction
  exact .inr a
theorem chain_iff {p q} (a : Chain p) (b : Chain q) :
    FinBT ((sa p q)) ↔ (gate p (strict q) = true → ¬ Runs q (tip p)) := by
  rw [(pairVia a b).iff]
  exact imp_congr_right (fun _ => diag_iff b a.tall)
def chainDecision (p q) (a : Chain p) (b : Chain q) : Decidable (FinBT ((sa p q))) :=
  decidable_of_iff' _ (chain_iff a b)
end Starling.BT
-- Extra
namespace Starling.BT
def Live (m n : Nat) := m = 0 ∨ n ≠ 0
theorem extraNext (m n) (h : Live m n) :
    ∃ i j x, Live i j ∧ Eval ((sa (Z m n) s)) ((sa (sa s ((sa (Z i j) s))) x)) := by
  cases m with
  | zero =>
    exact ⟨_,_,_,.inr (Nat.succ_ne_zero _),.push (z_zero _) (.push (h1 _ _) (.two _ _))⟩
  | succ m =>
    cases n with
    | zero => simp [Live] at h
    | succ n =>
      exact ⟨_,_,_,.inr (Nat.succ_ne_zero _),.push (z_succ _ _) (.push (h1 _ _) (.two _ _))⟩
theorem extra_iff (m n) : FinBT ((sa (Z m n) s)) ↔ ¬ Live m n := by
  constructor
  · rintro ⟨k,p⟩ h
    induction k using Nat.strongRecOn generalizing m n with
    | ind _ ih =>
      obtain ⟨i,j,x,l,e⟩ := extraNext m n h
      obtain ⟨_,d,r,_⟩ := p.parts e
      exact ih _ d i j r l
  intro h
  have hn : n = 0 := Classical.byContradiction fun k => h (.inr k)
  subst n
  cases m with
  | zero => exact (h (.inl rfl)).elim
  | succ m =>
    apply fin_dead
    rw [has_push (z_succ _ _) _,has_wide (wide_of_ne (by simp[Z]) _)]
    intro k
    rcases lowCases (gChain 0).low .base k with t | ⟨_,q,_⟩
    · exact G_wide 0 t
    · cases q
def extraDecision (m n) : Decidable (FinBT ((sa (Z m n) s))) := by
  have h := extra_iff m n
  unfold Live at h
  exact decidable_of_iff' _ h
end Starling.BT
-- BT.Equality
namespace Starling.BT
inductive Crown where
  | dead
  | zero
  | one (a : Term)
  | two (a b : Term)
  deriving DecidableEq
def crown (t) :=
  match decideHead t with
  | isFalse _ => Crown.dead
  | isTrue k =>
    match (witnessedHead t k).val with
    | s => Crown.zero
    | (sa s x) => Crown.one x
    | (sa (sa s x) y) => Crown.two x y
    | _ => Crown.dead
theorem crown_dead {t} (h : ¬ HasHead t) : crown t = .dead := by
  unfold crown
  split
  · rfl
  · contradiction
theorem crown_eval {t u} (e : Eval t u) : crown t =
    match u with
    | s => Crown.zero
    | (sa s x) => Crown.one x
    | (sa (sa s x) y) => Crown.two x y
    | _ => Crown.dead := by
  unfold crown
  split
  · exact (‹¬ HasHead t› ⟨_,e⟩).elim
  · rw [(witnessedHead t ‹HasHead t›).property.unique e]
    rcases e.form with rfl|⟨_,rfl⟩|⟨_,_,rfl⟩ <;> rfl
theorem crown_zero : crown s = .zero := crown_eval .zero
theorem crown_one (x) : crown ((sa s x)) = .one x := crown_eval (.one _)
theorem crown_two {t x y} (e : Eval t ((sa (sa s x) y))) : crown t = .two x y := crown_eval e
theorem casesHead (t) : (¬HasHead t) ∨ t = s ∨ (∃ x, t = (sa s x)) ∨
    ∃ x y, Eval t ((sa (sa s x) y)) := by
  by_cases h : HasHead t
  · obtain ⟨_,e⟩ := h
    rcases e.form with rfl|⟨_,rfl⟩|⟨_,_,rfl⟩
    · exact .inr (.inl e.zero_eq)
    · exact .inr (.inr (.inl ⟨_,e.one_eq⟩))
    · exact .inr (.inr (.inr ⟨_,_,e⟩))
  exact .inl h
inductive Trunc where
  | hole
  | dead
  | zero
  | one (a : Trunc)
  | two (a b : Trunc)
  deriving DecidableEq, Repr
def observe : Nat → Term → Trunc
  | 0, _ => .hole
  | n+1, t =>
    match crown t with
    | .dead => .dead
    | .zero => .zero
    | .one a => .one (observe n a)
    | .two a b => .two (observe n a) (observe n b)
def Same (t u) := ∀ n, observe n t = observe n u
namespace Same
theorem refl (a) : Same a a := fun _ => rfl
theorem symm {a b} (r : Same a b) : Same b a := fun n => (r n).symm
theorem trans {a b c} (r : Same a b) (p : Same b c) : Same a c := fun n => (r n).trans (p n)
theorem root {a b} (p : Same a b) : observe 1 a = observe 1 b := p 1
theorem dead {a b} (p : Same a b) (h : ¬ HasHead a) : ¬ HasHead b := by
  have k := p.root
  rcases casesHead b with q|rfl|⟨_,rfl⟩|⟨_,_,e⟩
  · exact q
  · simp [observe,crown_dead h,crown_zero] at k
  · simp [observe,crown_dead h,crown_one] at k
  · simp [observe,crown_dead h,crown_two e] at k
theorem zero {u} (p : Same s u) : u = s := by
  have k := p.root
  rcases casesHead u with q|rfl|⟨_,rfl⟩|⟨_,_,e⟩
  · simp [observe,crown_dead q,crown_zero] at k
  · rfl
  · simp [observe,crown_zero,crown_one] at k
  · simp [observe,crown_zero,crown_two e] at k
theorem one {x u} (p : Same ((sa s x)) u) : ∃ y, u = (sa s y) ∧ Same x y := by
  have k := p.root
  rcases casesHead u with q|rfl|⟨_,rfl⟩|⟨_,_,e⟩
  · simp [observe,crown_dead q,crown_one] at k
  · simp [observe,crown_zero,crown_one] at k
  · refine ⟨_,rfl,fun n => ?_⟩
    simpa [observe,crown_one] using p (n+1)
  · simp [observe,crown_one,crown_two e] at k
theorem parts {a b x y u v} (p : Same a b)
    (e : Eval a ((sa (sa s x) y))) (f : Eval b ((sa (sa s u) v))) : Same x u ∧ Same y v := by
  have h (n) := p (n+1)
  simp only [observe,crown_two e,crown_two f,Trunc.two.injEq] at h
  exact ⟨fun n => (h n).1,fun n => (h n).2⟩
theorem two {a b x y} (p : Same a b) (e : Eval a ((sa (sa s x) y))) :
    ∃ u v, Eval b ((sa (sa s u) v)) ∧ Same x u ∧ Same y v := by
  have k := p.root
  rcases casesHead b with q|rfl|⟨_,rfl⟩|⟨_,_,f⟩
  · simp [observe,crown_dead q,crown_two e] at k
  · simp [observe,crown_zero,crown_two e] at k
  · simp [observe,crown_one,crown_two e] at k
  · exact ⟨_,_,f,p.parts e f⟩
theorem finite {a b} (p : Same a b) (f : FinBT a) : FinBT b := by
  obtain ⟨_,q⟩ := f
  induction q generalizing b with
  | dead h => exact fin_dead (p.dead h)
  | zero => rw [p.zero]; exact fin_s
  | one _ ih =>
    obtain ⟨_,rfl,h⟩ := p.one
    exact (ih h).one
  | two e _ _ i j =>
    obtain ⟨_,_,r,s,t⟩ := p.two e
    exact (i s).eval r (j t)
theorem normal {a b} (p : Same a b) (n : Normal a) : Red b a := by
  induction a generalizing b with
  | S => rw [p.zero]; exact .refl _
  | app f z i k =>
    obtain ⟨_,e⟩ := n.hasHead
    cases n.eq e.red
    rcases e.form with h | ⟨_,h⟩ | ⟨x,_,h⟩
    · contradiction
    · cases h
      obtain ⟨_,rfl,g⟩ := p.one
      exact .right _ (k g n.right)
    cases h
    obtain ⟨u,v,g,y,r⟩ := p.two (.two _ _)
    have t : Same ((sa s x)) ((sa s u)) := by
      intro m; cases m with
      | zero => rfl
      | succ m => simp [observe,crown_one,y m]
    exact g.red.trans ((i t n.left).app (k r n.right))
end Same
theorem sensible_same {t u} (p : Sensible t u) : Same t u := by
  intro n
  induction n generalizing t u with
  | zero => rfl
  | succ n ih =>
    rcases casesHead t with h|rfl|⟨_,rfl⟩|⟨_,_,e⟩
    · simp [observe,crown_dead h,crown_dead (p.none h)]
    · rw [p.leaf]
    · obtain ⟨_,rfl,q⟩ := p.one
      simp [observe,crown_one,ih q]
    · obtain ⟨_,_,f,k,l⟩ := p.head e
      simp [observe,crown_two e,crown_two f,ih k,ih l]
inductive Agree : Term → Term → Prop where
  | eq (t) : Agree t t
  | dead {t u} : (¬ HasHead t) → (¬ HasHead u) → Agree t u
  | one {x y} : Agree x y → Agree ((sa s x)) ((sa s y))
  | two {t u a b x y} : Eval t ((sa (sa s a) b)) → Eval u ((sa (sa s x) y)) →
      Agree a x → Agree b y → Agree t u
theorem Agree.sensible {t u} (h : Agree t u) : Sensible t u := by
  induction h with
  | eq => exact .refl _
  | dead p q => exact .dead p q
  | one _ ih => exact (Sensible.refl _).app ih
  | two p q _ _ i j =>
    exact p.red.join.sensible.trans
      ((((Sensible.refl _).app i).app j).trans q.red.join.symm.sensible)
theorem Agree.symm {a b} (h : Agree a b) : Agree b a := by
  induction h with
  | eq => exact .eq _
  | dead p q => exact .dead q p
  | one _ ih => exact .one ih
  | two p q _ _ i j => exact .two q p i j
theorem Same.agree {a b} (p : Same a b) (f : FinBT a) : Agree a b := by
  obtain ⟨_,q⟩ := f
  induction q generalizing b with
  | dead h => exact .dead h (p.dead h)
  | zero => rw [p.zero]; exact .eq _
  | one _ ih =>
    obtain ⟨_,rfl,h⟩ := p.one
    exact (ih h).one
  | two e _ _ i j =>
    obtain ⟨_,_,r,s,t⟩ := p.two e
    exact .two e r (i s) (j t)
structure Gap (t u : Term) : Prop where
  same : Same t u
  fail : ¬ Agree t u
namespace Gap
theorem symm {a b} (p : Gap a b) : Gap b a := ⟨p.same.symm,fun h => p.fail h.symm⟩
theorem infinite {a b} (p : Gap a b) : ¬ FinBT a := fun h => p.fail (p.same.agree h)
theorem ne {a b} (p : Gap a b) : a ≠ b := by rintro rfl; exact p.fail (.eq _)
theorem child {a b x y u v} (p : Gap a b)
    (e : Eval a ((sa (sa s x) y))) (f : Eval b ((sa (sa s u) v))) :
    Gap x u ∨ Gap y v := by
  obtain ⟨i,j⟩ := p.same.parts e f
  by_cases h : Agree x u
  · exact .inr ⟨j,fun k => p.fail (.two e f h k)⟩
  exact .inl ⟨i,h⟩
end Gap
end Starling.BT
-- BT.Pass
namespace Starling.BT
inductive Pass (P E : Term → Prop) : Term → Prop where
  | stop {t} : E t → Pass P E t
  | fin {t} : FinBT t → Pass P E t
  | one {a} : Pass P E a → Pass P E ((sa s a))
  | two {t a b} : Eval t ((sa (sa s a) b)) → P a → Pass P E a → Pass P E b → Pass P E t
def Quiet (a : Term) := ∀ ⦃q⦄, Chain q → ¬ Same a q
def Allows (z x : Term) := Quiet x ∨ x = z
abbrev To (P : Term → Prop) (z : Term) := Pass P (· = z)
namespace Pass
variable {P Q E F : Term → Prop} {a b t : Term}
theorem bind (p : Pass P E t) (h : ∀ {x}, P x → Q x)
    (k : ∀ {x}, E x → Pass Q F x) : Pass Q F t := by
  induction p with
  | stop r => exact k r
  | fin f => exact .fin f
  | one _ ih => exact .one ih
  | two e l _ _ i j => exact .two e (h l) i j
theorem thenTo (p : To P a t) (k : Pass P E a) : Pass P E t :=
  p.bind (fun x => x) (by rintro _ rfl; exact k)
theorem finish (p : Pass P E t) (k : ∀ {x}, E x → FinBT x) : FinBT t := by
  induction p with
  | stop r => exact k r
  | fin f => exact f
  | one _ ih => exact ih.one
  | two e _ _ _ i j => exact i.eval e j
theorem allow (p : Pass Quiet E t) (z) : Pass (Allows z) E t :=
  p.bind (fun h => .inl h) (fun h => .stop h)
theorem erase (p : Pass P E t) : Pass (fun _ => True) E t :=
  p.bind (fun _ => trivial) (fun h => .stop h)
end Pass
theorem Chain.ready {q} (p : Chain q) : Ready q := by
  cases p with
  | base h | more h =>
    exact .inr (.inr ⟨_,_,.two _ _,by first | exact h.1 | exact h⟩)
theorem quietDull {u} (d : Dull u) : Quiet u := by
  intro q h k
  have r := k.symm.normal h.normal
  exact d h.wide (((has_wide h.wide).mpr h.ready).back (r.left _))
theorem quietTower {a} (p : Tower a) : Quiet a := by
  intro q h k
  have e := (towerNormal p).eq (k.symm.normal h.normal)
  exact h.wide (e ▸ p)
theorem quietApp {b z} (t : Tall b) (w : Wide z) (d : Dull z) : Quiet ((sa b z)) := by
  intro q h k
  obtain ⟨t,n⟩ := t
  cases t with
  | base => contradiction
  | succ a =>
    obtain ⟨_,_,rfl,_,j⟩ := redTwo (k.symm.normal h.normal) _ _ rfl
    cases h with
    | base _ h => exact wide_red w j h.1
    | more _ h =>
      exact d h.wide (((has_wide h.wide).mpr h.ready).back (j.left _))
theorem quietInf {u} (h : ¬FinBT u) : Quiet u :=
  fun _ q k => h (k.symm.finite (fin_normal q.normal))
theorem quietFlow {p z} (h : Chain p) (w : Wide z) (d : Dull z) :
    To Quiet z ((sa p z)) := by
  induction h with
  | @base a b t q =>
    have f := fin_dead (d (w.up b))
    have l := late w d (.inl q)
    rcases t with ⟨t,na⟩
    cases t with
    | base => contradiction
    | succ t =>
      cases t with
      | base =>
        refine .two (h2 _ _) (quietApp q w d) ?_ (.fin f)
        obtain ⟨q,hb⟩ := q
        cases q with
        | base => contradiction
        | succ v =>
          exact .two (.two _ _) (quietTower v) (.fin (fin_normal (towerNormal v))) (.stop rfl)
      | succ t =>
        cases t with
        | base => exact .fin (FinBT.eval (h3 _ _) f l)
        | succ t =>
          cases t with
          | base => exact .fin (FinBT.eval (h4 _ _) l (fin_dead (dead4 w _)))
          | succ t => exact .fin (finHigh t w)
  | @more a b t q ih =>
    have f := fin_dead (d (w.up b))
    have l := late w d (.inr q.wide)
    cases t with
    | base => exact .two (h1 _ _) (quietDull d) (.stop rfl) ih
    | succ t =>
      cases t with
      | base =>
        exact .two (h2 _ _) (quietDull (productDull q.wide w)) ih (.fin f)
      | succ t =>
        cases t with
        | base => exact .fin (FinBT.eval (h3 _ _) f l)
        | succ t =>
          cases t with
          | base => exact .fin (FinBT.eval (h4 _ _) l (fin_dead (dead4 w _)))
          | succ t => exact .fin (finHigh t w)
theorem quietThree {b z} (h : Chain z) (t : Tall b) : To Quiet (q2 b z) (q3 b z) := by
  have w := h.wide
  have v := (w.up b).up z
  have d := dull2 w b
  have a := quietFlow h v d
  have u := productDull w v
  obtain ⟨t,n⟩ := t
  cases t with
  | base => contradiction
  | succ t =>
    cases t with
    | base => exact .two (h1 _ _) (quietDull d) (.stop rfl) a
    | succ t =>
      cases t with
      | base =>
        exact .two (h2 _ _) (quietDull u) a (.fin (fin_dead (d (v.up _))))
      | succ t =>
        cases t with
        | base =>
          exact .fin (FinBT.eval (h3 _ _) (fin_dead (d (v.up _))) (late v d (.inr w)))
        | succ t =>
          cases t with
          | base => exact .fin (FinBT.eval (h4 _ _) (late v d (.inr w)) (fin_dead (dead4 v _)))
          | succ t => exact .fin (finHigh t v)
end Starling.BT
-- BT.Stage
namespace Starling.BT
def showsNext : Term → Bool
  | (sa (sa s a) b) => if Tower b then a == Iₛ else showsNext b
  | _ => false
def boundary (p z : Term) :=
  if showsNext p then (sa (sa Jₛ (tip p)) z) else (sa z ((sa (tip p) z)))
abbrev anchor (p) := boundary p p
abbrev grow (p) := (sa (tip p) p)
theorem boundary_more {p} (k : Chain p) (a z) :
    boundary ((sa (sa s a) p)) z = boundary p z := by
  simp [boundary,showsNext,show ¬Tower p from k.wide,tip_more k]
theorem boundary_base {b} (k : Tall b) (a z) :
    boundary ((sa (sa s a) b)) z = if a = Iₛ then (sa (sa Jₛ b) z) else (sa z ((sa b z))) := by
  simp [boundary,showsNext,k.1,tip_base k.1]
theorem between {p z} (a : Chain p) (b : Chain z) :
    To (Allows z) (boundary p z) ((sa p z)) := by
  have w := b.wide
  induction a with
  | @base x y t u =>
    rw [boundary_base u]
    obtain ⟨t,n⟩ := t
    cases t with
    | base => contradiction
    | succ t =>
      cases t with
      | base => rw [if_pos (show (sa s s) = Iₛ from rfl)]; exact .stop rfl
      | succ t =>
        rw [if_neg (by simp [Iₛ])]
        cases t with
        | base => exact .two (h3 _ _) (.inl (quietDull (dull2 w _))) (.stop rfl) ((quietThree b u).allow _)
        | succ t =>
          cases t with
          | base => exact .two (h4 _ _) (.inl (quietDull (dull3 w _))) ((quietThree b u).allow _) (.fin (fin_dead (dead4 w _)))
          | succ t => exact .fin (finHigh t w)
  | @more x y t u ih =>
    rw [boundary_more u]
    have d := productDull u.wide w
    have r := ((quietFlow b (w.up y) d).allow z).thenTo ih
    cases t with
    | base => exact .two (h1 _ _) (.inr rfl) (.fin (fin_normal b.normal)) ih
    | succ t =>
      cases t with
      | base => exact .two (h2 _ _) (.inl (quietDull d)) ih r
      | succ t =>
        cases t with
        | base => exact .two (h3 _ _) (.inl (quietDull (dull2 w _))) r (.fin (fin_dead (d ((w.up _).up z))))
        | succ t =>
          cases t with
          | base => exact .fin (FinBT.eval (h4 _ _) (fin_dead (d ((w.up _).up z))) (fin_dead (dead4 w _)))
          | succ t => exact .fin (finHigh t w)
theorem cross {p z} (a : Chain p) (b : Chain z) :
    To (fun _ => True) ((sa z ((sa (tip p) z)))) ((sa p z)) := by
  apply (between a b).erase.thenTo
  unfold boundary
  split
  · exact .two (h2 _ _) trivial (.fin (fin_normal (a.tall.chain b).normal)) (.stop rfl)
  · exact .stop rfl
def Displays (z t : Term) := ∃ y, Eval t ((sa (sa s z) y))
theorem firstDisplay {p z} (a : Chain p) (b : Chain z)
    (k : strict p = true) (h : showsNext p = false) :
    ∃ t, To Quiet t ((sa p z)) ∧ Displays z t := by
  induction a with
  | @base x y u v =>
    obtain ⟨u,n⟩ := u
    cases u with
    | base => contradiction
    | succ u =>
      cases u with
      | base => simp [showsNext,v.1,Iₛ] at h
      | succ u => contradiction
  | @more x y u v ih =>
    cases u with
    | base => exact ⟨_,.stop rfl,_,h1 _ _⟩
    | succ u =>
      cases u with
      | base =>
        have w : ¬Tower y := v.wide
        simp [strict,w] at k
        simp [showsNext,w] at h
        obtain ⟨_,m,l⟩ := ih k h
        have d := productDull v.wide b.wide
        exact ⟨_,.two (h2 _ _) (quietDull d) m ((quietFlow b (b.wide.up _) d).thenTo m),l⟩
      | succ => contradiction
structure Stage (p : Term) : Prop where
  chain : Chain p
  short : Short (tip p)
  seen : strict p = true
namespace Stage
variable {p : Term}
theorem grown (a : Stage p) : Chain (grow p) := a.chain.tall.chain a.chain
theorem next (a : Stage p) : Stage (grow p) := by
  refine ⟨a.grown,?_,strictAdd a.chain a.short a.seen⟩
  rw [tip_add a.chain.tall a.chain]; exact a.short
theorem wall (a : Stage p) : anchor (grow p) = boundary p (grow p) := by
  unfold anchor grow
  generalize eq : tip p = x
  have t := a.chain.tall
  rw [eq] at t
  obtain ⟨t,n⟩ := t
  cases t with
  | base => contradiction
  | succ => exact boundary_more a.chain _ _
theorem advance (a : Stage p) : anchor p ≠ anchor (grow p) := by
  rw [a.wall]
  unfold anchor boundary grow
  have := size_pos (tip p)
  split <;> intro k <;> have j := congrArg size k <;> simp only [size] at j <;> omega
theorem segment (a : Stage p) : To (Allows (grow p)) (anchor (grow p)) (anchor p) := by
  rw [a.wall]
  have h := between a.chain a.grown
  unfold anchor
  conv => rhs; unfold boundary
  split
  · exact .two (h2 _ _) (.inr rfl) (.fin (fin_normal a.grown.normal)) h
  · exact h
theorem start (a : Stage p) : ∃ t, To Quiet t (anchor p) ∧ Displays (grow p) t := by
  unfold anchor boundary
  split
  · exact ⟨_,.stop rfl,_,h2 _ _⟩
  · exact firstDisplay a.chain a.grown a.seen (by simpa using ‹¬ showsNext p = true›)
end Stage
end Starling.BT
-- BT.Sync
namespace Starling.BT
structure Closed (F : Term → Prop) : Prop where
  one : ∀ {a}, F ((sa s a)) → ¬ FinBT a → F a
  two : ∀ {t a b}, F t → Eval t ((sa (sa s a) b)) →
    (¬ FinBT a → F a) ∧ (¬ FinBT b → F b)
theorem Closed.either {F G} (p : Closed F) (q : Closed G) :
    Closed (fun x => F x ∨ G x) := by
  constructor
  · rintro a (h|h) f
    · exact .inl (p.one h f)
    · exact .inr (q.one h f)
  · rintro _ _ _ (h|h) e
    · exact ⟨fun f => .inl ((p.two h e).1 f),fun f => .inl ((p.two h e).2 f)⟩
    · exact ⟨fun f => .inr ((q.two h e).1 f),fun f => .inr ((q.two h e).2 f)⟩
theorem Pass.reach {P E F G t u} (p : Pass P E t) (f : Closed F) (g : Closed G)
    (a : F t) (b : G u) (h : Gap t u) : ∃ v w, E v ∧ F v ∧ G w ∧ Gap v w := by
  induction p generalizing u with
  | stop k => exact ⟨_,_,k,a,b,h⟩
  | fin k => exact (h.infinite k).elim
  | one _ ih =>
    obtain ⟨_,rfl,i⟩ := h.same.one
    have q : Gap _ _ := ⟨i,fun s => h.fail (.one s)⟩
    exact ih (f.one a q.infinite) (g.one b q.symm.infinite) q
  | two e _ _ _ i m =>
    obtain ⟨_,_,r,_⟩ := h.same.two e
    rcases h.child e r with z|z
    · exact i ((f.two a e).1 z.infinite) ((g.two b r).1 z.symm.infinite) z
    · exact m ((f.two a e).2 z.infinite) ((g.two b r).2 z.symm.infinite) z
theorem Closed.all : Closed (fun _ => True) :=
  ⟨fun _ _ => trivial,fun _ _ => ⟨fun _ => trivial,fun _ => trivial⟩⟩
theorem Pass.two_inv {P E t a b} (p : Pass P E t) (e : Eval t ((sa (sa s a) b)))
    (i : ¬FinBT t) (h : ¬ E t) : P a ∧ Pass P E a ∧ Pass P E b := by
  cases p with
  | stop k => contradiction
  | fin k => contradiction
  | one => cases e.one_inv
  | two k u v w => cases e.unique k; exact ⟨u,v,w⟩
theorem Pass.one_inv {P E a} (p : Pass P E ((sa s a))) (i : ¬FinBT a)
    (h : ¬ E ((sa s a))) : Pass P E a := by
  cases p with
  | stop => contradiction
  | fin k => exact (i (fin_one.mp k)).elim
  | one k => exact k
  | two k => cases k.one_inv
theorem edge_gap {P t z q} (p : To P z t) (d : Displays q z)
    (k : ∀ {y}, P y → ¬ Same y q) (h : Gap t z) : False := by
  obtain ⟨_,e⟩ := d
  obtain ⟨_,_,f,i,_⟩ := h.same.symm.two e
  exact k (p.two_inv f h.infinite h.ne).1 i.symm
theorem synchronize {P t u z q} (p : To P z t) (r : To P z u) (d : Displays q z)
    (k : ∀ {y}, P y → ¬ Same y q) (h : Gap t u) : False := by
  induction p generalizing u with
  | stop e => subst_vars; exact edge_gap r d k h.symm
  | fin f => exact h.infinite f
  | @one a i ih =>
    by_cases e : u = z
    · subst u; exact edge_gap i.one d k h
    obtain ⟨_,rfl,s⟩ := h.same.one
    have f : Gap _ _ := ⟨s,fun v => h.fail (.one v)⟩
    exact ih (r.one_inv f.symm.infinite e) f
  | two e l a b i j =>
    by_cases w : u = z
    · subst u; exact edge_gap (.two e l a b) d k h
    obtain ⟨_,_,f,_⟩ := h.same.two e
    obtain ⟨_,y,m⟩ := r.two_inv f h.symm.infinite w
    rcases h.child e f with c|c
    · exact i y c
    · exact j m c
def Regular (t : Term) := ∃ q, Stage q ∧ To (Allows q) (anchor q) t
theorem Stage.regular {p} (k : Stage p) : Regular ((sa p (grow p))) :=
  ⟨_,k.next,k.wall.symm ▸ between k.chain k.grown⟩
namespace Regular
theorem now {t} (p : Regular t) : ∃ q, Stage q ∧ To (Allows q) (anchor q) t ∧ t ≠ anchor q := by
  obtain ⟨q,a,b⟩ := p
  by_cases h : t = anchor q
  · subst t; exact ⟨_,a.next,a.segment,a.advance⟩
  exact ⟨_,a,b,h⟩
theorem closed : Closed Regular := by
  constructor
  · intro a h i
    obtain ⟨_,p,b,k⟩ := h.now
    exact ⟨_,p,b.one_inv i k⟩
  · intro t a b h e
    obtain ⟨_,p,r,k⟩ := h.now
    have u : ¬FinBT a → ¬FinBT t := fun v f => v ((fin_eval e).mp f).1
    have v : ¬FinBT b → ¬FinBT t := fun i f => i ((fin_eval e).mp f).2
    exact ⟨fun i => ⟨_,p,(r.two_inv e (u i) k).2.1⟩,fun i => ⟨_,p,(r.two_inv e (v i) k).2.2⟩⟩
theorem mark {u q t} (p : Regular u) (f : ¬FinBT u)
    (e : Eval u ((sa (sa s t) q))) {x} (a : Chain x) (h : Same t x) :
    Stage x ∧ To (Allows x) (anchor x) u := by
  obtain ⟨_,v,r,k⟩ := p.now
  rcases (r.two_inv e f k).1 with l|rfl
  · exact (l a h).elim
  have eq := v.chain.normal.eq (h.symm.normal a.normal)
  subst_vars
  exact ⟨v,r⟩
theorem spot {F t u} (f : Closed F) (p : Regular t) (b : F u) (g : Gap t u) :
    ∃ x v w, Chain x ∧ Displays x v ∧ Regular v ∧ F w ∧ Gap v w := by
  obtain ⟨q,k,r⟩ := p
  obtain ⟨a,w,d⟩ := k.start
  have m := r.erase.thenTo w.erase
  obtain ⟨_,_,rfl,l,j,h⟩ := m.reach closed f ⟨_,k,r⟩ b g
  exact ⟨_,_,_,k.grown,d,l,j,h⟩
theorem complete {t u} (p : Regular t) (b : Regular u) (g : Gap t u) : False := by
  obtain ⟨x,v,w,c,⟨_,e⟩,m,n,h⟩ := spot closed p b g
  obtain ⟨k,i⟩ := m.mark h.infinite e c (.refl _)
  obtain ⟨_,_,f,y,_⟩ := h.same.two e
  obtain ⟨_,j⟩ := n.mark h.symm.infinite f c y.symm
  obtain ⟨a,r,d⟩ := k.start
  apply synchronize (i.thenTo (r.allow x)) (j.thenTo (r.allow x)) d _ h
  rintro y (q|equal) h
  · exact q k.grown h
  · subst y; have eq := c.normal.eq (h.symm.normal k.grown.normal)
    have z := congrArg size eq
    have := size_pos (tip x)
    simp only [size] at z
    omega
end Regular
end Starling.BT
-- BT.QuietRay
namespace Starling.BT
def Signal (T : Nat → Nat → Term) :=
  ∀ {m n i j}, ¬FinBT (T m n) → Same (T m n) (T i j) →
  (phase m n).2 = (phase i j).2 ∧ ¬FinBT (T (phase m n).1 (phase m n).2) ∧
  Same (T (phase m n).1 (phase m n).2) (T (phase i j).1 (phase i j).2)
theorem Signal.identify {T} (s : Signal T) {m n i j} (k : ¬FinBT (T m n))
    (p : Same (T m n) (T i j)) : phase m n = phase i j := by
  have aux : ∀ a b c, ¬FinBT (T a c) → Same (T a c) (T b c) → a = b := by
    intro a
    induction a with
    | zero =>
      intro b c h w
      cases b with
      | zero => rfl
      | succ =>
        have e := (s h w).1
        simp [phase] at e
    | succ a ih =>
      intro b c h w
      cases b with
      | zero =>
        have e := (s h w).1
        simp [phase] at e
      | succ b =>
        obtain ⟨_,f,g⟩ := s h w
        exact congrArg Nat.succ (ih b c f g)
  obtain ⟨e,f,r⟩ := s k p
  rw [←e] at r
  exact Prod.ext (aux _ _ _ f r) e
def H : Nat → Term
  | 0 => (sa Kₛ Jₛ)
  | n+1 => (sa Jₛ (H n))
abbrev HPair (m n) := (sa (H m) (H n))
theorem H_chain (n) : Chain (H n) := by
  induction n with
  | zero =>
    exact .base ⟨.succ (.succ .base),by simp[Jₛ]⟩ ⟨.succ (.succ .base),by simp[Jₛ]⟩
  | succ _ ih => exact .more (.succ .base) ih
inductive Score : Nat → Term → Prop where
  | base {t x y a b} : Eval t ((sa (sa s x) y)) → (¬HasHead x) → Eval y ((sa (sa s a) b)) →
      (¬HasHead a) → (¬HasHead b) → Score 0 t
  | succ {n t x y} : Eval t ((sa (sa s x) y)) → Score n x → (¬HasHead y) → Score (n+1) t
theorem Score.finite {n t} (p : Score n t) : FinBT t := by
  induction p with
  | base e h k a b => exact FinBT.eval e (fin_dead h) (FinBT.eval k (fin_dead a) (fin_dead b))
  | succ e _ h i => exact FinBT.eval e i (fin_dead h)
theorem Score.unique {m n x y} (p : Score m x) (q : Score n y) (k : Same x y) : m = n := by
  induction p generalizing n y with
  | base e _ h _ _ =>
    cases q with
    | base => rfl
    | succ g _ d => exact (((k.parts e g).2.symm.dead d) ⟨_,h⟩).elim
  | succ e _ d ih =>
    cases q with
    | base g _ h _ _ => exact (((k.parts e g).2.dead d) ⟨_,h⟩).elim
    | succ g q _ => exact congrArg Nat.succ (ih q (k.parts e g).1)
theorem H_score {w} (p : Wide w) (d : Dull w) (n) : Score n ((sa (H n) w)) := by
  induction n with
  | zero =>
    have v := (p.up Jₛ).up w
    exact .base (h3 _ _) (d (p.up _)) (h2 _ _) (d v) (dull2 p _ (v.up w))
  | succ n ih =>
    exact .succ (h2 _ _) ih (d (p.up _))
theorem H_run (m n) : ∃ t,
    Eval (HPair m n) ((sa (sa s (HPair (phase m n).1 (phase m n).2)) t)) ∧
    Score (phase m n).2 t := by
  cases m with
  | zero =>
    exact ⟨_,h3 _ _,H_score (w := HPair n (n+1)) ((H_chain _).wide.up _) (productDull (H_chain _).wide (H_chain _).wide) (n+1)⟩
  | succ m =>
    exact ⟨_,h2 _ _,H_score ((H_chain _).wide.up _) (productDull (H_chain _).wide (H_chain _).wide) n⟩
theorem H_infinite (m n) : ¬FinBT (HPair m n) := by
  rintro ⟨k,h⟩
  induction k using Nat.strongRecOn generalizing m n with
  | ind _ ih =>
    obtain ⟨_,e,_⟩ := H_run m n
    obtain ⟨_,p,q,_⟩ := h.parts e
    exact ih _ p _ _ q
theorem H_signal : Signal HPair := by
  intro m n i j _ h
  obtain ⟨_,e,k⟩ := H_run m n
  obtain ⟨_,f,l⟩ := H_run i j
  obtain ⟨a,b⟩ := h.parts e f
  exact ⟨k.unique l b,H_infinite _ _,a⟩
def Silent (t : Term) := ∃ m n, t = HPair m n
namespace Silent
theorem shape {t} (p : Silent t) :
    ∃ x y, Eval t ((sa (sa s x) y)) ∧ Silent x ∧ ¬FinBT x ∧ FinBT y := by
  obtain ⟨m,n,rfl⟩ := p
  obtain ⟨_,e,k⟩ := H_run m n
  exact ⟨_,_,e,⟨_,_,rfl⟩,H_infinite _ _,k.finite⟩
theorem closed : Closed Silent := by
  constructor
  · intro _ h _
    obtain ⟨_,_,e,_⟩ := h.shape
    cases e.one_inv
  · intro _ _ _ h e
    obtain ⟨_,_,f,w,_,k⟩ := h.shape
    cases e.unique f
    exact ⟨fun _ => w,fun i => (i k).elim⟩
theorem complete {t u} (p : Silent t) (q : Silent u) (k : Gap t u) : False := by
  obtain ⟨m,n,rfl⟩ := p
  obtain ⟨i,j,rfl⟩ := q
  have z := H_signal.identify k.infinite k.same
  obtain ⟨_,e,h⟩ := H_run m n
  obtain ⟨_,f,_⟩ := H_run i j
  rw [z] at e
  exact k.fail (.two e f (.eq _) ((k.same.parts e f).2.agree h.finite))
end Silent
end Starling.BT
-- BT.Comb
namespace Starling.BT
abbrev R (m n) := (sa (Z m n) s)
inductive Comb (a : Term) : Nat → Term → Prop where
  | zero {t} : (¬HasHead t) → Comb a 0 t
  | more {t b n} : Eval t ((sa (sa s a) b)) → Comb a n b → Comb a (n+1) t
namespace Comb
theorem length {a b m n t u} (p : Comb a m t) (q : Comb b n u) (h : Same t u) : m = n := by
  induction p generalizing n u with
  | zero d =>
    cases q with
    | zero => rfl
    | more e => exact ((h.dead d) ⟨_,e⟩).elim
  | more e _ ih =>
    cases q with
    | zero d => exact ((h.symm.dead d) ⟨_,e⟩).elim
    | more f k => exact congrArg Nat.succ (ih k (h.parts e f).2)
theorem agree {a b m n t u} (p : Comb a m t) (q : Comb b n u) (h : Same t u)
    (k : Agree a b) : Agree t u := by
  cases p.length q h
  induction p generalizing u with
  | zero d => exact .dead d (h.dead d)
  | more e _ ih =>
    cases q with
    | more f l => exact .two e f k (ih (h.parts e f).2 l)
theorem head {a b m n t u} (p : Comb a (m+1) t) (q : Comb b (n+1) u)
    (h : Same t u) : Same a b := by
  cases p with
  | more e =>
    cases q with
    | more f => exact (h.parts e f).1
theorem exists_mul {a} (w : Wide a) (n) : Comb a n ((sa (sa (G n) s) a)) := by
  induction n with
  | zero =>
    apply Comb.zero
    rw [has_wide w]
    have e : Eval ((sa (G 0) s)) ((sa (sa s ((sa Iₛ s))) ((sa s ((sa Iₛ s)))))) := h2 _ _
    rintro (eq|⟨_,eq⟩|⟨_,_,p,t⟩)
    · contradiction
    · cases eq
    · cases p.unique e; exact no_tower_two t
  | succ n ih => exact .more (.push (h1 _ _) (.two _ _)) ih
end Comb
theorem R_wide (m n) : Wide (R m n) := wide_of_ne (by simp [Z]) _
theorem R_run {m n} (l : Live m n) :
    Comb (R (phase m n).1 (phase m n).2) (phase m n).2 (R m n) := by
  cases m with
  | zero => exact .more (.push (z_zero _) (.push (h1 _ _) (.two _ _))) (Comb.exists_mul (R_wide n (n+1)) n)
  | succ m =>
    cases n with
    | zero => simp [Live] at l
    | succ n => exact .more (.push (z_succ _ _) (.push (h1 _ _) (.two _ _))) (Comb.exists_mul (R_wide m (n+1)) n)
theorem R_inf {m n} (l : Live m n) : ¬FinBT (R m n) :=
  fun h => ((extra_iff _ _).mp h) l
theorem R_live {m n} (l : ¬FinBT (R m n)) : Live m n :=
  Classical.byContradiction fun k => l ((extra_iff _ _).mpr k)
theorem positive {m n} (l : Live m n) : ∃ k, (phase m n).2 = k+1 := by
  cases m with
  | zero => exact ⟨_,rfl⟩
  | succ m =>
    cases n with
    | zero => simp [Live] at l
    | succ => exact ⟨_,rfl⟩
theorem Live.progress {m n} (l : Live m n) : Live (phase m n).1 (phase m n).2 := by
  obtain ⟨_,e⟩ := positive l
  exact .inr (by rw [e]; simp)
theorem R_signal : Signal R := by
  intro m n i j h w
  have l := R_live h
  have k := R_live (fun x => h (w.symm.finite x))
  have p := R_run l
  have q := R_run k
  refine ⟨p.length q w,R_inf l.progress,?_⟩
  obtain ⟨_,e⟩ := positive l
  obtain ⟨_,f⟩ := positive k
  generalize (phase m n).1 = a, (phase i j).1 = b at *
  revert p q
  generalize (phase m n).2 = x, (phase i j).2 = y at *
  subst_vars
  exact fun p q => p.head q w
theorem R_agree {m n i j} (l : Live m n) (k : Live i j)
    (h : Same (R m n) (R i j)) : Agree (R m n) (R i j) := by
  have e := R_signal.identify (R_inf l) h
  apply (R_run l).agree (R_run k) h
  rw [e]
  exact .eq _
def Fan (t : Term) := ∃ m n k, Live m n ∧ Comb (R m n) (k+1) t
namespace Fan
theorem start {m n} (l : Live m n) : Fan (R m n) := by
  obtain ⟨k,e⟩ := positive l
  exact ⟨_,_,k,l.progress,e ▸ R_run l⟩
theorem shape {t} (p : Fan t) : ∃ x y, Eval t ((sa (sa s x) y)) ∧ Fan x ∧ ¬FinBT x ∧
    ((¬HasHead y) ∨ (Fan y ∧ ¬FinBT y)) := by
  obtain ⟨_,_,k,l,a⟩ := p
  cases a with
  | more e q =>
    refine ⟨_,_,e,start l,R_inf l,?_⟩
    cases q with
    | zero h => exact .inl h
    | more u r => exact .inr ⟨⟨_,_,_,l,.more u r⟩,fun h => R_inf l ((fin_eval u).mp h).1⟩
theorem closed : Closed Fan := by
  constructor
  · intro _ h _
    obtain ⟨_,_,e,_⟩ := h.shape
    cases e.one_inv
  · intro _ _ _ h e
    obtain ⟨_,_,f,w,_,k⟩ := h.shape
    cases e.unique f
    refine ⟨fun _ => w,fun i => ?_⟩
    rcases k with d|k
    · exact (i (fin_dead d)).elim
    exact k.1
theorem complete {t u} (p : Fan t) (q : Fan u) (g : Gap t u) : False := by
  obtain ⟨_,_,_,h,a⟩ := p
  obtain ⟨_,_,_,l,b⟩ := q
  exact g.fail (a.agree b g.same (R_agree h l (a.head b g.same)))
theorem disjoint {t u} (p : Fan t) (q : Silent u) (h : Same t u) : False := by
  obtain ⟨_,_,e,_,_,a⟩ := p.shape
  obtain ⟨m,n,rfl⟩ := q
  obtain ⟨_,f,b⟩ := H_run m n
  have r := (h.parts e f).2
  rcases a with d|k
  · generalize (phase m n).2 = a at b
    cases b with
    | base j | succ j => exact r.dead d ⟨_,j⟩
  exact k.2 (r.symm.finite b.finite)
end Fan
end Starling.BT
-- BT.Complete
namespace Starling.BT
def Region (t) := Regular t ∨ Silent t ∨ Fan t
theorem region_closed : Closed Region :=
  Regular.closed.either (Silent.closed.either Fan.closed)
theorem no_mark {t} (h : Silent t ∨ Fan t) : ∃ a b, Eval t ((sa (sa s a) b)) ∧ Quiet a := by
  rcases h with p | p
  · obtain ⟨_,_,e,_,w,_⟩ := p.shape
    exact ⟨_,_,e,quietInf w⟩
  obtain ⟨_,_,e,_,w,_⟩ := p.shape
  exact ⟨_,_,e,quietInf w⟩
theorem marked_gap {t u} (a : Regular t) (b : Silent u ∨ Fan u) (h : Gap t u) : False := by
  obtain ⟨_,_,_,x,⟨_,e⟩,_,d,k⟩ := Regular.spot (Silent.closed.either Fan.closed) a b h
  obtain ⟨_,_,f,i⟩ := no_mark d
  exact i x (k.same.parts e f).1.symm
theorem region_gap {t u} (a : Region t) (b : Region u) (h : Gap t u) : False := by
  rcases a with r | k
  · rcases b with q|q
    · exact r.complete q h
    · exact marked_gap r q h
  rcases b with r|k'
  · exact marked_gap r k h.symm
  rcases k with z|z <;> rcases k' with w|w
  · exact z.complete w h
  · exact w.disjoint z h.same.symm
  · exact z.disjoint w h.same
  · exact z.complete w h
abbrev Reaches (t) := Pass (fun _ => True) Region t
theorem hidden {p} (a : Chain p) (e : tip p = Jₛ)
    (k : strict p = false) (h : gate p false = true) : ∃ n, p = H n := by
  induction a with
  | @base x y t u =>
    rw [tip_base u.1] at e
    subst y
    rw [gate_base u.1] at h
    obtain ⟨t,n⟩ := t
    cases t with
    | base => contradiction
    | succ t =>
      cases t with
      | base => simp [strict,Tower.succ (.succ .base)] at k
      | succ t =>
        cases t with
        | base => exact ⟨0,rfl⟩
        | succ t => cases t <;> contradiction
  | @more x y t u ih =>
    rw [tip_more u] at e
    rw [gate_more u] at h
    have d := Bool.and_eq_true_iff.mp h
    cases t with
    | base => contradiction
    | succ t =>
      cases t with
      | base =>
        simp [strict,show ¬Tower y from u.wide] at k
        obtain ⟨n,rfl⟩ := ih e k d.2
        exact ⟨n+1,rfl⟩
      | succ t =>
        have v := d.1
        cases t <;> contradiction
theorem diagonal {p} (a : Chain p) (s : Short (tip p)) : Reaches ((sa p (grow p))) := by
  by_cases k : strict p = true
  · exact .stop (.inl (Stage.regular ⟨a,s,k⟩))
  by_cases f : FinBT ((sa p (grow p)))
  · exact .fin f
  rcases s with e | e
  · have t : Stage (grow p) := by
      refine ⟨a.tall.chain a,?_,?_⟩
      · rw [tip_add a.tall a,e]; exact .inl rfl
      · unfold grow; rw [e]; rfl
    have r := t.regular
    unfold grow at r
    rw [tip_add a.tall a] at r
    exact (cross a t.chain).thenTo (.stop (.inl r))
  have g : gate p (strict (grow p)) = true := Classical.byContradiction fun m =>
    f ((pairVia a (a.tall.chain a)).back fun j => (m j).elim)
  have w : strict p = false := Bool.eq_false_iff.mpr k
  have v : strict (grow p) = false := by
    unfold grow; rw [e]; simp [strict,show ¬Tower p from a.wide,w]
  rw [v] at g
  obtain ⟨n,r⟩ := hidden a e w g
  apply Pass.stop
  right; left
  exact ⟨n,n+1,by unfold grow; rw [e,r]; rfl⟩
theorem pair_reaches {p q} (a : Chain p) (b : Chain q) : Reaches ((sa p q)) := by
  by_cases k : FinBT ((sa p q))
  · exact .fin k
  apply (cross a b).thenTo
  have r : Runs q (tip p) := Classical.byContradiction fun x =>
    k ((chain_iff a b).mpr (fun _ => x))
  have c := a.tall.chain b
  apply (cross b c).thenTo
  have u : Short (tip q) := by
    rcases r.2 with z|z
    · exact z.2
    exact .inl z.2
  have t := diagonal c (by rw [tip_add a.tall b]; exact u)
  unfold grow at t
  rwa [tip_add a.tall b] at t
theorem reaches_form {t} (p : Form t) : Reaches t := by
  induction p with
  | dead h => exact .fin (fin_dead h)
  | zero => exact .fin fin_s
  | one _ ih => exact .one ih
  | two _ _ i j => exact .two (.two _ _) trivial i j
  | pair h k => exact pair_reaches h k
  | extra i j =>
    by_cases h : Live i j
    · exact .stop (.inr (.inr (Fan.start h)))
    exact .fin ((extra_iff _ _).mpr h)
theorem complete {t u} (p : Reaches t) (q : Reaches u) (h : Same t u) : Agree t u := by
  apply Classical.byContradiction
  intro k
  -- Keep the presentation condition on the other side during the first inspection.
  have r : Closed Reaches := by
    constructor
    · intro z c i
      by_cases e : Region ((sa s z))
      · exact .stop (region_closed.one e i)
      exact c.one_inv i e
    intro x y z c e
    by_cases l : Region x
    · exact ⟨fun i => .stop ((region_closed.two l e).1 i),fun i => .stop ((region_closed.two l e).2 i)⟩
    exact ⟨fun i => (c.two_inv e (fun f => i ((fin_eval e).mp f).1) l).2.1,
      fun i => (c.two_inv e (fun f => i ((fin_eval e).mp f).2) l).2.2⟩
  obtain ⟨_,_,a,_,b,j⟩ := p.reach Closed.all r trivial q (Gap.mk h k)
  obtain ⟨_,_,l,_,m,g⟩ := b.reach Closed.all region_closed trivial a j.symm
  exact region_gap l m g
theorem same_iff_sensible {a b} : Same a b ↔ Sensible a b := by
  refine ⟨fun h => ?_,sensible_same⟩
  obtain ⟨_,p,r⟩ := forest a
  obtain ⟨_,q,s⟩ := forest b
  have k := (sensible_same p.join.sensible.symm).trans (h.trans (sensible_same q.join.sensible))
  exact p.join.sensible.trans
    ((complete (reaches_form r) (reaches_form s) k).sensible.trans q.join.symm.sensible)
theorem Same.factor {a b x y} (f : Same a b) (g : Same x y) :
    Join ((sa a x)) ((sa b y)) ↔ Join a b ∧ Join x y :=
  (same_iff_sensible.mp f).iff (same_iff_sensible.mp g)
end Starling.BT
-- BT.Reduce
namespace Starling.BT
abbrev Tests := List (Term × Term)
def Cleared (l : Tests) := ∀ p ∈ l, Join p.1 p.2
end Starling.BT
-- BT.Compare
namespace Starling.BT
noncomputable def decideSame (t u) : Decidable (Same t u) := Classical.propDecidable _
end Starling.BT
-- BT.Productive
namespace Starling.BT
inductive ReachesDead : Term → Prop where
  | here {t} : (¬HasHead t) → ReachesDead t
  | one {x} : ReachesDead x → ReachesDead ((sa s x))
  | left {t x y} : Eval t ((sa (sa s x) y)) → ReachesDead x → ReachesDead t
  | right {t x y} : Eval t ((sa (sa s x) y)) → ReachesDead y → ReachesDead t
def Productive (t) := ¬ReachesDead t
theorem ReachesDead.change {t u} (p : ReachesDead t) (h : Same t u) : ReachesDead u := by
  induction p generalizing u with
  | here d => exact .here (h.dead d)
  | one _ ih =>
    obtain ⟨_,rfl,i⟩ := h.one
    exact .one (ih i)
  | left e _ ih =>
    obtain ⟨_,_,f,i,_⟩ := h.two e
    exact .left f (ih i)
  | right e _ ih =>
    obtain ⟨_,_,f,_,i⟩ := h.two e
    exact .right f (ih i)
theorem Agree.join {t u} (p : Agree t u) (h : Productive t) : Join t u := by
  induction p with
  | eq => exact .refl _
  | dead d => exact (h (.here d)).elim
  | one _ ih => exact (Join.refl _).app (ih fun k => h k.one)
  | two e f _ _ i j =>
    exact (eval_join_iff e f).mpr ⟨i fun k => h (.left e k),j fun k => h (.right e k)⟩
theorem productive_iff {t u} (p : Productive t) : Join t u ↔ Same t u := by
  refine ⟨fun j => sensible_same j.sensible,fun h => ?_⟩
  obtain ⟨_,r,a⟩ := forest t
  obtain ⟨_,s,b⟩ := forest u
  have v := sensible_same r.join.sensible.symm
  have w := h.trans (sensible_same s.join.sensible)
  have q := complete (reaches_form a) (reaches_form b) (v.trans w)
  exact r.join.trans ((q.join fun d => p (d.change v)).trans s.join.symm)
def productiveDecision (t u) (p : Productive t) : Decidable (Join t u) :=
  @decidable_of_iff' _ _ (productive_iff p) (decideSame t u)
theorem context_iff {t u} (p : Same t u) (c : Context) :
    Join (c.fill t) (c.fill u) ↔ Join t u :=
  c.cancel_sensible (same_iff_sensible.mp p)
end Starling.BT
-- BT.Trace
namespace Starling
open BT
theorem BT.Same.mul {a b c d} (p : Same a b) (q : Same c d) :
    Same ((sa a c)) ((sa b d)) :=
  sensible_same ((same_iff_sensible.mp p).app (same_iff_sensible.mp q))
def Return (t : Term) :=
  ∃ x y u, Eval t ((sa (sa s x) y)) ∧ RayPath y u ∧ Same t u
theorem Return.advance {t x y} (l : Return t) (e : Eval t ((sa (sa s x) y))) : Return y := by
  obtain ⟨_,_,_,f,p,r⟩ := l
  cases e.unique f
  obtain ⟨_,_,k,_,b⟩ := r.two e
  cases p with
  | refl => exact ⟨_,_,_,k,.refl _,b⟩
  | cons g q => exact ⟨_,_,_,g,q.trans (.cons k (.refl _)),b⟩
theorem no_pos_return (m n) : ¬ Return (Z (m+1) n) := by
  induction m with
  | zero =>
    rintro ⟨_,_,_,e,p,r⟩
    cases e.unique (z_succ 0 n)
    have h : Ray.Higher n (Z 0 n) := ⟨0,n,rfl,by simp⟩
    obtain ⟨_,_,k,a,_⟩ := r.two (z_succ 0 n)
    obtain ⟨_,lt,rfl⟩ := ((h.path p).advance k).2
    have q := congrArg size ((G_normal _).eq (a.normal (G_normal _)))
    simp only [G_size] at q
    omega
  | succ m ih => exact fun p => ih (p.advance (z_succ _ _))
theorem no_return (t) : ¬ Return t := by
  induction settles t with
  | stop k =>
    rintro ⟨_,_,_,e,_⟩
    exact k _ _ e
  | seed m n =>
    intro p
    cases m with
    | succ => exact no_pos_return _ _ p
    | zero =>
      have q := p.advance (z_zero n)
      cases n with
      | succ => exact no_pos_return _ _ q
      | zero => exact no_pos_return _ _ (q.advance (z_zero 1))
  | more e _ ih => exact fun l => ih (l.advance e)
theorem Trace.tree_clash {f x y z l h u v} (k : Same f h)
    (e : Eval f ((sa (sa s x) y))) (t : Trace y z l) (m : h :: u = l ++ v) : False := by
  obtain ⟨_,_,_,rfl,p,q⟩ := t.bottom
  cases m
  exact no_return _ ⟨_,_,_,e,p,k.trans (sensible_same q.symm.sensible)⟩
theorem Trace.tree_align {f z g w u v} (p : Trace f z u) (q : Trace g w v)
    (k : Same f g) (j : Same z w)
    {a b} (e : u ++ a = v ++ b) : u = v ∧ a = b := by
  induction p generalizing g w v a b with
  | leaf l =>
    cases q with
    | leaf => simp at e; simp [e]
    | node h r _ =>
      rw [List.append_assoc] at e
      exact (Trace.tree_clash (k.symm.trans (sensible_same l.sensible)) h r e).elim
  | node h _ _ hl hr =>
    cases q with
    | leaf l =>
      rw [List.append_assoc] at e
      exact (Trace.tree_clash (k.trans (sensible_same l.sensible)) h ‹_› e.symm).elim
    | node r x y =>
      have s := k.parts h r
      rw [List.append_assoc,List.append_assoc] at e
      obtain ⟨rfl,m⟩ := hl x s.2 j e
      obtain ⟨rfl,n⟩ := hr y (s.1.mul j) (s.2.mul j) m
      exact ⟨rfl,n⟩
end Starling
namespace Starling
open BT
theorem Same.bottom_below {f g z} (k : Same f g) (p : Below ((sa f z)) ((sa g z))) : Join f g := by
  obtain ⟨_,_,u,v,w⟩ := p
  rcases w.cases' with rfl | d
  · exact (k.factor (.refl _ )).mp ⟨_,u,v⟩ |>.1
  obtain ⟨_,_,e⟩ := d.add
  have bad : ∀ {i j m : List Term}, Cuts ((sa f z)) i → Cuts ((sa g z)) j → i ++ m = j → m = [] := by
    intro i j m r s l
    cases r with
    | app a b =>
      cases s with
      | app c d =>
        rw [List.append_assoc] at l
        obtain ⟨_,x⟩ := a.align c l
        exact (b.tree_align d k (.refl _) (x.trans (List.append_nil _).symm)).2
  cases bad (Cuts.of_red u) (Cuts.of_red v) e
theorem BT.Same.bottom {f g z w a} (k : Same f g) (h : Join z w)
    (p : Below ((sa f z)) a) (q : Below ((sa g w)) a) : Join f g := by
  have r := ((Join.refl g).app h).below.trans q
  rcases p.compare r with m | m
  · exact Same.bottom_below k m
  exact (Same.bottom_below k.symm m).symm
theorem BT.Same.lower {f g z w xs ys} (k : Same f g) (h : Join z w)
    (j : Join (wrap xs ((sa f z))) (wrap ys ((sa g w)))) : Join f g :=
  k.bottom h ((wrap_suf _ _).toBelow.trans j.below) (wrap_suf _ _).toBelow
end Starling
-- Lifting
namespace Starling
theorem Red.last_below {f z g w} (r : Red ((sa f z)) ((sa g w))) : Below z w := by
  obtain ⟨v,q,h,k⟩ := Proper.red ⟨f,.here⟩ r
  have a : Suffix v w := by
    cases k with
    | here => exact .here
    | up _ u => exact (Suffix.up _ .here).trans u
  exact q.join.below.trans a.toBelow
theorem not_same_after_split {f z y w g} (h : Join z w)
    (r : Red ((sa f ((sa y w)))) ((sa g z))) : False := by
  have i : Below ((sa y w)) w := r.last_below.trans h.below
  have j : Below w ((sa y w)) := (Suffix.up y .here).toBelow
  exact no_proper_join ⟨y,.here⟩ (j.antisymm i)
end Starling
-- First
namespace Starling
theorem Batch.red {a b} (r : Batch a b) : Red a b := by
  induction r with
  | s => exact .refl _
  | app _ _ i j => exact i.app j
  | split => exact .single (.base _ _ _)
theorem Step.pull {a b x y} (p : Step a b) (e : Eval b ((sa (sa s x) y))) :
    ∃ u v, Eval a ((sa (sa s u) v)) ∧ Red u x ∧ Red v y := by
  obtain ⟨_,g,h⟩ := p.batch.back e
  rcases g.form with rfl | ⟨_,rfl⟩ | ⟨_,_,rfl⟩
  · cases h
  · cases h with
    | app k => cases k
  obtain ⟨_,_,k,q,r⟩ := redTwo h.red _ _ rfl
  cases k
  exact ⟨_,_,g,q,r⟩
def Burst (f z t) := ∃ x y, Eval f ((sa (sa s x) y)) ∧ t = (sa (sa x z) ((sa y z)))
theorem Burst.red {f z t} (p : Burst f z t) : Red ((sa f z)) t := by
  obtain ⟨_,_,e,rfl⟩ := p
  exact (e.red.left _).trans (.single (.base _ _ _))
theorem Burst.unique {f z t u} (p : Burst f z t) (q : Burst f z u) : t = u := by
  obtain ⟨_,_,e,rfl⟩ := p
  obtain ⟨_,_,h,rfl⟩ := q
  cases e.unique h; rfl
def Direct (f z t) := ∃ x y, t = (sa x y) ∧ Red f x ∧ Red z y
theorem Red.first {f z t} (p : Red ((sa f z)) t) :
    Direct f z t ∨ ∃ u, Burst f z u ∧ Red u t := by
  suffices ∀ {a t}, Red a t → ∀ f z, a = (sa f z) → Direct f z t ∨ ∃ u, Burst f z u ∧ Red u t
    from this p _ _ rfl
  clear p
  intro a t q
  induction q with
  | refl => rintro _ _ rfl; exact .inl ⟨_,_,rfl,.refl _,.refl _⟩
  | cons h q ih =>
    rintro f z eq
    cases eq
    cases h with
    | base => exact .inr ⟨_,⟨_,_,.two _ _,rfl⟩,q⟩
    | left _ m =>
      rcases ih _ _ rfl with ⟨x,y,rfl,u,v⟩ | ⟨_,⟨x,y,e,rfl⟩,k⟩
      · exact .inl ⟨_,_,rfl,.cons m u,v⟩
      · obtain ⟨_,_,l,h,j⟩ := Step.pull m e
        exact .inr ⟨_,⟨_,_,l,rfl⟩,((h.left z).app (j.left z)).trans k⟩
    | right _ m =>
      rcases ih _ _ rfl with ⟨x,y,rfl,u,v⟩ | ⟨_,⟨x,y,e,rfl⟩,k⟩
      · exact .inl ⟨_,_,rfl,u,.cons m v⟩
      · exact .inr ⟨_,⟨_,_,e,rfl⟩,
          ((Red.right x (.single m)).app (Red.right y (.single m))).trans k⟩
theorem Direct.other {f z g w t} (d : Direct f z t) (r : Red ((sa g w)) t) : Below w z := by
  obtain ⟨_,_,rfl,_,a⟩ := d
  exact r.last_below.trans a.join.symm.below
theorem Direct.sync {f z g w t} (d : Direct f z t) (r : Red ((sa g w)) t) (j : Join z w) :
    Direct g w t := by
  rcases r.first with h | ⟨_,⟨_,_,_,rfl⟩,k⟩
  · exact h
  · obtain ⟨_,_,rfl,_,m⟩ := d
    exact (not_same_after_split (m.join.symm.trans j) k).elim
def Target (a b t) := Red a t ∧ Red b t
theorem Target.symm {a b t} (p : Target a b t) : Target b a t := ⟨p.2,p.1⟩
def FixedAt (f z v) := ∃ w, Direct f z w ∧ Red v w
theorem FixedAt.both {f z g w} (p : FixedAt f z ((sa g w))) (q : FixedAt g w ((sa f z))) :
    Join f g ∧ Join z w := by
  obtain ⟨_,h,r⟩ := p
  obtain ⟨_,k,l⟩ := q
  have j := (k.other l).antisymm (h.other r)
  have d := h.sync r j
  obtain ⟨_,_,rfl,i,_⟩ := h
  obtain ⟨_,_,e,m,_⟩ := d
  cases e
  exact ⟨⟨_,i,m⟩,j⟩
theorem must_split {f z v} (h : ¬ FixedAt f z v) (j : Join ((sa f z)) v) :
    ∃ x y, Eval f ((sa (sa s x) y)) ∧
      ∀ w, Target ((sa f z)) v w → Red ((sa (sa x z) ((sa y z)))) w := by
  obtain ⟨u,p,q⟩ := j
  rcases p.first with k | ⟨_,⟨x,y,e,rfl⟩,_⟩
  · exact (h ⟨_,k,q⟩).elim
  refine ⟨_,_,e,?_⟩
  intro t r
  rcases r.1.first with k | ⟨_,⟨_,_,e',rfl⟩,m⟩
  · exact (h ⟨_,k,r.2⟩).elim
  cases e.unique e'; exact m
end Starling
-- Top
namespace Starling
open BT
inductive Jump : Term → Term → Prop where
  | root {f x y z} : Eval f ((sa (sa s x) y)) → Jump ((sa (sa x z) ((sa y z)))) ((sa f z))
abbrev Top (t) := Acc Jump t
theorem Jump.red {t u} (p : Jump u t) : Red t u := by
  cases p with
  | root h => exact (h.red.left _).trans (.single (.base _ _ _))
theorem Jump.unique {t u v} (p : Jump u t) (q : Jump v t) : u = v := by
  cases p with
  | root e => cases q with | root h => cases e.unique h; rfl
theorem top_back {t u} (p : Jump u t) (q : Top u) : Top t := by
  constructor
  intro v r
  cases r.unique p; exact q
theorem top_push {f x y z} (e : Eval f ((sa (sa s x) y))) (q : Top ((sa (sa x z) ((sa y z))))) :
    Top ((sa f z)) := top_back (.root e) q
theorem top_stop {f z} (h : Stable f) : Top ((sa f z)) := by
  constructor
  intro u r
  cases r with | root e => exact (h _ _ e).elim
theorem top_head {t} (h : HasHead t) : Top t := by
  obtain ⟨_,e⟩ := h
  induction e with
  | zero => constructor; intro _ j; cases j
  | one => exact top_stop (by intro x y e; cases e)
  | two => exact top_stop (by intro x y e; cases e.one_inv)
  | push e _ _ ih => exact top_push e ih
namespace Top
theorem high {a u v w} (t : Tower a) (p : Wide v) (q : Wide w)
    (d : Dull v) (e : Dull ((sa u v))) : Top ((sa (sa (sa (sa s a) u) v) w)) := by
  induction t generalizing u v with
  | base => exact top_push (h1 _ _) (top_stop (stable_none (d q)))
  | succ t ih =>
    have k := ih (p.up u) e (productDull p (p.up _))
    constructor
    intro b r
    cases r with
    | root h => exact k.inv (.root ((Eval.two _ _).unpush h))
theorem pair {b v w r} (p : Wide v) (q : Wide w) (a : Wide r)
    (d : Dull v) (e : Dull w) : Top ((sa (sa (sa b v) w) r)) := by
  by_cases k : Wide b
  · exact top_stop (stable_none (productDull k p q))
  have t : Tower b := Classical.byContradiction k
  cases t with
  | base => exact top_push (.two _ _) (top_stop (stable_none (d a)))
  | succ t => exact high t q a e (productDull p q)
theorem cold {u v w} (o : Wide u) (p : Wide v) (q : Wide w)
    (d : Dull v) (e : Dull w) : Top ((sa (sa u v) w)) := by
  by_cases h : HasHead ((sa u v))
  · rcases (has_wide p).mp h with rfl | ⟨x,rfl⟩ | ⟨a,b,t,k⟩
    · exact (o .base).elim
    · exact top_push (.two _ _) (cold (fun j => o (.succ j)) q (q.up v)
        e (productDull p q))
    cases k with
    | base => exact top_push (.push t (.two _ _)) (top_stop (stable_none (d q)))
    | succ k =>
      cases k with
      | base => exact top_push (.push t (h1 _ _)) (pair p q (q.up _) d e)
      | succ k =>
        have r := high (u := (sa b v)) (v := q2 b v) k ((p.up _).up _) q (dull2 p _) (dull3 p _)
        constructor
        intro c j
        cases j with
        | root m =>
          exact r.inv (.root ((Eval.two _ _).unpush (t.unpush m)))
  exact top_stop (stable_none h)
termination_by size u
decreasing_by subst_vars; simp only [size]; omega
theorem parts {u v x y} (o : Wide u) (p : Wide v) (e : Eval ((sa u v)) ((sa (sa s x) y))) :
    Wide x ∧ Wide y := by
  rcases e.has_last _ _ rfl _ _ rfl with ⟨rfl,rfl⟩ | ⟨_,rfl,i,_⟩
  · exact ⟨fun h => o (.succ h),p⟩
  have k : Wide x := fun h => p (i h)
  exact ⟨k,k.up _⟩
theorem three {u v w} (o : Wide u) (p : Wide v) (q : Wide w) : Top ((sa (sa u v) w)) := by
  constructor
  intro r j
  cases j with
  | root h =>
    obtain ⟨a,b⟩ := parts o p h
    constructor
    intro t k
    cases k with
    | root i =>
      obtain ⟨l,m⟩ := parts a q i
      exact cold l (q.up _) ((q.up _).up _) (productDull b q) (productDull m (q.up _))
theorem right {f z} (p : Wide z) : Top ((sa f z)) := by
  constructor
  intro r j
  cases j with
  | @root _ x y _ e =>
    by_cases h : Tower x
    · exact top_head ((has_wide (p.up y)).mpr (h.ready _))
    exact three h p (p.up _)
theorem second {f z} (h : ∀ a, f ≠ (sa (sa s a) s)) : Top ((sa f z)) := by
  constructor
  intro r j
  cases j with
  | @root _ x y _ e =>
    by_cases k : y = s
    · subst y; exact (h _ (last_s e)).elim
    exact right (wide_of_ne k _)
theorem nonzero {f z} (p : z ≠ s) : Top ((sa f z)) := by
  constructor
  intro r j
  cases j with
  | @root _ x y _ e =>
    exact second (by intro a k; cases k; contradiction)
end Top
theorem top (t) : Top t := by
  cases t with
  | S => exact top_head ⟨_,.zero⟩
  | app f z =>
    constructor
    intro u j
    cases j
    exact Top.nonzero (by simp)
theorem jump_wf : WellFounded Jump := ⟨top⟩
end Starling
-- Row.Edge
namespace Starling.Row
open BT
inductive Tree (stop : Term → Term → Prop) : Term → Term → Prop where
  | leaf {f z} : Stable f → Tree stop f z
  | cut {f z} : stop f z → Tree stop f z
  | fork {f x y z} : Eval f ((sa (sa s x) y)) → Tree stop y z →
      Tree stop ((sa x z)) ((sa y z)) → Tree stop f z
variable {R : Term → Term → Prop}
theorem Tree.mono {f z} {Q : Term → Term → Prop} (p : Tree R f z)
    (h : ∀ a b, R a b → Q a b) : Tree Q f z := by
  induction p with
  | leaf e => exact .leaf e
  | cut c => exact .cut (h _ _ c)
  | fork e _ _ a b => exact .fork e a b
def Blank (R : Term → Term → Prop) (f : Term) := ∀ ⦃z⦄, Wide z → Tree R f z
theorem deadWide {x} (d : ¬ HasHead x) : Wide x := by
  intro t
  cases t with
  | base => exact d ⟨_,.zero⟩
  | succ => exact d ⟨_,.one _⟩
theorem dullWide {x} (d : Dull x) : Wide x := by
  intro t
  apply d (no_tower_two (x := s) (y := s))
  cases t with
  | base => exact ⟨_,.one _⟩
  | succ => exact ⟨_,.two _ _⟩
theorem Tree.dead {x y} (h : ¬HasHead x) : Tree R x y := .leaf (stable_none h)
theorem Tree.dull {x y z} (d : Dull x) (w : Wide y) : Tree R ((sa x y)) z := .dead (d w)
theorem Tree.zero (x) : Tree R OMA.S_s_combinator_word_problem.STerm.S x := .leaf (by intro a b e; cases e)
theorem Tree.one (x y) : Tree R ((sa OMA.S_s_combinator_word_problem.STerm.S x)) y :=
  .leaf (by intro a b e; cases e.one_inv)
theorem shuttle {a u v} (t : Tower a) (v' : Wide v)
    (d : Dull v) (e : ¬ HasHead ((sa u v))) :
    ∃ x y, Eval ((sa (sa (sa s a) u) v)) ((sa (sa s x) y)) ∧ Dull x ∧ ¬ HasHead y := by
  induction t generalizing u v with
  | base => exact ⟨_,_,h1 _ _,d,e⟩
  | succ t ih =>
    obtain ⟨_,_,p,i,j⟩ := ih (v'.up _) (deadDull e) (d (v'.up _))
    exact ⟨_,_,.push (.two _ _) p,i,j⟩
theorem late {a b c x} (p : Eval a ((sa (sa s ((sa s ((sa s ((sa s c))))))) b))) (t : Tower c)
    (w : Wide x) : ∃ u v, Eval ((sa a x)) ((sa (sa s u) v)) ∧ Dull u ∧ ¬HasHead v := by
  obtain ⟨_,_,q,i,j⟩ := shuttle (u := q2 b x) t (((w.up _).up _).up _)
    (dull3 w b) (dead4 w b)
  exact ⟨_,_,.push p (.push (.two _ _) (.push (.two _ _) q)),i,j⟩
inductive Mode (R : Term → Term → Prop) (b x y : Term) : Prop where
  | done : Tree R ((sa b x)) y → Mode R b x y
  | one {a} : b = (sa s a) → Mode R b x y
  | two {c} : Eval b ((sa (sa s s) c)) → Mode R b x y
  | three {c} : Eval b ((sa (sa s Iₛ) c)) → Mode R b x y
  | four {c} : Eval b ((sa (sa s Jₛ) c)) → Mode R b x y
theorem mode (R b) {x y} (w : Wide x) (u : Wide y) : Mode R b x y := by
  by_cases h : HasHead ((sa b x))
  · rcases (has_wide w).mp h with rfl | ⟨_,rfl⟩ | ⟨_,_,e,t⟩
    · exact .done (.one _ _)
    · exact .one rfl
    cases t with
    | base => exact .two e
    | succ t =>
      cases t with
      | base => exact .three e
      | succ t =>
        cases t with
        | base => exact .four e
        | succ t =>
          obtain ⟨_,_,r,d,m⟩ := late e t w
          exact .done (.fork r (.dead m) (.dull d u))
  exact .done (.dead h)
theorem Tree.F {a x y} (p : Tree R x y) (q : Tree R ((sa a y)) ((sa x y))) :
    Tree R ((sa (sa s a) x)) y := .fork (.two _ _) p q
theorem Tree.I {b c x y} (e : Eval b ((sa (sa s s) c))) (p : Tree R ((sa c x)) y)
    (q : Tree R ((sa x y)) ((sa (sa c x) y))) : Tree R ((sa b x)) y :=
  .fork (.push e (.two _ _)) p q
theorem Tree.J {b c x y} (e : Eval b ((sa (sa s Iₛ) c))) (p : Tree R (q2 c x) y)
    (q : Tree R ((sa (sa c x) y)) ((sa (q2 c x) y))) : Tree R ((sa b x)) y :=
  .fork (.push e (h1 _ _)) p q
theorem Tree.K {b c x y} (e : Eval b ((sa (sa s Jₛ) c))) (w : Wide x) (v : Wide y)
    (p : Tree R (q3 c x) y) : Tree R ((sa b x)) y :=
  .fork (.push e (h2 _ _)) p (.dull (dull2 w _) v)
theorem branch {f z} (ok : ∀ i j, Tree R (Z i j) z) (p : ¬Tree R f z) :
    ∃ t a b, RayPath f t ∧ Eval t ((sa (sa s a) b)) ∧ ¬ R t z ∧ ¬ Tree R ((sa a z)) ((sa b z)) := by
  induction settles f with
  | seed => exact (p (ok _ _)).elim
  | stop k => exact (p (.leaf k)).elim
  | @more t a b e r ih =>
    by_cases q : Tree R b z
    · exact ⟨_,_,_,.refl _,e,fun h => p (.cut h),fun h => p (.fork e q h)⟩
    obtain ⟨_,_,_,l,h⟩ := ih q
    exact ⟨_,_,_,.cons e l,h⟩
end Starling.Row
-- Row.Dead
namespace Starling.Row
open BT
variable {R : Term → Term → Prop}
def Zero (R : Term → Term → Prop) (x : Term) :=
  ∀ ⦃n⦄, ¬HasHead n → Tree R x n
def Power (R : Term → Term → Prop) (x : Term) :=
  ∀ b, Zero R ((sa b x))
theorem vacant {m n} (a : ¬HasHead m) (b : ¬HasHead n) (c) :
    Blank R ((sa (sa c m) n)) := by
  intro y w
  by_cases k : Wide c
  · exact .dull (productDull k (deadWide a)) (deadWide b)
  have t : Tower c := Classical.byContradiction k
  cases t with
  | base => exact .F (.dead b) (.dead (none_app a _))
  | succ t =>
    obtain ⟨_,_,e,d,p⟩ := shuttle t (deadWide b) (deadDull b) (none_app a _)
    exact .fork e (.dead p) (.dull d w)
theorem deadPower {m} (a : ¬ HasHead m) (b : Term) {n} (d : ¬HasHead n) : Tree R ((sa b m)) n := by
  have x := deadWide a
  have y := deadWide d
  cases mode R b x y with
  | done h => exact h
  | one e =>
    subst b
    exact .F (.dead a) (deadPower d _ (none_app a _))
  | two e => exact .I e (deadPower a _ d) (.dead (none_app a _))
  | three e => exact .J e (.dead (none_app a _)) (vacant a d _ (y.up _))
  | four e => exact .K e x y (vacant a (none_app a _) _ y)
termination_by size b
decreasing_by
  · subst_vars; simp [size]
  · have := (ss_info e _ rfl).1
    omega
theorem dullPower {x} (a : Dull x) (q : Zero R x) : Power R x := by
  intro b
  induction b using (show WellFounded TowerDown from ⟨towerDown_acc⟩).induction with
  | h b ih =>
    intro n p
    have w := dullWide a
    have v := deadWide p
    cases mode R b w v with
    | done h => exact h
    | one e => subst b; exact .F (q p) (deadPower p _ (a v))
    | two e => exact .I e (ih _ (.step e .base) p) (.dead (a v))
    | three e => exact .J e (.dead (a (w.up _))) (deadPower p _ (none_app (a (w.up _)) _))
    | four e => exact .K e w v (deadPower (a (w.up _)) _ p)
theorem endDead {n} (p : ¬HasHead n) (c) : Zero R ((sa c n)) := fun _ d => deadPower p c d
theorem powerRight {m y} (p : ¬HasHead m) (v : Wide y) (q : Power R y) (b) :
    Tree R ((sa b m)) y := by
  induction b using (show WellFounded TowerDown from ⟨towerDown_acc⟩).induction with
  | h b ih =>
    have w := deadWide p
    cases mode R b w v with
    | done h => exact h
    | one e => subst b; exact .F (.dead p) (q _ (none_app p _))
    | two e => exact .I e (ih _ (.step e .base)) (.dead (none_app p _))
    | three e => exact .J e (.dead (none_app p _)) (q _ (none_app (none_app p _) _))
    | four e => exact .K e w v (vacant p (none_app p _) _ v)
theorem towerZero {m v u} (p : ¬HasHead m) (t : Tower v) (w : Wide u)
    (q : Zero R u) : Zero R ((sa (sa v m) u)) := by
  intro n d
  have y := deadWide d
  cases t with
  | base => exact .F (q d) (.dead (none_app p _))
  | succ t =>
    cases t with
    | base => exact .I (.two _ _) (.dead (none_app p _)) (deadPower d _ (none_app (none_app p _) _))
    | succ t =>
      cases t with
      | base => exact .J (.two _ _) (endDead (none_app p _) _ d) (.dead (none_app (none_app p _) _))
      | succ t =>
        cases t with
        | base => exact .K (.two _ _) w y (.dead (none_app (none_app p _) _))
        | succ t =>
          obtain ⟨_,_,e,j,k⟩ := late (b := m) (.two _ _) t w
          exact .fork e (.dead k) (.dull j y)
theorem towerPower {m v} (p : ¬HasHead m) (t : Tower v) : Power R ((sa v m)) := by
  have w := (deadWide p).up v
  intro b
  induction b using (show WellFounded TowerDown from ⟨towerDown_acc⟩).induction with
  | h b ih =>
    intro n d
    have u := deadWide d
    cases mode R b w u with
    | done h => exact h
    | one e =>
      subst b
      exact .F (endDead p _ d) (powerRight d (u.up _)
        (dullPower (productDull w u) (endDead d _)) _)
    | two e => exact .I e (ih _ (.step e .base) d) (vacant p d _ (u.up _))
    | three e =>
      have q := towerZero p t (w.up _) (ih _ (.step e (.succ .base)))
      exact .J e (q d) (powerRight d (u.up _)
        (dullPower (productDull ((w.up _).up _) u) (endDead d _)) _)
    | four e =>
      have q := towerZero p t (w.up _) (ih _ (.step e (.succ (.succ .base))))
      exact .K e w u (dullPower (dull2 w _) q _ d)
theorem powerMul {m} (d : ¬HasHead m) (v) : Power R ((sa v m)) := by
  by_cases h : Tower v
  · exact towerPower d h
  exact dullPower (productDull h (deadWide d)) (endDead d _)
theorem deadBase {n} (ok : ∀ i j, Tree R (Z i j) n) (d : ¬ HasHead n) (f) :
    Tree R f n := by
  apply Classical.byContradiction
  intro p
  obtain ⟨_,b,v,_,_,_,q⟩ := branch ok p
  exact q (powerRight d ((deadWide d).up _) (powerMul d v) b)
end Starling.Row
-- Row.Tail
namespace Starling.Row
open BT
inductive Pass : Term → Prop where
  | one (a) : Pass ((sa s a))
  | next {t u} : Eval t ((sa (sa s s) u)) → Pass u → Pass t
theorem Pass.path {a} (p : Pass a) (z) : RayPath ((sa a z)) z := by
  induction p with
  | one => exact .cons (.two _ _) (.refl _)
  | next e _ ih => exact .cons (.push e (.two _ _)) ih
theorem Pass.ne {a} (p : Pass a) : a ≠ s := by
  rintro rfl
  cases p with | next e => cases e
theorem tallPass {a} (t : Tall a) : Pass a := by
  rcases t with ⟨h,n⟩
  cases h with
  | base => contradiction
  | succ => exact .one _
inductive Gate : Term → Term → Prop where
  | zach (m n z) : Gate (Z m n) z
  | back {f x y z} : Eval f ((sa (sa s x) y)) → Pass x → Pass y → RayPath z f → Gate f z
def Away (f : Term) := ∀ ⦃t⦄, RayPath f t → Wide t
theorem Away.wide {f} (h : Away f) : Wide f := h (.refl _)
theorem Away.dead {t} (h : ¬ HasHead t) : Away t := by
  intro u p
  cases p with
  | refl => exact deadWide h
  | cons h' => exact (h ⟨_,h'⟩).elim
theorem Away.one {z} (w : Wide z) : Away ((sa s z)) := by
  intro u p
  cases p with
  | refl => exact w.up _
  | cons h => cases h.one_inv
theorem Away.back {f x y} (e : Eval f ((sa (sa s x) y))) (p : Away y) : Away f := by
  intro t r
  cases r with
  | refl => exact fun g => g.no_eval2 e
  | cons h q => cases h.unique e; exact p q
theorem suffixHead {t u} (p : Eval t u) :
    ∀ x y, u = (sa (sa s x) y) → ∀ g z, t = (sa g z) → Suffix z y := by
  induction p with
  | zero | one => simp
  | two => rintro _ _ h _ _ r; cases r; cases h; exact .here
  | push _ _ _ ih =>
    rintro _ _ h _ _ r
    cases r
    exact (Suffix.up _ .here).trans (ih _ _ h _ _ rfl)
theorem via {z f t} (k : Suffix z f) (p : RayPath f t) :
    RayPath z t ∨ ∃ a b, t = (sa a b) ∧ Suffix z b := by
  induction p with
  | refl =>
    cases k with
    | here => exact .inl (.refl _)
    | up _ h => exact .inr ⟨_,_,rfl,h⟩
  | cons e _ ih =>
    cases k with
    | here => exact .inl (.cons e ‹_›)
    | up _ h => exact ih (h.trans (suffixHead e _ _ rfl _ _ rfl))
theorem wideUp {z t} (k : Suffix z t) (w : Wide z) : Wide t := by
  induction k with
  | here => exact w
  | up _ _ ih => exact ih.up _
theorem Away.up {z} (p : Away z) (f) : Away ((sa f z)) := by
  intro t h
  rcases via (.up _ .here) h with q|⟨_,_,rfl,k⟩
  · exact p q
  exact (wideUp k p.wide).up _
theorem viaTall {z f t a b} (w : Wide z) (p : RayPath ((sa f z)) t)
    (e : Eval t ((sa (sa s a) b))) (k : Tower b) : RayPath z t := by
  rcases via (.up _ .here) p with q|⟨_,_,rfl,h⟩
  · exact q
  exact (wideUp (h.trans (suffixHead e _ _ rfl _ _ rfl)) w k).elim
end Starling.Row
-- Row.Shield
namespace Starling.Row
open BT
class WithZ (R : Term → Term → Prop) : Prop where
  stop : ∀ i j z, R (Z i j) z
instance : WithZ Gate := ⟨Gate.zach⟩
variable {R : Term → Term → Prop} [WithZ R]
theorem escape {f z} (p : ¬ Tree R f z) :
    ∃ t a b, RayPath f t ∧ Eval t ((sa (sa s a) b)) ∧ ¬ R t z ∧ ¬ Tree R ((sa a z)) ((sa b z)) :=
  branch (fun _ _ => .cut (WithZ.stop _ _ _)) p
theorem onDead {n} (d : ¬HasHead n) (f) : Tree R f n :=
  deadBase (fun _ _ => .cut (WithZ.stop _ _ _)) d f
theorem onDull {x y b} (d : Dull x) (v : Wide y)
    (p : ¬Tree R ((sa b x)) y) : Pass b ∧ ¬Tree R x y := by
  have w := dullWide d
  induction b using (show WellFounded TowerDown from ⟨towerDown_acc⟩).induction with
  | h b ih =>
    cases mode R b w v with
    | done h => exact (p h).elim
    | one e => subst b; exact ⟨.one _,fun h => p (.F h (onDead (d v) _))⟩
    | two e =>
      obtain ⟨a,r⟩ := ih _ (.step e .base) (fun u => p (.I e u (.dead (d v))))
      exact ⟨.next e a,r⟩
    | three e => exact (p (.J e (.dead (d (w.up _))) (onDead (none_app (d (w.up _)) _) _))).elim
    | @four c e =>
      apply False.elim
      apply p
      apply Tree.K e w v
      have m := d (w.up c)
      by_cases h : Tower c
      · cases h with
        | base => exact .F (.dead m) (.dead (d v))
        | succ t =>
          obtain ⟨_,_,a,b,k⟩ := shuttle t ((w.up _).up _) (deadDull m) (d ((w.up _).up _))
          exact .fork a (.dead k) (.dull b v)
      exact .dull (productDull h w) ((w.up _).up _)
theorem dullBlank {x} (d : Dull x) (r : Blank R x) (b) : Blank R ((sa b x)) := by
  intro y v
  exact Classical.byContradiction fun p => (onDull d v p).2 (r v)
structure Shield (R : Term → Term → Prop) (x : Term) : Prop where
  wide : Wide x
  away : ∀ ⦃v⦄, Wide v → Away ((sa x v))
  blank : ∀ ⦃v⦄, Wide v → Blank R ((sa x v))
omit [WithZ R] in
theorem Shield.dull {x} (d : Dull x) : Shield R x :=
  ⟨dullWide d,fun _ w => Away.dead (d w), fun _ w _ _ => .dead (d w)⟩
theorem Shield.more {x y f} (e : Eval f ((sa (sa s x) y))) (t : Tower x)
    (a : Shield R y) : Shield R f := by
  have k : ∀ ⦃z⦄, Wide z → ∃ u v, Eval ((sa f z)) ((sa (sa s u) v)) ∧
      Dull v ∧ Away v ∧ Blank R v := by
    intro z w
    have d := productDull a.wide w
    have v := w.up y
    cases t with
    | base => exact ⟨_,_,.push e (.two _ _),d,a.away w,a.blank w⟩
    | succ t =>
      cases t with
      | base => exact ⟨_,_,.push e (h1 _ _),dull2 w _,(a.away w).up _,dullBlank d (a.blank w) _⟩
      | succ t =>
        cases t with
        | base =>
          have j : ¬HasHead (q3 y z) := d (v.up _)
          exact ⟨_,_,.push e (h2 _ _),deadDull j,.dead j,fun _ _ => .dead j⟩
        | succ t =>
          obtain ⟨_,_,q,_,h⟩ := late e t w
          exact ⟨_,_,q,deadDull h,.dead h,fun _ _ => .dead h⟩
  refine ⟨fun h => h.no_eval2 e,?_,?_⟩
  · intro _ w
    obtain ⟨_,_,p,_,h,_⟩ := k w
    exact .back p h
  · intro _ w _ v
    obtain ⟨_,_,p,d,_,b⟩ := k w
    exact .fork p (b v) (onDead (d v) _)
theorem Shield.up {z} (h : Shield R z) {b} (t : Tall b) : Shield R ((sa b z)) := by
  obtain ⟨t,n⟩ := t
  cases t with
  | base => contradiction
  | succ a => exact .more (.two _ _) a h
theorem Shield.rise {f u} (p : RayPath f u) (h : Shield R u) : Shield R f := by
  induction p with
  | refl => exact h
  | @cons f x y _ e _ ih =>
    by_cases t : Tower x
    · exact .more e t (ih h)
    apply Shield.dull
    intro z w k
    rcases (has_wide w).mp k with rfl|⟨_,rfl⟩|⟨_,_,j,b⟩
    · cases e
    · cases e.one_inv
    cases e.unique j
    exact t b
omit [WithZ R] in
theorem Shield.tail {z b} (d : Shield R z) (p : ¬ Away ((sa b z))) : Pass b := by
  induction b using (show WellFounded TowerDown from ⟨towerDown_acc⟩).induction with
  | h b ih =>
    by_cases head : HasHead ((sa b z))
    · rcases (has_wide d.wide).mp head with rfl | ⟨_,rfl⟩ | ⟨_,_,e,t⟩
      · exact (p (.one d.wide)).elim
      · exact .one _
      cases t with
      | base => exact .next e (ih _ (.step e .base) (fun h => p (.back (.push e (.two _ _)) h)))
      | succ t =>
        cases t with
        | base => exact (p (.back (.push e (h1 _ _)) (d.away (d.wide.up _)))).elim
        | succ t =>
          cases t with
          | base => exact (p (.back (.push e (h2 _ _)) ((d.away (d.wide.up _)).up _))).elim
          | succ t =>
            obtain ⟨_,_,q,_,k⟩ := late e t d.wide
            exact (p (.back q (.dead k))).elim
    exact (p (.dead head)).elim
theorem Shield.carry {x b y} (d : Shield R x) (v : Wide y)
    (all : ∀ {w}, Wide w → ∀ g, Tree R g ((sa x w)))
    (p : ¬Tree R ((sa b x)) y) : Pass b ∧ ¬Tree R x y := by
  have w := d.wide
  induction b using (show WellFounded TowerDown from ⟨towerDown_acc⟩).induction with
  | h b ih =>
    cases mode R b w v with
    | done h => exact (p h).elim
    | one e => subst b; exact ⟨.one _,fun h => p (.F h (all v _))⟩
    | two e =>
      obtain ⟨a,r⟩ := ih _ (.step e .base) (fun u => p (.I e u (d.blank v (v.up _))))
      exact ⟨.next e a,r⟩
    | three e => exact (p (.J e (d.blank (w.up _) v) (onDead (dull2 w _ v) _))).elim
    | four e => exact (p (.K e w v (dullBlank (dull2 w _) (d.blank (w.up _)) _ v))).elim
end Starling.Row
-- Row.Finite
namespace Starling.Row
open BT
abbrev Good := Tree Gate
theorem awayEscape {f z} (a : Away f) (p : ¬Good f z) :
    ∃ x y, Wide y ∧ ¬Good ((sa x z)) ((sa y z)) := by
  obtain ⟨_,_,_,q,e,_,k⟩ := escape p
  exact ⟨_,_,a (q.trans (.cons e (.refl _))),k⟩
theorem dullEscape {f z} (a : Away f) (d : Dull z) (p : ¬Good f z) :
    (¬ RayPath z f) ∧ ∃ b, Wide b ∧ Pass b ∧ ¬ Good z ((sa b z)) := by
  obtain ⟨t,x,b,r,e,n,k⟩ := escape p
  have v := dullWide d
  have w := a (r.trans (.cons e (.refl _)))
  obtain ⟨i,l⟩ := onDull d (v.up _) k
  obtain ⟨_,_,_,_,_,_,h⟩ := escape l
  have m := productDull w v
  have q := (onDull m ((v.up _).up _) h).2
  have j := (onDull d ((v.up _).up _) q).1
  exact ⟨fun u => n (.back e i j (u.trans r)),b,w,j,l⟩
theorem awayBase {z} (a : Away z) (f) : Good f z := by
  apply Classical.byContradiction
  intro p
  obtain ⟨_,x,b,_,_,_,q⟩ := escape p
  obtain ⟨_,_,v,k⟩ := awayEscape (a.up x) q
  obtain ⟨_,w,h,l,r⟩ := dullEscape ((a.up b).up _) (productDull v (a.wide.up _)) k
  exact (dullEscape ((a.up b).up _) (productDull h ((a.wide.up _).up _)) r).1 (l.path _)
theorem shieldEscape {f z} (d : Shield Gate z) (p : ¬Good f z) :
    (¬ RayPath z f) ∧ ∃ b, Pass b ∧ Shield Gate ((sa b z)) ∧ ¬ Good z ((sa b z)) := by
  obtain ⟨t,x,b,r,e,n,k⟩ := escape p
  obtain ⟨i,l⟩ := d.carry (d.wide.up _) (fun w => awayBase (d.away w)) k
  have j := d.tail (b := b) fun h => l (awayBase h _)
  refine ⟨fun u => n (.back e i j (u.trans r)),b,j,?_,l⟩
  by_cases t : Tower b
  · exact d.up ⟨t,j.ne⟩
  exact .dull (productDull t d.wide)
theorem shieldBase {z} (d : Shield Gate z) (f) : Good f z := by
  apply Classical.byContradiction
  intro p
  obtain ⟨_,_,l,h,r⟩ := shieldEscape d p
  exact (shieldEscape h r).1 (l.path _)
theorem tallEscape {f z} (w : Wide z) (p : ¬Good f z) :
    ∃ t a b, RayPath f t ∧ Eval t ((sa (sa s a) b)) ∧ ¬Gate t z ∧
      Tall b ∧ ¬Good ((sa a z)) ((sa b z)) := by
  obtain ⟨_,_,b,r,e,n,k⟩ := escape p
  refine ⟨_,_,_,r,e,n,⟨?_,?_⟩,k⟩
  · exact Classical.byContradiction fun d => k (shieldBase (.dull (productDull d w)) _)
  · rintro rfl
    exact k (awayBase (.one w) _)
theorem wideBase {z} (w : Wide z) (f) : Good f z := by
  apply Classical.byContradiction
  intro p
  obtain ⟨_,_,_,_,_,_,b,q⟩ := tallEscape w p
  obtain ⟨u,x,_,r,e,n,t,k⟩ := tallEscape (w.up _) q
  have a := viaTall w r e t.1
  have h : Tower x := by
    apply Classical.byContradiction
    intro d
    have m : Dull u := by
      intro _ v l
      rcases (has_wide v).mp l with rfl|⟨_,rfl⟩|⟨_,_,j,b⟩
      · cases e
      · cases e.one_inv
      cases j.unique e
      exact d b
    exact p (shieldBase (Shield.rise a (.dull m)) _)
  cases h with
  | base => exact k (.one _ _)
  | succ => exact n (.back e (.one _) (tallPass t) (((tallPass b).path _).trans a))
theorem towerEscape {f z} (p : ¬Good f z) :
    ∃ t a, RayPath f t ∧ Eval t ((sa (sa s a) s)) ∧ ¬Good ((sa a z)) ((sa s z)) := by
  obtain ⟨_,_,b,r,e,_,k⟩ := escape p
  by_cases h : b = s
  · subst b; exact ⟨_,_,r,e,k⟩
  exact (k (wideBase (wide_of_ne h _) _)).elim
theorem lowPath {t u} (k : Ray.Low t) (p : RayPath t u) : Ray.Low u := by
  induction p with
  | refl => exact k
  | cons e _ ih => exact ih (k.tail e)
theorem tallBase {z} (h : Tall z) (f) : Good f z := by
  apply Classical.byContradiction
  intro p
  obtain ⟨_,_,_,_,k⟩ := towerEscape p
  obtain ⟨_,_,r,e,_⟩ := towerEscape k
  exact ((lowPath ((Ray.tower_low h.1 h.2).up _) r).tail e).ne rfl
theorem finite (f z) : Good f z := by
  by_cases w : Wide z
  · exact wideBase w _
  by_cases k : z = s
  · subst z
    apply Classical.byContradiction
    intro p
    obtain ⟨_,_,_,_,h⟩ := towerEscape p
    exact h (tallBase ⟨.succ .base,by simp⟩ _)
  exact tallBase ⟨Classical.byContradiction w,k⟩ _
end Starling.Row
-- Row.Shape
namespace Starling.Row
open BT
def Nonzero (t) := ¬ RayPath t s
structure Inner (t : Term) : Prop where
  nz : Nonzero t
  out : ¬Pass t
theorem Nonzero.ne {t} (h : Nonzero t) : t ≠ s := by
  rintro rfl
  exact h (.refl _)
theorem Nonzero.up {t} (h : Nonzero t) (f) : Nonzero ((sa f t)) := by
  intro l
  rcases via (.up _ .here) l with k|⟨_,_,e,_⟩
  · exact h k
  cases e
theorem Nonzero.back {t a b} (e : Eval t ((sa (sa s a) b))) (h : Nonzero b) : Nonzero t := by
  intro p
  cases p with
  | refl => cases e
  | cons j k => cases j.unique e; exact h k
theorem Nonzero.tail {t u} (h : Nonzero t) (p : RayPath t u) : Nonzero u :=
  fun q => h (p.trans q)
theorem Pass.finish {t} (p : Pass t) : Finishes t := by
  induction p with
  | one => exact .one _
  | next e _ ih => exact .more e ih
theorem Pass.nz {t} (p : Pass t) : Nonzero t := by
  induction p with
  | one =>
    intro h
    cases h with | cons e => cases e.one_inv
  | next e _ ih => exact .back e ih
theorem Inner.wide {t} (p : Inner t) : Wide t := by
  intro k
  exact p.out (tallPass ⟨k,p.nz.ne⟩)
theorem Inner.up {t f} (h : Inner t) (a : f ≠ s) : Inner ((sa f t)) := by
  refine ⟨h.nz.up _,?_⟩
  intro p
  cases p with
  | one => contradiction
  | next e k =>
    obtain ⟨_,rfl⟩ := (ss_info e _ rfl).2 _ _ rfl h.nz.ne
    exact h.out k
theorem Inner.back {t a b} (e : Eval t ((sa (sa s a) b)))
    (h : Nonzero b) (p : a ≠ s ∨ ¬Pass b) : Inner t := by
  refine ⟨.back e h,?_⟩
  intro u
  cases u with
  | one => cases e.one_inv
  | next f k =>
    cases f.unique e
    exact p.elim (fun n => n rfl) (fun n => n k)
theorem Inner.rise {u t} (k : RayPath t u) (h : Inner u) : Inner t := by
  induction k with
  | refl => exact h
  | cons e _ ih => exact .back e (ih h).nz (.inr (ih h).out)
theorem Inner.pair {x y t} (e : Eval t ((sa (sa s x) y))) (p : Pass x) (q : Pass y) :
    Inner t := .back e q.nz (.inl p.ne)
theorem Chain_inner {t} (p : Chain t) : Inner t := by
  induction p with
  | base h k => exact .pair (.two _ _) (tallPass h) (tallPass k)
  | more _ _ ih => exact .back (.two _ _) ih.nz (.inr ih.out)
theorem Inner.next {f z x y} (p : Inner f) (q : Inner z)
    (e : Eval ((sa f z)) ((sa (sa s x) y))) : ∃ a b, y = (sa a b) ∧ Inner a ∧ Inner b := by
  suffices ∀ {u v}, Eval u v → ∀ {f z x y}, u = (sa f z) → v = (sa (sa s x) y) →
      Inner f → Inner z → ∃ a b, y = (sa a b) ∧ Inner a ∧ Inner b from
    this e rfl rfl p q
  clear f z x y e p q
  intro u v e
  induction e with
  | zero | one => intro _ _ _ _ _ h; cases h
  | two => rintro _ _ _ _ h _ i _; cases h; exact (i.out (.one _)).elim
  | @push f a b z _ r t _ ih =>
    rintro _ _ _ _ h g p q
    cases h
    have d := p.nz.tail (.cons r (.refl _))
    by_cases n : a = s
    · subst a
      cases t.two_inv.symm.trans g
      exact ⟨_,_,rfl,⟨d,fun k => p.out (.next r k)⟩,q⟩
    exact ih rfl g (q.up n) (q.up d.ne)
theorem Inner.product {f z} (p : Inner f) (q : Inner z) : ¬ Finishes ((sa f z)) := by
  suffices ∀ {t}, Finishes t → ∀ {f z}, t = (sa f z) → Inner f → Inner z → False from
    fun k => this k rfl p q
  intro t k
  induction k with
  | zero => intro _ _ e; cases e
  | one => rintro _ _ e h _; cases e; exact h.nz.ne rfl
  | more e _ ih =>
    rintro _ _ rfl i j
    obtain ⟨_,_,r,a,b⟩ := i.next j e
    exact ih r a b
theorem finishPath {t u} (p : RayPath t u) (k : Finishes u) : Finishes t := by
  induction p with
  | refl => exact k
  | cons e _ ih => exact .more e (ih k)
theorem foreverWide {t} (h : ¬ Finishes t) : Wide t := by
  intro q
  cases q with
  | base => exact h .zero
  | succ => exact h (.one _)
end Starling.Row
-- Row.Residue
namespace Starling.Row
open BT
def Seed (f _ : Term) := ∃ i j, f = Z i j
instance : WithZ Seed := ⟨fun _ _ _ => ⟨_,_,rfl⟩⟩
abbrev Quiet := Tree Seed
variable {C : Term → Term → Prop} [WithZ C]
theorem blankBase {x} (d : Dull x) (q : Blank C x) (f) : Tree C f x := by
  apply Classical.byContradiction
  intro p
  obtain ⟨_,_,_,_,_,_,u⟩ := escape p
  exact u (dullBlank d q _ ((dullWide d).up _))
theorem shieldCarry {x b y} (d : Shield C x) (v : Wide y)
    (p : ¬Tree C ((sa b x)) y) : Pass b ∧ ¬Tree C x y :=
  d.carry v (fun w => blankBase (productDull d.wide w) (d.blank w)) p
theorem shieldNever {x f} (d : Shield C x) (h : ¬ Finishes f) : Tree C f x := by
  apply Classical.byContradiction
  intro p
  obtain ⟨_,_,b,r,e,_,k⟩ := escape p
  have n : ¬Finishes b := fun u => h (finishPath (r.trans (.cons e (.refl _))) u)
  have a : Blank C ((sa b x)) := fun _ v => Classical.byContradiction
    fun u => n (shieldCarry d v u).1.finish
  exact k (blankBase (productDull (foreverWide n) d.wide) a _)
theorem neverBase {z f} (d : Dull z) (h : ¬ Finishes z) (k : Nonzero f) :
    Tree C f z := by
  apply Classical.byContradiction
  intro p
  obtain ⟨_,_,b,r,e,_,m⟩ := escape p
  have a : Shield C ((sa b z)) := by
    by_cases t : Tower b
    · exact (Shield.dull d).up ⟨t,(k.tail (r.trans (.cons e (.refl _)))).ne⟩
    exact .dull (productDull t (dullWide d))
  exact (onDull d ((dullWide d).up _) m).2 (shieldNever a h)
theorem residue {b w} (p : Inner b) (q : Inner w) (a) : Quiet ((sa a w)) ((sa b w)) :=
  neverBase (productDull p.wide q.wide) (p.product q) (q.nz.up _)
omit [WithZ C] in
theorem passFull {f} (h : Pass f) (z) : Tree C f z := by
  induction h with
  | one => exact .one _ _
  | next e _ ih => exact .fork e ih (.one _ _)
theorem noPassDull {x} (p : Dull x) : ¬Pass x := by
  intro h
  have w := no_tower_two (x := s) (y := s)
  apply p w
  cases h with
  | one => exact ⟨_,.two _ _⟩
  | next e => exact ⟨_,.push e (.two _ _)⟩
theorem nonzeroLow {z} (h : Ray.Low z) : Nonzero z :=
  fun p => (lowPath h p).ne rfl
theorem nonzeroG (m) {z} (k : Tower z) : Nonzero ((sa (G m) z)) := by
  by_cases n : z = s
  · subst z
    induction m with
    | zero => exact .back (h2 _ _) (Pass.one _).nz
    | succ _ ih => exact .back (h1 _ _) ih
  exact nonzeroLow ((Ray.tower_low k n).up _)
theorem passTwo {f z} (p : Pass ((sa f z))) (n : f ≠ s) : TwoS ((sa f z)) := by
  cases p with
  | one => contradiction
  | next e => exact ⟨_,e⟩
theorem innerG (m) {z} (k : Tall z) : Inner ((sa (G m) z)) := by
  refine ⟨nonzeroG m k.1,?_⟩
  intro p
  have g := passTwo p (G_wide m).ne
  rcases twoS_app.mp g with e|j
  · exact G_wide m (by rw [e]; exact .succ .base)
  exact k.2 j.1
theorem sameFin {t u} (p : Same t u) (k : Finishes t) : Finishes u := by
  induction k generalizing u with
  | zero => rw [p.zero]; exact .zero
  | one => obtain ⟨_,rfl,_⟩ := p.one; exact .one _
  | more e _ ih =>
    obtain ⟨_,_,r,_,b⟩ := p.two e
    exact .more r (ih b)
theorem deadNever {t} (p : ¬ HasHead t) : ¬ Finishes t := by
  intro h
  cases h with
  | zero => exact p ⟨_,.zero⟩
  | one => exact p ⟨_,.one _⟩
  | more e => exact p ⟨_,e⟩
theorem combNever {t a n} (p : Comb a n t) : ¬ Finishes t := by
  induction p with
  | zero d => exact deadNever d
  | more e _ ih =>
    intro h
    cases h with
    | zero => cases e
    | one => cases e.one_inv
    | more j r => cases j.unique e; exact ih r
theorem zStep (m n) : ∃ k i j, Eval (Z m n) ((sa (sa s (G k)) (Z i j))) := by
  cases m with
  | zero => exact ⟨_,_,_,z_zero _⟩
  | succ => exact ⟨_,_,_,z_succ _ _⟩
theorem zNever (m n z) : ¬Finishes ((sa (Z m n) z)) := by
  obtain ⟨k,i,j,e⟩ := zStep m n
  intro f
  have u := sameFin (sensible_same (Jump.root (z := z) e).red.join.sensible) f
  by_cases t : Tower z
  · by_cases h : z = s
    · subst z
      exact combNever (Comb.exists_mul (R_wide i j) k) u
    have d : Inner ((sa (Z i j) z)) :=
      ⟨nonzeroLow ((Ray.tower_low t h).up _),noPassDull (zDull _ _ _)⟩
    exact (innerG k ⟨t,h⟩).product d u
  exact deadNever (productDull (G_wide _) (G_wide _) t) f
theorem zResidue (k i j z) : Quiet ((sa (G k) z)) ((sa (Z i j) z)) := by
  by_cases t : Tower z
  · exact neverBase (zDull _ _ _) (zNever _ _ _) (nonzeroG _ t)
  exact onDead (productDull (G_wide _) (G_wide _) t) _
end Starling.Row
-- Least
namespace Starling
def LeastAt (n : Nat) := ∀ {a b t}, Target a b t → size t ≤ n →
  ∃ r, Target a b r ∧ ∀ u, Target a b u → size u ≤ n → Red r u
def ExactFactors (f z g w t) :=
  ∃ a b, Target f g a ∧ Target z w b ∧ Red ((sa a b)) t
theorem ExactFactors.small {a b t} (r : Red ((sa a b)) t) :
    size a < size t ∧ size b < size t := by
  have := r.size_le
  have := size_pos a
  have := size_pos b
  rw [size] at *
  omega
theorem align_bounded (n) (small : LeastAt n) {t f g z w} (bound : size t ≤ n+1)
    (p : Target ((sa f z)) ((sa g w)) t) (l : Join f g) (r : Join z w) :
    ExactFactors f z g w t := by
  rcases p.1.first with h | ⟨_,⟨x,y,e,rfl⟩,i⟩
  · have j := h.sync p.2 r
    obtain ⟨_,_,rfl,u,v⟩ := h
    obtain ⟨_,_,k,o,m⟩ := j
    cases k
    exact ⟨_,_,⟨u,o⟩,⟨v,m⟩,.refl _⟩
  rcases p.2.first with h | ⟨_,⟨x',y',e',rfl⟩,i'⟩
  · obtain ⟨_,_,rfl,_,a⟩ := h
    exact (not_same_after_split (a.join.symm.trans r.symm) i).elim
  obtain ⟨h,k⟩ := l.children e e'
  obtain ⟨m,o,u,v,q⟩ := align_bounded n small bound ⟨i,i'⟩ (h.app r) (k.app r)
  obtain ⟨sm,so⟩ := ExactFactors.small q
  obtain ⟨a,b₁,ha,h₁,i₁⟩ := align_bounded n small (t := m) (by omega) u h r
  obtain ⟨b,b₂,hb,h₂,i₂⟩ := align_bounded n small (t := o) (by omega) v k r
  have s₁ := (ExactFactors.small i₁).2
  have s₂ := (ExactFactors.small i₂).2
  obtain ⟨c,hc,u⟩ := small h₁ (by omega)
  have m₁ := u b₁ h₁ (by omega)
  have m₂ := u b₂ h₂ (by omega)
  refine ⟨(sa (sa s a) b),c,⟨e.red.trans (((Red.refl s).app ha.1).app hb.1),
    e'.red.trans (((Red.refl s).app ha.2).app hb.2)⟩,hc,?_⟩
  exact .cons (.base _ _ _)
    ((((Red.right _ m₁).trans i₁).app ((Red.right _ m₂).trans i₂)).trans q)
termination_by (size t, size t - size z)
decreasing_by
  all_goals first
    | apply Prod.Lex.left; omega
    | apply Prod.Lex.right
      have := size_pos y
      have h := i.size_le
      simp only [size] at *
      omega
def Bounded (n : Nat) (a b) :=
  ∃ r, Target a b r ∧ ∀ u, Target a b u → size u ≤ n → Red r u
theorem Bounded.swap {n a b} (p : Bounded n a b) : Bounded n b a := by
  obtain ⟨r,h,k⟩ := p
  exact ⟨_,h.symm,fun u t => k u t.symm⟩
theorem Bounded.back {n a u b} (p : Bounded n u b) (h : Red a u)
    (k : ∀ t, Target a b t → Red u t) : Bounded n a b := by
  obtain ⟨_,q,e⟩ := p
  exact ⟨_,⟨h.trans q.1,q.2⟩,fun v r => e _ ⟨k _ r,r.2⟩⟩
theorem bounded_apps (n) (small : LeastAt n) {t f g z w} (bound : size t ≤ n+1)
    (p : Target ((sa f z)) ((sa g w)) t) : Bounded (n+1) ((sa f z)) ((sa g w)) := by
  have j : Join ((sa f z)) ((sa g w)) := ⟨_,p⟩
  by_cases k : FixedAt f z ((sa g w))
  · by_cases h : FixedAt g w ((sa f z))
    · obtain ⟨l,r⟩ := k.both h
      obtain ⟨_,_,u,v,q⟩ := align_bounded n small bound p l r
      obtain ⟨sm,so⟩ := ExactFactors.small q
      obtain ⟨a,ha,ia⟩ := small u (by omega)
      obtain ⟨b,hb,ib⟩ := small v (by omega)
      refine ⟨(sa a b),⟨ha.1.app hb.1,ha.2.app hb.2⟩,?_⟩
      intro c hc sc
      obtain ⟨_,_,o,m,e⟩ := align_bounded n small sc hc l r
      obtain ⟨s₁,s₂⟩ := ExactFactors.small e
      exact ((ia _ o (by omega)).app (ib _ m (by omega))).trans e
    · obtain ⟨x,y,e,o⟩ := must_split h j.symm
      have m := o _ p.symm
      have u := bounded_apps n small bound ⟨p.1,m⟩
      exact (u.swap.back (Burst.red ⟨_,_,e,rfl⟩) o).swap
  · obtain ⟨x,y,e,o⟩ := must_split k j
    have m := o _ p
    have u := bounded_apps n small bound ⟨m,p.2⟩
    exact u.back (Burst.red ⟨_,_,e,rfl⟩) o
termination_by (size t - size z) + (size t - size w)
decreasing_by
  all_goals
    have := m.size_le
    have := size_pos y
    simp only [size] at *
    omega
theorem least_at (n) : LeastAt n := by
  induction n with
  | zero =>
    intro a b t _ h
    have := size_pos t
    omega
  | succ n ih =>
    intro a b t p h
    cases a with
    | S =>
      have j : Join s b := ⟨_,p⟩
      obtain rfl := j.left_s
      exact ⟨s,⟨.refl _,.refl _⟩,fun _ m _ => m.1⟩
    | app f z =>
      cases b with
      | S =>
        have j : Join s ((sa f z)) := ⟨_,p.symm⟩
        cases j.left_s
      | app g w => exact bounded_apps n ih h p
def Least (a b t) := Target a b t ∧ ∀ u, Target a b u → Red t u
theorem Join.least {a b} (j : Join a b) : ∃ t, Least a b t := by
  obtain ⟨w,h,k⟩ := j
  obtain ⟨t,p,q⟩ := least_at (size w) (a := a) (b := b) ⟨h,k⟩ (Nat.le_refl _)
  refine ⟨_,p,?_⟩
  intro u r
  obtain ⟨_,l,i⟩ := least_at (size u + size w) r (by omega)
  exact (q _ l (i w ⟨h,k⟩ (by omega)).size_le).trans (i u r (by omega))
theorem factors_of_target {t f z g w} (p : Target ((sa f z)) ((sa g w)) t)
    (l : Join f g) (r : Join z w) : ExactFactors f z g w t :=
  align_bounded (size t) (least_at _) (by omega) p l r
theorem Least.app {f z g w a b} (p : Least f g a) (q : Least z w b) :
    Least ((sa f z)) ((sa g w)) ((sa a b)) := by
  refine ⟨⟨p.1.1.app q.1.1,p.1.2.app q.1.2⟩,?_⟩
  intro t r
  obtain ⟨_,_,l,h,u⟩ := factors_of_target r ⟨_,p.1⟩ ⟨_,q.1⟩
  exact ((p.2 _ l).app (q.2 _ h)).trans u
theorem Red.eq_or_debt {a b} (r : Red a b) (h : size a = size b) :
    a = b ∨ debt b < debt a := by
  induction r with
  | refl => exact .inl rfl
  | cons p q ih =>
    have := p.size_le
    have := q.size_le
    have := p.debt (by omega)
    rcases ih (by omega) with rfl | k <;> omega
theorem Red.antisymm {a b} (p : Red a b) (q : Red b a) : a = b := by
  have e := Nat.le_antisymm p.size_le q.size_le
  rcases p.eq_or_debt e with rfl | h
  · rfl
  rcases q.eq_or_debt e.symm with rfl | k
  · rfl
  omega
theorem Least.unique {a b t u} (p : Least a b t) (q : Least a b u) : t = u :=
  (p.2 _ q.1).antisymm (q.2 _ p.1)
theorem Join.unique_least {a b} (p : Join a b) :
    ∃ t, Least a b t ∧ ∀ u, Least a b u → u = t := by
  obtain ⟨_,h⟩ := p.least
  exact ⟨_,h,fun _ e => e.unique h⟩
end Starling
-- Replace
namespace Starling
inductive Plug (w z : Term) : Term → Term → Prop where
  | here : Plug w z w z
  | up (a) {x y} : Plug w z x y → Plug w z ((sa a x)) ((sa a y))
namespace Plug
theorem suffix {w z t u} (p : Plug w z t u) : Suffix w t ∧ Suffix z u := by
  induction p with
  | here => exact ⟨.here,.here⟩
  | up a _ ih => exact ⟨.up a ih.1,.up a ih.2⟩
theorem red {w z t u} (p : Plug w z t u) (r : Red z w) : Red u t := by
  induction p with
  | here => exact r
  | up a _ ih => exact .right a ih
theorem lift {w z t u b} (p : Plug w z t u) (r : Red z b) :
    ∃ v, Red u v ∧ Plug w b t v := by
  induction p with
  | here => exact ⟨_,r,.here⟩
  | up a _ ih =>
    obtain ⟨_,s,k⟩ := ih
    exact ⟨_,.right _ s,.up _ k⟩
theorem unique {w z t u v} (p : Plug w z t u) (q : Plug w z t v) : u = v := by
  induction p generalizing v with
  | here =>
    cases q with
    | here => rfl
    | up _ h =>
      have := h.suffix.1.le
      rename_i a _ _
      have := size_pos a
      rw [size] at *; omega
  | up a k ih =>
    cases q with
    | here =>
      have := k.suffix.1.le
      have := size_pos a
      rw [size] at *; omega
    | up _ h => rw [ih h]
theorem step {w z t u v} (p : Plug w z t u) (r : Red z w) (s : Step t v) :
    ∃ w' u', Red z w' ∧ Red u u' ∧ Plug w' z v u' := by
  induction p generalizing v with
  | here => exact ⟨_,_,r.trans (.single s),.refl _,.here⟩
  | up a p ih =>
    cases s with
    | base x y => exact ⟨_,_,r,.cons (.base _ _ _)
        (((p.red r).right x).left _),.up _ (.up _ p)⟩
    | left _ k => exact ⟨_,_,r,.single (.left _ k),.up _ p⟩
    | right _ k =>
      obtain ⟨_,_,h,s,q⟩ := ih k
      exact ⟨_,_,h,.right _ s,.up _ q⟩
theorem follow {w z t u v} (p : Plug w z t u) (r : Red z w) (s : Red t v) :
    ∃ w' u', Red z w' ∧ Red u u' ∧ Plug w' z v u' := by
  induction s generalizing w u with
  | refl => exact ⟨_,_,r,.refl _,p⟩
  | cons h _ ih =>
    obtain ⟨_,_,q,i,k⟩ := p.step r h
    obtain ⟨_,_,a,b,c⟩ := ih k q
    exact ⟨_,_,a,i.trans b,c⟩
end Plug
theorem Suffix.plug {z t} (p : Suffix z t) : Plug z z t t := by
  induction p with
  | here => exact .here
  | up _ _ ih => exact .up _ ih
theorem Suffix.aligned {x y t} (p : Suffix x t) (q : Suffix y t) (j : Join x y) : x = y := by
  rcases p.compare q with r|r
  · rcases r.cases' with e|k
    · exact e
    exact (no_proper_join k j).elim
  rcases r.cases' with e|k
  · exact e.symm
  exact (no_proper_join k j.symm).elim
theorem Least.suffix {a b t x y u} (h : Least a b t)
    (p : Suffix x a) (q : Suffix y b) (l : Least x y u) : Suffix u t := by
  obtain ⟨_,_,i,r,k⟩ := p.plug.follow (.refl _) h.1.1
  obtain ⟨_,_,j,s,m⟩ := q.plug.follow (.refl _) h.1.2
  have e := k.suffix.1.aligned m.suffix.1
    (i.join.symm.trans (l.1.1.join.trans (l.1.2.join.symm.trans j.join)))
  cases e
  obtain ⟨_,v,g⟩ := k.lift l.1.1
  obtain ⟨_,w,f⟩ := m.lift l.1.2
  cases g.unique f
  have c := h.2 _ ⟨r.trans v,s.trans w⟩
  cases c.antisymm (g.red (l.2 _ ⟨i,j⟩))
  exact g.suffix.2
end Starling
-- Height
namespace Starling
open BT
inductive Peek (f : Term) where
  | fixed : Stable f → Peek f
  | two (x y : Term) : Eval f ((sa (sa s x) y)) → Peek f
def peek (f) : Peek f :=
  match p : crown f with
  | .two x y => .two x y (by
      rcases casesHead f with h|rfl|⟨_,rfl⟩|⟨_,_,e⟩
      · rw [crown_dead h] at p; contradiction
      · rw [crown_zero] at p; contradiction
      · rw [crown_one] at p; contradiction
      rw [crown_two e] at p; cases p; exact e)
  | .dead | .zero | .one _ => .fixed (by
      intro _ _ e; rw [crown_two e] at p; contradiction)
local instance : WellFoundedRelation Term := ⟨Jump,jump_wf⟩
def height (t : Term) : Nat :=
  match t with
  | s => 0
  | (sa f z) =>
    match peek f with
    | .fixed _ => 0
    | .two x y e => height ((sa (sa x z) ((sa y z)))) + 1
termination_by t
decreasing_by exact Jump.root e
theorem height_jump {u t} (k : Jump u t) : height t = height u + 1 := by
  cases k with
  | root e =>
    rw [height]
    split
    · exact (‹Stable _› _ _ e).elim
    · rename_i h _; cases e.unique h; rfl
theorem height_stop {f z} (p : Stable f) : height ((sa f z)) = 0 := by
  rw [height]
  split
  · rfl
  · exact (p _ _ (by assumption)).elim
theorem Sensible.stable {f g} (h : Sensible f g) (p : Stable f) : Stable g := by
  intro x y e
  obtain ⟨_,_,q,_⟩ := h.symm.head e
  exact p _ _ q
theorem height_alike {f z g w} (p : Sensible f g) (q : Sensible z w) :
    height ((sa f z)) = height ((sa g w)) := by
  cases peek f with
  | fixed h => rw [height_stop h,height_stop (p.stable h)]
  | two x y e =>
    obtain ⟨_,_,h,i,j⟩ := p.head e
    rw [height_jump (.root e), height_jump (.root h),height_alike (i.app q) (j.app q)]
termination_by height ((sa f z))
decreasing_by rw [height_jump (.root e)]; omega
theorem Step.height_le {a b} (r : Step a b) : height b ≤ height a := by
  cases r with
  | base => rw [height_jump (.root (.two _ _))]; omega
  | left _ k => exact Nat.le_of_eq (height_alike (Red.single k).join.sensible (.refl _)).symm
  | right _ k => exact Nat.le_of_eq (height_alike (.refl _) (Red.single k).join.sensible).symm
theorem Red.height_le {a b} (r : Red a b) : height b ≤ height a := by
  induction r with
  | refl => exact Nat.le_refl _
  | cons h _ i => exact Nat.le_trans i h.height_le
theorem Direct.eq_height {f z t} (h : Direct f z t) :
    Starling.height ((sa f z)) = Starling.height t := by
  obtain ⟨_,_,rfl,p,q⟩ := h
  exact height_alike p.join.sensible q.join.sensible
theorem height_direct {f z t} (r : Red ((sa f z)) t) (h : height ((sa f z)) ≤ height t) :
    Direct f z t := by
  rcases r.first with k | ⟨_,⟨_,_,e,rfl⟩,s⟩
  · exact k
  have := s.height_le
  rw [height_jump (.root e)] at h
  omega
theorem Direct.align {f z g w t} (d : Direct f z t) (r : Red ((sa g w)) t)
    (h : height ((sa g w)) ≤ height ((sa f z))) : Join f g ∧ Join z w := by
  have k := height_direct r (by rw [←d.eq_height]; exact h)
  obtain ⟨_,_,rfl,i,j⟩ := d
  obtain ⟨_,_,e,m,n⟩ := k
  cases e
  exact ⟨⟨_,i,m⟩,⟨_,j,n⟩⟩
end Starling
-- Clock
namespace Starling
open BT
namespace Ray
def tri : Nat → Int
  | 0 => 0
  | n+1 => tri n + n + 1
structure Clock where
  infinite : Bool
  time : Int
  deriving DecidableEq, Repr
def Clock.up (k : Clock) : Clock := ⟨k.infinite,k.time+1⟩
def point (i j : Nat) : Clock := ⟨true,(i : Int) - tri j⟩
def clock (t) :=
  let v := scan t
  match v.result with
  | .stop _ => Clock.mk false v.items.length
  | .seed i j _ => Clock.mk true ((point i j).time + v.items.length)
def delay (t) := (scan t).items.length
theorem clock_seed (i j) : clock (Z i j) = point i j ∧ delay (Z i j) = 0 := by
  have h : ∀ {i j} (u : Inspect (Z i j)), ∃ h, u = .seed i j h := by
    intro i j u
    cases u with
    | stop e =>
      cases i with
      | zero => exact (e _ _ (z_zero _)).elim
      | succ => exact (e _ _ (z_succ _ _)).elim
    | seed a b p =>
      have e := congrArg numberZ p
      rw [numberZ_done,numberZ_done] at e
      cases e; exact ⟨_,rfl⟩
    | next _ _ _ l => cases l with | step p => rw [numberZ_done] at p; contradiction
  obtain ⟨_,p⟩ := h (inspect (Z i j))
  unfold clock delay
  rw [scan,p]; simp [point]
theorem clock_stop {t} (h : Stable t) : clock t = ⟨false,0⟩ ∧ delay t = 0 := by
  unfold clock delay
  rw [scan]
  cases inspect t with
  | stop => exact ⟨rfl,rfl⟩
  | seed i j p =>
    subst t
    cases i with
    | zero => exact (h _ _ (z_zero _)).elim
    | succ => exact (h _ _ (z_succ _ _)).elim
  | next _ _ e => exact (h _ _ e).elim
theorem clock_step {t x y} (e : Eval t ((sa (sa s x) y))) :
    clock t = (clock y).up ∧ (delay t = delay y + 1 ∨ (∃ i j, t = Z i j) ∧ delay y = 0) := by
  cases h : inspect t with
  | stop p => exact (p _ _ e).elim
  | seed i j p =>
    subst t
    cases i with
    | zero =>
      cases e.unique (z_zero j)
      rw [(clock_seed _ _).1,(clock_seed _ _).1]
      refine ⟨?_,.inr ⟨⟨_,_,rfl⟩,(clock_seed _ _).2⟩⟩
      simp only [point,Clock.up,tri]; congr 1; omega
    | succ i =>
      cases e.unique (z_succ i j)
      rw [(clock_seed _ _).1,(clock_seed _ _).1]
      refine ⟨?_,.inr ⟨⟨_,_,rfl⟩,(clock_seed _ _).2⟩⟩
      simp only [point,Clock.up]; congr 1; omega
  | next a b p q =>
    cases e.unique p
    unfold clock delay
    rw [scan,h]
    cases v : (scan y).result <;> simp [Clock.up,v,Int.add_assoc]
theorem normal_live {t} (h : Normal t) : Productive t := by
  intro r
  induction r with
  | here d => exact d h.hasHead
  | one _ ih => exact ih h.right
  | left e _ ih =>
    cases h.eq e.red
    exact ih h.left.right
  | right e _ ih =>
    cases h.eq e.red
    exact ih h.right
theorem seed_live (i j) : Productive (Z i j) := by
  intro k
  generalize e : Z i j = t at k
  induction k generalizing i j with
  | here d =>
    subst_vars
    cases i with
    | zero => exact d ⟨_,z_zero _⟩
    | succ => exact d ⟨_,z_succ _ _⟩
  | one => exact (G_wide i).ne (STerm.app.inj e).1
  | left q h _ =>
    subst_vars
    cases i with
    | zero => cases q.unique (z_zero j); exact normal_live (G_normal _) h
    | succ => cases q.unique (z_succ _ _); exact normal_live (G_normal _) h
  | right q _ ih =>
    subst_vars
    cases i with
    | zero => cases q.unique (z_zero j); exact ih _ _ rfl
    | succ => cases q.unique (z_succ _ _); exact ih _ _ rfl
theorem seed_same {i j m n} (h : Same (Z i j) (Z m n)) :
    point i j = point m n := by
  have r : Join (Z i j) (Z m n) := (productive_iff (seed_live _ _)).mpr h
  have e := (Z_join_iff _ _ _ _).mp r
  have a : ∀ i j, point i j = (point (phase i j).1 (phase i j).2).up := by
    intro x y
    cases x <;> simp [phase,point,Clock.up,tri] <;> omega
  rw [a i j,a m n,e]
theorem clock_same {t u} (k : Same t u) : clock t = clock u := by
  cases peek t with
  | fixed p =>
    rw [(clock_stop p).1,(clock_stop ((same_iff_sensible.mp k).stable p)).1]
  | two x y e =>
    obtain ⟨_,v,h,_,q⟩ := k.two e
    have a := (clock_step e).2
    have b := (clock_step h).2
    by_cases w : delay y + delay v < delay t + delay u
    · rw [(clock_step e).1,(clock_step h).1,clock_same q]
    rcases a with a | ⟨⟨i,j,rfl⟩,s⟩
    · rcases b with b|⟨_,b⟩ <;> omega
    rcases b with b | ⟨⟨m,n,rfl⟩,_⟩
    · omega
    rw [(clock_seed _ _).1,(clock_seed _ _).1,seed_same k]
termination_by delay t + delay u
decreasing_by exact w
theorem clock_path {t u} (p : RayPath t u) :
    (clock t).infinite = (clock u).infinite ∧
    (clock u).time ≤ (clock t).time ∧ ((clock u).time = (clock t).time → t = u) := by
  induction p with
  | refl => exact ⟨rfl,Int.le_refl _,fun _ => rfl⟩
  | cons e _ ih =>
    rw [(clock_step e).1]
    simp only [Clock.up]
    exact ⟨ih.1,by omega,by omega⟩
end Ray
end Starling
-- Socket
namespace Starling
open BT
theorem Plug.self {w z t u} (p : Plug w z t u) : Plug w w t t := by
  induction p with
  | here => exact .here
  | up _ _ ih => exact .up _ ih
theorem Plug.compose {x y a b c d} (p : Plug a b c d) (q : Plug x y a b) :
    Plug x y c d := by
  induction p with
  | here => exact q
  | up _ _ ih => exact .up _ ih
def Socket (z a t : Term) := ∃ x u, Red z x ∧ Red a u ∧ Plug x z t u
theorem Suffix.socket {z a t} (p : Suffix z a) (r : Red a t) : Socket z a t :=
  p.plug.follow (.refl _) r
theorem Socket.down {a t z w} (p : Socket z a t) (h : Suffix w z) : Socket w a t := by
  obtain ⟨_,_,r,s,k⟩ := p
  obtain ⟨_,_,d,e,m⟩ := h.socket r
  obtain ⟨_,v,q⟩ := k.lift e
  exact ⟨_,_,d,s.trans v,q.compose m⟩
theorem Socket.suffix {a b t x y u} (h : Least a b t)
    (p : Socket x a t) (q : Socket y b t) (l : Least x y u) : Suffix u t := by
  obtain ⟨_,_,i,r,k⟩ := p
  obtain ⟨_,_,j,s,m⟩ := q
  have e := k.suffix.1.aligned m.suffix.1
    (i.join.symm.trans (l.1.1.join.trans (l.1.2.join.symm.trans j.join)))
  cases e
  obtain ⟨_,v,g⟩ := k.lift l.1.1
  obtain ⟨_,w,f⟩ := m.lift l.1.2
  cases g.unique f
  have c := h.2 _ ⟨r.trans v,s.trans w⟩
  cases c.antisymm (g.red (l.2 _ ⟨i,j⟩))
  exact g.suffix.2
theorem Socket.below {z a t} (p : Socket z a t) : Below z t := by
  obtain ⟨_,_,r,_,k⟩ := p
  exact ⟨_,_,r,.refl _,k.suffix.1⟩
theorem Trace.wrap {f z l} (t : Trace f z l) :
    ∀ {w}, Join z w → Join ((sa f z)) (Starling.wrap l w) := by
  induction t with
  | leaf k => exact fun j => k.app j
  | node h _ _ left right =>
    intro w j
    rw [wrap_append]
    exact (Jump.root h).red.join.trans (right (left j))
theorem Cuts.wrap {t l} (p : Cuts t l) : Join t (Starling.wrap l s) := by
  induction p with
  | base => exact .refl _
  | app _ k ih => rw [wrap_append]; exact k.wrap ih
theorem word_wrap (t) : wrap (word t) s = t := by
  induction t with
  | S => rfl
  | app a b _ i => rw [word,wrap_append,i]; rfl
theorem Trace.bottom_at {f z u} (r : Red ((sa f z)) u) :
    ∃ h w, Suffix ((sa h w)) u ∧ Join z w ∧ ∃ x, RayPath f x ∧ Join x h := by
  have k := Cuts.of_red r
  suffices ∀ {l}, Cuts ((sa f z)) l →
      ∃ h w, Suffix ((sa h w)) (Starling.wrap l s) ∧ Join z w ∧
        ∃ x, RayPath f x ∧ Join x h by
    simpa only [word_wrap] using this k
  intro l t
  cases t with
  | app p q =>
    obtain ⟨_,_,_,rfl,i,j⟩ := q.bottom
    rw [wrap_append]
    exact ⟨_,_,wrap_suf _ _,p.wrap,_,i,j⟩
def Sees (g f : Term) := ∃ x, RayPath g x ∧ Same x f
theorem Direct.seen {f g z w x y t} (p : Direct f z x) (q : Red ((sa g w)) y)
    (a : Suffix x t) (b : Suffix y t) (h : Join z w) : Sees g f := by
  obtain ⟨_,_,rfl,j,k⟩ := p
  obtain ⟨_,_,d,v,_,i,m⟩ := Trace.bottom_at q
  have e := d.trans b
  cases ((Suffix.up _ .here).trans a).aligned ((Suffix.up _ .here).trans e)
    (k.join.symm.trans (h.trans v))
  cases above_unique a e
  exact ⟨_,i,sensible_same (m.trans j.join.symm).sensible⟩
theorem Socket.force {f g z w a b t u} (p : Socket ((sa f z)) a t)
    (q : Socket ((sa g w)) b t) (h : Join z w) (n : ¬Sees g f)
    (j : Jump u ((sa f z))) : Socket u a t := by
  obtain ⟨_,_,i,r,k⟩ := p
  obtain ⟨_,_,v,_,m⟩ := q
  rcases i.first with d|⟨_,⟨_,_,e,rfl⟩,l⟩
  · exact (n (d.seen v k.suffix.1 m.suffix.1 h)).elim
  cases j.unique (.root e)
  obtain ⟨_,x,y⟩ := k.lift j.red
  exact ⟨_,_,l,r.trans x,y⟩
theorem Socket.impossible {f g z w a b t} (p : Socket ((sa f z)) a t)
    (q : Socket ((sa g w)) b t) (h : Join z w) (n : ¬Sees g f) (j : Stable f) : False := by
  obtain ⟨_,_,i,_,k⟩ := p
  obtain ⟨_,_,v,_,m⟩ := q
  exact n (Direct.seen (j.split i) v k.suffix.1 m.suffix.1 h)
end Starling
-- Meet
namespace Starling
open BT Ray
theorem RayPath.clock {t u} (p : RayPath t u) : (Ray.clock t).infinite = (Ray.clock u).infinite :=
  (clock_path p).1
theorem z_to_zero (i j) : RayPath (Z i j) (Z 0 j) := by
  induction i with
  | zero => exact .refl _
  | succ i ih => exact .cons (z_succ i j) ih
theorem z_later {i j n} (h : j ≤ n) : RayPath (Z i j) (Z 0 n) := by
  induction h with
  | refl => exact z_to_zero _ _
  | step h ih => exact ih.trans (.cons (z_zero _) (z_to_zero _ _))
def Ends (t u) := ∃ x y, RayPath t x ∧ RayPath u y ∧
  ((Stable x ∧ Stable y) ∨ x = y) ∧ (clock x).time = (clock y).time
theorem paths_end {t u} (h : (clock t).infinite = (clock u).infinite) : Ends t u := by
  obtain ⟨_,x,q,r⟩ := scan t
  obtain ⟨_,y,m,s⟩ := scan u
  rw [q.path.clock,m.path.clock] at h
  cases r with
  | stop p =>
    cases s with
    | stop k =>
      exact ⟨_,_,q.path,m.path,.inl ⟨p,k⟩,by rw [(clock_stop p).1,(clock_stop k).1]⟩
    | seed i j e => subst y; rw [(clock_stop p).1,(clock_seed _ _).1] at h; contradiction
  | seed i j e =>
    subst x
    cases s with
    | stop k => rw [(clock_stop k).1,(clock_seed _ _).1] at h; contradiction
    | seed a b l =>
      subst y
      exact ⟨_,_,q.path.trans (z_later (Nat.le_max_left j b)),
        m.path.trans (z_later (Nat.le_max_right j b)),.inr rfl,rfl⟩
def Prior (t u) := (clock t).infinite = (clock u).infinite ∧
    (clock u).time ≤ (clock t).time ∧ ¬Same t u
theorem Prior.notSeen {t u} (h : Prior t u) : ¬Sees u t := by
  rintro ⟨x,p,k⟩
  have a := clock_same k
  obtain ⟨_,b,d⟩ := clock_path p
  have l := h.2.1
  cases d (by rw [a] at *; omega)
  exact h.2.2 k.symm
inductive Lower : (Term × Term) → (Term × Term) → Prop where
  | left {f g x y} : Prior f g → Eval f ((sa (sa s x) y)) → Lower (y,g) (f,g)
  | right {f g x y} : Prior g f → Eval g ((sa (sa s x) y)) → Lower (f,y) (f,g)
theorem Prior.more {f g u v x y} (a : RayPath f u) (b : RayPath g v)
    (k : (Stable u ∧ Stable v) ∨ u = v) (l : (clock u).time = (clock v).time)
    (p : Prior f g) (e : Eval f ((sa (sa s x) y))) : RayPath y u := by
  cases a with
  | cons h j => cases e.unique h; exact j
  | refl =>
    rcases k with q|rfl
    · exact (q.1 _ _ e).elim
    have d := p.2.1
    have r := clock_path b
    cases r.2.2 (by omega)
    exact (p.2.2 (.refl _)).elim
theorem lower_acc {f g u v} (a : RayPath f u) (b : RayPath g v)
    (k : (Stable u ∧ Stable v) ∨ u = v) (l : (clock u).time = (clock v).time) :
    Acc Lower (f,g) := by
  constructor
  intro t h
  cases h with
  | left p e => exact lower_acc (p.more a b k l e) b k l
  | right p e => exact lower_acc a (p.more b a (k.imp And.symm Eq.symm) l.symm e) k l
termination_by ((clock f).time - (clock u).time).toNat + ((clock g).time - (clock v).time).toNat
decreasing_by
  · have := (clock_path (p.more a b k l e)).2.1
    rw [(clock_step e).1]; simp only [Clock.up]; omega
  · have := (clock_path (p.more b a (k.imp And.symm Eq.symm) l.symm e)).2.1
    rw [(clock_step e).1]; simp only [Clock.up]; omega
theorem lower_wf : WellFounded Lower := by
  constructor
  rintro ⟨a,b⟩
  by_cases h : (clock a).infinite = (clock b).infinite
  · obtain ⟨_,_,p,r,k,l⟩ := paths_end h
    exact lower_acc p r k l
  constructor
  intro t e
  cases e with
  | left k => exact (h k.1).elim
  | right k => exact (h k.1.symm).elim
end Starling
namespace Starling
open BT Ray
theorem Socket.clocks {f g z w a b t} (p : Socket ((sa f z)) a t)
    (q : Socket ((sa g w)) b t) (h : Join z w) :
    (clock f).infinite = (clock g).infinite := by
  obtain ⟨_,_,u,_,i⟩ := p
  obtain ⟨_,_,v,_,j⟩ := q
  obtain ⟨_,_,d,k,_,l,r⟩ := Trace.bottom_at u
  obtain ⟨_,_,e,m,_,n,s⟩ := Trace.bottom_at v
  have x := d.trans i.suffix.1
  have y := e.trans j.suffix.1
  cases ((Suffix.up _ .here).trans x).aligned ((Suffix.up _ .here).trans y)
    (k.symm.trans (h.trans m))
  cases above_unique x y
  rw [l.clock,n.clock,clock_same (sensible_same (r.trans s.symm).sensible)]
def Anchored (f g z w a b t) :=
  Socket ((sa f z)) a t ∧ Socket ((sa g w)) b t ∧ Join z w
namespace Anchored
theorem flip {f g z w a b t} (p : Anchored f g z w a b t) :
    Anchored g f w z b a t := ⟨p.2.1,p.1,p.2.2.symm⟩
theorem move {f g z w a b t x y} (p : Anchored f g z w a b t)
    (h : Prior f g) (e : Eval f ((sa (sa s x) y))) : Anchored y g z w a b t :=
  ⟨(p.1.force p.2.1 p.2.2 h.notSeen (.root e)).down (.up _ .here),p.2⟩
theorem result {f g z w a b t} (p : Anchored f g z w a b t)
    (h : Same f g) : Join f g := h.bottom p.2.2 p.1.below p.2.1.below
end Anchored
inductive Meeting (f g : Term) where
  | none (n : ∀ {z w a b t}, Anchored f g z w a b t → False)
  | hit (x y : Term) (l r : List Term) (p : Items f l x) (q : Items g r y)
      (h : Same x y)
      (keep : ∀ {z w a b t}, Anchored f g z w a b t → Anchored x y z w a b t)
def Meeting.flip {f g} : Meeting f g → Meeting g f
  | .none p => .none (fun a => p a.flip)
  | .hit x y l r p q h k => .hit y x r l q p h.symm (fun a => (k a.flip).flip)
def Meeting.before {f g x y} (k : Prior f g) (e : Eval f ((sa (sa s x) y))) :
    Meeting y g → Meeting f g
  | .none p => .none (fun a => p (a.move k e))
  | .hit u v l r p q h i => .hit u v (x::l) r (.more e p) q h (fun a => i (a.move k e))
section
local instance (priority := high) : WellFoundedRelation (Term × Term) where
  rel := Lower
  wf := lower_wf
def meet (f g : Term) : Meeting f g :=
  if v : (clock f).infinite = (clock g).infinite then
    let _ := decideSame f g
    if h : Same f g then .hit f g [] [] (.done _) (.done _) h id
    else if le : (clock g).time ≤ (clock f).time then
      have k : Prior f g := ⟨v,le,h⟩
      match peek f with
      | .fixed p => .none (fun a => a.1.impossible a.2.1 a.2.2 k.notSeen p)
      | .two x y e => Meeting.before k e (meet y g)
    else
      have k : Prior g f := ⟨v.symm,by omega,fun m => h m.symm⟩
      match peek g with
      | .fixed p => .none (fun a => a.2.1.impossible a.1 a.2.2.symm k.notSeen p)
      | .two x y e => (Meeting.before k e (meet f y).flip).flip
  else .none (fun a => v (a.1.clocks a.2.1 a.2.2))
termination_by (f,g)
decreasing_by
  · exact Lower.left k e
  · exact Lower.right k e
end
end Starling
-- Front
namespace Starling
open BT
theorem height_forced {f z g w m} (j : Jump m ((sa f z)))
    (le : height ((sa g w)) ≤ height ((sa f z)))
    (ne : ¬(Same f g ∧ Same z w)) :
    ∀ t, Target ((sa f z)) ((sa g w)) t → Red m t := by
  intro t k
  rcases k.1.first with d|⟨_,⟨_,_,e,rfl⟩,r⟩
  · obtain ⟨p,q⟩ := d.align k.2 le
    exact (ne ⟨sensible_same p.sensible,sensible_same q.sensible⟩).elim
  cases j.unique (.root e)
  exact r
theorem height_reject {f z g w} (p : Stable f)
    (le : height ((sa g w)) ≤ height ((sa f z)))
    (ne : ¬(Same f g ∧ Same z w)) : ¬ Join ((sa f z)) ((sa g w)) := by
  rintro ⟨_,h,q⟩
  obtain ⟨a,b⟩ := Direct.align (p.split h) q le
  exact ne ⟨sensible_same a.sensible,sensible_same b.sensible⟩
theorem Least.flip {a b t} (p : Least a b t) : Least b a t :=
  ⟨p.1.symm,fun _ k => p.2 _ k.symm⟩
theorem least_back {a b m t} (r : Red a m) (k : ∀ t, Target a b t → Red m t) :
    Least a b t ↔ Least m b t :=
  ⟨fun p => ⟨⟨k _ p.1,p.1.2⟩,fun _ h => p.2 _ ⟨r.trans h.1,h.2⟩⟩,
   fun p => ⟨⟨r.trans p.1.1,p.1.2⟩,fun _ h => p.2 _ ⟨k _ h,h.2⟩⟩⟩
def Branch (a b f g z w) :=
    Same f g ∧ Same z w ∧
    ∀ t, Least a b t ↔ ∃ x y, t = (sa x y) ∧ Least f g x ∧ Least z w y
theorem Branch.join {a b f g z w} (p : Branch a b f g z w) :
    Join a b ↔ Join f g ∧ Join z w := by
  constructor
  · intro j
    obtain ⟨t,l⟩ := j.least
    obtain ⟨_,_,_,x,y⟩ := (p.2.2 _).mp l
    exact ⟨⟨_,x.1⟩,⟨_,y.1⟩⟩
  rintro ⟨i,j⟩
  obtain ⟨x,l⟩ := i.least
  obtain ⟨y,r⟩ := j.least
  exact ⟨_,((p.2.2 _).mpr ⟨_,_,rfl,l,r⟩).1⟩
theorem Branch.here {f g z w} (i : Same f g) (j : Same z w) :
    Branch ((sa f z)) ((sa g w)) f g z w := by
  refine ⟨i,j,fun t => ⟨?_,?_⟩⟩
  · intro p
    have h : Join ((sa f z)) ((sa g w)) := ⟨_,p.1⟩
    obtain ⟨l,r⟩ := (i.factor j).mp h
    obtain ⟨x,u⟩ := l.least
    obtain ⟨y,v⟩ := r.least
    exact ⟨x,y,p.unique (u.app v),u,v⟩
  rintro ⟨_,_,rfl,l,r⟩
  exact l.app r
inductive Front (a b : Term) where
  | reject (p : ¬ Join a b)
  | finish (t : Term) (p : Least a b t)
  | branch (f g z w : Term) (p : Branch a b f g z w)
def Front.flip {a b} : Front a b → Front b a
  | .reject p => .reject (fun j => p j.symm)
  | .finish t p => .finish t p.flip
  | .branch f g z w p => .branch g f w z (by
      refine ⟨p.1.symm,p.2.1.symm,fun t => ⟨?_,?_⟩⟩
      · intro h
        obtain ⟨_,_,rfl,u,v⟩ := (p.2.2 _).mp h.flip
        exact ⟨_,_,rfl,u.flip,v.flip⟩
      rintro ⟨_,_,rfl,u,v⟩
      exact ((p.2.2 _).mpr ⟨_,_,rfl,u.flip,v.flip⟩).flip)
def Front.back {a b m} (r : Red a m) (k : ∀ t, Target a b t → Red m t) :
    Front m b → Front a b
  | .reject p => .reject (fun ⟨_,j⟩ => p ⟨_,k _ j,j.2⟩)
  | .finish t p => .finish t ((least_back r k).mpr p)
  | .branch f g z w p => .branch f g z w
      ⟨p.1,p.2.1,fun t => (least_back r k).trans (p.2.2 t)⟩
def front (a b : Term) : Front a b :=
  if e : a = b then .finish a (by
    subst b; exact ⟨⟨.refl _,.refl _⟩,fun _ h => h.1⟩)
  else
    match a,b with
    | s,_ => .reject (fun j => e j.left_s.symm)
    | _,s => .reject (fun j => e j.symm.left_s)
    | (sa f z), (sa g w) =>
      let _ := decideSame f g
      let _ := decideSame z w
      if h : Same f g ∧ Same z w then .branch f g z w (.here h.1 h.2)
      else if le : height ((sa g w)) ≤ height ((sa f z)) then
        match peek f with
        | .fixed p => .reject (height_reject p le h)
        | .two x y p =>
          let j : Jump ((sa (sa x z) ((sa y z)))) ((sa f z)) := .root p
          Front.back j.red (height_forced j le h) (front ((sa (sa x z) ((sa y z)))) ((sa g w)))
      else
        have k : ¬(Same g f ∧ Same w z) := fun r => h ⟨r.1.symm,r.2.symm⟩
        match peek g with
        | .fixed p => .reject (fun j => height_reject p (by omega) k j.symm)
        | .two x y p =>
          let j : Jump ((sa (sa x w) ((sa y w)))) ((sa g w)) := .root p
          (Front.back j.red (height_forced j (by omega) k)
            (front ((sa (sa x w) ((sa y w)))) ((sa f z)))).flip
termination_by height a + height b
decreasing_by
  all_goals have := height_jump j; omega
end Starling
-- Trail
namespace Starling
open BT Ray
abbrev Trail := List (Term × Term)
namespace Trail
def spine : Term → Trail
  | s => []
  | (sa f z) => spine z ++ [(f,z)]
inductive Covers : Trail → Term → Term → Prop where
  | stop {z a} : Join z a → Covers [] z a
  | step {l f z w a} : Join z w → Covers l ((sa f w)) a → Covers ((f,w)::l) z a
def Held (l : Trail) (a t : Term) := ∀ p ∈ l, Socket ((sa p.1 p.2)) a t
theorem Covers.replace {xs z w a} (p : Covers xs z a) (k : Join w z) : Covers xs w a := by
  cases p with
  | stop h => exact .stop (k.trans h)
  | step h m => exact .step (k.trans h) m
theorem Covers.rise {xs z a b} (p : Covers xs z a) (f) (q : Join a b) :
    Covers (xs ++ [(f,b)]) z ((sa f b)) := by
  induction p with
  | stop h => exact .step (h.trans q) (.stop (.refl _))
  | step h _ ih => exact .step h (ih q)
theorem covered (a) : Covers (spine a) s a := by
  induction a with
  | S => exact .stop (.refl _)
  | app f z _ ih => exact ih.rise _ (.refl _)
theorem position {p a} (h : p ∈ spine a) : Suffix ((sa p.1 p.2)) a := by
  induction a with
  | S => cases h
  | app f z _ ih =>
    rw [spine,List.mem_append] at h
    rcases h with k|k
    · exact .up _ (ih k)
    · simp at k; cases k; exact .here
theorem held {a t} (p : Red a t) : Held (spine a) a t :=
  fun _ h => (position h).socket p
theorem Covers.more {xs f z w a} (p : Covers ((f,w)::xs) z a) : Sub z a := by
  have aux : ∀ {xs v u b}, Covers xs u b → Sub v u → Sub v b := by
    intro l v u b r
    induction r with
    | stop j => exact fun m => m.change (.refl _) j
    | step j _ ih =>
      intro m
      exact ih ((m.change (.refl _) j).trans (.right _ _))
  cases p with
  | step q r => exact aux r ((Sub.right _ _).change q.symm (.refl _))
theorem Held.tail {p l a t} (h : Held (p::l) a t) : Held l a t :=
  fun _ k => h _ (List.mem_cons_of_mem _ k)
theorem Held.head {f z l a t} (h : Held ((f,z)::l) a t) : Socket ((sa f z)) a t :=
  h _ List.mem_cons_self
theorem Held.add {f z l a t} (h : Held l a t) (p : Socket ((sa f z)) a t) :
    Held ((f,z)::l) a t := by
  intro q k
  rcases List.mem_cons.mp k with rfl|e
  · exact p
  exact h _ e
structure Linked (l r : Trail) (a b k : Term) : Prop where
  left : Covers l k a
  right : Covers r k b
  held : ∀ t, Least a b t → Held l a t ∧ Held r b t
theorem linked (a b) : Linked (spine a) (spine b) a b s :=
  ⟨covered a,covered b,fun _ h => ⟨held h.1.1,held h.1.2⟩⟩
namespace Linked
variable {l r : Trail} {a b k f g z w x y : Term}
theorem flip (h : Linked l r a b k) : Linked r l b a k :=
  ⟨h.right,h.left,fun _ j => (h.held _ j.flip).symm⟩
theorem stop (h : Linked [] [] a b k) : Join a b := by
  have p := h.left
  have q := h.right
  cases p with
  | stop i => cases q with | stop j => exact i.symm.trans j
theorem endClash (h : Linked [] ((f,z)::r) a b k) : ¬ Join a b := by
  intro j
  have p := h.left
  cases p with
  | stop i => exact Sub.irreflexive _ (h.right.more.change (.refl _) (i.trans j).symm)
theorem base (h : Linked ((f,z)::l) ((g,w)::r) a b k) : Join z w ∧ Join z k := by
  obtain ⟨p,q,_⟩ := h
  cases p with
  | step i => cases q with | step j => exact ⟨i.symm.trans j,i.symm⟩
theorem grounded (h : Linked ((f,z)::l) ((g,w)::r) a b k) {t} (j : Least a b t) :
    Anchored f g z w a b t :=
  ⟨(h.held _ j).1.head,(h.held _ j).2.head,h.base.1⟩
theorem shift (h : Linked ((f,z)::l) ((g,w)::r) a b k) (p : Prior f g)
    (e : Eval f ((sa (sa s x) y))) :
    Linked ((y,z)::((sa x z),(sa y z))::l) ((g,w)::r) a b k := by
  refine ⟨?_,h.right,fun t j => ?_⟩
  · have a := h.left
    cases a with
    | step v u => exact .step v (.step (.refl _) (u.replace (Jump.root e).red.join.symm))
  obtain ⟨u,v⟩ := h.held t j
  have r := u.head.force v.head h.base.1 p.notSeen (.root e)
  exact ⟨(u.tail.add r).add (r.down (.up _ .here)),v⟩
theorem advance (h : Linked ((f,z)::l) ((g,w)::r) a b k) (i : Join f g) :
    Linked l r a b ((sa f z)) := by
  have p := h.left
  have q := h.right
  cases p with
  | step _ m =>
    cases q with
    | step _ n =>
      exact ⟨m,n.replace (i.app h.base.1),fun _ j => ⟨(h.held _ j).1.tail,(h.held _ j).2.tail⟩⟩
theorem equal (h : Linked ((f,z)::l) ((g,w)::r) a b k) (s : Same f g)
    (j : Join a b) : Join f g := by
  obtain ⟨_,i⟩ := j.least
  exact (h.grounded i).result s
theorem stitch {t u v} (h : Linked ((f,z)::l) ((g,w)::r) a b k) (j : Least a b t)
    (p : Suffix v t) (q : Join k v) (i : Least f g u) : Suffix ((sa u v)) t := by
  have d := h.grounded j
  obtain ⟨_,e⟩ := d.2.2.least
  have m := Socket.suffix j d.1 d.2.1 (i.app e)
  cases p.aligned ((Suffix.up _ .here).trans m)
    (q.symm.trans (h.base.2.symm.trans e.1.1.join))
  exact m
end Linked
end Trail
end Starling
-- Expose
namespace Starling.Trail
open BT Ray
inductive Exposed (l r : Trail) where
  | clash (bad : ∀ {a b k}, Linked l r a b k → ¬ Join a b)
  | ready (f z g w : Term) (s t : Trail) (h : Same f g)
      (keep : ∀ {a b k}, Linked l r a b k → Linked ((f,z)::s) ((g,w)::t) a b k)
def Exposed.before {l r u v : Trail}
    (p : ∀ {a b k}, Linked l r a b k → Linked u v a b k) :
    Exposed u v → Exposed l r
  | .clash h => .clash (fun t => h (p t))
  | .ready f z g w xs t h d => .ready f z g w xs t h (fun u => d (p u))
theorem Linked.impossible {l r f g z w a b k}
    (p : Linked ((f,z)::l) ((g,w)::r) a b k)
    (n : ∀ {t}, Anchored f g z w a b t → False) : ¬ Join a b := by
  intro j
  obtain ⟨_,h⟩ := j.least
  exact n (p.grounded h)
section
local instance (priority := high) : WellFoundedRelation (Term × Term) where
  rel := Lower
  wf := lower_wf
def expose (f g z w : Term) (l r : Trail) : Exposed ((f,z)::l) ((g,w)::r) :=
  if v : (clock f).infinite = (clock g).infinite then
    let _ := decideSame f g
    if h : Same f g then .ready f z g w l r h id
    else if le : (clock g).time ≤ (clock f).time then
      have k : Prior f g := ⟨v,le,h⟩
      match peek f with
      | .fixed p => .clash (fun i => i.impossible (fun a =>
          a.1.impossible a.2.1 a.2.2 k.notSeen p))
      | .two x y e => Exposed.before (fun i => i.shift k e)
          (expose y g z w (((sa x z),(sa y z))::l) r)
    else
      have k : Prior g f := ⟨v.symm,by omega,fun m => h m.symm⟩
      match peek g with
      | .fixed p => .clash (fun i => i.impossible (fun a =>
          a.2.1.impossible a.1 a.2.2.symm k.notSeen p))
      | .two x y e => Exposed.before (fun i => (i.flip.shift k e).flip)
          (expose f y z w l (((sa x w),(sa y w))::r))
  else .clash (fun i => i.impossible (fun a => v (a.1.clocks a.2.1 a.2.2)))
termination_by (f,g)
decreasing_by
  · exact Lower.left k e
  · exact Lower.right k e
end
inductive Sequence : Term → Tests → Term → Prop where
  | stop (v) : Sequence v [] v
  | next {v p f g u t} : Least f g u → Sequence ((sa u v)) p t → Sequence v ((f,g)::p) t
theorem Sequence.length {v p t} (h : Sequence v p t) :
    (word t).length = (word v).length + p.length := by
  induction h with
  | stop => rfl
  | next _ _ ih =>
    simp only [word,List.length_append,List.length_cons,List.length_nil] at *
    omega
theorem Sequence.exists_of {p} (k : Cleared p) (v) : ∃ t, Sequence v p t := by
  induction p generalizing v with
  | nil => exact ⟨_,.stop _⟩
  | cons h p ih =>
    obtain ⟨x,y⟩ := h
    obtain ⟨u,i⟩ := (k (x,y) List.mem_cons_self).least
    obtain ⟨t,g⟩ := ih (fun q r => k q (List.mem_cons_of_mem _ r)) ((sa u v))
    exact ⟨t,.next i g⟩
theorem Sequence.unique {v p t u} (h : Sequence v p t) (k : Sequence v p u) : t = u := by
  induction h with
  | stop => cases k; rfl
  | next x _ ih =>
    cases k with
    | next y q => cases x.unique y; exact ih q
def Alike (p : Tests) := ∀ j ∈ p, Same j.1 j.2
structure Plan (l r : Trail) (p : Tests) (done : Bool) : Prop where
  alike : Alike p
  iff : ∀ {a b k}, Linked l r a b k → (Join a b → Cleared p) ∧ (done → Cleared p → Join a b)
  place : ∀ {a b k t v u}, Linked l r a b k → Least a b t → Suffix v t → Join k v →
    Sequence v p u → Suffix u t ∧ (done → u = t) ∧ (done = false → Proper u t)
theorem Plan.stop : Plan [] [] [] true := by
  refine ⟨by simp [Alike], fun j => ⟨by simp [Cleared],fun _ _ => j.stop⟩,?_⟩
  intro a b k t v u h l d j s
  cases s
  have p := h.left
  cases p with
  | stop i =>
    have e := d.aligned .here (j.symm.trans (i.trans l.1.1.join))
    exact ⟨d,fun _ => e,by simp⟩
theorem Plan.openEnd {f z l r} : Plan ((f,z)::l) r [] false := by
  refine ⟨by simp [Alike],by simp [Cleared],?_⟩
  intro a b k t v u h m p q s
  cases s
  refine ⟨p,by simp,fun _ => ?_⟩
  rcases p.cases' with e|w
  · subst v
    exact (Sub.irreflexive _ (h.left.more.change q m.1.1.join)).elim
  exact w
theorem Plan.step {l r f z g w a b p d}
    (e : Same f g)
    (keep : ∀ {x y k}, Linked l r x y k → Linked ((f,z)::a) ((g,w)::b) x y k)
    (s : Plan a b p d) : Plan l r ((f,g)::p) d := by
  refine ⟨?_,?_,?_⟩
  · intro j h
    rcases List.mem_cons.mp h with rfl|q
    · exact e
    exact s.alike _ q
  · intro x y k i
    have j := keep i
    simp only [Cleared,List.forall_mem_cons]
    refine ⟨fun h => ⟨j.equal e h, (s.iff (j.advance (j.equal e h))).1 h⟩,?_⟩
    rintro h ⟨u,v⟩
    exact (s.iff (j.advance u)).2 h v
  intro x y k t v u i h b j q
  cases q with
  | next m n =>
    have a := keep i
    exact s.place (a.advance ⟨_,m.1⟩) h (a.stitch h b j m)
      (m.1.1.join.app (a.base.2.trans j)) n
end Starling.Trail
-- Bottom
namespace Starling.Trail
open BT
inductive Sheet (l r : Trail) (n : Nat) where
  | no (h : ∀ {a b k}, Linked l r a b k → ¬ Join a b)
  | work (p : Tests) (done : Bool) (h : Plan l r p done)
      (length : done = false → p.length = n)
def prepend {l r f z g w a b n}
    (h : Same f g)
    (keep : ∀ {x y k}, Linked l r x y k → Linked ((f,z)::a) ((g,w)::b) x y k) :
    Sheet a b n → Sheet l r (n+1)
  | .no bad => .no (fun i j => bad ((keep i).advance ((keep i).equal h j)) j)
  | .work p d i m => .work ((f,g)::p) d (Plan.step h keep i) (fun u => by simp [m u])
def schedule (n : Nat) (l r : Trail) : Sheet l r n :=
  match l,r with
  | [],[] => .work [] true Plan.stop (by simp)
  | [],_::_ => .no (fun h => h.endClash)
  | _::_,[] => .no (fun h => h.flip.endClash ∘ Join.symm)
  | (f,z)::l,(g,w)::r =>
    match n with
    | 0 => .work [] false Plan.openEnd (by simp)
    | n+1 =>
      match expose f g z w l r with
      | .clash h => .no h
      | .ready _ _ _ _ xs ys h k => prepend h k (schedule n xs ys)
theorem baseSuffix (t) : Suffix s t := by
  induction t with
  | S => exact .here
  | app _ _ _ ih => exact .up _ ih
structure Result (a b : Term) (n : Nat) (p : Tests) (d : Bool) : Prop where
  alike : Alike p
  required : Join a b → Cleared p
  sufficient : d → Cleared p → Join a b
  prefixAt : ∀ {t u}, Least a b t → Sequence s p u → Suffix u t
  exactAt : d → ∀ {t}, Least a b t ↔ Sequence s p t
  longer : d = false → ∀ {t}, Least a b t → n < (word t).length
theorem Plan.result {a b n p d} (h : Plan (spine a) (spine b) p d)
    (len : d = false → p.length = n) : Result a b n p d := by
  have q := linked a b
  have e := h.iff q
  refine ⟨h.alike,e.1,e.2,fun j k => (h.place q j (baseSuffix _) (.refl _) k).1,?_,?_⟩
  · intro l t
    constructor
    · intro j
      obtain ⟨_,r⟩ := Sequence.exists_of (e.1 ⟨_,j.1⟩) s
      cases (h.place q j (baseSuffix _) (.refl _) r).2.1 l
      exact r
    intro k
    have v : Cleared p := by
      suffices ∀ {z p u}, Sequence z p u → Cleared p from this k
      intro z ps u r
      induction r with
      | stop => simp [Cleared]
      | next x _ ih => exact List.forall_mem_cons.mpr ⟨⟨_,x.1⟩,ih⟩
    obtain ⟨_,j⟩ := (e.2 l v).least
    cases (h.place q j (baseSuffix _) (.refl _) k).2.1 l
    exact j
  intro l t j
  obtain ⟨_,r⟩ := Sequence.exists_of (e.1 ⟨_,j.1⟩) s
  obtain ⟨_,_,u⟩ := ((h.place q j (baseSuffix _) (.refl _) r).2.2 l).add
  rw [← len l,←u,List.length_append,r.length,List.length_cons]
  omega
inductive Layout (a b : Term) (n : Nat) where
  | different (p : ¬ Join a b)
  | tests (l : Tests) (d : Bool) (h : Result a b n l d)
def bottom (n : Nat) (a b : Term) : Layout a b n :=
  match schedule n (spine a) (spine b) with
  | .no h => .different (h (linked a b))
  | .work p d h l => .tests p d (h.result l)
end Starling.Trail
-- Row.Run
namespace Starling.Row
open BT Ray
abbrev Pair := Trail × Trail
inductive Run : Pair → Pair → Prop where
  | take {f g z w l r} : Same f g → Same z w → Run (l,r) ((f,z)::l,(g,w)::r)
  | left {f g z w x y l r} : Prior f g → Eval f ((sa (sa s x) y)) →
      Run ((y,z)::((sa x z),(sa y z))::l,(g,w)::r) ((f,z)::l,(g,w)::r)
  | right {f g z w x y l r} : Prior g f → Eval g ((sa (sa s x) y)) →
      Run ((f,z)::l,(y,w)::((sa x w),(sa y w))::r) ((f,z)::l,(g,w)::r)
abbrev Halts (l r : Trail) := Acc Run (l,r)
def Diverges (l r : Trail) := ¬Halts l r
theorem Run.flip {u v} (h : Run u v) : Run u.swap v.swap := by
  cases h with
  | take p q => exact .take p.symm q.symm
  | left p e => exact .right p e
  | right p e => exact .left p e
theorem swapAcc {p} (h : Acc Run p) : Acc Run p.swap := by
  induction h with
  | intro p _ ih =>
    constructor
    intro q r
    have := ih _ r.flip
    simpa using this
theorem Diverges.flip {l r} (h : Diverges l r) : Diverges r l := fun q => h (swapAcc q)
theorem Diverges.next {l r} (p : Diverges l r) :
    ∃ a b, Run (a,b) (l,r) ∧ Diverges a b := by
  apply Classical.byContradiction
  intro k
  apply p
  constructor
  rintro ⟨a,b⟩ h
  exact Classical.byContradiction fun m => k ⟨a,b,h,m⟩
theorem Diverges.matching {f g z w l r} (p : Diverges ((f,z)::l) ((g,w)::r))
    (h : Same f g) : Same z w ∧ Diverges l r := by
  obtain ⟨_,_,u,q⟩ := p.next
  cases u with
  | take _ m => exact ⟨m,q⟩
  | left k => exact (k.2.2 h).elim
  | right k => exact (k.2.2 h.symm).elim
inductive Split : Trail → Trail → Prop where
  | atHead {l f z a b} : Eval f ((sa (sa s a) b)) →
      Split ((f,z)::l) ((b,z)::((sa a z),(sa b z))::l)
  | later {l l' x} : Split l l' → Split (x::l) (x::l')
theorem Split.prepend {l l'} (h : Split l l') (u : Trail) : Split (u ++ l) (u ++ l') := by
  induction u with
  | nil => exact h
  | cons _ _ ih => exact .later ih
theorem priorDesc {f g x y} (p : Prior g f) (e : Eval f ((sa (sa s x) y))) : Prior g y := by
  have a := (clock_step e).1
  obtain ⟨k,v,_⟩ := p
  rw [a] at k v
  simp only [Clock.up] at k v
  refine ⟨k,by omega,?_⟩
  intro h
  rw [clock_same h] at v
  omega
theorem priorSame {f g x y} (h : Same f g) (e : Eval f ((sa (sa s x) y))) : Prior g y := by
  have a := (clock_step e).1
  rw [clock_same h] at a
  refine ⟨by rw [a]; rfl,by rw [a]; simp only [Clock.up]; omega,?_⟩
  intro k
  rw [clock_same k] at a
  have b := congrArg Clock.time a
  simp only [Clock.up] at b; omega
theorem unsplit {p : Pair} (k : Acc Run p) :
    ∀ {l}, Split l p.1 → Halts l p.2 := by
  induction k with
  | intro p d ih =>
    obtain ⟨u,v⟩ := p
    intro l q
    change Split l u at q
    change Halts l v
    cases q with
    | @later l l' x h =>
      obtain ⟨f,z⟩ := x
      constructor
      intro c a
      cases a with
      | take p m => exact ih _ (.take p m) h
      | left p e => exact ih _ (.left p e) (.later (.later h))
      | right p e => exact ih _ (.right p e) (.later h)
    | @atHead l f z x y e =>
      constructor
      intro c a
      cases a with
      | take h k =>
        obtain ⟨_,_,t,i,j⟩ := h.two e
        have q := d _ (.right (priorSame h e) t)
        exact (q.inv (.take j k)).inv (.take (i.mul k) (j.mul k))
      | left p r =>
        cases r.unique e
        exact Acc.intro _ d
      | right p r => exact ih _ (.right (priorDesc p e) r) (.atHead e)
theorem Diverges.split {l r t} (p : Diverges l r) (s : Split l t) : Diverges t r :=
  fun k => p (unsplit k s)
theorem Diverges.base {f g z w l r} (p : Diverges ((f,z)::l) ((g,w)::r)) : Same z w := by
  suffices ∀ (t : Term × Term) (i j : Trail),
      Diverges ((t.1,z)::i) ((t.2,w)::j) → Same z w from this (f,g) l r p
  intro t
  induction t using lower_wf.induction with
  | h t ih =>
    obtain ⟨_,_⟩ := t
    intro i j k
    obtain ⟨_,_,a,b⟩ := k.next
    cases a with
    | take _ m => exact m
    | left u e => exact ih _ (.left u e) _ _ b
    | right u e => exact ih _ (.right u e) _ _ b
theorem Diverges.clocks {f g z w l r} (p : Diverges ((f,z)::l) ((g,w)::r)) :
    (clock f).infinite = (clock g).infinite := by
  obtain ⟨_,_,a,_⟩ := p.next
  cases a with
  | take h => rw [clock_same h]
  | left k => exact k.1
  | right k => exact k.1.symm
theorem Diverges.terminal {f g z w l r} (p : Diverges ((f,z)::l) ((g,w)::r))
    (h : Stable f) (k : Stable g) : Same f g ∧ Diverges l r := by
  obtain ⟨_,_,a,b⟩ := p.next
  cases a with
  | take t => exact ⟨t,b⟩
  | left _ e => exact (h _ _ e).elim
  | right _ e => exact (k _ _ e).elim
inductive Expand : Trail → Trail → Prop where
  | refl (l) : Expand l l
  | trans {l r u} : Expand l r → Expand r u → Expand l u
  | pair {f x y z} : Eval f ((sa (sa s x) y)) → Expand [(f,z)] [(y,z),((sa x z),(sa y z))]
  | append {l r u v} : Expand l r → Expand u v → Expand (l ++ u) (r ++ v)
theorem Expand.keep {l r t} (h : Expand l r) :
    ∀ {u v}, Diverges (u ++ (l ++ v)) t → Diverges (u ++ (r ++ v)) t := by
  induction h with
  | refl => exact fun p => p
  | trans _ _ i j => exact fun p => j (i p)
  | pair e =>
    intro u v k
    exact k.split ((Split.atHead e).prepend u)
  | @append l r x y _ _ i j =>
    intro u v k
    rw [List.append_assoc] at k ⊢
    have q := i k
    rw [←List.append_assoc] at q ⊢
    exact j q
theorem Diverges.expand {l r t} (h : Diverges l r) (k : Expand l t) : Diverges t r := by
  simpa using k.keep (u := []) (v := []) (by simpa using h)
end Starling.Row
-- Row.Unary
namespace Starling.Row
open BT Ray
inductive Unaries : Term → Nat → Prop where
  | none {t} : ¬Finishes t → Unaries t 0
  | zero : Unaries s 0
  | one {x n} : Unaries x n → Unaries ((sa s x)) (n+1)
  | two {t a b n} : Eval t ((sa (sa s a) b)) → Unaries b n → Unaries t n
theorem Unaries.change {t u n} (p : Unaries t n) (k : Same t u) : Unaries u n := by
  induction p generalizing u with
  | none q => exact .none (fun j => q (sameFin k.symm j))
  | zero => rw [k.zero]; exact .zero
  | one _ ih =>
    obtain ⟨_,rfl,i⟩ := k.one
    exact .one (ih i)
  | two e _ ih =>
    obtain ⟨_,_,f,_,i⟩ := k.two e
    exact .two f (ih i)
theorem countUnary (t) : ∃ n, Unaries t n := by
  obtain ⟨_,r,q⟩ := forest t
  suffices ∀ {u}, Form u → ∃ n, Unaries u n by
    obtain ⟨_,p⟩ := this q
    exact ⟨_,p.change (sensible_same r.join.symm.sensible)⟩
  intro u h
  induction h with
  | dead d => exact ⟨_,.none (deadNever d)⟩
  | zero => exact ⟨_,.zero⟩
  | one _ ih => obtain ⟨_,p⟩ := ih; exact ⟨_,.one p⟩
  | two _ _ _ ih => obtain ⟨_,p⟩ := ih; exact ⟨_,.two (.two _ _) p⟩
  | pair a b => exact ⟨_,.none ((Chain_inner a).product (Chain_inner b))⟩
  | extra => exact ⟨_,.none (zNever _ _ _)⟩
theorem Unaries.down {t b n} (p : Unaries t n) (q : RayPath t ((sa s b))) :
    ∃ k, Unaries b k ∧ n = k+1 := by
  induction p with
  | none h => exact (h (finishPath q (.one _))).elim
  | zero => cases q with | cons e => cases e
  | one a =>
    cases q with
    | refl => exact ⟨_,a,rfl⟩
    | cons e => cases e.one_inv
  | two e _ ih =>
    cases q with
    | refl => cases e.one_inv
    | cons j h => cases e.unique j; exact ih h
theorem noUnaryReturn {t b} (q : RayPath t ((sa s b))) (h : Same t b) : False := by
  obtain ⟨n,k⟩ := countUnary t
  induction n using Nat.strongRecOn with
  | ind n ih =>
    obtain ⟨m,r,e⟩ := k.down q
    exact ih m (by omega) (r.change h.symm)
theorem commonPath {t u x} (p : RayPath t x) (h : Same t u) :
    ∃ y, RayPath u y ∧ Same x y := by
  induction p generalizing u with
  | refl => exact ⟨_,.refl _,h⟩
  | cons e _ ih =>
    obtain ⟨_,_,i,_,b⟩ := h.two e
    obtain ⟨_,q,r⟩ := ih b
    exact ⟨_,.cons i q,r⟩
theorem raysCompare {t u v} (h : RayPath t u) (k : RayPath t v) :
    RayPath u v ∨ RayPath v u := by
  induction h with
  | refl => exact .inl k
  | cons e _ ih =>
    cases k with
    | refl => exact .inr (.cons e ‹_›)
    | cons j r => cases e.unique j; exact ih r
theorem unarySame {t u a b} (h : RayPath t ((sa s a))) (k : RayPath u ((sa s b)))
    (p : Same t u) : Same a b := by
  obtain ⟨_,r,i⟩ := commonPath h p
  obtain ⟨_,rfl,d⟩ := i.one
  rcases raysCompare r k with q|q
  · cases q with
    | refl => exact d
    | cons e => cases e.one_inv
  cases q with
  | refl => exact d
  | cons e => cases e.one_inv
theorem Pass.same {f g} (h : Pass f) (p : Same f g) : Pass g := by
  induction h generalizing g with
  | one => obtain ⟨_,rfl,_⟩ := p.one; exact .one _
  | next e _ ih =>
    obtain ⟨_,_,j,a,b⟩ := p.two e
    cases a.zero
    exact .next j (ih b)
def Mark (f : Term) := ∃ x y, Eval f ((sa (sa s x) y)) ∧ Pass x ∧ Pass y
theorem Mark.inner {f} (h : Mark f) : Inner f := by
  obtain ⟨_,_,e,x,y⟩ := h
  exact .pair e x y
theorem Mark.same {f g} (h : Mark f) (p : Same f g) : Mark g := by
  obtain ⟨_,_,e,x,y⟩ := h
  obtain ⟨_,_,j,a,b⟩ := p.two e
  exact ⟨_,_,j,x.same a,y.same b⟩
theorem Pass.down {f g} (h : Pass f) (k : RayPath f g) : Pass g := by
  induction k with
  | refl => exact h
  | cons e _ ih =>
    cases h with
    | one => cases e.one_inv
    | next j p => cases j.unique e; exact ih p
theorem Mark.unique {f g} (h : Mark f) (k : Mark g) (p : RayPath f g) : f = g := by
  obtain ⟨_,_,e,_,w⟩ := h
  cases p with
  | refl => rfl
  | cons j p => cases j.unique e; exact (k.inner.out (w.down p)).elim
theorem Mark.align {f g z w} (h : Mark f) (k : Mark g)
    (a : RayPath z f) (b : RayPath w g) (d : Same z w) : Same f g := by
  obtain ⟨_,q,p⟩ := commonPath a d
  have n := h.same p
  rcases raysCompare q b with r|r
  · rwa [← n.unique k r]
  rwa [k.unique n r]
theorem clockFin {t} (h : Finishes t) : (clock t).infinite = false := by
  induction h with
  | zero => rw [(clock_stop (by intro a b e; cases e)).1]
  | one => rw [(clock_stop (by intro a b e; cases e.one_inv)).1]
  | more e _ ih => rw [(clock_step e).1]; exact ih
theorem Mark.finite {f} (h : Mark f) : (clock f).infinite = false := by
  obtain ⟨_,_,e,_,q⟩ := h
  exact clockFin (.more e q.finish)
end Starling.Row
-- Row.Flat
namespace Starling.Row
open BT Ray
def tag (z : Term) := if Tower z then 3 else
  match decideHead z with
  | isTrue _ => 2
  | isFalse _ => 1
theorem tag_high (z) (t : Tower z) : tag z = 3 := by simp [tag,t]
theorem tag_low {z} (t : ¬ HasHead z) : tag z = 1 := by
  simp only [tag,if_neg (deadWide t)]
  split
  · contradiction
  · rfl
theorem tag_mid {z} (w : Wide z) (t : HasHead z) : tag z = 2 := by
  simp only [tag,if_neg w]
  split
  · rfl
  · contradiction
theorem tag_bound (z) : 1 ≤ tag z ∧ tag z ≤ 3 := by
  unfold tag
  split
  · decide
  split <;> decide
theorem tag_wide {z} (w : Wide z) : tag z < 3 := by
  simp only [tag,if_neg w]
  split <;> decide
noncomputable def level (f z : Term) :=
  if (clock f).infinite then tag z else
    match peek f with
    | .fixed _ => 0
    | .two .. => 4
theorem level_stable {f z} (h : Stable f) : level f z = 0 := by
  unfold level
  rw [(clock_stop h).1]
  cases peek f with
  | fixed => rfl
  | two _ _ e => exact (h _ _ e).elim
theorem level_mark {f z} (h : Mark f) : level f z = 4 := by
  unfold level
  rw [h.finite]
  obtain ⟨_,_,e,_,_⟩ := h
  cases peek f with
  | fixed n => exact (n _ _ e).elim
  | two => rfl
theorem level_z (i j z) : level (Z i j) z = tag z := by
  unfold level
  rw [(clock_seed _ _).1]
  rfl
inductive Atom (f z : Term) : Prop where
  | fixed : Stable f → Atom f z
  | zach (m n) : f = Z m n → Atom f z
  | repeatable : Mark f → RayPath z f → Atom f z
def Flat (l : Trail) := ∀ p ∈ l, Atom p.1 p.2
def Under (n : Nat) (l : Trail) := Flat l ∧ ∀ p ∈ l, level p.1 p.2 < n
abbrev Light := Under 4
theorem Flat.nil : Flat [] := by simp [Flat]
theorem Flat.cons {f z l} (a : Atom f z) (b : Flat l) : Flat ((f,z)::l) := by
  intro p h
  rcases List.mem_cons.mp h with rfl|k
  · exact a
  exact b _ k
theorem Flat.more {f z l} (h : Flat ((f,z)::l)) : Atom f z ∧ Flat l :=
  ⟨h _ List.mem_cons_self,fun _ k => h _ (List.mem_cons_of_mem _ k)⟩
theorem Flat.add {u v} (h : Flat u) (k : Flat v) : Flat (u ++ v) :=
  List.forall_mem_append.mpr ⟨h,k⟩
theorem Under.nil (n) : Under n [] := ⟨.nil,by simp⟩
theorem Under.add {n u v} (h : Under n u) (k : Under n v) : Under n (u ++ v) :=
  ⟨h.1.add k.1,List.forall_mem_append.mpr ⟨h.2,k.2⟩⟩
theorem Under.one {f z n} (a : Atom f z) (b : level f z < n) :
    Under n [(f,z)] := ⟨.cons a .nil,by simpa using b⟩
theorem Tree.close {R : Term → Term → Prop} {f z n} (h : Tree R f z) (hn : 0 < n)
    (test : ∀ a b, Suffix z b → R a b → Atom a b ∧ level a b < n) :
    ∃ l, Expand [(f,z)] l ∧ Under n l := by
  induction h with
  | leaf k =>
    exact ⟨_,.refl _,.one (.fixed k) (by rwa [level_stable k])⟩
  | cut k =>
    obtain ⟨a,b⟩ := test _ _ .here k
    exact ⟨_,.refl _,.one a b⟩
  | fork e _ _ i j =>
    obtain ⟨_,x,h⟩ := i test
    obtain ⟨_,y,k⟩ := j fun _ _ r => test _ _ ((Suffix.up _ .here).trans r)
    exact ⟨_,.trans (.pair e) (x.append y),h.add k⟩
theorem closeQuiet {f z} (p : Quiet f z) : ∃ l, Expand [(f,z)] l ∧ Light l := by
  apply p.close (by decide)
  rintro _ u _ ⟨i,j,rfl⟩
  exact ⟨.zach i j rfl,by rw [level_z]; have := tag_bound u; omega⟩
theorem closeEdge (f z) : ∃ l, Expand [(f,z)] l ∧ Flat l := by
  have k := finite f z
  suffices ∃ l, Expand [(f,z)] l ∧ Under 5 l by
    obtain ⟨l,g,q⟩ := this
    exact ⟨l,g,q.1⟩
  apply k.close (by decide)
  intro x y _ g
  cases g with
  | zach i j => exact ⟨.zach i j rfl,by rw [level_z]; have := tag_bound y; omega⟩
  | back e a b r =>
    have h : Mark x := ⟨_,_,e,a,b⟩
    exact ⟨.repeatable h r,by rw [level_mark h]; decide⟩
theorem closeTrail (l : Trail) : ∃ v, Expand l v ∧ Flat v := by
  induction l with
  | nil => exact ⟨_,.refl _,.nil⟩
  | cons p _ ih =>
    obtain ⟨x,y⟩ := p
    obtain ⟨_,g,a⟩ := closeEdge x y
    obtain ⟨_,h,b⟩ := ih
    exact ⟨_,g.append h,a.add b⟩
end Starling.Row
-- Row.Turn
namespace Starling.Row
open BT Ray
inductive Copies (z : Term) : Trail → Prop where
  | nil : Copies z []
  | cons {t l} : RayPath t z → Copies z l → Copies z (((sa s z),t)::l)
theorem Copies.snoc {z l} (c : Copies z l) {t} (h : RayPath t z) :
    Copies z (l ++ [((sa s z),t)]) := by
  induction c with
  | nil => exact .cons h .nil
  | cons p _ ih => exact .cons p ih
theorem letters {y} (p : Pass y) (z) :
    ∃ b l, RayPath y ((sa s b)) ∧ Copies z l ∧ Expand [(y,z)] (((sa s b),z)::l) := by
  induction p with
  | one b => exact ⟨_,_,.refl _,.nil,.refl _⟩
  | next e h ih =>
    obtain ⟨_,_,q,c,k⟩ := ih
    exact ⟨_,_,.cons e q,c.snoc (h.path z),.trans (.pair e) (k.append (.refl [_]))⟩
theorem remainder {v f w} (r : RayPath v f) (p : Inner f) (k : Inner w) :
    ∃ l, Expand [(v,w)] ((f,w)::l) ∧ Light l := by
  induction r with
  | refl => exact ⟨[],.refl _,.nil _⟩
  | @cons _ a _ _ e q ih =>
    obtain ⟨_,u,x⟩ := ih p
    obtain ⟨_,v,y⟩ := closeQuiet (residue (Inner.rise q p) k a)
    exact ⟨_,.trans (.pair e) (u.append v),x.add y⟩
theorem turn {f z} (m : Mark f) (q : RayPath z f) :
    ∃ b w l r, RayPath z ((sa s b)) ∧ RayPath w f ∧ Copies z l ∧ Light r ∧
      Expand [(f,z)] (((sa s b),z)::(l ++ (f,w)::r)) := by
  obtain ⟨x,y,e,h,k⟩ := m
  have p := Inner.pair e h k
  obtain ⟨_,_,a,c,t⟩ := letters k z
  have d := (k.path z).trans q
  obtain ⟨_,u,l⟩ := remainder ((h.path z).trans q) p (Inner.rise d p)
  exact ⟨_,_,_,_,q.trans (.cons e a),d,c,l,.trans (.pair e) (t.append u)⟩
theorem Diverges.turn {f z l r} (h : Diverges ((f,z)::l) r) (m : Mark f) (q : RayPath z f) :
    ∃ b w u v, RayPath z ((sa s b)) ∧ RayPath w f ∧ Copies z u ∧ Light v ∧
      Diverges (((sa s b),z)::(u ++ (f,w)::(v ++ l))) r := by
  obtain ⟨b,w,u,v,k,a,c,d,e⟩ := Row.turn m q
  have j := h.expand (e.append (.refl l))
  exact ⟨_,_,_,_,k,a,c,d,by simpa using j⟩
theorem singleStable (x) : Stable ((sa s x)) := by
  intro _ _ e
  cases e.one_inv
theorem Diverges.shifted {z w f u l r b}
    (h : Diverges (((sa s z),w)::l) ((f,u)::r))
    (p : RayPath w z) (a : RayPath z ((sa s b)))
    (m : Mark f) (q : RayPath u f) : False := by
  obtain ⟨_,_,_,_,c,_,_,_,i⟩ := h.flip.turn m q
  have j := (i.flip.terminal (singleStable _) (singleStable _)).1
  obtain ⟨_,e,t⟩ := j.one
  cases e
  exact noUnaryReturn a (t.trans (unarySame c (p.trans a) h.base.symm))
theorem Diverges.leftEmpty {l} (p : Diverges [] l) : False := by
  obtain ⟨_,_,h,_⟩ := p.next
  cases h
theorem Diverges.noSeed {f z i j w l r} (p : Diverges ((f,z)::l) ((Z i j,w)::r))
    (a : (clock f).infinite = false) : False := by
  have e := p.clocks
  rw [a,(clock_seed _ _).1] at e
  contradiction
theorem Diverges.consume {t l r z b} (p : Diverges (t ++ l) r) (q : Flat r)
    (h : Copies z t) (k : RayPath z ((sa s b))) :
    ∃ u v, r = u ++ v ∧ Flat v ∧ Diverges l v := by
  induction h generalizing r with
  | nil => exact ⟨[],_,rfl,q,p⟩
  | cons a _ ih =>
    cases r with
    | nil => exact p.flip.leftEmpty.elim
    | cons o r =>
      obtain ⟨f,w⟩ := o
      rw [List.cons_append] at p
      obtain ⟨e,g⟩ := q.more
      cases e with
      | fixed x =>
        obtain ⟨u,v,rfl,h,m⟩ := ih (p.terminal (singleStable _) x).2 g
        exact ⟨_::u,_,rfl,h,m⟩
      | zach i j e =>
        subst f
        exact (p.noSeed (by rw [(clock_stop (singleStable _)).1])).elim
      | repeatable m r => exact (p.shifted a k m r).elim
theorem Diverges.peel {l r f z}
    (p : Diverges ((f,z)::l) r) (q : Flat r)
    (m : Mark f) (h : RayPath z f) :
    ∃ t u v, Light t ∧ r = u ++ v ∧ Flat v ∧ Diverges (t ++ l) v := by
  induction r using (measure List.length).wf.induction generalizing l z with
  | h r ih =>
    cases r with
    | nil => exact p.flip.leftEmpty.elim
    | cons o r =>
      obtain ⟨g,w⟩ := o
      obtain ⟨a,d⟩ := q.more
      cases a with
      | fixed k =>
        obtain ⟨_,x,_,u,c,b,e,j,t⟩ := p.turn m h
        obtain ⟨v,y,rfl,s,i⟩ := (t.terminal (singleStable _) k).2.consume d e c
        have lt : y.length < ((g,w)::(v ++ y)).length := by simp
        obtain ⟨n,o,r,z,rfl,x,l⟩ := ih y lt i s b
        exact ⟨_,(g,w)::(v ++ o),_,z.add j,by simp,x,by simpa using l⟩
      | zach i j e => subst g; exact (p.noSeed m.finite).elim
      | repeatable n k =>
        exact ⟨[],[_],_,.nil _,rfl,d,(p.matching (m.align n h k p.base)).2⟩
end Starling.Row
-- Row.Zachos
namespace Starling.Row
open BT Ray
theorem sameWide {a b} (h : Same a b) (w : Wide a) : Wide b := by
  intro t
  exact wide_red w (h.symm.normal (towerNormal t)) t
theorem tag_same {a b} (h : Same a b) : tag a = tag b := by
  by_cases t : Tower a
  · have u : Tower b := Classical.byContradiction fun p => sameWide h.symm p t
    rw [tag_high _ t,tag_high _ u]
  have u := sameWide h t
  by_cases d : HasHead a
  · have k : HasHead b := Classical.byContradiction fun p => h.symm.dead p d
    rw [tag_mid t d,tag_mid u k]
  rw [tag_low d,tag_low (h.dead d)]
theorem zLower (k i j z) : ∃ t,
    Expand [((sa (G k) z),(sa (Z i j) z))] t ∧ Under (tag z) t := by
  have v := dullWide (zDull i j z)
  by_cases h : Tower z
  · rw [tag_high _ h]
    apply (zResidue k i j z).close (by decide)
    rintro _ u x ⟨m,n,rfl⟩
    exact ⟨.zach m n rfl,by rw [level_z]; exact tag_wide (wideUp x v)⟩
  have a : ¬ HasHead ((sa (Z i j) z)) := productDull (G_wide _) (G_wide _) h
  by_cases b : HasHead z
  · rw [tag_mid h b]
    have q : Tree (fun f w => Seed f w ∧ ¬HasHead w) ((sa (G k) z)) ((sa (Z i j) z)) :=
      deadBase (fun _ _ => .cut ⟨⟨_,_,rfl⟩,a⟩) a _
    apply q.close (by decide)
    rintro _ _ _ ⟨⟨m,n,rfl⟩,d⟩
    exact ⟨.zach m n rfl,by rw [level_z,tag_low d]; decide⟩
  rw [tag_low b]
  have q : Tree (fun _ _ => False) ((sa (G k) z)) ((sa (Z i j) z)) := deadPower b _ a
  exact q.close (by decide) (by intros; contradiction)
theorem seeded {m n t} (p : RayPath (Z m n) t) (z) :
    ∃ l, Expand [(Z m n,z)] ((t,z)::l) ∧ Under (tag z) l := by
  suffices ∀ {u t}, RayPath u t → ∀ {i j}, u = Z i j →
      ∃ l, Expand [(u,z)] ((t,z)::l) ∧ Under (tag z) l from this p rfl
  intro u t h
  induction h with
  | refl => exact fun _ => ⟨[],.refl _,.nil _⟩
  | cons e _ ih =>
    rintro i j rfl
    obtain ⟨k,a,b,r⟩ := zStep i j
    cases r.unique e
    obtain ⟨_,q,s⟩ := ih (i := a) (j := b) rfl
    obtain ⟨_,t,h⟩ := zLower k a b z
    exact ⟨_,.trans (.pair r) (q.append t),s.add h⟩
theorem Diverges.seeds {m n i j z w l r}
    (p : Diverges ((Z m n,z)::l) ((Z i j,w)::r)) :
    ∃ u v, Under (tag z) u ∧ Under (tag z) v ∧ Diverges (u ++ l) (v ++ r) := by
  let k := max n j
  obtain ⟨u,x,b⟩ := seeded (m := m) (z_later (show n ≤ k from Nat.le_max_left _ _)) z
  obtain ⟨v,y,c⟩ := seeded (m := i) (z_later (show j ≤ k from Nat.le_max_right _ _)) w
  have q := ((p.expand (x.append (.refl l))).flip.expand (y.append (.refl r))).flip
  exact ⟨u,v,b,tag_same p.base ▸ c,(q.matching (.refl _)).2⟩
end Starling.Row
-- Row.Termination
namespace Starling.Row
open BT Ray
noncomputable def count (i : Nat) : Trail → Nat
  | [] => 0
  | (f,z)::l => (if level f z = i then 1 else 0) + count i l
theorem count_add (i) (l r : Trail) : count i (l ++ r) = count i l + count i r := by
  induction l with
  | nil => simp [count]
  | cons p _ ih =>
    obtain ⟨_,_⟩ := p
    simp [count,ih,Nat.add_assoc]
theorem Under.zero {n l} (k : Under n l) {i} (h : n ≤ i) : count i l = 0 := by
  induction l with
  | nil => rfl
  | cons p _ ih =>
    obtain ⟨a,b⟩ := p
    have d : level a b < n := k.2 _ List.mem_cons_self
    have q := ih ⟨k.1.more.2,fun _ e => k.2 _ (List.mem_cons_of_mem _ e)⟩
    simp only [count,if_neg (show level a b ≠ i by omega),q,Nat.zero_add]
def Failed (l r : Trail) := Flat l ∧ Flat r ∧ Diverges l r
theorem Failed.flip {l r} (h : Failed l r) : Failed r l := ⟨h.2.1,h.1,h.2.2.flip⟩
theorem Failed.left {l r} (h : Failed l r) : l ≠ [] :=
  fun e => (e ▸ h.2.2 : Diverges [] r).leftEmpty
def Smaller (a b l r : Trail) :=
  (∃ i, 1 ≤ i ∧ i ≤ 4 ∧
    count i a + count i b < count i l + count i r ∧
    ∀ j, i < j → j ≤ 4 → count j a + count j b = count j l + count j r) ∨
  ((∀ j, 1 ≤ j → count j a + count j b = count j l + count j r) ∧
    a.length+b.length < l.length+r.length)
theorem Smaller.flip {a b l r} (p : Smaller a b l r) : Smaller b a r l := by
  unfold Smaller at *
  simpa only [Nat.add_comm] using p
theorem Failed.repeated {f z l r} (h : Failed ((f,z)::l) r) (m : Mark f) (p : RayPath z f) :
    ∃ a b, Failed a b ∧ Smaller a b ((f,z)::l) r := by
  obtain ⟨t,u,v,k,rfl,x,y⟩ := h.2.2.peel h.2.1 m p
  refine ⟨_,_,⟨k.1.add h.1.more.2,x,y⟩,.inl ⟨4,by decide,by decide,?_,by intros; omega⟩⟩
  simp only [count_add,count,level_mark m,k.zero (Nat.le_refl _),ite_true]
  omega
theorem Failed.zachs {m n i j z w l r}
    (h : Failed ((Z m n,z)::l) ((Z i j,w)::r)) :
    ∃ a b, Failed a b ∧ Smaller a b ((Z m n,z)::l) ((Z i j,w)::r) := by
  obtain ⟨u,v,k,q,p⟩ := h.2.2.seeds
  have t := tag_bound z
  have y := tag_same h.2.2.base
  refine ⟨_,_,⟨k.1.add h.1.more.2,q.1.add h.2.1.more.2,p⟩,.inl ⟨tag z,t.1,by omega,?_,?_⟩⟩
  · simp only [count_add,count,level_z,←y,k.zero (Nat.le_refl _),q.zero (Nat.le_refl _),ite_true]
    omega
  · intro j d _
    simp only [count_add,count,level_z,←y,k.zero (Nat.le_of_lt d),q.zero (Nat.le_of_lt d),
      if_neg (Nat.ne_of_lt d)]
theorem Failed.step {l r} (h : Failed l r) :
    ∃ a b, Failed a b ∧ Smaller a b l r := by
  cases l with
  | nil => exact (h.left rfl).elim
  | cons u l =>
    cases r with
    | nil => exact (h.flip.left rfl).elim
    | cons v r =>
      obtain ⟨f,z⟩ := u
      obtain ⟨g,w⟩ := v
      obtain ⟨p,q,d⟩ := h
      obtain ⟨a,x⟩ := p.more
      obtain ⟨b,y⟩ := q.more
      have h := (show Failed _ _ from ⟨p,q,d⟩)
      cases a with
      | repeatable m r => exact h.repeated m r
      | zach i j e =>
        subst f
        cases b with
        | zach k m e => subst g; exact h.zachs
        | fixed u => exact (d.flip.noSeed (by rw [(clock_stop u).1])).elim
        | repeatable m _ => exact (d.flip.noSeed m.finite).elim
      | fixed u =>
        cases b with
        | repeatable m r =>
          obtain ⟨_,_,v,k⟩ := h.flip.repeated m r
          exact ⟨_,_,v.flip,k.flip⟩
        | zach i j e => subst g; exact (d.noSeed (by rw [(clock_stop u).1])).elim
        | fixed v =>
          refine ⟨_,_,⟨x,y,(d.terminal u v).2⟩,.inr ⟨?_,by simp; omega⟩⟩
          intro j t
          simp [count,level_stable u,level_stable v,show 0 ≠ j by omega]
theorem noFailure {l r} (h : Failed l r) : False := by
  obtain ⟨a,b,d,k⟩ := h.step
  exact noFailure d
termination_by (count 4 l + count 4 r, count 3 l + count 3 r, count 2 l + count 2 r,
    count 1 l + count 1 r, l.length + r.length)
decreasing_by
  rcases k with ⟨i,u,v,p,q⟩|⟨e,g⟩
  · have x := q 4
    have y := q 3
    have z := q 2
    have t : i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
    rcases t with rfl|rfl|rfl|rfl
    · rw [x (by decide) (by decide),y (by decide) (by decide),z (by decide) (by decide)]
      exact Prod.Lex.right _ (Prod.Lex.right _ (Prod.Lex.right _ (Prod.Lex.left _ _ p)))
    · rw [x (by decide) (by decide),y (by decide) (by decide)]
      exact Prod.Lex.right _ (Prod.Lex.right _ (Prod.Lex.left _ _ p))
    · rw [x (by decide) (by decide)]
      exact Prod.Lex.right _ (Prod.Lex.left _ _ p)
    · exact Prod.Lex.left _ _ p
  rw [e 4 (by decide),e 3 (by decide),e 2 (by decide),e 1 (by decide)]
  exact Prod.Lex.right _ (Prod.Lex.right _ (Prod.Lex.right _ (Prod.Lex.right _ g)))
theorem run_wf : WellFounded Run := by
  constructor
  rintro ⟨l,r⟩
  apply Classical.byContradiction
  intro k
  obtain ⟨_,a,p⟩ := closeTrail l
  obtain ⟨_,b,q⟩ := closeTrail r
  exact noFailure ⟨q,p,((show Diverges l r from k).expand a).flip.expand b⟩
end Starling.Row
-- Row.Decision
namespace Starling.Row
open BT Ray Trail
inductive Verdict (l r : Trail) where
  | no (p : ∀ {a b k}, Linked l r a b k → ¬ Join a b)
  | yes (q : Tests) (p : Plan l r q true)
def Verdict.back {l r u v}
    (k : ∀ {a b x}, Linked l r a b x → Linked u v a b x) :
    Verdict u v → Verdict l r
  | .no h => .no (fun i => h (k i))
  | .yes q p => .yes q ⟨p.alike,fun i => p.iff (k i),fun i => p.place (k i)⟩
def Verdict.push {l r f g z w} (h : Same f g) :
    Verdict l r → Verdict ((f,z)::l) ((g,w)::r)
  | .no n => .no (fun k j => n (k.advance (k.equal h j)) j)
  | .yes q p => .yes ((f,g)::q) (Plan.step h id p)
section
local instance (priority := high) : WellFoundedRelation (Trail × Trail) where
  rel := Run
  wf := run_wf
def solve (l r : Trail) : Verdict l r :=
  match l,r with
  | [],[] => .yes [] .stop
  | [],_::_ => .no (fun h => h.endClash)
  | _::_,[] => .no (fun h => h.flip.endClash ∘ Join.symm)
  | (f,z)::xs,(g,w)::ys =>
    if h : (clock f).infinite = (clock g).infinite then
      match decideSame f g with
      | isTrue t =>
        match decideSame z w with
        | isTrue b => .push t (solve xs ys)
        | isFalse b => .no (fun i => (b (sensible_same i.base.1.sensible)).elim)
      | isFalse n =>
        if k : (clock g).time ≤ (clock f).time then
          have a : Prior f g := ⟨h,k,n⟩
          match peek f with
          | .fixed p => .no (fun i => i.impossible (fun d =>
              d.1.impossible d.2.1 d.2.2 a.notSeen p))
          | .two x y e => .back (fun i => i.shift a e)
              (solve ((y,z)::((sa x z),(sa y z))::xs) ((g,w)::ys))
        else
          have a : Prior g f := ⟨h.symm,by omega,fun t => n t.symm⟩
          match peek g with
          | .fixed p => .no (fun i => i.impossible (fun d =>
              d.2.1.impossible d.1 d.2.2.symm a.notSeen p))
          | .two x y e => .back (fun i => (i.flip.shift a e).flip)
              (solve ((f,z)::xs) ((y,w)::((sa x w),(sa y w))::ys))
    else .no (fun i => i.impossible (fun d => h (d.1.clocks d.2.1 d.2.2)))
termination_by (l,r)
decreasing_by
  · exact Run.take t b
  · exact Run.left a e
  · exact Run.right a e
end
inductive Answer (a b : Term) where
  | different (p : ¬ Join a b)
  | tests (l : Tests) (ok : Alike l) (iff : Join a b ↔ Cleared l)
      (exactAt : ∀ {t}, Least a b t ↔ Sequence s l t)
def compare (a b : Term) : Answer a b :=
  match solve (spine a) (spine b) with
  | .no p => .different (p (linked _ _))
  | .yes l h =>
    let k := h.result (n := l.length) (fun _ => rfl)
    .tests l k.alike ⟨k.required,k.sufficient rfl⟩ (k.exactAt rfl)
end Starling.Row
-- Level.Forest
namespace Starling.Level
open BT
abbrev Rel := Term → Term → Prop
class Frame (R : Rel) : Prop where
  incl : ∀ {t u}, Join t u → R t u
  sym : ∀ {t u}, R t u → R u t
  trans : ∀ {t u v}, R t u → R u v → R t v
  app : ∀ {f g z w}, R f g → R z w → R ((sa f z)) ((sa g w))
  same : ∀ {t u}, R t u → Same t u
  unit : ∀ {x y}, R ((sa s x)) ((sa s y)) → R x y
  fork : ∀ {f g z w x y a b}, Same f g → R z w →
    Eval f ((sa (sa s x) y)) → Eval g ((sa (sa s a) b)) →
    (R f g ↔ R y b ∧ R ((sa x z)) ((sa a w)))
namespace Frame
variable {R : Rel} [Frame R]
theorem refl (t) : R t t := incl (.refl _)
theorem jump {f g z w x y} (p : R f g) (q : R z w) (h : Eval f ((sa (sa s x) y))) :
    ∃ a b, Eval g ((sa (sa s a) b)) ∧ R y b ∧ R ((sa x z)) ((sa a w)) := by
  obtain ⟨_,_,e,_⟩ := (same p).two h
  exact ⟨_,_,e,(fork (same p) q h e).mp p⟩
end Frame
instance sameFrame : Frame Same where
  incl j := sensible_same j.sensible
  sym := Same.symm
  trans := Same.trans
  app := Same.mul
  same := id
  unit h := by obtain ⟨_,e,j⟩ := h.one; cases e; exact j
  fork h k e r :=
    ⟨fun _ => ⟨(h.parts e r).2,(h.parts e r).1.mul k⟩,fun _ => h⟩
instance joinFrame : Frame Join where
  incl := id
  sym := Join.symm
  trans := Join.trans
  app := Join.app
  same j := sensible_same j.sensible
  unit h := by
    obtain ⟨_,e,j⟩ := (sensible_same h.sensible).one
    cases e
    exact (((Same.refl _).factor j).mp h).2
  fork h k e r := by
    rw [eval_join_iff e r,(h.parts e r).1.factor (sensible_same k.sensible)]
    exact ⟨fun l => ⟨l.2,l.1,k⟩,fun l => ⟨l.2.1,l.1⟩⟩
inductive Leaves (R : Rel) : Term → Term → Trail → Prop where
  | one {f g z w} : R f g → R z w → Leaves R f z [(g,w)]
  | two {f z x y l r} : Eval f ((sa (sa s x) y)) → Leaves R y z l →
      Leaves R ((sa x z)) ((sa y z)) r → Leaves R f z (l ++ r)
inductive Forest (R : Rel) : Trail → Trail → Prop where
  | nil : Forest R [] []
  | cons {f z l r t} : Leaves R f z l → Forest R r t → Forest R ((f,z)::r) (l ++ t)
def Match (R : Rel) (l r : Trail) := ∃ t, Forest R l t ∧ Forest R r t
variable {R : Rel} {f g z w x y : Term} {l r u v t : Trail}
theorem Leaves.forest (p : Leaves R f z l) : Forest R [(f,z)] l := by
  simpa only [List.append_nil] using Forest.cons p .nil
theorem Forest.append (p : Forest R l r) (q : Forest R u v) :
    Forest R (l ++ u) (r ++ v) := by
  induction p with
  | nil => exact q
  | cons a _ i => rw [List.cons_append,List.append_assoc]; exact .cons a i
theorem Forest.divide (p : Forest R (l ++ r) t) :
    ∃ u v, t = u ++ v ∧ Forest R l u ∧ Forest R r v := by
  induction l generalizing t with
  | nil => exact ⟨[],_,rfl,.nil,p⟩
  | cons _ l ih =>
    cases p with
    | cons a b =>
      obtain ⟨_,_,rfl,k,j⟩ := ih b
      exact ⟨_,_,(List.append_assoc ..).symm,.cons a k,j⟩
theorem Forest.one (p : Forest R [(f,z)] l) : Leaves R f z l := by
  cases p with
  | cons a b => cases b; simpa using a
theorem Forest.last (p : Forest R (l ++ [(f,z)]) t) :
    ∃ u v, t = u ++ v ∧ Forest R l u ∧ Leaves R f z v := by
  obtain ⟨_,_,e,a,b⟩ := p.divide
  exact ⟨_,_,e,a,b.one⟩
theorem Forest.map {Q : Rel} (p : Forest R l r) (i : ∀ {a b}, R a b → Q a b) :
    Forest Q l r := by
  induction p with
  | nil => exact .nil
  | cons a _ ih =>
    refine .cons ?_ ih
    clear ih
    induction a with
    | one p q => exact .one (i p) (i q)
    | two e _ _ x y => exact .two e x y
theorem Match.map {Q : Rel} (p : Match R l r) (i : ∀ {a b}, R a b → Q a b) :
    Match Q l r := by
  obtain ⟨_,a,b⟩ := p
  exact ⟨_,a.map i,b.map i⟩
theorem Match.sym (p : Match R l r) : Match R r l := by
  obtain ⟨_,a,b⟩ := p; exact ⟨_,b,a⟩
theorem Match.append (p : Match R l r) (q : Match R u v) :
    Match R (l ++ u) (r ++ v) := by
  obtain ⟨_,a,b⟩ := p
  obtain ⟨_,d,e⟩ := q
  exact ⟨_,a.append d,b.append e⟩
variable [Frame R]
open Starling.Level.Frame
theorem Forest.refl (l) : Forest R l l := by
  induction l with
  | nil => exact .nil
  | cons h _ i =>
    obtain ⟨_,_⟩ := h
    exact .cons (.one (Frame.refl _) (Frame.refl _)) i
theorem Leaves.change (p : Leaves R f z l) (a : R f g) (b : R z w) :
    Leaves R g w l := by
  induction p generalizing g w with
  | one k i => exact .one (trans (sym a) k) (trans (sym b) i)
  | two e _ _ i j =>
    obtain ⟨_,_,d,k,m⟩ := jump a b e
    exact .two d (i k b) (j m (app k b))
theorem Leaves.trans (p : Leaves R f z l) (q : Forest R l t) : Leaves R f z t := by
  induction p generalizing t with
  | one a b => exact q.one.change (sym a) (sym b)
  | two e _ _ i j =>
    obtain ⟨_,_,rfl,h,k⟩ := q.divide
    exact .two e (i h) (j k)
theorem Forest.trans (p : Forest R l r) (q : Forest R r t) : Forest R l t := by
  induction p generalizing t with
  | nil => exact q
  | cons a _ i =>
    obtain ⟨_,_,rfl,h,k⟩ := q.divide
    exact .cons (a.trans h) (i k)
theorem Leaves.common (p : Leaves R f z l) (q : Leaves R f z r) : Match R l r := by
  induction p generalizing r with
  | one a b => exact ⟨_,(q.change a b).forest,.refl _⟩
  | two e x y i j =>
    cases q with
    | one a b => exact ⟨_,.refl _,((Leaves.two e x y).change a b).forest⟩
    | two k a b => cases k.unique e; exact (i a).append (j b)
theorem Forest.common (p : Forest R t l) (q : Forest R t r) : Match R l r := by
  induction p generalizing r with
  | nil => cases q; exact ⟨_,.nil,.nil⟩
  | cons h _ i => cases q with | cons a b => exact (h.common a).append (i b)
theorem Match.refl (l) : Match R l l := ⟨_,.refl _,.refl _⟩
theorem Match.trans (p : Match R l r) (q : Match R r t) : Match R l t := by
  obtain ⟨_,a,b⟩ := p
  obtain ⟨_,h,k⟩ := q
  obtain ⟨_,u,v⟩ := b.common h
  exact ⟨_,a.trans u,k.trans v⟩
theorem Match.edge (a : R f g) (b : R z w) : Match R [(f,z)] [(g,w)] :=
  ⟨_,(Leaves.one a b).forest,.refl _⟩
theorem Match.step (e : Eval f ((sa (sa s x) y))) (z) :
    Match R [(f,z)] [(y,z),((sa x z),(sa y z))] :=
  ⟨_,(Leaves.two e (.one (Frame.refl _) (Frame.refl _))
    (.one (Frame.refl _) (Frame.refl _))).forest,.refl _⟩
end Starling.Level
-- Level.Align
namespace Starling.Level
open BT Ray Starling.Level.Frame
variable {R : Rel} [Frame R] {f g z w x y a b : Term} {l r u v t : Trail}
omit [Frame R] in
theorem Leaves.first (p : Leaves R f z l) :
    ∃ h k t x, l = (h,k)::t ∧ RayPath f x ∧ R x h ∧ R z k := by
  induction p with
  | one a b => exact ⟨_,_,_,_,rfl,.refl _,a,b⟩
  | two e _ _ i _ =>
    obtain ⟨_,_,_,_,rfl,p,h,k⟩ := i
    exact ⟨_,_,_,_,rfl,.cons e p,h,k⟩
theorem heights (p : Same f g) (q : Same z w) : height ((sa f z)) = height ((sa g w)) :=
  height_alike (same_iff_sensible.mp p) (same_iff_sensible.mp q)
theorem Leaves.last (p : Leaves R f z l) :
    ∃ h k t, l = t ++ [(h,k)] ∧ height ((sa h k)) ≤ height ((sa f z)) := by
  induction p with
  | one a b => exact ⟨_,_,[],rfl,Nat.le_of_eq (heights (same a).symm (same b).symm)⟩
  | two e _ _ _ i =>
    obtain ⟨_,_,_,rfl,d⟩ := i
    exact ⟨_,_,_,(List.append_assoc ..).symm,by rw [height_jump (.root e)]; omega⟩
theorem Leaves.low_ne (p : Leaves R y z l) (e : Eval f ((sa (sa s x) y))) (h : Same f a)
    (t : (a,b)::u = l ++ v) : False := by
  obtain ⟨_,_,_,_,rfl,k,j,_⟩ := p.first
  cases t
  exact no_return _ ⟨_,_,_,e,k,h.trans (same j).symm⟩
theorem Leaves.high_ne (p : Leaves R ((sa x z)) ((sa y z)) l) (e : Eval f ((sa (sa s x) y)))
    (h : Same f a) (k : Same z b) (t : u ++ [(a,b)] = v ++ l) : False := by
  obtain ⟨_,_,_,rfl,d⟩ := p.last
  rw [← List.append_assoc] at t
  have r := congrArg List.getLast? t
  simp at r
  rcases r with ⟨rfl,rfl⟩
  rw [← heights h k, height_jump (.root e)] at d
  omega
theorem Leaves.lower (p : Leaves R f z l) (q : Leaves R g w r)
    (h : Same f g) (k : Same z w) (t : l ++ u = r ++ v) :
    R f g ∧ R z w ∧ u = v := by
  induction p generalizing g w r u v with
  | one i j =>
    cases q with
    | one m n =>
      simp only [List.singleton_append,List.cons.injEq,Prod.mk.injEq] at t
      obtain ⟨⟨rfl,rfl⟩,rfl⟩ := t
      exact ⟨Frame.trans i (Frame.sym m),Frame.trans j (Frame.sym n),rfl⟩
    | two e c _ =>
      rw [List.append_assoc] at t
      exact (c.low_ne e (h.symm.trans (same i)) t).elim
  | two e a _ ih ik =>
    cases q with
    | one i _ =>
      rw [List.append_assoc] at t
      exact (a.low_ne e (h.trans (same i)) t.symm).elim
    | two d m n =>
      rw [List.append_assoc,List.append_assoc] at t
      have s := h.parts e d
      obtain ⟨i,j,o⟩ := ih m s.2 k t
      obtain ⟨c,_,b⟩ := ik n (s.1.mul k) (s.2.mul k) o
      exact ⟨(fork h j e d).mpr ⟨i,c⟩,j,b⟩
theorem Leaves.upper (p : Leaves R f z l) (q : Leaves R g w r)
    (h : Same f g) (k : Same z w) (t : u ++ l = v ++ r) :
    R f g ∧ R z w ∧ u = v := by
  induction p generalizing g w r u v with
  | one i j =>
    cases q with
    | one m n =>
      have e := congrArg List.getLast? t
      simp at e
      obtain ⟨rfl,rfl⟩ := e
      exact ⟨Frame.trans i (Frame.sym m),Frame.trans j (Frame.sym n),List.append_cancel_right t⟩
    | two e _ c =>
      rw [← List.append_assoc] at t
      exact (c.high_ne e (h.symm.trans (same i)) (k.symm.trans (same j)) t).elim
  | two e _ a ih ik =>
    cases q with
    | one i j =>
      rw [← List.append_assoc] at t
      exact (a.high_ne e (h.trans (same i)) (k.trans (same j)) t.symm).elim
    | two d m n =>
      rw [← List.append_assoc,← List.append_assoc] at t
      have s := h.parts e d
      obtain ⟨c,_,o⟩ := ik n (s.1.mul k) (s.2.mul k) t
      obtain ⟨i,j,b⟩ := ih m s.2 k o
      exact ⟨(fork h j e d).mpr ⟨i,c⟩,j,b⟩
theorem Match.base (p : Match R ((f,z)::l) ((g,w)::r)) :
    R z w ∧ ∃ x y, RayPath f x ∧ RayPath g y ∧ R x y := by
  obtain ⟨t,a,b⟩ := p
  generalize e : t = t' at b
  cases a with
  | cons h _ =>
    obtain ⟨_,_,_,_,a,m,i,j⟩ := h.first
    cases b with
    | cons t _ =>
      obtain ⟨_,_,_,_,d,n,c,k⟩ := t.first
      rw [a,d] at e
      simp only [List.cons_append,List.cons.injEq,Prod.mk.injEq] at e
      obtain ⟨⟨rfl,rfl⟩,_⟩ := e
      exact ⟨Frame.trans j (Frame.sym k),_,_,m,n,Frame.trans i (Frame.sym c)⟩
theorem Match.take (p : Match R ((f,z)::l) ((g,w)::r)) (h : Same f g) :
    R f g ∧ R z w ∧ Match R l r := by
  have k := same p.base.1
  obtain ⟨t,a,b⟩ := p
  generalize e : t = t' at b
  cases a with
  | cons i l =>
    cases b with
    | cons j r =>
      obtain ⟨m,n,q⟩ := i.lower j h k e
      subst_vars
      exact ⟨m,n,_,l,r⟩
theorem Match.top (p : Match R (l ++ [(f,z)]) (r ++ [(g,w)]))
    (h : Same f g) (k : Same z w) : R f g ∧ R z w ∧ Match R l r := by
  obtain ⟨_,a,b⟩ := p
  obtain ⟨_,_,e,l,i⟩ := a.last
  obtain ⟨_,_,d,r,j⟩ := b.last
  obtain ⟨m,n,q⟩ := i.upper j h k (e.symm.trans d)
  subst_vars
  exact ⟨m,n,_,l,r⟩
end Starling.Level
-- Level.Refine
namespace Starling.Level
open BT Trail
def Next (R : Rel) (a b) := Match R (spine a) (spine b)
variable {R : Rel} [Frame R] {a b c d f g x y z w : Term} {l r : Trail}
theorem Leaves.wrap (p : Leaves R f z l) (h : R z w) :
    R ((sa f z)) (Starling.wrap (l.map Prod.fst) w) := by
  induction p generalizing w with
  | one i _ => exact Frame.app i h
  | two e _ _ left right =>
    rw [List.map_append,wrap_append]
    exact Frame.trans (Frame.incl (Jump.root e).red.join) (right (left h))
theorem Forest.wrap (p : Forest R l r) (q : Covers l z a) (h : R z w) :
    R a (Starling.wrap (r.map Prod.fst) w) := by
  induction p generalizing z w with
  | nil => cases q with | stop j => exact Frame.trans (Frame.incl j.symm) h
  | cons i _ ih =>
    cases q with
    | step j k =>
      rw [List.map_append,wrap_append]
      exact ih k (i.wrap (Frame.trans (Frame.incl j.symm) h))
namespace Next
theorem down (p : Next R a b) : R a b := by
  obtain ⟨_,i,j⟩ := p
  exact Frame.trans (i.wrap (covered _) (Frame.refl _))
    (Frame.sym (j.wrap (covered _) (Frame.refl _)))
theorem refl (a) : Next R a a := Match.refl _
omit [Frame R] in
theorem symm (p : Next R a b) : Next R b a := Match.sym p
theorem trans (p : Next R a b) (q : Next R b c) : Next R a c := Match.trans p q
theorem mul (p : R a b) (q : Next R z w) : Next R ((sa a z)) ((sa b w)) :=
  Match.append q (Match.edge p q.down)
theorem factor (p : Same f g) (q : Same z w) :
    Next R ((sa f z)) ((sa g w)) ↔ R f g ∧ Next R z w := by
  refine ⟨fun m => ?_,fun k => mul k.1 k.2⟩
  have d := Match.top m p q
  exact ⟨d.1,d.2.2⟩
theorem step (h : Step a b) : Next R a b := by
  induction h with
  | base x y z =>
    simp only [Next,spine,List.append_assoc,List.singleton_append]
    exact Match.append (Match.refl _) (Match.step (.two _ _) _)
  | left _ _ i => exact mul i.down (refl _)
  | right _ _ i => exact mul (Frame.refl _) i
theorem red (h : Red a b) : Next R a b := by
  induction h with
  | refl => exact refl _
  | cons h _ i => exact (step h).trans i
theorem incl (j : Join a b) : Next R a b := by
  obtain ⟨_,i,k⟩ := j
  exact (red i).trans (red k).symm
theorem two (p : Same f g) (e : Eval f ((sa (sa s x) y))) (i : Eval g ((sa (sa s a) b))) :
    Next R f g ↔ R x a ∧ Next R y b := by
  have t := p.parts e i
  have r : Next R f ((sa (sa s x) y)) := red e.red
  have u : Next R g ((sa (sa s a) b)) := red i.red
  constructor
  · intro j
    have d := (factor ((Same.refl _).mul t.1) t.2).mp (r.symm.trans (j.trans u))
    exact ⟨Frame.unit d.1,d.2⟩
  rintro ⟨k,l⟩
  exact r.trans ((mul (Frame.app (Frame.refl _) k) l).trans u.symm)
end Next
instance nextFrame : Frame (Next R) where
  incl := Next.incl
  trans := Next.trans
  sym := Next.symm
  app p q := Next.mul p.down q
  same p := Frame.same p.down
  unit p := by
    obtain ⟨_,e,j⟩ := (Frame.same p.down).one
    cases e
    exact ((Next.factor (.refl _) j).mp p).2
  fork h k e r := by
    rw [Next.two h e r, Next.factor (h.parts e r).1 (Frame.same k.down)]
    exact ⟨fun l => ⟨l.2,l.1,k⟩,fun l => ⟨l.2.1,l.1⟩⟩
def At : Nat → Rel
  | 0 => Same
  | n+1 => Next (At n)
instance atFrame (n) : Frame (At n) := by
  induction n with
  | zero => exact sameFrame
  | succ n ih => exact @nextFrame (At n) ih
theorem down {n} (p : At (n+1) a b) : At n a b := Next.down p
theorem weak {m n} (p : At n a b) (h : m ≤ n) : At m a b := by
  induction h with
  | refl => exact p
  | step _ i => exact i (down p)
theorem mul {n} (p : At n f g) (q : At (n+1) z w) :
    At (n+1) ((sa f z)) ((sa g w)) := Next.mul p q
theorem factor (n) (p : Same f g) (q : Same z w) :
    At (n+1) ((sa f z)) ((sa g w)) ↔ At n f g ∧ At (n+1) z w := Next.factor p q
def Limit (a b) := ∀ n, At n a b
instance limitFrame : Frame Limit where
  incl j := fun _ => Frame.incl j
  trans p q := fun n => Frame.trans (p n) (q n)
  sym p := fun n => Frame.sym (p n)
  app p q := fun n => Frame.app (p n) (q n)
  same p := p 0
  unit p := fun n => Frame.unit (p n)
  fork h k e r :=
    ⟨fun p => ⟨fun n => ((Frame.fork h (k n) e r).mp (p n)).1,
      fun n => ((Frame.fork h (k n) e r).mp (p n)).2⟩,
      fun l n => (Frame.fork h (k n) e r).mpr ⟨l.1 n,l.2 n⟩⟩
theorem Limit.factor (p : Same f g) (q : Same z w) :
    Limit ((sa f z)) ((sa g w)) ↔ Limit f g ∧ Limit z w :=
  ⟨fun h => ⟨fun n => ((Level.factor n p q).mp (h (n+1))).1,
    fun n => down (((Level.factor n p q).mp (h (n+1))).2)⟩,fun l => Frame.app l.1 l.2⟩
end Starling.Level
-- Level.Decide
namespace Starling.Level
open Row BT Trail Ray
variable {R : Rel} [Frame R] {a b k f g z w x y : Term} {l r u v : Trail}
omit [Frame R] in
theorem Match.endClash : ¬Match R [] ((f,z)::l) := by
  rintro ⟨_,i,j⟩
  cases j with
  | cons h _ =>
    obtain ⟨_,_,_,_,d,_⟩ := h.first
    subst_vars
    cases i
theorem Match.clocks (p : Match R ((f,z)::l) ((g,w)::r)) :
    (clock f).infinite = (clock g).infinite := by
  obtain ⟨_,_,_,h,k,i⟩ := p.base
  rw [h.clock,k.clock,clock_same (Frame.same i)]
theorem Match.seen (p : Match R ((f,z)::l) ((g,w)::r)) (k : Stable f) : Sees g f := by
  obtain ⟨_,_,_,a,b,i⟩ := p.base
  cases a with
  | refl => exact ⟨_,b,(Frame.same i).symm⟩
  | cons e _ => exact (k _ _ e).elim
omit [Frame R] in
theorem Match.swap : Match R l r ↔ Match R r l := ⟨Match.sym,Match.sym⟩
theorem Match.shift (e : Eval f ((sa (sa s x) y))) :
    Match R ((f,z)::l) r ↔ Match R ((y,z)::((sa x z),(sa y z))::l) r := by
  have t := (Match.step (R := R) e z).append (Match.refl l)
  exact ⟨fun p => t.sym.trans p,fun p => t.trans p⟩
def Basis (R : Rel) (l r : Trail) :=
  ∃ z w a b, R z w ∧ Covers l z a ∧ Covers r w b
theorem Basis.flip (p : Basis R l r) : Basis R r l := by
  obtain ⟨_,_,_,_,i,h,k⟩ := p
  exact ⟨_,_,_,_,Frame.sym i,k,h⟩
omit [Frame R] in
theorem Basis.shift (p : Basis R ((f,z)::l) r) (e : Eval f ((sa (sa s x) y))) :
    Basis R ((y,z)::((sa x z),(sa y z))::l) r := by
  obtain ⟨_,_,_,_,i,h,k⟩ := p
  cases h with
  | step j q =>
    exact ⟨_,_,_,_,i,.step j (.step (.refl _) (q.replace (Jump.root e).red.join.symm)),k⟩
theorem Basis.base (p : Basis R ((f,z)::l) ((g,w)::r)) : R z w := by
  obtain ⟨_,_,_,_,i,h,k⟩ := p
  cases h with
  | step j =>
    cases k with
    | step d => exact Frame.trans (Frame.incl j.symm) (Frame.trans i (Frame.incl d))
theorem Basis.tail (p : Basis R ((f,z)::l) ((g,w)::r)) (t : R f g) : Basis R l r := by
  have a := p.base
  obtain ⟨_,_,_,_,_,h,k⟩ := p
  cases h with
  | step _ i => cases k with
    | step _ j => exact ⟨_,_,_,_,Frame.app t a,i,j⟩
def All (R : Rel) (p : Tests) := ∀ j ∈ p, R j.1 j.2
def Passes (R : Rel) {l r} : Verdict l r → Prop
  | .no _ => False
  | .yes q _ => All R q
omit [Frame R] in
theorem passes_back (k : ∀ {a b x}, Linked l r a b x → Linked u v a b x) (q : Verdict u v) :
    Passes R (Verdict.back k q) ↔ Passes R q := by
  cases q <;> rfl
omit [Frame R] in
theorem passes_push (h : Same f g) (q : Verdict l r) :
    Passes R (Verdict.push (z := z) (w := w) h q) ↔ R f g ∧ Passes R q := by
  cases q <;> simp [Verdict.push,Passes,All]
theorem solve_spec (l r) (p : Basis R l r) : Passes R (solve l r) ↔ Match R l r := by
  suffices ∀ t : Pair, Basis R t.1 t.2 → (Passes R (solve t.1 t.2) ↔ Match R t.1 t.2)
    from this (l,r) p
  intro t
  induction t using run_wf.induction with
  | h t ih =>
    obtain ⟨l,r⟩ := t
    intro b
    change Basis R l r at b
    change Passes R (solve l r) ↔ Match R l r
    rw [solve.eq_def]
    match l,r with
    | [],[] => exact ⟨fun _ => .refl _,fun _ => by simp [Passes,All]⟩
    | [],(_ ,_)::_ => exact ⟨False.elim,Match.endClash⟩
    | (_ ,_)::_,[] => exact ⟨False.elim,fun k => Match.endClash k.sym⟩
    | (f,z)::xs,(g,w)::ys =>
      dsimp only
      split
      · rename_i h
        split
        · rename_i t _
          split
          · rename_i k _
            rw [passes_push]
            constructor
            · rintro ⟨i,j⟩
              have v := (ih _ (Run.take t k) (b.tail i)).mp j
              exact (Match.edge i b.base).append v
            intro m
            have d := m.take t
            exact ⟨d.1,(ih _ (Run.take t k) (b.tail d.1)).mpr d.2.2⟩
          · rename_i k _
            exact ⟨False.elim,fun _ => k (Frame.same b.base)⟩
        · rename_i n _
          split
          · rename_i k
            have a : Prior f g := ⟨h,k,n⟩
            split
            · rename_i i _
              exact ⟨False.elim,fun m => a.notSeen (m.seen i)⟩
            · rename_i e _
              rw [passes_back,Match.shift e]
              exact ih _ (Run.left a e) (b.shift e)
          · rename_i k
            have a : Prior g f := ⟨h.symm,by omega,fun t => n t.symm⟩
            split
            · rename_i i _
              exact ⟨False.elim,fun m => a.notSeen (m.sym.seen i)⟩
            · rename_i e _
              rw [passes_back,Match.swap,Match.shift e,Match.swap]
              exact ih _ (Run.right a e) (b.flip.shift e).flip
              exact fun d => (d.flip.shift a e).flip
      · rename_i h
        exact ⟨False.elim,fun m => h m.clocks⟩
def Check (R : Rel) {a b} : Answer a b → Prop
  | .different _ => False
  | .tests l _ _ _ => All R l
theorem next_iff (a b) : Next R a b ↔ Check R (Row.compare a b) := by
  have k := solve_spec (spine a) (spine b) (R := R)
    ⟨_,_,_,_,Frame.refl _,covered _,covered _⟩
  unfold Next
  rw [← k,Row.compare]
  cases solve (spine a) (spine b) <;> rfl
end Starling.Level
-- Level.Limit
namespace Starling.Level
open Row BT Trail
variable {a b : Term}
theorem next_limit (a b) : Next Limit a b ↔ Limit a b := by
  refine ⟨Next.down,fun p => ?_⟩
  have t (n) : Check (At n) (Row.compare a b) := (next_iff _ _).mp (p (n+1))
  rw [next_iff]
  generalize Row.compare a b = c at t ⊢
  cases c with
  | different => exact (t 0 : False).elim
  | tests => exact fun j h n => t n j h
end Starling.Level
-- Aligned
namespace Starling
theorem Proper.sub {x y} (p : Proper x y) : Sub x y := by
  obtain ⟨f,h⟩ := p
  induction h with
  | here => exact .right _ _
  | up _ _ ih => exact ih.trans (.right _ _)
theorem RayPath.small {x y} (p : RayPath x y) : x = y ∨ Sub y x := by
  induction p with
  | refl => exact .inl rfl
  | cons h _ ih =>
    have i := (Sub.right _ _).change (.refl _) h.red.join.symm
    rcases ih with rfl | k
    · exact .inr i
    exact .inr (k.trans i)
theorem RayPath.image {x y} (p : RayPath x y) (z) : Below ((sa y z)) ((sa x z)) := by
  induction p with
  | refl => exact Suffix.here.toBelow
  | cons h _ ih =>
    exact ih.trans ((Suffix.up _ .here).toBelow.trans (Jump.root h).red.join.symm.below)
theorem RayPath.swap {x y u} (p : RayPath x y) (h : Join x u) :
    ∃ v, RayPath u v ∧ Join y v := by
  induction p generalizing u with
  | refl => exact ⟨_,.refl _,h⟩
  | cons e _ ih =>
    obtain ⟨_,_,k,_,d⟩ := h.head e
    obtain ⟨_,a,b⟩ := ih d
    exact ⟨_,.cons k a,b⟩
theorem Below.rays {x y z w} (p : Below ((sa x z)) ((sa y w))) (h : Join z w) :
    ∃ u v, RayPath x u ∧ RayPath y v ∧ Join u v := by
  obtain ⟨_,_,a,b,c⟩ := p
  obtain ⟨_,_,d,k,_,l,r⟩ := Trace.bottom_at a
  obtain ⟨_,_,e,m,_,n,s⟩ := Trace.bottom_at b
  have i := d.trans c
  cases ((Suffix.up _ .here).trans i).aligned ((Suffix.up _ .here).trans e)
    (k.symm.trans (h.trans m))
  cases above_unique i e
  exact ⟨_,_,l,n,r.trans s.symm⟩
theorem Below.shared_rays {x y z w t} (p : Below ((sa x z)) t) (q : Below ((sa y w)) t)
    (h : Join z w) : ∃ u v, RayPath x u ∧ RayPath y v ∧ Join u v := by
  rcases p.compare q with r | r
  · exact r.rays h
  obtain ⟨_,_,a,b,c⟩ := r.rays h.symm
  exact ⟨_,_,b,a,c.symm⟩
theorem Suffix.ray {p f t} (k : Suffix p f) (r : RayPath f t) :
    (RayPath f p ∧ RayPath p t) ∨ Proper p t := by
  induction r with
  | refl =>
    rcases k.cases' with rfl | h
    · exact .inl ⟨.refl _,.refl _⟩
    exact .inr h
  | cons e r ih =>
    rcases k.cases' with rfl | h
    · exact .inl ⟨.refl _,.cons e r⟩
    obtain ⟨_,m⟩ := h
    cases m with
    | here =>
      rcases ih (Row.suffixHead e _ _ rfl _ _ rfl) with ⟨a,b⟩ | b
      · exact .inl ⟨.cons e a,b⟩
      exact .inr b
    | up _ u =>
      rcases ih (((Suffix.up _ .here).trans u).trans
          (Row.suffixHead e _ _ rfl _ _ rfl)) with ⟨a,b⟩ | b
      · exact .inl ⟨.cons e a,b⟩
      exact .inr b
theorem Below.through {p f z w t} (a : Below p f) (u : Below ((sa p z)) t)
    (v : Below ((sa f w)) t) (h : Join z w) : ∃ x, RayPath f x ∧ Join x p := by
  obtain ⟨_,_,i,j,s⟩ := a
  obtain ⟨_,_,l,r,e⟩ := u.shared_rays v h
  obtain ⟨_,d,b⟩ := r.swap j.join
  rcases s.ray d with ⟨c,_⟩|q
  · obtain ⟨_,k,m⟩ := c.swap j.join.symm
    exact ⟨_,k,(i.join.trans m).symm⟩
  have g := q.sub.change i.join.symm (e.trans b).symm
  rcases l.small with rfl|k
  · exact (Sub.irreflexive _ g).elim
  exact (Sub.irreflexive _ (g.trans k)).elim
theorem Below.reflect {p f z w} (a : Below p f) (h : Join z w)
    (r : Below ((sa f w)) ((sa p z))) : Join p f := by
  obtain ⟨_,k,e⟩ := a.through Suffix.here.toBelow r h
  cases k with
  | refl => exact e.symm
  | cons l q =>
    have d := (Jump.root l).red.join.symm.below.trans
      (r.trans ((e.symm.app h).below.trans (q.image _)))
    exact (no_proper_join ⟨_,.here⟩ ((Suffix.up _ .here).toBelow.antisymm d)).elim
theorem Below.cancel {p f z w} (a : Below p f) (h : Join z w) :
    Join ((sa p z)) ((sa f w)) ↔ Join p f :=
  ⟨fun r => a.reflect h r.symm.below,fun e => e.app h⟩
end Starling
-- WP.Quotient
namespace Starling.WP
open Level
def conv : Setoid Term := ⟨Join, Join.refl, Join.symm, Join.trans⟩
def Q := Quotient conv
def cls (t : Term) : Q := Quotient.mk conv t
theorem rep (x : Q) : ∃ t, cls t = x := Quotient.exists_rep (s := conv) x
theorem sound {x y} (e : Join x y) : cls x = cls y := Quotient.sound (s := conv) e
theorem exactJoin {x y} (e : cls x = cls y) : Join x y := Quotient.exact (s := conv) e
def S : Q := cls s
def ap (x y : Q) : Q :=
  Quotient.liftOn₂ (s₁ := conv) (s₂ := conv) x y (fun a b => cls ((sa a b)))
    fun _ _ _ _ h k => sound (Join.app h k)
theorem cls_app (f z) : cls ((sa f z)) = (ap (cls f) (cls z)) := rfl
theorem cls_s : cls s = S := rfl
theorem Q.ind {P : Q → Prop} (x : Q) (b : P S)
    (a : ∀ f z, P f → P z → P ((ap f z))) : P x := by
  obtain ⟨t,rfl⟩ := rep x
  induction t with
  | S => exact b
  | app _ _ i j => exact a _ _ i j
theorem expand (x y z : Q) : (ap (ap (ap S x) y) z) = (ap (ap x z) ((ap y z))) := by
  obtain ⟨a,rfl⟩ := rep x
  obtain ⟨b,rfl⟩ := rep y
  obtain ⟨c,rfl⟩ := rep z
  exact sound (Red.single (.base a b c)).join
theorem head_eq {f a b} (e : Eval f ((sa (sa s a) b))) :
    cls f = (ap (ap S (cls a)) (cls b)) := sound e.red.join
def liftRel (R : Rel) [Frame R] (x y : Q) : Prop :=
  Quotient.liftOn₂ (s₁ := conv) (s₂ := conv) x y R fun _ _ _ _ i j =>
    propext ⟨fun h => Frame.trans (Frame.incl (Join.symm i)) (Frame.trans h (Frame.incl j)),
             fun h => Frame.trans (Frame.incl i) (Frame.trans h (Frame.incl (Join.symm j)))⟩
def E := liftRel Limit
def Lo (x y : Q) : Prop :=
  Quotient.liftOn₂ (s₁ := conv) (s₂ := conv) x y Below fun _ _ _ _ i j =>
    propext ⟨fun h => (Join.symm i).below.trans (h.trans (Join.below j)),
             fun h => (Join.below i).trans (h.trans (Join.symm j).below)⟩
def Lt (x y : Q) := Lo x y ∧ x ≠ y
variable {x y z w f g a b c d : Q}
theorem E.base {u v} : E (cls u) (cls v) ↔ Limit u v := Iff.rfl
theorem Lo.base {u v} : (Lo (cls u) (cls v)) ↔ Below u v := Iff.rfl
theorem lift_base {R : Rel} [Frame R] {u v} : liftRel R (cls u) (cls v) ↔ R u v := Iff.rfl
theorem liftJoin : liftRel Join x y ↔ x = y := by
  obtain ⟨_,rfl⟩ := rep x
  obtain ⟨_,rfl⟩ := rep y
  exact ⟨sound,exactJoin⟩
theorem E.refl (x : Q) : E x x := by
  obtain ⟨t,rfl⟩ := rep x
  exact E.base.mpr (Frame.refl t)
theorem E.symm (h : E x y) : E y x := by
  obtain ⟨_,rfl⟩ := rep x
  obtain ⟨_,rfl⟩ := rep y
  exact E.base.mpr (Frame.sym (E.base.mp h))
theorem E.trans (h : E x y) (k : E y z) : E x z := by
  obtain ⟨_,rfl⟩ := rep x
  obtain ⟨_,rfl⟩ := rep y
  obtain ⟨_,rfl⟩ := rep z
  exact E.base.mpr (Frame.trans (E.base.mp h) (E.base.mp k))
theorem E.mul (h : E f g) (k : E x y) : E ((ap f x)) ((ap g y)) := by
  obtain ⟨_,rfl⟩ := rep f
  obtain ⟨_,rfl⟩ := rep g
  obtain ⟨_,rfl⟩ := rep x
  obtain ⟨_,rfl⟩ := rep y
  exact E.base.mpr (Frame.app (E.base.mp h) (E.base.mp k))
theorem E.cancel (h : E f g) (e : (ap f x) = (ap g x)) : f = g := by
  obtain ⟨u,rfl⟩ := rep f
  obtain ⟨v,rfl⟩ := rep g
  obtain ⟨w,rfl⟩ := rep x
  exact sound (((Frame.same (E.base.mp h)).factor (.refl w)).mp (exactJoin e)).1
theorem E.zero (h : E S x) : x = S := by
  obtain ⟨t,rfl⟩ := rep x
  exact congrArg cls (Frame.same (E.base.mp h)).zero
theorem Lo.refl (x : Q) : (Lo x x) := by
  obtain ⟨t,rfl⟩ := rep x
  exact Lo.base.mpr (Join.refl t).below
theorem Lo.trans (h : (Lo x y)) (k : (Lo y z)) : (Lo x z) := by
  obtain ⟨_,rfl⟩ := rep x
  obtain ⟨_,rfl⟩ := rep y
  obtain ⟨_,rfl⟩ := rep z
  exact Lo.base.mpr ((Lo.base.mp h).trans (Lo.base.mp k))
theorem Lo.cmp (h : (Lo x w)) (k : (Lo y w)) : (Lo x y) ∨ (Lo y x) := by
  obtain ⟨_,rfl⟩ := rep x
  obtain ⟨_,rfl⟩ := rep y
  obtain ⟨_,rfl⟩ := rep w
  exact (Lo.base.mp h).compare (Lo.base.mp k)
theorem Lo.antisymm (h : (Lo x y)) (k : (Lo y x)) : x = y := by
  obtain ⟨_,rfl⟩ := rep x
  obtain ⟨_,rfl⟩ := rep y
  exact sound ((Lo.base.mp h).antisymm (Lo.base.mp k))
theorem Lo.eq_or (h : (Lo x y)) : x = y ∨ (Lt x y) := by
  by_cases a : x = y
  · exact .inl a
  exact .inr ⟨h,a⟩
theorem Lo.side (h : (Lo x w)) (k : (Lo y w)) : (Lo x y) ∨ (Lt y x) := by
  rcases h.cmp k with p|p
  · exact .inl p
  rcases p.eq_or with rfl|a
  · exact .inl (.refl _)
  exact .inr a
theorem Lt.le (p : (Lt x y)) : (Lo x y) := p.1
theorem Lt.ne (p : (Lt x y)) : x ≠ y := p.2
theorem Lt.not_ge (p : (Lt x y)) : ¬ (Lo y x) := fun h => p.ne (p.le.antisymm h)
theorem Lt.thenLe (p : (Lt x y)) (h : (Lo y z)) : (Lt x z) :=
  ⟨p.le.trans h,fun e => p.not_ge (e.symm ▸ h)⟩
theorem Lo.thenLt (p : (Lo x y)) (h : (Lt y z)) : (Lt x z) :=
  ⟨p.trans h.le,fun e => h.not_ge (e ▸ p)⟩
theorem Lt.trans (p : (Lt x y)) (h : (Lt y z)) : (Lt x z) := p.thenLe h.le
theorem under (f z : Q) : (Lt z (ap f z)) := by
  obtain ⟨f,rfl⟩ := rep f
  obtain ⟨z,rfl⟩ := rep z
  exact ⟨Lo.base.mpr (Suffix.up _ .here).toBelow,
    fun k => no_proper_join ⟨f,.here⟩ (exactJoin k)⟩
theorem down (f z : Q) : (Lo z (ap f z)) := (under f z).le
theorem least (x : Q) : (Lo S x) := Q.ind x (.refl _) fun f z _ h => h.trans (down f z)
theorem app_ne_s (f z : Q) : (ap f z) ≠ S := fun k =>
  (under f z).not_ge (k.symm ▸ least z : (Lo (ap f z) z))
theorem unary_inj (h : (ap S x) = (ap S y)) : x = y := by
  obtain ⟨_,rfl⟩ := rep x
  obtain ⟨_,rfl⟩ := rep y
  exact sound (Level.Frame.unit (R := Join) (exactJoin h))
theorem binary_inj (h : (ap (ap S a) b) = (ap (ap S c) d)) : a = c ∧ b = d := by
  obtain ⟨_,rfl⟩ := rep a
  obtain ⟨_,rfl⟩ := rep b
  obtain ⟨_,rfl⟩ := rep c
  obtain ⟨_,rfl⟩ := rep d
  obtain ⟨i,j⟩ := (exactJoin h).children (.two _ _) (.two _ _)
  exact ⟨sound i,sound j⟩
theorem unary_ne_two (x a b : Q) : (ap S x) ≠ (ap (ap S a) b) := by
  obtain ⟨_,rfl⟩ := rep x
  obtain ⟨_,rfl⟩ := rep a
  obtain ⟨_,rfl⟩ := rep b
  intro e
  obtain ⟨_,k,_⟩ := BT.Same.one (Frame.same (R := Join) (exactJoin e))
  cases k
end Starling.WP
-- Words
namespace Starling
theorem RayPath.rest {f t p} (r : RayPath f t) (h : Join t p) (j : ¬ Join p f) (z) :
    ∃ x, Below ((sa ((sa x z)) ((sa p z)))) ((sa f z)) := by
  induction r with
  | refl => exact (j h.symm).elim
  | @cons f x y t e r ih =>
    have b := (Jump.root (z := z) e).red.join.symm.below
    by_cases q : Join p y
    · exact ⟨x,((Join.refl _).app (q.app (.refl z))).below.trans b⟩
    obtain ⟨a,k⟩ := ih h q
    exact ⟨a,k.trans ((Suffix.up _ .here).toBelow.trans b)⟩
theorem Below.after {p f z t} (a : Below p f) (k : ¬ Join p f)
    (u : Below ((sa p z)) t) (v : Below ((sa f z)) t) :
    ∃ x, Below ((sa ((sa x z)) ((sa p z)))) ((sa f z)) := by
  obtain ⟨_,r,h⟩ := a.through u v (.refl _)
  exact r.rest h k _
namespace Words
def Allowed (b z : Term) : List Term → Prop
  | [] => True
  | p :: xs => Below p b ∧ Allowed z ((sa p z)) xs
theorem constant {b z} {xs : List Term} (h : Below b z) (k : ∀ p ∈ xs, Below p b) :
    Allowed b z xs := by
  induction xs generalizing b z with
  | nil => trivial
  | cons p xs ih =>
    exact ⟨k p (.head _),ih (Suffix.up _ .here).toBelow
      (fun a l => (k a (.tail _ l)).trans h)⟩
theorem barrier {b z} {xs : List Term} (a : Allowed b z xs) (x) :
    ¬ Below ((sa ((sa x b)) z)) (wrap xs z) := by
  induction xs generalizing b z x with
  | nil =>
    intro h
    exact no_proper_join ⟨_,.here⟩ ((Suffix.up _ .here).toBelow.antisymm h)
  | cons p xs ih =>
    intro h
    obtain ⟨k,r⟩ := a
    have d := k.trans (Suffix.up x .here).toBelow
    have j : ¬ Join p ((sa x b)) := fun q =>
      no_proper_join ⟨_,.here⟩ ((Suffix.up _ .here).toBelow.antisymm (q.symm.below.trans k))
    obtain ⟨_,e⟩ := d.after j (wrap_suf xs ((sa p z))).toBelow h
    exact ih r _ (e.trans h)
theorem first {p q z xs ys} (k : Below p q) (a : Allowed z ((sa p z)) xs)
    (h : Below (wrap (q::ys) z) (wrap (p::xs) z)) : Join p q := by
  apply Classical.byContradiction
  intro j
  obtain ⟨x,e⟩ := k.after j (wrap_suf xs ((sa p z))).toBelow
    ((wrap_suf ys ((sa q z))).toBelow.trans h)
  exact barrier a x (e.trans ((wrap_suf ys ((sa q z))).toBelow.trans h))
inductive Agree : List Term → List Term → Prop where
  | nil : Agree [] []
  | cons {p q xs ys} : Join p q → Agree xs ys → Agree (p::xs) (q::ys)
theorem Agree.join {xs ys} (r : Agree xs ys) {z w} (h : Join z w) :
    Join (wrap xs z) (wrap ys w) := by
  induction r generalizing z w with
  | nil => exact h
  | cons j _ ih => exact ih (j.app h)
theorem change {b c z w xs} (r : Allowed b z xs) (i : Join b c) (j : Join z w) :
    Allowed c w xs := by
  induction xs generalizing b c z w with
  | nil => trivial
  | cons _ _ ih => exact ⟨r.1.trans i.below, ih r.2 j ((Join.refl _).app j)⟩
theorem free {b z xs ys} (a : Allowed b z xs) (d : Allowed b z ys) :
    Join (wrap xs z) (wrap ys z) ↔ Agree xs ys := by
  refine ⟨fun h => ?_,fun r => r.join (.refl _)⟩
  induction xs generalizing b z ys with
  | nil =>
    cases ys with
    | nil => exact .nil
    | cons => exact (no_right_fixed_point _ _ _ h).elim
  | cons p xs ih =>
    cases ys with
    | nil => exact (no_right_fixed_point _ _ _ h.symm).elim
    | cons q ys =>
      have j : Join p q := by
        rcases a.1.compare d.1 with k | k
        · exact first k a.2 h.symm.below
        exact (first k d.2 h.below).symm
      have e := j.symm.app (.refl z)
      refine .cons j (ih a.2 (change d.2 (.refl _) e) (h.trans ?_))
      obtain ⟨_,r,s⟩ := e
      exact ⟨_,wrap_red ys r,wrap_red ys s⟩
theorem literal {z xs ys} (a : ∀ x ∈ xs, Suffix x z) (d : ∀ y ∈ ys, Suffix y z) :
    Join (wrap xs z) (wrap ys z) ↔ xs = ys := by
  rw [free (constant Suffix.here.toBelow (fun p l => (a p l).toBelow))
    (constant Suffix.here.toBelow (fun p l => (d p l).toBelow))]
  constructor
  · intro r
    induction r with
    | nil => rfl
    | @cons p q xs ys j _ ih =>
      have k : p = q := by
        rcases (a p (.head _)).compare (d q (.head _)) with e | e
        · exact e.cases'.resolve_right (fun v => no_proper_join v j)
        exact (e.cases'.resolve_right (fun v => no_proper_join v j.symm)).symm
      rw [k,ih (fun x l => a x (.tail _ l)) (fun y l => d y (.tail _ l))]
  intro e
  subst ys
  clear d a
  induction xs with
  | nil => exact .nil
  | cons _ _ ih => exact .cons (.refl _) ih
end Words
end Starling
-- Window
namespace Starling
theorem Trace.division {f z l} (t : Trace f z l) {u w}
    (j : Join z u) (k : Suffix w (Starling.wrap l u)) :
    Suffix w u ∨ w = Starling.wrap l u ∨
    ∃ x v, Below z v ∧ Below v w ∧ Below ((sa (sa x v) w)) ((sa f z)) := by
  induction t generalizing u with
  | leaf _ =>
    change Suffix w ((sa _ u)) at k
    cases k with
    | here => exact .inr (.inl rfl)
    | up _ h => exact .inl h
  | @node f x y z l r e a _ i h =>
    rw [wrap_append] at k ⊢
    have d := (Jump.root (z := z) e).red.join.symm.below
    have q := a.wrap j
    rcases h q k with m | m | ⟨b,v,p,r,s⟩
    · rcases i j m with n | rfl | ⟨b,v,p,r,s⟩
      · exact .inl n
      · exact .inr (.inr ⟨x,z,Suffix.here.toBelow,(Suffix.up _ .here).toBelow.trans q.below,
          ((Join.refl _).app q.symm).below.trans d⟩)
      exact .inr (.inr ⟨b,v,p,r,s.trans ((Suffix.up _ .here).toBelow.trans d)⟩)
    · exact .inr (.inl m)
    exact .inr (.inr ⟨b,v,(Suffix.up _ .here).toBelow.trans p,r,s.trans d⟩)
theorem Below.division {f z w} (p : Below w ((sa f z))) (a : ¬ Below w z)
    (b : ¬ Join w ((sa f z))) :
    ∃ x v, Below z v ∧ Below v w ∧ Below ((sa (sa x v) w)) ((sa f z)) := by
  obtain ⟨_,u,k,r,h⟩ := p
  have t := Cuts.of_red r
  suffices ∀ {l}, Cuts ((sa f z)) l → wrap l s = u →
      ∃ x v, Below z v ∧ Below v w ∧ Below ((sa (sa x v) w)) ((sa f z))
    from this t (word_wrap _)
  intro l c d
  cases c with
  | app i j =>
    rw [wrap_append] at d
    subst u
    rcases j.division i.wrap h with m | e | ⟨x,v,p,t,q⟩
    · exact (a (k.join.below.trans (m.toBelow.trans i.wrap.symm.below))).elim
    · cases e; exact (b ⟨_,k,r⟩).elim
    exact ⟨x,v,p,t.trans k.join.symm.below,((Join.refl _).app k.join).below.trans q⟩
theorem Words.window {f z w xs} (p : Below w ((sa f z))) (a : ¬Below w z)
    (b : ¬Join w ((sa f z))) (d : Words.Allowed z w xs) :
    ¬ Below ((sa f z)) (wrap xs w) := by
  intro k
  obtain ⟨x,v,j,_,l⟩ := p.division a b
  have t : Words.Allowed v w xs := by
    cases xs with
    | nil => trivial
    | cons => exact ⟨d.1.trans j,d.2⟩
  exact barrier t x (l.trans k)
theorem Below.window {p w f z} (q : Below p z) (j : Join ((sa p w)) ((sa f z))) :
    Below w z := by
  apply Classical.byContradiction
  intro h
  have k := (Suffix.up _ .here).toBelow.trans j.below
  exact Words.window (xs := [p]) k h (fun u =>
    no_proper_join ⟨_,.here⟩ (u.trans j.symm)) ⟨q,trivial⟩ j.symm.below
theorem Below.left_cancel {p w z} (a : Below p w) (b : Below p z) :
    Join ((sa p w)) ((sa p z)) ↔ Join w z :=
  ⟨fun j => (b.window j).antisymm (a.window j.symm),fun q => (Join.refl _).app q⟩
theorem Below.disjoint {p w f z} (a : Below p w) (b : Below f z)
    (j : Join ((sa p w)) ((sa f z))) :
    (Join p f ∧ Join w z) ∨ (Below z p ∧ ¬Join z p) ∨ (Below w f ∧ ¬Join w f) := by
  have c : Below w ((sa p w)) := (Suffix.up p .here).toBelow
  have d : Below z ((sa f z)) := (Suffix.up f .here).toBelow
  have v := c.trans j.below
  by_cases k : Below p z
  · have u := k.window j
    by_cases h : Below f w
    · have e := u.antisymm (h.window j.symm)
      refine .inl ⟨?_,e⟩
      rcases k.compare b with l|l
      · exact (l.cancel e).mp j
      exact ((l.cancel e.symm).mp j.symm).symm
    exact .inr (.inr ⟨(v.compare (b.trans d)).resolve_right h,fun r => h r.symm.below⟩)
  exact .inr (.inl ⟨(d.compare (a.trans v)).resolve_right k,fun r => k r.symm.below⟩)
end Starling
-- Protected
namespace Starling
open BT
theorem Stable.below {x f z} (k : Stable f) (p : Below x ((sa f z))) :
    Join x ((sa f z)) ∨ Below x z := by
  obtain ⟨_,_,a,b,h⟩ := p
  obtain ⟨_,_,rfl,_,e⟩ := k.split b
  cases h with
  | here => exact .inl ⟨_,a,b⟩
  | up _ t => exact .inr ⟨_,_,a,e,t⟩
theorem RayPath.under {f x} (p : RayPath f x) : Below x f := by
  induction p with
  | refl => exact Suffix.here.toBelow
  | cons h _ i => exact i.trans ((Suffix.up _ .here).toBelow.trans h.red.join.symm.below)
def Protected (z) := ∃ d, Dull d ∧ Below d z
namespace Protected
theorem up {z v} (h : Protected z) (p : Below z v) : Protected v := by
  obtain ⟨d,a,k⟩ := h
  exact ⟨d,a,k.trans p⟩
theorem add {z} (h : Protected z) (f) : Protected ((sa f z)) :=
  h.up (Suffix.up _ .here).toBelow
theorem wide {z} (h : Protected z) : Wide z := by
  obtain ⟨_,d,_,_,l,r,k⟩ := h
  intro t
  cases (towerNormal t).eq r
  exact Row.wideUp k (wide_red (Row.dullWide d) l) t
theorem child {p x y q t} (k : Protected p) (e : Eval p ((sa (sa s x) y))) (w : Wide q)
    (u : Eval ((sa (sa x q) ((sa y q)))) t) : Protected y := by
  obtain ⟨d,a,m⟩ := k
  have b : Stable ((sa s x)) := by intro _ _ l; cases l.one_inv
  rcases b.below (m.trans e.red.join.below) with j|h
  · have c := ((j.trans e.red.join.symm).app (.refl q)).sensible.none (a w)
    exact (c ⟨_,.push e u⟩).elim
  exact ⟨d,a,h⟩
inductive Span (z : Term) : Term → Prop where
  | base : Span z z
  | single (f) : Span z ((sa f z))
  | more {g v} : Protected g → Span z v → Span z ((sa g v))
theorem Span.suf {z v} (h : Span z v) : Suffix z v := by
  induction h with
  | base => exact .here
  | single => exact .up _ .here
  | more _ _ i => exact .up _ i
theorem Span.protected {z v} (h : Span z v) (q : Protected z) : Protected v := by
  induction h with
  | base => exact q
  | single => exact q.add _
  | more _ _ i => exact i.add _
theorem Span.next {z t x y} (q : Protected z) (m : Span z t) (n : t ≠ z)
    (e : Eval t ((sa (sa s x) y))) : Span z y := by
  suffices ∀ {t u}, Eval t u → ∀ {x y}, u = (sa (sa s x) y) → Span z t → t ≠ z → Span z y from
    this e rfl m n
  clear t x y m n e
  intro t u e
  induction e with
  | zero | one => intro _ _ h; cases h
  | two =>
    rintro _ _ h d n
    cases h
    cases d with
    | base => contradiction
    | single => exact .base
    | more _ k => exact k
  | @push f a b v _ e l _ ih =>
    rintro _ _ h d n
    have d' : Span z ((sa (sa a v) ((sa b v)))) := by
      cases d with
      | base => contradiction
      | single => exact .more (q.add _) (.single _)
      | more p k =>
        have w := k.protected q
        exact .more (w.add _) (.more (p.child e w.wide l) k)
    apply ih h d'
    intro k
    apply n
    exact (d.suf.cases'.resolve_right (fun m => no_proper_join m
      (k ▸ (Jump.root (z := v) e).red.join.symm))).symm
theorem ray {z f t} (q : Protected z) (p : RayPath ((sa f z)) t) (r : Ready t) :
    Below t z ∨ ∃ a, Tower a ∧ t = (sa a z) := by
  suffices ∀ {g}, RayPath g t → Span z g → Below t z ∨ ∃ a, Tower a ∧ t = (sa a z)
    from this p (.single _)
  clear p f
  intro g h
  induction h with
  | refl =>
    intro d
    cases d with
    | base => exact .inl Suffix.here.toBelow
    | single => exact .inr ⟨_,(ready_wide q.wide).mp r,rfl⟩
    | more p k => exact (p.wide ((ready_wide (k.protected q).wide).mp r)).elim
  | @cons f _ _ _ h t i =>
    intro d
    by_cases n : f = z
    · subst z
      exact .inl (RayPath.cons h t).under
    exact i r (d.next q n h)
end Protected
end Starling
namespace Starling
open BT
theorem Stable.seen {p y f z t} (k : Stable p) (e : Join y z)
    (a : Below ((sa p y)) t) (b : Below ((sa f z)) t) :
    ∃ r, RayPath f r ∧ Join p r := by
  obtain ⟨_,_,u,v,j⟩ := a.shared_rays b e
  cases u with
  | refl => exact ⟨_,v,j⟩
  | cons h => exact (k _ _ h).elim
theorem Protected.unary {z f a t v} (q : Protected z)
    (h : Below ((sa (sa s a) v)) t) (m : Below ((sa (sa f z) v)) t) :
    Below a z := by
  have k : Stable ((sa s a)) := by intro _ _ e; cases e.one_inv
  obtain ⟨r,p,j⟩ := k.seen (.refl _) h m
  obtain ⟨b,rfl,_⟩ := j.sensible.one
  rcases q.ray p (.inr (.inl ⟨_,rfl⟩)) with l | ⟨_,_,e⟩
  · exact (Suffix.up _ .here).toBelow.trans (j.below.trans l)
  cases e
  have k' : Stable s := by intro _ _ e; cases e
  exact (j.stable k' k').2.below
theorem Protected.ordered {z f v a b} (q : Protected z)
    (p : Below v ((sa f z))) (e : Eval v ((sa (sa s a) b))) (n : ¬Below b z) :
    Below a b := by
  have i := e.red.join.symm.below.trans p
  have k := (Suffix.up _ .here).toBelow.trans i
  obtain ⟨x,w,j,l,m⟩ := k.division n (fun u =>
    no_proper_join ⟨_,.here⟩ ((Suffix.up _ .here).toBelow.antisymm (i.trans u.symm.below)))
  exact ((q.up j).unary i m).trans l
theorem Protected.guarded {z f v a b} (q : Protected z) (u : Below f z)
    (p : Below v ((sa f z))) (e : Eval v ((sa (sa s a) b))) (n : ¬Below v z) :
    Below a b := by
  by_cases h : Below b z
  · have k : Stable ((sa s a)) := by intro _ _ i; cases i.one_inv
    have j : Below z b := by
      have t : Below z ((sa f z)) := (Suffix.up f .here).toBelow
      rcases (t.compare p).resolve_right n with m
      exact (k.below (m.trans e.red.join.below)).resolve_left
        (fun l => n (e.red.join.below.trans l.symm.below))
    obtain ⟨_,l,i⟩ := k.seen (h.antisymm j) (e.red.join.symm.below.trans p) Suffix.here.toBelow
    exact (Suffix.up _ .here).toBelow.trans (i.below.trans (l.under.trans (u.trans j)))
  exact q.ordered p e h
end Starling
-- WP.Order
namespace Starling.WP
variable {x y z f g a b c d t u v : Q}
def Fixed (f : Q) : Prop := ∀ a b, f ≠ (ap (ap S a) b)
theorem Fixed.s : Fixed S := fun _ _ e => app_ne_s _ _ e.symm
theorem Fixed.one (a : Q) : Fixed ((ap S a)) := unary_ne_two a
theorem Fixed.cls_iff {p} : Fixed (cls p) ↔ Stable p := by
  constructor
  · intro h _ _ e
    exact h _ _ (head_eq e)
  intro k a b
  obtain ⟨_,rfl⟩ := rep a
  obtain ⟨_,rfl⟩ := rep b
  intro t
  obtain ⟨_,_,e,_⟩ := (exactJoin t.symm).head (.two _ _)
  exact k _ _ e
theorem Fixed.under (h : Fixed f) (p : (Lo x (ap f z))) : x = (ap f z) ∨ (Lo x z) := by
  obtain ⟨_,rfl⟩ := rep f
  obtain ⟨_,rfl⟩ := rep z
  obtain ⟨_,rfl⟩ := rep x
  exact Or.imp sound id ((Fixed.cls_iff.mp h).below (Lo.base.mp p))
theorem Fixed.adj (h : Fixed f) (p : (Lt x (ap f z))) : (Lo x z) :=
  (h.under p.le).resolve_left p.ne
theorem Fixed.next (h : Fixed f) (p : (Lt z t)) (q : (Lo (ap f z) u)) (k : (Lo t u)) :
    (Lo (ap f z) t) :=
  (q.side k).resolve_right fun r => p.not_ge (h.adj r)
theorem Lo.cover (p : (Lo (ap (ap S a) b) f)) (q : (Lo z f)) (h : (Lt b z)) :
    (Lo (ap (ap S a) b) z) := (Fixed.one _).next h p q
theorem Lo.unique (p : (Lo (ap (ap S a) b) f)) (q : (Lo (ap (ap S c) b) f)) : a = c :=
  (binary_inj ((p.cover q (under _ _)).antisymm (q.cover p (under _ _)))).1
inductive Drop : Q → Q → Prop where
  | refl (a : Q) : Drop a a
  | step {a b c : Q} : Drop b c → Drop ((ap (ap S a) b)) c
theorem Drop.ofPath {p q} (h : RayPath p q) : Drop (cls p) (cls q) := by
  induction h with
  | refl => exact .refl _
  | cons e _ i => rw [head_eq e]; exact .step i
theorem Drop.trans (p : Drop a b) (q : Drop b c) : Drop a c := by
  induction p with
  | refl => exact q
  | step _ i => exact .step (i q)
theorem Drop.le (p : Drop a b) : (Lo b a) := by
  induction p with
  | refl => exact .refl _
  | step _ i => exact i.trans (down ..)
theorem Drop.more (p : Drop a b) (n : a ≠ b) :
    ∃ c d, a = (ap (ap S c) d) ∧ Drop d b := by
  cases p with
  | refl => contradiction
  | step h => exact ⟨_,_,rfl,h⟩
theorem Drop.stop (p : Drop a b) (h : Fixed a) : b = a := by
  cases p with
  | refl => rfl
  | step => exact (h _ _ rfl).elim
theorem Drop.tail (p : Drop ((ap (ap S a) b)) c) : c = (ap (ap S a) b) ∨ Drop b c := by
  generalize e : (ap (ap S a) b) = t at p ⊢
  cases p with
  | refl => exact .inl rfl
  | step h => cases (binary_inj e).2; exact .inr h
theorem Drop.between (p : Drop a b) (q : (Lo b c)) (k : (Lo c a)) :
    Drop a c ∧ Drop c b := by
  induction p with
  | refl => cases q.antisymm k; exact ⟨.refl _,.refl _⟩
  | step l i =>
    rcases (Fixed.one _).under k with rfl|u
    · exact ⟨.refl _,.step l⟩
    obtain ⟨r,s⟩ := i q u
    exact ⟨.step r,s⟩
theorem Drop.mul (p : Drop a b) (z : Q) : (Lo (ap b z) (ap a z)) := by
  induction p with
  | refl => exact .refl _
  | step _ i => rw [expand]; exact i.trans (down ..)
theorem Drop.before (p : Drop a b) (k : (Lt b a)) :
    ∃ u, Drop a ((ap (ap S u) b)) := by
  induction p with
  | refl => exact (k.ne rfl).elim
  | step h i =>
    rcases h.le.eq_or with rfl|p
    · exact ⟨_,.refl _⟩
    obtain ⟨u,v⟩ := i p
    exact ⟨u,.step v⟩
theorem Drop.strictMul (p : Drop a b) (h : (Lt b a)) (z : Q) : (Lt (ap b z) (ap a z)) := by
  obtain ⟨u,k⟩ := p.before h
  have t := k.mul z
  rw [expand] at t
  exact (under _ _).thenLe t
theorem Lo.rays (p : (Lo (ap a z) t)) (q : (Lo (ap b z) t)) : ∃ h, Drop a h ∧ Drop b h := by
  obtain ⟨_,rfl⟩ := rep a
  obtain ⟨_,rfl⟩ := rep b
  obtain ⟨_,rfl⟩ := rep z
  obtain ⟨_,rfl⟩ := rep t
  obtain ⟨_,_,r,s,k⟩ := (Lo.base.mp p).shared_rays (Lo.base.mp q) (.refl _)
  exact ⟨_,Drop.ofPath r, (sound k).symm ▸ Drop.ofPath s⟩
theorem Lo.through (h : (Lo a b)) (p : (Lo (ap a z) t)) (q : (Lo (ap b z) t)) : Drop b a := by
  obtain ⟨_,k,r⟩ := p.rays q
  exact (r.between k.le h).1
theorem Lo.reflect (h : (Lo a b)) (p : (Lo (ap b z) (ap a z))) : a = b := by
  rcases h.eq_or with e|k
  · exact e
  exact ((h.through (.refl _) p).strictMul k z).not_ge p |>.elim
theorem Lo.terminal (h : (Lo (ap g z) (ap f z))) (k : Fixed g) : Drop f g := by
  obtain ⟨_,p,q⟩ := h.rays (.refl _)
  cases p.stop k
  exact q
theorem Lo.later (h : (Lo (ap a z) t)) (p : (Lo (ap b z) t)) (k : (Lt a b)) :
    ∃ d, (Lo (ap (ap d z) ((ap a z))) (ap b z)) := by
  obtain ⟨d,r⟩ := (k.le.through h p).before k
  have i := r.mul z
  rw [expand] at i
  exact ⟨_,i⟩
theorem inside (h : (Lt z x)) (p : (Lt x (ap f z))) :
    ∃ g v, (Lo z v) ∧ (Lo v x) ∧ (Lo (ap (ap g v) x) (ap f z)) := by
  obtain ⟨_,rfl⟩ := rep x
  obtain ⟨_,rfl⟩ := rep f
  obtain ⟨_,rfl⟩ := rep z
  obtain ⟨l,r,a,b,c⟩ := (Lo.base.mp p.le).division h.not_ge (fun e => p.ne (sound e))
  exact ⟨cls l,cls r,a,b,c⟩
end Starling.WP
-- WP.Paths
namespace Starling.WP
open Level Trail
abbrev Edges := Q → Q → Prop
structure Splits (P : Edges) : Prop where
  lower : ∀ {a b z}, P ((ap (ap S a) b)) z → P b z
  upper : ∀ {a b z}, P ((ap (ap S a) b)) z → P ((ap a z)) ((ap b z))
def AnyEdge : Edges := fun _ _ => True
inductive Run (R : Rel) [Frame R] (P : Edges) : Q → Q → Trail → Prop where
  | nil (x : Q) : Run R P x x []
  | cons {x y f : Q} {p q : Term} {l : Trail} :
     P f x → liftRel R f (cls p) → liftRel R x (cls q) →
     Run R P ((ap f x)) y l → Run R P x y ((p,q)::l)
def Path (P : Edges) (x y : Q) : Prop := ∃ l, Run Join P x y l
variable {P A : Edges} {x y z f a b c t u : Q} {l r : Trail} {R : Rel} [Frame R]
theorem Run.le (h : Run R P x y l) : (Lo x y) := by
  induction h with
  | nil => exact .refl _
  | cons _ _ _ _ i => exact (down _ _).trans i
theorem Run.append (h : Run R P x y l) (d : Run R P y z r) : Run R P x z (l ++ r) := by
  induction h with
  | nil => exact d
  | cons p a b _ i => exact .cons p a b (i d)
theorem Run.divide (h : Run R P x y (l ++ r)) :
    ∃ z, Run R P x z l ∧ Run R P z y r := by
  induction l generalizing x with
  | nil => exact ⟨_,.nil _,h⟩
  | cons p l i =>
    obtain ⟨_,_⟩ := p
    cases h with
    | cons k a b d =>
      obtain ⟨_,u,v⟩ := i d
      exact ⟨_,.cons k a b u,v⟩
theorem Run.mono (h : Run R P x y l) (k : ∀ {a b}, P a b → A a b) :
    Run R A x y l := by
  induction h with
  | nil => exact .nil _
  | cons p a b _ i => exact .cons (k p) a b i
theorem Path.le (h : Path P x y) : (Lo x y) := by
  obtain ⟨_,t⟩ := h
  exact t.le
theorem Path.refl (x : Q) : Path P x x := ⟨[],.nil x⟩
theorem Path.one (p : P f z) : Path P z ((ap f z)) := by
  obtain ⟨u,rfl⟩ := rep f
  obtain ⟨v,rfl⟩ := rep z
  exact ⟨[(u,v)],.cons p (liftJoin.mpr rfl) (liftJoin.mpr rfl) (.nil _)⟩
theorem Path.append (h : Path P x y) (k : Path P y z) : Path P x z := by
  obtain ⟨_,a⟩ := h
  obtain ⟨_,b⟩ := k
  exact ⟨_,a.append b⟩
theorem Path.mono (h : Path P x y) (k : ∀ {a b}, P a b → A a b) : Path A x y := by
  obtain ⟨_,t⟩ := h
  exact ⟨_,t.mono k⟩
theorem suf_path {w v} (h : Suffix w v) : Path AnyEdge (cls w) (cls v) := by
  induction h with
  | here => exact .refl _
  | up g _ i => exact i.append (.one (f := cls g) trivial)
theorem Lo.path (h : (Lo x y)) : Path AnyEdge x y := by
  obtain ⟨_,rfl⟩ := rep x
  obtain ⟨_,rfl⟩ := rep y
  obtain ⟨_,_,a,b,c⟩ := Lo.base.mp h
  rw [sound a.join,sound b.join]
  exact suf_path c
theorem Run.ofLeaves (e : Splits P) {g v}
    (p : P (cls g) (cls v)) (h : Leaves R g v l) :
    Run R P (cls v) ((ap (cls g) (cls v))) l := by
  induction h with
  | one a b => exact .cons p (lift_base.mpr a) (lift_base.mpr b) (.nil _)
  | two q _ _ i j =>
    rw [head_eq q] at p ⊢
    rw [expand]
    exact (i (e.lower p)).append (j (e.upper p))
theorem Run.refine (h : Run Join P x y l) (e : Splits P) (k : Forest R l r) :
    Run R P x y r := by
  induction h generalizing r with
  | nil => cases k; exact .nil _
  | cons p a b _ i =>
    cases liftJoin.mp a
    cases liftJoin.mp b
    cases k with
    | cons c d => exact (Run.ofLeaves e p c).append (i d)
theorem Run.toMatch (h : Run Join P x y l) {v w} (a : cls v = x) (b : cls w = y) :
    Match R (spine v ++ l) (spine w) := by
  induction h generalizing v with
  | nil => rw [List.append_nil]; exact Next.incl (exactJoin (a.trans b.symm))
  | @cons x y f p q l k c d _ i =>
    rw [← List.singleton_append (x := (p,q)),← List.append_assoc]
    have r : Next R v q := Next.incl (exactJoin (a.trans (liftJoin.mp d)))
    have j : Match R (spine v ++ [(p,q)]) (spine ((sa p q))) := r.append (.refl _)
    exact (j.append (.refl _)).trans (i (v := (sa p q))
      (by rw [cls_app,← liftJoin.mp c,← liftJoin.mp d]) b)
theorem cancelTrail (l₀ : Trail)
    (h : Match R (l₀ ++ l) (l₀ ++ r)) : Match R l r := by
  induction l₀ with
  | nil => exact h
  | cons j _ i =>
    obtain ⟨_,_⟩ := j
    exact i (h.take (.refl _)).2.2
theorem Run.align (h : Run Join P x y l) (k : Run Join A x z r)
    (test : Next R = R) (u : liftRel R y z) : Match R l r := by
  obtain ⟨a,rfl⟩ := rep x
  obtain ⟨b,rfl⟩ := rep y
  obtain ⟨c,rfl⟩ := rep z
  have t : Next R b c := by rw [test]; exact lift_base.mp u
  exact cancelTrail (spine a) ((h.toMatch rfl rfl).trans
    (Match.trans t (k.toMatch rfl rfl).sym))
end Starling.WP
-- WP.Align
namespace Starling.WP
open Level
variable {P A : Edges} {x y z f a b c t u : Q} {l r : Trail}
theorem exactFrame : Next Join = Join :=
  funext fun _ => funext fun _ => propext ⟨Next.down,Next.incl⟩
theorem limitFrameEq : Next Limit = Limit :=
  funext fun _ => funext fun _ => propext (next_limit ..)
theorem anySplits : Splits AnyEdge := ⟨fun _ => trivial,fun _ => trivial⟩
def Both (P A : Edges) : Edges := fun a b => P a b ∧ A a b
theorem Splits.both (p : Splits P) (k : Splits A) : Splits (Both P A) :=
  ⟨fun h => ⟨p.lower h.1,k.lower h.2⟩,fun h => ⟨p.upper h.1,k.upper h.2⟩⟩
theorem Run.merge (h : Run Join P x y l) (q : Run Join A x z l) :
    y = z ∧ Run Join (Both P A) x y l := by
  induction h with
  | nil => cases q; exact ⟨rfl,.nil _⟩
  | cons p a b _ i =>
    cases q with
    | cons k c _ t =>
      cases (liftJoin.mp a).trans (liftJoin.mp c).symm
      obtain ⟨e,j⟩ := i t
      exact ⟨e,.cons ⟨p,k⟩ a b j⟩
theorem Path.merge (h : Path P x y) (q : Path A x y) (p : Splits P) (a : Splits A) :
    Path (Both P A) x y := by
  obtain ⟨_,i⟩ := h
  obtain ⟨_,j⟩ := q
  obtain ⟨_,s,t⟩ := i.align j exactFrame (liftJoin.mpr rfl)
  exact ⟨_,((i.refine p s).merge (j.refine a t)).2⟩
theorem Path.cut (h : Path P x y) (p : Splits P) (a : (Lo x z)) (b : (Lo z y)) :
    Path P x z ∧ Path P z y := by
  obtain ⟨_,i⟩ := h
  obtain ⟨_,j⟩ := a.path
  obtain ⟨_,k⟩ := b.path
  obtain ⟨_,s,t⟩ := i.align (j.append k) exactFrame (liftJoin.mpr rfl)
  obtain ⟨_,_,rfl,u,_⟩ := t.divide
  obtain ⟨_,v,w⟩ := (i.refine p s).divide
  cases (v.merge (j.refine anySplits u)).1
  exact ⟨⟨_,v⟩,⟨_,w⟩⟩
theorem Path.start (h : Path P x y) (k : (Lt x y)) :
    ∃ f, P f x ∧ (Lo (ap f x) y) := by
  obtain ⟨_,t⟩ := h
  cases t with
  | nil => exact (k.ne rfl).elim
  | cons e _ _ d => exact ⟨_,e,d.le⟩
theorem Run.firstE (h : Run Limit P x y l) (k : Run Limit A x z l) (b : (Lt x y)) :
    ∃ f g, P f x ∧ A g x ∧ E f g := by
  cases h with
  | nil => exact (b.ne rfl).elim
  | cons p q =>
    cases k with
    | cons c d => exact ⟨_,_,p,c,E.trans q (E.symm d)⟩
theorem Run.bad (h : Run Limit P x y l) (k : Run Limit A x z l) (n : y ≠ z) :
    ∃ w f g, (Lo x w) ∧ P f w ∧ A g w ∧ E f g ∧ f ≠ g := by
  induction h with
  | nil => cases k; contradiction
  | @cons _ _ f _ _ _ p a _ _ i =>
    cases k with
    | @cons _ _ g _ _ _ q b _ d =>
      have e := E.trans a (E.symm b)
      by_cases j : f = g
      case pos =>
        subst g
        obtain ⟨_,_,_,r,u,v,t,s⟩ := i d n
        exact ⟨_,_,_,(down _ _).trans r,u,v,t,s⟩
      exact ⟨_,_,_,.refl _,p,q,e,j⟩
theorem Path.aligned (h : Path P x y) (k : Path A x z) (p : Splits P) (a : Splits A)
    (test : E y z) : ∃ t, Run Limit P x y t ∧ Run Limit A x z t := by
  obtain ⟨_,i⟩ := h
  obtain ⟨_,j⟩ := k
  obtain ⟨_,s,t⟩ := i.align j limitFrameEq test
  exact ⟨_,i.refine p s,j.refine a t⟩
theorem Path.bad (h : Path P x y) (k : Path A x z) (p : Splits P) (a : Splits A)
    (test : E y z) (n : y ≠ z) :
    ∃ w f g, (Lo x w) ∧ P f w ∧ A g w ∧ E f g ∧ f ≠ g := by
  obtain ⟨_,i,j⟩ := h.aligned k p a test
  exact i.bad j n
theorem Run.endE (h : Run Limit P x y l) (k : Run Limit A a z l) (e : E x a) :
    E y z := by
  induction h generalizing a with
  | nil => cases k; exact e
  | cons _ f _ _ i =>
    cases k with
    | cons _ g _ d => exact i d ((E.trans f (E.symm g)).mul e)
theorem E.transfer (h : E x y) (p : (Lo a x)) : ∃ b, (Lo b y) ∧ E a b := by
  obtain ⟨_,i⟩ := (least a).path
  obtain ⟨_,j⟩ := p.path
  obtain ⟨_,k⟩ := (least y).path
  obtain ⟨_,s,t⟩ := (i.append j).align k limitFrameEq h
  obtain ⟨_,_,rfl,u,_⟩ := s.divide
  obtain ⟨_,v,w⟩ := (k.refine anySplits t).divide
  exact ⟨_,w.le,(i.refine anySplits u).endE v (.refl _)⟩
theorem E.order (h : E x y) (i : (Lo x y)) : x = y := by
  obtain ⟨_,a,b⟩ := (Path.refl (P := AnyEdge) x).aligned i.path anySplits anySplits h
  by_cases k : x = y
  · exact k
  cases a with
  | nil => cases b; contradiction
  | cons _ _ _ t => exact ((under _ _).not_ge t.le).elim
theorem E.chain (h : E x y) (a : (Lo x t)) (b : (Lo y t)) : x = y := by
  rcases a.cmp b with k|k
  · exact h.order k
  exact (h.symm.order k).symm
theorem E.above (h : E x y) (n : x ≠ y) (a : (Lo x t)) (b : (Lo y u))
    (c : (Lo z t)) (d : (Lo z u)) : (Lt z x) ∧ (Lt z y) := by
  rcases a.side c with l|l
  · exact (n (h.chain (l.trans d) b)).elim
  rcases b.side d with r|r
  · exact (n (h.chain a (r.trans c))).elim
  exact ⟨l,r⟩
end Starling.WP
-- WP.Cone
namespace Starling.WP
variable {f g x y z u v t a b c d w : Q}
def AtBase (f z : Q) : Edges := fun a b => (Lo z b) ∧ (b = z → Drop f a)
theorem atBaseSplits (f z : Q) : Splits (AtBase f z) := by
  constructor
  · intro a b v h
    exact ⟨h.1,fun k => (h.2 k).trans (.step (.refl _))⟩
  intro a b v h
  have p := h.1.thenLt (under b v)
  exact ⟨p.le,fun k => (p.ne k.symm).elim⟩
theorem Lo.initial (p : (Lo z x)) (q : (Lo x (ap f z))) : Path (AtBase f z) z x :=
  ((Path.one (P := AtBase f z) (f := f) (z := z) ⟨.refl _,fun _ => .refl _⟩).cut
    (atBaseSplits f z) p q).1
theorem Lt.first (p : (Lt z x)) (q : (Lo x (ap f z))) : ∃ h, Drop f h ∧ (Lo (ap h z) x) := by
  obtain ⟨_,i,j⟩ := (p.le.initial q).start p
  exact ⟨_,i.2 rfl,j⟩
theorem Lo.shared (p : (Lo t (ap f z))) (q : (Lo t (ap g z))) (k : (Lt z t)) :
    ∃ h, Drop f h ∧ Drop g h := by
  obtain ⟨_,i,a⟩ := k.first p
  obtain ⟨_,j,b⟩ := k.first q
  obtain ⟨_,m,n⟩ := a.rays b
  exact ⟨_,i.trans m,j.trans n⟩
theorem Lo.reflectPart (h : (Lo f g)) (p : (Lo t (ap f z))) (q : (Lo t (ap g z)))
    (k : (Lt z t)) : (Lo (ap f z) (ap g z)) := by
  obtain ⟨_,m,n⟩ := p.shared q k
  exact (n.between m.le h).1.mul _
theorem Run.extendBase {l : Trail} (h : Run Join AnyEdge x y l) (p : (Lt z x)) :
    Run Join (AtBase f z) x y l := by
  induction h with
  | nil => exact .nil _
  | cons _ a b _ i =>
    exact .cons ⟨p.le,fun e => (p.ne e.symm).elim⟩ a b (i (p.trans (under ..)))
theorem E.cross (e : E x y) (i : (Lt z x)) (j : (Lo x (ap f z)))
    (k : (Lt z v)) (m : (Lo v (ap g z))) (n : (Lo v y)) :
    ∃ p q, Drop f p ∧ Drop g q ∧ E p q := by
  obtain ⟨_,d⟩ := n.path
  have a := i.le.initial j
  have b := (k.le.initial m).append ⟨_,d.extendBase k⟩
  obtain ⟨_,l,r⟩ := a.aligned b (atBaseSplits ..) (atBaseSplits ..) e
  obtain ⟨_,_,p,q,t⟩ := l.firstE r i
  exact ⟨_,_,p.2 rfl,q.2 rfl,t⟩
theorem E.rays (e : E x y) (i : (Lt z x)) (j : (Lo x (ap f z)))
    (k : (Lt z y)) (m : (Lo y (ap g z))) :
    ∃ p q, Drop f p ∧ Drop g q ∧ E p q := e.cross i j k m (.refl _)
theorem E.reflect (e : E x y) (h : (Lo f g)) (i : (Lt z x)) (j : (Lo x (ap f z)))
    (k : (Lt z v)) (m : (Lo v (ap g z))) (n : (Lo v y)) : (Lo (ap f z) (ap g z)) := by
  obtain ⟨_,_,p,q,a⟩ := e.cross i j k m n
  cases a.chain (p.le.trans h) q.le
  exact (q.between p.le h).1.mul _
def Cone (w x : Q) : Prop :=
  (Lo x w) ∨ ∃ a b z, (Lo a b) ∧ (Lo (ap b z) w) ∧ (Lo x (ap a z))
theorem Cone.extend (p : (Lo a b)) (h : (Lo x (ap a z))) : Cone ((ap b z)) x :=
  .inr ⟨_,_,_,p,.refl _,h⟩
theorem Cone.down (h : Cone w x) (p : (Lo y x)) : Cone w y := by
  rcases h with t|⟨_,_,_,a,b,c⟩
  · exact .inl (p.trans t)
  exact .inr ⟨_,_,_,a,b,p.trans c⟩
structure Branch (w x a b z : Q) : Prop where
  lower : (Lo a b)
  source : (Lo (ap b z) w)
  target : (Lo x (ap a z))
  outside : ¬ (Lo x w)
theorem Branch.base (h : Branch w x a b z) : (Lo z w) := (WP.down _ _).trans h.source
theorem Branch.above (h : Branch w x a b z) : (Lt z x) :=
  (h.target.side (WP.down _ _)).resolve_left fun p => h.outside (p.trans h.base)
theorem Branch.escape (h : Branch w x a b z) (e : E x y)
    (k : (Lt z t)) (p : (Lo t w)) (q : (Lo t y)) : False := by
  apply h.outside
  apply h.target.trans
  apply Lo.trans _ h.source
  rcases p.cmp h.source with i|i
  · exact e.reflect h.lower h.above h.target k i q
  exact e.reflect h.lower h.above h.target (under ..) (.refl _) (i.trans q)
theorem Branch.low (h : Branch w x a b z) (e : E x y) (p : (Lo y w)) : False := by
  rcases p.side h.base with i|i
  · exact h.above.not_ge ((e.symm.order (i.trans h.above.le)) ▸ i)
  exact h.escape e i p (.refl _)
theorem Branch.underMeet (h : Branch w x a b z) (p : Drop b t) : (Lo a t) := by
  rcases h.lower.cmp p.le with k|k
  · exact k
  exact (h.outside (h.target.trans (((p.between k h.lower).1.mul _).trans h.source))).elim
theorem Branch.eq (h : Branch w x a b z) (k : Branch w y c d u) (e : E x y) :
    x = y := by
  have r : z = u := by
    rcases h.base.side k.base with m|m
    · rcases m.eq_or with l|l
      · exact l
      exact (h.escape e l k.base k.above.le).elim
    exact (k.escape e.symm m h.base h.above.le).elim
  subst u
  obtain ⟨_,p,q⟩ := h.source.rays k.source
  rcases (h.underMeet p).cmp (k.underMeet q) with l|l
  · have s := e.reflect l h.above h.target k.above k.target (.refl _)
    exact e.chain (h.target.trans s) k.target
  have s := e.symm.reflect l k.above k.target h.above h.target (.refl _)
  exact e.chain h.target (k.target.trans s)
theorem Cone.cases' (h : Cone w x) : (Lo x w) ∨ ∃ a b z, Branch w x a b z := by
  by_cases k : (Lo x w)
  · exact .inl k
  obtain ⟨_,_,_,p,q,r⟩ := h.resolve_left k
  exact .inr ⟨_,_,_,p,q,r,k⟩
theorem E.cone (e : E x y) (p : Cone w x) (q : Cone w y) : x = y := by
  rcases p.cases' with a|⟨_,_,_,a⟩ <;> rcases q.cases' with b|⟨_,_,_,b⟩
  · exact e.chain a b
  · exact (b.low e.symm a).elim
  · exact (a.low e b).elim
  exact a.eq b e
theorem E.transferCone (e : E x y) (h : Cone w y) (p : (Lo z w)) (a : (Lt z x)) :
    (Lt z y) := by
  obtain ⟨_,k,q⟩ := e.transfer a.le
  cases q.cone (.inl p) (h.down k)
  exact ⟨k,fun r => a.ne (r.trans (e.symm.order (r ▸ a.le)))⟩
end Starling.WP
-- WP.Heads
namespace Starling.WP
variable {x y z f a b c d t u : Q}
def tower : Nat → Q
  | 0 => S
  | n+1 => (ap S (tower n))
def Thin (x : Q) := ∃ n, x = tower n
def Fat (x : Q) := ¬ Thin x
def Head (x : Q) : Prop := x = S ∨ (∃ a, x = (ap S a)) ∨ ∃ a b, x = (ap (ap S a) b)
def Dead (x : Q) := ¬Head x
def Active (x : Q) : Prop :=
  x = S ∨ (∃ a, x = (ap S a)) ∨ ∃ a b, x = (ap (ap S a) b) ∧ Thin a
def Idle (x : Q) := ¬ Active x
theorem Head.s : Head S := .inl rfl
theorem Head.one (a : Q) : Head ((ap S a)) := .inr (.inl ⟨_,rfl⟩)
theorem Head.two (a b : Q) : Head ((ap (ap S a) b)) := .inr (.inr ⟨_,_,rfl⟩)
theorem Active.s : Active S := .inl rfl
theorem Active.one (a : Q) : Active ((ap S a)) := .inr (.inl ⟨_,rfl⟩)
theorem Active.two (d : Thin a) (b : Q) : Active ((ap (ap S a) b)) :=
  .inr (.inr ⟨_,_,rfl,d⟩)
theorem Active.head (h : Active f) : Head f := by
  rcases h with rfl|⟨_,rfl⟩|⟨_,_,rfl,_⟩
  · exact .s
  · exact .one _
  exact .two _ _
theorem cls_unary {p} (h : cls p = (ap S a)) : ∃ t, p = (sa s t) ∧ cls t = a := by
  obtain ⟨_,rfl⟩ := rep a
  obtain ⟨_,rfl,_⟩ := BT.Same.one (Level.Frame.same (R := Join) (exactJoin h.symm))
  exact ⟨_,rfl,unary_inj h⟩
theorem unary_factor (h : (ap f z) = (ap S a)) : f = S ∧ z = a := by
  obtain ⟨_,rfl⟩ := rep f
  obtain ⟨_,rfl⟩ := rep z
  obtain ⟨_,e,q⟩ := cls_unary h
  cases e
  exact ⟨rfl,q⟩
theorem Head.cls_iff {p} : Head (cls p) ↔ HasHead p := by
  constructor
  · rintro (e|⟨_,e⟩|⟨a,b,e⟩)
    · cases (exactJoin e.symm).left_s
      exact ⟨_,.zero⟩
    · obtain ⟨_,rfl,_⟩ := cls_unary e
      exact ⟨_,.one _⟩
    obtain ⟨_,rfl⟩ := rep a
    obtain ⟨_,rfl⟩ := rep b
    obtain ⟨_,_,k,_⟩ := (exactJoin e.symm).head (.two _ _)
    exact ⟨_,k⟩
  rintro ⟨_,p⟩
  rw [sound p.red.join]
  rcases p.form with rfl|⟨a,rfl⟩|⟨a,b,rfl⟩
  · exact .s
  · exact .one (cls a)
  exact .two (cls a) (cls b)
theorem Dead.cls_iff {p} : Dead (cls p) ↔ ¬HasHead p := not_congr Head.cls_iff
theorem Dead.up (h : Dead f) (z : Q) : Dead ((ap f z)) := by
  obtain ⟨_,rfl⟩ := rep f
  obtain ⟨_,rfl⟩ := rep z
  exact Dead.cls_iff.mpr (none_app (Dead.cls_iff.mp h) _)
theorem Dead.fixed (h : Dead f) : Fixed f := fun a b e => h (e.symm ▸ Head.two a b)
theorem Dead.idle (h : Dead f) : Idle f := fun e => h e.head
theorem tower_cls {p} (h : Tower p) : Thin (cls p) := by
  induction h with
  | base => exact ⟨0,rfl⟩
  | succ _ i =>
    obtain ⟨n,e⟩ := i
    exact ⟨n+1,congrArg (ap S) e⟩
theorem Thin.s : Thin S := ⟨0,rfl⟩
theorem Thin.add (h : Thin a) : Thin ((ap S a)) := by
  obtain ⟨n,rfl⟩ := h
  exact ⟨n+1,rfl⟩
theorem Thin.cases' (h : Thin a) : a = S ∨ ∃ b, a = (ap S b) ∧ Thin b := by
  obtain ⟨_|n,rfl⟩ := h
  · exact .inl rfl
  exact .inr ⟨_,rfl,n,rfl⟩
theorem Thin.ofApp (h : Thin ((ap f z))) : f = S ∧ Thin z := by
  obtain ⟨_,e,k⟩ := h.cases'.resolve_left (app_ne_s _ _)
  obtain ⟨i,rfl⟩ := unary_factor e
  exact ⟨i,k⟩
theorem Thin.down (h : Thin f) (k : (Lo x f)) : Thin x := by
  obtain ⟨n,rfl⟩ := h
  induction n with
  | zero => rw [k.antisymm (least _)]; exact .s
  | succ n i =>
    rcases Fixed.s.under k with rfl|t
    · exact ⟨n+1,rfl⟩
    exact i t
theorem Thin.fixed (h : Thin f) : Fixed f := by
  rcases h.cases' with rfl|⟨_,rfl,_⟩
  · exact .s
  exact .one _
theorem Thin.active (h : Thin f) : Active f := by
  rcases h.cases' with rfl|⟨_,rfl,_⟩
  · exact .s
  exact .one _
theorem Thin.apply (h : Thin f) (x : Q) : Active ((ap f x)) := by
  rcases h.cases' with rfl|⟨_,rfl,k⟩
  · exact .one _
  exact .two k _
theorem Fat.ne (h : Fat f) : f ≠ S := fun k => h (k.symm ▸ Thin.s)
theorem Fat.up (h : Fat f) (k : (Lo f z)) : Fat z := fun a => h (a.down k)
theorem Fat.mul (h : Fat z) (f : Q) : Fat ((ap f z)) := h.up (down ..)
theorem fat_of_ne (n : f ≠ S) (z : Q) : Fat ((ap f z)) := fun h => n h.ofApp.1
theorem Fat.two (a b : Q) : Fat ((ap (ap S a) b)) := fat_of_ne (app_ne_s _ _) _
theorem Fat.cls_wide {p} (h : Fat (cls p)) : Wide p := fun i => h (tower_cls i)
theorem Fat.idleTwo (h : Fat a) (b : Q) : Idle ((ap (ap S a) b)) := by
  rintro (e|⟨_,e⟩|⟨_,_,e,k⟩)
  · exact app_ne_s _ _ e
  · exact unary_ne_two _ _ _ e.symm
  exact h ((binary_inj e).1.symm ▸ k)
theorem Idle.fat (h : Idle f) : Fat f := fun t => h t.active
theorem Dead.fat (h : Dead f) : Fat f := h.idle.fat
theorem active_of_head (w : Fat z) (h : Head ((ap f z))) : Active f := by
  obtain ⟨_,rfl⟩ := rep f
  obtain ⟨_,rfl⟩ := rep z
  rcases (has_wide w.cls_wide).mp (Head.cls_iff.mp h) with e|⟨r,e⟩|⟨_,_,e,v⟩
  · cases e; exact .s
  · cases e; exact .one (cls r)
  exact .inr (.inr ⟨_,_,head_eq e,tower_cls v⟩)
theorem Idle.dead (p : Idle f) (w : Fat z) : Dead ((ap f z)) :=
  fun h => p (active_of_head w h)
theorem Dead.three (h : Fat a) (k : Fat b) (w : Fat z) : Dead ((ap (ap a b) z)) := by
  obtain ⟨_,rfl⟩ := rep a
  obtain ⟨_,rfl⟩ := rep b
  obtain ⟨_,rfl⟩ := rep z
  exact Dead.cls_iff.mpr fun ⟨_,e⟩ => e.no_three h.cls_wide k.cls_wide w.cls_wide
theorem ladder {P : Q → Q → Prop} (d : Thin a)
    (start : P z ((ap b z))) (next : ∀ {u v}, P u v → P v ((ap u v))) :
    ∃ x y, (ap (ap (ap S a) b) z) = (ap (ap S x) y) ∧ P x y := by
  suffices ∀ {p u v : Q}, Thin p → P u v → ∃ x y, (ap (ap p u) v) = (ap (ap S x) y) ∧ P x y by
    rw [expand]
    exact this d start
  intro p u v t
  obtain ⟨n,rfl⟩ := t
  induction n generalizing u v with
  | zero => exact fun m => ⟨_,_,rfl,m⟩
  | succ n i =>
    intro m
    rw [tower,expand]
    exact i (next m)
theorem Active.present (h : Active f) (z : Q) : Head ((ap f z)) := by
  rcases h with rfl|⟨_,rfl⟩|⟨_,_,rfl,k⟩
  · exact .one _
  · exact .two _ _
  obtain ⟨_,_,e,_⟩ := ladder (P := fun _ _ => True) (b := _) (z := z) k trivial
    (fun _ => trivial)
  exact .inr (.inr ⟨_,_,e⟩)
theorem idleProduct (p : Fat a) (q : Fat b) : Idle ((ap a b)) :=
  fun h => Dead.three p q (Fat.two S S) (h.present _)
theorem thin_of_active (w : Fat z) (h : Active ((ap f z))) : Thin f :=
  Classical.byContradiction fun p => idleProduct p w h
end Starling.WP
-- WP.Visible
namespace Starling.WP
variable {x y z f a b c d t u v : Q}
inductive Light : Q → Prop where
  | s : Light S
  | two {a b : Q} : Thin a → Light b → Light ((ap (ap S a) b))
def Heavy (x : Q) : Prop := ¬ Light x
def Cold (x : Q) : Prop := ¬ Drop x S
def Sheltered (x : Q) : Prop := ∃ y, Idle y ∧ (Lo y x)
theorem Light.hot (p : Light x) : Drop x S := by
  induction p with
  | s => exact .refl _
  | two _ _ i => exact .step i
theorem Light.down (p : Light x) (h : (Lo y x)) : Light y := by
  induction p with
  | s => rw [h.antisymm (least _)]; exact .s
  | two t b i =>
    rcases (Fixed.one _).under h with rfl|k
    · exact .two t b
    exact i k
theorem Light.fat (p : Light x) (h : x ≠ S) : Fat x := by
  cases p with
  | s => contradiction
  | two => exact .two _ _
theorem Light.active (p : Light x) : Active x := by
  cases p with
  | s => exact .s
  | two t => exact .two t _
theorem Light.parts (p : Light ((ap (ap S a) b))) : Thin a ∧ Light b := by
  generalize e : (ap (ap S a) b) = t at p
  cases p with
  | s => exact (app_ne_s _ _ e).elim
  | two k l =>
    obtain ⟨rfl,rfl⟩ := binary_inj e
    exact ⟨k,l⟩
theorem Heavy.up (p : Heavy x) (h : (Lo x y)) : Heavy y := fun k => p (k.down h)
theorem Heavy.add (p : Heavy x) (f : Q) : Heavy ((ap f x)) := p.up (down ..)
theorem Cold.heavy (p : Cold x) : Heavy x := fun k => p k.hot
theorem Idle.heavy (h : Idle x) : Heavy x := fun p => h p.active
theorem Dead.cold (p : Dead x) : Cold x :=
  fun k => p ((k.stop p.fixed) ▸ Head.s)
theorem Cold.one (a : Q) : Cold ((ap S a)) :=
  fun h => app_ne_s _ _ (h.stop (.one _)).symm
theorem Cold.up (p : Cold x) (h : (Lo x y)) : Cold y :=
  fun k => p (k.between (least _) h).2
theorem Cold.add (p : Cold x) (f : Q) : Cold ((ap f x)) := p.up (down ..)
theorem Cold.drop (p : Cold x) (k : Drop x y) : Cold y := fun h => p (k.trans h)
theorem Cold.ne (p : Cold x) : x ≠ S := by rintro rfl; exact p (.refl _)
theorem Drop.coldMul (p : Drop x S) (y : Q) : Cold ((ap x y)) :=
  (Cold.one y).up (p.mul y)
theorem Sheltered.up (p : Sheltered x) (h : (Lo x y)) : Sheltered y := by
  obtain ⟨_,d,k⟩ := p
  exact ⟨_,d,k.trans h⟩
theorem Sheltered.add (p : Sheltered x) (f : Q) : Sheltered ((ap f x)) := p.up (down ..)
theorem Sheltered.fat (p : Sheltered x) : Fat x := by
  obtain ⟨_,d,k⟩ := p
  exact d.fat.up k
theorem Sheltered.child (p : Sheltered ((ap f z))) (h : Active ((ap f z))) (k : Fixed f) :
    Sheltered z := by
  obtain ⟨_,d,a⟩ := p
  rcases k.under a with rfl|j
  · exact (d h).elim
  exact ⟨_,d,j⟩
theorem Drop.light (p : Drop x S) (n : ¬Sheltered x) : Light x := by
  suffices ∀ {y}, Drop x y → y = S → Light x from this p rfl
  intro y h
  clear p
  induction h with
  | refl => rintro rfl; exact .s
  | @step a b c _ i =>
    intro e
    have d : Thin a := Classical.byContradiction fun k => n ⟨_,Fat.idleTwo k b,.refl _⟩
    exact .two d (i (fun q => n (q.add _)) e)
theorem Heavy.either (h : Heavy x) : Cold x ∨ Sheltered x := by
  by_cases k : Drop x S
  · exact .inr (Classical.byContradiction fun n => h (k.light n))
  exact .inl k
inductive Reach : Q → Q → Prop where
  | refl (a : Q) : Reach a a
  | right {a b c : Q} : Reach c b → Reach c ((ap (ap S a) b))
  | left {a b c : Q} : (Lo a b) → Reach c a → Reach c ((ap (ap S a) b))
theorem Reach.le (p : (Reach x y)) : (Lo x y) := by
  induction p with
  | refl => exact .refl _
  | right _ i => exact i.trans (down ..)
  | left h _ i => exact (i.trans h).trans (down ..)
theorem Reach.trans (p : (Reach x y)) (q : (Reach y z)) : (Reach x z) := by
  induction q with
  | refl => exact p
  | right _ i => exact .right (i p)
  | left h _ i => exact .left h (i p)
theorem Drop.reach (p : Drop x y) : (Reach y x) := by
  induction p with
  | refl => exact .refl _
  | step _ i => exact .right i
theorem Reach.binary (p : (Reach x (ap (ap S a) b))) :
    x = (ap (ap S a) b) ∨ (Reach x b) ∨ ((Lo a b) ∧ (Reach x a)) := by
  generalize e : (ap (ap S a) b) = v at p ⊢
  cases p with
  | refl => exact .inl rfl
  | right h =>
    obtain ⟨rfl,rfl⟩ := binary_inj e
    exact .inr (.inl h)
  | left k h =>
    obtain ⟨rfl,rfl⟩ := binary_inj e
    exact .inr (.inr ⟨k,h⟩)
theorem Reach.fixed (h : (Reach x y)) (k : Fixed y) : x = y := by
  cases h with
  | refl => rfl
  | right | left => exact (k _ _ rfl).elim
theorem Reach.preserve {P : Q → Prop} (p : (Reach x y)) (q : P y)
    (step : ∀ {a b}, P ((ap (ap S a) b)) → P b ∧ ((Lo a b) → P a)) : P x := by
  induction p with
  | refl => exact q
  | right _ i => exact i (step q).1
  | left h _ i => exact i ((step q).2 h)
structure Quiet (x : Q) : Prop where
  one : ∀ {a}, ¬((Reach (ap S a) x))
  two : ∀ {a b}, (Reach (ap (ap S a) b) x) → (Lo a b)
theorem Quiet.down (p : Quiet x) (h : (Reach y x)) : Quiet y :=
  ⟨fun k => p.one (k.trans h),fun k => p.two (k.trans h)⟩
theorem Dead.quiet (p : Dead x) : Quiet x :=
  ⟨fun k => p ((k.fixed p.fixed) ▸ Head.one _),
   fun k => (p ((k.fixed p.fixed) ▸ Head.two _ _)).elim⟩
theorem quiet_of_closed {P : Q → Prop} (p : P x)
    (h : ∀ {a}, P a → Dead a ∨ ∃ b c, a = (ap (ap S b) c) ∧ (Lo b c) ∧ P b ∧ P c) :
    Quiet x := by
  have inv : ∀ {y}, (Reach y x) → P y := by
    intro y r
    apply r.preserve p
    intro a b q
    obtain k|⟨_,_,e,_,u,v⟩ := h q
    · exact (k (.two _ _)).elim
    obtain ⟨rfl,rfl⟩ := binary_inj e
    exact ⟨v,fun _ => u⟩
  constructor
  · intro a t
    obtain k|⟨_,_,e,_⟩ := h (inv t)
    · exact k (.one _)
    exact unary_ne_two _ _ _ e
  intro a b t
  obtain k|⟨_,_,e,l,_⟩ := h (inv t)
  · exact (k (.two _ _)).elim
  obtain ⟨rfl,rfl⟩ := binary_inj e
  exact l
end Starling.WP
-- WP.Heavy
namespace Starling.WP
variable {x y z f a b c d t u v w : Q}
theorem Cold.bound (p : Cold x) (q : (Lo (ap S c) (ap f x))) : (Lo c x) := by
  rcases ((down _ _).trans q).side (down ..) with h|k
  · exact h
  obtain ⟨g,v,i,_,j⟩ := inside k ((under ..).thenLe q)
  obtain ⟨_,m,n⟩ := j.rays q
  cases n.stop .s
  exact ((p.up i).add g m).elim
inductive Hull (x : Q) : Q → Prop where
  | base : Hull x x
  | single (f : Q) : Hull x ((ap f x))
  | prod {u v : Q} : Hull x u → Hull x v → Hull x ((ap u v))
  | low {u v : Q} : Sheltered u → (Lo u x) → Hull x v → Hull x ((ap u v))
theorem Hull.le (h : Hull x y) : (Lo x y) := by
  induction h with
  | base => exact .refl _
  | single => exact down ..
  | prod _ _ _ i | low _ _ _ i => exact i.trans (down ..)
theorem Hull.sheltered (h : Hull x y) (p : Sheltered x) : Sheltered y := p.up h.le
theorem hullOp (p : Sheltered x) (h : Hull x y ∨ (Sheltered y ∧ (Lo y x))) :
    Sheltered y := h.elim (fun d => d.sheltered p) And.left
theorem Hull.bound (p : Sheltered x) (h : Hull x ((ap f y))) (k : Active ((ap f y))) :
    (Lo y x) := by
  generalize e : (ap f y) = t at h k
  cases h with
  | base => exact e ▸ down _ _
  | single g =>
    apply (thin_of_active p.fat k).fixed.adj
    rw [← e]
    exact under ..
  | prod a b => exact (idleProduct (a.sheltered p).fat (b.sheltered p).fat k).elim
  | low a _ b => exact (idleProduct a.fat (b.sheltered p).fat k).elim
theorem hullChild (p : Sheltered x)
    (h : Hull x ((ap f y)) ∨ (Sheltered ((ap f y)) ∧ (Lo (ap f y) x)))
    (k : Active ((ap f y))) (i : Fixed f) : Sheltered y ∧ (Lo y x) :=
  ⟨(hullOp p h).child k i,h.elim (fun d => d.bound p k)
    (fun d => (down _ _).trans d.2)⟩
theorem hullLadder (t : Thin a) (l : Hull x z) (r : Hull x ((ap b z)))
    (e : (ap (ap (ap S a) b) z) = (ap (ap S u) v)) : Hull x u ∧ Hull x v := by
  obtain ⟨_,_,j,k⟩ := ladder (P := fun u v => Hull x u ∧ Hull x v)
    t ⟨l,r⟩ (fun q => ⟨q.2,.prod q.1 q.2⟩)
  obtain ⟨rfl,rfl⟩ := binary_inj (e.symm.trans j)
  exact k
def HullView (x y : Q) : Prop := Hull x y ∨ (Lo y x)
theorem hullProdView (p : Sheltered x) (h : Hull x f ∨ (Sheltered f ∧ (Lo f x)))
    (i : Hull x z) (e : (ap f z) = (ap (ap S a) b)) : HullView x a ∧ HullView x b := by
  have k : Head ((ap f z)) := e.symm ▸ Head.two a b
  rcases active_of_head (i.sheltered p).fat k with rfl|⟨_,rfl⟩|⟨_,_,rfl,d⟩
  · exact (unary_ne_two _ _ _ e).elim
  · obtain ⟨rfl,rfl⟩ := binary_inj e
    exact ⟨.inr (hullChild p h (.one _) .s).2,.inl i⟩
  obtain ⟨q,r⟩ := hullChild p h (.two d _) (.one _)
  obtain ⟨j,l⟩ := hullLadder d i (.low q r i) e
  exact ⟨.inl j,.inl l⟩
theorem HullView.step (p : Sheltered x) (h : HullView x ((ap (ap S a) b))) :
    HullView x b ∧ ((Lo a b) → HullView x a) := by
  rcases h with m|m
  · generalize e : (ap (ap S a) b) = t at m
    cases m with
    | base =>
      have k : (Lo b x) := e ▸ down ((ap S a)) b
      exact ⟨.inr k,fun r => .inr (r.trans k)⟩
    | single f =>
      have k : Head ((ap f x)) := e ▸ Head.two _ _
      rcases active_of_head p.fat k with rfl|⟨_,rfl⟩|⟨_,_,rfl,d⟩
      · exact (unary_ne_two _ _ _ e.symm).elim
      · obtain ⟨rfl,rfl⟩ := binary_inj e
        exact ⟨.inl .base,fun r => .inr r⟩
      obtain ⟨j,l⟩ := hullLadder d (.base (x := x)) (.single _) e.symm
      exact ⟨.inl l,fun _ => .inl j⟩
    | prod l r =>
      obtain ⟨j,k⟩ := hullProdView p (.inl l) r e.symm
      exact ⟨k,fun _ => j⟩
    | low l t r =>
      obtain ⟨j,k⟩ := hullProdView p (.inr ⟨l,t⟩) r e.symm
      exact ⟨k,fun _ => j⟩
  have k := (down _ _).trans m
  exact ⟨.inr k,fun r => .inr (r.trans k)⟩
theorem Heavy.unary (p : Heavy x) (k : (Reach (ap S c) (ap f x))) : (Lo c x) := by
  rcases p.either with h|h
  · exact h.bound k.le
  rcases k.preserve (P := HullView x) (.inl (.single _)) (fun v => HullView.step h v)
    with t|t
  · exact t.bound h (.one _)
  exact (down _ _).trans t
theorem Heavy.ordered (p : Heavy x) (q : (Lo (ap (ap S a) b) (ap f x))) (k : (Lt x b)) :
    (Lo a b) := by
  obtain ⟨_,_,i,j,m⟩ := inside k ((under ..).thenLe q)
  obtain ⟨_,r,d⟩ := m.rays q
  cases d.stop (.one _)
  exact ((p.up i).unary r.reach).trans j
theorem Heavy.unordered (p : Heavy x) (q : (Lo (ap (ap S a) b) (ap f x)))
    (u : ¬ (Lo a b)) : (Lo b x) :=
  (((down _ _).trans q).side (down ..)).resolve_right fun k => u (p.ordered q k)
end Starling.WP
-- WP.Lambda
namespace Starling.WP
variable {x y z f a b c d t u v w g : Q}
def Stripped (z t : Q) : Prop := ∀ {y}, (Lt z y) → (Lo y t) → Heavy y
theorem Stripped.up (p : Stripped z x) (q : (Lt z x)) (k : (Lo x y)) :
    Stripped z y := by
  intro t i j
  rcases j.cmp k with h|h
  · exact p i h
  exact (p q (.refl _)).up h
def Lambda (w x : Q) : Prop :=
  (Lo x w) ∨ ∃ a b z, (Lo a b) ∧ (Lo (ap b z) w) ∧ (Lo x (ap a z)) ∧ Light z ∧ Stripped z ((ap a z))
theorem Lambda.extend (p : (Lo a b)) (h : Light z) (k : Stripped z ((ap a z))) :
    Lambda ((ap b z)) ((ap a z)) := .inr ⟨_,_,_,p,.refl _,.refl _,h,k⟩
theorem Lambda.refl (x : Q) : Lambda x x := .inl (.refl _)
theorem Lambda.cone (p : Lambda w x) : Cone w x := by
  rcases p with h|⟨_,_,_,i,j,k,_⟩
  · exact .inl h
  exact .inr ⟨_,_,_,i,j,k⟩
theorem Lambda.down (p : Lambda w x) (h : (Lo y x)) : Lambda w y := by
  rcases p with t|⟨_,_,_,i,j,k,r,s⟩
  · exact .inl (h.trans t)
  exact .inr ⟨_,_,_,i,j,h.trans k,r,s⟩
theorem Lambda.up (p : Lambda w x) (h : (Lo w t)) : Lambda t x := by
  rcases p with q|⟨_,_,_,i,j,k,r,s⟩
  · exact .inl (q.trans h)
  exact .inr ⟨_,_,_,i,j.trans h,k,r,s⟩
theorem Lambda.trans (p : Lambda w x) (h : Lambda x v) : Lambda w v := by
  rcases h with m|⟨a,g,y,l,h,m,r,s⟩
  · exact p.down m
  apply Lambda.down _ m
  by_cases k : (Lo x w)
  · exact .inr ⟨_,_,_,l,h.trans k,.refl _,r,s⟩
  obtain ⟨d,c,z,i,j,q,_,b⟩ := p.resolve_left k
  have n := h.trans q
  have e := (WP.down _ _).trans n
  rcases e.side (WP.down _ _) with t|t
  · rcases t.eq_or with eq|u
    · subst y
      obtain ⟨_,f,g'⟩ := n.rays (.refl _)
      rcases l.cmp f.le with o|o
      · exact .inr ⟨_,_,_,(o.trans g'.le).trans i,j,.refl _,r,s⟩
      exact p.down (((f.between o l).1.mul _).trans h)
    rcases n.cmp (WP.down _ _) with v|v
    · exact .inr ⟨_,_,_,l,(v.trans (WP.down ..)).trans j,.refl _,r,s⟩
    obtain ⟨_,f,o⟩ := u.first v
    rcases l.cmp f.le with e'|e'
    · exact .inr ⟨_,_,_,e',(o.trans (WP.down ..)).trans j,.refl _,r,s⟩
    exact p.down (((f.between e' l).1.mul _).trans h)
  exact (b t e r).elim
theorem Lambda.common (p : Lambda w x) (i : Heavy v) (j : (Lo v x)) (k : (Lo v w)) :
    (Lo x w) := by
  apply Classical.byContradiction
  intro n
  obtain ⟨_,_,z,a,b,c,l,_⟩ := p.resolve_left n
  have h : Branch w x _ _ z := ⟨a,b,c,n⟩
  rcases (j.trans c).side (WP.down _ _) with r|r
  · exact i (l.down r)
  exact h.escape (.refl _) r k j
theorem Lambda.matchCold (p : Lambda b a) (c : Cold a)
    (e : E x y) (i : (Lt z x)) (j : (Lo x (ap a z))) (k : (Lt z y)) (l : (Lo y (ap b z))) :
    (Lo a b) := by
  obtain ⟨_,_,m,n,r⟩ := e.rays i j k l
  cases r.cone (p.cone.down m.le) (.inl n.le)
  exact p.common (c.drop m).heavy m.le n.le
end Starling.WP
-- WP.Bounded
namespace Starling.WP
abbrev Class := Q → Prop
def Covers (P : Class) (l : List Q) : Prop := ∀ {x}, P x → x ∈ l
def Bounded (P : Class) : Prop := ∃ l, Covers P l
variable {P A B : Class} {x y z f a b c d t u v w : Q}
theorem Bounded.one (x : Q) : Bounded (fun t => t = x) :=
  ⟨[x],fun h => List.mem_singleton.mpr h⟩
theorem Bounded.empty (h : ∀ {x}, P x → False) : Bounded P :=
  ⟨[],fun p => (h p).elim⟩
theorem Bounded.mono (h : Bounded A) (p : ∀ {x}, P x → A x) : Bounded P := by
  obtain ⟨_,u⟩ := h
  exact ⟨_,fun k => u (p k)⟩
theorem Bounded.combine (h : Bounded A) (k : Bounded B)
    (p : ∀ {x}, P x → A x ∨ B x) : Bounded P := by
  obtain ⟨l,u⟩ := h
  obtain ⟨r,v⟩ := k
  exact ⟨l ++ r,fun q => List.mem_append.mpr ((p q).imp (fun a => u a) (fun b => v b))⟩
theorem minimalNat (T : Nat → Prop) (h : ∃ n, T n) : ∃ n, T n ∧ ∀ m, T m → n ≤ m := by
  obtain ⟨n,d⟩ := h
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases q : ∃ m, m < n ∧ T m
    · obtain ⟨m,i,j⟩ := q
      exact ih m i j
    exact ⟨n,d,fun m v => Nat.le_of_not_gt (fun k => q ⟨m,k,v⟩)⟩
theorem Bounded.minimal (p : Bounded P) :
    ∃ l, Covers P l ∧ ∀ r, Covers P r → l.length ≤ r.length := by
  obtain ⟨l,u⟩ := p
  obtain ⟨_,⟨r,i,rfl⟩,j⟩ := minimalNat (fun n => ∃ r, Covers P r ∧ r.length = n)
    ⟨_,l,u,rfl⟩
  exact ⟨r,i,fun v q => j _ ⟨_,q,rfl⟩⟩
noncomputable def Bounded.size (p : Bounded P) : Nat := p.minimal.choose.length
theorem Bounded.sizeLe (p : Bounded P) (a : Bounded A) (i : ∀ {x}, P x → A x) :
    p.size ≤ a.size :=
  p.minimal.choose_spec.2 _ (fun h => a.minimal.choose_spec.1 (i h))
open Classical in
theorem Bounded.sizeLt (p : Bounded P) (a : Bounded A) (i : ∀ {x}, P x → A x)
    (q : A x) (k : ¬P x) : p.size < a.size := by
  let l := a.minimal.choose
  have v : Covers A l := a.minimal.choose_spec.1
  have r : Covers P (l.erase x) := by
    intro t h
    have d : t ≠ x := fun e => k (e ▸ h)
    exact (List.mem_erase_of_ne d).mpr (v (i h))
  have b : p.size ≤ (l.erase x).length := p.minimal.choose_spec.2 _ r
  have j := List.length_pos_of_mem (v q)
  rw [List.length_erase_of_mem (v q)] at b
  change _ < l.length
  omega
end Starling.WP
-- WP.Zachos
namespace Starling.WP
variable {x y z f a b c d t u v w g : Q}
def Zed (x : Q) : Prop := ∃ i j, x = cls (Z i j)
theorem zed (i j) : Zed (cls (Z i j)) := ⟨_,_,rfl⟩
theorem Zed.next (h : Zed x) : ∃ k y, x = (ap (ap S (cls (G k))) y) ∧ Zed y := by
  obtain ⟨i,j,rfl⟩ := h
  obtain ⟨_,_,_,e⟩ := Row.zStep i j
  exact ⟨_,_,head_eq e,zed ..⟩
theorem Zed.child (h : Zed ((ap (ap S a) b))) : (∃ k, a = cls (G k)) ∧ Zed b := by
  obtain ⟨_,_,e,n⟩ := h.next
  obtain ⟨rfl,rfl⟩ := binary_inj e
  exact ⟨⟨_,rfl⟩,n⟩
theorem Zed.drop (h : Zed x) (q : Drop x y) : Zed y := by
  induction q with
  | refl => exact h
  | step _ i => exact i h.child.2
theorem Zed.notFixed (h : Zed x) (k : Fixed x) : False := by
  obtain ⟨_,_,e,_⟩ := h.next
  exact k _ _ e
theorem g_zero : cls (G 0) = (ap (ap S ((ap S S))) ((ap S S))) := rfl
theorem g_succ (k) : cls (G (k+1)) = (ap (ap S S) (cls (G k))) := rfl
theorem g_drop (k) : Drop (cls (G k)) ((ap S S)) := by
  induction k with
  | zero => rw [g_zero]; exact .step (.refl _)
  | succ k i => rw [g_succ]; exact .step i
theorem g_zero_ap (z) :
    (ap (cls (G 0)) z) = (ap (ap S ((ap (ap S S) z))) ((ap z ((ap (ap S S) z))))) := by
  rw [g_zero,expand,expand]
theorem g_succ_ap (k z) : (ap (cls (G (k+1))) z) = (ap (ap S z) ((ap (cls (G k)) z))) := by
  rw [g_succ,expand]
theorem g_cold (k z) : Cold ((ap (cls (G k)) z)) := by
  induction k with
  | zero =>
    by_cases h : Drop z S
    · rw [g_zero_ap]
      exact (h.coldMul _).add _
    exact Cold.add h _
  | succ k i => rw [g_succ_ap]; exact i.add _
theorem g_disjoint (k) (p : Zed f) (h : Drop (cls (G k)) x) (q : Drop f x) : False := by
  rcases h.le.cmp (g_drop k).le with i|i
  · have e := (h.between i (g_drop k).le).2.stop (.one _)
    subst x
    exact (p.drop q).notFixed (.one _)
  exact ((p.drop q).drop ((g_drop k).between i h.le).2).notFixed (.one _)
def Deep (z x : Q) : Prop := ∃ f, Zed f ∧ (Lo (ap f z) x)
theorem Zed.deep (p : Zed f) (z : Q) : Deep z ((ap f z)) := ⟨_,p,.refl _⟩
theorem Zed.lower (h : Zed f) (p : (Lt z x)) (q : (Lo x (ap f z))) : Deep z x := by
  obtain ⟨_,i,j⟩ := p.first q
  exact ⟨_,h.drop i,j⟩
theorem Deep.up (p : Deep z x) (q : (Lo x y)) : Deep z y := by
  obtain ⟨_,i,j⟩ := p
  exact ⟨_,i,j.trans q⟩
theorem Deep.lt (p : Deep z x) : (Lt z x) := by
  obtain ⟨_,_,q⟩ := p
  exact (under _ _).thenLe q
theorem Deep.drop (p : Deep z x) (d : Drop x y) : Deep z y := by
  induction d with
  | refl => exact p
  | step _ i =>
    obtain ⟨_,r,h⟩ := p
    obtain ⟨_,_,rfl,k⟩ := r.next
    rw [expand] at h
    exact i ⟨_,k,(Fixed.one _).adj ((under ..).thenLe h)⟩
theorem Deep.cold (p : Deep z x) : Cold x := fun k =>
  (p.drop k).lt.not_ge (least _)
theorem Cold.newUnary (p : Cold z) (q : (Lo (ap S x) (ap f z))) (h : (Lt z (ap S x))) :
    x = z ∧ Drop f S := by
  have e := (p.bound q).antisymm (Fixed.s.adj h)
  subst x
  exact ⟨rfl,q.terminal .s⟩
theorem Zed.noUnary (h : Zed f) (p : (Lt z (ap S a))) (q : (Lo (ap S a) (ap f z))) : False := by
  obtain ⟨_,d,t⟩ := p.first q
  clear p
  induction d with
  | refl =>
    have e := (unary_factor (t.antisymm q)).1
    exact h.notFixed (e.symm ▸ Fixed.s)
  | step _ i =>
    obtain ⟨⟨_,rfl⟩,k⟩ := h.child
    rw [expand] at q
    rcases q.side (down ..) with b|b
    · exact i k b t
    exact g_cold _ _ ((k.deep _).cold.newUnary q b).2
end Starling.WP
-- WP.Unaries
namespace Starling.WP
variable {x y z f a b c d t u v w g : Q}
theorem passUnary {p} (k : Row.Pass p) : ∃ c, Drop (cls p) ((ap S c)) := by
  induction k with
  | one a => exact ⟨cls a,.refl _⟩
  | next e _ i =>
    obtain ⟨_,d⟩ := i
    rw [head_eq e]
    exact ⟨_,.step d⟩
theorem passCold {p} (k : Row.Pass p) : Cold (cls p) := by
  obtain ⟨_,d⟩ := passUnary k
  exact (Cold.one _).up d.le
theorem markCold {p} (k : Row.Mark p) : Cold (cls p) := by
  obtain ⟨_,_,e,_,m⟩ := k
  rw [head_eq e]
  exact (passCold m).add _
def Unaries (t a : Q) : Prop := (Lo (ap S a) t)
theorem unaries_right (f z) (p : Bounded (Unaries z)) : Bounded (Unaries ((ap f z))) := by
  obtain ⟨r,rfl⟩ := rep f
  obtain ⟨w,rfl⟩ := rep z
  have k := Row.finite r w
  induction k with
  | @leaf f z h =>
    apply p.combine (Bounded.one (cls z))
    intro a q
    rcases (Fixed.cls_iff.mpr h).under q with e|e
    · exact .inr (unary_factor e.symm).2.symm
    exact .inl e
  | @cut f z h =>
    cases h with
    | zach _ _ _ =>
      apply p.mono
      intro a q
      rcases Lo.side q (down ..) with i|i
      · exact i
      exact ((zed ..).noUnary i q).elim
    | back e h k r =>
      have c := (markCold ⟨_,_,e,h,k⟩).up (Drop.ofPath r).le
      apply p.combine (Bounded.one (cls z))
      intro a q
      rcases Lo.side q (down ..) with i|i
      · exact .inl i
      exact .inr (c.newUnary q i).1
  | fork e _ _ i j =>
    rw [head_eq e,expand]
    exact j (i p)
theorem unaries (x : Q) : Bounded (Unaries x) := by
  induction x using Q.ind with
  | b => exact .empty fun p => app_ne_s _ _ (Lo.antisymm p (least _))
  | a _ _ _ i => exact unaries_right _ _ i
noncomputable def unary (x : Q) := (unaries x).size
theorem Lo.unary (p : (Lo x y)) : unary x ≤ unary y :=
  (unaries _).sizeLe (unaries _) (fun q => Lo.trans q p)
theorem Lo.unaryLt (p : (Lo (ap S x) y)) : WP.unary x < WP.unary y :=
  (unaries _).sizeLt (unaries _) (fun q => Lo.trans q ((down _ _).trans p))
    (x := x) p (under ..).not_ge
end Starling.WP
-- WP.Adjacent
namespace Starling.WP
variable {x y z f a b c d t u v w g r : Q}
def Passes (b c : Q) : Prop := Drop b ((ap S c)) ∧ ∀ z, Drop ((ap b z)) ((ap (ap S c) z))
theorem Passes.one (c) : Passes ((ap S c)) c := ⟨.refl _,fun _ => .refl _⟩
theorem Passes.step (p : Passes b c) : Passes ((ap (ap S S) b)) c :=
  ⟨.step p.1,fun v => by rw [expand]; exact .step (p.2 v)⟩
theorem passFull {p} (k : Row.Pass p) : ∃ c, Passes (cls p) c := by
  induction k with
  | one a => exact ⟨_,.one (cls a)⟩
  | next e _ i =>
    obtain ⟨_,d⟩ := i
    rw [head_eq e]
    exact ⟨_,d.step⟩
theorem Drop.avoidsDead (p : Drop x y) (i : (Lt y t)) (j : (Lo t x))
    (k : Dead t) : False :=
  i.ne ((p.between i.le j).2.stop k.fixed)
theorem Idle.passesAux (p : Idle r) (d : Drop x r) :
    ∀ {b}, x = (ap b r) → ∃ c, Passes b c := by
  induction d with
  | refl => exact fun e => ((under _ _).ne e).elim
  | @step u v r d i =>
    intro b e
    have h : Head ((ap b r)) := e ▸ Head.two _ _
    rcases active_of_head p.fat h with rfl|⟨c,rfl⟩|⟨a,c,rfl,j⟩
    · exact (unary_ne_two _ _ _ e.symm).elim
    · exact ⟨_,.one _⟩
    rcases j.cases' with rfl|⟨t,rfl,_⟩
    · rw [expand] at e
      obtain ⟨_,k⟩ := binary_inj e
      obtain ⟨_,w⟩ := i p k
      exact ⟨_,w.step⟩
    have q : Drop ((ap (ap (ap S ((ap S t))) c) r)) r := e ▸ Drop.step (a := u) d
    rw [expand,expand] at q
    exact (q.avoidsDead ((under ..).trans (under ..)) (down ..)
      (p.dead (p.fat.mul _))).elim
theorem passes (h : Idle r ∨ Thin b) (d : Drop ((ap b r)) r) : ∃ c, Passes b c := by
  rcases h with p|p
  · exact p.passesAux d rfl
  rcases p.cases' with rfl|⟨_,rfl,_⟩
  · exact ((under ..).ne (d.stop (.one _))).elim
  exact ⟨_,.one _⟩
theorem noShareUnary (p : (Lo x (ap b r))) (q : (Lo x (ap (ap S b) r))) : (Lo x r) := by
  rcases p.side (down ..) with i|i
  · exact i
  have k := (down ..).reflectPart p q i
  exact ((under _ _).ne ((Lo.through (down ..) k (.refl _)).stop (.one _))).elim
theorem adjacent_aux (n : Nat) (m : unary b = n)
    (u : Fat r) (v : Idle w) (h : Idle r ∨ Thin b)
    (i : (Lo (ap (ap b r) w) t)) (j : (Lo (ap (ap (ap S b) r) w) t)) : False := by
  induction n using Nat.strongRecOn generalizing b r w with
  | ind _ ih =>
    obtain ⟨_,p,q⟩ := i.rays j
    have d := (p.between (noShareUnary p.le q.le) (down ..)).1
    obtain ⟨c,k⟩ := passes h d
    have a := (k.2 r).mul w
    have e := (k.2 w).mul ((ap r w))
    rw [expand] at j a
    exact ih _ (m ▸ k.1.le.unaryLt) rfl v.fat (idleProduct u v.fat) (.inl v)
      (a.trans i) (e.trans j)
theorem adjacent (u : Fat r) (v : Idle w) (h : Idle r ∨ Thin b)
    (i : (Lo (ap (ap b r) w) t)) (j : (Lo (ap (ap (ap S b) r) w) t)) : False :=
  adjacent_aux _ rfl u v h i j
end Starling.WP
-- WP.Spans
namespace Starling.WP
variable {x y z f a b c d t u v w g r : Q}
def Across (t z : Q) : Prop := ∃ h, (Lo t (ap h z))
def Starts (t u v : Q) : Prop := Bounded (fun z => (Lo u z) ∧ (Lt z v) ∧ Across t z)
def Short (t f z : Q) : Prop := (Lo (ap f z) t) → Starts t z ((ap f z))
theorem Starts.join (p : Starts t u v) (q : Starts t v w) (i : (Lo v w)) :
    Starts t u w := by
  apply Bounded.combine p q
  rintro _ ⟨j,l,h⟩
  rcases i.side l.le with k|k
  · exact .inr ⟨k,l,h⟩
  exact .inl ⟨j,k,h⟩
theorem Short.pair (p : Short t b z) (q : Short t ((ap a z)) ((ap b z))) :
    Short t ((ap (ap S a) b)) z := by
  unfold Short
  rw [expand]
  intro k
  exact (p ((down ..).trans k)).join (q k) (down ..)
theorem Short.only (k : ∀ {x}, (Lo (ap f z) t) → (Lt z x) → (Lt x (ap f z)) → Across t x → False) :
    Short t f z := by
  intro p
  apply (Bounded.one z).mono
  rintro _ ⟨q,h,d⟩
  exact (q.eq_or.resolve_right fun i => k p i h d).symm
theorem Fixed.short (p : Fixed f) (z t : Q) : Short t f z :=
  Short.only fun _ i j _ => i.not_ge (p.adj j)
def ShortAll (t : Q) (l : Trail) : Prop := ∀ p ∈ l, Short t (cls p.1) (cls p.2)
theorem ShortAll.back {l r} (h : Row.Expand l r) (q : ShortAll t r) : ShortAll t l := by
  induction h with
  | refl => exact q
  | trans _ _ i j => exact i (j q)
  | pair e =>
    intro p h
    obtain rfl := List.mem_singleton.mp h
    have a := q _ List.mem_cons_self
    have b := q _ (List.mem_cons_of_mem _ List.mem_cons_self)
    simp only [head_eq e]
    exact .pair a b
  | append _ _ i j =>
    have r := List.forall_mem_append.mp q
    exact List.forall_mem_append.mpr ⟨i r.1,j r.2⟩
theorem ShortAll.restore {p v r} (h : Row.Expand [(p,v)] r) (q : ShortAll t r) :
    Short t (cls p) (cls v) := q.back h _ List.mem_cons_self
theorem Zed.skip (p : Zed f) (k) (r : Q)
    (j : (Lo (ap (ap (cls (G k)) r) ((ap f r))) t)) : Short t f r := by
  apply Short.only
  rintro x _ i h ⟨_,q⟩
  obtain ⟨_,_,u,v,w⟩ := inside h (((under ..).thenLe j).thenLe q)
  obtain ⟨_,l,m⟩ := w.rays (j.trans q)
  have d := (((p.lower i h.le).up u).up (down ..)).drop l
  rcases l.le.cmp (down ..) with b|b
  · obtain ⟨_,a,c⟩ := m.le.shared (b.trans v) d.lt
    exact g_disjoint k p a c
  obtain ⟨_,a,c⟩ := (b.trans m.le).shared v (i.thenLe u)
  exact g_disjoint k p a c
theorem shortUnder {l n} (h : Row.Under n l) (d : n ≤ 4) (t : Q) : ShortAll t l := by
  induction n using Nat.strongRecOn generalizing l with
  | ind _ ih =>
    intro a u
    obtain ⟨f,z⟩ := a
    have q := h.2 _ u
    change Row.level f z < _ at q
    have m : Row.Atom f z := h.1 _ u
    change Short t (cls f) (cls z)
    cases m with
    | fixed k => exact (Fixed.cls_iff.mpr k).short _ _
    | repeatable k => rw [Row.level_mark k] at q; omega
    | zach i j e =>
      subst f
      rw [Row.level_z] at q
      obtain ⟨k,a,b,e⟩ := Row.zStep i j
      obtain ⟨_,g,s⟩ := Row.zLower k a b z
      have r := ShortAll.restore g (ih _ q s (Nat.le_trans (Nat.le_of_lt q) d))
      rw [head_eq e]
      intro h
      exact Short.pair ((zed a b).skip k _ ((expand ..) ▸ h)) r h
theorem zed_short (i j) (z : Term) (t : Q) : Short t (cls (Z i j)) (cls z) := by
  obtain ⟨_,h,q⟩ := Row.closeQuiet (f := Z i j) (z := z) (.cut ⟨_,_,rfl⟩)
  exact ShortAll.restore h (shortUnder q (Nat.le_refl _) t)
theorem passShort {p} (k : Row.Pass p) (z t : Q) : Short t (cls p) z := by
  induction k with
  | one a => exact (Fixed.one (cls a)).short _ _
  | next e _ i => rw [head_eq e]; exact .pair i ((Fixed.one z).short _ _)
theorem returnShort (i : (Lo (ap (ap S b) r) (ap f r))) (j : (Lo (ap f r) w))
    (k : (Lo (ap (ap b r) w) t)) (u : Fat r) (v : Idle w) (h : Idle r ∨ Thin b) :
    Short t f r := by
  apply Short.only
  rintro x _ l m ⟨_,q⟩
  have p := i.cover m.le l
  obtain ⟨a₀,_,c,_,n⟩ := inside (m.thenLe j) (((under ..).thenLe k).thenLe q)
  obtain ⟨_,s,d⟩ := n.rays (k.trans q)
  have a := p.trans (c.trans (down a₀ _))
  rcases s.le.cmp a with e|e
  · have o := noShareUnary d.le e
    have y := (s.between (o.trans (down ..)) a).1
    exact adjacent u v h (k.trans q) ((y.mul w).trans n)
  exact (under _ _).not_ge (noShareUnary (e.trans d.le) (.refl _))
theorem returnOnce {p z x y} (e : Eval p ((sa (sa s x) y))) (i : Row.Pass x) (j : Row.Pass y)
    (k : RayPath z p) (h : Short t (cls p) (cls ((sa y z)))) :
    Short t (cls p) (cls z) := by
  have m := Row.Inner.pair e i j
  obtain ⟨_,g,s⟩ := Row.remainder ((i.path z).trans k) m
    (Row.Inner.rise ((j.path z).trans k) m)
  have q : Short t (cls ((sa x z))) (cls ((sa y z))) := by
    apply ShortAll.restore g
    intro a u
    rcases List.mem_cons.mp u with rfl|u
    · exact h
    exact shortUnder s (Nat.le_refl _) t _ u
  rw [head_eq e]
  exact Short.pair (passShort j _ _) q
theorem returnTwice {p z x y} (e : Eval p ((sa (sa s x) y))) (i : Row.Pass x) (j : Row.Pass y)
    (k : RayPath z p) : Short t (cls p) (cls z) := by
  intro o
  apply returnOnce e i j k _ o
  apply returnOnce e i j ((j.path z).trans k)
  let a := cls x
  let d := cls y
  let r := cls z
  let f := cls p
  let u := (ap d r)
  let v := (ap d u)
  let w := (ap r v)
  obtain ⟨b,h⟩ := passFull j
  have eq : f = (ap (ap S a) d) := head_eq e
  have l : Drop r f := Drop.ofPath k
  have m : Fat r := ((Fat.two a d).up (eq ▸ l.le))
  have s : Fat u := m.mul _
  have g : Fat v := s.mul _
  have c : Idle v ∨ Thin b := by
    by_cases q : Thin d
    · exact .inr ((q.down h.1.le).ofApp.2)
    exact .inl (idleProduct q s)
  have dr : Drop ((ap a r)) r := Drop.ofPath (i.path z)
  have du : Drop ((ap a u)) u := Drop.ofPath (i.path ((sa y z)))
  have head : (Lo (ap (ap S b) v) (ap f v)) := by
    rw [eq,expand]
    exact (h.2 v).le.trans (down ..)
  have step : (Lo (ap f u) (ap f r)) := by
    have y := (dr.trans l).mul u
    exact y.trans (by rw [eq,expand]; exact .refl _)
  have step' : (Lo (ap u v) (ap f u)) := by
    rw [eq,expand]
    exact du.mul _
  have top : (Lo (ap (ap b v) w) (ap u v)) := by
    have t := (h.2 r).mul v
    rw [expand] at t
    exact t
  exact returnShort head (l.mul v) (top.trans (step'.trans (step.trans o))) g
    (idleProduct m g) c
theorem short (f z t : Q) : Short t f z := by
  obtain ⟨a,rfl⟩ := rep f
  obtain ⟨b,rfl⟩ := rep z
  have h := Row.finite a b
  induction h with
  | leaf k => exact (Fixed.cls_iff.mpr k).short _ _
  | cut g =>
    cases g with
    | zach => exact zed_short _ _ _ _
    | back e i j k => exact returnTwice e i j k
  | fork e _ _ i j => rw [head_eq e]; exact .pair i j
theorem starts (x t : Q) : Starts t S x ∨ ¬(Lo x t) := by
  induction x using Q.ind with
  | b => exact .inl (.empty fun ⟨i,j,_⟩ => j.not_ge i)
  | a f z _ h =>
    rcases h with m|m
    · by_cases j : (Lo (ap f z) t)
      · exact .inl (m.join (short f z t j) (down ..))
      exact .inr j
    exact .inr fun p => m ((down ..).trans p)
def Crossing (y z : Q) : Class := fun v => (Lt z v) ∧ (Lt v y) ∧ Across y v
theorem crossing (y z : Q) : Bounded (Crossing y z) :=
  Bounded.mono ((starts y y).resolve_right (fun k => k (.refl _)))
    (fun ⟨_,q,p⟩ => ⟨least _,q,p⟩)
noncomputable def gap (x y : Q) := (crossing y x).size
theorem gapLt (h : (Lt x z)) (k : (Lt z y)) (i : (Lo y (ap f z))) : gap z y < gap x y :=
  (crossing _ _).sizeLt (crossing _ _) (fun ⟨j,l,a⟩ => ⟨h.trans j,l,a⟩)
    (x := z) ⟨h,k,_,i⟩ (fun ⟨j,_⟩ => j.ne rfl)
end Starling.WP
-- WP.History
namespace Starling.WP
variable {x y z f a b c d t u v w g r l p q : Q}
inductive Hist (f x : Q) : Q → Q → Prop where
  | start : Hist f x f x
  | step {g v a b : Q} : Hist f x g v → (Reach (ap (ap S a) b) g) →
      Hist f x ((ap a v)) ((ap b v))
def Edge (f x l w : Q) : Prop := ∃ g, Hist f x g w ∧ (Reach l g)
def Zone (f x t : Q) : Prop := (Lo x t) ∧ ∃ l w, Edge f x l w ∧ (Lo t (ap l w))
theorem Hist.edge (h : Hist f x g w) (r : (Reach l g)) : Edge f x l w :=
  ⟨_,h,r⟩
theorem Hist.le (h : Hist f x g w) : (Lo x w) := by
  induction h with
  | start => exact .refl _
  | step _ _ i => exact i.trans (down ..)
theorem Hist.initialAux (h : Hist f x g w) (e : x = w) : g = f := by
  cases h with
  | start => rfl
  | step m => exact ((m.le.thenLt (under _ _)).ne e).elim
theorem Hist.initial (h : Hist f x g x) : g = f := h.initialAux rfl
theorem Hist.last (h : Hist f x g w) (p : (Lt x w)) :
    ∃ r v a b, Hist f x r v ∧ (Reach (ap (ap S a) b) r) ∧ g = (ap a v) ∧ w = (ap b v) := by
  cases h with
  | start => exact (p.ne rfl).elim
  | step m n => exact ⟨_,_,_,_,m,n,rfl,rfl⟩
theorem Hist.above (h : Hist f x g w) (p : (Lt x w)) : (Lt x g) := by
  obtain ⟨_,_,_,_,d,_,rfl,_⟩ := h.last p
  exact d.le.thenLt (under ..)
theorem Edge.le (h : Edge f x l w) : (Lo x w) := by
  obtain ⟨_,i,_⟩ := h
  exact i.le
theorem Edge.initial (h : Edge f x l x) : (Reach l f) := by
  obtain ⟨_,i,j⟩ := h
  exact i.initial ▸ j
theorem Edge.above (h : Edge f x l w) (p : (Lt x w)) : (Lo l x) ∨ (Lt x l) := by
  obtain ⟨_,i,j⟩ := h
  exact j.le.side (i.above p).le
theorem Edge.reach (h : Edge f x l w) (r : (Reach p l)) : Edge f x p w := by
  obtain ⟨_,i,j⟩ := h
  exact i.edge (r.trans j)
theorem Edge.root (f x) : Edge f x f x := ⟨_,.start,.refl _⟩
theorem edgeSplits (f x) : Splits (Edge f x) := by
  constructor
  · intro a b z h
    exact h.reach (.right (.refl _))
  rintro a b z ⟨_,i,j⟩
  exact (i.step j).edge (.refl _)
theorem Hist.path (h : Hist f x g w) : Path (Edge f x) x w := by
  induction h with
  | start => exact .refl _
  | step h r i => exact i.append (.one (h.edge ((Reach.right (.refl _)).trans r)))
theorem Edge.path (h : Edge f x l w) : Path (Edge f x) x ((ap l w)) := by
  obtain ⟨_,i,j⟩ := h
  exact i.path.append (.one (i.edge j))
theorem Edge.zone (h : Edge f x l w) (p : (Lo x t)) (q : (Lo t (ap l w))) : Zone f x t :=
  ⟨p,_,_,h,q⟩
theorem Edge.top (h : Edge f x l w) : Zone f x ((ap l w)) :=
  h.zone (h.le.trans (down ..)) (.refl _)
theorem Edge.base (h : Edge f x l w) : Zone f x w := h.zone h.le (down ..)
theorem Hist.zone (h : Hist f x g w) : Zone f x w := (h.edge (.refl _)).base
theorem Zone.simple (p : (Lo x t)) (q : (Lo t (ap f x))) : Zone f x t :=
  (Edge.root _ _).zone p q
theorem Zone.le (h : Zone f x t) : (Lo x t) := h.1
theorem Zone.path (h : Zone f x t) : Path (Edge f x) x t := by
  obtain ⟨a,_,_,p,q⟩ := h
  exact (p.path.cut (edgeSplits ..) a q).1
theorem Zone.after (h : Zone f x t) (a : (Lo x v)) (b : (Lo v t)) : Path (Edge f x) v t :=
  (h.path.cut (edgeSplits ..) a b).2
theorem Edge.ordered (h : Edge f x l w) (m : Heavy x)
    (j : (Lo (ap (ap S a) b) (ap l w))) (k : (Lt x b)) : (Lo a b) := by
  obtain ⟨_,i,r⟩ := h
  induction i generalizing l with
  | start => exact m.ordered j k
  | @step p v c d h t ih =>
    rcases ((down _ _).trans j).side (down ..) with b'|b'
    · rcases b'.eq_or with e|e
      · subst b
        exact ((m.up h.le).unary ((j.terminal (.one _)).reach.trans r)).trans (down ..)
      exact ih (j.cover (down ..) e) ((Reach.right (.refl _)).trans t)
    exact (m.up (h.le.trans (down _ _))).ordered j b'
theorem Zone.ordered (h : Zone f x t) (m : Heavy x)
    (j : (Lo (ap (ap S a) b) t)) (k : (Lt x b)) : (Lo a b) := by
  obtain ⟨_,_,_,p,q⟩ := h
  exact p.ordered m (j.trans q) k
structure OrderedEnd (f x l w : Q) : Prop where
  cone : Cone w l
  zone : (Lo x l) → Zone f x l
structure Last (f x l w a b v : Q) : Prop where
  choice : Edge f x ((ap (ap S a) b)) v
  base : w = (ap b v)
  final : (Reach l (ap a v))
theorem Last.ordered (h : Last f x l w a b v) (k : (Lo a b)) : OrderedEnd f x l w := by
  obtain ⟨i,rfl,q⟩ := h
  exact ⟨.extend k q.le,fun p => (i.reach (.left k (.refl _))).zone p q.le⟩
theorem Last.lt (h : Last f x l w a b v) : (Lt v w) := h.base.symm ▸ under _ _
theorem Edge.last (h : Edge f x l w) (k : (Lt x w)) :
    ∃ a b v, Last f x l w a b v := by
  obtain ⟨_,m,r⟩ := h
  obtain ⟨_,_,_,_,q,t,rfl,e⟩ := m.last k
  exact ⟨_,_,_,q.edge t,e,r⟩
end Starling.WP
-- WP.Layer
namespace Starling.WP
variable {D B C A : Class} {x y z f a b c d t u v w g r l p q : Q} {P : Edges}
def Sub (D C : Class) := ∀ {x}, D x → C x
theorem Sub.refl (D : Class) : Sub D D := fun p => p
theorem Sub.trans (i : Sub D C) (j : Sub C B) : Sub D B := fun p => j (i p)
def Internal (D : Class) : Edges := fun f z =>
  ∃ P : Edges, Splits P ∧ (∀ {a b}, P a b → D a ∧ D ((ap a b))) ∧ P f z
theorem internalSplits (D) : Splits (Internal D) :=
  ⟨fun ⟨_,i,j,q⟩ => ⟨_,i,j,i.lower q⟩,fun ⟨_,i,j,q⟩ => ⟨_,i,j,i.upper q⟩⟩
theorem Internal.holds (i : Internal D f z) : D f ∧ D ((ap f z)) := by
  obtain ⟨_,_,p,q⟩ := i
  exact p q
theorem Internal.up (i : Internal D f z) (h : Sub D C) : Internal C f z := by
  obtain ⟨_,s,p,q⟩ := i
  exact ⟨_,s,fun v => ⟨h (p v).1,h (p v).2⟩,q⟩
theorem Path.finish (h : Path P x t) (p : D x) (q : ∀ {a b}, P a b → D ((ap a b))) :
    D t := by
  obtain ⟨_,i⟩ := h
  induction i with
  | nil => exact p
  | cons k _ _ _ j => exact j (q k)
structure Closed (D : Class) : Prop where
  root : D S
  down : ∀ {x y}, D y → (Lo x y) → D x
  left : ∀ {a b}, D ((ap (ap S a) b)) → D a
  paths : ∀ {t}, D t → Path (Internal D) S t
theorem Closed.visible (h : Closed D) (p : D y) (i : (Reach x y)) : D x := h.down p i.le
theorem Closed.unary (h : Closed D) (p : D y) (i : (Lo (ap S x) y)) : D x :=
  h.down p ((WP.down _ _).trans i)
theorem Closed.segment (h : Closed D) (k : D t) (i : (Lo x t)) : Path (Internal D) x t :=
  ((h.paths k).cut (internalSplits _) (least _) i).2
def Special (x f : Q) : Prop := Lambda x f ∧ Quiet f ∧ Cold f
def Rule (D : Class) (f x : Q) : Prop :=
  ∀ {c}, (Reach (ap S c) f) → (Lo c x) ∨ D c ∨ Special x c
def Admit (D : Class) (f x : Q) : Prop := D f ∨ Lambda x f ∧ Rule D f x
theorem Rule.reach (i : Rule D f x) (j : (Reach p f)) : Rule D p x :=
  fun k => i (k.trans j)
theorem Closed.rule (d : Closed D) (k : D f) (x : Q) : Rule D f x :=
  fun i => .inr (.inl (d.unary k i.le))
theorem Admit.below (D : Class) (h : (Lo f x)) : Admit D f x :=
  .inr ⟨.inl h,fun i => .inl ((down ..).trans (i.le.trans h))⟩
inductive Grow (D B : Class) : Class where
  | prev {t : Q} : D t → Grow D B t
  | light {f z : Q} : Grow D B z → Light z → D f → (Fixed f ∨ B f) → Grow D B ((ap f z))
  | zone {f x t : Q} : Grow D B x → Grow D B f → Heavy x → Admit D f x → Zone f x t →
      Grow D B t
theorem growSub (D B : Class) : Sub D (Grow D B) := fun h => .prev h
structure Origin (D B : Class) (f x : Q) : Prop where
  base : Grow D B x
  coeff : Grow D B f
  heavy : Heavy x
  allowed : Admit D f x
theorem Origin.zone (o : Origin D B f x) (i : Zone f x t) : Grow D B t :=
  .zone o.base o.coeff o.heavy o.allowed i
theorem Origin.top (o : Origin D B f x) : Grow D B ((ap f x)) :=
  o.zone (Edge.root _ _).top
theorem Origin.small (B : Class) (k : D f) (p : Grow D B x) (q : Heavy x) :
    Origin D B f x := ⟨p,.prev k,q,.inl k⟩
structure Extra (D B : Class) : Prop where
  small : Sub B D
  heads : ∀ {f}, B f → Dead f ∨ ∃ a b, f = (ap (ap S a) b) ∧ B b
  upper : ∀ {a b z}, B ((ap (ap S a) b)) → Light z → Grow D B z → Origin D B ((ap a z)) ((ap b z))
theorem Extra.lower (h : Extra D B) (k : B ((ap (ap S a) b))) : B b := by
  obtain d|⟨_,_,e,w⟩ := h.heads k
  · exact (d (.two _ _)).elim
  exact (binary_inj e).2.symm ▸ w
theorem Extra.noOne (h : Extra D B) (k : B ((ap S a))) : False := by
  obtain d|⟨_,_,e,_⟩ := h.heads k
  · exact d (.one _)
  exact unary_ne_two _ _ _ e
inductive Generated (D B : Class) : Edges where
  | prev {f z : Q} : Internal D f z → Generated D B f z
  | light {f z : Q} : Grow D B z → Light z → D f → (Fixed f ∨ B f) → Generated D B f z
  | edge {f x l w : Q} : Origin D B f x → Edge f x l w → Generated D B l w
theorem Generated.top (h : Generated D B l w) : Grow D B ((ap l w)) := by
  cases h with
  | prev q => exact .prev q.holds.2
  | light i j k m => exact .light i j k m
  | edge o h => exact o.zone h.top
theorem Extra.splits (h : Extra D B) : Splits (Generated D B) := by
  constructor
  · intro a b z q
    cases q with
    | prev i => exact .prev ((internalSplits _).lower i)
    | light i j _ k =>
      have m := h.lower (k.resolve_left (fun f => f _ _ rfl))
      exact .light i j (h.small m) (.inr m)
    | edge o e => exact .edge o ((edgeSplits ..).lower e)
  intro a b z q
  cases q with
  | prev i => exact .prev ((internalSplits _).upper i)
  | light i j _ k =>
    have u := h.upper (k.resolve_left (fun f => f _ _ rfl)) j i
    exact .edge u (.root _ _)
  | edge o e => exact .edge o ((edgeSplits ..).upper e)
theorem Closed.generate (d : Closed D) (k : Grow D B t) : Path (Generated D B) S t := by
  induction k with
  | prev i => exact (d.paths i).mono (fun j => .prev j)
  | light v l f b i => exact i.append (.one (.light v l f b))
  | zone x f h a z i _ =>
    exact i.append (z.path.mono (fun q => .edge ⟨x,f,h,a⟩ q))
theorem Extra.down (h : Extra D B) (d : Closed D) (k : Grow D B t) (p : (Lo x t)) :
    Grow D B x :=
  ((d.generate k).cut h.splits (least _) p).1.finish (.prev d.root)
    (fun q => q.top)
end Starling.WP
-- WP.Control
namespace Starling.WP
variable {D B C A : Class} {x y z f a b c d t u v w g r l p q : Q}
def Invariant (D B : Class) (t : Q) : Prop :=
  ∀ {a b}, (Lo (ap (ap S a) b) t) → ¬(Lo a b) → D a ∨ (Grow D B a ∧ Special b a)
theorem Invariant.down (h : Invariant D B t) (p : (Lo x t)) : Invariant D B x :=
  fun i j => h (i.trans p) j
theorem Closed.invariant (d : Closed D) (p : D t) (B : Class) : Invariant D B t :=
  fun h _ => .inl (d.left (d.down p h))
theorem Invariant.child (h : Invariant D B t) (p : (Lo (ap (ap S a) b) t))
    (k : ¬ (Lo a b)) : Grow D B a :=
  (h p k).elim (fun i => .prev i) And.left
theorem Origin.rule (o : Origin D B f x) (d : Closed D) : Rule D f x :=
  o.allowed.elim (fun p => d.rule p _) (fun v => v.2)
theorem heavyEntry (d : Closed D) (h : Extra D B) (k : Grow D B f) (r : Rule D f x)
    (i : (Lo (ap (ap S a) x) (ap f x))) (j : ¬ (Lo a x)) :
    D a ∨ (Grow D B a ∧ Special x a) := by
  have p := (i.terminal (.one _)).reach
  rcases (r p).resolve_left j with q|q
  · exact .inl q
  exact .inr ⟨h.down d k ((WP.down ..).trans p.le),q⟩
theorem heavyNew (d : Closed D) (h : Extra D B) (m : Heavy x) (k : Grow D B f)
    (r : Rule D f x) (i : (Lo (ap (ap S a) b) (ap f x))) (j : ¬ (Lo a b)) (p : (Lo x b)) :
    D a ∨ (Grow D B a ∧ Special b a) := by
  cases p.antisymm (m.unordered i j)
  exact heavyEntry d h k r i j
theorem Invariant.extend (w : Invariant D B x) (d : Closed D) (h : Extra D B)
    (m : Heavy x) (k : Grow D B f) (r : Rule D f x) : Invariant D B ((ap f x)) := by
  intro a b i j
  rcases (WP.down ..).side ((WP.down _ _).trans i) with p|p
  · exact heavyNew d h m k r i j p
  exact w (i.cover (WP.down ..) p) j
theorem Extra.newAbove (h : Extra D B) (d : Closed D) (q : B f) (m : Light z)
    (k : Grow D B z) (i : (Lo (ap (ap S a) b) (ap f z))) (j : ¬ (Lo a b))
    (p : (Lt z b)) : D a ∨ (Grow D B a ∧ Special b a) := by
  obtain ⟨_,u,v⟩ := p.first ((WP.down _ _).trans i)
  induction u with
  | refl => exact ((under ..).not_ge (i.trans v)).elim
  | step _ ih =>
    rw [expand] at i
    rcases i.side (WP.down ..) with e|e
    · exact ih (h.lower q) e v
    have o := h.upper q m k
    exact heavyNew d h o.heavy o.coeff (o.rule d) i j ((Fixed.one _).adj e)
theorem Extra.drop (h : Extra D B) (p : B x) (i : Drop x y) : B y := by
  induction i with
  | refl => exact p
  | step _ k => exact k (h.lower p)
theorem Invariant.light (w : Invariant D B z) (d : Closed D) (h : Extra D B)
    (k : Grow D B z) (m : Light z) (p : D f) (r : Fixed f ∨ B f) :
    Invariant D B ((ap f z)) := by
  intro a b i j
  rcases (WP.down ..).side ((WP.down _ _).trans i) with u|u
  · rcases u.eq_or with e|e
    · subst b
      exact heavyEntry d h (.prev p) (d.rule p _) i j
    rcases r with l|l
    · exact (e.not_ge (l.adj ((under ..).thenLe i))).elim
    exact h.newAbove d l m k i j e
  exact w (i.cover (WP.down ..) u) j
def Partners (D : Class) (f x : Q) : Prop :=
  ∀ {a b}, (Reach (ap (ap S a) b) f) → ¬ (Lo a b) → (D a ∧ D b) ∨ Lambda x b
structure Control (D B : Class) (f x : Q) : Prop where
  coeff : Grow D B f
  base : Grow D B x
  heavy : Heavy x
  rule : Rule D f x
  partners : Partners D f x
  cf : Invariant D B f
  bx : Invariant D B x
theorem Origin.control (o : Origin D B f x) (d : Closed D)
    (p : Invariant D B f) (q : Invariant D B x) : Control D B f x := by
  refine ⟨o.coeff,o.base,o.heavy,o.rule d,?_,p,q⟩
  intro a b i _
  rcases o.allowed with r|⟨r,_⟩
  · have c := d.down r i.le
    exact .inl ⟨d.left c,d.down c (WP.down ..)⟩
  exact .inr (r.down ((WP.down ..).trans i.le))
theorem Control.reach (c : Control D B f x) (d : Closed D) (h : Extra D B)
    (i : (Reach l f)) : Control D B l x :=
  ⟨h.down d c.coeff i.le,c.base,c.heavy,Rule.reach c.rule i,
   fun j => c.partners (j.trans i),Invariant.down c.cf i.le,c.bx⟩
theorem Control.top (c : Control D B f x) (d : Closed D) (h : Extra D B) :
    Invariant D B ((ap f x)) :=
  Invariant.extend c.bx d h c.heavy c.coeff c.rule
theorem Control.unordered (c : Control D B f x)
    (i : (Reach (ap (ap S a) b) f)) (j : ¬ (Lo a b)) :
    D a ∨ (Grow D B a ∧ Special b a ∧ Lambda x b) := by
  rcases c.partners i j with p|p
  · exact .inl p.1
  rcases c.cf i.le j with q|q
  · exact .inl q
  exact .inr ⟨q.1,q.2,p⟩
theorem Control.leftOrigin (c : Control D B f x) (i : (Reach (ap (ap S a) b) f))
    (j : ¬(Lo a b)) : Origin D B a x := by
  rcases c.unordered i j with q|⟨q,⟨m,n,_⟩,p⟩
  · exact .small _ q c.base c.heavy
  exact ⟨c.base,q,c.heavy,.inr ⟨p.trans m,fun r => (n.one r).elim⟩⟩
theorem Control.upper (c : Control D B f z) (d : Closed D) (h : Extra D B)
    (k : (Reach (ap (ap S a) b) f))
    (put : ∀ {p}, (Reach p f) → Grow D B ((ap p z))) : Control D B ((ap a z)) ((ap b z)) := by
  have r : (Reach b f) := (Reach.right (.refl _)).trans k
  have q : Grow D B ((ap a z)) ∧ Invariant D B ((ap a z)) := by
    by_cases v : (Lo a b)
    · have l := (Reach.left v (.refl _)).trans k
      exact ⟨put l,(c.reach d h l).top d h⟩
    have o := c.leftOrigin k v
    exact ⟨o.top,Invariant.extend c.bx d h c.heavy o.coeff (o.rule d)⟩
  refine ⟨q.1,put r,c.heavy.add _,?_,?_,q.2,(c.reach d h r).top d h⟩
  · intro _ i
    exact .inl ((c.heavy.unary i).trans (WP.down ..))
  intro _ _ i j
  exact .inr (.inl ((c.heavy.unordered i.le j).trans (WP.down ..)))
theorem Origin.induct (o : Origin D B f x) (d : Closed D) (h : Extra D B)
    (p : Invariant D B f) (q : Invariant D B x) (i : Hist f x g w) :
    Control D B g w := by
  induction i with
  | start => exact o.control d p q
  | step r v ih => exact ih.upper d h v (fun a => o.zone (r.edge a).top)
theorem Origin.edgeInv (o : Origin D B f x) (d : Closed D) (h : Extra D B)
    (p : Invariant D B f) (q : Invariant D B x) (i : Edge f x l w) :
    Control D B l w := by
  obtain ⟨_,u,v⟩ := i
  exact (o.induct d h p q u).reach d h v
theorem Extra.invariant (h : Extra D B) (d : Closed D) (k : Grow D B t) :
    Invariant D B t := by
  induction k with
  | prev p => exact d.invariant p _
  | light v l f b i => exact i.light d h v l f b
  | @zone f x t i j m a z p q =>
    have o : Origin D B f x := ⟨i,j,m,a⟩
    obtain ⟨_,_,_,r,w⟩ := z
    intro _ _ u
    exact (o.edgeInv d h q p r).top d h (u.trans w)
theorem Origin.edge (o : Origin D B f x) (d : Closed D) (h : Extra D B)
    (i : Edge f x l w) : Control D B l w :=
  o.edgeInv d h (h.invariant d o.coeff) (h.invariant d o.base) i
theorem Extra.coeff (h : Extra D B) (d : Closed D) (i : Generated D B l w) :
    Grow D B l := by
  cases i with
  | prev p => exact .prev p.holds.1
  | light _ _ k => exact .prev k
  | edge o k => exact (o.edge d h k).coeff
theorem Extra.closed (h : Extra D B) (d : Closed D) : Closed (Grow D B) := by
  refine ⟨.prev d.root,fun p i => h.down d p i,?_,?_⟩
  · intro a b p
    by_cases i : (Lo a b)
    · exact h.down d p (i.trans (WP.down ..))
    exact Invariant.child (h.invariant d p) (.refl _) i
  intro t p
  apply (d.generate p).mono
  intro a b k
  exact ⟨_,h.splits,fun q => ⟨h.coeff d q,q.top⟩,k⟩
theorem Generated.locate (i : Generated D B l w) (n : ¬ D l) :
    ∃ f x, Origin D B f x ∧ Edge f x l w := by
  cases i with
  | prev p => exact (n p.holds.1).elim
  | light _ _ k => exact (n k).elim
  | edge o k => exact ⟨_,_,o,k⟩
end Starling.WP
-- WP.Rank
namespace Starling.WP
variable {D B C A : Class} {x y z f a b c d t u v w g r l p q : Q}
def Start : Class := fun x => x = S
def NoneAt : Class := fun _ => False
def Union (F : Nat → Class) : Class := fun x => ∃ n, F n x
def Increasing (F : Nat → Class) : Prop := ∀ {i j}, i ≤ j → Sub (F i) (F j)
theorem noExtra (D) : Extra D NoneAt :=
  ⟨fun k => k.elim,fun k => k.elim,fun k => k.elim⟩
theorem startClosed : Closed Start where
  root := rfl
  down := by intro x y e p; change y = S at e; subst y; exact p.antisymm (least _)
  left := fun p => (app_ne_s _ _ p).elim
  paths := by intro t p; change t = S at p; subst t; exact .refl _
variable {F : Nat → Class}
theorem unionSub (F : Nat → Class) (n) : Sub (F n) (Union F) := fun p => ⟨n,p⟩
theorem unionClosed (p : ∀ i, Closed (F i)) : Closed (Union F) where
  root := ⟨0,(p 0).root⟩
  down := fun ⟨i,u⟩ h => ⟨i,(p i).down u h⟩
  left := fun ⟨i,u⟩ => ⟨i,(p i).left u⟩
  paths := fun ⟨i,u⟩ => ((p i).paths u).mono fun k => k.up (unionSub _ _)
inductive Stage : Class → Prop where
  | start : Stage Start
  | grow {D B : Class} : Stage D → Extra D B → Stage (Grow D B)
  | union {F : Nat → Class} : (∀ n, Stage (F n)) → Increasing F → Stage (Union F)
theorem Stage.closed (s : Stage D) : Closed D := by
  induction s with
  | start => exact startClosed
  | grow _ a i => exact a.closed i
  | union _ _ i => exact unionClosed i
inductive Move : Q → Q → Prop where
  | unary {a f : Q} : (Reach (ap S a) f) → Move a f
  | first {a b f : Q} : (Reach (ap (ap S a) b) f) → ¬(Lo a b) → Move a f
abbrev Falls := Relation.TransGen Move
theorem Reach.fall (p : (Reach (ap S c) f)) : Falls c f := .single (.unary p)
theorem Reach.fallLeft (p : (Reach (ap (ap S a) b) f)) (q : ¬(Lo a b)) : Falls a f :=
  .single (.first p q)
theorem Closed.move (h : Closed D) (p : D f) (k : Move a f) : D a := by
  cases k with
  | unary q => exact h.unary p q.le
  | first q => exact h.left (h.visible p q)
theorem Closed.fall (h : Closed D) (p : D f) (k : Falls a f) : D a := by
  induction k with
  | single i => exact h.move p i
  | tail _ j ih => exact ih (h.move p j)
theorem Quiet.acc (k : Quiet f) : Acc Move f := by
  constructor
  intro a i
  cases i with
  | unary q => exact (k.one q).elim
  | first q u => exact (u (k.two q)).elim
theorem quietS : Quiet S := by
  constructor
  · intro _ h
    exact app_ne_s _ _ (h.fixed .s)
  intro _ _ h
  exact (app_ne_s _ _ (h.fixed .s)).elim
theorem growAcc (h : Extra D B) (d : Closed D) (s : ∀ {f}, D f → Acc Move f)
    (p : Grow D B f) : Acc Move f := by
  suffices ∀ n, ∀ {x}, unary x = n → Grow D B x → Acc Move x from this _ rfl p
  intro n
  induction n using Nat.strongRecOn with
  | ind _ ih =>
    intro x e k
    constructor
    intro a i
    cases i with
    | unary q =>
      exact ih _ (e ▸ q.le.unaryLt) rfl ((h.closed d).unary k q.le)
    | first q u =>
      rcases h.invariant d k q.le u with b|⟨_,_,b,_⟩
      · exact s b
      exact b.acc
theorem Stage.acc (s : Stage D) (p : D f) : Acc Move f := by
  induction s generalizing f with
  | start => change f = S at p; subst f; exact quietS.acc
  | grow d h i => exact growAcc h d.closed (fun k => i k) p
  | union _ _ i => obtain ⟨n,q⟩ := p; exact i n q
theorem Stage.falls (s : Stage D) (p : D f) : Acc Falls f := (s.acc p).transGen
end Starling.WP
-- WP.Barrier
namespace Starling.WP
variable {x y z f a b c d t u v w g r l p q s : Q}
inductive Orbit (s u : Q) : Q → Q → Prop where
  | start : Orbit s u s u
  | next {b v : Q} : Orbit s u b v → Orbit s u v ((ap b v))
theorem Orbit.le (o : Orbit s u b v) : (Lo u v) := by
  induction o with
  | start => exact .refl _
  | next _ i => exact i.trans (down ..)
theorem Orbit.rise (o : Orbit s u b v) (h : (Lt s u)) : (Lt b v) := by
  cases o with
  | start => exact h
  | next => exact under ..
theorem crossNext (a : (Lo b z)) (p : (Lt z v)) (q : (Lt v (ap f z))) :
    ∃ g, (Lt b g) ∧ (Lo (ap g v) (ap f z)) := by
  obtain ⟨_,_,i,_,j⟩ := inside p q
  exact ⟨_,(a.trans i).thenLt (under ..),j⟩
theorem Orbit.cross (o : Orbit s u b v) (h : (Lo s z)) (p : (Lt z v)) (q : (Lt v (ap f z))) :
    ∃ g, (Lt b g) ∧ (Lo (ap g v) (ap f z)) := by
  induction o with
  | start => exact crossNext h p q
  | next _ i =>
    rcases (down ..).side p.le with k|k
    · exact crossNext k p q
    obtain ⟨_,r,m⟩ := i k ((under ..).trans q)
    obtain ⟨_,e⟩ := q.le.later m r
    exact ⟨_,under ..,e.trans m⟩
theorem Orbit.barrier (o : Orbit s u b v) (h : (Lo s z)) (p : (Lt z v))
    (q : (Lt v (ap f z))) (k : (Lo (ap f z) (ap b v))) : False := by
  obtain ⟨_,r,m⟩ := o.cross h p q
  obtain ⟨_,e⟩ := (Lo.refl _).later (m.trans k) r
  exact (under _ _).not_ge ((e.trans m).trans k)
theorem Hist.front (h : Hist f x g w) (i : (Lt x w)) :
    ∃ a b, (Reach (ap (ap S a) b) f) ∧ Hist ((ap a x)) ((ap b x)) g w := by
  induction h with
  | start => exact (i.ne rfl).elim
  | step h k ih =>
    rcases h.le.eq_or with e|e
    · subst_vars
      cases h.initial
      exact ⟨_,_,k,.start⟩
    obtain ⟨_,_,p,r⟩ := ih e
    exact ⟨_,_,p,r.step k⟩
theorem Hist.cut (h : Hist f x g w) (i : (Lo x v)) (j : (Lo v w))
    (stop : ∀ {d z}, (Lo x z) → (Lt z v) → (Lt v (ap d z)) → (Lo (ap d z) w) → False) :
    ∃ p, Hist f x p v ∧ Hist p v g w := by
  induction h with
  | start =>
    cases i.antisymm j
    exact ⟨_,.start,.start⟩
  | step h k ih =>
    rcases j.eq_or with rfl|e
    · exact ⟨_,h.step k,.start⟩
    rcases j.side (down ..) with m|m
    · obtain ⟨_,p,q⟩ := ih m (fun a b c d => stop a b c (d.trans (down ..)))
      exact ⟨_,p,q.step k⟩
    exact (stop h.le m e (.refl _)).elim
theorem Hist.trapped (h : Hist f x g w) (p : (Lo (ap f x) t)) (q : (Lo w t)) :
    (Lo (ap g w) t) := by
  induction h with
  | start => exact p
  | @step u v a b _ i ih =>
    have j := ih ((down ..).trans q)
    have k := ((down _ _).trans i.le).through q j
    have d := (k.between (down ..) i.le).1.mul v
    rw [expand] at d
    exact d.trans j
theorem Hist.noInsert (h : Hist f v g ((ap b v))) (m : (Lo b f)) :
    ∃ a, (Reach (ap (ap S a) b) f) ∧ g = (ap a v) := by
  obtain ⟨a,d,i,j⟩ := h.front (under ..)
  have k := j.le
  rcases ((down _ _).trans i.le).side m with q|q
  · rcases q.eq_or with e|e
    · subst d
      exact ⟨_,i,j.initial⟩
    have n := i.le.cover m e
    have r := ((e.le.through k (.refl _)).between (down ..) n).1.mul v
    rw [expand] at r
    exact ((under ..).not_ge (j.trapped r (.refl _))).elim
  exact (q.ne (q.le.reflect k)).elim
theorem Orbit.force (o : Orbit s u b v) (i : (Lo s x)) (j : (Lt x v))
    (h : Hist f x g ((ap b v))) :
    ∃ p a, Hist f x p v ∧ (Reach (ap (ap S a) b) p) ∧ g = (ap a v) := by
  induction o generalizing g with
  | start =>
    obtain ⟨_,k,l⟩ := h.cut j.le (down ..)
      (fun a => (Orbit.start (s := s) (u := u)).barrier (i.trans a))
    obtain ⟨_,p,q⟩ := l.noInsert (i.trans (k.above j).le)
    exact ⟨_,_,k,p,q⟩
  | @next b v o ih =>
    obtain ⟨r,k,l⟩ := h.cut j.le (down ..) (fun a => o.next.barrier (i.trans a))
    have m : (Lo v r) := by
      rcases (down ..).side j.le with t|t
      · exact t.trans (k.above j).le
      obtain ⟨_,_,_,_,rfl⟩ := ih t k
      exact down ..
    obtain ⟨_,p,q⟩ := l.noInsert m
    exact ⟨_,_,k,p,q⟩
theorem Orbit.last (o : Orbit s u b v) (i : (Lo s x)) (j : (Lt x v))
    (h : Edge f x l ((ap b v))) : ∃ a, Last f x l ((ap b v)) a b v := by
  obtain ⟨_,g,r⟩ := h
  obtain ⟨_,_,k,m,rfl⟩ := o.force i j g
  exact ⟨_,k.edge m,rfl,r⟩
end Starling.WP
-- WP.Backtrack
namespace Starling.WP
variable {x y z f a b c d t u v w g r l p q s : Q} {D B : Class}
inductive Lower (f : Q) : Q → Prop where
  | unary {a : Q} : (Reach (ap S a) f) → Lower f a
  | first {a b : Q} : (Reach (ap (ap S a) b) f) → ¬(Lo a b) → Lower f a
  | next {a c : Q} : Lower f a → (Reach (ap S c) a) → Lower f c
theorem Lower.fall (h : Lower f a) : Falls a f := by
  induction h with
  | unary p => exact p.fall
  | first p k => exact p.fallLeft k
  | next _ p i => exact p.fall.trans i
theorem Lower.near (h : Lower f a) (d : Closed D) (e : Extra D B)
    (k : Grow D B f) (p : Lambda x f) : D a ∨ (Grow D B a ∧ Lambda x a) := by
  induction h with
  | unary r =>
    have i := (down _ _).trans r.le
    exact .inr ⟨e.down d k i,p.down i⟩
  | first r m =>
    rcases e.invariant d k r.le m with h|⟨h,n,_⟩
    · exact .inl h
    exact .inr ⟨h,(p.down ((down ..).trans r.le)).trans n⟩
  | next _ q i =>
    rcases i with t|⟨t,n⟩
    · exact .inl (d.unary t q.le)
    exact .inr ⟨(e.closed d).unary t q.le,n.down ((down ..).trans q.le)⟩
theorem Hist.lowerAt (h : Hist f x g v) (i : (Lt x v)) (q : (Lo (ap (ap S a) x) g)) :
    Lower f a := by
  obtain ⟨p,w,c,d,m,k,rfl,rfl⟩ := h.last i
  rcases m.le.eq_or with e|e
  · subst w
    cases m.initial
    have r := (q.terminal (.one _)).reach
    by_cases j : (Lo c d)
    · exact .unary (r.trans ((Reach.left j (.refl _)).trans k))
    exact .next (.first k j) r
  obtain ⟨_,_,l,r⟩ := m.front e
  have t := (q.cover (down ..) e).cover r.le (under ..)
  exact .unary ((t.terminal (.one _)).reach.trans ((Reach.right (.refl _)).trans l))
theorem Orbit.agree (o : Orbit s u b v) (i : (Lt s x)) (j : (Lt x u))
    (h : Hist f x p ((ap b v))) (k : Hist g x q ((ap b v))) : p = q := by
  induction o generalizing p q with
  | start =>
    obtain ⟨_,_,a,c,rfl⟩ := Orbit.start.force i.le j h
    obtain ⟨_,_,d,r,rfl⟩ := Orbit.start.force i.le j k
    cases (c.le.cover (a.above j).le i).unique (r.le.cover (d.above j).le i)
    rfl
  | next o ih =>
    have n := j.thenLe o.next.le
    obtain ⟨_,_,a,c,rfl⟩ := o.next.force i.le n h
    obtain ⟨_,_,d,r,rfl⟩ := o.next.force i.le n k
    cases ih a d
    cases c.le.unique r.le
    rfl
theorem Orbit.chain (o : Orbit s u b v) (i : (Lt s x)) (j : (Lt x u))
    (h : Edge f x p ((ap b v))) (k : Edge g x q ((ap b v))) (e : E p q) : p = q := by
  obtain ⟨_,t,c⟩ := h
  obtain ⟨_,z,r⟩ := k
  cases o.agree i j t z
  exact e.chain c.le r.le
theorem Orbit.lower (o : Orbit x u b v) (j : (Lt x u)) (h : Hist f x g ((ap b v))) :
    ∃ a, Lower f a ∧ Edge f x ((ap (ap S a) b)) v ∧ g = (ap a v) := by
  induction o generalizing g with
  | start =>
    obtain ⟨_,_,p,r,m⟩ := Orbit.start.force (.refl _) j h
    exact ⟨_,p.lowerAt j r.le,p.edge r,m⟩
  | next o ih =>
    obtain ⟨_,_,p,r,m⟩ := o.next.force (.refl _) (j.thenLe o.next.le) h
    obtain ⟨_,i,_,rfl⟩ := ih p
    exact ⟨_,.next i (r.le.terminal (.one _)).reach,p.edge r,m⟩
theorem Orbit.lowerEdge (o : Orbit x u b v) (j : (Lt x u)) (h : Edge f x l ((ap b v))) :
    ∃ a, Lower f a ∧ Last f x l ((ap b v)) a b v := by
  obtain ⟨_,p,r⟩ := h
  obtain ⟨_,i,k,rfl⟩ := o.lower j p
  exact ⟨_,i,k,rfl,r⟩
structure Repeat (x b v s u : Q) : Prop where
  orbit : Orbit s u b v
  low : (Lo s x)
  high : (Lt x u)
  witness : (Lt s x) → ∃ a, (Lo (ap (ap S a) s) x) ∧ ¬(Lo a s)
theorem Repeat.rise (p : Repeat x b v s u) : (Lt b v) := p.orbit.rise (p.low.thenLt p.high)
theorem Repeat.lt (p : Repeat x b v s u) : (Lt x v) := p.high.thenLe p.orbit.le
theorem Repeat.next (p : Repeat x b v s u) : Repeat x v ((ap b v)) s u :=
  ⟨p.orbit.next,p.low,p.high,p.witness⟩
theorem Hist.back (h : Hist f x g v) (k : Heavy x) (j : (Lt x v))
    (p : (Reach (ap (ap S a) b) g)) (q : ¬ (Lo a b)) : ∃ s u, Repeat x b v s u := by
  induction h generalizing a b with
  | start => exact (j.ne rfl).elim
  | @step r t c d h m ih =>
    have l := (k.up h.le).unordered p.le q
    rcases l.side h.le with i|i
    · refine ⟨_,_,.start,i,j,fun lt => ⟨_,?_,q⟩⟩
      exact p.le.cover (h.le.trans (down ..)) lt
    rcases l.eq_or with e|e
    · subst b
      have n : ¬(Lo c d) := by
        intro u
        obtain ⟨_,_,_,_,z,_,rfl,rfl⟩ := h.last i
        have v := (p.le.terminal (.one _)).reach.trans ((Reach.left u (.refl _)).trans m)
        exact q (((k.up z.le).unary v).trans (down ..))
      obtain ⟨_,_,w⟩ := ih i m n
      exact ⟨_,_,w.next⟩
    exact (q (h.zone.ordered k (p.le.cover (down ..) e) i)).elim
theorem Last.back (h : Last f x l w a b v) (k : Heavy x)
    (j : (Lt x v)) (q : ¬ (Lo a b)) : ∃ s u, Repeat x b v s u := by
  obtain ⟨_,m,p⟩ := h.choice
  exact m.back k j p q
end Starling.WP
-- WP.Descent
namespace Starling.WP
variable {x y z f a b c d t u v w g r l p q s : Q} {D B : Class}
theorem Last.rebase (h : Last f x l w a b v) (k : ¬ (Lo a b) ∨ (Lo b v))
    (d : Closed D) (e : Extra D B) (o : Origin D B f x) : Origin D B a v := by
  have m := o.edge d e h.choice
  by_cases i : (Lo a b)
  · have j := i.trans (k.resolve_left (fun n => n i))
    exact ⟨m.base,e.down d m.base j,m.heavy,.below _ j⟩
  exact m.leftOrigin (.refl _) i
structure Shift (f x a v l : Q) : Prop where
  le : (Lo x v)
  zone : Zone a v l
  coeff : a = f ∨ Lower f a
  origin : ∀ {D B : Class}, Closed D → Extra D B → Origin D B f x → Origin D B a v
theorem Shift.stay (h : Zone f x l) : Shift f x f x l :=
  ⟨.refl _,h,.inl rfl,fun _ _ o => o⟩
theorem Shift.keep (h : Shift f x a v l) (d : Closed D) (p : D f) : D a :=
  h.coeff.elim (fun i => i.symm ▸ p) (fun k => d.fall p k.fall)
theorem Shift.near (h : Shift f x a v l) (d : Closed D) (e : Extra D B)
    (k : Grow D B f) (p : Lambda x f) : D a ∨ (Grow D B a ∧ Lambda v a) := by
  rcases h.coeff with rfl|u
  · exact .inr ⟨k,p.up h.le⟩
  rcases u.near d e k p with i|⟨i,j⟩
  · exact .inl i
  exact .inr ⟨i,j.up h.le⟩
theorem Last.shift (h : Last f x l w a b v) (k : ¬(Lo a b) ∨ (Lo b v))
    (j : Lower f a) (p : (Lo v l)) : Shift f x a v l :=
  ⟨h.choice.le,.simple p h.final.le,.inr j,fun d e o => h.rebase k d e o⟩
def Descend (f g x l r : Q) : Prop :=
  ∃ a b v, Shift f x a v l ∧ Shift g x b v r ∧ (Falls a f ∨ Falls b g)
theorem Descend.flip (h : Descend f g x l r) : Descend g f x r l := by
  obtain ⟨_,_,_,p,q,k⟩ := h
  exact ⟨_,_,_,q,p,k.symm⟩
theorem Repeat.descend (h : Repeat x b v s u) (j : Edge f x l ((ap b v)))
    (k : Edge g x r ((ap b v))) (e : E l r) (n : l ≠ r) : Descend f g x l r := by
  rcases h.low.eq_or with eq|lt
  · subst s
    obtain ⟨_,i,m⟩ := h.orbit.lowerEdge h.high j
    obtain ⟨_,p,q⟩ := h.orbit.lowerEdge h.high k
    obtain ⟨y,z⟩ := e.above n m.final.le q.final.le (down ..) (down ..)
    exact ⟨_,_,_,m.shift (.inr h.rise.le) i y.le,q.shift (.inr h.rise.le) p z.le,
      .inl i.fall⟩
  exact (n (h.orbit.chain lt h.high j k e)).elim
theorem E.edgeAbove (e : E l r) (n : l ≠ r) (h : Edge f x l w) (k : Edge g x r w)
    (p : (Lt x w)) : (Lt x l) ∧ (Lt x r) := by
  obtain ⟨_,i,j⟩ := h
  obtain ⟨_,m,u⟩ := k
  exact e.above n j.le u.le (i.above p).le (m.above p).le
theorem shiftOrRepeat (m : Heavy x) (h : Edge f x l w) (k : Edge g x r w)
    (e : E l r) (n : l ≠ r) (p : (Lt x w)) :
    Descend f g x l r ∨
      ∃ a, Shift f x a x l ∧ (Falls a f ∨ Cone w l) := by
  obtain ⟨a,b,v,i⟩ := h.last p
  have u := (e.edgeAbove n h k p).1.le
  by_cases q : (Lo a b)
  · have t := i.ordered q
    exact .inr ⟨_,.stay (t.zone u),.inr t.cone⟩
  rcases i.choice.le.eq_or with eq|lt
  · subst v
    have d := Lower.first i.choice.initial q
    exact .inr ⟨_,i.shift (.inl q) d u,.inl d.fall⟩
  obtain ⟨_,_,s⟩ := i.back m lt q
  rw [i.base] at h k
  exact .inl (s.descend h k e n)
theorem commonDescent (m : Heavy x) (h : Edge f x l w) (k : Edge g x r w)
    (e : E l r) (n : l ≠ r) (p : (Lt x w)) : Descend f g x l r := by
  rcases shiftOrRepeat m h k e n p with d|⟨_,i,t⟩
  · exact d
  rcases shiftOrRepeat m k h e.symm (Ne.symm n) p with d|⟨_,j,u⟩
  · exact d.flip
  refine ⟨_,_,_,i,j,?_⟩
  rcases t with a|a
  · exact .inl a
  exact .inr (u.resolve_right (fun k => n (e.cone a k)))
end Starling.WP
-- WP.Compare
namespace Starling.WP
variable {x y z f a b t u v w g r l p q s : Q} {D B C A : Class}
def Rigid (D C : Class) : Prop := ∀ {p q}, D p → C q → E p q → p = q
theorem Rigid.flip (h : Rigid D C) : Rigid C D := fun p q e => (h q p e.symm).symm
theorem Rigid.sub (h : Rigid D C) (i : Sub B D) (j : Sub A C) : Rigid B A :=
  fun p q => h (i p) (j q)
structure Context (D B C A : Class) : Prop where
  left : Stage D
  right : Stage C
  ext : Extra D B
  other : Extra C A
  self : Rigid D D
  second : Rigid C C
  low : Rigid D (Grow C A)
  high : Rigid (Grow D B) C
theorem Context.flip (h : Context D B C A) : Context C A D B :=
  ⟨h.right,h.left,h.other,h.ext,h.second,h.self,Rigid.flip h.high,Rigid.flip h.low⟩
theorem Context.d (h : Context D B C A) : Closed D := h.left.closed
theorem Context.c (h : Context D B C A) : Closed C := h.right.closed
theorem Context.top (h : Context D B C A) : Closed (Grow D B) := h.ext.closed h.d
theorem Context.atBase (h : Context D B C A) (o : Origin D B f x) (t : Origin C A g x)
    (i : Edge f x l x) (j : Edge g x r x) (e : E l r) : l = r := by
  rcases o.allowed with q|⟨q,_⟩
  · exact h.low (h.d.visible q i.initial) (h.flip.top.visible t.coeff j.initial) e
  rcases t.allowed with k|⟨k,_⟩
  · exact h.high (h.top.visible o.coeff i.initial) (h.c.visible k j.initial) e
  exact e.cone (q.cone.down i.initial.le) (k.cone.down j.initial.le)
inductive Mode (D B C A : Class) (f g x q : Q) : Prop where
  | small : D f → D g → Mode D B C A f g x q
  | near : D f → Grow D B x → Grow D B g → Lambda x g → Grow C A q → Mode D B C A f g x q
  | actual : Origin D B f x → Origin C A g x → Mode D B C A f g x q
theorem Mode.acc (k : Mode D B C A f g x q) (h : Context D B C A) :
    Acc Falls f ∧ Acc Falls g := by
  cases k with
  | small i j => exact ⟨h.left.falls i,h.left.falls j⟩
  | near i _ j => exact ⟨h.left.falls i,(h.left.grow h.ext).falls j⟩
  | actual i j => exact ⟨(h.left.grow h.ext).falls i.coeff,(h.right.grow h.other).falls j.coeff⟩
def Continue (D B C A : Class) (f g x : Q) : Prop :=
  ∃ a b v l r, Shift f x a v l ∧ Shift g x b v r ∧ (Falls a f ∨ Falls b g) ∧
    Mode D B C A a b v r ∧ E l r ∧ l ≠ r
theorem Context.restart (h : Context D B C A) (m : Heavy x) (k : Mode D B C A f g x q)
    (i : Zone f x p) (j : Zone g x q) (e : E p q) (n : p ≠ q) :
    Continue D B C A f g x := by
  cases k with
  | small a b =>
    obtain ⟨_,_,_,s,c,d,r,u⟩ := i.path.bad j.path (edgeSplits ..) (edgeSplits ..) e n
    rcases s.eq_or with eq|lt
    · subst_vars
      exact (u (h.self (h.d.visible a c.initial) (h.d.visible b d.initial) r)).elim
    obtain ⟨_,_,_,w,z,y⟩ := commonDescent m c d r u lt
    exact ⟨_,_,_,_,_,w,z,y,.small (w.keep h.d a) (z.keep h.d b),r,u⟩
  | near a b k o t =>
    have pth := j.path.merge (h.flip.top.segment t j.le) (edgeSplits ..) (internalSplits _)
    obtain ⟨_,_,_,s,c,⟨d,v⟩,r,u⟩ := i.path.bad pth (edgeSplits ..)
      ((edgeSplits ..).both (internalSplits _)) e n
    rcases s.eq_or with eq|lt
    · subst_vars
      exact (u (h.low (h.d.visible a c.initial) v.holds.1 r)).elim
    obtain ⟨_,_,_,w,z,y⟩ := commonDescent m c d r u lt
    refine ⟨_,_,_,_,_,w,z,y,?_,r,u⟩
    rcases z.near h.d h.ext k o with p|⟨p,q⟩
    · exact .small (w.keep h.d a) p
    have j := w.origin h.d h.ext (.small _ a b m)
    exact .near (w.keep h.d a) j.base p q v.holds.1
  | actual a b =>
    obtain ⟨_,_,_,s,c,d,r,u⟩ := i.path.bad j.path (edgeSplits ..) (edgeSplits ..) e n
    rcases s.eq_or with eq|lt
    · subst_vars
      exact (u (h.atBase a b c d r)).elim
    obtain ⟨_,_,_,w,z,y⟩ := commonDescent m c d r u lt
    exact ⟨_,_,_,_,_,w,z,y,.actual (w.origin h.d h.ext a) (z.origin h.c h.other b),r,u⟩
theorem pairInd {P : Q → Q → Prop} (kf : Acc Falls f) (kg : Acc Falls g)
    (step : ∀ f g, (∀ a b, (a = f ∨ Lower f a) → (b = g ∨ Lower g b) →
      (Falls a f ∨ Falls b g) → P a b) → P f g) : P f g := by
  induction kf generalizing g with
  | intro f _ i =>
    induction kg with
    | intro g h j =>
      apply step
      intro a b m n r
      rcases r with d|d
      · rcases n with rfl|u
        · exact i _ d (.intro _ h)
        exact i _ d (h _ u.fall)
      rcases m with rfl|u
      · exact j _ d
      exact i _ u.fall (h _ d)
theorem Context.common (h : Context D B C A) (m : Heavy x) (k : Mode D B C A f g x q)
    (i : Zone f x p) (j : Zone g x q) (e : E p q) : p = q := by
  let P := fun f g => ∀ {x p q}, Heavy x → Mode D B C A f g x q →
    Zone f x p → Zone g x q → E p q → p = q
  obtain ⟨u,v⟩ := k.acc h
  suffices P f g from this m k i j e
  apply pairInd u v
  intro f g ih x p q m k i j e
  apply Classical.byContradiction
  intro n
  obtain ⟨_,_,_,_,_,a,b,t,y,r,d⟩ := h.restart m k i j e n
  exact d (ih _ _ a.coeff b.coeff t (m.up a.le) y a.zone b.zone r)
theorem Context.same (h : Context D B C A) (o : Origin D B f x) (t : Origin C A g x)
    (i : Edge f x l w) (j : Edge g x r w) (e : E l r) : l = r :=
  e.cancel (h.common o.heavy (.actual o t) i.top j.top (e.mul (.refl _)))
end Starling.WP
-- WP.Clash
namespace Starling.WP
variable {x y z f a b c d t u v w g r l p q s : Q} {D B C A : Class}
theorem Context.line (h : Context D B C A) (o : Origin D B f x)
    (k : Edge f x l w) (i : (Lt x w)) (j : (Lo p l)) (m : (Lo q w)) (n : Grow C A q)
    (e : E p q) : p = q := by
  obtain ⟨a,b,v,t⟩ := k.last i
  by_cases z : (Lo a b)
  · exact e.cone ((t.ordered z).cone.down j) (.inl m)
  have ctrl := o.edge h.d h.ext t.choice
  have jp := j.trans t.final.le
  rw [t.base] at m
  apply Classical.byContradiction
  intro u
  obtain ⟨r,s⟩ := e.above u jp m (down ..) (down ..)
  rcases ctrl.unordered (.refl _) z with d|⟨_,⟨j,_,c⟩,_⟩
  · have y := Zone.simple r.le jp
    have w := Zone.simple s.le m
    rcases ctrl.partners (.refl _) z with g|g
    · exact u (h.common ctrl.heavy (.small d g.2) y w e)
    have b := h.top.down ctrl.coeff (down ..)
    exact u (h.common ctrl.heavy (.near d ctrl.base b g n) y w e)
  exact z (j.matchCold c e r jp s m)
structure Clash (D B C A : Class) (f x g y l r w : Q) : Prop where
  ctx : Context D B C A
  src : Origin D B f x
  dst : Origin C A g y
  first : Edge f x l w
  second : Edge g y r w
  test : E l r
  ne : l ≠ r
theorem Clash.flip (h : Clash D B C A f x g y l r w) : Clash C A D B g y f x r l w :=
  ⟨h.ctx.flip,h.dst,h.src,h.second,h.first,h.test.symm,Ne.symm h.ne⟩
theorem Clash.coeff (h : Clash D B C A f x g y l r w) : Grow D B l :=
  (h.src.edge h.ctx.d h.ctx.ext h.first).coeff
theorem Clash.diff (h : Clash D B C A f x g y l r w) : x ≠ y := by
  rintro rfl
  exact h.ne (h.ctx.same h.src h.dst h.first h.second h.test)
theorem Clash.out (h : Clash D B C A f x g y l r w) (k : (Lt x w)) : ¬(Lo r w) :=
  fun i => h.ne (h.ctx.line h.src h.first k (.refl _) i h.flip.coeff h.test)
theorem Clash.transfer (h : Clash D B C A f x g y l r w) (k : (Lt x w))
    (i : (Lo u w)) (j : Grow C A u) (p : (Lt u r)) : (Lt u l) := by
  obtain ⟨_,m,e⟩ := h.test.symm.transfer p.le
  cases h.ctx.line h.src h.first k m i j e.symm
  exact ⟨m,fun eq => h.ne (h.test.order (eq ▸ p.le))⟩
theorem Clash.positive (h : Clash D B C A f x g y l r w) (i : (Lt x y)) : (Lt y w) := by
  rcases h.second.le.eq_or with eq|lt
  · subst w
    rcases h.dst.allowed with q|⟨q,_⟩
    · exact (h.ne (h.ctx.high h.coeff (h.ctx.c.visible q h.second.initial) h.test)).elim
    have a := q.down h.second.initial.le
    rcases h.first.above i with p|p
    · exact (h.ne (h.test.cone (.inl (p.trans i.le)) a.cone)).elim
    have m := h.test.transferCone a.cone i.le p
    exact (h.out i (a.common h.src.heavy m.le i.le)).elim
  exact lt
theorem Clash.shared (h : Clash D B C A f x g y l r w)
    (o : Origin D B a v) (t : Origin C A b v) (k : (Lo l (ap a v))) (m : (Lo r (ap b v))) :
    False := by
  obtain ⟨u,n⟩ := h.test.above h.ne k m (down ..) (down ..)
  exact h.ne (h.ctx.common o.heavy (.actual o t) (.simple u.le k) (.simple n.le m) h.test)
theorem Clash.synchronized (h : Clash D B C A f x g y l r w)
    (p : Last f x l w a b v) (q : Last g y r w c b v) (i : (Lo b v)) : False :=
  h.shared (p.rebase (.inr i) h.ctx.d h.ctx.ext h.src)
    (q.rebase (.inr i) h.ctx.c h.ctx.other h.dst) p.final.le q.final.le
theorem Clash.noOrbit (h : Clash D B C A f x g y l r w)
    (p : Last f x l w a b v) (m : Repeat x b v s u) (i : (Lo s y)) (j : (Lt y v)) :
    False := by
  have e := p.base
  subst w
  obtain ⟨_,q⟩ := m.orbit.last i j h.second
  exact h.synchronized p q m.rise.le
theorem Orbit.lowerChoice (o : Orbit x u b v) (j : (Lt x u))
    (h : Edge f x ((ap (ap S a) b)) v) : Lower f a := by
  obtain ⟨_,p,r⟩ := h
  cases o with
  | start => exact p.lowerAt j r.le
  | next o =>
    obtain ⟨_,i,_,rfl⟩ := o.lower j p
    exact .next i (r.le.terminal (.one _)).reach
theorem Clash.leftBound (h : Clash D B C A f x g y l r w) (i : (Lt x y))
    (p : Last f x l w a b v) (n : ¬(Lo a b)) : (Lo v y) := by
  rcases p.lt.le.side h.second.le with k|k
  · exact k
  obtain ⟨_,_,m⟩ := p.back h.src.heavy (i.trans k) n
  exact (h.noOrbit p m (m.low.trans i.le) k).elim
theorem Clash.rightLower (h : Clash D B C A f x g y l r w) (i : (Lt x y))
    (p : Last g y r w a b v) (n : ¬(Lo a b)) : Lower g a := by
  rcases p.choice.le.eq_or with eq|lt
  · subst v
    exact .first p.choice.initial n
  obtain ⟨_,_,m⟩ := p.back h.dst.heavy lt n
  rcases m.low.eq_or with eq|k
  · subst_vars
    exact m.orbit.lowerChoice m.high p.choice
  obtain ⟨_,j,q⟩ := m.witness k
  rcases m.low.side i.le with u|u
  · exact (h.flip.noOrbit p m u (i.trans lt)).elim
  exact (q (h.first.base.ordered h.src.heavy (j.trans h.second.le) u)).elim
end Starling.WP
-- WP.Unequal
namespace Starling.WP
variable {x y z f a b c d t u v w g r l p q s : Q} {D B C A : Class}
structure Advance (D B : Class) (x l w a v : Q) : Prop where
  origin : Origin D B a v
  le : (Lo x v)
  lt : (Lt v w)
  zone : Zone a v l
theorem Clash.stay (h : Clash D B C A f x g y l r w) (i : (Lt x w)) (j : (Lt y w))
    (k : OrderedEnd f x l w) : Advance D B x l w f x := by
  have p := (h.first.above i).resolve_left (fun q => h.flip.out j (q.trans i.le))
  exact ⟨h.src,.refl _,i,k.zone p.le⟩
theorem Clash.change (h : Clash D B C A f x g y l r w) (j : (Lt y w))
    (p : Last f x l w a b v) (k : ¬ (Lo a b)) : Advance D B x l w a v := by
  have i := p.rebase (.inl k) h.ctx.d h.ctx.ext h.src
  have q := (p.final.le.side (down ..)).resolve_left fun q => h.flip.out j (q.trans p.lt.le)
  exact ⟨i,p.choice.le,p.lt,.simple q.le p.final.le⟩
theorem Clash.leftStep (h : Clash D B C A f x g y l r w) (i : (Lt x y)) :
    ∃ a v, Advance D B x l w a v ∧ (Lo v y) ∧
      (Cone w l ∨ (v = x ∧ Falls a f) ∨ ((Lt x v) ∧ Across y v)) := by
  have q := h.positive i
  obtain ⟨a,b,v,p⟩ := h.first.last (i.trans q)
  by_cases k : (Lo a b)
  · have m := p.ordered k
    exact ⟨_,_,h.stay (i.trans q) q m,i.le,.inl m.cone⟩
  refine ⟨_,_,h.change q p k,h.leftBound i p k,.inr ?_⟩
  rcases p.choice.le.eq_or with e|e
  · subst v
    exact .inl ⟨rfl,p.choice.initial.fallLeft k⟩
  exact .inr ⟨e,_,p.base ▸ q.le⟩
theorem Clash.rightStep (h : Clash D B C A f x g y l r w) (i : (Lt x y)) :
    (Advance C A y r w g y ∧ Cone w r) ∨ ∃ b u, Advance C A y r w b u ∧ Falls b g := by
  have q := h.positive i
  obtain ⟨a,b,v,p⟩ := h.second.last q
  by_cases k : (Lo a b)
  · have m := p.ordered k
    exact .inl ⟨h.flip.stay q (i.trans q) m,m.cone⟩
  exact .inr ⟨_,_,h.flip.change (i.trans q) p k,(h.rightLower i p k).fall⟩
theorem Clash.restart (h : Clash D B C A f x g y l r w) (i : (Lt x y))
    (m : Advance D B x l w a v) (n : Advance C A y r w b u) (k : (Lo v u)) :
    (Lt v u) ∧ ∃ l' r' w', Clash D B C A a v b u l' r' w' := by
  have j := h.positive i
  have p := (n.zone.le.eq_or.resolve_left (fun e => h.out (i.trans j) (e ▸ n.lt.le)))
  have q := h.transfer (i.trans j) n.lt.le n.origin.base p
  have vpath := m.zone.after k q.le
  obtain ⟨_,_,_,_,s,t,e,d⟩ := vpath.bad n.zone.path (edgeSplits ..) (edgeSplits ..) h.test h.ne
  have z : Clash D B C A _ _ _ _ _ _ _ := ⟨h.ctx,m.origin,n.origin,s,t,e,d⟩
  exact ⟨⟨k,z.diff⟩,_,_,_,z⟩
def Smaller (g : Q) (m : Nat) (f b : Q) (n : Nat) (a : Q) : Prop :=
  Falls b g ∨ (b = g ∧ (n < m ∨ (n = m ∧ Falls a f)))
theorem Clash.smaller (h : Clash D B C A f x g y l r w) (i : (Lt x y)) :
    ∃ a v b u l' r' w', Clash D B C A a v b u l' r' w' ∧ (Lt v u) ∧
      Smaller g (gap x y) f b (gap v u) a := by
  obtain ⟨_,_,m,k,d⟩ := h.leftStep i
  rcases h.rightStep i with ⟨n,t⟩|⟨_,_,n,t⟩
  · obtain ⟨j,_,_,_,q⟩ := h.restart i m n k
    refine ⟨_,_,_,_,_,_,_,q,j,.inr ⟨rfl,?_⟩⟩
    rcases d with c|⟨rfl,d⟩|⟨v,_,p⟩
    · exact (h.ne (h.test.cone c t)).elim
    · exact .inr ⟨rfl,d⟩
    exact .inl (gapLt v j p)
  obtain ⟨j,_,_,_,q⟩ := h.restart i m n (k.trans n.le)
  exact ⟨_,_,_,_,_,_,_,q,j,.inl t⟩
theorem tripleInd {P : Q → Nat → Q → Prop} (kg : Acc Falls g) (m : Nat)
    (kf : Acc Falls f)
    (step : ∀ g m f, (∀ b n a, Acc Falls b → Acc Falls a → Smaller g m f b n a →
      P b n a) → P g m f) : P g m f := by
  induction kg generalizing m f with
  | intro g _ j =>
    induction m using Nat.strongRecOn generalizing f with
    | ind m u =>
      induction kf with
      | intro f _ i =>
        apply step
        rintro b n a _ k (p|⟨rfl,p|⟨rfl,p⟩⟩)
        · exact j b p _ k
        · exact u n p k
        exact i a p
def NoClash (D B C A : Class) (g : Q) (m : Nat) (f : Q) : Prop :=
  ∀ {x y l r w}, gap x y = m → (Lt x y) → Clash D B C A f x g y l r w → False
theorem Clash.impossible (h : Clash D B C A f x g y l r w) (i : (Lt x y)) : False := by
  have a := (h.ctx.left.grow h.ctx.ext).falls h.src.coeff
  have b := (h.ctx.right.grow h.ctx.other).falls h.dst.coeff
  suffices NoClash D B C A g (gap x y) f from this rfl i h
  apply tripleInd b _ a
  intro g m f ih x y l r w e i h
  subst m
  obtain ⟨_,_,_,_,_,_,_,q,k,t⟩ := h.smaller i
  have a := (q.ctx.left.grow q.ctx.ext).falls q.src.coeff
  have b := (q.ctx.right.grow q.ctx.other).falls q.dst.coeff
  exact ih _ _ _ b a t rfl k q
theorem Clash.false (h : Clash D B C A f x g y l r w) : False := by
  rcases h.first.le.side h.second.le with k|k
  · exact h.impossible ⟨k,h.diff⟩
  exact h.flip.impossible k
theorem Context.rigid (h : Context D B C A) : Rigid (Grow D B) (Grow C A) := by
  intro p q i j e
  apply Classical.byContradiction
  intro n
  obtain ⟨_,_,_,_,s,t,k,d⟩ := (h.d.generate i).bad (h.c.generate j)
    h.ext.splits h.other.splits e n
  obtain ⟨_,_,a,b⟩ := s.locate (fun p => d (h.low p (h.other.coeff h.c t) k))
  obtain ⟨_,_,u,v⟩ := t.locate (fun q => d (h.high (h.ext.coeff h.d s) q k))
  exact Clash.false ⟨h,a,u,b,v,k,d⟩
end Starling.WP
-- WP.Separation
namespace Starling.WP
variable {D B C A : Class} {x y : Q}
theorem startRigid (D : Class) : Rigid D Start := by
  intro _ y _ k h
  change y = S at k
  subst y
  exact h.symm.zero
theorem Stage.extend (s : Stage D) (e : Extra D B) (k : Rigid D D)
    (t : Stage C) (h : Rigid C C) (p : Rigid D C) : Rigid (Grow D B) C := by
  induction t with
  | start => exact startRigid _
  | @grow C A t a ih =>
    have i : Sub C (Grow C A) := growSub C A
    have q : Rigid C C := Rigid.sub h i i
    intro _ _
    exact Context.rigid ⟨s,t,e,a,k,q,p,ih q (Rigid.sub p (Sub.refl _) i)⟩
  | @union F _ _ ih =>
    intro x y u v j
    obtain ⟨n,d⟩ := v
    have i : Sub (F n) (Union F) := unionSub F n
    exact ih n (Rigid.sub h i i) (Rigid.sub p (Sub.refl _) i) u d j
theorem Stage.rigid (s : Stage D) : Rigid D D := by
  induction s with
  | start => exact startRigid _
  | @grow D B s e i =>
    have m : Rigid (Grow D B) D := s.extend e i s i i
    intro _ _
    exact Context.rigid ⟨s,s,e,e,i,i,Rigid.flip m,m⟩
  | union _ w i =>
    intro _ _ u v h
    obtain ⟨m,p⟩ := u
    obtain ⟨n,q⟩ := v
    exact i (max m n) (w (Nat.le_max_left _ _) p) (w (Nat.le_max_right _ _) q) h
end Starling.WP
-- WP.Basic
namespace Starling.WP
variable {x y z f a b c d t u v w g r l p q : Q} {D B C A : Class}
def steps (D : Class) : Nat → Class
  | 0 => D
  | n+1 => Grow (steps D n) NoneAt
def Saturate (D : Class) : Class := Union (steps D)
theorem stepsInc (D) : Increasing (steps D) := by
  intro i j k
  induction k with
  | refl => exact Sub.refl _
  | step _ h => exact fun p => Grow.prev (h p)
theorem stepsStage (d : Stage D) (n) : Stage (steps D n) := by
  induction n with
  | zero => exact d
  | succ _ i => exact i.grow (noExtra _)
theorem Stage.saturate (d : Stage D) : Stage (Saturate D) :=
  .union (stepsStage d) (stepsInc _)
theorem saturation (D) : Sub D (Saturate D) := fun p => ⟨0,p⟩
structure Basic (D : Class) : Prop where
  closed : Closed D
  fixed : ∀ {f z}, D f → D z → Fixed f → D ((ap f z))
  heavy : ∀ {f z}, D f → D z → Heavy z → D ((ap f z))
theorem Saturate.apply (p : Saturate D f) (q : Saturate D z) (k : Fixed f ∨ Heavy z) :
    Saturate D ((ap f z)) := by
  obtain ⟨m,i⟩ := p
  obtain ⟨n,j⟩ := q
  have a := stepsInc D (Nat.le_max_left m n) i
  have b := stepsInc D (Nat.le_max_right m n) j
  refine ⟨max m n + 1,?_⟩
  by_cases r : Light z
  · exact .light (.prev b) r a (.inl (k.resolve_right (fun v => v r)))
  exact (Origin.small _ a (.prev b) r).top
theorem Stage.basic (d : Stage D) : Basic (Saturate D) :=
  ⟨d.saturate.closed,fun a b i => Saturate.apply a b (.inl i),
    fun a b i => Saturate.apply a b (.inr i)⟩
theorem Basic.root (d : Basic D) : D S := d.closed.root
theorem Basic.one (d : Basic D) (p : D a) : D ((ap S a)) := d.fixed d.root p .s
theorem Basic.two (d : Basic D) (p : D a) (q : D b) : D ((ap (ap S a) b)) :=
  d.fixed (d.one p) q (.one _)
theorem Basic.thin (d : Basic D) (p : Thin x) : D x := by
  obtain ⟨n,rfl⟩ := p
  induction n with
  | zero => exact d.root
  | succ _ i => exact d.one i
theorem Basic.thinApp (d : Basic D) (p : Thin f) (q : D z) : D ((ap f z)) :=
  d.fixed (d.thin p) q p.fixed
theorem Basic.light (d : Basic D) (p : Light x) : D x := by
  induction p with
  | s => exact d.root
  | two k _ i => exact d.two (d.thin k) i
theorem Basic.lightApp (d : Basic D) (p : Light x) (q : Light z) : D ((ap x z)) := by
  induction p with
  | s => exact d.one (d.light q)
  | two k l i =>
    rw [expand]
    exact d.heavy (d.thinApp k (d.light q)) i (l.hot.coldMul z).heavy
inductive Link : Class where
  | seed {a b : Q} : Thin a → Thin b → Link ((ap (ap S ((ap S a))) ((ap S b))))
  | more {a b : Q} : Thin a → Link b → Link ((ap (ap S a) b))
theorem tallCls {x} (h : BT.Tall x) : ∃ t, cls x = (ap S t) ∧ Thin t := by
  obtain ⟨p,q⟩ := h
  cases p with
  | base => contradiction
  | @succ x k => exact ⟨cls x,rfl,tower_cls k⟩
theorem linkCls {x} (h : BT.Chain x) : Link (cls x) := by
  induction h with
  | base p q =>
    obtain ⟨_,i,a⟩ := tallCls p
    obtain ⟨_,j,b⟩ := tallCls q
    rw [cls_app,cls_app,cls_s,i,j]
    exact .seed a b
  | more k _ i => exact .more (tower_cls k) i
theorem Link.fat (p : Link x) : Fat x := by
  cases p <;> exact .two _ _
theorem Link.cold (p : Link x) : Cold x := by
  induction p with
  | seed => exact (Cold.one _).add _
  | more _ _ i => exact i.add _
theorem Link.active (p : Link x) : Active x := by
  cases p with
  | seed k _ => exact .two k.add _
  | more k _ => exact .two k _
theorem Basic.link (d : Basic D) (p : Link x) : D x := by
  induction p with
  | seed k l => exact d.two (d.thin k.add) (d.thin l.add)
  | more k _ i => exact d.two (d.thin k) i
theorem Link.apply (p : Link x) (q : Light z) : Cold ((ap x z)) := by
  induction p with
  | seed k b =>
    rw [expand,expand]
    exact (q.hot.coldMul _).add _
  | more _ _ i => rw [expand]; exact i.add _
theorem Basic.linkApp (d : Basic D) (p : Link x) (q : Light z) : D ((ap x z)) := by
  induction p with
  | seed k b =>
    rw [expand,expand]
    have w := Light.two b q
    exact d.heavy (d.thinApp k (d.light w)) (d.lightApp q w) (q.hot.coldMul _).heavy
  | more k r i =>
    rw [expand]
    exact d.heavy (d.thinApp k (d.light q)) i (r.apply q).heavy
def Initial := Saturate Start
theorem initialStage : Stage Initial := Stage.start.saturate
theorem initialBasic : Basic Initial := Stage.start.basic
end Starling.WP
-- WP.Pool
namespace Starling.WP
variable {x y z f a b c d t u v w g r l p q : Q} {D B C A : Class}
inductive Shape (B : Class) : Class where
  | link {a : Q} : Link a → Shape B a
  | own {a : Q} : B a → Shape B a
  | tower {t u : Q} : Thin t → B u → Shape B ((ap (ap S t) u))
structure Pool (B : Class) : Prop where
  idle : ∀ {f}, B f → Idle f
  form : ∀ {f}, B f → Dead f ∨ ∃ a b, f = (ap (ap S a) b) ∧ (Lo a b) ∧ Shape B a ∧ B b
theorem Pool.parts (h : Pool B) (k : B ((ap (ap S a) b))) : (Lo a b) ∧ Shape B a ∧ B b := by
  obtain d|⟨_,_,e,r⟩ := h.form k
  · exact (d (.two _ _)).elim
  obtain ⟨rfl,rfl⟩ := binary_inj e
  exact r
theorem Pool.drop (h : Pool B) (i : B f) (j : Drop f t) : B t := by
  induction j with
  | refl => exact i
  | step _ k => exact k (h.parts i).2.2
theorem Pool.cold (h : Pool B) (i : B f) : Cold f :=
  fun k => h.idle (h.drop i k) .s
theorem Pool.coldApp (h : Pool B) (i : B f) (z : Q) : Cold ((ap f z)) := by
  intro k
  obtain ⟨_,d⟩ := (k.between (least z) (down ..)).1.before (under ..)
  exact h.idle (h.drop i (d.le.terminal (.one _))) (.one _)
theorem Pool.stripped (h : Pool B) (i : B f) (z : Q) : Stripped z ((ap f z)) := by
  intro x p q
  obtain ⟨_,d,k⟩ := p.first q
  exact ((h.coldApp (h.drop i d) _).up k).heavy
theorem Pool.shapeFat (h : Pool B) (k : Shape B a) : Fat a := by
  cases k with
  | link i => exact i.fat
  | own i => exact (h.idle i).fat
  | tower => exact .two _ _
theorem Pool.shapeCold (h : Pool B) (k : Shape B a) : Cold a := by
  cases k with
  | link i => exact i.cold
  | own i => exact h.cold i
  | tower _ i => exact (h.cold i).add _
theorem coldReady (p : Fat f) (c : Cold f) (h : Active ((ap f S))) :
    ∃ t, f = (ap (ap S S) t) := by
  by_cases k : Head f
  · rcases k with rfl|⟨_,rfl⟩|⟨a,b,rfl⟩
    · exact (p .s).elim
    · have r : Fat _ := fun t => p (Thin.add t)
      exact (r.idleTwo _ h).elim
    have d : b ≠ S := (c.drop (.step (.refl _))).ne
    rw [expand] at h
    cases (thin_of_active (fat_of_ne d _) h).ofApp.1
    exact ⟨_,rfl⟩
  exact (Dead.up k _ h.head).elim
theorem Pool.idleApp (h : Pool B) (i : B f) (k : Light z) : Idle ((ap f z)) := by
  by_cases n : z = S
  · subst z
    intro w
    obtain ⟨_,e⟩ := coldReady (h.idle i).fat (h.cold i) w
    exact h.idle i (e.symm ▸ Active.two .s _)
  exact (h.idle i).dead (k.fat n) |>.idle
theorem Pool.ready (h : Pool B) (k : Shape B a) (i : Active ((ap a S))) :
    ∃ t, a = (ap (ap S S) t) ∧ Shape B t := by
  obtain ⟨_,e⟩ := coldReady (h.shapeFat k) (h.shapeCold k) i
  cases k with
  | link l =>
    cases l with
    | seed => exact (app_ne_s _ _ (binary_inj e).1).elim
    | more _ m => exact ⟨_,congrArg (fun x => (ap (ap S x) _)) (binary_inj e).1,.link m⟩
  | own p => exact (h.idle p (e.symm ▸ Active.two .s _)).elim
  | tower _ p => exact ⟨_,congrArg (fun x => (ap (ap S x) _)) (binary_inj e).1,.own p⟩
def ShapesAt (B : Class) (t : Q) : Prop :=
  (∃ f, B f ∧ t = (ap f S)) ∨
    ∃ a b, Shape B a ∧ B b ∧ t = (ap (ap a S) ((ap b S)))
theorem Pool.atTwo (h : Pool B) (k : Shape B a) (i : B b) :
    Dead ((ap (ap a S) ((ap b S)))) ∨
      ∃ x y, (ap (ap a S) ((ap b S))) = (ap (ap S x) y) ∧ (Lo x y) ∧ ShapesAt B x ∧ ShapesAt B y := by
  by_cases q : Head ((ap (ap a S) ((ap b S))))
  · obtain ⟨t,rfl,p⟩ := h.ready k (active_of_head (h.idleApp i .s).fat q)
    rw [expand,expand]
    exact .inr ⟨_,_,rfl,down ..,.inl ⟨_,i,rfl⟩,.inr ⟨_,_,p,i,rfl⟩⟩
  exact .inl q
theorem Pool.quiet (h : Pool B) (i : B f) (k : Light z) : Quiet ((ap f z)) := by
  by_cases n : z = S
  · subst z
    apply quiet_of_closed (P := ShapesAt B) (.inl ⟨_,i,rfl⟩)
    rintro _ (⟨_,q,rfl⟩|⟨_,_,p,q,rfl⟩)
    · obtain d|⟨_,_,rfl,_,a,b⟩ := h.form q
      · exact .inl (d.up _)
      rw [expand]
      exact h.atTwo a b
    exact h.atTwo p q
  exact ((h.idle i).dead (k.fat n)).quiet
end Starling.WP
-- WP.Safe
namespace Starling.WP
variable {x y z f a b c d t u v w g r l p q : Q} {D B P : Class}
def Safe (P : Class) (t : Q) : Prop := ∀ {c}, (Reach (ap S c) t) → P c
theorem Quiet.safe (k : Quiet t) (P : Class) : Safe P t := fun v => (k.one v).elim
theorem Safe.one (i : P c) : Safe P ((ap S c)) := by
  intro u r
  exact (unary_inj (r.fixed (.one _))).symm ▸ i
theorem Safe.two (i : Safe P a) (j : Safe P b) : Safe P ((ap (ap S a) b)) := by
  intro u r
  rcases r.binary with e|k|⟨_,k⟩
  · exact (unary_ne_two _ _ _ e).elim
  · exact j k
  exact i k
inductive Shielded (P : Class) : Class where
  | idle {u : Q} : Idle u → Safe P u → Shielded P u
  | one {u : Q} : Idle u → Safe P u → P u → Shielded P ((ap S u))
theorem Shielded.safe (i : Shielded P t) : Safe P t := by
  cases i with
  | idle _ k => exact fun r => k r
  | one _ _ k => exact fun r => Safe.one k r
theorem Shielded.fat (i : Shielded P t) : Fat t := by
  cases i with
  | idle k => exact k.fat
  | one k => exact k.fat.mul _
theorem Shielded.mul (i : Shielded P x) (j : Shielded P y) : Shielded P ((ap x y)) := by
  cases i with
  | idle k => exact .idle (k.dead j.fat).idle ((k.dead j.fat).quiet.safe P)
  | one k p => exact .idle (k.fat.idleTwo _) (Safe.two p j.safe)
theorem shieldLadder (k : Thin a) (i : Shielded P z) (j : Shielded P ((ap b z))) :
    Safe P ((ap (ap (ap S a) b) z)) := by
  obtain ⟨_,_,e,r,v⟩ := ladder (P := fun u v => Shielded P u ∧ Shielded P v)
    k ⟨i,j⟩ (fun w => ⟨w.2,w.1.mul w.2⟩)
  rw [e]
  exact fun q => Safe.two r.safe v.safe q
theorem Light.shield (p : Light t) (k : Idle u) (i : Safe P u) (j : P u) :
    Shielded P ((ap t u)) := by
  induction p with
  | s => exact .one k i j
  | two q _ r =>
    exact .idle (idleProduct (.two _ _) k.fat) (shieldLadder q (.idle k i) r)
theorem lightTowerSafe (m : Thin a) (p : Light z) (k : Idle ((ap b z)))
    (i : Safe P ((ap b z))) (j : P ((ap b z))) (w : Safe P z) :
    Safe P ((ap (ap (ap S a) b) z)) := by
  rcases m.cases' with rfl|⟨_,rfl,u⟩
  · rw [expand]
    exact fun r => Safe.two w i r
  rw [expand]
  exact fun r => shieldLadder u (.idle k i) (p.shield k i j) r
theorem Pool.origin (h : Pool B) (d : Closed D) (s : Sub B D)
    (all : Sub Initial D) (p : Shape B a) (j : B b) (i : (Lo a b))
    (k : Light z) (v : Grow D B z) : Origin D B ((ap a z)) ((ap b z)) := by
  have add : ∀ {f}, B f → Grow D B ((ap f z)) := fun r => .light v k (s r) (.inr r)
  have w := (h.coldApp j z).heavy
  cases p with
  | link l => exact .small _ (all (initialBasic.linkApp l k)) (add j) w
  | own r =>
    have t := Lambda.extend i k (h.stripped r z)
    exact ⟨add j,add r,w,.inr ⟨t,fun m => ((h.quiet r k).one m).elim⟩⟩
  | @tower a u t r =>
    have m := (h.coldApp r z).heavy
    have q : (Lt (ap u z) (ap (ap (ap S a) u) z)) := by rw [expand]; exact under ..
    have n : Grow D B ((ap (ap (ap S a) u) z)) := by
      rw [expand]
      exact (Origin.small _ (all (initialBasic.thinApp t (initialBasic.light k))) (add r) m).top
    have e : Stripped z ((ap (ap (ap S a) u) z)) := Stripped.up (h.stripped r z) (under ..) q.le
    have lam := Lambda.extend i k e
    refine ⟨add j,n,w,.inr ⟨lam,?_⟩⟩
    let P := fun c => (Lo c (ap b z)) ∨ D c ∨ Special ((ap b z)) c
    have g : P ((ap u z)) :=
      .inr (.inr ⟨lam.down q.le,h.quiet r k,h.coldApp r z⟩)
    have y : Safe P z := fun a => .inr (.inl (d.unary (all (initialBasic.light k)) a.le))
    intro c r₁
    exact lightTowerSafe t k (h.idleApp r k) ((h.quiet r k).safe P) g y r₁
theorem Pool.extra (h : Pool B) (d : Closed D) (s : Sub B D) (all : Sub Initial D) :
    Extra D B := by
  refine ⟨s,?_,?_⟩
  · intro _ k
    rcases h.form k with r|⟨_,_,e,_,_,b⟩
    · exact .inl r
    exact .inr ⟨_,_,e,b⟩
  intro _ _ _ q k v
  obtain ⟨i,a,b⟩ := h.parts q
  exact h.origin d s all a b i k v
end Starling.WP
-- WP.LinkPairs
namespace Starling.WP
variable {x y z f a b c d t u v w g r l p q : Q}
inductive Pairs : Class where
  | dead {x : Q} : Initial x → Dead x → Pairs x
  | pair {p q : Q} : Link p → Link q → Pairs ((ap p q))
  | right {p q : Q} : Link p → Pairs q → Pairs ((ap p q))
  | tower {a u q : Q} : Thin a → Pairs u → Link q → Pairs ((ap (ap (ap S a) u) q))
  | both {a u q : Q} : Thin a → Pairs u → Pairs q → Pairs ((ap (ap (ap S a) u) q))
theorem Pairs.idle (i : Pairs x) : Idle x := by
  induction i with
  | dead _ h => exact h.idle
  | pair p q => exact idleProduct p.fat q.fat
  | right p _ k => exact idleProduct p.fat k.fat
  | tower _ _ q => exact idleProduct (.two _ _) q.fat
  | both _ _ _ _ k => exact idleProduct (.two _ _) k.fat
theorem Pairs.small (i : Pairs x) : Initial x := by
  have h := initialBasic
  induction i with
  | dead p => exact p
  | pair p q => exact h.heavy (h.link p) (h.link q) q.cold.heavy
  | right p q k => exact h.heavy (h.link p) k q.idle.heavy
  | tower a _ q k => exact h.heavy (h.two (h.thin a) k) (h.link q) q.cold.heavy
  | both a _ q k r => exact h.heavy (h.two (h.thin a) k) r q.idle.heavy
def Either (x : Q) : Prop := Link x ∨ Pairs x
theorem Either.shape (h : Either x) : Shape Pairs x :=
  h.elim (fun p => .link p) (fun p => .own p)
theorem Either.fat (h : Either x) : Fat x := h.elim Link.fat (fun p => p.idle.fat)
theorem Either.heavy (h : Either x) : Heavy x :=
  h.elim (fun p => p.cold.heavy) (fun p => p.idle.heavy)
theorem Either.small (h : Either x) : Initial x :=
  h.elim initialBasic.link Pairs.small
theorem Pairs.withWide (i : Pairs x) (q : Initial y) (m : Heavy y) (n : Fat y) :
    Pairs ((ap x y)) :=
  .dead (initialBasic.heavy i.small q m) (i.idle.dead n)
theorem shapePair (i : Shape Pairs x) (q : Either y) : Pairs ((ap x y)) := by
  cases i with
  | link p => exact q.elim (fun k => .pair p k) (fun k => .right p k)
  | own p => exact p.withWide q.small q.heavy q.fat
  | tower k r => exact q.elim (fun m => .tower k r m) (fun m => .both k r m)
def PairForm (p : Q) : Prop :=
  ∃ x y, p = (ap (ap S x) y) ∧ (Lo x y) ∧ Shape Pairs x ∧ Pairs y
theorem pairLadder (k : Thin a) (l : Shape Pairs z) (m : Pairs ((ap b z))) :
    PairForm ((ap (ap (ap S a) b) z)) := by
  obtain ⟨_,_,p,r⟩ := ladder
    (P := fun x y => (Lo x y) ∧ Shape Pairs x ∧ Pairs y)
    k ⟨down ..,l,m⟩ (fun w => ⟨down ..,.own w.2.2,shapePair w.2.1 (.inr w.2.2)⟩)
  exact ⟨_,_,p,r⟩
theorem linkForm (p : Link x) (q : Either y) : PairForm ((ap x y)) := by
  cases p with
  | seed t u =>
    rw [expand]
    apply pairLadder t
    · rcases q with r|r
      · exact .link (.more u r)
      exact .tower u r
    rcases q with r|r
    · exact .pair r (.more u r)
    exact r.withWide (initialBasic.two (initialBasic.thin u) r.small)
      (r.idle.heavy.add _) (.two _ _)
  | more t p => exact pairLadder t q.shape (shapePair (.link p) q)
theorem towerForm (k : Thin a) (p : Pairs x) (q : Either y) :
    PairForm ((ap (ap (ap S a) x) y)) :=
  pairLadder k q.shape (shapePair (.own p) q)
theorem pairsPool : Pool Pairs := by
  refine ⟨fun i => i.idle,?_⟩
  intro _ i
  cases i with
  | dead _ h => exact .inl h
  | pair p q => exact .inr (linkForm p (.inl q))
  | right p q => exact .inr (linkForm p (.inr q))
  | tower k p q => exact .inr (towerForm k p (.inl q))
  | both k p q => exact .inr (towerForm k p (.inr q))
theorem pairsExtra : Extra Initial Pairs :=
  pairsPool.extra initialBasic.closed (fun p => p.small) (Sub.refl _)
def Middle := Grow Initial Pairs
theorem middleStage : Stage Middle := initialStage.grow pairsExtra
theorem middleSub : Sub Initial Middle := growSub _ _
theorem Pairs.apply (i : Pairs x) (p : Light z) : Middle ((ap x z)) :=
  .light (.prev (initialBasic.light p)) p i.small (.inr i)
theorem zPair (m n) : Pairs (cls (Z m n)) :=
  .pair (linkCls (BT.gChain m)) (linkCls (BT.gChain n))
end Starling.WP
-- WP.ZResidual
namespace Starling.WP
variable {x y z f a b c d t u v w g r l p q : Q}
def Residual (t : Q) : Prop := ∃ k f, Zed f ∧ t = (ap (ap (cls (G k)) S) ((ap f S)))
theorem Zed.pair (p : Zed f) : Pairs f := by
  obtain ⟨_,_,rfl⟩ := p
  exact zPair ..
theorem Zed.residual (p : Zed f) : Residual ((ap f S)) := by
  obtain ⟨_,_,rfl,i⟩ := p.next
  exact ⟨_,_,i,expand ..⟩
theorem Zed.idleS (p : Zed f) : Idle ((ap f S)) := pairsPool.idleApp p.pair .s
theorem g_link (k) : Link (cls (G k)) := linkCls (BT.gChain _)
theorem Residual.small (p : Residual t) : Middle t := by
  obtain ⟨k,_,i,rfl⟩ := p
  exact (Origin.small _ (initialBasic.linkApp (g_link k) .s) (i.pair.apply .s)
    i.idleS.heavy).top
theorem Residual.idle (p : Residual t) : Idle t := by
  obtain ⟨k,_,i,rfl⟩ := p
  exact idleProduct (fat_of_ne (g_link k).fat.ne _) i.idleS.fat
theorem residualPool : Pool Residual := by
  refine ⟨fun i => i.idle,?_⟩
  rintro _ ⟨k,f,i,rfl⟩
  cases k with
  | zero =>
    rw [g_zero_ap]
    exact .inl (((Fat.two _ _).idleTwo _).dead i.idleS.fat)
  | succ k =>
    rw [g_succ_ap,expand]
    exact .inr ⟨_,_,rfl,down ..,.own i.residual,k,_,i,rfl⟩
theorem residualExtra : Extra Middle Residual :=
  residualPool.extra middleStage.closed (fun p => p.small) (fun p => middleSub p)
def Final := Saturate (Grow Middle Residual)
theorem finalStage : Stage Final := (middleStage.grow residualExtra).saturate
theorem finalBasic : Basic Final := (middleStage.grow residualExtra).basic
theorem finalSub : Sub Middle Final := fun p => saturation _ (.prev p)
theorem Residual.apply (i : Residual x) (p : Light z) : Final ((ap x z)) :=
  saturation _ (.light (.prev (middleSub (initialBasic.light p))) p i.small (.inr i))
end Starling.WP
-- WP.Wide
namespace Starling.WP
variable {x y z f a b c d t u v w g r l p q : Q}
structure Bright (x : Q) : Prop where
  light : Light x
  fat : Fat x
theorem Bright.mem (p : Bright x) : Final x := finalBasic.light p.light
theorem Light.bright (p : Light ((ap f x))) : Bright ((ap f x)) := ⟨p,p.fat (app_ne_s _ _)⟩
structure Robust (f : Q) : Prop where
  fat : Fat f
  mem : Final f
  accepts : ∀ {y}, Bright y → Final ((ap f y)) ∧ Heavy ((ap f y))
theorem Bright.robust (p : Bright f) : Robust f :=
  ⟨p.fat,p.mem,fun k => ⟨finalBasic.lightApp p.light k.light,(p.light.hot.coldMul _).heavy⟩⟩
theorem Robust.one (p : Robust f) : Robust ((ap S f)) := by
  refine ⟨p.fat.mul _,finalBasic.one p.mem,?_⟩
  intro _ k
  exact ⟨finalBasic.two p.mem k.mem,fun i => p.fat i.parts.1⟩
inductive Other : Class where
  | one {x : Q} : Robust x → Other ((ap S x))
  | idle {x : Q} : Idle x → Robust x → Other x
def V (x : Q) := Bright x ∨ Other x
theorem Other.robust (k : Other x) : Robust x := by
  cases k with
  | one p => exact p.one
  | idle _ p => exact p
theorem V.robust (k : V x) : Robust x := k.elim Bright.robust Other.robust
theorem Robust.mul (p : Robust x) (q : Robust y) : Final ((ap x y)) := by
  by_cases k : Light y
  · exact (p.accepts ⟨k,q.fat⟩).1
  exact finalBasic.heavy p.mem q.mem k
theorem V.app (p : V x) (q : V y) (k : ∀ {z}, Bright z → Final ((ap (ap x y) z))) :
    Other ((ap x y)) := by
  have i := p.robust
  have j := q.robust
  have u := idleProduct i.fat j.fat
  exact .idle u ⟨u.fat,i.mul j,fun h => ⟨k h,(u.dead h.fat).cold.heavy⟩⟩
theorem Other.mul (p : Other x) (q : V y) : Other ((ap x y)) := by
  apply V.app (.inr p) q
  intro z t
  cases p with
  | idle k r =>
    exact finalBasic.fixed (r.mul q.robust) t.mem (k.dead q.robust.fat).fixed
  | one a =>
    rw [expand]
    obtain ⟨m,n⟩ := q.robust.accepts t
    exact finalBasic.heavy (a.accepts t).1 m n
theorem Light.acts (p : Light x) (q : V y)
    (step : ∀ {v}, Other v → Other ((ap y v))) : Other ((ap x y)) := by
  induction p with
  | s => exact .one q.robust
  | @two a b k t i =>
    have w : Bright ((ap (ap S a) b)) := ⟨.two k t,.two _ _⟩
    apply V.app (.inl w) q
    intro z h
    obtain ⟨_,_,e,l,r,_⟩ := ladder
      (P := fun u v => V u ∧ Other v ∧ Other ((ap u v))) k ⟨q,i,step i⟩
      (fun r => ⟨.inr r.2.1,r.2.2,r.2.1.mul (.inr r.2.2)⟩)
    rw [e,expand]
    obtain ⟨m,n⟩ := r.robust.accepts h
    exact finalBasic.heavy (l.robust.accepts h).1 m n
theorem Light.actOther (p : Light x) (q : Other y) : Other ((ap x y)) :=
  p.acts (.inr q) (fun u => q.mul (.inr u))
theorem V.mul (p : V x) (q : V y) : V ((ap x y)) := by
  apply Or.inr
  rcases p with p|p
  · rcases q with q|q
    · exact p.light.acts (.inl q) (fun r => q.light.actOther r)
    exact p.light.actOther q
  exact p.mul q
theorem V.ladderApp (p : Thin a) (q : V z) (r : V ((ap b z))) (k : Bright y) :
    Final ((ap (ap (ap (ap S a) b) z) y)) := by
  obtain ⟨_,_,e,i,j⟩ := ladder (P := fun u v => V u ∧ V v) p
    ⟨q,r⟩ (fun w => ⟨w.2,w.1.mul w.2⟩)
  rw [e,expand]
  obtain ⟨m,n⟩ := j.robust.accepts k
  exact finalBasic.heavy (i.robust.accepts k).1 m n
end Starling.WP
-- WP.Coverage
namespace Starling.WP
variable {x y z f a b t u v w g : Q}
inductive Shown : Class where
  | s : Shown S
  | one {a : Q} : Shown a → Shown ((ap S a))
  | two {a b : Q} : Shown a → Shown b → Shown ((ap (ap S a) b))
  | dead {a : Q} : Dead a → Shown a
  | extra {a : Q} : Idle a → (∀ {z}, Light z → Final ((ap a z))) → Shown a
theorem shown (x : Q) : Shown x := by
  obtain ⟨t,rfl⟩ := rep x
  obtain ⟨v,p,k⟩ := BT.forest t
  rw [sound p.join]
  clear p
  induction k with
  | zero => exact .s
  | one _ i => exact .one i
  | two _ _ i j => exact .two i j
  | dead p => exact .dead (Dead.cls_iff.mpr p)
  | pair a b =>
    have i := Pairs.pair (linkCls a) (linkCls b)
    exact .extra i.idle (fun q => finalSub (i.apply q))
  | extra i j =>
    have r := (zed i j).residual
    exact .extra r.idle (fun q => r.apply q)
def Twice (f : Q) : Prop := ∀ {z}, Bright z →
  Final ((ap f z)) ∧ ∀ {y}, Bright y → Final ((ap (ap f z) y))
theorem Twice.idle (p : Idle f) (q : ∀ {z}, Light z → Final ((ap f z))) : Twice f :=
  fun i => ⟨q i.light,fun j => finalBasic.fixed (q i.light) j.mem (p.dead i.fat).fixed⟩
theorem Twice.member (p : Twice f) (q : Bright z) : V ((ap f z)) := by
  by_cases k : Thin f
  · rcases k.cases' with rfl|⟨_,rfl,i⟩
    · exact .inr (.one q.robust)
    exact .inl (Light.two i q.light).bright
  have i := idleProduct k q.fat
  exact .inr (.idle i ⟨i.fat,(p q).1,fun j => ⟨(p q).2 j,(i.dead j.fat).cold.heavy⟩⟩)
theorem Twice.pair (p : Twice a) (q : Twice b) (k : Bright z) : Final ((ap (ap (ap S a) b) z)) := by
  rw [expand]
  by_cases i : Light ((ap b z))
  · exact (p k).2 i.bright
  exact finalBasic.heavy (p k).1 (q k).1 i
theorem Shown.twice (h : Shown f) (m : Final f) : Twice f := by
  have d := finalBasic
  induction h with
  | s => exact fun {_} i => ⟨d.one i.mem,fun k => d.two i.mem k.mem⟩
  | dead p => exact fun {_} i => Twice.idle p.idle (fun k => d.fixed m (d.light k) p.fixed) i
  | extra p q => exact fun {_} i => Twice.idle p q i
  | one _ ih =>
    intro z i
    refine ⟨d.fixed m i.mem (.one _),?_⟩
    intro y k
    rw [expand]
    exact d.heavy (ih (d.closed.down m (down ..)) k).1 (d.lightApp i.light k.light)
      (i.light.hot.coldMul _).heavy
  | @two a b _ _ ih jh =>
    have p : Twice a := fun k => ih (d.closed.left m) k
    have q : Twice b := fun k => jh (d.closed.down m (down ..)) k
    intro z i
    have n := Twice.pair p q i
    refine ⟨n,?_⟩
    intro y k
    by_cases t : Thin a
    · exact V.ladderApp t (.inl i) (Twice.member q i) k
    exact d.fixed n k.mem ((Fat.idleTwo t b).dead i.fat).fixed
theorem Shown.last (h : Shown f) (m : Final f) : Final ((ap f S)) := by
  have d := finalBasic
  induction h with
  | s => exact d.one d.root
  | dead p => exact d.fixed m d.root p.fixed
  | extra _ k => exact k .s
  | one => exact d.fixed m d.root (.one _)
  | @two a b _ _ ih jh =>
    have p := ih (d.closed.left m)
    have q := jh (d.closed.down m (down ..))
    rw [expand]
    by_cases i : Light ((ap b S))
    · exact ((shown _).twice p i.bright).1
    exact d.heavy p q i
theorem full (x : Q) : Final x := by
  induction x using Q.ind with
  | b => exact finalBasic.root
  | a f z i j =>
    by_cases l : Light z
    · by_cases s : z = S
      · subst z; exact (shown f).last i
      exact ((shown f).twice i ⟨l,l.fat s⟩).1
    exact finalBasic.heavy i j l
theorem E.eq (h : E x y) : x = y := finalStage.rigid (full x) (full y) h
end Starling.WP
-- WP.Decision
namespace Starling.Level
open WP
theorem limit_iff_join (a b : Term) : Limit a b ↔ Join a b :=
  ⟨fun p => exactJoin (E.base.mpr p).eq,fun j => Frame.incl j⟩
end Starling.Level


namespace Starling.Cert
open Primrec

/- 用自然数作证书。规则的前提只需出现在此前验证过的有限表中。 -/
variable {A B C : Type} [Primcodable A] [Primcodable B] [Primcodable C]
def Semi (P : A → Prop) :=
  ∃ f : A × ℕ → Prop, PrimrecPred f ∧ ∀ a, P a ↔ ∃ n, f (a,n)

theorem pack [Inhabited B] {P : A → Prop} {q : A × B → Prop}
    (h : PrimrecPred q) (e : ∀ a, P a ↔ ∃ b, q (a,b)) : Semi P := by
  refine ⟨_,h.comp (fst.pair (option_getD_default.comp (Primrec.decode.comp snd))),?_⟩
  intro a
  rw [e]
  constructor
  · rintro ⟨b,hb⟩
    exact ⟨Encodable.encode b, by simpa using hb⟩
  rintro ⟨n,hb⟩
  exact ⟨_,hb⟩

theorem Semi.re {P : A → Prop} (p : Semi P) : REPred P := by
  classical
  obtain ⟨f,h,e⟩ := p
  have r : Partrec (fun a => Nat.rfind fun n => Part.some (decide (f (a,n)))) :=
    Partrec.rfind h.decide.to_comp.partrec
  exact r.dom_re.of_eq fun a => Nat.rfind_dom.trans (by simp [e])

theorem Semi.of {P : A → Prop} (h : PrimrecPred P) : Semi P :=
  ⟨_,h.comp (fst (β := ℕ)),fun _ => by simp⟩

theorem Semi.iff {P Q : A → Prop} (h : Semi P) (e : ∀ a, P a ↔ Q a) : Semi Q :=
  (funext fun a => propext (e a) : P = Q) ▸ h

theorem Semi.pre {P : B → Prop} {f : A → B} (h : Semi P) (k : Primrec f) :
    Semi fun a => P (f a) := by
  obtain ⟨g,p,e⟩ := h
  exact ⟨_,p.comp ((k.comp fst).pair snd),fun a => e _⟩

theorem Semi.both {P Q : A → Prop} (p : Semi P) (q : Semi Q) :
    Semi fun a => P a ∧ Q a := by
  obtain ⟨f,h,e⟩ := p
  obtain ⟨g,k,d⟩ := q
  refine pack (B := ℕ × ℕ) ((h.comp (fst.pair (fst.comp snd))).and
    (k.comp (fst.pair (snd.comp snd)))) fun a => ?_
  simp only [e,d]
  exact ⟨fun ⟨⟨i,u⟩,⟨j,v⟩⟩ => ⟨(i,j),u,v⟩, fun ⟨_,u,v⟩ => ⟨⟨_,u⟩,⟨_,v⟩⟩⟩

theorem Semi.either {P Q : A → Prop} (p : Semi P) (q : Semi Q) :
    Semi fun a => P a ∨ Q a := by
  obtain ⟨f,h,e⟩ := p
  obtain ⟨g,k,d⟩ := q
  refine ⟨_,h.or k,fun a => ?_⟩
  simp only [e,d]
  exact exists_or.symm

theorem Semi.ex [Inhabited B] {P : A → B → Prop}
    (h : Semi fun t : A × B => P t.1 t.2) : Semi fun a => ∃ b, P a b := by
  obtain ⟨f,k,e⟩ := h
  refine pack (B := B × ℕ) (k.comp ((fst.pair (fst.comp snd)).pair (snd.comp snd))) fun a => ?_
  constructor
  · rintro ⟨b,hb⟩
    obtain ⟨n,u⟩ := (e (a,b)).mp hb
    exact ⟨(b,n),u⟩
  rintro ⟨⟨b,n⟩,u⟩
  exact ⟨b,(e (a,b)).mpr ⟨n,u⟩⟩

theorem project [Inhabited B] {q : A × B → Prop} (h : Semi q) :
    Semi fun a => ∃ b, q (a,b) :=
  Semi.ex (P := fun a b => q (a,b)) h

theorem memPR : PrimrecRel fun (a : A) l => a ∈ (l : List A) :=
  (Primrec.eq.exists_mem_list.comp snd fst).of_eq fun _ => by simp

theorem subPR : PrimrecRel fun (a b : List A) => a ⊆ b :=
  (memPR.forall_mem_list).of_eq fun _ _ => by simp [List.subset_def]

def Closed (J : List A → A → Prop) (P : A → Prop) :=
  ∀ l x, (∀ y ∈ l, P y) → J l x → P x

/- 每一行列出使用的前提、结论和规则证书。把两个有效推导表连接起来，
   后一张表中的前提仍可用，故所有可枚举结论组成一个对规则封闭的集合。 -/
theorem derive {P : A → Prop} (J : List A → A → Prop)
    (eff : Semi fun p : List A × A => J p.1 p.2)
    (ok : Closed J P) (full : ∀ D, Closed J D → ∀ x, P x → D x) : Semi P := by
  classical
  obtain ⟨f,h,e⟩ := eff
  let I := (List A × A) × ℕ
  let step (l : List A) (i : I) :=
    if i.1.1 ⊆ l ∧ f i then i.1.2 :: l else l
  have ps : Primrec₂ step :=
    Primrec.ite ((subPR.comp (fst.comp (fst.comp snd)) fst).and (h.comp snd))
      (list_cons.comp (snd.comp (fst.comp snd)) fst) fst
  let run (w : List I) := w.foldl step []
  have pr : Primrec run :=
    list_foldl Primrec.id (const []) (h := fun _ t => step t.1 t.2) (Primrec.comp ps snd).to₂
  have ext (l) (w : List I) : l ⊆ w.foldl step l := by
    induction w generalizing l with
    | nil => exact List.Subset.refl _
    | cons a w ih =>
      apply List.Subset.trans _ (ih (step l a))
      unfold step
      split <;> simp
  have mono (w : List I) {l r} (u : l ⊆ (r : List A)) : w.foldl step l ⊆ w.foldl step r := by
    induction w generalizing l r with
    | nil => exact u
    | cons a w ih =>
      apply ih
      unfold step
      split
      · rename_i t
        rw [if_pos ⟨List.Subset.trans t.1 u,t.2⟩]
        exact List.cons_subset_cons _ u
      split
      · exact List.Subset.trans u (List.subset_cons_of_subset _ (List.Subset.refl _))
      exact u
  let D (x : A) := ∃ w, x ∈ run w
  have cover (l : List A) (q : ∀ y ∈ l, D y) : ∃ w, l ⊆ run w := by
    induction l with
    | nil => exact ⟨[],List.nil_subset _⟩
    | cons a l ih =>
      obtain ⟨u,b⟩ := q a (by simp)
      obtain ⟨v,d⟩ := ih fun y m => q y (by simp [m])
      refine ⟨u ++ v,?_⟩
      unfold run
      rw [List.foldl_append,List.cons_subset]
      exact ⟨ext _ _ b,List.Subset.trans d (mono v (List.nil_subset _))⟩
  have closed : Closed J D := by
    intro l x q j
    obtain ⟨w,b⟩ := cover l q
    obtain ⟨n,c⟩ := (e (l,x)).mp j
    refine ⟨w ++ [((l,x),n)],?_⟩
    rw [show run (w ++ [((l,x),n)]) = step (run w) ((l,x),n) by simp [run]]
    simp [step,b,c]
  have sound (w : List I) (l : List A) (q : ∀ y ∈ l, P y) :
      ∀ y ∈ w.foldl step l, P y := by
    induction w generalizing l with
    | nil => exact q
    | cons a w ih =>
      apply ih
      unfold step
      split
      · rename_i u
        exact List.forall_mem_cons.mpr ⟨ok _ _ (fun y m => q y (u.1 m))
          ((e a.1).mpr ⟨a.2,u.2⟩),q⟩
      exact q
  refine pack (B := List I) (memPR.comp fst (pr.comp snd)) fun a =>
    ⟨full D closed a,?_⟩
  rintro ⟨w,b⟩
  exact sound w [] (by simp) a b

/- 项与自然数的双射使应用构造子原始递归。 -/
def num : Term → ℕ
  | s => 0
  | sa a b => (Nat.pair (num a) (num b)).succ
def tree : ℕ → Term
  | 0 => s
  | n+1 => sa (tree n.unpair.1) (tree n.unpair.2)
termination_by n => n
decreasing_by
  · exact Nat.lt_succ_of_le (Nat.unpair_left_le _)
  · exact Nat.lt_succ_of_le (Nat.unpair_right_le _)
theorem tree_num (t) : tree (num t) = t := by
  induction t with
  | S => simp [num,tree]
  | app _ _ a b => simp [num,tree,a,b]
theorem num_tree (n) : num (tree n) = n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simp [num,tree]
    | succ k =>
      rw [tree,num,ih _ (Nat.lt_succ_of_le (Nat.unpair_left_le k)),
        ih _ (Nat.lt_succ_of_le (Nat.unpair_right_le k)),Nat.pair_unpair]

instance termPR : Primcodable STerm := Primcodable.ofEquiv ℕ ⟨num,tree,tree_num,num_tree⟩
theorem appPR : Primrec₂ sa := by
  apply encode_iff.mp
  exact succ.comp (Primrec₂.natPair.comp (Primrec.encode.comp fst) (Primrec.encode.comp snd))


theorem eqS {f g : A → B} (u : Primrec f) (v : Primrec g) : Semi fun a => f a = g a :=
  Semi.of (Primrec.eq.comp u v)
theorem neS {f g : A → B} (u : Primrec f) (v : Primrec g) : Semi fun a => f a ≠ g a :=
  Semi.of (Primrec.eq.comp u v).not
theorem memS {f : A → B} {g : A → List B} (u : Primrec f) (v : Primrec g) :
    Semi fun a => f a ∈ g a := Semi.of (memPR.comp u v)
theorem fstPR {f : A → B × C} (p : Primrec f) : Primrec fun a => (f a).1 := fst.comp p
theorem sndPR {f : A → B × C} (p : Primrec f) : Primrec fun a => (f a).2 := snd.comp p
theorem saPR {f g : A → Term} (p : Primrec f) (q : Primrec g) :
    Primrec fun a => sa (f a) (g a) := appPR.comp p q
theorem consPR {f : A → B} {g : A → List B} (p : Primrec f) (q : Primrec g) :
    Primrec fun a => f a :: g a := list_cons.comp p q
theorem addPR {f g : A → List B} (p : Primrec f) (q : Primrec g) :
    Primrec fun a => f a ++ g a := list_append.comp p q

abbrev TT := Term × Term
def evalRule (l : List TT) (p : TT) :=
  p = (s,s) ∨ (∃ x, p = (sa s x,sa s x)) ∨
  (∃ x y, p = (sa (sa s x) y,sa (sa s x) y)) ∨
  ∃ f z x y, p.1 = sa f z ∧ (f,sa (sa s x) y) ∈ l ∧ (sa (sa x z) (sa y z),p.2) ∈ l

set_option maxHeartbeats 750000 in
theorem ev : Semi fun p : TT => Eval p.1 p.2 := by
  apply derive evalRule
  · unfold evalRule
    exact (Semi.either (eqS snd (Primrec.pair (const s) (const s))) (Semi.either (project (eqS (Primrec.comp snd
      fst) (Primrec.pair (saPR (const s) snd) (saPR (const s) snd)))) (Semi.either (project (project (eqS
      (Primrec.comp snd (fstPR fst)) (Primrec.pair (saPR (saPR (const s) (Primrec.comp snd fst)) snd) (saPR (saPR
      (const s) (Primrec.comp snd fst)) snd))))) (project (project (project (project (Semi.both (eqS (fstPR
      (Primrec.comp snd (fstPR (fstPR (fstPR fst))))) (saPR (Primrec.comp snd (fstPR (fstPR fst))) (Primrec.comp
      snd (fstPR fst)))) (Semi.both (memS (Primrec.pair (Primrec.comp snd (fstPR (fstPR fst))) (saPR (saPR (const
      s) (Primrec.comp snd fst)) snd)) (Primrec.comp fst (fstPR (fstPR (fstPR fst))))) (memS (Primrec.pair (saPR
      (saPR (Primrec.comp snd fst) (Primrec.comp snd (fstPR fst))) (saPR snd (Primrec.comp snd (fstPR fst))))
      (sndPR (Primrec.comp snd (fstPR (fstPR (fstPR fst)))))) (Primrec.comp fst (fstPR (fstPR (fstPR
      fst))))))))))))))
  · rintro l ⟨a,b⟩ h (e|⟨x,e⟩|⟨x,y,e⟩|⟨f,z,x,y,e,m,n⟩)
    · cases e; exact .zero
    · cases e; exact .one _
    · cases e; exact .two _ _
    change a = _ at e
    subst a
    exact .push (h _ m) (h _ n)
  intro D H p e
  obtain ⟨a,b⟩ := p
  change Eval a b at e
  induction e with
  | zero => exact H [] _ (by simp) (.inl rfl)
  | one => exact H [] _ (by simp) (.inr (.inl ⟨_,rfl⟩))
  | two => exact H [] _ (by simp) (.inr (.inr (.inl ⟨_,_,rfl⟩)))
  | @push f x y z u _ _ i j =>
    exact H [(f,sa (sa s x) y),(sa (sa x z) (sa y z),u)] _ (by simp [i,j])
      (.inr (.inr (.inr ⟨f,z,x,y,rfl,by simp,by simp⟩)))

theorem evS {f g : A → Term} (p : Primrec f) (q : Primrec g) :
    Semi fun a => Eval (f a) (g a) := ev.pre (p.pair q)


def redRule (l : List TT) (p : TT) :=
  p.1 = p.2 ∨
  (∃ x y z, p = (sa (sa (sa s x) y) z,sa (sa x z) (sa y z))) ∨
  (∃ f g x y, p = (sa f x,sa g y) ∧ (f,g) ∈ l ∧ (x,y) ∈ l) ∨
  ∃ b, (p.1,b) ∈ l ∧ (b,p.2) ∈ l

set_option maxHeartbeats 750000 in
theorem redS : Semi fun p : TT => Red p.1 p.2 := by
  apply derive redRule
  · unfold redRule
    exact (Semi.either (eqS (fstPR snd) (sndPR snd)) (Semi.either (project (project (project (eqS (Primrec.comp snd
      (fstPR (fstPR fst))) (Primrec.pair (saPR (saPR (saPR (const s) (Primrec.comp snd (fstPR fst))) (Primrec.comp
      snd fst)) snd) (saPR (saPR (Primrec.comp snd (fstPR fst)) snd) (saPR (Primrec.comp snd fst) snd)))))))
      (Semi.either (project (project (project (project (Semi.both (eqS (Primrec.comp snd (fstPR (fstPR (fstPR
      fst)))) (Primrec.pair (saPR (Primrec.comp snd (fstPR (fstPR fst))) (Primrec.comp snd fst)) (saPR
      (Primrec.comp snd (fstPR fst)) snd))) (Semi.both (memS (Primrec.pair (Primrec.comp snd (fstPR (fstPR fst)))
      (Primrec.comp snd (fstPR fst))) (Primrec.comp fst (fstPR (fstPR (fstPR fst))))) (memS (Primrec.pair
      (Primrec.comp snd fst) snd) (Primrec.comp fst (fstPR (fstPR (fstPR fst))))))))))) (project (Semi.both (memS
      (Primrec.pair (fstPR (Primrec.comp snd fst)) snd) (Primrec.comp fst fst)) (memS (Primrec.pair snd (sndPR
      (Primrec.comp snd fst))) (Primrec.comp fst fst)))))))
  · rintro l ⟨a,b⟩ h (e|⟨x,y,z,e⟩|⟨f,g,x,y,e,m,n⟩|⟨u,m,n⟩)
    · change a = b at e
      subst b
      exact .refl _
    · cases e; exact .single (.base ..)
    · cases e; exact Red.app (h _ m) (h _ n)
    exact Red.trans (h (a,u) m) (h (u,b) n)
  intro D H p e
  have r (a) : D (a,a) := H [] _ (by simp) (.inl rfl)
  have mul {a b x y} (h : D (a,b)) (k : D (x,y)) : D (sa a x,sa b y) :=
    H [(a,b),(x,y)] _ (by simp [h,k]) (.inr (.inr (.inl ⟨_,_,_,_,rfl,by simp,by simp⟩)))
  have step {a b} (h : Step a b) : D (a,b) := by
    induction h with
    | base => exact H [] _ (by simp) (.inr (.inl ⟨_,_,_,rfl⟩))
    | left _ _ i => exact mul i (r _)
    | right _ _ i => exact mul (r _) i
  obtain ⟨a,b⟩ := p
  change Red a b at e
  induction e with
  | refl => exact r _
  | @cons a b c u _ i =>
    exact H [(a,b),(b,c)] _ (by simp [step u,i]) (.inr (.inr (.inr ⟨b,by simp,by simp⟩)))

theorem reduces {f g : A → Term} (p : Primrec f) (q : Primrec g) :
    Semi fun a => Red (f a) (g a) := redS.pre (p.pair q)

theorem positive {f g : A → Term} (p : Primrec f) (q : Primrec g) :
    Semi fun a => Join (f a) (g a) := by
  unfold Join
  apply Semi.ex
  exact (reduces (p.comp fst) snd).both (reduces (q.comp fst) snd)


theorem numPR : Primrec num := Primrec.encode
theorem treePR : Primrec tree := encode_iff.mp (Primrec.id.of_eq fun n => (num_tree n).symm)

def kids (a : Term) : TT :=
  let p := (num a).pred.unpair
  (tree p.1,tree p.2)
theorem kidsPR : Primrec kids :=
  let p := unpair.comp (pred.comp numPR)
  (treePR.comp (fst.comp p)).pair (treePR.comp (snd.comp p))
theorem kids_sa (a b) : kids (sa a b) = (a,b) := by simp [kids,num,tree_num]

theorem foldPR [Inhabited B] (f : Term → B) (g : TT × (B × B) → B)
    (h : Primrec g) (e : ∀ a b, f (sa a b) = g ((a,b),f a,f b)) : Primrec f := by
  let next (l : List B) :=
    let p := l.length.pred.unpair
    if l.length = 0 then f s else
      g ((tree p.1,tree p.2),l.getD p.1 default,l.getD p.2 default)
  have pn : Primrec next := by
    have t := unpair.comp (pred.comp (list_length (α := B)))
    have i := fst.comp t
    have j := snd.comp t
    exact Primrec.ite (Primrec.eq.comp list_length (const 0)) (const _)
      (h.comp (((treePR.comp i).pair (treePR.comp j)).pair
        (((list_getD default).comp Primrec.id i).pair ((list_getD default).comp Primrec.id j))))
  have r : Primrec₂ fun (_ : Unit) n => f (tree n) := by
    apply nat_strong_rec _ (g := fun _ l => some (next l)) (option_some.comp (pn.comp snd))
    intro _ n
    cases n with
    | zero => simp [next,tree]
    | succ k =>
      have a := Nat.lt_succ_of_le (Nat.unpair_left_le k)
      have b := Nat.lt_succ_of_le (Nat.unpair_right_le k)
      simp [next,List.getD,a,b,tree,e]
  exact (r.comp (const ()) numPR).of_eq fun a => by rw [tree_num]

theorem towerPR : PrimrecPred Tower := by
  apply primrecPred_iff_primrec_decide.mpr
  apply foldPR _ (fun t => decide (t.1.1 = s) && t.2.2)
    (Primrec.and.comp (Primrec.eq.comp (fst.comp fst) (const s)).decide (snd.comp snd))
  intro a b
  simp [tower_app]

theorem twoPR : PrimrecPred TwoS := by
  apply primrecPred_iff_primrec_decide.mpr
  apply foldPR _ (fun t => decide (t.1.1 = Iₛ) || (decide (t.1.2 = s) && t.2.1))
    (Primrec.or.comp (Primrec.eq.comp (fst.comp fst) (const Iₛ)).decide
      (Primrec.and.comp (Primrec.eq.comp (snd.comp fst) (const s)).decide (fst.comp snd)))
  intro a b
  simp [twoS_app]

theorem testPR (n) : Primrec₂ (readyTest n) := by
  have b : PrimrecPred Basic := towerPR.or twoPR
  induction n with
  | zero => exact b.decide.comp fst
  | succ n ih =>
    let key (t : TT) := (kids (kids t.1).1).2
    have k : Primrec key := snd.comp (kidsPR.comp (fst.comp (kidsPR.comp fst)))
    have q := Primrec.ite (Primrec.eq.comp (fst (β := Term))
      (saPR (saPR (const s) k) (const s)))
      (Primrec.or.comp (b.decide.comp fst) (ih.comp (saPR k snd) (saPR (const s) snd)))
      (b.decide.comp fst)
    apply q.of_eq
    rintro ⟨f,z⟩
    by_cases m : ∃ a, f = sa (sa s a) s
    · obtain ⟨a,rfl⟩ := m
      simp [key,kids_sa,readyTest]
    have d : ∀ a, f ≠ sa (sa s a) s := fun a r => m ⟨a,r⟩
    simp [d,readyTest]

theorem nrS {f g : A → Term} (p : Primrec f) (q : Primrec g) :
    Semi fun a => ¬ Ready (sa (f a) (g a)) := by
  apply Semi.of
  apply PrimrecPred.not
  refine (((towerPR.comp q).and (Primrec.eq.comp ((testPR 2).comp p q) (const true))).or
    ((towerPR.comp q).not.and (towerPR.comp p))).of_eq fun a => ?_
  by_cases k : Tower (g a)
  · simp [k,readyTest_iff k (show (∀ x, f a ≠ sa (sa s x) s) ∨
      1 ≤ 2 ∧ g a ≠ s ∨ 2 ≤ 2 from .inr (.inr le_rfl))]
  · simp [k,ready_wide k]


def deadRule (l : List Term) (t : Term) :=
  ∃ f z, t = sa f z ∧ (f ∈ l ∨
    (∃ a, f = sa (sa s a) s ∧ sa (sa a z) (sa s z) ∈ l) ∨
    ∃ x y, Eval f (sa (sa s x) y) ∧ y ≠ s ∧ ¬Ready (sa x z))

theorem extendDead {D} (H : Closed deadRule D) {f z : Term}
    (guarded : ∀ a, f ≠ sa (sa s a) s) (k : ¬HasHead (sa f z))
    (ih : ¬HasHead f → D f) : D (sa f z) := by
  by_cases h : HasHead f
  · obtain ⟨_,e⟩ := h
    rcases e.form with rfl|⟨_,rfl⟩|⟨x,y,rfl⟩
    · rw [e.zero_eq] at k; exact (k ⟨_,.one _⟩).elim
    · rw [e.one_eq] at k; exact (k ⟨_,.two _ _⟩).elim
    have d : y ≠ s := by intro q; subst y; exact guarded x (last_s e)
    exact H [] _ (by simp) ⟨_,_,rfl,.inr (.inr ⟨x,y,e,d,
      fun i => k ((has_push e z).mpr ((has_wide (wide_of_ne d _)).mpr i))⟩)⟩
  exact H [f] _ (by simp [ih h]) ⟨_,_,rfl,.inl (by simp)⟩

theorem deadFull {D} (H : Closed deadRule D) (t : Term) (h : ¬HasHead t) : D t := by
  match t with
  | s => exact (h ⟨_,.zero⟩).elim
  | sa f z =>
    by_cases d : ∃ a, f = sa (sa s a) s
    · obtain ⟨a,rfl⟩ := d
      have k := mt (has_push (.two a s) z).mpr h
      have i : D (sa (sa a z) (sa s z)) := by
        by_cases q : z = s
        · subst z; exact deadFull H _ k
        exact extendDead H (by simp [q]) k (deadFull H _)
      exact H [_] _ (by simpa using i) ⟨_,_,rfl,.inr (.inl ⟨a,rfl,by simp⟩)⟩
    exact extendDead H (fun a p => d ⟨a,p⟩) h (deadFull H _)
termination_by (size t,debt t)
decreasing_by
  all_goals subst_vars
  all_goals first
    | apply Prod.Lex.left; simp only [size]; have := size_pos z; omega
    | have eq : size (sa (sa (sa s a) s) s) = size (sa (sa a s) (sa s s)) := by simp [size]; omega
      rw [eq]
      exact Prod.Lex.right _ (Step.debt (.base a s s) eq)

set_option maxHeartbeats 750000 in
theorem dead : Semi fun t => ¬ HasHead t := by
  apply derive deadRule
  · unfold deadRule
    exact (project (project (Semi.both (eqS (Primrec.comp snd (fstPR fst)) (saPR (Primrec.comp snd fst) snd)) (Semi.either (memS (Primrec.comp snd fst) (Primrec.comp fst (fstPR fst))) (Semi.either (project (Semi.both (eqS (Primrec.comp snd (fstPR fst)) (saPR (saPR (const s) snd) (const s))) (memS (saPR (saPR snd (Primrec.comp snd fst)) (saPR (const s) (Primrec.comp snd fst))) (Primrec.comp fst (fstPR (fstPR fst)))))) (project (project (Semi.both (evS (Primrec.comp snd (fstPR (fstPR fst))) (saPR (saPR (const s) (Primrec.comp snd fst)) snd)) (Semi.both (neS snd (const s)) (nrS (Primrec.comp snd fst) (Primrec.comp snd (fstPR fst))))))))))))
  · rintro l _ h ⟨f,z,rfl,m|⟨a,rfl,m⟩|⟨x,y,e,d,k⟩⟩ q
    · exact h _ m q.left
    · exact h _ m ((has_push (.two a s) z).mp q)
    exact k ((has_wide (wide_of_ne d z)).mp ((has_push e z).mp q))
  exact fun _ H => deadFull H

open BT

theorem deadS {f : A → Term} (p : Primrec f) : Semi fun a => ¬HasHead (f a) := dead.pre p
theorem headS {f : A → Term} (p : Primrec f) : Semi fun a => HasHead (f a) := by
  unfold HasHead
  apply Semi.ex
  exact evS (p.comp fst) snd

def twinRule (l : List TT) (p : TT) :=
  p = (s,s) ∨ (¬HasHead p.1 ∧ ¬HasHead p.2) ∨
  ∃ a b c d, p = (sa a c,sa b d) ∧ (a,b) ∈ l ∧ (c,d) ∈ l

set_option maxHeartbeats 750000 in
theorem twins : Semi fun p : TT => Twin p.1 p.2 := by
  apply derive twinRule
  · unfold twinRule
    exact (Semi.either (eqS snd (Primrec.pair (const s) (const s))) (Semi.either (Semi.both (deadS (fstPR snd))
      (deadS (sndPR snd))) (project (project (project (project (Semi.both (eqS (Primrec.comp snd (fstPR (fstPR
      (fstPR fst)))) (Primrec.pair (saPR (Primrec.comp snd (fstPR (fstPR fst))) (Primrec.comp snd fst)) (saPR
      (Primrec.comp snd (fstPR fst)) snd))) (Semi.both (memS (Primrec.pair (Primrec.comp snd (fstPR (fstPR fst)))
      (Primrec.comp snd (fstPR fst))) (Primrec.comp fst (fstPR (fstPR (fstPR fst))))) (memS (Primrec.pair
      (Primrec.comp snd fst) snd) (Primrec.comp fst (fstPR (fstPR (fstPR fst)))))))))))))
  · rintro l ⟨a,b⟩ h (e|⟨u,v⟩|⟨_,_,_,_,e,m,n⟩)
    · cases e; exact .leaf
    · exact .dead u v
    cases e; exact .app (h _ m) (h _ n)
  rintro D H ⟨a,b⟩ h
  change Twin a b at h
  induction h with
  | leaf => exact H [] _ (by simp) (.inl rfl)
  | dead p q => exact H [] _ (by simp) (.inr (.inl ⟨p,q⟩))
  | @app a b c d _ _ i j =>
    exact H [(a,b),(c,d)] _ (by simp [i,j]) (.inr (.inr ⟨_,_,_,_,rfl,by simp,by simp⟩))

theorem sameS {f g : A → Term} (p : Primrec f) (q : Primrec g) :
    Semi fun a => Same (f a) (g a) := by
  suffices Semi (fun a => Sensible (f a) (g a)) from this.iff fun _ => same_iff_sensible.symm
  unfold Sensible
  apply Semi.ex
  apply Semi.ex
  exact (reduces (p.comp (fstPR fst)) (sndPR fst)).both
    ((reduces (q.comp (fstPR fst)) snd).both (twins.pre ((sndPR fst).pair snd)))

def diffRule (l : List TT) (p : TT) :=
  (p.2,p.1) ∈ l ∨
  (¬HasHead p.1 ∧ HasHead p.2) ∨
  (p.1 = s ∧ p.2 ≠ s) ∨
  (∃ a f z, p = (sa s a,sa f z) ∧ f ≠ s) ∨
  (∃ a b, p = (sa s a,sa s b) ∧ (a,b) ∈ l) ∨
  ∃ x y u v, Eval p.1 (sa (sa s x) y) ∧ Eval p.2 (sa (sa s u) v) ∧
    ((x,u) ∈ l ∨ (y,v) ∈ l)

theorem diffSound : Closed diffRule (fun p => ¬Same p.1 p.2) := by
  rintro l ⟨a,b⟩ h (m|⟨d,q⟩|⟨k,n⟩|⟨x,f,z,k,n⟩|⟨x,y,k,m⟩|⟨x,y,u,v,e,g,m⟩) t
  · exact h _ m t.symm
  · exact t.dead d q
  · change a = s at k; subst a; exact n t.zero
  · cases k
    obtain ⟨_,j,_⟩ := t.one
    exact n (STerm.app.inj j).1
  · cases k
    obtain ⟨_,j,i⟩ := t.one
    cases j; exact h _ m i
  rcases m with k|k
  · exact h _ k (t.parts e g).1
  exact h _ k (t.parts e g).2

theorem diffFull {D} (H : Closed diffRule D) (n : ℕ) (a b : Term)
    (h : observe n a ≠ observe n b) : D (a,b) := by
  have flip {a b : Term} (r : D (a,b)) : D (b,a) :=
    H [(a,b)] _ (by simp [r]) (.inl (by simp))
  have dh {a b} (u : ¬HasHead a) (v : HasHead b) : D (a,b) :=
    H [] _ (by simp) (.inr (.inl ⟨u,v⟩))
  have z {b} (u : b ≠ s) : D (s,b) :=
    H [] _ (by simp) (.inr (.inr (.inl ⟨rfl,u⟩)))
  have ot (x) {b u v} (e : Eval b (sa (sa s u) v)) : D (sa s x,b) := by
    cases b with
    | S => cases e
    | app f w =>
      have m : f ≠ s := by intro i; subst f; cases e.one_inv
      exact H [] _ (by simp) (.inr (.inr (.inr (.inl ⟨_,_,_,rfl,m⟩))))
  induction n generalizing a b with
  | zero => exact (h rfl).elim
  | succ n ih =>
    rcases casesHead a with d|rfl|⟨x,rfl⟩|⟨x,y,e⟩
    · by_cases k : HasHead b
      · exact dh d k
      exact (h (by simp [observe,crown_dead d,crown_dead k])).elim
    · exact z (by rintro rfl; exact h rfl)
    · rcases casesHead b with k|rfl|⟨u,rfl⟩|⟨u,v,g⟩
      · exact flip (dh k ⟨_,.one _⟩)
      · exact flip (z (by simp))
      · have j := ih x u (fun r => h (by simp [observe,crown_one,r]))
        exact H [(x,u)] _ (by simp [j]) (.inr (.inr (.inr (.inr (.inl ⟨_,_,rfl,by simp⟩)))))
      exact ot x g
    rcases casesHead b with k|rfl|⟨u,rfl⟩|⟨u,v,g⟩
    · exact flip (dh k ⟨_,e⟩)
    · exact flip (z (by rintro rfl; cases e))
    · exact flip (ot u e)
    have r : D (x,u) ∨ D (y,v) := by
      by_cases k : observe n x = observe n u
      · exact .inr (ih y v (fun t => h (by simp [observe,crown_two e,crown_two g,k,t])))
      exact .inl (ih x u k)
    rcases r with r|r
    · exact H [(x,u)] _ (by simp [r]) (.inr (.inr (.inr (.inr (.inr ⟨_,_,_,_,e,g,.inl (by simp)⟩)))))
    exact H [(y,v)] _ (by simp [r]) (.inr (.inr (.inr (.inr (.inr ⟨_,_,_,_,e,g,.inr (by simp)⟩)))))


set_option maxHeartbeats 750000 in
theorem diff : Semi fun p : TT => ¬Same p.1 p.2 := by
  apply derive diffRule
  · unfold diffRule
    exact (Semi.either (memS (Primrec.pair (sndPR snd) (fstPR snd)) fst) (Semi.either (Semi.both (deadS (fstPR
      snd)) (headS (sndPR snd))) (Semi.either (Semi.both (eqS (fstPR snd) (const s)) (neS (sndPR snd) (const s)))
      (Semi.either (project (project (project (Semi.both (eqS (Primrec.comp snd (fstPR (fstPR fst))) (Primrec.pair
      (saPR (const s) (Primrec.comp snd (fstPR fst))) (saPR (Primrec.comp snd fst) snd))) (neS (Primrec.comp snd
      fst) (const s)))))) (Semi.either (project (project (Semi.both (eqS (Primrec.comp snd (fstPR fst))
      (Primrec.pair (saPR (const s) (Primrec.comp snd fst)) (saPR (const s) snd))) (memS (Primrec.pair
      (Primrec.comp snd fst) snd) (Primrec.comp fst (fstPR fst)))))) (project (project (project (project (Semi.both
      (evS (fstPR (Primrec.comp snd (fstPR (fstPR (fstPR fst))))) (saPR (saPR (const s) (Primrec.comp snd (fstPR
      (fstPR fst)))) (Primrec.comp snd (fstPR fst)))) (Semi.both (evS (sndPR (Primrec.comp snd (fstPR (fstPR (fstPR
      fst))))) (saPR (saPR (const s) (Primrec.comp snd fst)) snd)) (Semi.either (memS (Primrec.pair (Primrec.comp
      snd (fstPR (fstPR fst))) (Primrec.comp snd fst)) (Primrec.comp fst (fstPR (fstPR (fstPR fst))))) (memS
      (Primrec.pair (Primrec.comp snd (fstPR fst)) snd) (Primrec.comp fst (fstPR (fstPR (fstPR fst)))))))))))))))))
  · exact diffSound
  rintro D H ⟨a,b⟩ k
  obtain ⟨n,h⟩ := not_forall.mp k
  exact diffFull H n a b h

theorem diffS {f g : A → Term} (p : Primrec f) (q : Primrec g) :
    Semi fun a => ¬Same (f a) (g a) := diff.pre (p.pair q)


open Ray Trail
theorem spineS {f : A → Term} (u : Primrec f) : Primrec fun a => spine (f a) :=
  (foldPR spine (fun t => t.2.2 ++ [t.1])
    (addPR (sndPR snd) (consPR fst (const []))) (fun _ _ => rfl)).comp u

theorem stableS {f : A → Term} (u : Primrec f) : Semi fun a => Stable (f a) := by
  have one : Semi fun a => ∃ b, f a = sa s b := by
    apply Semi.ex
    exact eqS (u.comp fst) (saPR (const s) snd)
  refine ((deadS u).either ((eqS u (const s)).either one)).iff fun a => ?_
  constructor
  · rintro (d|e|⟨b,e⟩)
    · exact fun _ _ h => d ⟨_,h⟩
    · rw [e]; intro _ _ h; cases h
    rw [e]; intro _ _ h; cases h.one_inv
  intro h
  rcases casesHead (f a) with d|d|d|⟨_,_,e⟩
  · exact .inl d
  · exact .inr (.inl d)
  · exact .inr (.inr d)
  exact (h _ _ e).elim

theorem genG : Primrec G := by
  refine (nat_rec₁ (f := fun _ t => sa Iₛ t) (G 0) (saPR (const Iₛ) snd)).of_eq ?_
  intro n
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (sa Iₛ) ih
theorem zS {f g : A → ℕ} (p : Primrec f) (q : Primrec g) :
    Primrec fun a => Z (f a) (g a) := saPR (genG.comp p) (genG.comp q)

def IsInf (f : Term) (b : Bool) := (clock f).infinite = b
def rayRule (l : List (Term × Bool)) (p : Term × Bool) :=
  (Stable p.1 ∧ p.2 = false) ∨ (∃ i j, p = (Z i j,true)) ∨
  ∃ x y, Eval p.1 (sa (sa s x) y) ∧ (y,p.2) ∈ l

set_option maxHeartbeats 750000 in
theorem rayS : Semi fun p : Term × Bool => IsInf p.1 p.2 := by
  apply derive rayRule
  · unfold rayRule
    exact (Semi.either (Semi.both (stableS (fstPR snd)) (eqS (sndPR snd) (const false))) (Semi.either (project
      (project (eqS (Primrec.comp snd (fstPR fst)) (Primrec.pair (zS (Primrec.comp snd fst) snd) (const true)))))
      (project (project (Semi.both (evS (fstPR (Primrec.comp snd (fstPR fst))) (saPR (saPR (const s) (Primrec.comp
      snd fst)) snd)) (memS (Primrec.pair snd (sndPR (Primrec.comp snd (fstPR fst)))) (Primrec.comp fst (fstPR
      fst))))))))
  · rintro l ⟨f,b⟩ h (⟨k,e⟩|⟨i,j,e⟩|⟨x,y,e,m⟩)
    · change (clock f).infinite = b
      rw [(clock_stop k).1]; exact e.symm
    · cases e
      change (clock (Z i j)).infinite = true
      rw [(clock_seed _ _).1]; rfl
    change (clock f).infinite = b
    rw [(clock_step e).1]
    exact h (y,b) m
  rintro D H ⟨f,b⟩ e
  change (clock f).infinite = b at e
  subst b
  induction settles f with
  | stop k => exact H [] _ (by simp) (.inl ⟨k,congrArg Clock.infinite (clock_stop k).1⟩)
  | seed i j => rw [(clock_seed i j).1]; exact H [] _ (by simp) (.inr (.inl ⟨i,j,rfl⟩))
  | @more t x y e _ ih =>
    rw [(clock_step e).1]
    exact H [(y,(clock y).infinite)] _ (by simp [ih]) (.inr (.inr ⟨x,y,e,by simp [Clock.up]⟩))

theorem infS {f : A → Term} {g : A → Bool} (p : Primrec f) (q : Primrec g) :
    Semi fun a => IsInf (f a) (g a) := rayS.pre (p.pair q)


open Level
/- 负证书只需指出一条失败分支。每次分裂都保持 Match，
   因而证书无需记载选择分裂方向时用到的整数时钟。 -/
abbrev Rows := Trail × Trail
def Clash (f g : Term) :=
  (IsInf f false ∧ IsInf g true) ∨ (Stable f ∧ Stable g ∧ ¬Same f g)
theorem clashS {f g : A → Term} (p : Primrec f) (q : Primrec g) :
    Semi fun a => Clash (f a) (g a) :=
  ((infS p (const false)).both (infS q (const true))).either
    ((stableS p).both ((stableS q).both (diffS p q)))

def badRule (l : List Rows) (p : Rows) :=
  (p.2,p.1) ∈ l ∨ (p.1 = [] ∧ p.2 ≠ []) ∨
  (∃ a b, p = (spine a,spine b) ∧ ¬Same a b) ∨
  (∃ f z r x y, p.1 = (f,z)::r ∧ Eval f (sa (sa s x) y) ∧
    ((y,z)::(sa x z,sa y z)::r,p.2) ∈ l) ∨
  ∃ f z r g w t, p = ((f,z)::r,(g,w)::t) ∧
    (Clash f g ∨ (spine z,spine w) ∈ l ∨
      (Same f g ∧ ((spine f,spine g) ∈ l ∨ (r,t) ∈ l)))

set_option maxHeartbeats 1500000 in
theorem badEff : Semi fun p : List Rows × Rows => badRule p.1 p.2 := by
  · unfold badRule
    exact (Semi.either (memS (Primrec.pair (sndPR snd) (fstPR snd)) fst) (Semi.either (Semi.both (eqS (fstPR snd)
      (const [])) (neS (sndPR snd) (const []))) (Semi.either (project (project (Semi.both (eqS (Primrec.comp snd
      (fstPR fst)) (Primrec.pair (spineS (Primrec.comp snd fst)) (spineS snd))) (diffS (Primrec.comp snd fst)
      snd)))) (Semi.either (project (project (project (project (project (Semi.both (eqS (fstPR (Primrec.comp snd
      (fstPR (fstPR (fstPR (fstPR fst)))))) (consPR (Primrec.pair (Primrec.comp snd (fstPR (fstPR (fstPR fst))))
      (Primrec.comp snd (fstPR (fstPR fst)))) (Primrec.comp snd (fstPR fst)))) (Semi.both (evS (Primrec.comp snd
      (fstPR (fstPR (fstPR fst)))) (saPR (saPR (const s) (Primrec.comp snd fst)) snd)) (memS (Primrec.pair (consPR
      (Primrec.pair snd (Primrec.comp snd (fstPR (fstPR fst)))) (consPR (Primrec.pair (saPR (Primrec.comp snd fst)
      (Primrec.comp snd (fstPR (fstPR fst)))) (saPR snd (Primrec.comp snd (fstPR (fstPR fst))))) (Primrec.comp snd
      (fstPR fst)))) (sndPR (Primrec.comp snd (fstPR (fstPR (fstPR (fstPR fst))))))) (Primrec.comp fst (fstPR
      (fstPR (fstPR (fstPR fst))))))))))))) (project (project (project (project (project (project (Semi.both (eqS
      (Primrec.comp snd (fstPR (fstPR (fstPR (fstPR (fstPR fst)))))) (Primrec.pair (consPR (Primrec.pair
      (Primrec.comp snd (fstPR (fstPR (fstPR (fstPR fst))))) (Primrec.comp snd (fstPR (fstPR (fstPR fst)))))
      (Primrec.comp snd (fstPR (fstPR fst)))) (consPR (Primrec.pair (Primrec.comp snd (fstPR fst)) (Primrec.comp
      snd fst)) snd))) (Semi.either (clashS (Primrec.comp snd (fstPR (fstPR (fstPR (fstPR fst))))) (Primrec.comp
      snd (fstPR fst))) (Semi.either (memS (Primrec.pair (spineS (Primrec.comp snd (fstPR (fstPR (fstPR fst)))))
      (spineS (Primrec.comp snd fst))) (Primrec.comp fst (fstPR (fstPR (fstPR (fstPR (fstPR fst))))))) (Semi.both
      (sameS (Primrec.comp snd (fstPR (fstPR (fstPR (fstPR fst))))) (Primrec.comp snd (fstPR fst))) (Semi.either
      (memS (Primrec.pair (spineS (Primrec.comp snd (fstPR (fstPR (fstPR (fstPR fst)))))) (spineS (Primrec.comp snd
      (fstPR fst)))) (Primrec.comp fst (fstPR (fstPR (fstPR (fstPR (fstPR fst))))))) (memS (Primrec.pair
      (Primrec.comp snd (fstPR (fstPR fst))) snd) (Primrec.comp fst (fstPR (fstPR (fstPR (fstPR (fstPR
      fst))))))))))))))))))))))

theorem badSound : Closed badRule (fun p => ¬ Match Join p.1 p.2) := by
  rintro l ⟨a,b⟩ h (m|⟨e,d⟩|⟨u,v,e,n⟩|⟨f,z,r,x,y,e,k,m⟩|⟨f,z,r,g,w,t,e,c⟩) j
  · exact h (b,a) m j.sym
  · change a = [] at e
    subst a
    cases b with
    | nil => exact d rfl
    | cons p b => cases p; exact Match.endClash j
  · cases e
    exact n (sensible_same (Next.down (R := Join) (a := u) (b := v) j).sensible)
  · change a = _ at e
    subst a
    exact h _ m ((Match.shift k).mp j)
  cases e
  change Match Join ((f,z)::r) ((g,w)::t) at j
  rcases c with (⟨u,v⟩|⟨u,v,n⟩)|m|⟨sfg,m|m⟩
  · exact Bool.false_ne_true ((Eq.symm u).trans (j.clocks.trans v))
  · obtain ⟨_,p,q⟩ := j.seen u
    cases p with
    | refl => exact n q.symm
    | cons k => exact v _ _ k
  · exact h (spine z,spine w) m (Next.incl j.base.1)
  · exact h (spine f,spine g) m (Next.incl (j.take sfg).1)
  exact h (r,t) m (j.take sfg).2.2

theorem endsClash {f g} (p : Prior f g) (k : Stable f) : Clash f g := by
  obtain ⟨_,_,a,b,c,d⟩ := paths_end p.1
  cases a with
  | cons e => exact (k _ _ e).elim
  | refl =>
    have u := p.2.1
    have v := clock_path b
    cases v.2.2 (by omega)
    rcases c with ⟨_,r⟩|rfl
    · exact .inr ⟨k,r,p.2.2⟩
    exact (p.2.2 (.refl _)).elim

variable {D : Rows → Prop}
theorem swapBad (H : Closed badRule D) {a b} (k : D (a,b)) : D (b,a) :=
  H [(a,b)] _ (by simp [k]) (.inl (by simp))
theorem splitBad (H : Closed badRule D) {f z r b x y} (e : Eval f (sa (sa s x) y))
    (k : D ((y,z)::(sa x z,sa y z)::r,b)) : D ((f,z)::r,b) :=
  H [((y,z)::(sa x z,sa y z)::r,b)] _ (by simp [k])
    (.inr (.inr (.inr (.inl ⟨f,z,r,x,y,rfl,e,by simp⟩))))
theorem pairBad (H : Closed badRule D) {f z r g w t}
    (k : Clash f g ∨ D (spine z,spine w) ∨
      (Same f g ∧ (D (spine f,spine g) ∨ D (r,t)))) :
    D ((f,z)::r,(g,w)::t) := by
  rcases k with d|d|⟨i,j|j⟩
  · exact H [] _ (by simp) (.inr (.inr (.inr (.inr ⟨_,_,_,_,_,_,rfl,.inl d⟩))))
  · exact H [(spine z,spine w)] _ (by simp [d])
      (.inr (.inr (.inr (.inr ⟨_,_,_,_,_,_,rfl,.inr (.inl (by simp))⟩))))
  · exact H [(spine f,spine g)] _ (by simp [j])
      (.inr (.inr (.inr (.inr ⟨_,_,_,_,_,_,rfl,.inr (.inr ⟨i,.inl (by simp)⟩)⟩))))
  exact H [(r,t)] _ (by simp [j])
    (.inr (.inr (.inr (.inr ⟨_,_,_,_,_,_,rfl,.inr (.inr ⟨i,.inr (by simp)⟩)⟩))))

/- 给定 R 的反证书，沿良基的 Row.Run 归纳，得到 Match R 的反证书。
   在可对齐的边上分别检查底项、系数和剩余部分。 -/
theorem failRow (H : Closed badRule D) {R : Level.Rel} [Level.Frame R]
    (bad : ∀ a b, ¬ R a b → D (spine a,spine b)) (p : Rows)
    (k : ¬ Match R p.1 p.2) : D p := by
  induction p using Row.run_wf.induction with
  | h p ih =>
    obtain ⟨l,r⟩ := p
    change ¬Match R l r at k
    match l,r with
    | [],[] => exact (k (.refl _)).elim
    | [],_::_ => exact H [] _ (by simp) (.inr (.inl ⟨rfl,by simp⟩))
    | _::_,[] => exact swapBad H (H [] _ (by simp) (.inr (.inl ⟨rfl,by simp⟩)))
    | (f,z)::xs,(g,w)::ys =>
      by_cases c : (clock f).infinite = (clock g).infinite
      · by_cases u : Same f g
        · by_cases i : R z w
          · by_cases j : R f g
            · have b := ih _ (Row.Run.take u (Level.Frame.same i))
                (fun t => k ((Match.edge j i).append t))
              exact pairBad H (.inr (.inr ⟨u,.inr b⟩))
            exact pairBad H (.inr (.inr ⟨u,.inl (bad _ _ j)⟩))
          exact pairBad H (.inr (.inl (bad _ _ i)))
        by_cases d : (clock g).time ≤ (clock f).time
        · have q : Prior f g := ⟨c,d,u⟩
          cases peek f with
          | fixed v => exact pairBad H (.inl (endsClash q v))
          | two x y e => exact splitBad H e (ih _ (Row.Run.left q e) (fun t => k ((Match.shift e).mpr t)))
        have q : Prior g f := ⟨c.symm,by omega,fun j => u j.symm⟩
        cases peek g with
        | fixed v => exact swapBad H (pairBad H (.inl (endsClash q v)))
        | two x y e =>
          apply swapBad H
          apply splitBad H e
          apply swapBad H
          exact ih _ (Row.Run.right q e) fun t => k ((Match.shift e).mpr (Match.sym t)).sym
      cases a : (clock f).infinite <;> cases b : (clock g).infinite
      · exact (c (a.trans b.symm)).elim
      · exact pairBad H (.inl (.inl ⟨a,b⟩))
      · exact swapBad H (pairBad H (.inl (.inl ⟨b,a⟩)))
      exact (c (a.trans b.symm)).elim

theorem notRows : Semi fun p : Rows => ¬ Match Join p.1 p.2 := by
  apply derive badRule badEff badSound
  intro D H
  have layer (n) (a b) (k : ¬ At n a b) : D (spine a,spine b) := by
    induction n generalizing a b with
    | zero => exact H [] _ (by simp) (.inr (.inr (.inl ⟨a,b,rfl,k⟩)))
    | succ n ih => exact failRow H (R := At n) ih _ k
  apply failRow H (R := Join)
  intro a b k
  obtain ⟨n,t⟩ := not_forall.mp (mt (limit_iff_join a b).mp k)
  exact layer n a b t

theorem negative {f g : A → Term} (p : Primrec f) (q : Primrec g) :
    Semi fun a => ¬Join (f a) (g a) :=
  (notRows.pre ((spineS p).pair (spineS q))).iff fun _ =>
    not_congr ⟨fun h => Next.down (R := Join) h,Next.incl⟩


open OMA.S_s_combinator_word_problem (Code Conv)
theorem redConv {a b} (p : Red a b) : Conv a b := by
  induction p with
  | refl => exact .refl _
  | cons k _ ih => exact .trans _ _ _ (.rel _ _ k) ih
theorem convJoin (a b) : Conv a b ↔ Join a b := by
  constructor
  · intro h
    induction h with
    | rel _ _ p => exact (Red.single p).join
    | refl => exact .refl _
    | symm _ _ _ h => exact h.symm
    | trans _ _ _ _ _ h k => exact h.trans k
  rintro ⟨_,u,v⟩
  exact .trans _ _ _ (redConv u) (.symm _ _ (redConv v))

/- 从右向左处理前缀码。操作数不足时失败，结束时恰好剩一个项才接受。 -/
abbrev Bits := List Bool
abbrev Stack := List Term
def popTwo : Stack → Option Stack
  | a :: b :: l => some (sa a b :: l)
  | _ => none
def process (b : Bool) (q : Option Stack) : Option Stack :=
  bif b then q.bind popTwo else q.map (s :: ·)
def readBits (xs : Bits) := xs.foldr process (some [])
def onlyOne : Stack → Option Term
  | [a] => some a
  | _ => none
def parse (xs : Bits) := (readBits xs).bind onlyOne

theorem popPR : Primrec popTwo := by
  have inner : Primrec fun p : Term × Stack =>
      List.casesOn (motive := fun _ => Option Stack) p.2 (none : Option Stack) (fun b l => some (sa p.1 b :: l)) :=
    list_casesOn snd (const none) (h := fun p q => some (sa p.1 q.1 :: q.2))
      (option_some.comp (consPR (saPR (fstPR fst) (fstPR snd)) (sndPR snd)))
  refine (list_casesOn Primrec.id (const none) (h := fun _ p =>
    List.casesOn (motive := fun _ => Option Stack) p.2 (none : Option Stack) (fun b l => some (sa p.1 b :: l)))
    (inner.comp snd)).of_eq ?_
  rintro (_|⟨a,_|⟨b,l⟩⟩) <;> rfl

theorem parsePR : Primrec parse := by
  have po : Primrec onlyOne := by
    refine (Primrec.ite (Primrec.eq.comp list_tail (const ([] : Stack)))
      list_head? (const none)).of_eq ?_
    rintro (_|⟨a,_|⟨b,l⟩⟩) <;> simp [onlyOne]
  have proc : Primrec₂ process :=
    Primrec.cond fst ((option_bind₁ popPR).comp snd)
      ((option_map₁ (consPR (const s) Primrec.id)).comp snd)
  have read : Primrec readBits :=
    list_foldr Primrec.id (const (some [])) (h := fun _ p => process p.1 p.2)
      (Primrec.comp proc snd)
  exact (option_bind₁ po).comp read

def Reads (xs : Bits) : Stack → Prop
  | [] => xs = []
  | a::l => ∃ u v, Code a u ∧ xs = u ++ v ∧ Reads v l

theorem readSound (xs : Bits) (l) (h : readBits xs = some l) : Reads xs l := by
  induction xs generalizing l with
  | nil => cases h; rfl
  | cons b xs ih =>
    change process b (readBits xs) = some l at h
    cases e : readBits xs with
    | none => rw [e] at h; cases b <;> contradiction
    | some t =>
      have k := ih _ e
      rw [e] at h
      cases b with
      | false => cases h; exact ⟨_,_,.S,rfl,k⟩
      | true =>
        rcases t with _|⟨a,_|⟨c,t⟩⟩
        · contradiction
        · contradiction
        cases h
        obtain ⟨u,v,f,rfl,q⟩ := k
        obtain ⟨w,r,g,rfl,d⟩ := q
        exact ⟨_,_,.app f g,by simp,d⟩

theorem readComplete {a xs} (h : Code a xs) {l : Stack} {r : Bits}
    (k : readBits r = some l) : readBits (xs ++ r) = some (a::l) := by
  induction h generalizing r l with
  | S => change process false (readBits r) = _; rw [k]; rfl
  | @app a b u v _ _ i j =>
    rw [List.cons_append,List.append_assoc]
    change process true (readBits (u ++ (v ++ r))) = _
    rw [i (j k)]
    rfl

theorem parses (xs : Bits) (a) : parse xs = some a ↔ Code a xs := by
  unfold parse
  constructor
  · intro h
    cases e : readBits xs with
    | none => rw [e] at h; contradiction
    | some l =>
      rw [e] at h
      rcases l with _|⟨t,_|⟨b,l⟩⟩
      · contradiction
      · cases h
        obtain ⟨u,v,k,rfl,m⟩ := readSound _ _ e
        change v = [] at m
        simpa [m] using k
      contradiction
  intro h
  have k := readComplete h (r := []) (l := []) rfl
  rw [List.append_nil] at k
  rw [k]; rfl

def EncPair (R : Term → Term → Prop) (p : Bits × Bits) :=
  ∃ a b, parse p.1 = some a ∧ parse p.2 = some b ∧ R a b

theorem pairSemi {R : Term → Term → Prop} (r : Semi fun t : TT => R t.1 t.2) :
    Semi (EncPair R) := by
  unfold EncPair
  apply Semi.ex
  apply Semi.ex
  exact (eqS (parsePR.comp (fstPR (fstPR fst))) (option_some.comp (sndPR fst))).both
    ((eqS (parsePR.comp (sndPR (fstPR fst))) (option_some.comp snd)).both
      (r.pre ((sndPR fst).pair snd)))

theorem total : ComputablePred (EncPair Join) := by
  apply ComputablePred.computable_iff_re_compl_re'.mpr
  refine ⟨(pairSemi (positive fst snd)).re,?_⟩
  have n := pairSemi (R := fun a b => ¬Join a b) (negative fst snd)
  apply Semi.re
  refine ((eqS (parsePR.comp fst) (const none)).either
    ((eqS (parsePR.comp snd) (const none)).either n)).iff ?_
  rintro ⟨u,v⟩
  cases e : parse u <;> cases d : parse v <;> simp [EncPair,e,d]

end Starling.Cert
end

theorem OMA.solution : type_of% @OMA.S_s_combinator_word_problem.main := by
  apply Starling.Cert.total.of_eq
  intro p
  simp only [Starling.Cert.EncPair,Starling.Cert.parses,Starling.Cert.convJoin]
