import Mathlib

/-!
# Can PV1 prove that some polynomial-time algorithm solves SAT?

Source: https://arxiv.org/abs/2504.04416v1
Reference: TCS500 (TCS-1098),
https://github.com/vaclavrozhon/TCS500/blob/b8c7c680650176a0e5b4a613c7f16a5b1df24065/Atlas500/GroupC/PV.lean#L153
Credit: @sbkoth

Open problem: show that for every polynomial-time function symbol `g` of Cook's theory
`PV₁`, `PV₁` does not prove that for every Boolean formula `F` and assignment `a`, if `a`
satisfies `F` then `g(F)` satisfies `F`.

This self-contained formalization follows the published TCS500 presentation
(`Atlas500.GroupC.FirstOrderProof` and `Atlas500.GroupC.PV`, Jeřábek's presentation of
`PV₁`):
* `FO.Term`, `FO.Formula`, and `FO.Derives` give classical first-order natural deduction
  with equality and capture-checked substitution.
* `PV.Sym` gives intrinsic-arity function symbols for the basic operations
  (`0, S, +, *, len, shift, smash`), explicit term naming, and Cobham's bounded recursion
  on notation (`recB`).
* `PV.Proof.Axiom` gives the basic arithmetic axioms, sharply bounded induction
  (`sharpInd`), naming equations, bounded-recursion equations, and quantifier-free
  binary/notation induction (`polyInd`).
* `PV.Proof.sat` encodes Boolean formula syntax checking (with unique consumer per gate) and
  Boolean evaluation in the object language of `PV₁`.
* `main` states that no unary `PV₁` function symbol `g` is `PV₁`-provably a SAT solver.
  (A proof of either `main` or its negation resolves the problem.)
-/

namespace OMA.S_pv1_sat_solvers

namespace FO

/-- Finite first-order syntax parameterized by a graded function signature `Sig : ℕ → Type`. -/
inductive Term (Sig : ℕ → Type) where
  | var (v : ℕ)
  | app {n : ℕ} (f : Sig n) (args : Fin n → Term Sig)

/-- First-order formulas with equality, ordering `≤`, falsehood, implication, and `∀`. -/
inductive Formula (Sig : ℕ → Type) where
  | eq (s t : Term Sig)
  | le (s t : Term Sig)
  | bot
  | imp (p q : Formula Sig)
  | all (v : ℕ) (p : Formula Sig)

namespace Term
variable {Sig : ℕ → Type}

/-- Whether variable `x` occurs in a term. -/
def occurs (x : ℕ) : Term Sig → Prop
  | .var y => x = y
  | .app _ args => ∃ i, occurs x (args i)

/-- Capture-avoiding term substitution (at variable level). -/
def sub (x : ℕ) (t : Term Sig) : Term Sig → Term Sig
  | .var y => if x = y then t else .var y
  | .app f args => .app f (fun i => sub x t (args i))

end Term

namespace Formula
variable {Sig : ℕ → Type}

/-- Whether variable `x` occurs free in a formula. -/
def free (x : ℕ) : Formula Sig → Prop
  | .eq a b | .le a b => a.occurs x ∨ b.occurs x
  | .bot => False
  | .imp a b => free x a ∨ free x b
  | .all y p => x ≠ y ∧ free x p

/-- Capture check: term `t` is free for variable `x` in formula `p`. -/
def freeFor (x : ℕ) (t : Term Sig) : Formula Sig → Prop
  | .eq .. | .le .. | .bot => True
  | .imp a b => freeFor x t a ∧ freeFor x t b
  | .all y p => x ≠ y → (free x p → ¬ t.occurs y) ∧ freeFor x t p

/-- Substitution of term `t` for free occurrences of `x` in a formula. -/
def sub (x : ℕ) (t : Term Sig) : Formula Sig → Formula Sig
  | .eq a b => .eq (a.sub x t) (b.sub x t)
  | .le a b => .le (a.sub x t) (b.sub x t)
  | .bot => .bot
  | .imp a b => .imp (sub x t a) (sub x t b)
  | .all y p => .all y (if x = y then p else sub x t p)

end Formula

/-- Classical first-order natural deduction with equality. -/
inductive Derives {Sig : ℕ → Type} (axiomOf : Formula Sig → Prop) :
    List (Formula Sig) → Formula Sig → Prop
  | ax {Γ p} : axiomOf p → Derives axiomOf Γ p
  | hyp {Γ p} : p ∈ Γ → Derives axiomOf Γ p
  | impI {Γ p q} : Derives axiomOf (p :: Γ) q → Derives axiomOf Γ (.imp p q)
  | impE {Γ p q} : Derives axiomOf Γ (.imp p q) → Derives axiomOf Γ p → Derives axiomOf Γ q
  | classical {Γ p} : Derives axiomOf Γ (.imp (.imp p .bot) .bot) → Derives axiomOf Γ p
  | allI {Γ x p} : (∀ q ∈ Γ, ¬ q.free x) → Derives axiomOf Γ p → Derives axiomOf Γ (.all x p)
  | allE {Γ x p} (t : Term Sig) : p.freeFor x t → Derives axiomOf Γ (.all x p) →
      Derives axiomOf Γ (p.sub x t)
  | refl {Γ} (t : Term Sig) : Derives axiomOf Γ (.eq t t)
  | eqE {Γ x s t} (p : Formula Sig) : p.freeFor x s → p.freeFor x t →
      Derives axiomOf Γ (.eq s t) → Derives axiomOf Γ (p.sub x s) → Derives axiomOf Γ (p.sub x t)

/-- Fresh-variable-index builder for closed first-order formulas. -/
abbrev Build (Sig : ℕ → Type) := ℕ → Formula Sig

namespace Build
variable {Sig : ℕ → Type}

def eq (a b : Term Sig) : Build Sig := fun _ => .eq a b
def le (a b : Term Sig) : Build Sig := fun _ => .le a b
def neg (p : Build Sig) : Build Sig := fun n => .imp (p n) .bot
def imp (p q : Build Sig) : Build Sig := fun n => .imp (p n) (q n)
def conj (p q : Build Sig) : Build Sig := neg (imp p (neg q))
def disj (p q : Build Sig) : Build Sig := imp (neg p) q
def iff (p q : Build Sig) : Build Sig := conj (imp p q) (imp q p)
def all (f : Term Sig → Build Sig) : Build Sig := fun n => .all n (f (.var n) (n + 1))
def ex (f : Term Sig → Build Sig) : Build Sig := neg (all fun x => neg (f x))
def allArgs : (n : ℕ) → ((Fin n → Term Sig) → Build Sig) → Build Sig
  | 0, f => f Fin.elim0
  | n + 1, f => all (fun x => allArgs n (fun xs => f (Fin.cons x xs)))
def andList (fs : List (Build Sig)) : Build Sig := fs.foldr conj (fun _ => .imp .bot .bot)

end Build

end FO

namespace PV

mutual
  /-- Function symbols of Jeřábek's presentation of `PV₁` with intrinsic arities. -/
  inductive Sym : ℕ → Type where
    | zero : Sym 0
    | succ : Sym 1
    | add : Sym 2
    | mul : Sym 2
    | len : Sym 1
    | shift : Sym 2
    | smash : Sym 2
    | named {n} (t : Term n) : Sym n
    | recB {n} (g : Sym n) (h₀ h₁ : Sym (n + 2)) (b : Sym (n + 1)) : Sym (n + 1)

  /-- Terms over `PV.Sym` with `n` free de Bruijn variables. -/
  inductive Term : ℕ → Type where
    | var {n} (i : Fin n) : Term n
    | app {n k} (f : Sym k) (args : Args n k) : Term n

  /-- Fixed-length argument vectors for `PV.Term`. -/
  inductive Args : ℕ → ℕ → Type where
    | nil {n} : Args n 0
    | cons {n k} (t : Term n) (ts : Args n k) : Args n (k + 1)
end

/-- Whether a function symbol is primitive (`0, S, +, *, len, shift, smash`). -/
def primitive {n} : Sym n → Bool
  | .named _ | .recB .. => false
  | _ => true

mutual
  /-- Whether a term uses only primitive symbols. -/
  def Term.base {n} : Term n → Bool
    | .var _ => true
    | .app s v => primitive s && v.base

  /-- Whether an argument vector uses only primitive symbols. -/
  def Args.base {n k} : Args n k → Bool
    | .nil => true
    | .cons h t => h.base && t.base
end

/-- Sharply bounded / quantifier-free formulas used in `PV₁` induction schemas. -/
inductive Form : ℕ → Type where
  | atom {n} (le : Bool) (u v : Term n) : Form n
  | neg {n} (f : Form n) : Form n
  | conj {n} (f g : Form n) : Form n
  | sharpEx {n} (b : Term n) (f : Form (n + 1)) : Form n

/-- Whether a formula uses only primitive symbols. -/
def Form.base {n} : Form n → Bool
  | .atom _ u v => u.base && v.base
  | .neg f => f.base
  | .conj f g => f.base && g.base
  | .sharpEx b f => b.base && f.base

/-- Whether a formula is quantifier-free (no `sharpEx`). -/
def Form.qfree {n} : Form n → Bool
  | .atom .. => true
  | .neg f => f.qfree
  | .conj f g => f.qfree && g.qfree
  | .sharpEx .. => false

namespace Proof
open FO
abbrev T := FO.Term Sym
abbrev F := Build Sym
open Build

def z : T := .app .zero Fin.elim0
def S (x : T) : T := .app .succ (fun _ => x)
def len (x : T) : T := .app .len (fun _ => x)
def op (f : Sym 2) (x y : T) : T := .app f (Fin.cons x (fun _ => y))
def addT (x y : T) : T := op .add x y
def mulT (x y : T) : T := op .mul x y
def shT (x y : T) : T := op .shift x y
def smT (x y : T) : T := op .smash x y
def one : T := S z
def two : T := S one
def three : T := S two
def half (x : T) : T := shT x one
def dbl (x : T) : T := mulT two x
def lt (x y : T) : F := conj (le x y) (neg (eq x y))

mutual
  def fromTerm {n} (env : Fin n → T) : PV.Term n → T
    | .var v => env v
    | .app f args => .app f (fromArgs env args)

  def fromArgs {n k} (env : Fin n → T) : PV.Args n k → Fin k → T
    | .nil => Fin.elim0
    | .cons a as => Fin.cons (fromTerm env a) (fromArgs env as)
end

def fromForm {n} (f : PV.Form n) (env : Fin n → T) : F :=
  match f with
  | .atom order s t =>
      if order then le (fromTerm env s) (fromTerm env t)
      else eq (fromTerm env s) (fromTerm env t)
  | .neg f => neg (fromForm f env)
  | .conj p q => conj (fromForm p env) (fromForm q env)
  | .sharpEx t f =>
      ex (fun y => conj (le y (len (fromTerm env t))) (fromForm f (Fin.cons y env)))

/-- Basic defining axioms for `0, S, +, *, ≤, shift, len, smash`. -/
def basic : F := all fun x => all fun y => andList [
  eq (addT x z) x,
  eq (addT x (S y)) (S (addT x y)),
  eq (mulT x z) z,
  eq (mulT x (S y)) (addT (mulT x y) x),
  le z x,
  iff (le (S y) x) (lt y x),
  eq (shT x z) x,
  disj (eq (shT x y) (dbl (shT x (S y)))) (eq (shT x y) (S (dbl (shT x (S y))))),
  eq (len z) z,
  imp (neg (eq x z)) (eq (len x) (S (len (half x)))),
  eq (smT z one) one,
  imp (neg (eq x z))
    (conj (eq (smT x one) (dbl (smT (half x) one)))
          (eq (smT y x) (mulT (smT y one) (smT y (half x))))) ]

/-- Induction schema (successor induction when `binary = false`, binary/notation induction
when `binary = true`). -/
def induction {n} (p : PV.Form (n + 1)) (binary : Bool) : F :=
  allArgs n fun xs =>
    let atX := fun x => fromForm p (Fin.cons x xs)
    imp
      (conj (atX z) (all fun x => if binary then imp (atX (half x)) (atX x) else imp (atX x) (atX (S x))))
      (all atX)

/-- Defining axiom for an explicitly named term symbol. -/
def naming {n} (t : PV.Term n) : F :=
  allArgs n fun xs => eq (FO.Term.app (.named t) xs) (fromTerm xs t)

/-- Defining axioms for a bounded-recursion-on-notation symbol `recB`. -/
def recursion {n} (g : Sym n) (h₀ h₁ : Sym (n + 2)) (b : Sym (n + 1)) : F :=
  allArgs n fun xs => all fun y =>
    let r := fun u => FO.Term.app (.recB g h₀ h₁ b) (Fin.snoc xs u)
    let bound := fun u => FO.Term.app b (Fin.snoc xs u)
    let step := fun h => FO.Term.app h (Fin.snoc (Fin.snoc xs y) (r y))
    andList [
      le (r y) (bound y),
      imp (le (FO.Term.app g xs) (bound z)) (eq (r z) (.app g xs)),
      imp (conj (neg (eq y z)) (le (step h₀) (bound (dbl y)))) (eq (r (dbl y)) (step h₀)),
      imp (le (step h₁) (bound (S (dbl y)))) (eq (r (S (dbl y))) (step h₁)) ]

/-- Axiom schema of Cook's theory `PV₁`. -/
inductive Axiom : FO.Formula Sym → Prop
  | arithmetic : Axiom (basic 0)
  | sharpInd {n} (p : PV.Form (n + 1)) : p.base = true → Axiom (induction p false 0)
  | name {n} (t : PV.Term n) : Axiom (naming t 0)
  | recB {n} (g : Sym n) (h₀ h₁ : Sym (n + 2)) (b : Sym (n + 1)) :
      Axiom (recursion g h₀ h₁ b 0)
  | polyInd {n} (p : PV.Form (n + 1)) : p.qfree = true → Axiom (induction p true 0)

/-- Object-language formula asserting that `input` encodes a valid Boolean formula and `a`
encodes a satisfying assignment for it. -/
def sat (input a : T) : F :=
  let l := len input
  let top := smT one input
  let bit := fun x i => eq (shT x i) (addT (dbl (shT x (S i))) one)
  let someSmall := fun (p : T → F) => ex (fun v => conj (le v l) (p v))
  let allSmall := fun (p : T → F) => all (fun v => imp (le v l) (p v))
  someSmall fun w => someSmall fun d => someSmall fun m => someSmall fun e => ex fun v =>
    let P := shT top d
    let high := fun j => shT input (addT (addT w one) (mulT j w))
    let field := fun j r => conj (lt r P) (eq (high j) (addT (mulT P (high (addT j one))) r))
    let record := fun i tag u v' =>
      conj (field (addT one (mulT three i)) tag)
        (conj (field (addT two (mulT three i)) u)
              (field (addT three (mulT three i)) v'))
    let slot := fun j s i => conj (lt j m)
      (someSmall fun t => someSmall fun u => someSmall fun v' =>
        conj (record j t u v')
          (disj
            (conj (eq s z) (conj (disj (eq t one) (disj (eq t two) (eq t three))) (eq u i)))
            (conj (eq s one) (conj (disj (eq t two) (eq t three)) (eq v' i)))))
    andList [
      lt v top,
      le two w,
      le one m,
      eq (addT w d) l,
      eq l (addT (addT w two) (mulT (addT one (mulT three m)) w)),
      allSmall (fun i => imp (lt i w) (bit input i)),
      neg (bit input w),
      field z m,
      allSmall (fun i => imp (lt i m) (someSmall fun t => someSmall fun u => someSmall fun v' =>
        conj (record i t u v')
          (disj (conj (eq t z) (conj (lt u m) (eq v' z)))
            (disj (conj (eq t one) (conj (lt u i) (eq v' z)))
              (conj (disj (eq t two) (eq t three)) (conj (lt u i) (lt v' i))))))),
      allSmall (fun i => imp (lt i m)
        (conj
          (imp (lt (S i) m) (someSmall fun j => someSmall fun s =>
            conj (slot j s i)
              (allSmall fun k => allSmall fun t => imp (slot k t i) (conj (eq k j) (eq t s)))))
          (imp (eq (S i) m) (allSmall fun j => allSmall fun s => neg (slot j s i))))),
      eq (addT e m) l,
      lt a (shT top e),
      allSmall (fun i => imp (lt i m) (allSmall fun t => allSmall fun u => allSmall fun v' =>
        imp (record i t u v') (andList [
          imp (eq t z) (iff (bit v i) (bit a u)),
          imp (eq t one) (iff (bit v i) (neg (bit v u))),
          imp (eq t two) (iff (bit v i) (conj (bit v u) (bit v v'))),
          imp (eq t three) (iff (bit v i) (disj (bit v u) (bit v v'))) ]))),
      someSmall (fun r => conj (eq (S r) m) (bit v r)) ]

/-- The sentence asserting that for every formula `input` and assignment `a`, if `a`
satisfies `input` then `g(input)` satisfies `input`. -/
def search (g : Sym 1) : FO.Formula Sym :=
  (all fun input => all fun a =>
    imp (sat input a) (sat input (.app g (fun _ => input)))) 0

end Proof
end PV

/-- For every unary polynomial-time function symbol `g` of Cook's theory `PV₁`, `PV₁` does
not prove that `g` solves SAT. (A proof of either this statement or its negation resolves
the problem.) -/
theorem main :
    ∀ g : PV.Sym 1, ¬ FO.Derives PV.Proof.Axiom [] (PV.Proof.search g) := by
  sorry

end OMA.S_pv1_sat_solvers
