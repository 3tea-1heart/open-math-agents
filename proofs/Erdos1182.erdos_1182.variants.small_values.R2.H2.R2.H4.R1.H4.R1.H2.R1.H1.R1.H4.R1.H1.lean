import OMAReductions.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R2_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1
import Mathlib

-- Credit: @ordinarybob
-- Credit: @GuillaumeBAUD-coder
/-!
Kernel-checked resolution-DAG certificate for `Erdos1182.erdos_1182.variants.small_values.R2.H2.R2.H4.R1.H4.R1.H2.R1.H1.R1.H4.R1.H1` (Erdos 1182, template m3, alpha = 9, t = 0).
Adapted from merged upstream M0A9Dag/M3A9Dag soundness proofs in open-math-agents (Apache-2.0).
-/

open SimpleGraph
open scoped Classical

namespace M3A9Dag

def half : ℕ := 0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def rowM : ℕ := 0xfffffe0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007fffff
def colE : ℕ := 0x4000008000010000020000040000080000100000200000400000800001000002000004000008000010000020000040000080000100000200000400000800001
def colM : ℕ := 0x8000010000020000040000080000100000200000400000800001000002000004000008000010000020000040000080000100000200000400000800001000002000004000008000010000020000040000080000100000200000400000800001000002000004000008000010000020000040000080000100000200000400000800001

def force (N : ℕ) (k : ℕ → Bool) : Bool := Nat.rec (k 0) (fun m _ => k (Nat.succ m)) N
def cas {α : Type} (b : Bool) (x y : α) : α := Bool.rec y x b
def read (b c : ℕ) (k : ℕ → ℕ → Bool) : Bool :=
  force (Nat.mod c b) fun d => force (Nat.div c b) fun c => k d c

def no (a b : ℕ) : ℕ :=
  Nat.lor (Nat.shiftLeft 1 (Nat.add (Nat.mul 23 a) b)) (Nat.shiftLeft 1 (Nat.add (Nat.mul 23 b) a))
def ed (a b : ℕ) : ℕ := Nat.shiftLeft (no a b) 529
def clr (J d : ℕ) : ℕ := Nat.xor J (Nat.land J d)

def res (t u a b : ℕ) : ℕ := Nat.lor (clr t (no a b)) (clr u (ed a b))
def conv (J x y z : ℕ) : ℕ := Nat.lor (Nat.lor (clr J (no y z)) (ed x y)) (ed x z)
def auto (x y J : ℕ) : ℕ :=
  Nat.lor (clr J (Nat.lor
    (Nat.shiftLeft (Nat.mod (Nat.land (Nat.shiftRight J (Nat.add 529 (Nat.mul 23 x)))
      (Nat.shiftRight J (Nat.mul 23 y))) 8388608) (Nat.mul 23 y))
    (Nat.shiftLeft (Nat.land (Nat.land (Nat.shiftRight J (Nat.add 529 x)) (Nat.shiftRight J y)) colE) y)))
    (ed x y)

def dsw (m a b J : ℕ) : ℕ :=
  (fun d => Nat.xor J (Nat.xor (Nat.shiftLeft d a) (Nat.shiftLeft d b)))
    (Nat.land (Nat.xor (Nat.shiftRight J a) (Nat.shiftRight J b)) m)
def swp (a b J : ℕ) : ℕ :=
  cas (Nat.beq a b) J (dsw colM a b (dsw rowM (Nat.mul 23 a) (Nat.mul 23 b) J))
def relab (r m : ℕ) : ℕ → ℕ → (ℕ → ℕ → Bool) → Bool :=
  Nat.rec (fun c J k => k c J) (fun i ih c J k => read r c fun g c =>
    cas (Nat.beq g 0) (read (Nat.sub 23 i) c fun d c => force (swp i (Nat.add i d) J) fun J => ih c J k) (ih c J k)) m

def get (t : BinaryTree ℕ) : ℕ → (ℕ → Bool) → Bool :=
  BinaryTree.rec (fun _ _ => false) (fun s _ _ l r i k => cas (Nat.beq i 0) (k s) <|
    cas (Nat.beq (Nat.mod i 2) 0) (r (Nat.pred (Nat.div i 2)) k) (l (Nat.div i 2) k)) t
def put (J : ℕ) (t : BinaryTree ℕ) : ℕ → (BinaryTree ℕ → Bool) → Bool :=
  BinaryTree.rec (fun _ k => k (.node J .nil .nil)) (fun s a b l r i k => cas (Nat.beq i 0) (k (.node J a b)) <|
    cas (Nat.beq (Nat.mod i 2) 0) (r (Nat.pred (Nat.div i 2)) fun b => k (.node s a b)) <|
      l (Nat.div i 2) fun a => k (.node s a b)) t
def pop (st : List ℕ) (k : ℕ → List ℕ → Bool) : Bool := List.rec false (fun J st _ => k J st) st

def expl (x y f : ℕ) : ℕ → ℕ → (ℕ → ℕ → Bool) → Bool :=
  Nat.rec (fun c J k => k c J) (fun _ ih c J k => read 23 c fun z c =>
    force (conv J x y z) fun J => ih c J k) f
def pre (x y J : ℕ) (k : ℕ → Bool) : Bool := force (auto x y J) fun J => force (auto y x J) k
def cnt (e b f c : ℕ) (k : ℕ → ℕ → Bool) : Bool :=
  cas (Nat.beq f e) (read b c k) (k f c)

def copy (u x y a b t : ℕ) (k : ℕ → Bool) : Bool :=
  force (swp x a u) fun v => force (swp (cas (Nat.beq y a) x y) b v) fun v =>
    force (res t v a b) k
def targ (u x y f : ℕ) : ℕ → ℕ → (ℕ → ℕ → Bool) → Bool :=
  Nat.rec (fun c t k => k c t) (fun _ ih c t k => read 47 c fun d c =>
    cas (Nat.blt d 23) (copy u x y d y t fun t => ih c t k) <|
    cas (Nat.blt d 46) (copy u x y x (Nat.sub d 23) t fun t => ih c t k) <|
    read 23 c fun a c => read 23 c fun b c => copy u x y a b t fun t => ih c t k) f
def top (i : ℕ) : ℕ → ℕ → (ℕ → Bool) → Bool :=
  Nat.rec (fun _ d k => k d) (fun i ih J d k => force (Nat.shiftRight J (Nat.shiftLeft 1 i)) fun H =>
    cas (Nat.beq H 0) (ih J d k) (force (Nat.add d (Nat.shiftLeft 1 i)) fun d => ih H d k)) i
def pair (g c u t : ℕ) (k : ℕ → ℕ → ℕ → Bool) : Bool :=
  cas (Nat.beq g 1) (force (Nat.land (Nat.shiftRight u 529) (Nat.mod t half)) fun J => top 10 J 0 fun d =>
      read 23 d fun y d => read 23 d fun x _ => k x y c) (read 23 c fun x c => read 23 c fun y c => k x y c)

def clean (J z : ℕ) : Bool :=
  and (Nat.beq (Nat.land (Nat.shiftRight J (Nat.mul 23 z)) rowM) 0)
    (Nat.beq (Nat.land (Nat.shiftRight J z) colM) 0)
def cover (a b J i : ℕ) : ℕ → ℕ → (ℕ → ℕ → Bool) → Bool :=
  Nat.rec (fun c R k => k c R) (fun z ih c R k => read 4 c fun d c =>
    cas (Nat.beq d 0) (force (Nat.lor R (no a z)) fun R => ih c R k) <|
    cas (Nat.beq d 1) (force (Nat.lor R (no b z)) fun R => ih c R k) <|
    cas (Nat.beq d 2) (cas (clean J z) (ih c R k) false) <|
    cas (or (Nat.beq z a) (Nat.beq z b)) (ih c R k) false) i

def place (r m i c : ℕ) (st : List ℕ) (tr : BinaryTree ℕ) (ix : ℕ)
    (k : ℕ → List ℕ → BinaryTree ℕ → ℕ → Bool) : Bool :=
  get tr i fun J => relab r m c J fun c J => k c (List.cons J st) tr ix
def opC (c : ℕ) (st : List ℕ) (tr : BinaryTree ℕ) (ix : ℕ)
    (k : ℕ → List ℕ → BinaryTree ℕ → ℕ → Bool) : Bool :=
  pop st fun u st => pop st fun t st => read 56 c fun h c =>
  pair (Nat.mod (Nat.div h 4) 2) c u t fun x y c => pre x y u fun u =>
  cnt 1 23 (Nat.mod h 2) c fun f c => expl x y f c u fun c u =>
  cnt 1 23 (Nat.mod (Nat.div h 2) 2) c fun f c => expl y x f c u fun c u =>
  force (res t u x y) fun t => cnt 6 529 (Nat.div h 8) c fun f c =>
  targ u x y f c t fun c t => k c (List.cons t st) tr ix
def opM (c : ℕ) (st : List ℕ) (tr : BinaryTree ℕ) (ix : ℕ)
    (k : ℕ → List ℕ → BinaryTree ℕ → ℕ → Bool) : Bool :=
  pop st fun u st => read 23 c fun a c => read 23 c fun b c => read 23 c fun w c =>
  pre a w u fun u => pre b w u fun u =>
  read 23 c fun f c => expl a w f c u fun c u => read 23 c fun f c => expl b w f c u fun c u =>
  force (clr (clr u (ed a w)) (ed b w)) fun J =>
  cas (and (clean J w) (and (not (Nat.beq a b)) (and (not (Nat.beq a w)) (not (Nat.beq b w)))))
    (cover a b J 23 c (Nat.lor J (no a b)) fun c R => k c (List.cons R st) tr ix) false
def opX (c : ℕ) (st : List ℕ) (tr : BinaryTree ℕ) (ix : ℕ)
    (k : ℕ → List ℕ → BinaryTree ℕ → ℕ → Bool) : Bool :=
  read 4 c fun o c => cas (Nat.beq o 0)
      (pop st fun J _ => put J tr ix fun tr => force (Nat.succ ix) fun ix => k c st tr ix) <|
    cas (Nat.beq o 1) (pop st fun J st => read 23 c fun x c => read 23 c fun y c => read 23 c fun z c =>
      force (conv J x y z) fun J => k c (List.cons J st) tr ix) <|
    cas (Nat.beq o 2) (opM c st tr ix k) (pop st fun _ st => k c st tr ix)
def step (P m c : ℕ) (st : List ℕ) (tr : BinaryTree ℕ) (ix : ℕ)
    (k : ℕ → List ℕ → BinaryTree ℕ → ℕ → Bool) : Bool :=
  read 4 c fun o c => cas (Nat.beq o 0) (read P c fun i c => place 1 m i c st tr ix k) <|
    cas (Nat.beq o 1) (opC c st tr ix k) <|
    cas (Nat.beq o 2) (read ix c fun i c => place 2 22 i c st tr ix k) (opX c st tr ix k)
def run (P m f : ℕ) : ℕ → List ℕ → BinaryTree ℕ → ℕ → (ℕ → List ℕ → BinaryTree ℕ → ℕ → Bool) → Bool :=
  Nat.rec (fun _ _ _ _ _ => false) (fun _ ih c st tr ix k => cas (Nat.beq c 1) (k c st tr ix) <|
    step P m c st tr ix fun c st tr ix => ih c st tr ix k) f
def runs (P m : ℕ) (cs : List ℕ) : List ℕ → BinaryTree ℕ → ℕ → (List ℕ → Bool) → Bool :=
  List.rec (fun st _ _ k => k st) (fun c _ ih st tr ix k =>
    run P m 400 c st tr ix fun _ st tr ix => ih st tr ix k) cs
def load (l : List ℕ) : BinaryTree ℕ → ℕ → (BinaryTree ℕ → ℕ → Bool) → Bool :=
  List.rec (fun tr ix k => k tr ix) (fun J _ ih tr ix k => force J fun J => put J tr ix fun tr =>
    force (Nat.succ ix) fun ix => ih tr ix k) l
def check (P m : ℕ) (S cs rs : List ℕ) : Bool :=
  load S .nil 0 fun tr ix => runs P m cs [] tr ix fun st =>
    List.isEqv st rs fun s r => Nat.beq (Nat.lor s r) r

def Imp (C : SimpleGraph (Fin 23)) (F : ℕ → Prop) (J : ℕ) : Prop := ¬ ∃ f : Fin 23 ≃ Fin 23,
  (∀ x y : Fin 23, J.testBit (23 * x + y) = true → ¬ C.Adj (f x) (f y)) ∧
  (∀ x y : Fin 23, J.testBit (529 + (23 * x + y)) = true → C.Adj (f x) (f y)) ∧
  (∀ p < 0, ∀ y : Fin 23, J.testBit (2 * 529 + (23 * p + y)) = true → True) ∧
  ∀ p, J.testBit (2 * 529 + 23 * 0 + p) = true → F p

theorem check_sound {C : SimpleGraph (Fin 23)} (hC : C.CliqueFree 3)
    (hM : ∀ u v, u ≠ v → ¬ C.Adj u v → ∃ w, C.Adj u w ∧ C.Adj v w) {F : ℕ → Prop} {S cs rs : List ℕ}
    (hS : ∀ J ∈ S, Imp C F J) (h : check 1 12 S cs rs = true) : ∀ J ∈ rs, Imp C F J :=
  M3A9DagSound.sound (n := 23) (q := 529) (r := 0) (w := 8388608) (half := half) (v := 47) (s := 10) (h₀ := 56) (fuel := 400) (rowM := rowM) (colE := colE) (colM := colM) (by norm_num) (by norm_num) (by norm_num)
    C hC hM (fun _ _ => True) F (Imp C F) (fun _ => Iff.rfl)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (force := force) (fun _ => rfl) (fun _ _ => rfl) (cas := cas) (fun _ _ => rfl) (fun _ _ => rfl)
    (read := read) (fun _ _ _ => rfl)
    (no := no) (ed := ed) (clr := clr) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
    (res := res) (conv := conv) (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl) (auto := auto) (fun _ _ _ => rfl)
    (dsw := dsw) (fun _ _ _ _ => rfl) (swp := swp) (fun _ _ _ => rfl)
    (relab := relab) (fun _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl)
    (get := get) (fun _ _ => rfl) (fun _ _ _ _ _ => rfl)
    (put := put) (fun _ _ _ => rfl) (fun _ _ _ _ _ _ => rfl) (pop := pop) (fun _ => rfl) (fun _ _ _ => rfl)
    (expl := expl) (fun _ _ _ _ _ => rfl) (fun _ _ _ _ _ _ => rfl) (pre := pre) (fun _ _ _ _ => rfl)
    (cnt := cnt) (fun _ _ _ _ _ => rfl) (copy := copy) (fun _ _ _ _ _ _ _ => rfl)
    (targ := targ) (fun _ _ _ _ _ _ => rfl) (fun _ _ _ _ _ _ _ => rfl)
    (top := top) (fun _ _ _ => rfl) (fun _ _ _ _ => rfl) (pair := pair) (fun _ _ _ _ _ => rfl)
    (clean := clean) (fun _ _ => rfl) (cover := cover) (fun _ _ _ _ _ _ => rfl) (fun _ _ _ _ _ _ _ => rfl)
    (place := place) (fun _ _ _ _ _ _ _ _ => rfl) (opC := opC) (opM := opM) (opX := opX)
    (fun _ _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl) (l := 22) (by norm_num)
    (step := step) (fun _ _ _ _ _ _ _ => rfl) (run := run) (fun _ _ _ _ _ _ _ => rfl)
    (fun _ _ _ _ _ _ _ _ => rfl) (runs := runs) (fun _ _ _ _ _ _ => rfl) (fun _ _ _ _ _ _ _ _ => rfl)
    (load := load) (fun _ _ _ => rfl) (fun _ _ _ _ _ => rfl) (check := check) (fun _ _ _ _ _ => rfl)
    (by norm_num) hS h

end M3A9Dag

section LeafData

private def T_st : ℕ := 0xfee002efc0067f800cbf001e760028b4007e6800f82000fc2003d80007c8000fe8
private def N_st : ℕ := 0xff8002ff0006fe000efc001ef8003ef0007ee000fec001fe8003fe
private def K_st : ℕ := 0x1ff0004000008000010000020000040000080000100000200000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

private def P_0 : ℕ := 0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ff8002ff8006ff000efe001efc003ef8007ef000fee001fec003fe8003fe
private def P_1 : ℕ := 0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ff0002ff8006ff000efe001efc003ef8007ef000fee001fec001fe8003fe
private def P_2 : ℕ := 0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ff4002ff0006ff000efe001efc003ef8007ef000fee001fec001fe8005fe
private def P_3 : ℕ := 0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ff8002ff0006ff000efe001efc003ef8007ef000fee001fec003fe8001fe
private def P_4 : ℕ := 0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fe0002ff8006ff000efe001efc003ef8007ef000fee000fec001fe8003fe
private def P_5 : ℕ := 0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ff0002ff0006ff000efe001efc003ef8007ef000fee001fec001fe8001fe
private def P_6 : ℕ := 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fe4002ff0006ff000efe001efc003ef8007ef000fee000fec001fe8005fe
private def P_7 : ℕ := 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fc0002ff8006ff000efe001efc003ef8007ef0007ee000fec001fe8003fe
private def P_8 : ℕ := 0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ff0002fe0006ff000efe001efc003ef8007ef000fee001fec000fe8001fe
private def P_9 : ℕ := 0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fe0002ff0006ff000efe001efc003ef8007ef000fee000fec001fe8001fe
private def P_10 : ℕ := 0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fe8002fe0006ff000efe001efc003ef8007ef000fee000fec002fe8001fe
private def P_11 : ℕ := 0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fc4002ff0006ff000efe001efc003ef8007ef0007ee000fec001fe8005fe
private def P_12 : ℕ := 0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fcc002fe0006ff000efe001efc003ef8007ef0007ee000fec002fe8005fe
private def P_13 : ℕ := 0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fe0002fe0006ff000efe001efc003ef8007ef000fee000fec000fe8001fe
private def P_14 : ℕ := 0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fc8002fe0006ff000efe001efc003ef8007ef0007ee000fec002fe8001fe
private def P_15 : ℕ := 0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f84002ff0006ff000efe001efc003ef8003ef0007ee000fec001fe8005fe
private def P_16 : ℕ := 0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f8c002fe0006ff000efe001efc003ef8003ef0007ee000fec002fe8005fe
private def P_17 : ℕ := 0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fc0002ff0006ff000efe001efc003ef8007ef0007ee000fec001fe8001fe
private def P_18 : ℕ := 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fc0002fe0006ff000efe001efc003ef8007ef0007ee000fec000fe8001fe
private def P_19 : ℕ := 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fe0002fc0006ff000efe001efc003ef8007ef000fee0007ec000fe8001fe
private def P_20 : ℕ := 0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f0c002fe0006ff000efe001efc001ef8003ef0007ee000fec002fe8005fe
private def P_21 : ℕ := 0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f1c002fc0006ff000efe001efc001ef8003ef0007ee0017ec002fe8005fe
private def P_22 : ℕ := 0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f88002fe0006ff000efe001efc003ef8003ef0007ee000fec002fe8001fe
private def P_23 : ℕ := 0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fd0002fc0006ff000efe001efc003ef8007ef0007ee0017ec000fe8001fe
private def P_24 : ℕ := 0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f98002fc0006ff000efe001efc003ef8003ef0007ee0017ec002fe8001fe
private def P_25 : ℕ := 0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e1c002fc0006ff000efe000efc001ef8003ef0007ee0017ec002fe8005fe
private def P_26 : ℕ := 0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fc0002fc0006ff000efe001efc003ef8007ef0007ee0007ec000fe8001fe
private def P_27 : ℕ := 0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f90002fc0006ff000efe001efc003ef8003ef0007ee0017ec000fe8001fe
private def P_28 : ℕ := 0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f18002fc0006ff000efe001efc001ef8003ef0007ee0017ec002fe8001fe
private def P_29 : ℕ := 0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c3c002f80006ff0006fe000efc001ef8003ef000bee0017ec002fe8005fe
private def P_30 : ℕ := 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e38002f80006ff000efe000efc001ef8003ef000bee0017ec002fe8001fe
private def P_31 : ℕ := 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f30002f80006ff000efe001efc001ef8003ef000bee0017ec000fe8001fe
private def P_32 : ℕ := 0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fa0002f80006ff000efe001efc003ef8003ef000bee0007ec000fe8001fe
private def P_33 : ℕ := 0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fc0002f80006ff000efe001efc003ef8007ef0003ee0007ec000fe8001fe

private def keysL : List (ℕ × ℕ × ℕ) := [(0, 1, 0), (0, 2, 0), (1, 1, 0), (1, 1, 1), (0, 3, 0), (1, 2, 1), (1, 2, 0), (0, 4, 0), (2, 2, 2), (1, 3, 1), (2, 2, 1), (1, 3, 0), (2, 2, 0), (2, 3, 2), (2, 3, 1), (1, 4, 0), (2, 3, 0), (1, 4, 1), (2, 4, 2), (3, 3, 3), (2, 4, 0), (3, 3, 0), (2, 4, 1), (3, 3, 2), (3, 3, 1), (3, 4, 0), (3, 4, 3), (3, 4, 2), (3, 4, 1), (4, 4, 0), (4, 4, 1), (4, 4, 2), (4, 4, 3), (4, 4, 4)]
private def keyFn (i : ℕ) : ℕ × ℕ × ℕ := keysL.getD i (0, 0, 0)
private def PL : List ℕ := [P_0, P_1, P_2, P_3, P_4, P_5, P_6, P_7, P_8, P_9, P_10, P_11, P_12, P_13, P_14, P_15, P_16, P_17, P_18, P_19, P_20, P_21, P_22, P_23, P_24, P_25, P_26, P_27, P_28, P_29, P_30, P_31, P_32, P_33]
private def PFn (i : ℕ) : ℕ := PL.getD i 0
private def S : List ℕ := T_st :: N_st :: ((List.range 34).map PFn ++ [K_st])

private def R_0 : ℕ := 0x7ffffffc0000000000000000000000000000000000000000000000000000000000000000000000007800000f0000000010000020000040000080000080000100000200000400000000000000000000000000000000000000000000000000000000000000000000000000c3c002f80006ff0006fe000efc001ef8003ef000bee0017ec002fe8005fe

private def RFn : ℕ × ℕ × ℕ → ℕ
  | (4, 4, 0) => R_0
  | _ => 0

private def grp : List (ℕ × ℕ × ℕ) := [(4, 4, 0)]

private def ucEmb : Fin 1 ↪ Fin 23 := ⟨fun a => ⟨9 + a.val, by omega⟩, fun a b h => Fin.ext (by have := congrArg Fin.val h; simp at this; omega)⟩
private def vcEmb : Fin 9 ↪ Fin 23 := ⟨fun b => ⟨b.val, by omega⟩, fun a b h => Fin.ext (by have := congrArg Fin.val h; simp at this; omega)⟩

set_option maxHeartbeats 0 in
private theorem chk_0 : M3A9Dag.check 1 12 S [0x2ad8f93b4d11c6a039b2a8a8f25540214531ec4b757e2e5233203570877ac0bd6f803e14e1c0e95b866da1d6ec8d165956c39f7a89ba44b3071fec1fe3b6e083a30eb003ad3ffc709ddec3c31b4fba20b87b5be881422ea03214edfba961251f295a9032cf5c5eb7bcb978015bf5ab87bd49f1327a0fe34b4cafbfc8a0d6af61ee7ed44003e9c1c21b4ea1197a40305131e6e1983a58c026d232374adf86dcdfcc13b00c6c0cf27c60dbc926869ff1a8698f4ad889148b8433b05a0db7e113aa12f178cd95701e406ab800836c1c95b0678a285e21b5ce1937ba8c81d9a3f777b70b31b95a5b67c1e92d22c76a43e23d65617d131ec0e0e8b7cec978a5107372a23abcad34244136e4eafd347b21ecb3972668190976776de9a527d67e4f6e1a37d0e12316438548710ef4615ccd7368feefb4943bfa1768f71ce44da932c1eb02da40d50c61061dba45c9ce9223063c52b269046e2c751b2a75dd62cae97cb51b802c15f32f3e4482056def89e9e95bbfff68343a55b045f3bfeb701cfdf228ceeb6a1c6527c70824ff27b0e359ea95c8c8db869c1f05961437f718859838bea729f597f1429c6fa6e60a2689a1c6cc67d6db9add9354b35e8f718a5f01bd34447b3645b68b056f0aba1f4a94a2ab4cd2673b541b6180b3b177e99b3741d7b4e60f5ea8b2a5b5c044cbb115ca562768af2858166438980e81e081b62f35eea4e11a35ccf64d3c595df9781b7d6915cae2d4c86552a45d9a00920e51e4c64e0e7c1c9720f696aa8bcb756fe3faeb9a3c24f710d87cb54ebcf3b273d414d96fba1afa1d3a7c3e41ba56d373efaee1317860222d9719c0e7348745c8650da0a4a0bd9509b76e5457a9e9974b5cfad0d4e55b35286a19ec210ea380984ec068d988a402bf806141a6a92c5c4fe38b11ac813e62e0b38e053e83a3296ce70259e7fcb11122e11022932dba62c6d52734e510973d6f56cbbae6a4aa52f38c15c8be0e880771da13a263d0ef5a419588443f5931149fc915cfbe40d7238d7635c8b3c4956e5bdfec98b3ae8d771cdaee66e8da2715f7b4e7b3e1f602209b67728ff0a59b609cb401b2ce3dd5afc9f34f71cac5d431307a659b553303ded1cd778d29423721cc621b55ce83e8ca6498c3d17f0cc151391661a4c1e4f5cc24d07543c69249b2877cc9ebe2817626fb1017f9676981fc0f41ef6aba504054d1807fa3ec45cd43681062964302b9fbfc0030eb6d8202cba259472fffd41893150d3218b9249076f6ac360cc319921f43a89f1f107f1fe11c057e50079ff178a5833e33971b272fe4b6378fa4c2740db03f374be799671eb4d5d5bd21b6f7a814f3bb2e990be33854199e0e3de3bc1d6b27be66ca20acac9e0c9498c645f0362367f30d9e3469fdc6e0268927efa9ab73c8f21e4e7f7451d68a193d284ca55749aa9301c0c9cb93eec3a5c01b4a93134a04cf606e195c17c90bda6f897be546e57ca3262ea20ffa577e89b2dcecb70c7f3d542ee22783db0a080935ef4502ecedd7b395b107c97eecd92f591a8aafcc8a9c97c31a4e6142c4efd4c47e4aaba43636de208b2055920cbadfd47742e5b9df5aa07dc55d41070014a16d6abf1fa3ac52cf9e5ba2c1ace14759752cf491ff67c9fe7c6c67921e3561311f97c72e66fef40d30c583881998769ec4d8b40173158704fc40da5a1029a66cf576a2cb10f2ac13c85310ba6b9df95e32bb04ad564defc25e32b56f57854b06628b6ac85734fb4102f856d95d01e9f5ae9598b2167715f10085a9fb1caad822d3bb6b297c30b9fc00170a637e98e67bb1fde] [R_0] = true := by decide +kernel

private theorem hT_ok : ∀ i j : Fin 12, i < j →
    (i.val, j.val) ∉ ([(0, 1), (0, 2), (0, 4), (1, 2), (1, 3), (1, 5), (1, 6), (2, 3), (2, 4), (2, 7), (3, 4), (3, 11), (4, 5), (4, 6), (6, 7), (6, 8), (6, 10), (8, 9)] : List (ℕ × ℕ)) →
    T_st.testBit (23 * i + j) = true := by decide +kernel

private theorem hN_ok : ∀ i j : Fin 10, i < j → N_st.testBit (23 * i + j) = true := by decide +kernel

private theorem hP_ok : ∀ i : Fin 34,
    ((keyFn i).1 ≤ 4 ∧ (keyFn i).2.1 ≤ 4 ∧ (keyFn i).1 ≤ (keyFn i).2.1 ∧ (keyFn i).2.2 ≤ (keyFn i).1 ∧ (keyFn i).2.2 ≤ (keyFn i).2.1) ∧
    (PFn i).testBit (2 * 529 + 23 * 0 + i) = true ∧
    (∀ a b : Fin 11, a < b →
      ¬ ((b.val = 9 ∧ a.val < (keyFn i).1) ∨ (b.val = 10 ∧ (a.val < (keyFn i).2.2 ∨
        ((keyFn i).1 ≤ a.val ∧ a.val < (keyFn i).1 + (keyFn i).2.1 - (keyFn i).2.2)))) →
      (PFn i).testBit (23 * a + b) = true) ∧
    (∀ (u : Fin 0) (v : Fin 9), (PFn i).testBit (529 + (23 * v.val + (11 + u.val))) = true) := by decide +kernel

private theorem hKst_ok : ∀ (a : Fin 1) (b : Fin 9),
    K_st.testBit (529 + (23 * (vcEmb b).val + (ucEmb a).val)) = true := by decide +kernel

private theorem hgrp_ok : ∀ p q c : Fin 5, (1 ≤ p.val ∧ p.val ≤ q.val ∧ c.val ≤ p.val ∧ 2 + c.val ≤ p.val + q.val) ∧
    (fun k => 8001 ≤ k ∧ k < 8002) (1000 * ((p.val) + (q.val)) + ([0,0,0,0,0,0,0,0,0,0,1,2,3,4,5,0,0,0,0,0,2,1,2,2,2,5,3,1,5,5,0,0,0,0,0,4,2,5,5,5,4,2,1,5,5,4,7,6,2,7,0,0,0,0,0,3,5,5,5,5,3,5,1,7,7,1,4,3,2,4,1,2,3,4,5] : List ℕ).getD (((max (p.val) (q.val) * (max (p.val) (q.val) + 1)) / 2 + min (p.val) (q.val)) * 5 + (c.val)) 0) → (p.val, q.val, c.val) ∈ grp := by decide +kernel

private theorem hR0_ok : ∀ kt ∈ grp, RFn kt < 2 ^ 1122 ∧ ∀ i : Fin 64,
    (RFn kt).testBit (2 * 529 + 23 * 0 + i) = true →
    1000 * (((keyFn i).1) + ((keyFn i).2.1)) + ([0,0,0,0,0,0,0,0,0,0,1,2,3,4,5,0,0,0,0,0,2,1,2,2,2,5,3,1,5,5,0,0,0,0,0,4,2,5,5,5,4,2,1,5,5,4,7,6,2,7,0,0,0,0,0,3,5,5,5,5,3,5,1,7,7,1,4,3,2,4,1,2,3,4,5] : List ℕ).getD (((max ((keyFn i).1) ((keyFn i).2.1) * (max ((keyFn i).1) ((keyFn i).2.1) + 1)) / 2 + min ((keyFn i).1) ((keyFn i).2.1)) * 5 + ((keyFn i).2.2)) 0 <
    1000 * ((kt.1) + (kt.2.1)) + ([0,0,0,0,0,0,0,0,0,0,1,2,3,4,5,0,0,0,0,0,2,1,2,2,2,5,3,1,5,5,0,0,0,0,0,4,2,5,5,5,4,2,1,5,5,4,7,6,2,7,0,0,0,0,0,3,5,5,5,5,3,5,1,7,7,1,4,3,2,4,1,2,3,4,5] : List ℕ).getD (((max (kt.1) (kt.2.1) * (max (kt.1) (kt.2.1) + 1)) / 2 + min (kt.1) (kt.2.1)) * 5 + (kt.2.2)) 0 := by decide +kernel

private theorem hR1_ok : ∀ kt ∈ grp, ∀ a b : Fin 23, (RFn kt).testBit (23 * a + b) = true →
    a ≠ b ∧ max a.val b.val < 11 ∧
    ¬ ((max a.val b.val = 9 ∧ min a.val b.val < kt.1) ∨
      (max a.val b.val = 10 ∧ (min a.val b.val < kt.2.2 ∨ (kt.1 ≤ min a.val b.val ∧ min a.val b.val < kt.1 + kt.2.1 - kt.2.2))) ∨
      (11 ≤ max a.val b.val ∧ min a.val b.val < 9)) := by decide +kernel

private theorem hR2_ok : ∀ kt ∈ grp, ∀ a b : Fin 23, (RFn kt).testBit (529 + (23 * a + b)) = true →
    a ≠ b ∧ max a.val b.val < 11 ∧
    ((max a.val b.val = 9 ∧ min a.val b.val < kt.1) ∨
      (max a.val b.val = 10 ∧ (min a.val b.val < kt.2.2 ∨ (kt.1 ≤ min a.val b.val ∧ min a.val b.val < kt.1 + kt.2.1 - kt.2.2))) ∨
      (11 ≤ max a.val b.val ∧ min a.val b.val < 9)) := by decide +kernel

private theorem hrun_ok : ∀ (C : SimpleGraph (Fin 23)) (F : ℕ → Prop), C.CliqueFree 3 →
    (∀ u v, u ≠ v → ¬ C.Adj u v → ∃ w, C.Adj u w ∧ C.Adj v w) →
    (∀ J ∈ S, M3A9Dag.Imp C F J) → ∀ kt ∈ grp, M3A9Dag.Imp C F (RFn kt) := by
  intro C F hC hM hS
  exact List.forall_mem_cons.mpr ⟨M3A9Dag.check_sound hC hM hS chk_0 _ (List.mem_singleton.mpr rfl), List.forall_mem_nil _⟩

end LeafData

theorem OMA.solution : OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R2_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1.H1 := by
  intro C hC hM hmax hno
  dsimp only
  intro I U x y hIc hIi hUc hUI ox oy oxy nxy hle h4 hmin hlo hhi
  exact M3A9Size.solve_t (t := 0) (by norm_num) (rng := (fun k => 8001 ≤ k ∧ k < 8002)) (n := 34)
    (T := T_st) (N := N_st) (Kst := K_st) (P := PFn) (R := RFn) (key := keyFn) (grp := grp)
    (Imp := M3A9Dag.Imp) (fun _ _ _ => Iff.rfl)
    hT_ok hN_ok (fun i hi => hP_ok ⟨i, hi⟩) ucEmb vcEmb hKst_ok hgrp_ok hR0_ok hR1_ok hR2_ok
    hrun_ok
    C hC hM hmax hno I U x y hIc hIi hUc hUI ox oy oxy nxy hle h4 hmin ⟨hlo, hhi⟩
