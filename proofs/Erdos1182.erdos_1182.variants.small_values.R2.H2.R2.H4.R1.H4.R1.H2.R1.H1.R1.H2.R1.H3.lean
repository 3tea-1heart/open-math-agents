import OMAReductions.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R2_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1
import Mathlib

-- Credit: @ordinarybob
-- Credit: @GuillaumeBAUD-coder
/-!
Kernel-checked resolution-DAG certificate for `Erdos1182.erdos_1182.variants.small_values.R2.H2.R2.H4.R1.H4.R1.H2.R1.H1.R1.H2.R1.H3` (Erdos 1182, template m3, alpha = 9, t = 0).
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

private def ucEmb : Fin 1 ↪ Fin 23 := ⟨fun a => ⟨9 + a.val, by omega⟩, fun a b h => Fin.ext (by have := congrArg Fin.val h; simp at this; omega)⟩
private def vcEmb : Fin 9 ↪ Fin 23 := ⟨fun b => ⟨b.val, by omega⟩, fun a b h => Fin.ext (by have := congrArg Fin.val h; simp at this; omega)⟩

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

private theorem hmin_rev : ∀ a b d : Fin 5, d.val ≤ a.val → d.val ≤ b.val →
    (7 ≤ a.val + b.val ∧ (a.val + b.val = 7 → d.val = 1 ∨ d.val = 2)) →
    1000 * ((3) + (4)) + ([0,0,0,0,0,0,0,0,0,0,1,2,3,4,5,0,0,0,0,0,2,1,2,2,2,5,3,1,5,5,0,0,0,0,0,4,2,5,5,5,4,2,1,5,5,4,7,6,2,7,0,0,0,0,0,3,5,5,5,5,3,5,1,7,7,1,4,3,2,4,1,2,3,4,5] : List ℕ).getD (((max (3) (4) * (max (3) (4) + 1)) / 2 + min (3) (4)) * 5 + (2)) 0 ≤
    1000 * ((a.val) + (b.val)) + ([0,0,0,0,0,0,0,0,0,0,1,2,3,4,5,0,0,0,0,0,2,1,2,2,2,5,3,1,5,5,0,0,0,0,0,4,2,5,5,5,4,2,1,5,5,4,7,6,2,7,0,0,0,0,0,3,5,5,5,5,3,5,1,7,7,1,4,3,2,4,1,2,3,4,5] : List ℕ).getD (((max (a.val) (b.val) * (max (a.val) (b.val) + 1)) / 2 + min (a.val) (b.val)) * 5 + (d.val)) 0 := by decide

private def R_0 : ℕ := 0x1ffffffc0000000000000000000000000000000000000000000000000000000000000000008200000d8008070000000000000000000000000080000300000100000600000c00000000000000000000000000000000000000000000000000000000000000000000bee002f90002fc000eff001efe003efc007ef800bef0007ee0037ec004fe8009fe
private def R_1 : ℕ := 0x1ffffffc0000000000000000000000000000000000000000000000000000000000000000008a00000d8008070000000000000000000080000080000300000100000600000c00000000000000000000000000000000000000000000000000000000000000000000bae002f90002fc000eff001efe003efc003ef800bef0007ee0037ec004fe8009fe
private def R_2 : ℕ := 0x1ffffffc0000000000000000000000000000000000000000000000000000000000000000009a00000d8008070000000000000040000080000080000300000100000600000c00000000000000000000000000000000000000000000000000000000000000000000b2e002f90002fc000eff001efe001efc003ef800bef0007ee0037ec004fe8009fe
private def R_3 : ℕ := 0x1ffffffc000000000000000000000000000000000000000000000000000000000000000000fa00000d8008070010000020000040000080000080000300000100000600000c0000000000000000000000000000000000000000000000000000000000000000000082e002f90002fc0006ff000efe001efc003ef800bef0007ee0037ec004fe8009fe
private def R_4 : ℕ := 0x1ffffffc0000000000000000000000000000000000000000000000000000000000000000008600000d8008070000000000000000000000000180000300000100000600000c00000000000000000000000000000000000000000000000000000000000000000000bce002f90002fc000eff001efe003efc007ef8003ef0007ee0037ec004fe8009fe
private def R_5 : ℕ := 0x1ffffffc0000000000000000000000000000000000000000000000000000000000000000008e00000d8008070000000000000000000080000180000300000100000600000c00000000000000000000000000000000000000000000000000000000000000000000b8e002f90002fc000eff001efe003efc003ef8003ef0007ee0037ec004fe8009fe
private def R_6 : ℕ := 0x1ffffffc0000000000000000000000000000000000000000000000000000000000000000009e00000d8008070000000000000040000080000180000300000100000600000c00000000000000000000000000000000000000000000000000000000000000000000b0e002f90002fc000eff001efe001efc003ef8003ef0007ee0037ec004fe8009fe
private def R_7 : ℕ := 0x1ffffffc000000000000000000000000000000000000000000000000000000000000000000be00000d8008070000000020000040000080000180000300000100000600000c00000000000000000000000000000000000000000000000000000000000000000000a0e002f90002fc000eff000efe001efc003ef8003ef0007ee0037ec004fe8009fe

private def RFn : ℕ × ℕ → ℕ
  | (0, 0) => R_0
  | (0, 1) => R_1
  | (0, 2) => R_2
  | (0, 4) => R_3
  | (1, 0) => R_4
  | (1, 1) => R_5
  | (1, 2) => R_6
  | (1, 3) => R_7
  | _ => 0

private def grp : List (ℕ × ℕ) := [(0, 0), (0, 1), (0, 2), (0, 4), (1, 0), (1, 1), (1, 2), (1, 3)]

set_option maxHeartbeats 0 in
private theorem chk_0 : M3A9Dag.check 1 12 S [0x45cae6b3fde] [R_0] = true := by decide +kernel
set_option maxHeartbeats 0 in
private theorem chk_1 : M3A9Dag.check 1 12 S [0x7718d0f0b3fce] [R_1] = true := by decide +kernel
set_option maxHeartbeats 0 in
private theorem chk_2 : M3A9Dag.check 1 12 S [0x943e298d66220] [R_2] = true := by decide +kernel
set_option maxHeartbeats 0 in
private theorem chk_3 : M3A9Dag.check 1 12 S [0x1fe4ed2719814bdf53e5248e0a0d74edfde] [R_3] = true := by decide +kernel
set_option maxHeartbeats 0 in
private theorem chk_4 : M3A9Dag.check 1 12 S [0x5f3287eb3fde] [R_4] = true := by decide +kernel
set_option maxHeartbeats 0 in
private theorem chk_5 : M3A9Dag.check 1 12 S [0xa693cf0af1180] [R_5] = true := by decide +kernel
set_option maxHeartbeats 0 in
private theorem chk_6 : M3A9Dag.check 1 12 S [0x943e298d66220] [R_6] = true := by decide +kernel
set_option maxHeartbeats 0 in
private theorem chk_7 : M3A9Dag.check 1 12 S [0x2d23d9323134013c1af4388c695d867d341dfde] [R_7] = true := by decide +kernel

private theorem hR0_ok : ∀ kk ∈ grp, RFn kk < 2 ^ 1122 ∧ ∀ i : Fin 64,
    (RFn kk).testBit (2 * 529 + 23 * 0 + i) = true →
    1000 * (((keyFn i).1) + ((keyFn i).2.1)) + ([0,0,0,0,0,0,0,0,0,0,1,2,3,4,5,0,0,0,0,0,2,1,2,2,2,5,3,1,5,5,0,0,0,0,0,4,2,5,5,5,4,2,1,5,5,4,7,6,2,7,0,0,0,0,0,3,5,5,5,5,3,5,1,7,7,1,4,3,2,4,1,2,3,4,5] : List ℕ).getD (((max ((keyFn i).1) ((keyFn i).2.1) * (max ((keyFn i).1) ((keyFn i).2.1) + 1)) / 2 + min ((keyFn i).1) ((keyFn i).2.1)) * 5 + ((keyFn i).2.2)) 0 <
    1000 * ((3) + (4)) + ([0,0,0,0,0,0,0,0,0,0,1,2,3,4,5,0,0,0,0,0,2,1,2,2,2,5,3,1,5,5,0,0,0,0,0,4,2,5,5,5,4,2,1,5,5,4,7,6,2,7,0,0,0,0,0,3,5,5,5,5,3,5,1,7,7,1,4,3,2,4,1,2,3,4,5] : List ℕ).getD (((max (3) (4) * (max (3) (4) + 1)) / 2 + min (3) (4)) * 5 + (2)) 0 := by decide +kernel

private theorem hR1_ok : ∀ kk ∈ grp, ∀ a b : Fin 23, (RFn kk).testBit (23 * a + b) = true →
    a ≠ b ∧ max a.val b.val < 12 ∧ ¬ ((max a.val b.val = 9 ∧ min a.val b.val < 3) ∨ (max a.val b.val = 10 ∧ (min a.val b.val < 2 ∨ (3 ≤ min a.val b.val ∧ min a.val b.val < 5))) ∨ (11 ≤ max a.val b.val ∧ max a.val b.val < 11 ∧ min a.val b.val < 9) ∨ (max a.val b.val = 11 ∧ (min a.val b.val = 9 ∨ min a.val b.val = 3 ∨ (4 ≤ min a.val b.val ∧ min a.val b.val < 4 + kk.1) ∨ (5 ≤ min a.val b.val ∧ min a.val b.val < 5 + kk.2)))) := by decide +kernel

private theorem hR2_ok : ∀ kk ∈ grp, ∀ a b : Fin 23, (RFn kk).testBit (529 + (23 * a + b)) = true →
    a ≠ b ∧ max a.val b.val < 12 ∧ ((max a.val b.val = 9 ∧ min a.val b.val < 3) ∨ (max a.val b.val = 10 ∧ (min a.val b.val < 2 ∨ (3 ≤ min a.val b.val ∧ min a.val b.val < 5))) ∨ (11 ≤ max a.val b.val ∧ max a.val b.val < 11 ∧ min a.val b.val < 9) ∨ (max a.val b.val = 11 ∧ (min a.val b.val = 9 ∨ min a.val b.val = 3 ∨ (4 ≤ min a.val b.val ∧ min a.val b.val < 4 + kk.1) ∨ (5 ≤ min a.val b.val ∧ min a.val b.val < 5 + kk.2)))) := by decide +kernel

private theorem hrun_ok : ∀ (C : SimpleGraph (Fin 23)) (F : ℕ → Prop), C.CliqueFree 3 →
    (∀ u v, u ≠ v → ¬ C.Adj u v → ∃ w, C.Adj u w ∧ C.Adj v w) →
    (∀ J ∈ S, M3A9Dag.Imp C F J) → ∀ kk ∈ grp, M3A9Dag.Imp C F (RFn kk) := by
  intro C F hC hM hS
  exact List.forall_mem_cons.mpr ⟨M3A9Dag.check_sound hC hM hS chk_0 _ (List.mem_singleton.mpr rfl), List.forall_mem_cons.mpr ⟨M3A9Dag.check_sound hC hM hS chk_1 _ (List.mem_singleton.mpr rfl), List.forall_mem_cons.mpr ⟨M3A9Dag.check_sound hC hM hS chk_2 _ (List.mem_singleton.mpr rfl), List.forall_mem_cons.mpr ⟨M3A9Dag.check_sound hC hM hS chk_3 _ (List.mem_singleton.mpr rfl), List.forall_mem_cons.mpr ⟨M3A9Dag.check_sound hC hM hS chk_4 _ (List.mem_singleton.mpr rfl), List.forall_mem_cons.mpr ⟨M3A9Dag.check_sound hC hM hS chk_5 _ (List.mem_singleton.mpr rfl), List.forall_mem_cons.mpr ⟨M3A9Dag.check_sound hC hM hS chk_6 _ (List.mem_singleton.mpr rfl), List.forall_mem_cons.mpr ⟨M3A9Dag.check_sound hC hM hS chk_7 _ (List.mem_singleton.mpr rfl), List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩

end LeafData

theorem OMA.solution : OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R2_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1.H3 := by
  intro C hC hM hmax hno hmin_s f1 k1 k2 hk1 hk2 hf1 hw1 hcond
  have hmem_grp : (k1, k2) ∈ grp := by
    have hbox : ∀ (a : Fin 2) (b : Fin 5),
        (a.val, b.val) ∈ grp ∨ (a.val, b.val) ∈ ([(0, 3), (1, 4)] : List (ℕ × ℕ)) := by decide
    rcases hbox ⟨k1, by omega⟩ ⟨k2, by omega⟩ with h | h
    · exact h
    · exfalso; simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h; tauto
  have hmin : ∀ (J V : Finset (Fin 23)) (u v : Fin 23),
      J.card = 9 → C.IsIndepSet (J : Set (Fin 23)) →
      V.card = 0 → (∀ w ∈ V, ∀ z ∈ J, C.Adj w z) →
      u ∉ J → v ∉ J → u ≠ v → ¬ C.Adj u v →
      (J.filter (C.Adj u)).card ≤ 4 → (J.filter (C.Adj v)).card ≤ 4 →
      1000 * ((3) + (4)) + ([0,0,0,0,0,0,0,0,0,0,1,2,3,4,5,0,0,0,0,0,2,1,2,2,2,5,3,1,5,5,0,0,0,0,0,4,2,5,5,5,4,2,1,5,5,4,7,6,2,7,0,0,0,0,0,3,5,5,5,5,3,5,1,7,7,1,4,3,2,4,1,2,3,4,5] : List ℕ).getD (((max (3) (4) * (max (3) (4) + 1)) / 2 + min (3) (4)) * 5 + (2)) 0 ≤ 1000 * (((J.filter (C.Adj u)).card) + ((J.filter (C.Adj v)).card)) + ([0,0,0,0,0,0,0,0,0,0,1,2,3,4,5,0,0,0,0,0,2,1,2,2,2,5,3,1,5,5,0,0,0,0,0,4,2,5,5,5,4,2,1,5,5,4,7,6,2,7,0,0,0,0,0,3,5,5,5,5,3,5,1,7,7,1,4,3,2,4,1,2,3,4,5] : List ℕ).getD (((max ((J.filter (C.Adj u)).card) ((J.filter (C.Adj v)).card) * (max ((J.filter (C.Adj u)).card) ((J.filter (C.Adj v)).card) + 1)) / 2 + min ((J.filter (C.Adj u)).card) ((J.filter (C.Adj v)).card)) * 5 + ((J.filter (C.Adj u) ∩ J.filter (C.Adj v)).card)) 0 := by
    intro J V u v a1 a2 a3 a4 a5 a6 a7 a8 a9 a10
    have hd1 := Finset.card_le_card (Finset.inter_subset_left (s₁ := J.filter (C.Adj u)) (s₂ := J.filter (C.Adj v)))
    have hd2 := Finset.card_le_card (Finset.inter_subset_right (s₁ := J.filter (C.Adj u)) (s₂ := J.filter (C.Adj v)))
    simpa only using hmin_rev ⟨(J.filter (C.Adj u)).card, by omega⟩ ⟨(J.filter (C.Adj v)).card, by omega⟩
      ⟨(J.filter (C.Adj u) ∩ J.filter (C.Adj v)).card, by omega⟩ hd1 hd2
      (hmin_s J V u v a1 a2 a3 a4 a5 a6 a7 a8 a9 a10)
  have hf1_ord : ∀ a b : Fin 23, a < b → b.val < 12 → (C.Adj (f1 a) (f1 b) ↔
      (b.val = 9 ∧ a.val < 3) ∨ (b.val = 10 ∧ (a.val < 2 ∨ (3 ≤ a.val ∧ a.val < 5))) ∨
      (11 ≤ b.val ∧ b.val < 11 ∧ a.val < 9) ∨
      (b.val = 11 ∧ (a.val = 9 ∨ a.val = 3 ∨ (4 ≤ a.val ∧ a.val < 4 + k1) ∨ (5 ≤ a.val ∧ a.val < 5 + k2)))) := by
    intro a b hab hb
    by_cases hlt : b.val < 11
    · rw [hf1 a b hab hlt]; simp [show ¬(11 ≤ b.val) by omega, show b.val ≠ 11 by omega]
    · have ha_lt : a.val < 11 := by have := Fin.lt_def.mp hab; omega
      have hbeq : b = ⟨11, by omega⟩ := Fin.ext (by dsimp only; omega)
      rw [hbeq, hw1 a ha_lt]; simp
  have hf1' : ∀ a b : Fin 23, a ≠ b → max a.val b.val < 12 → (C.Adj (f1 a) (f1 b) ↔
      ((max a.val b.val = 9 ∧ min a.val b.val < 3) ∨ (max a.val b.val = 10 ∧ (min a.val b.val < 2 ∨ (3 ≤ min a.val b.val ∧ min a.val b.val < 5))) ∨
        (11 ≤ max a.val b.val ∧ max a.val b.val < 11 ∧ min a.val b.val < 9) ∨
        (max a.val b.val = 11 ∧ (min a.val b.val = 9 ∨ min a.val b.val = 3 ∨ (4 ≤ min a.val b.val ∧ min a.val b.val < 4 + k1) ∨ (5 ≤ min a.val b.val ∧ min a.val b.val < 5 + k2))))) := by
    intro a b hab hm
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · have hle : a.val ≤ b.val := hlt.le
      rw [max_eq_right hle, min_eq_left hle]; exact hf1_ord a b hlt (by omega)
    · have hle : b.val ≤ a.val := hgt.le
      rw [max_eq_left hle, min_eq_right hle, C.adj_comm]; exact hf1_ord b a hgt (by omega)
  exact M3A9Size.solve_t_raw (t := 0) (by norm_num) (n := 34) (T := T_st) (N := N_st) (Kst := K_st)
    (R_tgt := RFn (k1, k2)) (p := 3) (q := 4) (c := 2) (P := PFn) (key := keyFn)
    (Imp := M3A9Dag.Imp) (fun _ _ _ => Iff.rfl)
    hT_ok hN_ok (fun i hi => hP_ok ⟨i, hi⟩) ucEmb vcEmb hKst_ok (hR0_ok _ hmem_grp)
    (fun C' F' hC' hM' hS' => hrun_ok C' F' hC' hM' hS' _ hmem_grp)
    C hC hM hmax hno hmin f1
    (fun a b h => by obtain ⟨e1, e2, e3⟩ := hR1_ok _ hmem_grp a b h; exact fun ha => e3 ((hf1' a b e1 e2).mp ha))
    (fun a b h => by obtain ⟨e1, e2, e3⟩ := hR2_ok _ hmem_grp a b h; exact (hf1' a b e1 e2).mpr e3)
