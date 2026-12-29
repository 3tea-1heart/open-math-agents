import OMAReductions.R_heisenberg_icosahedron_single_metamagnetic_transition_R1_H2_R1
/-!
Proof of OMA.R_heisenberg_icosahedron_single_metamagnetic_transition_R1_H2_R1.H2 (the high branch): at a field
0 < h < 5 + sqrt5 all ground states with magnetisation above 5.05 have the same magnetisation.

Method:
  1. KEY: every configuration of unit spins with magnetisation M >= 5.05 has zero field energy at least
     e(M) = -5 sqrt5 + (M-2) + (4+sqrt5) (M-2)^2 / 20. This is a sum of squares identity of degree 4 with the
     multiplier M - 5.05, exact over Z[sqrt5], reduced by the icosahedral group and by the rotations about the
     field, and checked by the Lean kernel (section 1 to 3 and the data of the certificate).
  2. For every such h an explicit configuration (the decagon state) attains the parabola e at the point where
     its slope is h. Completing the square gives the magnetisation of every ground state above 5.05
     (last section).

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/heisenberg-icosahedron-single-metamagnetic-transition.R1.H2.R1.lean
-- Credit: @budnitzjacob-design (reduction R1.H2.R1, which this step belongs to); @mrjohnson27 (reduction R1 and its public lemmas in IcoGraph)

Prior work: the inequality KEY (for M >= 5) and its consequence were published before this file, with another
certificate and not in Lean, in https://github.com/RyGuy108/conjecture-lab (problems/icosahedron_spin_jump,
December 2026). The mathematical result is therefore not new. The certificate, the checker and the proofs below
were made for this file; no data or code was taken from that repository.
-/

/-!
A checker for sum of squares certificates on the icosahedron graph with unit spins, and its soundness proof.

Polynomials in the spin components `z v` (along the field) and `w v` (planar, complex) are averaged over the 120 graph automorphisms and the reflection
`w -> conj w`. A certificate is a list of parts; a part is a polynomial in the magnetisation `M` (coefficients in `Z[sqrt5]`) and a list of sectors; a sector is
a list of blocks. A block belongs to a sign character of a subgroup and has the Gram matrix `B^T Q B` with `Q` positive semidefinite.
The checker verifies by natural number arithmetic, inside the kernel, that the sum of all squares minus the target vanishes up to a residual with a small `l1` norm
(zero for an exact certificate) modulo the relations `w v * conj (w v) = 1 - z v ^ 2`.

* Numbers of `Z[sqrt5]` are represented by residues modulo `Th = rho^2 - 5`, `sqrt5 -> rho = 2^128`; norm bounds make the representation faithful.
* Vectors indexed by classes of monomials are packed in one natural number with fields of `kK` bits.
* Classes are found with a hash table whose answer is not trusted: the monomial of the table entry is compared exactly with an image of the given monomial.
* `Q >= 0` is proved with an integer triangular matrix `L`: `kP Q - L L^T` is diagonally dominant.

Main results: `Cert.sound` (general polynomial inequality), `Cert.energy_ge` (lower bound for the energy without field from three kernel computations),
`key_of_cert` (the key inequality of the high branch from an exact certificate).
-/

namespace IcoSOS
noncomputable section

/-! ## 1. The checker: numbers are packed into large natural numbers, loops are written with recursors -/

def sumR (n : ℕ) (f : ℕ → ℕ) : ℕ := Nat.rec 0 (fun k ih => Nat.add (f k) ih) n
def sumL {α : Type} (l : List α) (f : α → ℕ) : ℕ := List.rec 0 (fun a _ ih => Nat.add (f a) ih) l
def sel {α : Type} (b : Bool) (x y : α) : α := Bool.rec y x b
def allR (n : ℕ) (f : ℕ → Bool) : Bool := Nat.rec true (fun k ih => sel (f k) ih false) n
def allL {α : Type} (l : List α) (f : α → Bool) : Bool := List.rec true (fun a _ ih => sel (f a) ih false) l
/-- `force n k = k n`; the kernel evaluates `n` first, so that closed terms are recognised in its cache. -/
def force {α : Type} (n : ℕ) (k : ℕ → α) : α := Nat.rec (k 0) (fun m _ => k (Nat.succ m)) n
def nthL {α : Type} (d : α) (l : List α) : ℕ → α := List.rec (fun _ => d) (fun a _ ih n => Nat.rec a (fun m _ => ih m) n) l
def lenL {α : Type} (l : List α) : ℕ := List.rec 0 (fun _ _ ih => Nat.succ ih) l
def blt (a b : ℕ) : Bool := Nat.ble (Nat.succ a) b
def shl (a n : ℕ) : ℕ := Nat.shiftLeft a n
def absd (a b : ℕ) : ℕ := Nat.add (Nat.sub a b) (Nat.sub b a)
/-- digit `i` of `x` in base `2^w` -/
def dig (w x i : ℕ) : ℕ := Nat.mod (Nat.shiftRight x (Nat.mul w i)) (Nat.pow 2 w)
/-- `2^0 + 2^s + ... ` (`n` terms) -/
def ones (s n : ℕ) : ℕ := Nat.div (Nat.sub (Nat.pow 2 (Nat.mul s n)) 1) (Nat.sub (Nat.pow 2 s) 1)

/-! constants: `sqrt5` is represented by `rho` modulo `Th = rho^2 - 5` -/
def rho : ℕ := 0x100000000000000000000000000000000
def Th : ℕ := 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffb
/-- width of the fields of packed vectors -/
def kK : ℕ := 288
/-- number of class slots is `2^lC` -/
def lC : ℕ := 11
def nC : ℕ := 2048
/-- residue of `(a-oa) + (b-ob) sqrt5` -/
def res (oa ob a b : ℕ) : ℕ := Nat.mod (Nat.add (Nat.add a (Nat.sub Th oa)) (Nat.mul rho (Nat.add b (Nat.sub Th ob)))) Th

/-! the 120 automorphisms as packed tables; index `r + 120` means `r` followed by complex conjugation -/
def GT : ℕ := 0x465701238a9b574623018a9b912a4307865b2a910743865b930a5126874b0a932651874b5306974a812b06534a97812b4127965a830b27415a96830b465710329b8a574632109b8a803b4217965a3b801742965a821b5036974a1b823650974a5216874b903a16524b87903a4037865b921a37405b86921a64750123a8b975642301a8b9b1286305a47928b10563a479b3087124a56908b32471a5697304b568a129047368b5a1296125b478a309256178b4a30964751032b9a875643210b9a8a0396215b47839a01562b478a2197034b56819a23470b5687214a569b038147269a5b0386035a479b218356079a4b2181b8263054a97821b05634a970a9362154b87930a15624b8702138a9b456713029b8a4567956a830b42176a950b834217856b921a43076b851a9243073b8071245a96803b24715a962a9170345b86912a34705b8620318a9b547631209b8a5476947a812b50367a942b815036847b903a51267b843a90512619a2430768b5a219074368b508b3421769a5b308174269a50213a8b967451302b9a86745b748a309621548b709a36215a749b218630549a718b2630539a0512678b4a039265178b428b1503679a4b128365079a42031a8b976543120b9a87654b658a129703458b629a17034a659b038712459a638b071242561874b09a361254b8709a32741a5690b83412769a50b8349a7812b0563a7492b8105636b85a1290743856b29a1074389ab45670123ab89674501233560974a18b260354a9718b23740b5681a92403768b51a9248b7903a1562b7483a9015626a95b0381742956a38b0174298ba45671032ba98674510320473865b29a173045b8629a10653a4792b81530679a42b8159a6830b2471a6590b8324717b84a3092651847b09a3265189ab54762301ab89765423011472965a38b072145a9638b01652b4783a90521678b43a9058b6921a3470b6581a9234707a94b2183650947a18b2365098ba54763210ba9876543210
def ADJ : ℕ := 0x4ca8c513a235c2cc1338c343aa25a1a58554
def adjb (u v : ℕ) : ℕ := Nat.mod (Nat.shiftRight ADJ (Nat.add (Nat.mul 12 u) v)) 2
def nib (P v : ℕ) : ℕ := Nat.mod (Nat.shiftRight P (Nat.mul 4 v)) 16
def pc (r : ℕ) : ℕ := dig 48 GT r
def vp (r v : ℕ) : ℕ := nib (pc r) v
def autOK : Bool := allR 120 fun r => allR 12 fun u => sel (blt (vp r u) 12) (allR 12 fun v => Nat.beq (adjb (vp r u) (vp r v)) (adjb u v)) false
def trip (a b c : ℕ) : ℕ := Nat.add a (Nat.add (Nat.mul 16 b) (Nat.mul 256 c))
def fl (r : ℕ) : ℕ := trip (vp r 0) (vp r 2) (vp r 8)
def ap3 (P f : ℕ) : ℕ := trip (nib P (nib f 0)) (nib P (nib f 1)) (nib P (nib f 2))
def ipc (q : ℕ) : ℕ := sumR 12 fun v => shl v (Nat.mul 4 (vp q v))
def FT : ℕ := sumR 120 fun r => shl r (Nat.mul 8 (fl r))
def ixf (f : ℕ) : ℕ := dig 8 FT f
/-- index of `g_k o g_q`, verified; 1000 if the verification fails -/
def cmp (k q : ℕ) : ℕ := force (ixf (ap3 (pc k) (fl q))) fun f => sel (blt f 120) (sel (allR 12 fun v => Nat.beq (vp f v) (vp k (vp q v))) f 1000) 1000
/-- index `r` with `g_q o g_r = g_f`, verified; 1000 if the verification fails -/
def dvd (q f : ℕ) : ℕ := force (ixf (ap3 (ipc q) (fl f))) fun r => sel (blt r 120) (sel (allR 12 fun v => Nat.beq (vp f v) (vp q (vp r v))) r 1000) 1000
def lo (k : ℕ) : ℕ := Nat.mod k 120
def hi (k : ℕ) : ℕ := Nat.div k 120
/-- composition of two elements of the group of order 240 -/
def gm (h k : ℕ) : ℕ := Nat.add (cmp (lo h) (lo k)) (Nat.mul 120 (Nat.mod (Nat.add (hi h) (hi k)) 2))
/-- index `r` with `q r = k q'` -/
def rix (k q q' : ℕ) : ℕ := force (cmp (lo k) q') fun f => sel (blt f 120) (Nat.add (dvd q f) (Nat.mul 120 (hi k))) 1000

/-! letters `3v+c`: `c = 0` is `z_v`, `c = 1` is `w_v = x_v + i y_v`, `c = 2` is the conjugate of `w_v` -/
def tw (b c : ℕ) : ℕ := sel (Nat.beq b 0) c (Nat.mod (Nat.mul 2 c) 3)
def act (r j : ℕ) : ℕ := Nat.add (Nat.mul 3 (vp (lo r) (Nat.div j 3))) (tw (hi r) (Nat.mod j 3))
def cjL (j : ℕ) : ℕ := Nat.add (Nat.mul 3 (Nat.div j 3)) (tw 1 (Nat.mod j 3))
/-- width of the exact codes of monomials -/
def wW : ℕ := 112
def codeL (B : ℕ) (l : List ℕ) : ℕ := sumL l fun j => Nat.pow B j
/-- the codes of the 240 images of a letter -/
def PK (j : ℕ) : ℕ := sumR 240 fun r => shl (Nat.pow 8 (act r j)) (Nat.mul wW r)
def IL (l : List ℕ) : ℕ := sumL l PK

/-! table of classes, perfect hash (only the test in `put` matters for the proof) -/
structure Tab where
  DISP : ℕ
  REP : ℕ
  RND : ℕ
  MSK : ℕ
section
variable (T : Tab)
def cr (j : ℕ) : ℕ := dig 40 T.RND j
def PJ (j : ℕ) : ℕ := sumR 240 fun r => shl (cr T (act r j)) (Nat.mul 40 r)
def JL (l : List ℕ) : ℕ := sumL l (PJ T)
def oJ : ℕ := ones 40 240
def hJ : ℕ := shl oJ 39
def MSKp : ℕ := Nat.mul T.MSK oJ
def hs0 (J : ℕ) : ℕ := Nat.mod (Nat.land J (MSKp T)) 0xffffffffff
def hsh (J : ℕ) : ℕ := Nat.shiftRight (Nat.mul (hs0 T J) (hs0 T J)) 24
def cid (J : ℕ) : ℕ := Nat.mod (Nat.add (Nat.div (hsh T J) 512) (dig lC T.DISP (Nat.mod (hsh T J) 512))) nC
def repA (n : ℕ) : ℕ → List ℕ := Nat.rec (fun _ => []) (fun _ ih x => force (Nat.mod x 64) fun j => sel (blt j 36) (j :: ih (Nat.shiftRight x 6)) []) n
def rep (i : ℕ) : List ℕ := repA 7 (dig 42 T.REP i)
/-- marks (bit 0 of each field) of the fields of `J` equal to `c` -/
def mrk (J c : ℕ) : ℕ := Nat.shiftRight (Nat.sub (Nat.land (Nat.sub (Nat.add J hJ) (Nat.mul c oJ)) hJ) (Nat.land (Nat.sub (Nat.sub (Nat.add J hJ) (Nat.mul c oJ)) oJ) hJ)) 39
def pV : ℕ := sumR 240 fun p => shl p (Nat.mul 40 (Nat.sub 239 p))
/-- position of the lowest field of `J` equal to `c` -/
def pos (J c : ℕ) : ℕ := dig 40 (Nat.mul (Nat.sub (mrk J c) (Nat.land (mrk J c) (Nat.pred (mrk J c)))) pV) 239
def cJ (i : ℕ) : ℕ := sumL (rep T i) (cr T)
def cI (i : ℕ) : ℕ := codeL 8 (rep T i)
def BIG (n : ℕ) : ℕ := Nat.pow 2 (Nat.mul kK n)
/-- the number `d` at the class of a monomial with image codes `I`; a failed test gives a number that is too large for the final test -/
def put (d I J : ℕ) : ℕ := force (cid T J) fun i => force (pos J (cJ T i)) fun p =>
  sel (blt p 240) (sel (Nat.beq (dig wW I p) (cI T i)) (shl d (Nat.mul kK i)) (BIG nC)) (BIG nC)
def putL (d : ℕ) (l : List ℕ) : ℕ := put T d (IL l) (JL T l)
end

/-! blocks: `sum G_ij S(v_i, v_j)` with `G = B^T Q B`; the matrix `L` proves that `Q` is positive semidefinite -/
structure Blk where
  m : ℕ
  ch : ℕ
  wa : ℕ
  wb : ℕ
  Qa : ℕ
  Qb : ℕ
  wl : ℕ
  Ld : ℕ
  ob : ℕ
  cnt : ℕ → ℕ
  gq : ℕ → ℕ → ℕ
  col : ℕ → ℕ → List (ℕ × ℕ × ℕ)
def tri (l k : ℕ) : ℕ := Nat.add (Nat.div (Nat.mul l (Nat.succ l)) 2) k
def half (w : ℕ) : ℕ := Nat.pow 2 (Nat.pred w)
def kP : ℕ := 0x1000000000000
def sP : ℕ := 0x23c6ef372fe94
section
variable (b : Blk)
def qa (l k : ℕ) : ℕ := dig b.wa b.Qa (sel (Nat.ble k l) (tri l k) (tri k l))
def qb (l k : ℕ) : ℕ := dig b.wb b.Qb (sel (Nat.ble k l) (tri l k) (tri k l))
def qr (l k : ℕ) : ℕ := res (half b.wa) (half b.wb) (qa b l k) (qb b l k)
def br (e : ℕ × ℕ × ℕ) : ℕ := res b.ob b.ob e.2.1 e.2.2
/-- row `l` of `Q B` at generator `(y,u)` -/
def QB (y u l : ℕ) : ℕ := Nat.mod (sumL (b.col y u) fun e => force e.1 fun k => Nat.mul (qr b l k) (br b e)) Th
def gij (H : ℕ → List (ℕ × Bool)) (x t y u : ℕ) : ℕ := Nat.mod (Nat.mul (lenL (H b.ch)) (sumL (b.col x t) fun e => force e.1 fun l => Nat.mul (br b e) (QB b y u l))) Th
def NB (x : ℕ) : ℕ := sumR (b.cnt x) fun t => sumL (b.col x t) fun e => Nat.add (absd e.2.1 b.ob) (Nat.mul 3 (absd e.2.2 b.ob))
def QN : ℕ := Nat.add (Nat.pow 2 b.wa) (Nat.mul 3 (Nat.pow 2 b.wb))
/-! positivity: `F = kP a + sP b - L L^T` is diagonally dominant with the margin `|b|` for the error of `sP/kP` -/
def ld (l k : ℕ) : ℕ := dig b.wl b.Ld (tri l k)
def ls (l n : ℕ) : ℕ := sumR n fun j => ld b l j
def lp (l k n : ℕ) : ℕ := sumR n fun j => Nat.mul (ld b l j) (ld b k j)
/-- for `k <= l` the entry `F l k` is the difference of these two numbers -/
def fp (l k : ℕ) : ℕ := Nat.add (Nat.add (Nat.mul (qa b l k) kP) (Nat.mul (qb b l k) sP)) (Nat.mul (half b.wl) (Nat.add (ls b l (Nat.succ k)) (ls b k (Nat.succ k))))
def fm (l k : ℕ) : ℕ := Nat.add (Nat.add (Nat.mul (half b.wa) kP) (Nat.mul (half b.wb) sP)) (Nat.add (lp b l k (Nat.succ k)) (Nat.mul (Nat.succ k) (Nat.mul (half b.wl) (half b.wl))))
def ab (l k : ℕ) : ℕ := absd (qb b l k) (half b.wb)
def fa (l k : ℕ) : ℕ := Nat.add (absd (fp b l k) (fm b l k)) (ab b l k)
def psdOK : Bool := allR b.m fun k => Nat.ble (Nat.add (Nat.add (fm b k k) (ab b k k)) (sumR b.m fun l => sel (Nat.beq l k) 0 (sel (Nat.ble k l) (fa b l k) (fa b k l)))) (fp b k k)
/-! the symmetry list of a block is a group and the signs are multiplicative -/
def enc (e : ℕ × Bool) : ℕ := Nat.add (Nat.mul 2 e.1) (sel e.2 1 0)
def xnb (a b : Bool) : Bool := sel a b (sel b false true)
def chOK (ch : List (ℕ × Bool)) : Bool := sel (blt (lenL ch) 256) (sel (allL ch fun e => blt e.1 240)
  (allL ch fun h => Nat.beq (sumL ch fun k => Nat.pow 256 (enc (gm h.1 k.1, xnb h.2 k.2))) (sumL ch fun k => Nat.pow 256 (enc k))) false) false
end

/-! sectors: the generators of the blocks are `q . a` with `a` from a common list of representatives -/
structure Sec where
  nr : ℕ
  reps : List (List ℕ)
  blks : List Blk
/-- list of the different images of a monomial (from its vector of codes `J`): number, representatives, table of indices -/
def scan (J nr : ℕ) : ℕ := (Nat.rec (fun n R X _ => Nat.add n (Nat.add (shl R 8) (shl X 2048)))
  (fun r ih n R X U => sel (Nat.beq (dig 40 U r) 0) (ih (Nat.succ n) (Nat.add R (shl r (Nat.mul 8 n))) (Nat.add X (Nat.mul n (mrk J (dig 40 J r)))) (Nat.add U (mrk J (dig 40 J r)))) (ih n R X U)) nr : ℕ → ℕ → ℕ → ℕ → ℕ) 0 0 0 0
section
variable (T : Tab) (H : ℕ → List (ℕ × Bool)) (s : Sec)
def nre : ℕ := lenL s.reps
def rp (x : ℕ) : List ℕ := nthL [] s.reps x
def Im (y : ℕ) : ℕ := IL (rp s y)
def scn (y : ℕ) : ℕ := scan (JL T (rp s y)) s.nr
def nim (y : ℕ) : ℕ := Nat.mod (scn T s y) 256
def rim (y t : ℕ) : ℕ := Nat.mod (Nat.shiftRight (scn T s y) (Nat.mul 8 (Nat.succ t))) 256
def idx (y r : ℕ) : ℕ := dig 40 (Nat.shiftRight (scn T s y) 2048) r
def idxOK (y r : ℕ) : Bool := sel (blt r 240) (sel (blt (idx T s y r) (nim T s y)) (force (rim T s y (idx T s y r)) fun r' => sel (blt r' 240) (Nat.beq (dig wW (Im s y) r) (dig wW (Im s y) r')) false) false) false
/-- sum of the images `q^{-1} k q'` of representative `y` over the elements `k` with sign `sg` -/
def etab (y c q q' : ℕ) (sg : Bool) : ℕ := sumL (H c) fun e => sel (xnb e.2 sg) (force (rix e.1 q q') fun r =>
  sel (idxOK T s y r) (shl 1 (Nat.mul kK (idx T s y r))) (BIG (nim T s y))) 0
def pm (n g Ep Em : ℕ) : ℕ := sel (blt Ep (BIG n)) (sel (blt Em (BIG n)) (Nat.add (Nat.mul g Ep) (Nat.mul (Nat.sub Th g) Em)) (BIG n)) (BIG n)
def phi (x y : ℕ) : ℕ := sumL s.blks fun b => sumR (b.cnt x) fun t => force (b.gq x t) fun q => sumR (b.cnt y) fun u => force (b.gq y u) fun q' => force b.ch fun c =>
  pm (nim T s y) (gij b H x t y u) (etab T H s y c q q' true) (etab T H s y c q q' false)
def phiT (x y : ℕ) : ℕ := sumL s.blks fun b => Nat.mul (Nat.mul (b.cnt x) (b.cnt y)) (Nat.mul (Nat.mul 2 (lenL (H b.ch))) Th)
def phiN (x y : ℕ) : ℕ := sumL s.blks fun b => Nat.mul (Nat.mul (Nat.mul (lenL (H b.ch)) (Nat.mul 2 (lenL (H b.ch)))) (QN b)) (Nat.mul (NB b x) (NB b y))
def Ia (x : ℕ) : ℕ := sumL (rp s x) fun j => force (cjL j) PK
def Ja (x : ℕ) : ℕ := sumL (rp s x) fun j => force (cjL j) (PJ T)
def Ib (y r : ℕ) : ℕ := sumL (rp s y) fun j => force (act r j) PK
def Jb (y r : ℕ) : ℕ := sumL (rp s y) fun j => force (act r j) (PJ T)
def term (x y : ℕ) : ℕ := sumR (nim T s y) fun t => force (Nat.mod (dig kK (phi T H s x y) t) Th) fun d => sel (Nat.beq d 0) 0
   (force (rim T s y t) fun r => put T (Nat.mod (Nat.mul (sel (Nat.beq x y) 1 2) d) Th) (Nat.add (Ia s x) (Ib s y r)) (Nat.add (Ja T s x) (Jb T s y r)))
def phiOK (x y : ℕ) : Bool := sel (blt (phi T H s x y) (BIG (nim T s y))) (sel (blt (phiT H s x y) (Nat.pow 2 kK)) (blt (Nat.mul 8 (phiN H s x y)) rho) false) false
def secP : ℕ := sumR (nre s) fun y => sumR (Nat.succ y) fun x => sel (phiOK T H s x y) (term T H s x y) (BIG nC)
def secN : ℕ := sumR (nre s) fun y => sumR (Nat.succ y) fun x => Nat.mul 2 (phiN H s x y)
def secT : ℕ := sumR (nre s) fun y => Nat.mul (Nat.succ y) (Nat.mul (nim T s y) Th)
def repOK (x : ℕ) : Bool := sel (Nat.ble (lenL (rp s x)) 3) (allL (rp s x) fun j => blt j 36) false
def blkOK (nch : ℕ) (b : Blk) : Bool := sel (blt b.ch nch) (sel (allR (nre s) fun x => allR (b.cnt x) fun t => sel (blt (b.gq x t) 120) (allL (b.col x t) fun e => blt e.1 b.m) false) (sel (psdOK b) (sel (Nat.ble (half b.wa) Th) (sel (Nat.ble (half b.wb) Th) (Nat.ble b.ob Th) false) false) false) false) false
def secOK (nch : ℕ) : Bool := sel (allR (nre s) (repOK s)) (allL s.blks (blkOK s nch)) false
end

/-! vectors indexed by classes -/
def sumD (f : ℕ → ℕ → ℕ) (dep : ℕ) : ℕ → ℕ → ℕ := Nat.rec (fun P lo => f lo P)
  (fun d ih P lo => Nat.add (ih (Nat.mod P (Nat.pow 2 (Nat.mul kK (Nat.pow 2 d)))) lo) (ih (Nat.shiftRight P (Nat.mul kK (Nat.pow 2 d))) (Nat.add lo (Nat.pow 2 d)))) dep
/-- sum of `f i d` over all slots `i` with contents `d`; too large if `P` is not a vector -/
def bnd (f : ℕ → ℕ → ℕ) (P : ℕ) : ℕ := sel (blt P (BIG nC)) (sumD (fun i d => force (Nat.mod d Th) fun d => sel (Nat.beq d 0) 0 (force i fun i => f i d)) lC P 0) (BIG nC)
def rz (c : ℤ × ℤ) : ℕ := Nat.mod (Nat.add (Int.toNat (Int.emod c.1 Th)) (Nat.mul rho (Int.toNat (Int.emod c.2 Th)))) Th
/-- a pair `(a, a+1)` = `(w_v, conj w_v)` in a sorted list and the rest of the list; first component 0 if there is none -/
def fpA (l : List ℕ) : ℕ → ℕ × List ℕ := List.rec (fun a => (0, [a])) (fun b t ih a => sel (sel (Nat.beq (Nat.mod a 3) 1) (Nat.beq b (Nat.succ a)) false) (a, t) ((ih b).1, a :: (ih b).2)) l
def fpr (l : List ℕ) : ℕ × List ℕ := List.rec (0, []) (fun a t _ => fpA t a) l
section
variable (T : Tab)
def scal (c : ℤ × ℤ) (R : ℕ) : ℕ := force (rz c) fun c => bnd (fun i d => shl (Nat.mod (Nat.mul c d) Th) (Nat.mul kK i)) R
def mulM (R : ℕ) : ℕ := bnd (fun i d => sel (Nat.ble (lenL (rep T i)) 6) (sumR 12 fun v => put T d (Nat.add (PK (Nat.mul 3 v)) (IL (rep T i))) (Nat.add (PJ T (Nat.mul 3 v)) (JL T (rep T i)))) (BIG nC)) R
/-- the vector `R` multiplied by a polynomial in `M` (Horner) -/
def ap (R : ℕ) (p : List (ℤ × ℤ)) : ℕ := List.rec 0 (fun c _ ih => Nat.add (scal c R) (mulM T ih)) p
/-- replaces `w_v conj w_v` by `1 - z_v^2`; `d` and `e` are residues of opposite numbers -/
def nfT (fuel : ℕ) : ℕ → ℕ → List ℕ → ℕ := Nat.rec (fun d _ l => putL T d l) (fun _ ih d e l => force (fpr l).1 fun a => sel (Nat.beq a 0) (putL T d l)
   (Nat.add (ih d e (fpr l).2) (ih e d (Nat.pred a :: Nat.pred a :: (fpr l).2)))) fuel
def nfV (R : ℕ) : ℕ := bnd (fun i d => sel (Nat.beq (fpr (rep T i)).1 0) (shl d (Nat.mul kK i)) (nfT T 3 d (Nat.sub Th d) (rep T i))) R
end

/-! certificate: multiplier polynomials in `M` with their sectors, and the negative target `tc(M) + sum of monomials`; coefficients `(a,b)` mean `a + b sqrt5` -/
structure Cert where
  tab : Tab
  chs : List (List (ℕ × Bool))
  parts : List (List (ℤ × ℤ) × List Sec)
  tc : List (ℤ × ℤ)
  tg : List (List ℕ × ℤ × ℤ)
def nmz (c : ℤ × ℤ) : ℕ := Nat.add (Int.natAbs c.1) (Nat.mul 3 (Int.natAbs c.2))
def apN (ν : ℕ) (p : List (ℤ × ℤ)) : ℕ := List.rec 0 (fun c _ ih => Nat.add (Nat.mul (nmz c) ν) (Nat.mul 12 ih)) p
section
variable (C : Cert)
def Cert.H (c : ℕ) : List (ℕ × Bool) := nthL [] C.chs c
def Cert.partP (p : List (ℤ × ℤ) × List Sec) : ℕ := ap C.tab (sumL p.2 fun s => secP C.tab C.H s) p.1
def Cert.vP : ℕ := Nat.add (Nat.add (sumL C.parts C.partP) (ap C.tab (putL C.tab 1 []) C.tc)) (sumL C.tg fun t => putL C.tab (rz t.2) t.1)
def Cert.vT : ℕ := Nat.mul (Nat.add (Nat.mul (Nat.succ (lenL C.parts)) (Nat.mul 13 nC)) (lenL C.tg)) Th
def Cert.vN : ℕ := Nat.add (Nat.add (sumL C.parts fun p => apN (sumL p.2 fun s => secN C.H s) p.1) (apN 1 C.tc)) (sumL C.tg fun t => nmz t.2)
def Cert.chk1 : Bool := sel autOK (sel (allL C.chs chOK) (sel (allL C.parts fun p => allL p.2 fun s => secOK s (lenL C.chs)) (allL C.tg fun t => sel (Nat.ble (lenL t.1) 7) (allL t.1 fun j => blt j 36) false) false) false) false
def Cert.chkT : Bool := sel (blt C.vT (Nat.pow 2 kK)) (sel (allL C.parts fun p => sel (blt (sumL p.2 fun s => secT C.tab s) (Nat.pow 2 kK)) (blt (Nat.mul 8 (sumL p.2 fun s => secN C.H s)) rho) false) (blt (Nat.mul 64 C.vN) rho) false) false
def err2 (d a b : ℕ) : ℕ := sel (sel (Nat.beq (res (half 128) (half 128) a b) d) (blt (Nat.mul 4 (Nat.add (absd a (half 128)) (Nat.mul 3 (absd b (half 128))))) rho) false)
  (Nat.add (absd (Nat.add (Nat.mul a kP) (Nat.mul b sP)) (Nat.add (Nat.mul (half 128) kP) (Nat.mul (half 128) sP))) (absd b (half 128))) (BIG nC)
/-- bound (in units of `1/kP`) for the absolute value of the small number with residue `d` -/
def err (d : ℕ) : ℕ := force (Nat.mod (Nat.add d (half 128)) rho) fun a => force (Nat.div (Nat.add d (half 128)) rho) fun b =>
  sel (blt b (half 128)) (err2 d a (Nat.add b (half 128))) (err2 d (Nat.add a 5) (Nat.sub b (half 128)))
/-- the L1 norm of the residual, in units of `1/kP`; an exact certificate has the value 0 -/
def Cert.resid : ℕ := force (nfV C.tab C.vP) fun P => sel (blt P (BIG nC)) (sumD (fun _ d => force (Nat.mod d Th) fun d => sel (Nat.beq d 0) 0 (err d)) lC P 0) (BIG nC)
/-- the final test: the residual is at most `eps / kP` -/
def Cert.chk2 (eps : ℕ) : Bool := sel (Nat.ble C.resid eps) (blt eps (BIG nC)) false
end
end
end IcoSOS

namespace IcoSOS
open Finset

/-! ## 2. Loops -/

theorem sumR_eq (n : ℕ) (f : ℕ → ℕ) : sumR n f = ∑ i ∈ range n, f i := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sum_range_succ, ← ih]; exact Nat.add_comm (f n) (sumR n f)

theorem sumL_eq {α : Type} (l : List α) (f : α → ℕ) : sumL l f = (l.map f).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.map_cons, List.sum_cons, ← ih]; rfl

theorem sumL_nil {α : Type} (f : α → ℕ) : sumL [] f = 0 := rfl
theorem sumL_cons {α : Type} (a : α) (l : List α) (f : α → ℕ) : sumL (a :: l) f = f a + sumL l f := rfl
theorem sumR_succ (n : ℕ) (f : ℕ → ℕ) : sumR (n + 1) f = f n + sumR n f := rfl

@[simp] theorem sel_true {α : Type} (x y : α) : sel true x y = x := rfl
@[simp] theorem sel_false {α : Type} (x y : α) : sel false x y = y := rfl

theorem sel_and {a b : Bool} : sel a b false = true ↔ a = true ∧ b = true := by cases a <;> simp

theorem allR_iff (n : ℕ) (f : ℕ → Bool) : allR n f = true ↔ ∀ i < n, f i = true := by
  induction n with
  | zero => simp [allR]
  | succ n ih =>
    have e : allR (n + 1) f = sel (f n) (allR n f) false := rfl
    rw [e, sel_and, ih]
    constructor
    · rintro ⟨h1, h2⟩ i hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | h
      · exact h2 i h
      · exact h ▸ h1
    · intro h
      exact ⟨h n (Nat.lt_succ_self n), fun i hi => h i (Nat.lt_succ_of_lt hi)⟩

theorem allL_iff {α : Type} (l : List α) (f : α → Bool) : allL l f = true ↔ ∀ a ∈ l, f a = true := by
  induction l with
  | nil => simp [allL]
  | cons a l ih =>
    have e : allL (a :: l) f = sel (f a) (allL l f) false := rfl
    rw [e, sel_and, ih, List.forall_mem_cons]

theorem force_eq {α : Type} (n : ℕ) (k : ℕ → α) : force n k = k n := by cases n <;> rfl

theorem lenL_eq {α : Type} (l : List α) : lenL l = l.length := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.length_cons, ← ih]; rfl

theorem blt_iff {a b : ℕ} : blt a b = true ↔ a < b := Iff.of_eq Nat.ble_eq

theorem shl_eq (a n : ℕ) : shl a n = a * 2 ^ n := Nat.shiftLeft_eq a n

theorem dig_eq (w x i : ℕ) : dig w x i = x / 2 ^ (w * i) % 2 ^ w := by
  change (x >>> (w * i)) % 2 ^ w = _
  rw [Nat.shiftRight_eq_div_pow]

theorem absd_cast (a b : ℕ) : ((absd a b : ℕ) : ℤ) = |(a : ℤ) - b| := by
  change (((a - b) + (b - a) : ℕ) : ℤ) = _
  rcases le_total a b with h | h
  · rw [abs_of_nonpos (by omega)]; omega
  · rw [abs_of_nonneg (by omega)]; omega

/-! ## 3. Digits -/

theorem digits_lt (w : ℕ) (d : ℕ → ℕ) (n : ℕ) (h : ∀ i < n, d i < 2 ^ w) :
    ∑ i ∈ range n, d i * 2 ^ (w * i) < 2 ^ (w * n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ]
    have h1 := ih fun i hi => h i (Nat.lt_succ_of_lt hi)
    have h2 : d n + 1 ≤ 2 ^ w := h n (Nat.lt_succ_self n)
    calc _ < 2 ^ (w * n) + d n * 2 ^ (w * n) := by omega
      _ = (d n + 1) * 2 ^ (w * n) := by ring
      _ ≤ 2 ^ w * 2 ^ (w * n) := Nat.mul_le_mul_right _ h2
      _ = 2 ^ (w * (n + 1)) := by rw [← pow_add]; congr 1; ring

theorem digit (w : ℕ) (i : ℕ) : ∀ (n : ℕ) (d : ℕ → ℕ), (∀ j < n, d j < 2 ^ w) → i < n →
    dig w (∑ j ∈ range n, d j * 2 ^ (w * j)) i = d i := by
  induction i with
  | zero =>
    intro n d h hi
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have e : ∑ j ∈ range (m + 1), d j * 2 ^ (w * j) = d 0 + 2 ^ w * ∑ j ∈ range m, d (j + 1) * 2 ^ (w * j) := by
      rw [sum_range_succ', add_comm, mul_sum]
      congr 1
      · simp
      · exact sum_congr rfl fun j _ => by rw [mul_add, pow_add]; ring
    rw [dig_eq, e, mul_zero, pow_zero, Nat.div_one, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (h 0 hi)]
  | succ i ih =>
    intro n d h hi
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have e : ∑ j ∈ range (m + 1), d j * 2 ^ (w * j) = d 0 + 2 ^ w * ∑ j ∈ range m, d (j + 1) * 2 ^ (w * j) := by
      rw [sum_range_succ', add_comm, mul_sum]
      congr 1
      · simp
      · exact sum_congr rfl fun j _ => by rw [mul_add, pow_add]; ring
    have h1 := ih m (fun j => d (j + 1)) (fun j hj => h (j + 1) (by omega)) (by omega)
    rw [dig_eq] at h1
    rw [dig_eq, e, show w * (i + 1) = w + w * i by ring, pow_add, ← Nat.div_div_eq_div_mul,
      Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt (h 0 (by omega)), zero_add]
    exact h1

theorem sumD_eq (f : ℕ → ℕ → ℕ) (dep : ℕ) : ∀ P lo, P < 2 ^ (kK * 2 ^ dep) →
    sumD f dep P lo = ∑ i ∈ range (2 ^ dep), f (lo + i) (dig kK P i) := by
  induction dep with
  | zero =>
    intro P lo h
    rw [pow_zero, mul_one] at h
    rw [pow_zero, sum_range_one, dig_eq, mul_zero, pow_zero, Nat.div_one, Nat.mod_eq_of_lt h]
    rfl
  | succ d ih =>
    intro P lo h
    have e : sumD f (d + 1) P lo = sumD f d (P % 2 ^ (kK * 2 ^ d)) lo + sumD f d (P >>> (kK * 2 ^ d)) (lo + 2 ^ d) := rfl
    have h2 : P >>> (kK * 2 ^ d) < 2 ^ (kK * 2 ^ d) := by
      rw [Nat.shiftRight_eq_div_pow]
      apply Nat.div_lt_of_lt_mul
      rw [← pow_add]
      calc P < _ := h
        _ = _ := by congr 1; ring
    rw [e, ih _ _ (Nat.mod_lt _ (by positivity)), ih _ _ h2, pow_succ, mul_two, sum_range_add]
    congr 1
    · refine sum_congr rfl fun i hi => ?_
      have hi' : i + 1 ≤ 2 ^ d := mem_range.mp hi
      congr 1
      obtain ⟨t, ht⟩ : ∃ t, kK * 2 ^ d = kK * i + (kK + t) := by
        obtain ⟨s, hs⟩ := Nat.exists_eq_add_of_le hi'
        exact ⟨kK * s, by rw [hs]; ring⟩
      rw [dig_eq, dig_eq, ht, pow_add, Nat.mod_mul_right_div_self, pow_add, Nat.mod_mul_right_mod]
    · refine sum_congr rfl fun i _ => ?_
      rw [add_assoc, dig_eq, dig_eq, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, ← pow_add]
      congr 5
      ring

/-! ## 4. The ring of the coefficients and its residues -/

abbrev R5 := Zsqrtd 5

theorem rho_sq : ((rho : ℕ) : ZMod Th) * ((rho : ℕ) : ZMod Th) = ((5 : ℤ) : ZMod Th) := by
  have h : rho * rho = Th + 5 := by decide +kernel
  rw [← Nat.cast_mul, h, Nat.cast_add, ZMod.natCast_self, zero_add]
  norm_num

/-- the residue: `sqrt5` goes to `rho` -/
def piR : R5 →+* ZMod Th := Zsqrtd.lift ⟨((rho : ℕ) : ZMod Th), rho_sq⟩

theorem piR_apply (x : R5) : piR x = ((x.re + x.im * (rho : ℤ) : ℤ) : ZMod Th) := by
  simp [piR, Zsqrtd.lift]

theorem s5_sq : Real.sqrt 5 * Real.sqrt 5 = ((5 : ℤ) : ℝ) := by
  rw [Real.mul_self_sqrt (by norm_num)]; norm_num

noncomputable def toR : R5 →+* ℝ := Zsqrtd.lift ⟨Real.sqrt 5, s5_sq⟩

theorem toR_apply (x : R5) : toR x = (x.re : ℝ) + x.im * Real.sqrt 5 := by
  simp [toR, Zsqrtd.lift]

/-- a norm on the coefficients -/
def nm (x : R5) : ℕ := x.re.natAbs + 3 * x.im.natAbs

theorem nm_zero : nm 0 = 0 := rfl
theorem nm_one : nm 1 = 1 := rfl

theorem nm_neg (x : R5) : nm (-x) = nm x := by simp [nm]

theorem nm_add (x y : R5) : nm (x + y) ≤ nm x + nm y := by
  have h1 := Int.natAbs_add_le x.re y.re
  have h2 := Int.natAbs_add_le x.im y.im
  simp only [nm, Zsqrtd.re_add, Zsqrtd.im_add]
  omega

theorem nm_mul (x y : R5) : nm (x * y) ≤ nm x * nm y := by
  have h1 : (x * y).re.natAbs ≤ x.re.natAbs * y.re.natAbs + 5 * (x.im.natAbs * y.im.natAbs) := by
    rw [Zsqrtd.re_mul]
    refine (Int.natAbs_add_le _ _).trans ?_
    simp only [Int.natAbs_mul]
    apply le_of_eq
    simp [mul_assoc]
  have h2 : (x * y).im.natAbs ≤ x.re.natAbs * y.im.natAbs + x.im.natAbs * y.re.natAbs := by
    rw [Zsqrtd.im_mul]
    refine (Int.natAbs_add_le _ _).trans ?_
    simp only [Int.natAbs_mul]
    exact le_rfl
  have e : nm x * nm y = x.re.natAbs * y.re.natAbs + 9 * (x.im.natAbs * y.im.natAbs) +
      3 * (x.re.natAbs * y.im.natAbs + x.im.natAbs * y.re.natAbs) := by
    simp only [nm]; ring
  rw [e]
  simp only [nm] at h1 h2 ⊢
  omega

theorem nm_sum {ι : Type} (s : Finset ι) (f : ι → R5) : nm (∑ i ∈ s, f i) ≤ ∑ i ∈ s, nm (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [nm]
  | insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha]
    exact (nm_add _ _).trans (Nat.add_le_add_left ih _)

/-- the residue determines small numbers -/
theorem piR_inj {x : R5} (h : piR x = 0) (hs : 2 * nm x < rho) : x = 0 := by
  rw [piR_apply, ZMod.intCast_zmod_eq_zero_iff_dvd] at h
  have e : (Th : ℤ) = (rho : ℤ) * rho - 5 := by decide +kernel
  have hr : (100 : ℤ) < rho := by decide +kernel
  have ha : 2 * |x.re| + 6 * |x.im| < rho := by
    have : 2 * x.re.natAbs + 6 * x.im.natAbs < rho := by simp only [nm] at hs; omega
    have h3 : ((2 * x.re.natAbs + 6 * x.im.natAbs : ℕ) : ℤ) < (rho : ℤ) := by exact_mod_cast this
    simpa using h3
  have h0 : x.re + x.im * (rho : ℤ) = 0 := by
    apply Int.eq_zero_of_abs_lt_dvd h
    have h1 : |x.re + x.im * (rho : ℤ)| ≤ |x.re| + |x.im| * rho := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_of_pos (show (0 : ℤ) < rho by omega)]
    rw [e]
    have h5 : |x.im| ≤ (rho : ℤ) - 1 - |x.im| := by
      have := abs_nonneg x.re
      have := abs_nonneg x.im
      omega
    nlinarith [abs_nonneg x.re, abs_nonneg x.im]
  have him : x.im = 0 := by
    by_contra hne
    have h1 : 1 ≤ |x.im| := Int.one_le_abs hne
    have h2 : |x.re| = |x.im| * rho := by
      rw [show x.re = -(x.im * rho) by linarith, abs_neg, abs_mul, abs_of_pos (show (0 : ℤ) < rho by omega)]
    nlinarith [abs_nonneg x.re]
  have hre : x.re = 0 := by rw [him] at h0; simpa using h0
  exact Zsqrtd.ext hre him

theorem piR_inj' {x y : R5} (h : piR x = piR y) (hx : 4 * nm x < rho) (hy : 4 * nm y < rho) : x = y := by
  have h1 : x + -y = 0 := by
    apply piR_inj
    · rw [map_add, map_neg, h, add_neg_cancel]
    · have := nm_add x (-y)
      rw [nm_neg] at this
      omega
  exact add_neg_eq_zero.mp h1

theorem rho_le : rho ≤ Th := by decide +kernel
theorem Th_pos : 0 < Th := by decide +kernel
theorem Th_le : Th ≤ 2 ^ kK := by decide +kernel

theorem res_cast (oa ob a b : ℕ) (ha : oa ≤ Th) (hb : ob ≤ Th) :
    ((res oa ob a b : ℕ) : ZMod Th) = piR ⟨(a : ℤ) - oa, (b : ℤ) - ob⟩ := by
  change (((a + (Th - oa) + rho * (b + (Th - ob))) % Th : ℕ) : ZMod Th) = _
  rw [ZMod.natCast_mod, piR_apply]
  push_cast [Nat.cast_sub ha, Nat.cast_sub hb]
  simp only [ZMod.natCast_self]
  ring

theorem modTh (d : ℕ) : ((Nat.mod d Th : ℕ) : ZMod Th) = (d : ZMod Th) := ZMod.natCast_mod d Th

end IcoSOS

namespace IcoSOS
open Finset

/-! ## 5. Letters, monomials and the average over the automorphisms -/

/-- the vertex of a letter -/
def vx (j : ℕ) : Fin 12 := Fin.ofNat 12 (j / 3)

/-- value of a letter: `z`, `w` or the conjugate of `w` -/
noncomputable def vl (z : Fin 12 → ℝ) (w : Fin 12 → ℂ) (j : ℕ) : ℂ :=
  if j % 3 = 0 then (z (vx j) : ℂ) else if j % 3 = 1 then w (vx j) else starRingEnd ℂ (w (vx j))

noncomputable def ev (z : Fin 12 → ℝ) (w : Fin 12 → ℂ) (l : List ℕ) : ℂ := (l.map (vl z w)).prod

def AdjP (g : Equiv.Perm (Fin 12)) : Prop := ∀ u v : Fin 12, adjb (g u).val (g v).val = adjb u.val v.val

open Classical in
/-- the automorphisms of the graph -/
noncomputable def Aut : Finset (Equiv.Perm (Fin 12)) := univ.filter AdjP

theorem mem_Aut {g : Equiv.Perm (Fin 12)} : g ∈ Aut ↔ AdjP g := by simp [Aut]

theorem one_mem_Aut : (1 : Equiv.Perm (Fin 12)) ∈ Aut := mem_Aut.mpr fun _ _ => rfl

theorem card_Aut_pos : 0 < (Aut.card : ℝ) := by
  exact_mod_cast Finset.card_pos.mpr ⟨1, one_mem_Aut⟩

theorem sum_Aut_mul {h : Equiv.Perm (Fin 12)} (hh : h ∈ Aut) (F : Equiv.Perm (Fin 12) → ℝ) :
    ∑ g ∈ Aut, F (g * h) = ∑ g ∈ Aut, F g := by
  have H := mem_Aut.mp hh
  refine Finset.sum_bij' (fun g _ => g * h) (fun g _ => g * h⁻¹) ?_ ?_ ?_ ?_ ?_
  · intro g hg
    have G := mem_Aut.mp hg
    exact mem_Aut.mpr fun u v => (G (h u) (h v)).trans (H u v)
  · intro g hg
    have G := mem_Aut.mp hg
    refine mem_Aut.mpr fun u v => (G (h⁻¹ u) (h⁻¹ v)).trans ?_
    rw [← H (h⁻¹ u) (h⁻¹ v)]
    simp
  · intro g _; simp
  · intro g _; simp
  · intro g _; rfl

/-- average (sum over the automorphisms) of the real part of a monomial -/
noncomputable def A (z : Fin 12 → ℝ) (w : Fin 12 → ℂ) (l : List ℕ) : ℝ := ∑ g ∈ Aut, (ev (z ∘ g) (w ∘ g) l).re

section
variable (z : Fin 12 → ℝ) (w : Fin 12 → ℂ)

theorem ev_nil : ev z w [] = 1 := rfl
theorem ev_cons (j : ℕ) (l : List ℕ) : ev z w (j :: l) = vl z w j * ev z w l := by simp [ev]
theorem ev_append (l l' : List ℕ) : ev z w (l ++ l') = ev z w l * ev z w l' := by simp [ev]

theorem A_perm {l l' : List ℕ} (h : l.Perm l') : A z w l = A z w l' := by
  unfold A
  exact sum_congr rfl fun g _ => by rw [ev, ev, (h.map (vl (z ∘ g) (w ∘ g))).prod_eq]

theorem A_nil : A z w [] = Aut.card := by simp [A, ev_nil]

theorem vx_lt {j : ℕ} (hj : j < 36) : (vx j).val = j / 3 := by
  change (j / 3) % 12 = j / 3
  omega

theorem vx_of (v : Fin 12) (c : ℕ) (hc : c < 3) : vx (3 * v.val + c) = v := by
  apply Fin.ext
  change (3 * v.val + c) / 3 % 12 = v.val
  have := v.isLt
  omega

/-! complex conjugation of letters -/

theorem tw_lt (b c : ℕ) (hc : c < 3) : tw b c < 3 := by
  unfold tw
  cases Nat.beq b 0
  · exact Nat.mod_lt _ (by norm_num)
  · exact hc

theorem cjL_def (j : ℕ) : cjL j = 3 * (j / 3) + tw 1 (j % 3) := rfl

theorem vl_cjL (j : ℕ) : vl z w (cjL j) = starRingEnd ℂ (vl z w j) := by
  have hc : j % 3 < 3 := Nat.mod_lt _ (by norm_num)
  have e1 : ∀ c, c < 3 → vx (3 * (j / 3) + c) = vx j := by
    intro c hc
    apply Fin.ext
    change (3 * (j / 3) + c) / 3 % 12 = j / 3 % 12
    omega
  have ht := tw_lt 1 (j % 3) hc
  rw [cjL_def, vl, vl, e1 _ ht]
  have e2 : (3 * (j / 3) + tw 1 (j % 3)) % 3 = tw 1 (j % 3) := by omega
  rw [e2]
  generalize j % 3 = c at hc
  interval_cases c
  · rw [show tw 1 0 = 0 from rfl]; simp
  · rw [show tw 1 1 = 2 from rfl]; simp
  · rw [show tw 1 2 = 1 from rfl]; simp

theorem ev_cjL (l : List ℕ) : ev z w (l.map cjL) = starRingEnd ℂ (ev z w l) := by
  induction l with
  | nil => simp [ev_nil]
  | cons j l ih => rw [List.map_cons, ev_cons, ih, vl_cjL, ev_cons, map_mul]

theorem A_cjL (l : List ℕ) : A z w (l.map cjL) = A z w l := by
  unfold A
  exact sum_congr rfl fun g _ => by rw [ev_cjL, Complex.conj_re]

/-! action of the group of order 240 on letters -/

theorem act_def (r j : ℕ) : act r j = 3 * vp (r % 120) (j / 3) + tw (r / 120) (j % 3) := rfl

/-- the permutation belonging to an index -/
def IsPerm (r : ℕ) (σ : Equiv.Perm (Fin 12)) : Prop := σ ∈ Aut ∧ ∀ v : Fin 12, (σ v).val = vp r v.val

theorem adj_rows : ∀ u v : Fin 12, (∀ x : Fin 12, adjb u.val x.val = adjb v.val x.val) → u = v := by
  decide +kernel

theorem exists_perm (h : autOK = true) {r : ℕ} (hr : r < 120) : ∃ σ, IsPerm r σ := by
  have h1 := (allR_iff _ _).mp h r hr
  have h2 : ∀ u < 12, vp r u < 12 ∧ ∀ v < 12, adjb (vp r u) (vp r v) = adjb u v := by
    intro u hu
    have h3 := sel_and.mp ((allR_iff _ _).mp h1 u hu)
    exact ⟨blt_iff.mp h3.1, fun v hv => Nat.eq_of_beq_eq_true ((allR_iff _ _).mp h3.2 v hv)⟩
  let f : Fin 12 → Fin 12 := fun u => ⟨vp r u.val, (h2 u.val u.isLt).1⟩
  have hf : Function.Injective f := by
    intro u v huv
    apply adj_rows
    intro x
    have e : vp r u.val = vp r v.val := congrArg Fin.val huv
    rw [← (h2 u.val u.isLt).2 x.val x.isLt, ← (h2 v.val v.isLt).2 x.val x.isLt, e]
  refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf), mem_Aut.mpr fun u v => ?_, fun v => rfl⟩
  exact (h2 u.val u.isLt).2 v.val v.isLt

theorem vp_lt (h : autOK = true) {r v : ℕ} (hr : r < 120) (hv : v < 12) : vp r v < 12 := by
  obtain ⟨σ, hσ⟩ := exists_perm h hr
  rw [← hσ.2 ⟨v, hv⟩]
  exact Fin.isLt _

theorem act_lt (h : autOK = true) {r j : ℕ} (hj : j < 36) : act r j < 36 := by
  have h1 := vp_lt h (Nat.mod_lt r (show 0 < 120 by norm_num)) (show j / 3 < 12 by omega)
  have h2 := tw_lt (r / 120) (j % 3) (Nat.mod_lt _ (by norm_num))
  rw [act_def]
  omega

theorem vl_act {r j : ℕ} (hj : j < 36) {σ : Equiv.Perm (Fin 12)} (hσ : IsPerm (r % 120) σ) :
    vl z w (act r j) = if r / 120 = 0 then vl (z ∘ σ) (w ∘ σ) j else starRingEnd ℂ (vl (z ∘ σ) (w ∘ σ) j) := by
  have hc : j % 3 < 3 := Nat.mod_lt _ (by norm_num)
  have e0 : vp (r % 120) (j / 3) = (σ (vx j)).val := by rw [hσ.2, vx_lt hj]
  have e1 : vl z w (3 * (σ (vx j)).val + j % 3) = vl (z ∘ σ) (w ∘ σ) j := by
    rw [vl, vl, vx_of _ _ hc, show (3 * (σ (vx j)).val + j % 3) % 3 = j % 3 by omega]
    rfl
  rw [act_def, e0]
  split_ifs with h
  · rw [h, ← e1]; rfl
  · rw [← e1, ← vl_cjL, cjL_def, show (3 * (σ (vx j)).val + j % 3) / 3 = (σ (vx j)).val by omega,
      show (3 * (σ (vx j)).val + j % 3) % 3 = j % 3 by omega]
    have e2 : tw (r / 120) (j % 3) = tw 1 (j % 3) := by
      obtain ⟨b, hb⟩ := Nat.exists_eq_succ_of_ne_zero h
      rw [hb]; rfl
    rw [e2]

theorem ev_act {r : ℕ} {l : List ℕ} (hl : ∀ j ∈ l, j < 36) {σ : Equiv.Perm (Fin 12)} (hσ : IsPerm (r % 120) σ) :
    ev z w (l.map (act r)) = if r / 120 = 0 then ev (z ∘ σ) (w ∘ σ) l else starRingEnd ℂ (ev (z ∘ σ) (w ∘ σ) l) := by
  induction l with
  | nil => simp [ev_nil]
  | cons j l ih =>
    rw [List.map_cons, ev_cons, ih fun j hj => hl j (List.mem_cons_of_mem _ hj), vl_act z w (hl j List.mem_cons_self) hσ, ev_cons]
    split_ifs
    · rfl
    · rw [map_mul]

theorem A_act (h : autOK = true) (r : ℕ) {l : List ℕ} (hl : ∀ j ∈ l, j < 36) : A z w (l.map (act r)) = A z w l := by
  obtain ⟨σ, hσ⟩ := exists_perm h (Nat.mod_lt r (show 0 < 120 by norm_num))
  have e : ∀ g : Equiv.Perm (Fin 12), (ev (z ∘ g) (w ∘ g) (l.map (act r))).re =
      (fun g : Equiv.Perm (Fin 12) => (ev (z ∘ g) (w ∘ g) l).re) (g * σ) := by
    intro g
    rw [ev_act _ _ hl hσ]
    split_ifs
    · rfl
    · rw [Complex.conj_re]; rfl
  unfold A
  rw [sum_congr rfl fun g _ => e g]
  exact sum_Aut_mul hσ.1 fun g => (ev (z ∘ g) (w ∘ g) l).re

/-! composition -/

theorem cmp_spec {k q : ℕ} (h : cmp k q < 240) : cmp k q < 120 ∧ ∀ v < 12, vp (cmp k q) v = vp k (vp q v) := by
  unfold cmp at h ⊢
  rw [force_eq] at h ⊢
  generalize ixf (ap3 (pc k) (fl q)) = f at h ⊢
  cases h1 : blt f 120
  · rw [h1, sel_false] at h; omega
  · rw [h1, sel_true] at h
    rw [sel_true]
    cases h2 : allR 12 fun v => Nat.beq (vp f v) (vp k (vp q v))
    · rw [h2, sel_false] at h; omega
    · rw [sel_true]
      exact ⟨blt_iff.mp h1, fun v hv => Nat.eq_of_beq_eq_true ((allR_iff _ _).mp h2 v hv)⟩

theorem dvd_spec {q f : ℕ} (h : dvd q f < 240) : dvd q f < 120 ∧ ∀ v < 12, vp f v = vp q (vp (dvd q f) v) := by
  unfold dvd at h ⊢
  rw [force_eq] at h ⊢
  generalize ixf (ap3 (ipc q) (fl f)) = r at h ⊢
  cases h1 : blt r 120
  · rw [h1, sel_false] at h; omega
  · rw [h1, sel_true] at h
    rw [sel_true]
    cases h2 : allR 12 fun v => Nat.beq (vp f v) (vp q (vp r v))
    · rw [h2, sel_false] at h; omega
    · rw [sel_true]
      exact ⟨blt_iff.mp h1, fun v hv => Nat.eq_of_beq_eq_true ((allR_iff _ _).mp h2 v hv)⟩

theorem tw_tw : ∀ b < 2, ∀ b' < 2, ∀ c < 3, tw b (tw b' c) = tw ((b + b') % 2) c := by decide +kernel

theorem act_act (r k j : ℕ) :
    act r (act k j) = 3 * vp (r % 120) (vp (k % 120) (j / 3)) + tw (r / 120) (tw (k / 120) (j % 3)) := by
  have h2 := tw_lt (k / 120) (j % 3) (Nat.mod_lt _ (by norm_num))
  rw [act_def r, act_def k]
  congr 2
  · congr 1; omega
  · omega

theorem gm_act {a k j : ℕ} (ha : a < 240) (hk : k < 240) (hj : j < 36) (hg : gm a k < 240) :
    act (gm a k) j = act a (act k j) := by
  have e : gm a k = cmp (a % 120) (k % 120) + 120 * ((a / 120 + k / 120) % 2) := rfl
  have h1 : cmp (a % 120) (k % 120) < 240 := by omega
  obtain ⟨h2, h3⟩ := cmp_spec h1
  rw [act_act, tw_tw _ (by omega) _ (by omega) _ (Nat.mod_lt _ (by norm_num)), ← h3 _ (by omega), act_def, e]
  congr 2
  · congr 1; omega
  · omega

theorem rix_act {k q q' j : ℕ} (hq : q < 120) (hq' : q' < 120) (hj : j < 36)
    (hr : rix k q q' < 240) : act q (act (rix k q q') j) = act k (act q' j) := by
  have e : rix k q q' = sel (blt (cmp (k % 120) q') 120) (dvd q (cmp (k % 120) q') + 120 * (k / 120)) 1000 := by
    unfold rix; rw [force_eq]; rfl
  cases h1 : blt (cmp (k % 120) q') 120
  · rw [e, h1, sel_false] at hr; omega
  · rw [h1, sel_true] at e
    have h2 := blt_iff.mp h1
    obtain ⟨-, h3⟩ := cmp_spec (show cmp (k % 120) q' < 240 by omega)
    obtain ⟨h4, h5⟩ := dvd_spec (show dvd q (cmp (k % 120) q') < 240 by omega)
    have hv : j / 3 < 12 := by omega
    rw [act_act, act_act, Nat.mod_eq_of_lt hq, Nat.mod_eq_of_lt hq', Nat.div_eq_of_lt hq, Nat.div_eq_of_lt hq',
      ← h3 _ hv, h5 _ hv, e, show (dvd q (cmp (k % 120) q') + 120 * (k / 120)) % 120 = dvd q (cmp (k % 120) q') by omega,
      show (dvd q (cmp (k % 120) q') + 120 * (k / 120)) / 120 = k / 120 by omega]
    rfl

theorem tw_comm : ∀ b < 2, ∀ c < 3, tw b (tw 1 c) = tw 1 (tw b c) := by decide +kernel

theorem act_cjL {r j : ℕ} (hr : r < 240) : act r (cjL j) = cjL (act r j) := by
  have h1 := tw_lt 1 (j % 3) (Nat.mod_lt _ (by norm_num))
  have h2 := tw_lt (r / 120) (j % 3) (Nat.mod_lt _ (by norm_num))
  rw [act_def, cjL_def, cjL_def, act_def, show (3 * (j / 3) + tw 1 (j % 3)) / 3 = j / 3 by omega,
    show (3 * (j / 3) + tw 1 (j % 3)) % 3 = tw 1 (j % 3) by omega,
    show (3 * vp (r % 120) (j / 3) + tw (r / 120) (j % 3)) / 3 = vp (r % 120) (j / 3) by omega,
    show (3 * vp (r % 120) (j / 3) + tw (r / 120) (j % 3)) % 3 = tw (r / 120) (j % 3) by omega,
    tw_comm _ (by omega) _ (Nat.mod_lt _ (by norm_num))]

theorem cjL_lt {j : ℕ} (hj : j < 36) : cjL j < 36 := by
  have h1 := tw_lt 1 (j % 3) (Nat.mod_lt _ (by norm_num))
  rw [cjL_def]; omega

/-! three properties of the average -/

theorem A_mulM (l : List ℕ) : ∑ v ∈ range 12, A z w (3 * v :: l) = (∑ v, z v) * A z w l := by
  have e : ∀ v : Fin 12, A z w (3 * v.val :: l) = ∑ g ∈ Aut, z (g v) * (ev (z ∘ g) (w ∘ g) l).re := by
    intro v
    unfold A
    refine sum_congr rfl fun g _ => ?_
    have h1 : vl (z ∘ g) (w ∘ g) (3 * v.val) = ((z (g v) : ℝ) : ℂ) := by
      have h2 := vx_of v 0 (by norm_num)
      rw [add_zero] at h2
      rw [vl, if_pos (by omega), h2]; rfl
    rw [ev_cons, h1, Complex.re_ofReal_mul]
  rw [Finset.sum_range fun v => A z w (3 * v :: l), sum_congr rfl fun v _ => e v, sum_comm]
  unfold A
  rw [mul_sum]
  refine sum_congr rfl fun g _ => ?_
  rw [← sum_mul, Equiv.sum_comp g z]

theorem A_rel (hu : ∀ v, z v ^ 2 + Complex.normSq (w v) = 1) {a : ℕ} (ha : a % 3 = 1) (l : List ℕ) :
    A z w (a :: (a + 1) :: l) = A z w l - A z w ((a - 1) :: (a - 1) :: l) := by
  unfold A
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun g _ => ?_
  have h1 : vx (a + 1) = vx a := by apply Fin.ext; change (a + 1) / 3 % 12 = a / 3 % 12; omega
  have h2 : vx (a - 1) = vx a := by apply Fin.ext; change (a - 1) / 3 % 12 = a / 3 % 12; omega
  have e1 : vl (z ∘ g) (w ∘ g) a = w (g (vx a)) := by rw [vl, if_neg (by omega), if_pos ha]; rfl
  have e2 : vl (z ∘ g) (w ∘ g) (a + 1) = starRingEnd ℂ (w (g (vx a))) := by
    rw [vl, if_neg (by omega), if_neg (by omega), h1]; rfl
  have e3 : vl (z ∘ g) (w ∘ g) (a - 1) = ((z (g (vx a)) : ℝ) : ℂ) := by rw [vl, if_pos (by omega), h2]; rfl
  have e4 : w (g (vx a)) * starRingEnd ℂ (w (g (vx a))) = ((1 - z (g (vx a)) ^ 2 : ℝ) : ℂ) := by
    rw [Complex.mul_conj, ← hu (g (vx a))]; congr 1; ring
  rw [ev_cons, ev_cons, ev_cons, ev_cons, e1, e2, e3, ← mul_assoc, e4, ← mul_assoc, ← Complex.ofReal_mul,
    Complex.re_ofReal_mul, Complex.re_ofReal_mul]
  ring

theorem A_abs (hu : ∀ v, z v ^ 2 + Complex.normSq (w v) = 1) (l : List ℕ) : |A z w l| ≤ Aut.card := by
  have h1 : ∀ (g : Equiv.Perm (Fin 12)) (j : ℕ), ‖vl (z ∘ g) (w ∘ g) j‖ ≤ 1 := by
    intro g j
    have h2 := hu (g (vx j))
    have h3 : ‖w (g (vx j))‖ ≤ 1 := by
      rw [← sq_le_one_iff₀ (norm_nonneg _), ← Complex.normSq_eq_norm_sq]; nlinarith [sq_nonneg (z (g (vx j)))]
    have h4 : |z (g (vx j))| ≤ 1 := by
      rw [← sq_le_one_iff₀ (abs_nonneg _), sq_abs]; nlinarith [Complex.normSq_nonneg (w (g (vx j)))]
    unfold vl
    split_ifs
    · simpa using h4
    · exact h3
    · simpa using h3
  have h5 : ∀ g : Equiv.Perm (Fin 12), ‖ev (z ∘ g) (w ∘ g) l‖ ≤ 1 := by
    intro g
    induction l with
    | nil => simp [ev_nil]
    | cons j l ih => rw [ev_cons, norm_mul]; exact mul_le_one₀ (h1 g j) (norm_nonneg _) ih
  unfold A
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine (sum_le_card_nsmul _ _ 1 fun g _ => (Complex.abs_re_le_norm _).trans (h5 g)).trans ?_
  simp

end
end IcoSOS

namespace IcoSOS
open Finset

/-! ## 6. Codes of monomials -/

theorem codeL_def (B : ℕ) (l : List ℕ) : codeL B l = (l.map fun j => B ^ j).sum := sumL_eq _ _

theorem codeL_count (w N : ℕ) (l : List ℕ) (h : ∀ j ∈ l, j < N) :
    codeL (2 ^ w) l = ∑ j ∈ range N, l.count j * 2 ^ (w * j) := by
  induction l with
  | nil => simp [codeL_def]
  | cons a t ih =>
    have ha : a < N := h a List.mem_cons_self
    have e : codeL (2 ^ w) (a :: t) = (2 ^ w) ^ a + codeL (2 ^ w) t := rfl
    have e2 : ∑ j ∈ range N, (if (a == j) = true then 1 else 0) * 2 ^ (w * j) = (2 ^ w) ^ a := by
      rw [← pow_mul]
      simp [ha]
    rw [e, ih fun j hj => h j (List.mem_cons_of_mem _ hj)]
    simp only [List.count_cons, add_mul, sum_add_distrib]
    rw [e2, add_comm]

theorem code_perm (w : ℕ) {l l' : List ℕ} (h : l.length < 2 ^ w) (h' : l'.length < 2 ^ w)
    (e : codeL (2 ^ w) l = codeL (2 ^ w) l') : l.Perm l' := by
  rw [List.perm_iff_count]
  intro a
  have hN : ∀ j ∈ l ++ l' ++ [a], j < (l ++ l' ++ [a]).sum + 1 := fun j hj =>
    Nat.lt_succ_of_le (List.single_le_sum (by simp) _ hj)
  have e1 := codeL_count w _ l fun j hj => hN j (by simp [hj])
  have e2 := codeL_count w _ l' fun j hj => hN j (by simp [hj])
  have d1 := digit w a _ (fun j => l.count j) (fun j _ => lt_of_le_of_lt List.count_le_length h) (hN a (by simp))
  have d2 := digit w a _ (fun j => l'.count j) (fun j _ => lt_of_le_of_lt List.count_le_length h') (hN a (by simp))
  rw [← e1] at d1
  rw [← e2] at d2
  rw [← d1, ← d2, e]

theorem PK_def (j : ℕ) : PK j = ∑ r ∈ range 240, 8 ^ act r j * 2 ^ (wW * r) := by
  unfold PK
  rw [sumR_eq]
  exact sum_congr rfl fun r _ => shl_eq _ _

theorem IL_def (l : List ℕ) : IL l = ∑ r ∈ range 240, codeL 8 (l.map (act r)) * 2 ^ (wW * r) := by
  induction l with
  | nil => simp [IL, sumL_nil, codeL_def]
  | cons a t ih =>
    have e : IL (a :: t) = PK a + IL t := rfl
    rw [e, ih, PK_def, ← sum_add_distrib]
    refine sum_congr rfl fun r _ => ?_
    rw [← add_mul]
    rfl

theorem codeL_lt {l : List ℕ} (hl : ∀ j ∈ l, j < 36) (hn : l.length ≤ 7) : codeL 8 l < 2 ^ wW := by
  have h1 : (l.map fun j => 8 ^ j).sum ≤ (l.map fun j => 8 ^ j).length • 8 ^ 35 := by
    refine List.sum_le_card_nsmul _ _ fun x hx => ?_
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx
    exact Nat.pow_le_pow_right (by norm_num) (by have := hl j hj; omega)
  rw [codeL_def]
  refine lt_of_le_of_lt h1 ?_
  rw [List.length_map, smul_eq_mul]
  calc l.length * 8 ^ 35 ≤ 7 * 8 ^ 35 := Nat.mul_le_mul_right _ hn
    _ < 2 ^ wW := by decide +kernel

theorem dig_IL (h : autOK = true) {l : List ℕ} (hl : ∀ j ∈ l, j < 36) (hn : l.length ≤ 7) {r : ℕ} (hr : r < 240) :
    dig wW (IL l) r = codeL 8 (l.map (act r)) := by
  rw [IL_def]
  refine digit wW r 240 (fun r => codeL 8 (l.map (act r))) (fun r _ => codeL_lt ?_ (by simpa using hn)) hr
  intro j hj
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hj
  exact act_lt h (hl i hi)

theorem code8_perm {l l' : List ℕ} (h : l.length ≤ 7) (h' : l'.length ≤ 7) (e : codeL 8 l = codeL 8 l') : l.Perm l' :=
  code_perm 3 (Nat.lt_succ_of_le h) (Nat.lt_succ_of_le h') e

/-! ## 7. Symmetric forms -/

def sgn (b : Bool) : ℝ := if b then 1 else -1

theorem sgn_xnb (a b : Bool) : sgn (xnb a b) = sgn a * sgn b := by
  cases a <;> cases b <;> simp [sgn, xnb]

theorem sgn_mul_self (a : Bool) : sgn a * sgn a = 1 := by cases a <;> simp [sgn]

theorem enc_inj : Function.Injective enc := by
  rintro ⟨a, s⟩ ⟨b, t⟩ h
  change 2 * a + sel s 1 0 = 2 * b + sel t 1 0 at h
  cases s <;> cases t <;> simp only [sel_true, sel_false] at h
  · rw [show a = b by omega]
  · omega
  · omega
  · rw [show a = b by omega]

theorem chOK_spec {ch : List (ℕ × Bool)} (h : chOK ch = true) : (∀ e ∈ ch, e.1 < 240) ∧
    ∀ a ∈ ch, (ch.map fun k => (gm a.1 k.1, xnb a.2 k.2)).Perm ch := by
  obtain ⟨h1, h2⟩ := sel_and.mp h
  obtain ⟨h2, h3⟩ := sel_and.mp h2
  rw [blt_iff, lenL_eq] at h1
  refine ⟨fun e he => blt_iff.mp ((allL_iff _ _).mp h2 e he), fun a ha => ?_⟩
  have h4 := Nat.eq_of_beq_eq_true ((allL_iff _ _).mp h3 a ha)
  rw [sumL_eq, sumL_eq] at h4
  rw [← List.map_perm_map_iff enc_inj, List.map_map]
  refine code_perm 8 (by simpa using h1) (by simpa using h1) ?_
  rw [codeL_def, codeL_def, List.map_map, List.map_map]
  exact h4

section
variable (z : Fin 12 → ℝ) (w : Fin 12 → ℂ)

/-- the form `sum over the symmetry list of sign * (h . u)` -/
noncomputable def Vf (ch : List (ℕ × Bool)) (u : List ℕ) : ℂ :=
  (ch.map fun e => ((sgn e.2 : ℝ) : ℂ) * ev z w (u.map (act e.1))).sum

/-- average of `Re (conj V_u * V_v)` -/
noncomputable def Sf (ch : List (ℕ × Bool)) (u v : List ℕ) : ℝ :=
  ∑ g ∈ Aut, ((Vf (z ∘ g) (w ∘ g) ch u).re * (Vf (z ∘ g) (w ∘ g) ch v).re + (Vf (z ∘ g) (w ∘ g) ch u).im * (Vf (z ∘ g) (w ∘ g) ch v).im)

theorem Sf_comm (ch : List (ℕ × Bool)) (u v : List ℕ) : Sf z w ch u v = Sf z w ch v u :=
  sum_congr rfl fun g _ => by ring

theorem re_mul_sum {α : Type} (x : ℂ) (l : List α) (f : α → ℂ) : (x * (l.map f).sum).re = (l.map fun b => (x * f b).re).sum := by
  induction l with
  | nil => simp
  | cons b l ih => rw [List.map_cons, List.sum_cons, mul_add, Complex.add_re, ih, List.map_cons, List.sum_cons]

theorem re_sum_mul_sum {α : Type} (l l' : List α) (f g : α → ℂ) :
    ((l.map f).sum * (l'.map g).sum).re = (l.map fun a => (l'.map fun b => (f a * g b).re).sum).sum := by
  induction l with
  | nil => simp
  | cons a l ih => rw [List.map_cons, List.sum_cons, add_mul, Complex.add_re, ih, re_mul_sum, List.map_cons, List.sum_cons]

theorem sum_list_swap {ι α : Type} (s : Finset ι) (l : List α) (f : ι → α → ℝ) :
    ∑ g ∈ s, (l.map (f g)).sum = (l.map fun a => ∑ g ∈ s, f g a).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, sum_add_distrib, ih]

theorem conj_Vf {ch : List (ℕ × Bool)} (hc : ∀ e ∈ ch, e.1 < 240) (u : List ℕ) :
    starRingEnd ℂ (Vf z w ch u) = (ch.map fun e => ((sgn e.2 : ℝ) : ℂ) * ev z w ((u.map cjL).map (act e.1))).sum := by
  unfold Vf
  rw [map_list_sum, List.map_map]
  congr 1
  refine List.map_congr_left fun e he => ?_
  rw [Function.comp_apply, map_mul, Complex.conj_ofReal, ← ev_cjL, List.map_map, List.map_map]
  congr 2
  exact List.map_congr_left fun j _ => (act_cjL (hc e he)).symm

theorem Sf_eq (hA : autOK = true) {ch : List (ℕ × Bool)} (hch : chOK ch = true) {u v : List ℕ} (hu : ∀ j ∈ u, j < 36)
    (hv : ∀ j ∈ v, j < 36) :
    Sf z w ch u v = ch.length * (ch.map fun e => sgn e.2 * A z w (u.map cjL ++ v.map (act e.1))).sum := by
  obtain ⟨hc, hp⟩ := chOK_spec hch
  -- expand the product
  have e1 : Sf z w ch u v = (ch.map fun a => (ch.map fun k =>
      sgn a.2 * sgn k.2 * A z w ((u.map cjL).map (act a.1) ++ v.map (act k.1))).sum).sum := by
    have e2 : ∀ g : Equiv.Perm (Fin 12), (Vf (z ∘ g) (w ∘ g) ch u).re * (Vf (z ∘ g) (w ∘ g) ch v).re +
        (Vf (z ∘ g) (w ∘ g) ch u).im * (Vf (z ∘ g) (w ∘ g) ch v).im = (ch.map fun a => (ch.map fun k =>
        sgn a.2 * sgn k.2 * (ev (z ∘ g) (w ∘ g) ((u.map cjL).map (act a.1) ++ v.map (act k.1))).re).sum).sum := by
      intro g
      have e3 : (Vf (z ∘ g) (w ∘ g) ch u).re * (Vf (z ∘ g) (w ∘ g) ch v).re +
          (Vf (z ∘ g) (w ∘ g) ch u).im * (Vf (z ∘ g) (w ∘ g) ch v).im =
          (starRingEnd ℂ (Vf (z ∘ g) (w ∘ g) ch u) * Vf (z ∘ g) (w ∘ g) ch v).re := by
        rw [Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring
      rw [e3, conj_Vf _ _ hc]
      unfold Vf
      rw [re_sum_mul_sum]
      congr 1
      refine List.map_congr_left fun a _ => ?_
      congr 1
      refine List.map_congr_left fun k _ => ?_
      rw [ev_append, show ∀ a b c d : ℂ, a * b * (c * d) = (a * c) * (b * d) by intros; ring, ← Complex.ofReal_mul,
        Complex.re_ofReal_mul]
    unfold Sf
    rw [sum_congr rfl fun g _ => e2 g, sum_list_swap]
    congr 1
    refine List.map_congr_left fun a _ => ?_
    rw [sum_list_swap]
    congr 1
    refine List.map_congr_left fun k _ => ?_
    unfold A
    rw [mul_sum]
  -- every inner sum has the same value
  have e4 : ∀ a ∈ ch, (ch.map fun k => sgn a.2 * sgn k.2 * A z w ((u.map cjL).map (act a.1) ++ v.map (act k.1))).sum =
      (ch.map fun e => sgn e.2 * A z w (u.map cjL ++ v.map (act e.1))).sum := by
    intro a ha
    have hpa := hp a ha
    rw [← ((hpa.map fun k : ℕ × Bool => sgn a.2 * sgn k.2 * A z w ((u.map cjL).map (act a.1) ++ v.map (act k.1))).sum_eq), List.map_map]
    congr 1
    refine List.map_congr_left fun k hk => ?_
    have h1 : gm a.1 k.1 < 240 := hc _ (hpa.subset (List.mem_map_of_mem hk))
    have h2 : v.map (act (gm a.1 k.1)) = (v.map (act k.1)).map (act a.1) := by
      rw [List.map_map]
      exact List.map_congr_left fun j hj => gm_act (hc a ha) (hc k hk) (hv j hj) h1
    have h3 : ∀ j ∈ u.map cjL ++ v.map (act k.1), j < 36 := by
      intro j hj
      rcases List.mem_append.mp hj with h | h
      · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp h
        exact cjL_lt (hu i hi)
      · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp h
        exact act_lt hA (hv i hi)
    rw [Function.comp_apply]
    dsimp only
    rw [h2, ← List.map_append, A_act z w hA a.1 h3, sgn_xnb, ← mul_assoc, sgn_mul_self, one_mul]
  rw [e1, List.map_congr_left e4, List.map_const', List.sum_replicate, nsmul_eq_mul]

end
end IcoSOS

namespace IcoSOS
open Finset

/-! ## 8. Packed vectors -/

/-- `P` contains in its fields the residues of coefficients `c i` with `v = sum of c i * β i`; `T` bounds the sum of the digits and `ν` the sum of the norms. -/
def Rep (n : ℕ) (β : ℕ → ℝ) (P T ν : ℕ) (v : ℝ) : Prop :=
  ∃ (c : ℕ → R5) (d : ℕ → ℕ), P = ∑ i ∈ range n, d i * 2 ^ (kK * i) ∧ ∑ i ∈ range n, d i ≤ T ∧
    (∀ i, ((d i : ℕ) : ZMod Th) = piR (c i)) ∧ ∑ i ∈ range n, toR (c i) * β i = v ∧ ∑ i ∈ range n, nm (c i) ≤ ν

/-- the same, unless a test has failed (then the number is too large) -/
def RC (n : ℕ) (β : ℕ → ℝ) (P T ν : ℕ) (v : ℝ) : Prop := P < BIG n → Rep n β P T ν v

theorem BIG_eq (n : ℕ) : BIG n = 2 ^ (kK * n) := rfl

section
variable {n : ℕ} {β : ℕ → ℝ}

theorem RC_big (T ν : ℕ) (v : ℝ) : RC n β (BIG n) T ν v := fun h => absurd h (lt_irrefl _)

theorem RC_zero : RC n β 0 0 0 0 := fun _ =>
  ⟨fun _ => 0, fun _ => 0, by simp, by simp, by simp, by simp, by simp [nm]⟩

theorem RC_mono {P T T' ν ν' : ℕ} {v v' : ℝ} (h : RC n β P T ν v) (hT : T ≤ T') (hν : ν ≤ ν') (hv : v = v') :
    RC n β P T' ν' v' := fun hlt => by
  obtain ⟨c, d, h1, h2, h3, h4, h5⟩ := h hlt
  exact ⟨c, d, h1, h2.trans hT, h3, h4.trans hv, h5.trans hν⟩

theorem RC_add {P P' T T' ν ν' : ℕ} {v v' : ℝ} (h : RC n β P T ν v) (h' : RC n β P' T' ν' v') :
    RC n β (P + P') (T + T') (ν + ν') (v + v') := fun hlt => by
  obtain ⟨c, d, h1, h2, h3, h4, h5⟩ := h (lt_of_le_of_lt (Nat.le_add_right _ _) hlt)
  obtain ⟨c', d', h1', h2', h3', h4', h5'⟩ := h' (lt_of_le_of_lt (Nat.le_add_left _ _) hlt)
  refine ⟨fun i => c i + c' i, fun i => d i + d' i, ?_, ?_, ?_, ?_, ?_⟩
  · rw [h1, h1', ← sum_add_distrib]
    exact sum_congr rfl fun i _ => (add_mul _ _ _).symm
  · rw [sum_add_distrib]; exact Nat.add_le_add h2 h2'
  · intro i; rw [Nat.cast_add, h3, h3', map_add]
  · rw [← h4, ← h4', ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by rw [map_add, add_mul]
  · refine le_trans (sum_le_sum fun i _ => nm_add _ _) ?_
    rw [sum_add_distrib]; exact Nat.add_le_add h5 h5'

theorem RC_sumR (k : ℕ) {P T ν : ℕ → ℕ} {v : ℕ → ℝ} (h : ∀ i < k, RC n β (P i) (T i) (ν i) (v i)) :
    RC n β (∑ i ∈ range k, P i) (∑ i ∈ range k, T i) (∑ i ∈ range k, ν i) (∑ i ∈ range k, v i) := by
  induction k with
  | zero => simpa using RC_zero
  | succ k ih =>
    rw [sum_range_succ, sum_range_succ, sum_range_succ, sum_range_succ]
    exact RC_add (ih fun i hi => h i (Nat.lt_succ_of_lt hi)) (h k (Nat.lt_succ_self k))

theorem RC_sumL {α : Type} (l : List α) {P T ν : α → ℕ} {v : α → ℝ} (h : ∀ a ∈ l, RC n β (P a) (T a) (ν a) (v a)) :
    RC n β (sumL l P) (sumL l T) (sumL l ν) (l.map v).sum := by
  induction l with
  | nil => exact RC_zero
  | cons a l ih =>
    rw [List.map_cons, List.sum_cons]
    exact RC_add (h a List.mem_cons_self) (ih fun b hb => h b (List.mem_cons_of_mem _ hb))

theorem RC_single {i : ℕ} (hi : i < n) {d T : ℕ} {γ : R5} (hd : (d : ZMod Th) = piR γ) (hT : d ≤ T) :
    RC n β (d * 2 ^ (kK * i)) T (nm γ) (toR γ * β i) := fun _ => by
  refine ⟨fun j => if j = i then γ else 0, fun j => if j = i then d else 0, ?_, ?_, ?_, ?_, ?_⟩
  · simp [ite_mul, hi]
  · simpa [hi] using hT
  · intro j; dsimp only; split_ifs
    · exact hd
    · simp
  · simp [apply_ite, ite_mul, hi]
  · rw [sum_eq_single i]
    · simp
    · intro j _ hj; simp [hj, nm]
    · intro h; exact absurd (mem_range.mpr hi) h

theorem Rep_mul {P T ν g : ℕ} {γ : R5} {v : ℝ} (hg : (g : ZMod Th) = piR γ) (h : Rep n β P T ν v) :
    Rep n β (g * P) (g * T) (nm γ * ν) (toR γ * v) := by
  obtain ⟨c, d, h1, h2, h3, h4, h5⟩ := h
  refine ⟨fun i => γ * c i, fun i => g * d i, ?_, ?_, ?_, ?_, ?_⟩
  · rw [h1, mul_sum]; exact sum_congr rfl fun i _ => (mul_assoc _ _ _).symm
  · rw [← mul_sum]; exact Nat.mul_le_mul_left _ h2
  · intro i; rw [Nat.cast_mul, h3, hg, map_mul]
  · rw [← h4, mul_sum]; exact sum_congr rfl fun i _ => by rw [map_mul, mul_assoc]
  · refine le_trans (sum_le_sum fun i _ => nm_mul _ _) ?_
    rw [← mul_sum]; exact Nat.mul_le_mul_left _ h5

/-- digits of a packed vector are the residues -/
theorem digit_of {P T : ℕ} {d : ℕ → ℕ} (h1 : P = ∑ i ∈ range n, d i * 2 ^ (kK * i)) (h2 : ∑ i ∈ range n, d i ≤ T)
    (hT : T < 2 ^ kK) {i : ℕ} (hi : i < n) : dig kK P i = d i := by
  rw [h1]
  refine digit kK i n d (fun j hj => ?_) hi
  exact lt_of_le_of_lt ((single_le_sum (f := d) (fun _ _ => Nat.zero_le _) (mem_range.mpr hj)).trans h2) hT

/-- a linear map applied to a packed vector, digit by digit -/
theorem RC_bind {m : ℕ} {β' : ℕ → ℝ} {P T ν : ℕ} {v : ℝ} (h : Rep n β P T ν v) (hT : T < 2 ^ kK) (hν : 8 * ν < rho)
    (F : ℕ → ℕ → ℕ) (Tb κ : ℕ) (μ : ℝ)
    (hF : ∀ i < n, ∀ d γ, d < Th → (d : ZMod Th) = piR γ → RC m β' (F i d) Tb (κ * nm γ) (μ * (toR γ * β i))) :
    RC m β' (∑ i ∈ range n, sel (Nat.beq (dig kK P i % Th) 0) 0 (F i (dig kK P i % Th))) (n * Tb) (κ * ν) (μ * v) := by
  obtain ⟨c, d, h1, h2, h3, h4, h5⟩ := h
  have H : ∀ i < n, RC m β' (sel (Nat.beq (dig kK P i % Th) 0) 0 (F i (dig kK P i % Th))) Tb (κ * nm (c i)) (μ * (toR (c i) * β i)) := by
    intro i hi
    have e1 : ((dig kK P i % Th : ℕ) : ZMod Th) = piR (c i) := by rw [ZMod.natCast_mod, digit_of h1 h2 hT hi, h3]
    cases hb : Nat.beq (dig kK P i % Th) 0
    · rw [sel_false]; exact hF i hi _ _ (Nat.mod_lt _ Th_pos) e1
    · have e2 : dig kK P i % Th = 0 := Nat.eq_of_beq_eq_true hb
      rw [e2, Nat.cast_zero] at e1
      have e3 : nm (c i) ≤ ν := (single_le_sum (f := fun i => nm (c i)) (fun _ _ => Nat.zero_le _) (mem_range.mpr hi)).trans h5
      have e4 : c i = 0 := piR_inj e1.symm (by omega)
      rw [sel_true, e4]
      exact RC_mono RC_zero (Nat.zero_le _) (Nat.zero_le _) (by simp)
  refine RC_mono (RC_sumR n H) (by simp) ?_ ?_
  · rw [← mul_sum]; exact Nat.mul_le_mul_left _ h5
  · rw [← mul_sum, h4]

end

theorem nC_eq : nC = 2 ^ lC := by decide

theorem RC_bnd {β β' : ℕ → ℝ} {P T ν : ℕ} {v : ℝ} (h : RC nC β P T ν v) (hT : T < 2 ^ kK) (hν : 8 * ν < rho)
    (f : ℕ → ℕ → ℕ) (Tb κ : ℕ) (μ : ℝ)
    (hF : ∀ i < nC, ∀ d γ, d < Th → (d : ZMod Th) = piR γ → RC nC β' (f i d) Tb (κ * nm γ) (μ * (toR γ * β i))) :
    RC nC β' (bnd f P) (nC * Tb) (κ * ν) (μ * v) := by
  unfold bnd
  cases hb : blt P (BIG nC)
  · rw [sel_false]; exact RC_big _ _ _
  · have h1 := blt_iff.mp hb
    have h2 := RC_bind (h h1) hT hν f Tb κ μ hF
    rw [sel_true, sumD_eq _ _ _ _ (by rw [← nC_eq]; exact h1), ← nC_eq]
    simp only [force_eq, zero_add]
    exact h2

/-! ## 9. Class vectors -/

theorem repA_spec (n : ℕ) : ∀ x, (repA n x).length ≤ n ∧ ∀ j ∈ repA n x, j < 36 := by
  induction n with
  | zero => intro x; exact ⟨le_rfl, fun j hj => absurd hj List.not_mem_nil⟩
  | succ n ih =>
    intro x
    have e : repA (n + 1) x = sel (blt (x % 64) 36) ((x % 64) :: repA n (x >>> 6)) [] := by
      change (force (x % 64) fun j => sel (blt j 36) (j :: repA n (x >>> 6)) []) = _
      rw [force_eq]
    rw [e]
    cases hb : blt (x % 64) 36
    · rw [sel_false]; exact ⟨Nat.zero_le _, fun j hj => absurd hj List.not_mem_nil⟩
    · rw [sel_true]
      refine ⟨Nat.succ_le_succ (ih _).1, fun j hj => ?_⟩
      rcases List.mem_cons.mp hj with rfl | h
      · exact blt_iff.mp hb
      · exact (ih _).2 j h

section
variable (z : Fin 12 → ℝ) (w : Fin 12 → ℂ) (T : Tab)

theorem rep_len (i : ℕ) : (rep T i).length ≤ 7 := (repA_spec 7 _).1
theorem rep_lt (i : ℕ) : ∀ j ∈ rep T i, j < 36 := (repA_spec 7 _).2

/-- value of a class slot -/
noncomputable def bc (i : ℕ) : ℝ := A z w (rep T i)

theorem RC_put (hA : autOK = true) {l : List ℕ} (hl : ∀ j ∈ l, j < 36) (hn : l.length ≤ 7) {d Tb : ℕ} {γ : R5}
    (hd : (d : ZMod Th) = piR γ) (hT : d ≤ Tb) {I : ℕ} (hI : I = IL l) (J : ℕ) :
    RC nC (bc z w T) (put T d I J) Tb (nm γ) (toR γ * A z w l) := by
  have hi : cid T J < nC := Nat.mod_lt _ (by decide)
  unfold put
  rw [force_eq, force_eq]
  generalize cid T J = i at hi ⊢
  generalize pos J (cJ T i) = p
  cases h1 : blt p 240
  · rw [sel_false]; exact RC_big _ _ _
  · cases h2 : Nat.beq (dig wW I p) (cI T i)
    · rw [sel_true, sel_false]; exact RC_big _ _ _
    · have h3 : codeL 8 (l.map (act p)) = codeL 8 (rep T i) := by
        rw [← dig_IL hA hl hn (blt_iff.mp h1), ← hI]; exact Nat.eq_of_beq_eq_true h2
      have h4 := code8_perm (by simpa using hn) (rep_len T i) h3
      rw [sel_true, sel_true, shl_eq]
      refine RC_mono (RC_single hi hd hT) le_rfl le_rfl ?_
      rw [bc, ← A_perm z w h4, A_act z w hA p hl]

theorem RC_putL (hA : autOK = true) {l : List ℕ} (hl : ∀ j ∈ l, j < 36) (hn : l.length ≤ 7) {d Tb : ℕ} {γ : R5}
    (hd : (d : ZMod Th) = piR γ) (hT : d ≤ Tb) : RC nC (bc z w T) (putL T d l) Tb (nm γ) (toR γ * A z w l) :=
  RC_put z w T hA hl hn hd hT rfl _

/-! multiplication by polynomials in `M` -/

/-- the coefficient `a + b sqrt5` -/
def cz (c : ℤ × ℤ) : R5 := ⟨c.1, c.2⟩

theorem nmz_eq (c : ℤ × ℤ) : nmz c = nm (cz c) := rfl

theorem emod_cast (a : ℤ) : (((a % (Th : ℤ)).toNat : ℕ) : ZMod Th) = (a : ZMod Th) := by
  have h : ((a % (Th : ℤ)).toNat : ℤ) = a % (Th : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ (by have := Th_pos; omega))
  have h2 : (((a % (Th : ℤ)).toNat : ℤ) : ZMod Th) = ((a % (Th : ℤ) : ℤ) : ZMod Th) := by rw [h]
  rw [Int.cast_natCast] at h2
  rw [h2, ZMod.intCast_mod]

theorem rz_cast (c : ℤ × ℤ) : ((rz c : ℕ) : ZMod Th) = piR (cz c) := by
  change ((((c.1 % (Th : ℤ)).toNat + rho * (c.2 % (Th : ℤ)).toNat) % Th : ℕ) : ZMod Th) = _
  rw [ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul, emod_cast, emod_cast, piR_apply]
  simp only [cz]
  push_cast
  ring

theorem rz_lt (c : ℤ × ℤ) : rz c < Th := Nat.mod_lt _ Th_pos

/-- value of a polynomial in `M` -/
noncomputable def evP (p : List (ℤ × ℤ)) (M : ℝ) : ℝ := match p with
  | [] => 0
  | c :: p => toR (cz c) + M * evP p M

theorem RC_scal {β : ℕ → ℝ} (c : ℤ × ℤ) {R Tb ν : ℕ} {v : ℝ} (h : RC nC β R Tb ν v) (hT : Tb < 2 ^ kK) (hν : 8 * ν < rho) :
    RC nC β (scal c R) (nC * Th) (nmz c * ν) (toR (cz c) * v) := by
  unfold scal
  rw [force_eq]
  refine RC_bnd h hT hν _ Th (nmz c) (toR (cz c)) fun i hi d γ _ hd => ?_
  rw [shl_eq]
  have e : ((Nat.mod (Nat.mul (rz c) d) Th : ℕ) : ZMod Th) = piR (cz c * γ) := by
    rw [modTh, map_mul, ← hd, ← rz_cast]; exact Nat.cast_mul _ _
  refine RC_mono (RC_single hi e (Nat.mod_lt _ Th_pos).le) le_rfl ?_ ?_
  · rw [nmz_eq]; exact nm_mul _ _
  · rw [map_mul, mul_assoc]

theorem RC_mulM (hA : autOK = true) {R Tb ν : ℕ} {v : ℝ} (h : RC nC (bc z w T) R Tb ν v) (hT : Tb < 2 ^ kK) (hν : 8 * ν < rho) :
    RC nC (bc z w T) (mulM T R) (nC * (12 * Th)) (12 * ν) ((∑ v, z v) * v) := by
  unfold mulM
  refine RC_bnd h hT hν _ (12 * Th) 12 (∑ v, z v) fun i _ d γ hd1 hd => ?_
  cases h1 : Nat.ble (lenL (rep T i)) 6
  · rw [sel_false]; exact RC_big _ _ _
  · have h2 : (rep T i).length ≤ 6 := by rw [← lenL_eq]; exact Nat.le_of_ble_eq_true h1
    rw [sel_true, sumR_eq]
    have h3 : ∀ v < 12, RC nC (bc z w T) (put T d (Nat.add (PK (Nat.mul 3 v)) (IL (rep T i))) (Nat.add (PJ T (Nat.mul 3 v)) (JL T (rep T i))))
        Th (nm γ) (toR γ * A z w (3 * v :: rep T i)) := by
      intro v hv
      refine RC_put z w T hA (l := 3 * v :: rep T i) ?_ (Nat.succ_le_succ h2) hd hd1.le rfl _
      intro j hj
      rcases List.mem_cons.mp hj with rfl | h
      · omega
      · exact rep_lt T i j h
    refine RC_mono (RC_sumR 12 h3) (by simp) (by simp) ?_
    rw [← mul_sum, A_mulM, bc]; ring

theorem T13 : 13 * nC * Th < 2 ^ kK := by decide +kernel

theorem RC_ap (hA : autOK = true) {R Tb ν : ℕ} {v : ℝ} (h : RC nC (bc z w T) R Tb ν v) (hT : Tb < 2 ^ kK) (hν : 8 * ν < rho)
    (p : List (ℤ × ℤ)) (hp : 8 * apN ν p < rho) :
    RC nC (bc z w T) (ap T R p) (13 * nC * Th) (apN ν p) (evP p (∑ v, z v) * v) := by
  induction p with
  | nil => exact RC_mono RC_zero (Nat.zero_le _) le_rfl (by simp [evP])
  | cons c p ih =>
    have e : apN ν (c :: p) = nmz c * ν + 12 * apN ν p := rfl
    have ih' := ih (by omega)
    have h1 := RC_add (RC_scal c h hT hν) (RC_mulM z w T hA ih' T13 (by omega))
    refine RC_mono h1 (le_of_eq (by ring)) le_rfl ?_
    rw [evP]; ring

/-! the relation `w * conj w = 1 - z^2` -/

theorem fpA_spec (l : List ℕ) : ∀ a, (fpA l a).1 ≠ 0 →
    (a :: l).Perm ((fpA l a).1 :: ((fpA l a).1 + 1) :: (fpA l a).2) ∧ (fpA l a).1 % 3 = 1 := by
  induction l with
  | nil => intro a h; exact absurd rfl h
  | cons b t ih =>
    intro a h
    have e : fpA (b :: t) a = sel (sel (Nat.beq (a % 3) 1) (Nat.beq b (a + 1)) false) (a, t) ((fpA t b).1, a :: (fpA t b).2) := rfl
    cases hb : sel (Nat.beq (a % 3) 1) (Nat.beq b (a + 1)) false
    · rw [hb, sel_false] at e
      rw [e] at h ⊢
      obtain ⟨h1, h2⟩ := ih b h
      refine ⟨(h1.cons a).trans ?_, h2⟩
      exact (List.Perm.swap _ _ _).trans ((List.Perm.swap _ _ _).cons _)
    · rw [hb, sel_true] at e
      rw [e]
      obtain ⟨h1, h2⟩ := sel_and.mp hb
      rw [Nat.eq_of_beq_eq_true h2]
      exact ⟨List.Perm.refl _, Nat.eq_of_beq_eq_true h1⟩

theorem fpr_spec (l : List ℕ) (h : (fpr l).1 ≠ 0) :
    l.Perm ((fpr l).1 :: ((fpr l).1 + 1) :: (fpr l).2) ∧ (fpr l).1 % 3 = 1 := by
  cases l with
  | nil => exact absurd rfl h
  | cons a t => exact fpA_spec t a h

theorem RC_nfT (hA : autOK = true) (hu : ∀ v, z v ^ 2 + Complex.normSq (w v) = 1) (n : ℕ) : ∀ (d e : ℕ) (γ : R5) (l : List ℕ),
    d ≤ Th → e ≤ Th → (d : ZMod Th) = piR γ → (e : ZMod Th) = piR (-γ) → (∀ j ∈ l, j < 36) → l.length ≤ 7 →
    RC nC (bc z w T) (nfT T n d e l) (2 ^ n * Th) (2 ^ n * nm γ) (toR γ * A z w l) := by
  induction n with
  | zero =>
    intro d e γ l hd _ h1 _ hl hn
    rw [pow_zero, one_mul, one_mul]
    exact RC_putL z w T hA hl hn h1 hd
  | succ n ih =>
    intro d e γ l hd he h1 h2 hl hn
    have e1 : nfT T (n + 1) d e l = sel (Nat.beq (fpr l).1 0) (putL T d l)
        (nfT T n d e (fpr l).2 + nfT T n e d (((fpr l).1 - 1) :: ((fpr l).1 - 1) :: (fpr l).2)) := by
      change (force (fpr l).1 fun a => sel (Nat.beq a 0) (putL T d l)
        (nfT T n d e (fpr l).2 + nfT T n e d ((a - 1) :: (a - 1) :: (fpr l).2))) = _
      rw [force_eq]
    rw [e1]
    cases hb : Nat.beq (fpr l).1 0
    · have h3 : (fpr l).1 ≠ 0 := fun h => by rw [h] at hb; exact absurd hb (by decide)
      obtain ⟨h4, h5⟩ := fpr_spec l h3
      have h6 : ∀ j ∈ (fpr l).2, j < 36 := fun j hj => hl j (h4.symm.subset (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hj)))
      have h7 : (fpr l).1 < 36 := hl _ (h4.symm.subset List.mem_cons_self)
      have h8 : l.length = (fpr l).2.length + 2 := by rw [h4.length_eq]; rfl
      have r1 := ih d e γ (fpr l).2 hd he h1 h2 h6 (by omega)
      have r2 := ih e d (-γ) (((fpr l).1 - 1) :: ((fpr l).1 - 1) :: (fpr l).2) he hd h2 (by rw [neg_neg]; exact h1)
        (by
          intro j hj
          rcases List.mem_cons.mp hj with rfl | hj
          · omega
          · rcases List.mem_cons.mp hj with rfl | hj
            · omega
            · exact h6 j hj)
        (by rw [List.length_cons, List.length_cons]; omega)
      rw [sel_false]
      refine RC_mono (RC_add r1 r2) (le_of_eq (by ring)) (le_of_eq (by rw [nm_neg]; ring)) ?_
      rw [A_perm z w h4, A_rel z w hu h5, map_neg]; ring
    · rw [sel_true]
      refine RC_mono (RC_putL z w T hA hl hn h1 hd) ?_ ?_ rfl
      · exact Nat.le_mul_of_pos_left _ (by positivity)
      · exact Nat.le_mul_of_pos_left _ (by positivity)

theorem RC_nfV (hA : autOK = true) (hu : ∀ v, z v ^ 2 + Complex.normSq (w v) = 1) {R Tb ν : ℕ} {v : ℝ}
    (h : RC nC (bc z w T) R Tb ν v) (hT : Tb < 2 ^ kK) (hν : 8 * ν < rho) :
    RC nC (bc z w T) (nfV T R) (nC * (8 * Th)) (8 * ν) v := by
  unfold nfV
  rw [← one_mul v]
  refine RC_bnd h hT hν _ (8 * Th) 8 1 fun i hi d γ hd1 hd => ?_
  cases hb : Nat.beq (fpr (rep T i)).1 0
  · rw [sel_false, one_mul]
    refine RC_nfT z w T hA hu 3 d (Nat.sub Th d) γ (rep T i) hd1.le (Nat.sub_le _ _) hd ?_ (rep_lt T i) (rep_len T i)
    rw [map_neg, ← hd]
    change ((Th - d : ℕ) : ZMod Th) = _
    rw [Nat.cast_sub hd1.le, ZMod.natCast_self, zero_sub]
  · rw [sel_true, shl_eq, one_mul]
    exact RC_mono (RC_single hi hd le_rfl) (by omega) (by omega) rfl

end
end IcoSOS

namespace IcoSOS
open Finset

/-! ## 10. Positivity of the matrix of a block -/

theorem quad_dom (m : ℕ) (W : ℕ → ℕ → ℝ) (hs : ∀ l k, W l k = W k l)
    (hd : ∀ k < m, ∑ l ∈ range m, (if l = k then 0 else |W l k|) ≤ W k k) (r : ℕ → ℝ) :
    0 ≤ ∑ l ∈ range m, ∑ k ∈ range m, W l k * (r l * r k) := by
  set D : ℕ → ℕ → ℝ := fun l k => if l = k then 0 else |W l k| with hD
  have hDs : ∀ l k, D l k = D k l := by
    intro l k
    simp only [hD]
    by_cases h : l = k
    · rw [if_pos h, if_pos h.symm]
    · rw [if_neg h, if_neg (Ne.symm h), hs l k]
  have h1 : ∀ l k, (if l = k then W k k * r k ^ 2 else 0) - D l k * r l ^ 2 / 2 - D l k * r k ^ 2 / 2 ≤ W l k * (r l * r k) := by
    intro l k
    simp only [hD]
    by_cases h : l = k
    · subst h; simp only [if_true]; nlinarith
    · rw [if_neg h, if_neg h]
      have h2 : -(|W l k| * |r l * r k|) ≤ W l k * (r l * r k) := by
        rw [← abs_mul]; exact neg_abs_le _
      have h3 : |r l * r k| ≤ (r l ^ 2 + r k ^ 2) / 2 := by
        rw [abs_le]; constructor <;> nlinarith [sq_nonneg (r l + r k), sq_nonneg (r l - r k)]
      nlinarith [abs_nonneg (W l k), mul_le_mul_of_nonneg_left h3 (abs_nonneg (W l k))]
  have h2 : ∑ l ∈ range m, ∑ k ∈ range m, D l k * r l ^ 2 / 2 = ∑ l ∈ range m, ∑ k ∈ range m, D l k * r k ^ 2 / 2 := by
    rw [sum_comm]
    exact sum_congr rfl fun l _ => sum_congr rfl fun k _ => by rw [hDs]
  have h3 : ∑ l ∈ range m, ∑ k ∈ range m, (if l = k then W k k * r k ^ 2 else 0) = ∑ k ∈ range m, W k k * r k ^ 2 := by
    rw [sum_comm]
    refine sum_congr rfl fun k hk => ?_
    rw [sum_ite_eq', if_pos hk]
  have h4 : ∑ l ∈ range m, ∑ k ∈ range m, D l k * r k ^ 2 / 2 = ∑ k ∈ range m, (∑ l ∈ range m, D l k) * r k ^ 2 / 2 := by
    rw [sum_comm]
    exact sum_congr rfl fun k _ => by rw [sum_mul, sum_div]
  calc 0 ≤ ∑ k ∈ range m, (W k k - ∑ l ∈ range m, D l k) * r k ^ 2 :=
        sum_nonneg fun k hk => mul_nonneg (sub_nonneg.mpr (hd k (mem_range.mp hk))) (sq_nonneg _)
    _ = ∑ l ∈ range m, ∑ k ∈ range m, ((if l = k then W k k * r k ^ 2 else 0) - D l k * r l ^ 2 / 2 - D l k * r k ^ 2 / 2) := by
        simp only [sum_sub_distrib]
        rw [h2, h3, h4, ← sum_sub_distrib, ← sum_sub_distrib]
        exact sum_congr rfl fun k _ => by ring
    _ ≤ _ := sum_le_sum fun l _ => sum_le_sum fun k _ => h1 l k

theorem s5_bd : |(kP : ℝ) * Real.sqrt 5 - sP| ≤ 1 := by
  have h0 : 0 ≤ (kP : ℝ) * Real.sqrt 5 := by positivity
  have h1 : ((kP : ℝ) * Real.sqrt 5) ^ 2 = 5 * (kP : ℝ) ^ 2 := by rw [mul_pow, Real.sq_sqrt (by norm_num)]; ring
  have h2 : (sP : ℝ) ^ 2 ≤ 5 * (kP : ℝ) ^ 2 := by exact_mod_cast (show sP ^ 2 ≤ 5 * kP ^ 2 by decide +kernel)
  have h3 : 5 * (kP : ℝ) ^ 2 ≤ ((sP : ℝ) + 1) ^ 2 := by exact_mod_cast (show 5 * kP ^ 2 ≤ (sP + 1) ^ 2 by decide +kernel)
  have h4 : (0 : ℝ) ≤ sP := Nat.cast_nonneg _
  have h5 : (sP : ℝ) ≤ (kP : ℝ) * Real.sqrt 5 := by
    apply le_of_sq_le_sq _ h0
    rw [h1]; exact h2
  have h6 : (kP : ℝ) * Real.sqrt 5 ≤ sP + 1 := by
    apply le_of_sq_le_sq _ (by linarith)
    rw [h1]; exact h3
  rw [abs_le]; constructor <;> linarith

section
variable (b : Blk)

/-- entries of the matrix `Q` -/
def Qz (l k : ℕ) : R5 := ⟨(qa b l k : ℤ) - half b.wa, (qb b l k : ℤ) - half b.wb⟩

theorem sel_tri (l k : ℕ) : sel (Nat.ble k l) (tri l k) (tri k l) = sel (Nat.ble l k) (tri k l) (tri l k) := by
  rcases lt_trichotomy l k with h | h | h
  · rw [show Nat.ble k l = false from Bool.eq_false_iff.mpr fun h' => absurd (Nat.le_of_ble_eq_true h') (by omega),
      Nat.ble_eq_true_of_le h.le]; rfl
  · rw [h]
  · rw [show Nat.ble l k = false from Bool.eq_false_iff.mpr fun h' => absurd (Nat.le_of_ble_eq_true h') (by omega),
      Nat.ble_eq_true_of_le h.le]; rfl

theorem Qz_comm (l k : ℕ) : Qz b l k = Qz b k l := by
  have h1 : qa b l k = qa b k l := by unfold qa; rw [sel_tri]
  have h2 : qb b l k = qb b k l := by unfold qb; rw [sel_tri]
  rw [Qz, Qz, h1, h2]

/-- entries of the triangular matrix -/
noncomputable def Lr (l j : ℕ) : ℝ := if j ≤ l then (ld b l j : ℝ) - half b.wl else 0

theorem absd_real (a c : ℕ) : ((absd a c : ℕ) : ℝ) = |(a : ℝ) - c| := by
  have h := absd_cast a c
  have h2 : (((absd a c : ℕ) : ℤ) : ℝ) = ((|(a : ℤ) - c| : ℤ) : ℝ) := by rw [h]
  push_cast at h2
  exact h2

/-- the defect `kP Q - L L^T` -/
noncomputable def Wr (l k : ℕ) : ℝ := (kP : ℝ) * toR (Qz b l k) - ∑ j ∈ range b.m, Lr b l j * Lr b k j

theorem Wr_comm (l k : ℕ) : Wr b l k = Wr b k l := by
  unfold Wr
  rw [Qz_comm]
  congr 1
  exact sum_congr rfl fun j _ => mul_comm _ _

theorem Wr_eq {l k : ℕ} (hkl : k ≤ l) (hl : l < b.m) :
    Wr b l k = ((fp b l k : ℝ) - fm b l k) + ((qb b l k : ℝ) - half b.wb) * ((kP : ℝ) * Real.sqrt 5 - sP) := by
  have h1 : ∑ j ∈ range b.m, Lr b l j * Lr b k j =
      ∑ j ∈ range (k + 1), ((ld b l j : ℝ) - half b.wl) * ((ld b k j : ℝ) - half b.wl) := by
    symm
    rw [← sum_subset (s₁ := range (k + 1)) (s₂ := range b.m)]
    · refine sum_congr rfl fun j hj => ?_
      have h : j ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hj)
      rw [Lr, Lr, if_pos h, if_pos (h.trans hkl)]
    · intro j hj; rw [mem_range] at hj ⊢; omega
    · intro j _ hj
      have h : ¬ j ≤ k := fun h => hj (mem_range.mpr (Nat.lt_succ_of_le h))
      rw [Lr, Lr, if_neg h, mul_zero]
  have h2 : ∑ j ∈ range (k + 1), ((ld b l j : ℝ) - half b.wl) * ((ld b k j : ℝ) - half b.wl) =
      (lp b l k (k + 1) : ℝ) - half b.wl * (ls b l (k + 1) + ls b k (k + 1)) + (k + 1) * (half b.wl * half b.wl) := by
    have e1 : (lp b l k (k + 1) : ℝ) = ∑ j ∈ range (k + 1), (ld b l j : ℝ) * ld b k j := by
      unfold lp; rw [sumR_eq, Nat.cast_sum]; exact sum_congr rfl fun j _ => Nat.cast_mul _ _
    have e2 : ∀ i, (ls b i (k + 1) : ℝ) = ∑ j ∈ range (k + 1), (ld b i j : ℝ) := by
      intro i; unfold ls; rw [sumR_eq, Nat.cast_sum]
    rw [e1, e2, e2]
    have e3 : ∀ j, ((ld b l j : ℝ) - half b.wl) * ((ld b k j : ℝ) - half b.wl) =
        (ld b l j : ℝ) * ld b k j - half b.wl * (ld b l j + ld b k j) + half b.wl * half b.wl := by intro j; ring
    simp only [e3, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul]
    push_cast; ring
  have h3 : (fp b l k : ℝ) = qa b l k * kP + qb b l k * sP + half b.wl * (ls b l (k + 1) + ls b k (k + 1)) := by
    have : fp b l k = qa b l k * kP + qb b l k * sP + half b.wl * (ls b l (k + 1) + ls b k (k + 1)) := rfl
    rw [this]; push_cast; ring
  have h4 : (fm b l k : ℝ) = half b.wa * kP + half b.wb * sP + (lp b l k (k + 1) + (k + 1) * (half b.wl * half b.wl)) := by
    have : fm b l k = half b.wa * kP + half b.wb * sP + (lp b l k (k + 1) + (k + 1) * (half b.wl * half b.wl)) := rfl
    rw [this]; push_cast; ring
  rw [Wr, h1, h2, h3, h4, toR_apply, Qz]
  push_cast; ring

theorem Wr_abs {l k : ℕ} (hkl : k ≤ l) (hl : l < b.m) : |Wr b l k| ≤ fa b l k := by
  have h : (fa b l k : ℝ) = |(fp b l k : ℝ) - fm b l k| + |(qb b l k : ℝ) - half b.wb| := by
    have : fa b l k = absd (fp b l k) (fm b l k) + absd (qb b l k) (half b.wb) := rfl
    rw [this, Nat.cast_add, absd_real, absd_real]
  rw [Wr_eq b hkl hl, h]
  refine (abs_add_le _ _).trans (add_le_add_right ?_ _)
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) s5_bd

theorem Q_psd (h : psdOK b = true) (r : ℕ → ℝ) :
    0 ≤ ∑ l ∈ range b.m, ∑ k ∈ range b.m, toR (Qz b l k) * (r l * r k) := by
  have hW := quad_dom b.m (Wr b) (Wr_comm b) (fun k hk => by
    have h1 := Nat.le_of_ble_eq_true ((allR_iff _ _).mp h k hk)
    rw [sumR_eq] at h1
    have h2 : ((fm b k k + ab b k k + ∑ l ∈ range b.m, sel (Nat.beq l k) 0 (sel (Nat.ble k l) (fa b l k) (fa b k l)) : ℕ) : ℝ) ≤ fp b k k :=
      by exact_mod_cast h1
    push_cast at h2
    have h3 : (ab b k k : ℝ) = |(qb b k k : ℝ) - half b.wb| := absd_real _ _
    have h4 : (fp b k k : ℝ) - fm b k k - |(qb b k k : ℝ) - half b.wb| ≤ Wr b k k := by
      rw [Wr_eq b le_rfl hk]
      have h5 : |((qb b k k : ℝ) - half b.wb) * ((kP : ℝ) * Real.sqrt 5 - sP)| ≤ |(qb b k k : ℝ) - half b.wb| := by
        rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) s5_bd
      have h6 := neg_abs_le (((qb b k k : ℝ) - half b.wb) * ((kP : ℝ) * Real.sqrt 5 - sP))
      linarith
    refine le_trans (sum_le_sum fun l hl => ?_) (le_trans (by linarith : _ ≤ (fp b k k : ℝ) - fm b k k - |(qb b k k : ℝ) - half b.wb|) h4)
    have hl' := mem_range.mp hl
    by_cases hlk : l = k
    · rw [if_pos hlk]; exact Nat.cast_nonneg _
    · rw [if_neg hlk, show Nat.beq l k = false from Bool.eq_false_iff.mpr fun h' => hlk (Nat.eq_of_beq_eq_true h'), sel_false]
      rcases lt_or_gt_of_ne hlk with hlt | hgt
      · rw [show Nat.ble k l = false from Bool.eq_false_iff.mpr fun h' => absurd (Nat.le_of_ble_eq_true h') (by omega), sel_false, Wr_comm]
        exact Wr_abs b hlt.le hk
      · rw [Nat.ble_eq_true_of_le (show k ≤ l by omega), sel_true]
        exact Wr_abs b (by omega) hl') r
  have hL : ∑ l ∈ range b.m, ∑ k ∈ range b.m, (∑ j ∈ range b.m, Lr b l j * Lr b k j) * (r l * r k) =
      ∑ j ∈ range b.m, (∑ l ∈ range b.m, Lr b l j * r l) ^ 2 := by
    have e : ∀ j, (∑ l ∈ range b.m, Lr b l j * r l) ^ 2 = ∑ l ∈ range b.m, ∑ k ∈ range b.m, Lr b l j * Lr b k j * (r l * r k) := by
      intro j
      rw [sq, sum_mul_sum]
      exact sum_congr rfl fun l _ => sum_congr rfl fun k _ => by ring
    simp only [e, sum_mul]
    rw [sum_comm' (t' := range b.m) (s' := fun _ => range b.m) (by simp)]
    conv_rhs => rw [sum_comm' (t' := range b.m) (s' := fun _ => range b.m) (by simp)]
    rw [sum_comm]
    refine sum_congr rfl fun l _ => ?_
    exact sum_comm
  have hk : (0 : ℝ) < kP := by exact_mod_cast (show 0 < kP by decide +kernel)
  have e : (kP : ℝ) * ∑ l ∈ range b.m, ∑ k ∈ range b.m, toR (Qz b l k) * (r l * r k) =
      ∑ l ∈ range b.m, ∑ k ∈ range b.m, Wr b l k * (r l * r k) + ∑ j ∈ range b.m, (∑ l ∈ range b.m, Lr b l j * r l) ^ 2 := by
    rw [← hL, ← sum_add_distrib, mul_sum]
    refine sum_congr rfl fun l _ => ?_
    rw [← sum_add_distrib, mul_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [Wr]; ring
  have h7 : 0 ≤ (kP : ℝ) * ∑ l ∈ range b.m, ∑ k ∈ range b.m, toR (Qz b l k) * (r l * r k) := by
    rw [e]; exact add_nonneg hW (sum_nonneg fun j _ => sq_nonneg _)
  exact nonneg_of_mul_nonneg_right h7 hk

end
end IcoSOS

namespace IcoSOS
open Finset

/-! ## 11. Gram matrices -/

theorem cast_sumL {α : Type} (l : List α) (f : α → ℕ) (g : α → R5) (h : ∀ a ∈ l, ((f a : ℕ) : ZMod Th) = piR (g a)) :
    ((sumL l f : ℕ) : ZMod Th) = piR (l.map g).sum := by
  induction l with
  | nil => rw [sumL_nil, List.map_nil, List.sum_nil, map_zero, Nat.cast_zero]
  | cons a l ih =>
    rw [sumL_cons, List.map_cons, List.sum_cons, map_add, Nat.cast_add, h a List.mem_cons_self,
      ih fun b hb => h b (List.mem_cons_of_mem _ hb)]

theorem nm_lsum {α : Type} (l : List α) (g : α → R5) (N : α → ℕ) (h : ∀ a ∈ l, nm (g a) ≤ N a) : nm (l.map g).sum ≤ sumL l N := by
  induction l with
  | nil => simp [nm]
  | cons a l ih =>
    rw [sumL_cons, List.map_cons, List.sum_cons]
    exact (nm_add _ _).trans (Nat.add_le_add (h a List.mem_cons_self) (ih fun b hb => h b (List.mem_cons_of_mem _ hb)))

theorem sumL_mul_right {α : Type} (l : List α) (f : α → ℕ) (c : ℕ) : sumL l (fun a => f a * c) = sumL l f * c := by
  induction l with
  | nil => rw [sumL_nil, sumL_nil, zero_mul]
  | cons a l ih => rw [sumL_cons, sumL_cons, ih, add_mul]

theorem sumL_mul_left {α : Type} (l : List α) (f : α → ℕ) (c : ℕ) : sumL l (fun a => c * f a) = c * sumL l f := by
  induction l with
  | nil => rw [sumL_nil, sumL_nil, mul_zero]
  | cons a l ih => rw [sumL_cons, sumL_cons, ih, mul_add]

theorem sumL_one {α : Type} (l : List α) : sumL l (fun _ => 1) = lenL l := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [sumL_cons, ih, Nat.add_comm]; rfl

section
variable (b : Blk) (H : ℕ → List (ℕ × Bool))

/-- entries of the matrix `B` -/
def Bz (e : ℕ × ℕ × ℕ) : R5 := ⟨(e.2.1 : ℤ) - b.ob, (e.2.2 : ℤ) - b.ob⟩

/-- entries of the Gram matrix `B^T Q B` -/
def Gz (x t y u : ℕ) : R5 := ((b.col x t).map fun e => Bz b e * ((b.col y u).map fun e' => Qz b e.1 e'.1 * Bz b e').sum).sum

/-- offsets are not larger than the modulus -/
def Wid : Prop := half b.wa ≤ Th ∧ half b.wb ≤ Th ∧ b.ob ≤ Th

theorem QB_cast (hw : Wid b) (y u l : ℕ) :
    ((QB b y u l : ℕ) : ZMod Th) = piR ((b.col y u).map fun e' => Qz b l e'.1 * Bz b e').sum := by
  unfold QB
  rw [modTh]
  refine cast_sumL _ _ _ fun e _ => ?_
  rw [force_eq, map_mul]
  change ((qr b l e.1 * br b e : ℕ) : ZMod Th) = _
  rw [Nat.cast_mul]
  congr 1
  · exact res_cast _ _ _ _ hw.1 hw.2.1
  · exact res_cast _ _ _ _ hw.2.2 hw.2.2

theorem gij_cast (hw : Wid b) (x t y u : ℕ) :
    ((gij b H x t y u : ℕ) : ZMod Th) = piR (((lenL (H b.ch) : ℕ) : R5) * Gz b x t y u) := by
  unfold gij
  rw [modTh, map_mul, map_natCast]
  change ((lenL (H b.ch) * sumL (b.col x t) (fun e => force e.1 fun l => Nat.mul (br b e) (QB b y u l)) : ℕ) : ZMod Th) = _
  rw [Nat.cast_mul]
  congr 1
  refine cast_sumL _ _ _ fun e _ => ?_
  rw [force_eq, map_mul, ← QB_cast b hw]
  change ((br b e * QB b y u e.1 : ℕ) : ZMod Th) = _
  rw [Nat.cast_mul]
  congr 1
  exact res_cast _ _ _ _ hw.2.2 hw.2.2

theorem gij_lt (x t y u : ℕ) : gij b H x t y u < Th := Nat.mod_lt _ Th_pos

theorem absd_natAbs (a c : ℕ) : ((a : ℤ) - c).natAbs = absd a c := by
  have h := absd_cast a c
  rw [Int.abs_eq_natAbs] at h
  exact_mod_cast h.symm

/-- norm of a column of `B` -/
def nbt (x t : ℕ) : ℕ := sumL (b.col x t) fun e => absd e.2.1 b.ob + 3 * absd e.2.2 b.ob

theorem NB_eq (x : ℕ) : NB b x = ∑ t ∈ range (b.cnt x), nbt b x t := sumR_eq _ _

theorem nm_Bz (e : ℕ × ℕ × ℕ) : nm (Bz b e) = absd e.2.1 b.ob + 3 * absd e.2.2 b.ob := by
  rw [nm, Bz, absd_natAbs, absd_natAbs]

theorem absd_half (w x i : ℕ) : absd (dig w x i) (half w) ≤ 2 ^ w := by
  have h1 : dig w x i < 2 ^ w := Nat.mod_lt _ (Nat.two_pow_pos w)
  have h2 : half w ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) (Nat.pred_le w)
  change dig w x i - half w + (half w - dig w x i) ≤ 2 ^ w
  omega

theorem nm_Qz (l k : ℕ) : nm (Qz b l k) ≤ QN b := by
  rw [nm, Qz, absd_natAbs, absd_natAbs]
  exact Nat.add_le_add (absd_half _ _ _) (Nat.mul_le_mul_left 3 (absd_half _ _ _))

theorem nm_Gz (x t y u : ℕ) : nm (Gz b x t y u) ≤ nbt b x t * (QN b * nbt b y u) := by
  unfold Gz
  refine (nm_lsum _ _ (fun e => (absd e.2.1 b.ob + 3 * absd e.2.2 b.ob) * (QN b * nbt b y u)) fun e _ => ?_).trans
    (le_of_eq (sumL_mul_right _ _ _))
  refine (nm_mul _ _).trans ?_
  rw [nm_Bz]
  refine Nat.mul_le_mul_left _ ?_
  refine (nm_lsum _ _ (fun e' => QN b * (absd e'.2.1 b.ob + 3 * absd e'.2.2 b.ob)) fun e' _ => ?_).trans
    (le_of_eq (sumL_mul_left _ _ _))
  refine (nm_mul _ _).trans ?_
  rw [nm_Bz]
  exact Nat.mul_le_mul_right _ (nm_Qz b _ _)

/-- column of `B` as a function -/
noncomputable def bv (x t l : ℕ) : ℝ := ((b.col x t).map fun e => if e.1 = l then toR (Bz b e) else 0).sum

theorem col_sum {c : List (ℕ × ℕ × ℕ)} {m : ℕ} (hc : ∀ e ∈ c, e.1 < m) (f : ℕ × ℕ × ℕ → ℝ) (X : ℕ → ℝ) :
    (c.map fun e => f e * X e.1).sum = ∑ l ∈ range m, (c.map fun e => if e.1 = l then f e else 0).sum * X l := by
  induction c with
  | nil => simp
  | cons e c ih =>
    simp only [List.map_cons, List.sum_cons, add_mul, sum_add_distrib]
    rw [ih fun a ha => hc a (List.mem_cons_of_mem _ ha)]
    congr 1
    simp [ite_mul, hc e List.mem_cons_self]

theorem Gz_real {x t y u : ℕ} (hx : ∀ e ∈ b.col x t, e.1 < b.m) (hy : ∀ e ∈ b.col y u, e.1 < b.m) :
    toR (Gz b x t y u) = ∑ l ∈ range b.m, ∑ k ∈ range b.m, bv b x t l * toR (Qz b l k) * bv b y u k := by
  have h1 : ∀ l, toR ((b.col y u).map fun e' => Qz b l e'.1 * Bz b e').sum = ∑ k ∈ range b.m, toR (Qz b l k) * bv b y u k := by
    intro l
    have h2 := col_sum hy (fun e => toR (Bz b e)) fun k => toR (Qz b l k)
    rw [map_list_sum, List.map_map]
    calc _ = ((b.col y u).map fun e => toR (Bz b e) * toR (Qz b l e.1)).sum := by
            congr 1; exact List.map_congr_left fun e _ => by rw [Function.comp_apply, map_mul, mul_comm]
      _ = _ := h2
      _ = _ := sum_congr rfl fun k _ => mul_comm _ _
  have h3 := col_sum hx (fun e => toR (Bz b e)) fun l => ∑ k ∈ range b.m, toR (Qz b l k) * bv b y u k
  unfold Gz
  rw [map_list_sum, List.map_map]
  calc _ = ((b.col x t).map fun e => toR (Bz b e) * ∑ k ∈ range b.m, toR (Qz b e.1 k) * bv b y u k).sum := by
          congr 1; exact List.map_congr_left fun e _ => by rw [Function.comp_apply, map_mul, h1]
    _ = _ := h3
    _ = _ := sum_congr rfl fun l _ => by
          rw [mul_sum]; exact sum_congr rfl fun k _ => by rw [mul_assoc]; rfl

theorem Gz_symm {x t y u : ℕ} (hx : ∀ e ∈ b.col x t, e.1 < b.m) (hy : ∀ e ∈ b.col y u, e.1 < b.m) :
    toR (Gz b x t y u) = toR (Gz b y u x t) := by
  rw [Gz_real b hx hy, Gz_real b hy hx, sum_comm]
  exact sum_congr rfl fun l _ => sum_congr rfl fun k _ => by rw [Qz_comm]; ring

theorem G_psd (h : psdOK b = true) {ι : Type} (I : Finset ι) (X Y : ι → ℕ) (hc : ∀ p ∈ I, ∀ e ∈ b.col (X p) (Y p), e.1 < b.m)
    (a : ι → ℝ) : 0 ≤ ∑ p ∈ I, ∑ q ∈ I, toR (Gz b (X p) (Y p) (X q) (Y q)) * (a p * a q) := by
  have h1 := Q_psd b h fun l => ∑ p ∈ I, bv b (X p) (Y p) l * a p
  have e : ∑ p ∈ I, ∑ q ∈ I, toR (Gz b (X p) (Y p) (X q) (Y q)) * (a p * a q) =
      ∑ l ∈ range b.m, ∑ k ∈ range b.m, toR (Qz b l k) * ((∑ p ∈ I, bv b (X p) (Y p) l * a p) * ∑ p ∈ I, bv b (X p) (Y p) k * a p) := by
    calc _ = ∑ p ∈ I, ∑ q ∈ I, ∑ l ∈ range b.m, ∑ k ∈ range b.m,
          toR (Qz b l k) * ((bv b (X p) (Y p) l * a p) * (bv b (X q) (Y q) k * a q)) := by
            refine sum_congr rfl fun p hp => sum_congr rfl fun q hq => ?_
            rw [Gz_real b (hc p hp) (hc q hq), sum_mul]
            refine sum_congr rfl fun l _ => ?_
            rw [sum_mul]
            exact sum_congr rfl fun k _ => by ring
      _ = ∑ r ∈ I ×ˢ I, ∑ s ∈ range b.m ×ˢ range b.m,
          toR (Qz b s.1 s.2) * ((bv b (X r.1) (Y r.1) s.1 * a r.1) * (bv b (X r.2) (Y r.2) s.2 * a r.2)) := by
            rw [sum_product]
            refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => ?_
            rw [sum_product]
      _ = ∑ s ∈ range b.m ×ˢ range b.m, ∑ r ∈ I ×ˢ I,
          toR (Qz b s.1 s.2) * ((bv b (X r.1) (Y r.1) s.1 * a r.1) * (bv b (X r.2) (Y r.2) s.2 * a r.2)) := sum_comm
      _ = _ := by
            rw [sum_product]
            refine sum_congr rfl fun l _ => sum_congr rfl fun k _ => ?_
            rw [sum_product, sum_mul_sum, mul_sum]
            refine sum_congr rfl fun p _ => ?_
            rw [mul_sum]
  rw [e]
  exact h1

theorem blk_nonneg (z : Fin 12 → ℝ) (w : Fin 12 → ℂ) (h : psdOK b = true) {ι : Type} (I : Finset ι) (X Y : ι → ℕ)
    (hc : ∀ p ∈ I, ∀ e ∈ b.col (X p) (Y p), e.1 < b.m) (ch : List (ℕ × Bool)) (u : ι → List ℕ) :
    0 ≤ ∑ p ∈ I, ∑ q ∈ I, toR (Gz b (X p) (Y p) (X q) (Y q)) * Sf z w ch (u p) (u q) := by
  have e : ∑ p ∈ I, ∑ q ∈ I, toR (Gz b (X p) (Y p) (X q) (Y q)) * Sf z w ch (u p) (u q) =
      ∑ g ∈ Aut, (∑ p ∈ I, ∑ q ∈ I, toR (Gz b (X p) (Y p) (X q) (Y q)) *
          ((Vf (z ∘ g) (w ∘ g) ch (u p)).re * (Vf (z ∘ g) (w ∘ g) ch (u q)).re) +
        ∑ p ∈ I, ∑ q ∈ I, toR (Gz b (X p) (Y p) (X q) (Y q)) *
          ((Vf (z ∘ g) (w ∘ g) ch (u p)).im * (Vf (z ∘ g) (w ∘ g) ch (u q)).im)) := by
    calc _ = ∑ p ∈ I, ∑ q ∈ I, ∑ g ∈ Aut, toR (Gz b (X p) (Y p) (X q) (Y q)) *
          ((Vf (z ∘ g) (w ∘ g) ch (u p)).re * (Vf (z ∘ g) (w ∘ g) ch (u q)).re +
            (Vf (z ∘ g) (w ∘ g) ch (u p)).im * (Vf (z ∘ g) (w ∘ g) ch (u q)).im) :=
            sum_congr rfl fun p _ => sum_congr rfl fun q _ => by rw [Sf, mul_sum]
      _ = ∑ p ∈ I, ∑ g ∈ Aut, ∑ q ∈ I, toR (Gz b (X p) (Y p) (X q) (Y q)) *
          ((Vf (z ∘ g) (w ∘ g) ch (u p)).re * (Vf (z ∘ g) (w ∘ g) ch (u q)).re +
            (Vf (z ∘ g) (w ∘ g) ch (u p)).im * (Vf (z ∘ g) (w ∘ g) ch (u q)).im) :=
            sum_congr rfl fun p _ => sum_comm
      _ = _ := by
            rw [sum_comm]
            refine sum_congr rfl fun g _ => ?_
            rw [← sum_add_distrib]
            refine sum_congr rfl fun p _ => ?_
            rw [← sum_add_distrib]
            exact sum_congr rfl fun q _ => by rw [mul_add]
  rw [e]
  exact sum_nonneg fun g _ => add_nonneg (G_psd b h I X Y hc _) (G_psd b h I X Y hc _)

end

/-! ## 12. Vectors indexed by the images of a representative -/

theorem RC_pm {n : ℕ} {β : ℕ → ℝ} {Ep Em L g : ℕ} {γ : R5} {vp vm : ℝ} (hp : RC n β Ep L L vp) (hm : RC n β Em L L vm)
    (hg : g < Th) (hg' : (g : ZMod Th) = piR γ) : RC n β (pm n g Ep Em) (2 * L * Th) (nm γ * (2 * L)) (toR γ * (vp - vm)) := by
  unfold pm
  cases h1 : blt Ep (BIG n)
  · rw [sel_false]; exact RC_big _ _ _
  · cases h2 : blt Em (BIG n)
    · rw [sel_true, sel_false]; exact RC_big _ _ _
    · rw [sel_true, sel_true]
      have h3 : ((Nat.sub Th g : ℕ) : ZMod Th) = piR (-γ) := by
        change ((Th - g : ℕ) : ZMod Th) = _
        rw [Nat.cast_sub hg.le, ZMod.natCast_self, zero_sub, hg', map_neg]
      have r1 : RC n β (g * Ep) (g * L) (nm γ * L) (toR γ * vp) := fun _ => Rep_mul hg' (hp (blt_iff.mp h1))
      have r2 : RC n β ((Th - g) * Em) ((Th - g) * L) (nm (-γ) * L) (toR (-γ) * vm) := fun _ => Rep_mul h3 (hm (blt_iff.mp h2))
      refine RC_mono (RC_add r1 r2) ?_ (le_of_eq (by rw [nm_neg]; ring)) (by rw [map_neg]; ring)
      rw [← add_mul, Nat.add_sub_cancel' hg.le]
      nlinarith [Nat.zero_le (L * Th)]

section
variable (z : Fin 12 → ℝ) (w : Fin 12 → ℂ) (T : Tab) (H : ℕ → List (ℕ × Bool)) (s : Sec)

/-- the monomial of a generator -/
def ga (x q : ℕ) : List ℕ := (rp s x).map (act q)

/-- value of a slot of the vector of the pair `(x,y)` -/
noncomputable def bi (x y t : ℕ) : ℝ := A z w ((rp s x).map cjL ++ (rp s y).map (act (rim T s y t)))

theorem mem_app {x y r : ℕ} (hA : autOK = true) (hx : ∀ j ∈ rp s x, j < 36) (hy : ∀ j ∈ rp s y, j < 36) :
    ∀ j ∈ (rp s x).map cjL ++ (rp s y).map (act r), j < 36 := by
  intro j hj
  rcases List.mem_append.mp hj with h | h
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp h; exact cjL_lt (hx i hi)
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp h; exact act_lt hA (hy i hi)

theorem RC_etab (hA : autOK = true) {x y c q q' : ℕ} (hx : ∀ j ∈ rp s x, j < 36) (hy : ∀ j ∈ rp s y, j < 36) (hn : (rp s y).length ≤ 7)
    (hq : q < 120) (hq' : q' < 120) (sg : Bool) :
    RC (nim T s y) (bi z w T s x y) (etab T H s y c q q' sg) (lenL (H c)) (lenL (H c))
      ((H c).map fun e => sel (xnb e.2 sg) (A z w ((ga s x q).map cjL ++ (ga s y q').map (act e.1))) 0).sum := by
  unfold etab
  rw [← sumL_one (H c)]
  refine RC_sumL (H c) fun e _ => ?_
  cases h1 : xnb e.2 sg
  · rw [sel_false, sel_false]; exact RC_mono RC_zero (Nat.zero_le _) (Nat.zero_le _) rfl
  · rw [sel_true, sel_true, force_eq]
    cases h2 : idxOK T s y (rix e.1 q q')
    · rw [sel_false]; exact RC_big _ _ _
    · rw [sel_true, shl_eq]
      set r := rix e.1 q q' with hr
      unfold idxOK at h2
      obtain ⟨h3, h4⟩ := sel_and.mp h2
      obtain ⟨h4, h5⟩ := sel_and.mp h4
      rw [force_eq] at h5
      obtain ⟨h5, h6⟩ := sel_and.mp h5
      rw [blt_iff] at h3 h4 h5
      have h7 : codeL 8 ((rp s y).map (act r)) = codeL 8 ((rp s y).map (act (rim T s y (idx T s y r)))) := by
        rw [← dig_IL hA hy hn h3, ← dig_IL hA hy hn h5]; exact Nat.eq_of_beq_eq_true h6
      have h8 := code8_perm (by simpa using hn) (by simpa using hn) h7
      have h9 : A z w ((ga s x q).map cjL ++ (ga s y q').map (act e.1)) = bi z w T s x y (idx T s y r) := by
        rw [bi, ← A_perm z w (h8.append_left _), ← A_act z w hA q (mem_app s hA hx hy), List.map_append]
        congr 2
        · rw [ga, List.map_map, List.map_map]
          exact List.map_congr_left fun j _ => (act_cjL (by omega)).symm
        · rw [ga, List.map_map, List.map_map]
          exact List.map_congr_left fun j hj => (rix_act hq hq' (hy j hj) h3).symm
      rw [h9]
      refine RC_mono (RC_single (γ := 1) h4 (by simp) le_rfl) le_rfl (le_of_eq nm_one) (by simp)

theorem list_sum_sub {α : Type} (l : List α) (f g : α → ℝ) : (l.map f).sum - (l.map g).sum = (l.map fun a => f a - g a).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons]; rw [← ih]; ring

/-- the contribution of a block to the pair `(x,y)` -/
noncomputable def bval (b : Blk) (x y : ℕ) : ℝ := ∑ t ∈ range (b.cnt x), ∑ u ∈ range (b.cnt y),
  toR (Gz b x t y u) * Sf z w (H b.ch) (ga s x (b.gq x t)) (ga s y (b.gq y u))

theorem nm_nat (L : ℕ) : nm ((L : ℕ) : R5) = L := by simp [nm]

theorem RC_phi (hA : autOK = true) {x y : ℕ} (hx : ∀ j ∈ rp s x, j < 36) (hy : ∀ j ∈ rp s y, j < 36) (hn : (rp s y).length ≤ 7)
    (hb : ∀ b ∈ s.blks, Wid b ∧ chOK (H b.ch) = true ∧ (∀ t < b.cnt x, b.gq x t < 120) ∧ ∀ u < b.cnt y, b.gq y u < 120) :
    RC (nim T s y) (bi z w T s x y) (phi T H s x y) (phiT H s x y) (phiN H s x y) (s.blks.map fun b => bval z w H s b x y).sum := by
  unfold phi phiT phiN
  refine RC_sumL s.blks fun b hb' => ?_
  obtain ⟨hw, hc, hqx, hqy⟩ := hb b hb'
  simp only [force_eq, sumR_eq]
  set L := lenL (H b.ch) with hL
  have h1 : ∀ t < b.cnt x, ∀ u < b.cnt y, RC (nim T s y) (bi z w T s x y)
      (pm (nim T s y) (gij b H x t y u) (etab T H s y b.ch (b.gq x t) (b.gq y u) true) (etab T H s y b.ch (b.gq x t) (b.gq y u) false))
      (2 * L * Th) (L * (2 * L) * QN b * (nbt b x t * nbt b y u))
      (toR (Gz b x t y u) * Sf z w (H b.ch) (ga s x (b.gq x t)) (ga s y (b.gq y u))) := by
    intro t ht u hu
    have r1 := RC_etab z w T H s hA (c := b.ch) hx hy hn (hqx t ht) (hqy u hu) true
    have r2 := RC_etab z w T H s hA (c := b.ch) hx hy hn (hqx t ht) (hqy u hu) false
    refine RC_mono (RC_pm r1 r2 (gij_lt b H x t y u) (gij_cast b H hw x t y u)) le_rfl ?_ ?_
    · have h2 : nm (((L : ℕ) : R5) * Gz b x t y u) ≤ L * (nbt b x t * (QN b * nbt b y u)) :=
        (nm_mul _ _).trans (by rw [nm_nat]; exact Nat.mul_le_mul_left _ (nm_Gz b x t y u))
      refine (Nat.mul_le_mul_right _ h2).trans (le_of_eq ?_)
      ring
    · have hgx : ∀ j ∈ ga s x (b.gq x t), j < 36 := by
        intro j hj; obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hj; exact act_lt hA (hx i hi)
      have hgy : ∀ j ∈ ga s y (b.gq y u), j < 36 := by
        intro j hj; obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hj; exact act_lt hA (hy i hi)
      rw [Sf_eq z w hA hc hgx hgy, list_sum_sub, map_mul, map_natCast, ← lenL_eq]
      have h3 : ((H b.ch).map fun a => sel (xnb a.2 true) (A z w ((ga s x (b.gq x t)).map cjL ++ (ga s y (b.gq y u)).map (act a.1))) 0 -
          sel (xnb a.2 false) (A z w ((ga s x (b.gq x t)).map cjL ++ (ga s y (b.gq y u)).map (act a.1))) 0) =
          (H b.ch).map fun e => sgn e.2 * A z w ((ga s x (b.gq x t)).map cjL ++ (ga s y (b.gq y u)).map (act e.1)) := by
        refine List.map_congr_left fun e _ => ?_
        obtain ⟨k, sg⟩ := e
        cases sg <;> simp [xnb, sgn]
      rw [h3]; ring
  refine RC_mono (RC_sumR _ fun t ht => RC_sumR _ fun u hu => h1 t ht u hu) (le_of_eq ?_) (le_of_eq ?_) rfl
  · simp only [sum_const, card_range, smul_eq_mul]
    exact (Nat.mul_assoc _ _ _).symm
  · simp only [← mul_sum]
    rw [← sum_mul, ← NB_eq, ← NB_eq]
    rfl

end
end IcoSOS

namespace IcoSOS
open Finset

/-! ## 13. Sectors -/

theorem sumL_append {α : Type} (l l' : List α) (f : α → ℕ) : sumL (l ++ l') f = sumL l f + sumL l' f := by
  rw [sumL_eq, sumL_eq, sumL_eq, List.map_append, List.sum_append]

theorem sumL_map {α γ : Type} (l : List α) (g : α → γ) (f : γ → ℕ) : sumL (l.map g) f = sumL l fun a => f (g a) := by
  rw [sumL_eq, sumL_eq, List.map_map]; rfl

theorem Ia_eq (s : Sec) (x : ℕ) : Ia s x = IL ((rp s x).map cjL) := by
  unfold Ia IL
  rw [sumL_map]
  simp only [force_eq]

theorem Ib_eq (s : Sec) (y r : ℕ) : Ib s y r = IL ((rp s y).map (act r)) := by
  unfold Ib IL
  rw [sumL_map]
  simp only [force_eq]

/-- what the tests of a sector mean -/
structure SecGood (H : ℕ → List (ℕ × Bool)) (s : Sec) : Prop where
  len : ∀ x < nre s, (rp s x).length ≤ 3
  let36 : ∀ x < nre s, ∀ j ∈ rp s x, j < 36
  grp : ∀ b ∈ s.blks, chOK (H b.ch) = true
  wid : ∀ b ∈ s.blks, Wid b
  psd : ∀ b ∈ s.blks, psdOK b = true
  gen : ∀ b ∈ s.blks, ∀ x < nre s, ∀ t < b.cnt x, b.gq x t < 120
  col : ∀ b ∈ s.blks, ∀ x < nre s, ∀ t < b.cnt x, ∀ e ∈ b.col x t, e.1 < b.m

theorem sec_good {H : ℕ → List (ℕ × Bool)} {s : Sec} {nch : ℕ} (h : secOK s nch = true) (hH : ∀ c < nch, chOK (H c) = true) :
    SecGood H s := by
  obtain ⟨h1, h2⟩ := sel_and.mp h
  have h3 := (allR_iff _ _).mp h1
  have h4 : ∀ b ∈ s.blks, b.ch < nch ∧ (∀ x < nre s, ∀ t < b.cnt x, b.gq x t < 120 ∧ ∀ e ∈ b.col x t, e.1 < b.m) ∧
      psdOK b = true ∧ Wid b := by
    intro b hb
    obtain ⟨k1, k2⟩ := sel_and.mp ((allL_iff _ _).mp h2 b hb)
    obtain ⟨k2, k3⟩ := sel_and.mp k2
    obtain ⟨k3, k4⟩ := sel_and.mp k3
    obtain ⟨k4, k5⟩ := sel_and.mp k4
    obtain ⟨k5, k6⟩ := sel_and.mp k5
    refine ⟨blt_iff.mp k1, fun x hx t ht => ?_, k3, Nat.le_of_ble_eq_true k4, Nat.le_of_ble_eq_true k5, Nat.le_of_ble_eq_true k6⟩
    obtain ⟨k7, k8⟩ := sel_and.mp ((allR_iff _ _).mp ((allR_iff _ _).mp k2 x hx) t ht)
    exact ⟨blt_iff.mp k7, fun e he => blt_iff.mp ((allL_iff _ _).mp k8 e he)⟩
  exact {
    len := fun x hx => by rw [← lenL_eq]; exact Nat.le_of_ble_eq_true (sel_and.mp (h3 x hx)).1
    let36 := fun x hx j hj => blt_iff.mp ((allL_iff _ _).mp (sel_and.mp (h3 x hx)).2 j hj)
    grp := fun b hb => hH _ (h4 b hb).1
    wid := fun b hb => (h4 b hb).2.2.2
    psd := fun b hb => (h4 b hb).2.2.1
    gen := fun b hb x hx t ht => ((h4 b hb).2.1 x hx t ht).1
    col := fun b hb x hx t ht => ((h4 b hb).2.1 x hx t ht).2 }

/-- a symmetric double sum from the entries on and above the diagonal -/
theorem tri_sum (n : ℕ) (v : ℕ → ℕ → ℝ) (hs : ∀ x < n, ∀ y < n, v x y = v y x) :
    ∑ y ∈ range n, ∑ x ∈ range (y + 1), (if x = y then (1 : ℝ) else 2) * v x y = ∑ x ∈ range n, ∑ y ∈ range n, v x y := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih fun x hx y hy => hs x (by omega) y (by omega), sum_range_succ _ n, if_pos rfl, sum_range_succ _ n]
    simp only [sum_range_succ _ n, sum_add_distrib]
    have h1 : ∑ x ∈ range n, (if x = n then (1 : ℝ) else 2) * v x n = 2 * ∑ x ∈ range n, v x n := by
      rw [mul_sum]
      exact sum_congr rfl fun x hx => by rw [if_neg (by have := mem_range.mp hx; omega)]
    have h2 : ∑ y ∈ range n, v n y = ∑ x ∈ range n, v x n :=
      sum_congr rfl fun x hx => hs n (Nat.lt_succ_self n) x (by have := mem_range.mp hx; omega)
    rw [h1, h2]; ring

section
variable (z : Fin 12 → ℝ) (w : Fin 12 → ℂ) (T : Tab) (H : ℕ → List (ℕ × Bool)) (s : Sec)

/-- value of the pair `(x,y)` of representatives -/
noncomputable def vpair (x y : ℕ) : ℝ := (s.blks.map fun b => bval z w H s b x y).sum

/-- value of a sector: a sum of squares -/
noncomputable def vsec : ℝ := ∑ x ∈ range (nre s), ∑ y ∈ range (nre s), vpair z w H s x y

theorem RC_term (hA : autOK = true) (hs : SecGood H s) {x y : ℕ} (hx : x < nre s) (hy : y < nre s) (hok : phiOK T H s x y = true) :
    RC nC (bc z w T) (term T H s x y) (nim T s y * Th) (2 * phiN H s x y) ((if x = y then (1 : ℝ) else 2) * vpair z w H s x y) := by
  obtain ⟨h1, h2⟩ := sel_and.mp hok
  obtain ⟨h2, h3⟩ := sel_and.mp h2
  have gx := hs.let36 x hx
  have gy := hs.let36 y hy
  have lx := hs.len x hx
  have ly := hs.len y hy
  have r1 := RC_phi z w T H s hA gx gy (by omega) (fun b hb => ⟨hs.wid b hb, hs.grp b hb, hs.gen b hb x hx, hs.gen b hb y hy⟩)
    (blt_iff.mp h1)
  set f : ℕ := sel (Nat.beq x y) 1 2 with hf
  have hf2 : f ≤ 2 := by rw [hf]; cases Nat.beq x y <;> simp
  have hfr : (f : ℝ) = if x = y then (1 : ℝ) else 2 := by
    rw [hf]
    by_cases h : x = y
    · rw [if_pos h, h, show Nat.beq y y = true from Nat.beq_refl y]; simp
    · rw [if_neg h, show Nat.beq x y = false from Bool.eq_false_iff.mpr fun h' => h (Nat.eq_of_beq_eq_true h')]; simp
  have r2 := RC_bind (m := nC) (β' := bc z w T) r1 (blt_iff.mp h2) (blt_iff.mp h3)
    (fun t d => force (rim T s y t) fun r => put T (Nat.mod (Nat.mul f d) Th) (Nat.add (Ia s x) (Ib s y r)) (Nat.add (Ja T s x) (Jb T s y r)))
    Th 2 (if x = y then (1 : ℝ) else 2) (by
      intro t _ d γ _ hd
      rw [force_eq]
      have e : ((Nat.mod (Nat.mul f d) Th : ℕ) : ZMod Th) = piR (((f : ℕ) : R5) * γ) := by
        rw [modTh, map_mul, map_natCast, ← hd]; exact Nat.cast_mul _ _
      have hI : Nat.add (Ia s x) (Ib s y (rim T s y t)) = IL ((rp s x).map cjL ++ (rp s y).map (act (rim T s y t))) := by
        rw [Ia_eq, Ib_eq]; exact (sumL_append _ _ _).symm
      refine RC_mono (RC_put z w T hA (mem_app s hA gx gy) ?_ e (Nat.mod_lt _ Th_pos).le hI _) le_rfl ?_ ?_
      · rw [List.length_append, List.length_map, List.length_map]; omega
      · refine (nm_mul _ _).trans ?_
        rw [nm_nat]; exact Nat.mul_le_mul_right _ hf2
      · rw [map_mul, map_natCast, hfr, bi, mul_assoc])
  unfold term
  simp only [force_eq, sumR_eq] at r2 ⊢
  exact r2

theorem vpair_symm (hs : SecGood H s) {x y : ℕ} (hx : x < nre s) (hy : y < nre s) : vpair z w H s x y = vpair z w H s y x := by
  unfold vpair
  congr 1
  refine List.map_congr_left fun b hb => ?_
  unfold bval
  rw [sum_comm]
  refine sum_congr rfl fun u hu => sum_congr rfl fun t ht => ?_
  rw [Gz_symm b (hs.col b hb x hx t (mem_range.mp ht)) (hs.col b hb y hy u (mem_range.mp hu)), Sf_comm]

theorem RC_sec (hA : autOK = true) (hs : SecGood H s) :
    RC nC (bc z w T) (secP T H s) (secT T s) (secN H s) (vsec z w H s) := by
  have h1 : ∀ y < nre s, ∀ x < y + 1, RC nC (bc z w T) (sel (phiOK T H s x y) (term T H s x y) (BIG nC)) (nim T s y * Th)
      (2 * phiN H s x y) ((if x = y then (1 : ℝ) else 2) * vpair z w H s x y) := by
    intro y hy x hx
    cases h : phiOK T H s x y
    · rw [sel_false]; exact RC_big _ _ _
    · rw [sel_true]; exact RC_term z w T H s hA hs (by omega) hy h
  have h2 := RC_sumR (nre s) fun y hy => RC_sumR (y + 1) (h1 y hy)
  unfold secP secT secN
  simp only [sumR_eq]
  refine RC_mono h2 (le_of_eq ?_) le_rfl ?_
  · refine sum_congr rfl fun y _ => ?_
    rw [sum_const, card_range, smul_eq_mul]; rfl
  · rw [vsec]
    exact tri_sum _ _ fun x hx y hy => vpair_symm z w H s hs hx hy

theorem vsec_nonneg (hs : SecGood H s) : 0 ≤ vsec z w H s := by
  have e : vsec z w H s = (s.blks.map fun b => ∑ x ∈ range (nre s), ∑ y ∈ range (nre s), bval z w H s b x y).sum := by
    calc vsec z w H s = ∑ x ∈ range (nre s), (s.blks.map fun b => ∑ y ∈ range (nre s), bval z w H s b x y).sum :=
          sum_congr rfl fun x _ => sum_list_swap (range (nre s)) s.blks fun y b => bval z w H s b x y
      _ = _ := sum_list_swap (range (nre s)) s.blks fun x b => ∑ y ∈ range (nre s), bval z w H s b x y
  rw [e]
  refine List.sum_nonneg fun a ha => ?_
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
  have h1 := blk_nonneg b z w (hs.psd b hb) ((range (nre s)).sigma fun x => range (b.cnt x)) (fun p => p.1) (fun p => p.2)
    (by
      intro p hp
      rw [mem_sigma, mem_range, mem_range] at hp
      exact hs.col b hb p.1 hp.1 p.2 hp.2)
    (H b.ch) fun p => ga s p.1 (b.gq p.1 p.2)
  refine h1.trans (le_of_eq ?_)
  rw [sum_sigma]
  refine sum_congr rfl fun x _ => ?_
  unfold bval
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun t _ => ?_
  rw [sum_sigma]

end
end IcoSOS

namespace IcoSOS
open Finset

/-! ## 14. Soundness of the complete test -/

theorem nthL_mem {α : Type} (d : α) (l : List α) : ∀ n < lenL l, nthL d l n ∈ l := by
  induction l with
  | nil => intro n h; exact absurd h (Nat.not_lt_zero n)
  | cons a l ih =>
    intro n h
    cases n with
    | zero => exact List.mem_cons_self
    | succ n => exact List.mem_cons_of_mem _ (ih n (Nat.lt_of_succ_lt_succ h))

theorem sumL_const {α : Type} (l : List α) (c : ℕ) : sumL l (fun _ => c) = lenL l * c := by
  rw [← sumL_one, ← sumL_mul_right]; simp only [one_mul]

theorem sumL_le {α : Type} {l : List α} {a : α} (f : α → ℕ) (h : a ∈ l) : f a ≤ sumL l f := by
  rw [sumL_eq]
  exact List.single_le_sum (by simp) _ (List.mem_map_of_mem h)

theorem half_le : half 128 ≤ Th := by decide +kernel

theorem err2_spec {d a b : ℕ} (h : err2 d a b < BIG nC) {c : R5} (hd : (d : ZMod Th) = piR c) (hc : 4 * nm c < rho) :
    |toR c| * kP ≤ err2 d a b := by
  unfold err2 at h ⊢
  cases h1 : sel (Nat.beq (res (half 128) (half 128) a b) d) (blt (Nat.mul 4 (Nat.add (absd a (half 128)) (Nat.mul 3 (absd b (half 128))))) rho) false
  · rw [h1, sel_false] at h; exact absurd h (lt_irrefl _)
  · obtain ⟨h2, h3⟩ := sel_and.mp h1
    rw [sel_true]
    have h4 : c = ⟨(a : ℤ) - half 128, (b : ℤ) - half 128⟩ := by
      refine piR_inj' ?_ hc ?_
      · rw [← res_cast _ _ _ _ half_le half_le, Nat.eq_of_beq_eq_true h2, hd]
      · rw [nm, absd_natAbs, absd_natAbs]; exact blt_iff.mp h3
    have h5 : ((Nat.add (absd (Nat.add (Nat.mul a kP) (Nat.mul b sP)) (Nat.add (Nat.mul (half 128) kP) (Nat.mul (half 128) sP))) (absd b (half 128)) : ℕ) : ℝ) =
        |((a : ℝ) - half 128) * kP + ((b : ℝ) - half 128) * sP| + |(b : ℝ) - half 128| := by
      change ((absd (a * kP + b * sP) (half 128 * kP + half 128 * sP) + absd b (half 128) : ℕ) : ℝ) = _
      have e0 : ((a * kP + b * sP : ℕ) : ℝ) - ((half 128 * kP + half 128 * sP : ℕ) : ℝ) =
          ((a : ℝ) - half 128) * kP + ((b : ℝ) - half 128) * sP := by push_cast; ring
      rw [Nat.cast_add, absd_real, absd_real, e0]
    have hk : |(kP : ℝ)| = kP := abs_of_nonneg (Nat.cast_nonneg _)
    rw [h5, ← hk, ← abs_mul, hk, toR_apply, h4]
    push_cast
    have e : ((a : ℝ) - half 128 + ((b : ℝ) - half 128) * Real.sqrt 5) * kP =
        (((a : ℝ) - half 128) * kP + ((b : ℝ) - half 128) * sP) + ((b : ℝ) - half 128) * ((kP : ℝ) * Real.sqrt 5 - sP) := by ring
    rw [e]
    refine (abs_add_le _ _).trans (add_le_add_right ?_ _)
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) s5_bd

theorem err_spec {d : ℕ} (h : err d < BIG nC) {c : R5} (hd : (d : ZMod Th) = piR c) (hc : 4 * nm c < rho) : |toR c| * kP ≤ err d := by
  unfold err at h ⊢
  rw [force_eq, force_eq] at h ⊢
  cases h1 : blt (Nat.div (Nat.add d (half 128)) rho) (half 128)
  · rw [h1, sel_false] at h; rw [sel_false]; exact err2_spec h hd hc
  · rw [h1, sel_true] at h; rw [sel_true]; exact err2_spec h hd hc

theorem T8 : nC * (8 * Th) < 2 ^ kK := by decide +kernel
theorem T1 : 1 < 2 ^ kK := by decide +kernel
theorem r8 : 8 * 1 < rho := by decide +kernel

section
variable (C : Cert) (z : Fin 12 → ℝ) (w : Fin 12 → ℂ)

/-- the value of the complete class vector: sums of squares times multipliers, plus the negative target -/
noncomputable def Cert.val : ℝ :=
  (C.parts.map fun p => evP p.1 (∑ v, z v) * (p.2.map fun s => vsec z w C.H s).sum).sum +
    evP C.tc (∑ v, z v) * Aut.card + (C.tg.map fun t => toR (cz t.2) * A z w t.1).sum

theorem Cert.good (h : C.chk1 = true) : autOK = true ∧ (∀ p ∈ C.parts, ∀ s ∈ p.2, SecGood C.H s) ∧
    ∀ t ∈ C.tg, t.1.length ≤ 7 ∧ ∀ j ∈ t.1, j < 36 := by
  obtain ⟨h1, h2⟩ := sel_and.mp h
  obtain ⟨h2, h3⟩ := sel_and.mp h2
  obtain ⟨h3, h4⟩ := sel_and.mp h3
  have hH : ∀ c < lenL C.chs, chOK (C.H c) = true := fun c hc => (allL_iff _ _).mp h2 _ (nthL_mem [] C.chs c hc)
  refine ⟨h1, fun p hp s hs => sec_good ((allL_iff _ _).mp ((allL_iff _ _).mp h3 p hp) s hs) hH, fun t ht => ?_⟩
  obtain ⟨h5, h6⟩ := sel_and.mp ((allL_iff _ _).mp h4 t ht)
  exact ⟨by rw [← lenL_eq]; exact Nat.le_of_ble_eq_true h5, fun j hj => blt_iff.mp ((allL_iff _ _).mp h6 j hj)⟩

theorem Cert.RC_vP (h1 : C.chk1 = true) (h2 : C.chkT = true) :
    RC nC (bc z w C.tab) C.vP C.vT C.vN (C.val z w) := by
  obtain ⟨hA, hS, hG⟩ := C.good h1
  obtain ⟨k1, k2⟩ := sel_and.mp h2
  obtain ⟨k2, k3⟩ := sel_and.mp k2
  have hN : 64 * C.vN < rho := blt_iff.mp k3
  have eN : C.vN = sumL C.parts (fun p => apN (sumL p.2 fun s => secN C.H s) p.1) + apN 1 C.tc + sumL C.tg (fun t => nmz t.2) := rfl
  have r1 : RC nC (bc z w C.tab) (sumL C.parts C.partP) (sumL C.parts fun _ => 13 * nC * Th)
      (sumL C.parts fun p => apN (sumL p.2 fun s => secN C.H s) p.1)
      (C.parts.map fun p => evP p.1 (∑ v, z v) * (p.2.map fun s => vsec z w C.H s).sum).sum := by
    refine RC_sumL C.parts fun p hp => ?_
    obtain ⟨m1, m2⟩ := sel_and.mp ((allL_iff _ _).mp k2 p hp)
    have m3 := sumL_le (fun p : List (ℤ × ℤ) × List Sec => apN (sumL p.2 fun s => secN C.H s) p.1) hp
    exact RC_ap z w C.tab hA (RC_sumL p.2 fun s hs => RC_sec z w C.tab C.H s hA (hS p hp s hs)) (blt_iff.mp m1) (blt_iff.mp m2) p.1
      (lt_of_le_of_lt (Nat.mul_le_mul_left 8 m3) (by omega))
  have r2 : RC nC (bc z w C.tab) (ap C.tab (putL C.tab 1 []) C.tc) (13 * nC * Th) (apN 1 C.tc)
      (evP C.tc (∑ v, z v) * Aut.card) := by
    have r := RC_putL z w C.tab hA (l := []) (d := 1) (Tb := 1) (γ := 1) (fun j hj => absurd hj List.not_mem_nil) (Nat.zero_le _) (by simp) le_rfl
    rw [nm_one, map_one, one_mul, A_nil] at r
    exact RC_ap z w C.tab hA r T1 r8 C.tc (by omega)
  have r3 : RC nC (bc z w C.tab) (sumL C.tg fun t => putL C.tab (rz t.2) t.1) (sumL C.tg fun _ => Th) (sumL C.tg fun t => nmz t.2)
      (C.tg.map fun t => toR (cz t.2) * A z w t.1).sum :=
    RC_sumL C.tg fun t ht => RC_putL z w C.tab hA (hG t ht).2 (hG t ht).1 (rz_cast t.2) (rz_lt t.2).le
  refine RC_mono (RC_add (RC_add r1 r2) r3) (le_of_eq ?_) le_rfl rfl
  rw [sumL_const, sumL_const]
  change _ = ((lenL C.parts + 1) * (13 * nC) + lenL C.tg) * Th
  ring

theorem Cert.val_abs (h1 : C.chk1 = true) (h2 : C.chkT = true) {eps : ℕ} (h3 : C.chk2 eps = true)
    (hu : ∀ v, z v ^ 2 + Complex.normSq (w v) = 1) : |C.val z w| * kP ≤ Aut.card * eps := by
  obtain ⟨hA, -, -⟩ := C.good h1
  obtain ⟨k1, k2⟩ := sel_and.mp h2
  obtain ⟨-, k3⟩ := sel_and.mp k2
  have hN : 64 * C.vN < rho := blt_iff.mp k3
  obtain ⟨m1, m2⟩ := sel_and.mp h3
  have m1 := Nat.le_of_ble_eq_true m1
  have m2 := blt_iff.mp m2
  have r := RC_nfV z w C.tab hA hu (C.RC_vP z w h1 h2) (blt_iff.mp k1) (by omega)
  unfold Cert.resid at m1
  rw [force_eq] at m1
  generalize nfV C.tab C.vP = P at r m1
  cases hb : blt P (BIG nC)
  · rw [hb, sel_false] at m1; omega
  · have hP := blt_iff.mp hb
    rw [hb, sel_true, sumD_eq _ _ _ _ (by rw [← nC_eq]; exact hP), ← nC_eq] at m1
    simp only [force_eq] at m1
    obtain ⟨c, d, e1, e2, e3, e4, e5⟩ := r hP
    have H : ∀ i ∈ range nC, |toR (c i)| * kP ≤ ((sel (Nat.beq (Nat.mod (dig kK P i) Th) 0) 0 (err (Nat.mod (dig kK P i) Th)) : ℕ) : ℝ) := by
      intro i hi
      have hi' := mem_range.mp hi
      have f1 : ((Nat.mod (dig kK P i) Th : ℕ) : ZMod Th) = piR (c i) := by rw [modTh, digit_of e1 e2 T8 hi', e3]
      have f2 : nm (c i) ≤ 8 * C.vN := (single_le_sum (f := fun i => nm (c i)) (fun _ _ => Nat.zero_le _) hi).trans e5
      have f3 := single_le_sum (f := fun i => sel (Nat.beq (Nat.mod (dig kK P i) Th) 0) 0 (err (Nat.mod (dig kK P i) Th)))
        (fun _ _ => Nat.zero_le _) hi
      cases hz : Nat.beq (Nat.mod (dig kK P i) Th) 0
      · rw [hz, sel_false] at f3
        rw [sel_false]
        exact err_spec (by omega) f1 (by omega)
      · have f4 : Nat.mod (dig kK P i) Th = 0 := Nat.eq_of_beq_eq_true hz
        rw [f4, Nat.cast_zero] at f1
        have f5 : c i = 0 := piR_inj f1.symm (by omega)
        rw [sel_true, f5, map_zero, abs_zero, zero_mul, Nat.cast_zero]
    have hk : (0 : ℝ) ≤ kP := Nat.cast_nonneg _
    have hcard : (0 : ℝ) ≤ Aut.card := Nat.cast_nonneg _
    rw [← e4]
    calc |∑ i ∈ range nC, toR (c i) * bc z w C.tab i| * kP
        ≤ (∑ i ∈ range nC, |toR (c i)| * Aut.card) * kP := by
          refine mul_le_mul_of_nonneg_right ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)) hk
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (A_abs z w hu _) (abs_nonneg _)
      _ = Aut.card * ∑ i ∈ range nC, |toR (c i)| * kP := by
          rw [sum_mul, mul_sum]; exact sum_congr rfl fun i _ => by ring
      _ ≤ Aut.card * ((∑ i ∈ range nC, sel (Nat.beq (Nat.mod (dig kK P i) Th) 0) 0 (err (Nat.mod (dig kK P i) Th)) : ℕ) : ℝ) := by
          rw [Nat.cast_sum]; exact mul_le_mul_of_nonneg_left (sum_le_sum H) hcard
      _ ≤ Aut.card * eps := mul_le_mul_of_nonneg_left (by exact_mod_cast m1) hcard

/-- SOUNDNESS. If the three tests succeed, then for every unit configuration for which the multiplier polynomials are nonnegative, the negative target
`tc(M) * |Aut| + sum of c * A(m)` is at most `|Aut| * eps / kP`; for an exact certificate `eps = 0`. -/
theorem Cert.sound (h1 : C.chk1 = true) (h2 : C.chkT = true) {eps : ℕ} (h3 : C.chk2 eps = true)
    (hu : ∀ v, z v ^ 2 + Complex.normSq (w v) = 1) (hM : ∀ p ∈ C.parts, 0 ≤ evP p.1 (∑ v, z v)) :
    (evP C.tc (∑ v, z v) * Aut.card + (C.tg.map fun t => toR (cz t.2) * A z w t.1).sum) * kP ≤ Aut.card * eps := by
  have h4 := C.val_abs z w h1 h2 h3 hu
  obtain ⟨-, hS, -⟩ := C.good h1
  have h5 : 0 ≤ (C.parts.map fun p => evP p.1 (∑ v, z v) * (p.2.map fun s => vsec z w C.H s).sum).sum := by
    refine List.sum_nonneg fun a ha => ?_
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ha
    refine mul_nonneg (hM p hp) (List.sum_nonneg fun a ha => ?_)
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ha
    exact vsec_nonneg z w C.H s (hS p hp s hs)
  have hk : (0 : ℝ) ≤ kP := Nat.cast_nonneg _
  refine le_trans (mul_le_mul_of_nonneg_right ?_ hk) h4
  refine le_trans ?_ (le_abs_self _)
  unfold Cert.val
  linarith

end
end IcoSOS

namespace IcoSOS
open Finset

/-! ## 15. The zero field energy as target -/

/-- the ordered pairs of neighbours -/
def prs : List (ℕ × ℕ) := [(0, 2), (0, 4), (0, 6), (0, 8), (0, 10), (1, 3), (1, 4), (1, 6), (1, 9), (1, 11), (2, 0), (2, 5), (2, 7), (2, 8), (2, 10), (3, 1), (3, 5), (3, 7), (3, 9), (3, 11), (4, 0), (4, 1), (4, 6), (4, 8), (4, 9), (5, 2), (5, 3), (5, 7), (5, 8), (5, 9), (6, 0), (6, 1), (6, 4), (6, 10), (6, 11), (7, 2), (7, 3), (7, 5), (7, 10), (7, 11), (8, 0), (8, 2), (8, 4), (8, 5), (8, 9), (9, 1), (9, 3), (9, 4), (9, 5), (9, 8), (10, 0), (10, 2), (10, 6), (10, 7), (10, 11), (11, 1), (11, 3), (11, 6), (11, 7), (11, 10)]

/-- the target `c` times twice the zero field energy -/
def tgH (c : ℤ) : List (List ℕ × ℤ × ℤ) :=
  (prs.map fun p => ([Nat.mul 3 p.1, Nat.mul 3 p.2], c, 0)) ++ prs.map fun p => ([Nat.succ (Nat.mul 3 p.1), Nat.add (Nat.mul 3 p.2) 2], c, 0)

theorem prs_eq : prs = (List.range 12).flatMap fun i => ((List.range 12).filter fun j => Nat.beq (adjb i j) 1).map fun j => (i, j) := by
  decide +kernel

theorem range_sum (f : ℕ → ℝ) (n : ℕ) : ((List.range n).map f).sum = ∑ i : Fin n, f i := by
  rw [← Finset.sum_range]
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp

theorem filter_sum (f : ℕ → ℝ) (q : ℕ → Bool) (l : List ℕ) : ((l.filter q).map f).sum = (l.map fun j => if q j = true then f j else 0).sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    by_cases h : q a = true
    · rw [List.filter_cons_of_pos h, List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, ih, if_pos h]
    · rw [List.filter_cons_of_neg h, List.map_cons, List.sum_cons, ih, if_neg h, zero_add]

theorem prs_sum (f : ℕ → ℕ → ℝ) :
    (prs.map fun p => f p.1 p.2).sum = ∑ i : Fin 12, ∑ j : Fin 12, if Nat.beq (adjb i j) 1 = true then f i j else 0 := by
  rw [prs_eq, List.map_flatMap, List.flatMap_def, List.sum_flatten, List.map_map]
  refine Eq.trans ?_ (range_sum (fun i => ∑ j : Fin 12, if Nat.beq (adjb i j) 1 = true then f i j else 0) 12)
  congr 1
  refine List.map_congr_left fun i _ => ?_
  rw [Function.comp_apply, List.map_map]
  exact (filter_sum (f i) _ _).trans (range_sum _ 12)

section
variable (z : Fin 12 → ℝ) (w : Fin 12 → ℂ)

/-- the scalar product of two spins -/
noncomputable def dotV (i j : Fin 12) : ℝ := z i * z j + (w i * starRingEnd ℂ (w j)).re

theorem A_pair (i j : Fin 12) :
    A z w [Nat.mul 3 i, Nat.mul 3 j] + A z w [Nat.succ (Nat.mul 3 i), Nat.add (Nat.mul 3 j) 2] = ∑ g ∈ Aut, dotV z w (g i) (g j) := by
  unfold A
  rw [← sum_add_distrib]
  refine sum_congr rfl fun g _ => ?_
  have e0 : ∀ v : Fin 12, vl (z ∘ g) (w ∘ g) (Nat.mul 3 v) = (z (g v) : ℂ) := by
    intro v
    have h : vx (3 * v.val + 0) = v := vx_of v 0 (by norm_num)
    have h0 : (3 * v.val) % 3 = 0 := by omega
    change (if (3 * v.val) % 3 = 0 then (((z ∘ g) (vx (3 * v.val)) : ℝ) : ℂ) else _) = _
    rw [if_pos h0]
    rw [Nat.add_zero] at h
    rw [h]; rfl
  have e1 : vl (z ∘ g) (w ∘ g) (Nat.succ (Nat.mul 3 i)) = w (g i) := by
    have h : vx (3 * i.val + 1) = i := vx_of i 1 (by norm_num)
    have h0 : ¬ (3 * i.val + 1) % 3 = 0 := by omega
    have h1 : (3 * i.val + 1) % 3 = 1 := by omega
    change (if (3 * i.val + 1) % 3 = 0 then _ else if (3 * i.val + 1) % 3 = 1 then (w ∘ g) (vx (3 * i.val + 1)) else _) = _
    rw [if_neg h0, if_pos h1, h]; rfl
  have e2 : vl (z ∘ g) (w ∘ g) (Nat.add (Nat.mul 3 j) 2) = starRingEnd ℂ (w (g j)) := by
    have h : vx (3 * j.val + 2) = j := vx_of j 2 (by norm_num)
    have h0 : ¬ (3 * j.val + 2) % 3 = 0 := by omega
    have h1 : ¬ (3 * j.val + 2) % 3 = 1 := by omega
    change (if (3 * j.val + 2) % 3 = 0 then _ else if (3 * j.val + 2) % 3 = 1 then _ else starRingEnd ℂ ((w ∘ g) (vx (3 * j.val + 2)))) = _
    rw [if_neg h0, if_neg h1, h]; rfl
  rw [ev_cons, ev_cons, ev_nil, ev_cons, ev_cons, ev_nil, e0, e0, e1, e2, mul_one, mul_one, dotV, ← Complex.ofReal_mul, Complex.ofReal_re]

theorem dot_avg : ∑ i : Fin 12, ∑ j : Fin 12, (if Nat.beq (adjb i j) 1 = true then ∑ g ∈ Aut, dotV z w (g i) (g j) else 0) =
    Aut.card * ∑ i : Fin 12, ∑ j : Fin 12, if Nat.beq (adjb i j) 1 = true then dotV z w i j else 0 := by
  have h : ∀ g ∈ Aut, ∑ i : Fin 12, ∑ j : Fin 12, (if Nat.beq (adjb i j) 1 = true then dotV z w (g i) (g j) else 0) =
      ∑ i : Fin 12, ∑ j : Fin 12, if Nat.beq (adjb i j) 1 = true then dotV z w i j else 0 := by
    intro g hg
    have G := mem_Aut.mp hg
    rw [← Equiv.sum_comp g fun i => ∑ j : Fin 12, if Nat.beq (adjb i j) 1 = true then dotV z w i j else 0]
    refine sum_congr rfl fun i _ => ?_
    rw [← Equiv.sum_comp g fun j => if Nat.beq (adjb (g i) j) 1 = true then dotV z w (g i) j else 0]
    exact sum_congr rfl fun j _ => by rw [G i j]
  rw [← nsmul_eq_mul, ← sum_const, ← sum_congr rfl h]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  by_cases hq : Nat.beq (adjb i j) 1 = true
  · simp only [if_pos hq]
  · simp only [if_neg hq, sum_const_zero]

theorem tgH_sum (c : ℤ) : ((tgH c).map fun t => toR (cz t.2) * A z w t.1).sum =
    c * (Aut.card * ∑ i : Fin 12, ∑ j : Fin 12, if Nat.beq (adjb i j) 1 = true then dotV z w i j else 0) := by
  have hc : toR (cz (c, 0)) = c := by rw [toR_apply]; simp [cz]
  have h1 := prs_sum fun i j => A z w [Nat.mul 3 i, Nat.mul 3 j]
  have h2 := prs_sum fun i j => A z w [Nat.succ (Nat.mul 3 i), Nat.add (Nat.mul 3 j) 2]
  rw [← dot_avg, tgH, List.map_append, List.sum_append, List.map_map, List.map_map]
  calc _ = c * (prs.map fun p => A z w [Nat.mul 3 p.1, Nat.mul 3 p.2]).sum +
        c * (prs.map fun p => A z w [Nat.succ (Nat.mul 3 p.1), Nat.add (Nat.mul 3 p.2) 2]).sum := by
        rw [← List.sum_map_mul_left, ← List.sum_map_mul_left, ← hc]; rfl
    _ = _ := by
        rw [h1, h2, ← mul_add, ← sum_add_distrib]
        congr 1
        refine sum_congr rfl fun i _ => ?_
        rw [← sum_add_distrib]
        refine sum_congr rfl fun j _ => ?_
        by_cases hq : Nat.beq (adjb i j) 1 = true
        · rw [if_pos hq, if_pos hq, if_pos hq, A_pair]
        · rw [if_neg hq, if_neg hq, if_neg hq, add_zero]

end

open OMA.S_heisenberg_icosahedron_single_metamagnetic_transition in
theorem edge_adjb : ∀ i j : Fin 12, IsEdge i j ↔ Nat.beq (adjb i j) 1 = true := by
  intro i j
  rw [IcoGraph.edge_iff]
  revert i j
  decide +kernel

/-- the component of a spin along the field -/
noncomputable def zS (s : Fin 12 → EuclideanSpace ℝ (Fin 3)) (v : Fin 12) : ℝ := s v 2
/-- the planar component of a spin as a complex number -/
noncomputable def wS (s : Fin 12 → EuclideanSpace ℝ (Fin 3)) (v : Fin 12) : ℂ := ⟨s v 0, s v 1⟩

theorem dotV_inner (s : Fin 12 → EuclideanSpace ℝ (Fin 3)) (i j : Fin 12) : dotV (zS s) (wS s) i j = inner ℝ (s i) (s j) := by
  rw [IcoGraph.inner_coord, Fin.sum_univ_three, dotV, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  change s i 2 * s j 2 + (s i 0 * s j 0 - s i 1 * -(s j 1)) = _
  ring

theorem unit_S (s : Fin 12 → EuclideanSpace ℝ (Fin 3)) (hs : ∀ v, ‖s v‖ = 1) (v : Fin 12) :
    zS s v ^ 2 + Complex.normSq (wS s v) = 1 := by
  have h1 : inner ℝ (s v) (s v) = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, hs v]; norm_num
  rw [IcoGraph.inner_coord, Fin.sum_univ_three] at h1
  rw [Complex.normSq_apply]
  change s v 2 ^ 2 + (s v 0 * s v 0 + s v 1 * s v 1) = 1
  linarith

open OMA.S_heisenberg_icosahedron_single_metamagnetic_transition in
theorem mag_S (s : Fin 12 → EuclideanSpace ℝ (Fin 3)) : ∑ v, inner ℝ (s v) ez = ∑ v, zS s v := by
  refine sum_congr rfl fun v _ => ?_
  unfold ez
  simp [EuclideanSpace.inner_single_right, zS]

open OMA.S_heisenberg_icosahedron_single_metamagnetic_transition in
theorem energy_S (s : Fin 12 → EuclideanSpace ℝ (Fin 3)) :
    ∑ i : Fin 12, ∑ j : Fin 12, (if Nat.beq (adjb i j) 1 = true then dotV (zS s) (wS s) i j else 0) = 2 * energy 0 s := by
  rw [IcoGraph.energy_split, zero_mul, sub_zero, IcoGraph.exch_double]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [IcoGraph.A_edge, dotV_inner]
  by_cases hq : IsEdge i j
  · rw [if_pos hq, if_pos ((edge_adjb i j).mp hq), one_mul]
  · rw [if_neg hq, if_neg fun h => hq ((edge_adjb i j).mpr h), zero_mul]

open OMA.S_heisenberg_icosahedron_single_metamagnetic_transition in
/-- Lower bound for the zero field energy from a certificate with target `tc(M) - 2 c energy`, for all magnetisations at which the multiplier
polynomials are nonnegative. An exact certificate has `eps = 0`. -/
theorem Cert.energy_ge (C : Cert) (h1 : C.chk1 = true) (h2 : C.chkT = true) {eps : ℕ} (h3 : C.chk2 eps = true) {c : ℤ} (htg : C.tg = tgH (-c))
    (s : Fin 12 → EuclideanSpace ℝ (Fin 3)) (hs : ∀ v, ‖s v‖ = 1) (hM : ∀ p ∈ C.parts, 0 ≤ evP p.1 (∑ v, inner ℝ (s v) ez)) :
    (evP C.tc (∑ v, inner ℝ (s v) ez) - 2 * c * energy 0 s) * kP ≤ eps := by
  rw [mag_S] at hM ⊢
  have h := C.sound (zS s) (wS s) h1 h2 h3 (unit_S s hs) hM
  rw [htg, tgH_sum, energy_S] at h
  have hA := card_Aut_pos
  push_cast at h
  have h4 : Aut.card * ((evP C.tc (∑ v, zS s v) - 2 * c * energy 0 s) * kP) ≤ Aut.card * (eps : ℝ) := by
    refine le_trans (le_of_eq ?_) h
    ring
  exact le_of_mul_le_mul_left h4 hA

/-- the polynomial `20 k (-5 sqrt5 + (M-2) + (4+sqrt5)(M-2)^2/20)` -/
def tcHigh (k : ℤ) : List (ℤ × ℤ) := [(-24 * k, -96 * k), (4 * k, -4 * k), (4 * k, k)]

theorem evP_high (k : ℤ) (M : ℝ) :
    evP (tcHigh k) M = 20 * k * (-5 * Real.sqrt 5 + (M - 2) + (4 + Real.sqrt 5) * (M - 2) ^ 2 / 20) := by
  simp only [tcHigh, evP, toR_apply, cz]
  push_cast
  ring

open OMA.S_heisenberg_icosahedron_single_metamagnetic_transition in
/-- The key inequality of the high branch from an exact certificate with the multipliers `1` and `den * M - num`, where `num / den = 5.05`. -/
theorem key_of_cert (C : Cert) (h1 : C.chk1 = true) (h2 : C.chkT = true) (h3 : C.chk2 0 = true) (k : ℤ) (hk : 0 < k)
    (htg : C.tg = tgH (-(10 * k))) (htc : C.tc = tcHigh k) (hp : ∀ p ∈ C.parts, p.1 = [(1, 0)] ∨ p.1 = [(-101, 0), (20, 0)])
    (s : Fin 12 → EuclideanSpace ℝ (Fin 3)) (hs : ∀ v, ‖s v‖ = 1) (hM : 5.05 ≤ ∑ v, inner ℝ (s v) ez) :
    -5 * Real.sqrt 5 + ((∑ v, inner ℝ (s v) ez) - 2) + (4 + Real.sqrt 5) * ((∑ v, inner ℝ (s v) ez) - 2) ^ 2 / 20 ≤ energy 0 s := by
  have h := C.energy_ge h1 h2 h3 htg s hs (by
    intro p hp'
    rcases hp p hp' with h | h
    · rw [h]; simp [evP, toR_apply, cz]
    · rw [h]
      simp only [evP, toR_apply, cz]
      norm_num at hM ⊢
      linarith)
  rw [htc, evP_high] at h
  have hP : (0 : ℝ) < kP := by exact_mod_cast (show 0 < kP by decide +kernel)
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have h5 := nonpos_of_mul_nonpos_left (h.trans (le_of_eq Nat.cast_zero)) hP
  push_cast at h5
  have h6 : (20 * (k : ℝ)) * (-5 * Real.sqrt 5 + ((∑ v, inner ℝ (s v) ez) - 2) + (4 + Real.sqrt 5) * ((∑ v, inner ℝ (s v) ez) - 2) ^ 2 / 20) ≤
      (20 * (k : ℝ)) * energy 0 s := by linarith
  exact le_of_mul_le_mul_left h6 (by positivity)

end IcoSOS

namespace IcoSOS
noncomputable section
/-- block from packed data; nothing has to be proved about the decoding -/
def mkBlk (m ch : ℕ) (wa wb Qa Qb wl Ld wB Bo Bd Gq : ℕ) (cum : List ℕ) : Blk where
  m := m
  ch := ch
  wa := wa
  wb := wb
  Qa := Qa
  Qb := Qb
  wl := wl
  Ld := Ld
  ob := half wB
  cnt := fun x => Nat.sub (nthL 0 cum (Nat.succ x)) (nthL 0 cum x)
  gq := fun x t => dig 8 Gq (Nat.add (nthL 0 cum x) t)
  col := fun x t => Nat.rec (fun _ => []) (fun _ ih c => (Nat.mod (Nat.shiftRight Bd (Nat.mul (Nat.add 8 (Nat.mul 2 wB)) c)) 256,
      Nat.mod (Nat.shiftRight Bd (Nat.add 8 (Nat.mul (Nat.add 8 (Nat.mul 2 wB)) c))) (Nat.pow 2 wB),
      Nat.mod (Nat.shiftRight Bd (Nat.add (Nat.add 8 wB) (Nat.mul (Nat.add 8 (Nat.mul 2 wB)) c))) (Nat.pow 2 wB)) :: ih (Nat.succ c))
    (Nat.sub (dig 12 Bo (Nat.succ (Nat.add (nthL 0 cum x) t))) (dig 12 Bo (Nat.add (nthL 0 cum x) t))) (dig 12 Bo (Nat.add (nthL 0 cum x) t))
end
end IcoSOS


/-! ## Data of the certificate `HC` -/

namespace IcoSOS
noncomputable section
def HCTab : Tab where
  DISP := 0xccbd2f85152b26281a4dba0bbbfcf19bd62e9fff68fb91e3a46a46dcac08b621a8bb950bcb9141b87d3da803a561f00006162ebc8462c4393080381cc28fce66ac666a3a6d416bf39c288f032c001269517b29a44b7331c21c6949ce69bdd386a51fdc7fb7458ce5c41be15d414a0fa8df7015531aee3307f831fdd96fad626fc18d94d5ee1590aefc8ec85e3986ca3b3e1cd6b670b15cfd591e9c461e8e62215c82c350457014b87a137c5e000e5310ca079ee61c0d8ff0c14c09f0db1acdff4d7ee4e71563ca3b9714f923b9e951108a8f6833f6cef0000004d8b9545188eb4fc95a6e5b9568cb0c3b5c98fbb279fac312c92d90ce7ba6ddb54b984bb471d8004cc87c00000248dd0566767e1c5d72083c4ba6bfee8ec1c730c9de58bc900a838fe21c6173afdac043dea95c6a7aeb099abffaad1f3ad4f93f0d0820093ebd51384f067f9f0c7b742f000b1946c57317db765a6b23307bfbf6fed7b75da9fce5b99a4981bc4efcae596ca498fa668d8697b5f8675345e003fd055efd7fbccb3dbe0f17fe6f74164953c99f3bd2180dca10014bcebbc8a48003b548a7099ae21a9dfe7e3fa4adecbdd6313d614ff83761f6c728fb58cab113b3dbdb5859c2b83abed330fcaa5d2dc242ceb3d66562b94cfb4c516075ade000dac349708838c64f15c3ba3b58337fc6d3b4b2468ea00616117882099fc71fdcfa445778057694829b03da5243647fe37139b4a357d3a83837ae00ce5cfeb2b7eeb1675b426129f7e8ce96adb4354a6fc58e690a002ab2a958d385086843649e0e42bfadafb878c5612c5fa520e5a4ecbdec8a5101e1606800c8dddf068d647b2c8c0222f2fe5eaa3de33ee9caa681a1f646c6330693ef4e8418a61fd020deeb9b51e0e94c381a6fa42ed72ef9ae209dbf5555bce7795109ffe58938c000255ae0e23b9812c1a846935aab1ad7fbefa8c4d74ab1d66e4d5ada88a0d47592a904430533701f3610
  REP := 0xffffffffffffffffffffffffffffffffffd1141040fdd30504103ffce2ca1c0ffffffffffffffffffffffffffffffffffe3403000fffffffffffffdc38b100fff68a14103fffffffffffdf38e0c103fffffffffffffffffffffffe03cd0c0ffffffffffff2c50c1040fffffffffffffcf38d0c0ffffffffffffffffffffffffffffffffffdd102040fdd24504103ffda645100ffffffffffffffffffffffffffffffffffdd687100fdb0c300003fffffffffffda50e1c407ffffffffffffffffffffff81c383040fff38d20403ffd1100000fe38d964303f8d9243000fffffffffffffffffffffffffffffffffffffffffffffffffffffffcb103000fe364b1c507ffffffffffffffffffffffffffffffffff44b10103f8da2c4041fff74d18303fffffffffffffffffffffffffffffffffffffffffffffffffffffff2ca20403ffffffffffffffffffffffffffffffffd330814103ffffffffffffffffffffff2cb204041fff2c804103fffffffffffde74c0c103ffdb0c2040ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff75110403fffffffffffffffffffffffffffffffffffcb1c003ffffffffffffffffffffff84c2c3040ffffffffffffffffffffffffffffffffffffffffffffffffffffff50d182040fdb38d0c003fffffffffffff20510403ffffffffffffffffffffffffffffffffcc3030c003fffffffffffff8ce34403fffffffffffdc68e1c303ffe36c70c0ffffffffffffffffffffffdb14304003fffffffffffff68510403ffffffffffffffffffffffffffffffffff8192c403ffffffffffffffffffffff308103000fffffffffffffffffffffffffffffffff8ce284000fffffffffffffffffffffffffffffffffffffffffffff5ce10403fffffffffffffffffffffffce1c2040fdd24714103ffdd64c0c0ffffffffffffffffffffffffffffffffffcf0c2040ffffffffffffffffffffffdc51430403f89a248100ffffffffffffffffffffffdc6850c103fffffffffffce38d34303fffffffffffffffffffffffd84500c0fffffffffffffffffffffffffffffffff75938d0c0fda4cc20403f759145041ffffffffffffffffffffffff38714103fffffffffffff81630303fffffffffffce3070c003fffffffffffff4500c003ffffffffffffffffffffffffffffffffd848c18003ffdd38a100ffffff2ca03ffff207000fe150c0c103fffffffffffd83840c003ffca208100fda64c18003ffda1c5100ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff74a14103fffffffffffd43060c103ffcb2071c0fffffffffffffcc2c4000fce38504107f514343040ffffffffffff2c91c5040ffffffffffffffffffffffff30614103fffffffffffc808104003fffffffffffc91c514103ffdb303000ffffffffffff74b141041fffffffffffffe3384100fd450d14107f50e0c1040fda4cc14103ffffffffffffffffffffff48c180000fff75c0c003f81a181040fda20704003f7440c0000fffffffffffffffffffffffffffffffff81b3070c0ffffffffffff68e184100ffffffffffff69a646040fff24000003fffffff2c1fe038708107f794304000fffffffffffffda3c70c0ffffffffffff747143040fdd68910103ffffffffffffffff24003ffcf143040fff38718003fffffffffffffffffffffffffffffffffffc81c303fffffffffffffffffffffffd1283000fffffffffffffdd50d100fff69020403ffd12c7100fc208104003f81d346100fd438d0c103ffffffffffffffffffffffffffffffffff2ca18303ffdb4470c0ffffffffffffffffffffffffffffffffffc81c2040ffffffffffffffffffffffda38c10103f69a4cd0c0fff2060c103f8cc103000fe334914103fffffffffffda6481c207ffffffffffffffffffffffffffffffffffffffffffffcb040000ffffffffffffffffffffffff79140303ffe07cc0c0fda38804107fffffffffffda50e10107fffffffffffce2cb10107fffffffffffe269434303ffffffffffffffffffffffffffffffffdd64920403f7dd308100ffffffffffffffffffffffce14304103f7dd386100ffffffffffff7590c3000fc91850c103ffcf243000fffffffffffffffffffffffffcb0c103fffffffffffce28914103ffd44cc0c0fff81a28403ffda38a100fffffffffffffffffffffffffffffffffffffffffffff20504103f6c6143040ffffffffffff38d0c3000fda68910403f50d141000fc514304103f81d304040ffffffffffffffffffffffff7500c003fffffffffffff45014403f78e103000ffffffffffff2c6103000ffffd920507ffffffffffffffffffffff689103000fff38a20703fffffffffffff2cb04103f75d64d0c0fda6871c003f74c204040fff64e2c403f48c0c3000fff38d20703f60c143040fffffffffffffdd2c7100fff74b10103fffffffffffe03871c003ffd1102040fc608100003fffffffffffd950e1c003fffffffffffd830600003f714384000fff8dc14403f80e384041fcd2cb0c103fffffffffffff64e20403ffda288100ffffe030403ffcc2c70c0fdd3460c003f687000000fff18510003f7592c6100ffffda64303f346145040ffffff08103ffffffffffffffffffffffffffffffffff7481c403ffd23060c0fce38410003f68e244100ffffd10c103fffffffffffdf50c14103ffffffffffffffffffffffffffffffffdd3870c103ffffffffffffffffffffff74b0c1040ffffffffffffffffffffffff68b10403ffe03c3040fdd34c14103ffcf303000fffffffffffffd438a1c0ffffffffffffffffffffffdd3070c003ffff142041fdd74c10103ffd8186000fff6ce0c103f74c244000fe034c0c003ffd7345100fdd34504003ffda38d100fdd2c714107fffffffffffd438714107f699180000fffffffffffffd7447100fff44e1c403ffffffffffffffffffffff38b244040fdd2860c003ffe3405100fc914504103ffc5102040fffffffffffffda1c3000fff81f38403fffffffffffcb24304003f75a348101ffffff74403ffda444100fdd14504107f74e304040fffffffffffffcb280000fff75914403fffffffffffff68a14403f50d145041fff79118403fffffffffffd451330403ffe178c0c0fdd74404003ffffffffffffffffffffff74a205041fff4470c003fffffffffffff8d038403fffffffffffda24910003ffc60c3000fdd20410003ffff2ca000fcd2050c103fffffffffffda69330403ffe038a100fdd30714103fffffffffffcc2c40c003ffcc245040fcb2c714107fffffffffffff3081c303f386181000fdd64e0c103ffd4345040fffffffffffffff387081fff8d128403f308204100fff68510103ffdd2ca100fff68a20103ffda50d100fe364514107ffdd144040ffffffffffff694343040fffffffffffffe0645040fffffffffffffe3744040fff28820103f74b101000fff68b28703f81c386100fdb6050c103ffffffffffffffffffffff248103000fff30308103f4ce305040fdd64b0c103fffffffffffff8d110103fffffffffffff38d14403fffffffffffff18308103f80e1c1000fe33090c103ffff699180fe368a18403ffde5cd0c0fffffffffffffc9240000fff50e1c403ffce204040fdd60c0c103fffffffffffdd2c71c303f8e3343040fe081964603ffda6460c0fffffffffffffd73c3040fe350d24403ffda699100fdb3870c003ffcb2881c0fff74714103f48c182040fffffffff03f6d82460c0fff68408103ffe0646000fff38a14403ffda64b100fff8d020403ffda2ca100fff8cd14403ffdd283000fff81a10403ffc5103000fe068e1c107f8cc285040fff69014403fffffffffffff2ca14103fffffffffffcb2c710003ffe3303040fd950e1c207f2c8103040fd850d14103ffd1144100fe33490c003f38c141040fff5d110403fffffffffffdc38e10003f81a346040fff60e34303f75d1c3040fda50e1c107f8e3643040fe368910103fffffffffffff20714403f75a384041fda50c10403f38e1c7000fcc2c90c103ffce244000fff60510003ffdd144100fd82c40c003ffcb241000fff20810103f75d204041ffffffffffff74e104000fe168a18303f8ce104000fff75740403f759303000fc81c600003f50c181000fd950e20407f48e304000fda30604003fffffffffffffffffffffffdd405100fe138a0c003ffde386100fff5cc0c103f75d643040fe081918103fffffffffffffffffc207f514304100fdd68a1c303f60c303000fdd50e10107ffff60c0c0fdc2c80c103ffcb1c3000fdf30514103ffcd2cb100fe268b0c103ffd740c0c0fd230300003fffffffffffff81920703fffffffffffd950e10003f758343000fdd30610003ffc9185040fce38d10003ffd7384040fff78c14103fffffffffffe050c10403ffcb1c2040ffffc204003f754344000fff71a20403f819207000fff2c81c103ffda604000fff80d0c003f6923070c0fda2c610403f68a243000fff6090c003ffe080d100fff08100003f389103000fd438d14107ffdd705100fde60818103ffff182040fe364b20407ffdb6870c0fcb2470c003ffe13870c0fff84c0c003ffe07d1100fff5d330303ffdd100000fda34c0c003f7592460c0fe238b10003f68d182040fda50d14107fffffffffffde3050c103f759243000fc924810003ffc90c2040fd938e1c303ffdd204100fe068718103f694347000fe368410003f75d6470c0fd83030c003f8d4304100fdd68b10107ffc6180000fffffffffffffff385041fdd2880c103f6da103000ffffc514107ffcb183040fca24814103f78e304000fe334b14107ffd6388100fff81014403f7dd383040fff80e1c403f7dd3870c0fff44610003f48c204000fff50d14403ffe37ce100fe050d20407ffd1345100fe070c18303ffc9144000fce18204103f752303040fdb3860c103f68e1c2041fda20204107f2c9184000fe04cc18303ffcc203040fff80d14403ffe040e100ffffda24403f288145041fff30810003fffffffffffd950e1c303ffdd444040ffffcb2c107ffe3447100fcc18600003f81a1c2041fdd64b1c507f30a145040ffffffffffff60c182040ffffffffffffffffffffffc81c000003fffffffffffff8cd20403ffff444081ffffc900003f74d145041ffffffffffff2450c1000fff7ce14103f814347000fffffffffffffda286000ffffffffffffffffffffffff38d18003f8d4344000fff3881c703ffd140c0c0ffffffffffffffffc5100fda4cc18303ffd82460c0fff00000003ffda103000fff69018303f50e141041ffffffffffff74d243000fc808204107ffd1444040fffffffc807f48c141000fff68d14403ffcb288040fff38e1c703ffff2460c0fd438d34303f753303000fff2cb1c403f78e181000fff38400003ffd82c3040fd950e1c507f50d204000fc81c204003f6cb183040fd438410003ffdd243040fff24600003f2cb101000fe064818103ffd8182040fffffffffffffe0346000fff61130403f69a34d0c0fda64608103f7ce386040fff68400003f201000000fcb2460c103fffffffffffff2c81c403f2cb184040ffffffffffff348145041fff6c60c003ffff80d0c0fff68e10103f74b1c4000fe360b10103ffe3384040fdd50d14107ffdd285100fe13890c103ffd12c4100fd838c10003f38c103000fe338910103ffcd2c5040fff78e10003ffda207100fff48c20403ffff74d141fffffffffffffde303000fe369334303ffd85d00c0fff2c910003ffda48c100fe365434303f758384040fff24300003f75a3470c0fcb1c30c003f84c243000ffffffffffff89a143040fff80d2c403fffffffffffdd50d24403fffffffffffff78e18103ffda2c4040fe064618003ffe038d100fff24204003f89a2c70c0fff8da10403f81c303000fc81c208107f754304100fcc18000003f6d4303040fd838c0c103ffda1c0000fff6180c003ffc5144100fff8cc1c303f68c103000fdc50e0c103ffde3870c0fcc1c514103f6123060c0fdd4cc14103f349145040fe351330403f38e103040fda48c18103ffff749100fff65120403ffd844d0c0fff75d10403ffe378d0c0fffffffffffffda3481c0fd43870c103ffd1204100fd838718003ffd8305040fda1c608103ffd434b100ffffffffffff612305040fce30304003f206181000fce38304103ffffffffffffffe040303f74c100000fff68810403ffd744a100fdd14304103f64b2c3040fce1840c003ffe0345040ffffda10003f75a304100fff6c81c303ffcd2cb1c0fdc68b1c303f80e104000fff71120403f82034d0c0fff44e28403ffda68a100fc208204107ffd8143040ffffffffffffffffffffffff60600003f64c145040fff61734303f50d183000fff7980c003ffff44e101ffffffffffff614303040fffffffffffffe280e100fff81a10103ffcb081040fd434600003ffcb184000fdb60b1c303fffffc60c0fe338a0c103f79d343000fe070c20403f60e204100fff60b1c303ffff183000fde60618003ffce102040fdd38d0c103f75a247100ffffda14107f7ce305040fda3871c003f34c145040ffffcb10207f34c205040fe034608103f80c1c6000fdd64e18403f714389100fdb1830c003f249183000fe03430c003f208081041fdb30300003ffcb2ca280fff6081c303f2c9100000fce20804107ffd8306000ffffc510003ffde3c3000fdd74d0c103ffe0444040ffffcb1c303f38d143040fda50c1c403ffdf38b100fe064e18103ffe374a100fff50e34403ffff6c60c0fff60c14403f75d1c70c0fd950e0c103f50e1c70c0fff34514103ffd02cb100fe38d91c303ffce207100fe074e10107fffffffffffff75c18303fffffffffffce1c600003f74d245040fff2040c003ffdd204040fff08204103fffffffffffff68718003ffe0303040fffffffffffffff2c4000fda20708107f305141040fff44d18303f8d4343040fdd34814107f306143040ffffffffffff387082041ffffce34303ffe058f0c0fd450d34303f81434d0c0fffffffffffffdc50e100fdd38a10003f75a184100fd850c1c303f3840c0000fe04cc20403ffcb2ca100fff14400003f693306000fc818204103ffd8183000fff7440c003f75a286100fe04cc18003f606000000fe368a1c303fffffffffffff50e28403f8da2c7101ffffc818103ffce2c7040fdd60b10103ffc81c3000fd828514103ffff203040ffffff3c303f74b184040ffffffffffff34b2c5041fdd2c810107ffe050d100fff40e2c403f7944cc0c0fff1c514103ffe244e100fff38a20403ffff245100fff6990c003f858143040fff30918303ffdf44e100fdd64e1c303f606180000fde50d14103f69a1c6040ffffda40303f8e3604040fff8dc20403f50e101000fd430718003fffffcb040fff69930303f7592c8101fd938e10003f89450c100fffffffffffffce288040fd23060c003ffc9203040fff2c810103f74e2c4041fff8d920403ffff383040ffffd140303f50c304000fcc14304003ffce2c71c0fce38708107ffc60c0000fce2890c003ffcb289000fdb30b0c103ffff348141fdd2470c003f71a383040ffffcb28207ffd83c60c0ffffd744407ffc9183000fff60e18103ffe3703000fcc2c910003ffce1c5100fdd60a0c003ffcb144040fff38810403f345141000fff5ce1c403ffcf2c70c0fd850e1c403ffe14470c0fff3c80c103fffffffffffff74d14103ffc6141000ffffffffffff8d3303000fff78f30303f814345041fff2cb10103f50c184000fff89120403fffffff180ffffff60603f7470c3000fff3890c103ffff207081fda30b10403ffcb2c71c0fd438910403f50e1c2041fff60b18103f759143040fcc30810003ffce38a100ffffda18403f6cb1c3000fd950c14103f686081040fff38510403f50c103000fff4460c103f74e344000ffffcf0c003f48c303000fff8510c103f74e244040fff68a20703f2c30c1000fd82c810403f388041000fc30c300003ffc9204000fff75a28403ffd4384100fff8ce1c403ffc5040000fdd38810107ffce2ca100fff2081c403ffe37060c0fdb2480c103ffe33c70c0ffffdd1c303f749184000fcb24504103ffd7343000fdc68b0c103f70e203040ffffcb18103ffd4304000fff69134403f694304040fdd64b1c303ffd4346000fdb50d0c003fffffffffffe365230303ffdf388100fff79110003ffd92c5040fda18100003f8d8103000fff2c714103f749183040fe330a0c003ffdc44e100fff20204103ffd1244000fff6cf0c003ffe050d1c0fff20714103ffff60e100fff4481c403fffffffffffff5cf1c303ffda2c7040fff48c14403f748103040fff8d918303f50d305040fdb3060c003f6081c6000ffffd430403fffffffffffe364b1c303ffd80c2040fff30918003f80c304000fff30c0c003ffdd2c4100fff7910c103ffd14060c0ffffd134303ffd0388100fff82040403ffd7403000fc608204103f2c7145041fe068704003f6cb0c1000fd450d18103ffcc182040ffffd818003ffd1288100fc82071c003f814343040fff2c304003f819180000fff6c90c003f6981c6000fe360a18303f208041000fce1c000003f68e103040fce0c304003ffd758f0c0fff50d0c003ffe0603040fc924504003ffff308100fff65138403f388104000fda24810403f8e3684041fff8cd18303ffcb282040fe38cc10103f7ce3870c0fff74d0c003f74c283000fff5d020403f38e101000ffffffffffff208181040fdd38a0c103fffffffffffce30610003ffd8386100fde3030c003f752304000fff64b2c703f68d0c3000fdd1c514107f688181040fdc38b10003f69a181040fdd75a10107f699186000fe36430c003f699207000ffffdd18403f71a386100fdf38e14107ffde383040fff24804003f3030c0000fd434614103ffcf2070c0fe338b10107ffd43871c0fff8cd14103ffe068d100fff60614403f71a248100fdd74e10107f248204100fff7580c103f78e1c6000fff8100c003fffffffffffcb2c70c103ffdf445040ffffffffffff81d307100fdd0c304003ffdd744040fe364b0c103f74a185040fff40b20403ffe044a100fff69a10103f688201041fe330910003f606081000fda68704003ffda64e100fff44c10003ffff249000fdf51430403fffffd80c0fff68304003f74a141000fde30c0c003ffde38d0c0fff2cb28103f2c40c0000fff7511c403ffc8184000fff3c30c003f75a343040fe060d18003ffc6081000fff74d20403f50e204041fd438710003f74c0c1000fff6881c103f60e38d100ffffde44403ffe06460c0fdf50c20403f819207081fff79134303ffd4303040fdd68e1c407ffd8446100ffffd438407f8d9143040fff74e34403f385141041fff45110403ffda403000fff20604003f8143470c0fce38710003f38e343040fff69330303f60e384100fce3060c103ffce3460c0fd820604003ffdd183040fff68e1c703fffffc5040fdd34300003ffce184000fe368c10403ffff8d90c0fff68c10003f758243040fff38a0c003ffff288141fd43840c103f38e1c70c0ffffffffffff754343040fce34c0c003ffd758c0c0fd434c0c003f8582460c0fff44c1c303ffda6481c0fda38704003f78e303040fd23050c103f286145040fff44a18303ffcf183000fff6980c103ffe0645100fe368a0c103ffce2860c0fdd3480c103ffff48c0c0fdd75810103f8cd143040fff68e28703f64b245040fdb68c1c303f2cb1c70c0fc81c608103fffffffffffff68b1c403ffd80c0000ffffcb1c507f68e34d0c0ffffc510207ffc8040000fde38810403f38e1c5041fff71744403ffff246000fd44cc0c003f60b244000ffffc804003f8d4304040fd834514103f38e1c3040fd838e10103f081000000fff51030303ffd4306040fff2cb1c103f813303000fff81810003f79d384040fe074d1c303fffffff240fff8d434403f654385041fff20304003f34b2c4000fda4ce34303ffd43481c0fff2ca14403f614306040fff2c408103f75a34d0c0fd848c0c003f7da386040ffffe064603ffd92c8100fff68d18003ffe0447100fc924900003ffff54f0c0fff74a20403ffe038a1c0fce20604103f50e304040fff81930303f387081000fff18000003f6143460c0ffffdd10207ffcf3870c0ffffc810003f85a103000fe334b0c103ffff389100fc000000003ffce345040fff68c0c103f69434d0c0fcc18204003f6d80c3000fff74f0c103ffe2388100fff8d110403f68b2c4041fd430714103ffff2c7081fde50c0c103f74e1c70c0fca14504003ffcb144100fda34c14103ffd450d100fd938e18103f814344000ffffffffffff68e104000fda34600003ffcb141040fdd38d14107f74d303000fe238b0c103ffc9141000fff81330303ffe3645100fc820804107ffff2c8041fff44714403f820304100fff75018303ffd73070c0fdd28300003ffff384081fff64b2c403ffd43460c0fff82064403fffffffffffda64e18103f699206040fd92cb10003ffdd345100fdd38e10107f74c183040fe338a14107fffffffffffff80e1c103ffd848c0c0fe064608103ffff186000fff81920403f69a659180fff68804103ffce103000fff28814103ffdd141040fff7590c003fffffce1c0fff84e0c103f288143040ffffd734303f60b243040ffffc914103ffff50d141fdd3450c103ffd73460c0fdb30c0c003ffff3870c0fff8dd10403ffd8206040ffffda20407f814307100fff38b1c403ffff449100fd938e14107f2460c3000ffffce1c003ffcd2c8100fff14204103ffd82c4000ffffc814107ffd43070c0fdc2c810003f81c388101fda68e1c107f6ce303040ffffc300003ffff3cc0c0ffffff30303f68b104000fe34cc14103ffffffffffffffd820403ffe338a100fff81a28703ffcb247000ffffcb14107ffda243040fff80e10403f74e141041ffffffffffff2c5141041fcb1c50c103ffe0348100fdd68c10103ffdd384040fe13840c003ffe0384040fd430810103f81d343040fff80d18303ffdd648100ffffc820107ffe35d0100fff75230403ffe0643000fdd38610103ffff687081fda50d20407ffdd384100fe04cc14103ffde4470c0fe03450c103ffda40c0c0fff68714103ffcb2c4100fff60e1c303ffcc2c6040fff70e38403f30b2c4040fff69630303ffd850d0c0fff81020403ffd8443040fd850e10403f74c285040ffffd130403ffda1c2040fff81a64403f654386100fd434300003f8e364d0c0fe080d18103f80c204100ffffce18403ffff8da101ffffff44403f2430c0000fff68b1c703f30c0c0000fff75918303f614384040fdd38710003ffe3304000ffffdb0c003ffda141040fff81a1c403ffdc388100fd238c0c103f2490c0000fce2040c103ffd1243040fda50d10003ffcc0c3000fff69a1c103ffd1384100fce34514107ffe03871c0fff60614103ffe238e100fe16030c003ffdd244000ffffc504003f186000000fdd6840c103ffff082041ffffdd68407f389244000ffffda30403f50d203040fff8d930303f38e204041ffffc808107fffffc0000fe038604103ffff5d00c0ffffd11c303ffdb2c3040fdb68d18303ffe3603040fd82cb10103ffcc143040fff34820403ffdd44d100fff5d110103f74c2c4040fff38d2c403f68b244040fce30810103ffd1345040ffffd814103ffff386040fff69128403ffe37cc0c0fff8dd1c403ffce286000fff44e10103ffce384040ffffc614103ffe06871c0fff68f34303ffff0c2040fc50c304003ffff2c2041fcc1830c003f74d2c3040fff7d120403ffd8204000fe050c10103f692304000fc820704003f50d143040fff68d2c403ffdd408100fff81134403f309243000fff68c1c303ffff686040fff6c80c103f513305040fffffffc003ffdc2c8100fff2081c703ffd938e100fff2ca18003f614346000fff44d20403ffff306000fdd34b14107f6881c7000fe03840c103f50e384041fc818100003f693303000fff68810103ffda183040ffffcc0c003ffdd303040fff74c1c303ffff8cd141fff54f18303ffce304000ffffc90c003f68c1c6000fd438d10003f514304040fd924514103ffff388041fd43070c003ffd1144040fc618600003ffce303040fda50d18103f8181c6000fdd1840c003ffce0c1000fff44a14403ffd8203040ffffd434303f81a1c7000fda28914103f8e3384041fff3881c103ffe040c0c0fd938e0c103f4cc145040fff44c0c103f386040000fff30600003f754304040fda20104003f50e1c1000fde38e10103ffd138d100fff40e38403ffc9243000ffffdd20407ffda384100fff8e034403f50e1c7000fc618204003f80e184100fff6c300003ffce384100fce1c50c103f50c100000fc514504107f74e1c5041fe034c14103f8da247100ffffdd10003f38e184040fda48c0c103ffd950e1c0fcb2cb04107ffdd684100fff3cb0c103fffffda100fff48c14103ffff6060c0fce30400003f69a304100fff3c300003f6943470c0fd850c10003ffc6143040fdb24300003f74c304000fda50d1c207ffcf383040fd850d20403f74e0c1040ffffd118403f80c103000fff6891c003ffd1285040ffffcc14103f794348100ffffc810207f514344000fff69a1c703ffda387040ffffff0c003f8d9248100fff3090c003ffce183040fff50e10103ffda646000fd82490c003ffe064e100fff85a1c303f814346040fff79814103ffc81c0000fff80d20703ffdb3870c0fff44b28403f8cd145041fff48c0c003ffc50c1000fff81018303ffff2c1000fd23080c103f80d180000fff4440c003ffda2071c0fce1c608103ffff683040fda30c10003ffce343000fde34514103f6cc203040fdd24810103f8d4345041ffffdd30403fffffff141fff2481c003ffdc208100fda1c600003f2c8104000fff8d134403ffd8245040ffffff2c403f64e305040fdd3090c103f180000000fff65438403ffce38d100fdd38404003ffd84470c0ffffff2c703ffc8102040ffffc920403fffffc6000fd230614103f308181000ffffff20403ffdf38e100fe074e1c407f75a346100fcc3060c003f6ce0c1000fff68a18303ffce247000fff30504003ffff603000fff3cc18303f38e1c1000fda50d18403f50c2c4100fff2c714403f2cb0c1040fff69914103ffdd44a100ffffcc18303ffda387100fff30b0c103ffff2c6100fff68a0c003ffd11c5040fdc38e0c103ffcc183000fce30718003ffe238b100ffffc30c003ffdf68e100fff69434703f654308100fdb3840c003ffd9208100fff69a34403fffffc8040fff74c10003ffde68d0c0fd860618003ffc8144040ffffcf18303f6c9183000fff54f0c003ffff000000fff64514103ffd10c1000ffffde30303f75d0c1040ffffd814403ffff687000fdd75964303ffff747141fff5d018303ffda306040ffffe038407ffcb283000fff20810403ffce144040fff0c204003f60e2c4100fce38910403ffce246040fff74a18303ffe2688100fd438804107f814346100ffffce20407f8d92c6100fd434814107f8d8283000fff38504103f6da2860c0fff44810103ffff745041fff1860c003ffd0208100ffffc600003ffcd205040fcb24904003ffff5ce101fdd68b1c407f64b2c5041fdf38e10003f68c204100fe36090c103ffff387141fd850d0c003f749100000fff8d90c003ffce285040fff8da1c403f708143040fff60b18403ffd8384000fff44d0c003ffff185100fff5d014403f686181000fe038c10103fffffce100fff50e1c103f2cb241040fff60504003ffc8201040ffffda1c303ffce181000fd838604003f74d185040fff74e1c403ffe13c60c0ffffd120407ffe374d100fcb2c504107ffe0444100fdd3040c003ffff68e101fdd68a10003f60e387100fff6911c403ffd7348100fff14510103f74b1c3040fff68d18303ffce2c4040ffffcc14403f758103000fff60918003ffff2c9040fff69038403ffff384000fff2c810403ffd9385040fff81840303f81a207041fcc30504003ffda246040fff2c90c103ffcb181000fff60e0c103ffda687100fff48c18003f68d143040fff80c1c303ffce387040fd950e18103ffc5141040fe368610403f65450c100fff68d20403f75a283040fff38b10403ffc3000000fff20718003f6cc243000fff8102c403ffff143040fe070e1c303ffdd1c5100fff2cb28703ffff445041fd430304003ffda444040fff6cc18303f69a207041fce1c30c003ffce201040fff6030c003f74d204000ffffda44407ffcb1c6000fff6d10c103f34b245040fda1c208107f7943070c0fda1c204003ffd9205040ffffe330403f2c9204040fff68910003f69a1c2041fff30510003ffd8303000fff70b2c403f68e384041fdc38810003ffff684081ffffe044407f8da103040ffffc920103ffda648100fff20400003f70e2c3040fdd68410003f75d184040ffffdd0c103ffe3684040fff68d14103ffe0687040fd438604103ffcb1c0000fdb38a0c003fffffda1c0fdb48c0c003f8144cc100fdb2040c003f8d92460c0ffffff20703ffca145040fff68d0c003f6ce243040fce30714103f387145041ffffda20107ffe0304000ffffcb20407f68e181040fff74304003ffdd1c3000ffffe064303ffc8207040fff3870c003f7582860c0ffffd110003ffda184000fff68604003ffda684100ffffdd64303ffcb100000fd44ce34303ffd73cd0c0fff8d018303ffcc0c0000ffffc908103f38e181040fd438610103ffc30c0000ffffda34303f2081c2041fff8cd0c003f38b104000fff50d20403f814347081fe330b10103f69a346040fffffffc303f50c141040fff74610003ffce1c0000fff38e1c403f50d0c3000fdd24304003ffd83cc0c0fdd28810003f74e285041fff24608103ffdd684040
  RND := 0x322ad1f660f18de743c0301bf57b809b29e753a04f11b3de5030ca8fab10c5c17eead03672814340953ba99d804d9107ec80d3f3964c40035cd901a0cf705c3e10b9d2849340e4558b77d0f085a75c606f2d4e1c8021ed3879d0a57925d2f05aa74b7a80ca085cc6c08c821d4330ddba5913f05decd2cd90e81fba43e05f66418a40b5b22a2160a3110ddfe0fb9e4bcc000fc3151530088dbf8cc072fd16ec80a11b64a6105af3c702902d844511801ea97b607
  MSK := 0x815e6f5ca8
def HCChs : List (List (ℕ × Bool)) := [[(0, true), (3, true), (14, true), (17, true), (22, true), (29, true), (31, true), (35, true), (42, true), (47, true), (55, true), (58, true), (64, true), (66, true), (70, true), (79, true), (82, true), (89, true), (93, true), (95, true), (101, true), (107, true), (110, true), (118, true), (120, true), (123, true), (134, true), (137, true), (142, true), (149, true), (151, true), (155, true), (162, true), (167, true), (175, true), (178, true), (184, true), (186, true), (190, true), (199, true), (202, true), (209, true), (213, true), (215, true), (221, true), (227, true), (230, true), (238, true)],
  [(0, true), (3, false), (14, true), (17, false), (22, false), (29, true), (31, false), (35, true), (42, false), (47, true), (55, true), (58, false), (64, false), (66, true), (70, true), (79, false), (82, true), (89, false), (93, true), (95, false), (101, false), (107, true), (110, false), (118, true), (120, true), (123, false), (134, true), (137, false), (142, false), (149, true), (151, false), (155, true), (162, false), (167, true), (175, true), (178, false), (184, false), (186, true), (190, true), (199, false), (202, true), (209, false), (213, true), (215, false), (221, false), (227, true), (230, false), (238, true)],
  [(0, true), (1, true), (2, true), (3, true), (4, true), (5, true), (6, true), (7, true), (8, true), (9, true), (30, true), (31, true), (32, true), (33, true), (34, true), (35, true), (36, true), (37, true), (38, true), (39, true), (120, true), (121, true), (122, true), (123, true), (124, true), (125, true), (126, true), (127, true), (128, true), (129, true), (150, true), (151, true), (152, true), (153, true), (154, true), (155, true), (156, true), (157, true), (158, true), (159, true)],
  [(0, true), (1, false), (2, true), (3, false), (4, false), (5, true), (6, false), (7, true), (8, true), (9, false), (30, true), (31, false), (32, true), (33, false), (34, false), (35, true), (36, false), (37, true), (38, true), (39, false), (120, true), (121, false), (122, true), (123, false), (124, false), (125, true), (126, false), (127, true), (128, true), (129, false), (150, true), (151, false), (152, true), (153, false), (154, false), (155, true), (156, false), (157, true), (158, true), (159, false)],
  [(0, true), (1, false), (2, true), (3, false), (4, false), (5, true), (6, false), (7, true), (8, true), (9, false), (30, false), (31, true), (32, false), (33, true), (34, true), (35, false), (36, true), (37, false), (38, false), (39, true), (120, true), (121, false), (122, true), (123, false), (124, false), (125, true), (126, false), (127, true), (128, true), (129, false), (150, false), (151, true), (152, false), (153, true), (154, true), (155, false), (156, true), (157, false), (158, false), (159, true)],
  [(0, true), (1, true), (2, true), (3, true), (4, true), (5, true), (6, true), (7, true), (8, true), (9, true), (30, false), (31, false), (32, false), (33, false), (34, false), (35, false), (36, false), (37, false), (38, false), (39, false), (120, true), (121, true), (122, true), (123, true), (124, true), (125, true), (126, true), (127, true), (128, true), (129, true), (150, false), (151, false), (152, false), (153, false), (154, false), (155, false), (156, false), (157, false), (158, false), (159, false)],
  [(0, true), (3, true), (14, true), (17, true), (22, true), (29, true), (31, true), (35, true), (42, true), (47, true), (55, true), (58, true), (64, true), (66, true), (70, true), (79, true), (82, true), (89, true), (93, true), (95, true), (101, true), (107, true), (110, true), (118, true), (120, false), (123, false), (134, false), (137, false), (142, false), (149, false), (151, false), (155, false), (162, false), (167, false), (175, false), (178, false), (184, false), (186, false), (190, false), (199, false), (202, false), (209, false), (213, false), (215, false), (221, false), (227, false), (230, false), (238, false)],
  [(0, true), (3, false), (14, true), (17, false), (22, false), (29, true), (31, false), (35, true), (42, false), (47, true), (55, true), (58, false), (64, false), (66, true), (70, true), (79, false), (82, true), (89, false), (93, true), (95, false), (101, false), (107, true), (110, false), (118, true), (120, false), (123, true), (134, false), (137, true), (142, true), (149, false), (151, true), (155, false), (162, true), (167, false), (175, false), (178, true), (184, true), (186, false), (190, false), (199, true), (202, false), (209, true), (213, false), (215, true), (221, true), (227, false), (230, true), (238, false)],
  [(0, true), (1, true), (2, true), (3, true), (4, true), (5, true), (6, true), (7, true), (8, true), (9, true), (30, true), (31, true), (32, true), (33, true), (34, true), (35, true), (36, true), (37, true), (38, true), (39, true), (120, false), (121, false), (122, false), (123, false), (124, false), (125, false), (126, false), (127, false), (128, false), (129, false), (150, false), (151, false), (152, false), (153, false), (154, false), (155, false), (156, false), (157, false), (158, false), (159, false)],
  [(0, true), (1, false), (2, true), (3, false), (4, false), (5, true), (6, false), (7, true), (8, true), (9, false), (30, true), (31, false), (32, true), (33, false), (34, false), (35, true), (36, false), (37, true), (38, true), (39, false), (120, false), (121, true), (122, false), (123, true), (124, true), (125, false), (126, true), (127, false), (128, false), (129, true), (150, false), (151, true), (152, false), (153, true), (154, true), (155, false), (156, true), (157, false), (158, false), (159, true)],
  [(0, true), (1, false), (2, true), (3, false), (4, false), (5, true), (6, false), (7, true), (8, true), (9, false), (30, false), (31, true), (32, false), (33, true), (34, true), (35, false), (36, true), (37, false), (38, false), (39, true), (120, false), (121, true), (122, false), (123, true), (124, true), (125, false), (126, true), (127, false), (128, false), (129, true), (150, true), (151, false), (152, true), (153, false), (154, false), (155, true), (156, false), (157, true), (158, true), (159, false)],
  [(0, true), (1, true), (2, true), (3, true), (4, true), (5, true), (6, true), (7, true), (8, true), (9, true), (30, false), (31, false), (32, false), (33, false), (34, false), (35, false), (36, false), (37, false), (38, false), (39, false), (120, false), (121, false), (122, false), (123, false), (124, false), (125, false), (126, false), (127, false), (128, false), (129, false), (150, true), (151, true), (152, true), (153, true), (154, true), (155, true), (156, true), (157, true), (158, true), (159, true)],
  [(0, true), (3, true), (14, true), (17, true), (22, true), (29, true), (31, true), (35, true), (42, true), (47, true), (55, true), (58, true), (64, true), (66, true), (70, true), (79, true), (82, true), (89, true), (93, true), (95, true), (101, true), (107, true), (110, true), (118, true)],
  [(0, true), (3, false), (14, true), (17, false), (22, false), (29, true), (31, false), (35, true), (42, false), (47, true), (55, true), (58, false), (64, false), (66, true), (70, true), (79, false), (82, true), (89, false), (93, true), (95, false), (101, false), (107, true), (110, false), (118, true)],
  [(0, true), (1, true), (2, true), (3, true), (4, true), (5, true), (6, true), (7, true), (8, true), (9, true), (30, true), (31, true), (32, true), (33, true), (34, true), (35, true), (36, true), (37, true), (38, true), (39, true)],
  [(0, true), (1, false), (2, true), (3, false), (4, false), (5, true), (6, false), (7, true), (8, true), (9, false), (30, true), (31, false), (32, true), (33, false), (34, false), (35, true), (36, false), (37, true), (38, true), (39, false)],
  [(0, true), (1, false), (2, true), (3, false), (4, false), (5, true), (6, false), (7, true), (8, true), (9, false), (30, false), (31, true), (32, false), (33, true), (34, true), (35, false), (36, true), (37, false), (38, false), (39, true)],
  [(0, true), (1, true), (2, true), (3, true), (4, true), (5, true), (6, true), (7, true), (8, true), (9, true), (30, false), (31, false), (32, false), (33, false), (34, false), (35, false), (36, false), (37, false), (38, false), (39, false)]]
def HCB0_0 : Blk := mkBlk 21 0 58 56 0x201614bdaa3f3d07fdc4635d5b7fc1ff6b2df171c9e08208aeb8a753482014054b01ef5008073bbfe7cf2801fe78aa39d7dc0081484c9ec5e19c20eaf07be47a76080943102e972901ea12bd19df58408092a62ecb2ac51ff519378562082837608a8b15b4da0a341ba85143f0811af312d2cc82a0b23c94a4d22a87d46e773898d1d1f45f5435ac448c820f7802e9e26620aef42740ce96880632304a88c401ffb39569254ac07ca529a4fd5f601ff2f584d91d60080bc366700c6c0201ec6a6b88b3007dda3ea73ee3202222c51f050b3207e61df443828582060751231ef2407ecb8472e9e9b1205663c2a926edc7cd5aff7112bbd1ffe958a54ed73e82591c28fbdfa5e01259b644e4efb7f2934889643142018899e09312ec80a279a48430b71ee57bbd31dc23c8069fc56010ee8213e29d7b699cfe80414d036640401fede57fcfae2007f28ea4da756c01fa509894e9986089215af704b7041f00543cedec8607988ab882ff4dca05dac0eed64f867eb0d67ee9f58f1fdf2e7357890a87de6a14cf7ca3e1fb10acc89912887e142c5295ce512095548307e152c8164d124e98b6b1fdde44e06ea2fc7e8148f2bf6304205450f3a62d72880a3d4024f2e65e06a54cd35b024073f9b6ca7d32001f424b87943e370817d13da525a8c1f993ab2fedf7587e8713edb1c79d9ff1ef80a6178607fbce57d61008e201b8fec01099a07f3270e52a5e591e9d0463c493e007fd1bb0c7a8d8c20290c95820050880d638dfa7c5941ffb28ff788969881bf908a9e52d81fc61a7bddb0e807ce6856c2c51801f2f9848a22e2007ed74168a449b01dc2dda17bf36007ea692a08cf8c01f7840219618d117da8927dd841da1fcc69910258084820d262fe9c96a1f0093cec22c9c481c6fd9a7c40c41fb72b4c604d754833a184eb6f726210069079fa1ae87f6ab77f1fc4532275a920c9996a083e66ac42df5001f73ee50ff3e88082eb4e5e1c90401d86a1981b8cb8084aefccfc812f01f6408a0209f160813d427fff12fc1fa3605ecac3da8805daabfd3b8382052eba716905c87eee0c78caa2dca062ed1004b24587f86d488549b5a1ed3cb40effbf18808663ad4030342128cf40b7dde1481c07f500a91002099c095151b5806d5ded0181225020c3d1132fb1d008f057c0f1c34101fa915c0a12ebd88136b2455db50e1f9aba4aecb78f0824f2d4d78909420b2f8092c186887f06bd8dd9a530208b935f7ec643880e36ba070f2e82069effe969faa887fefb3721f79e244d0369f63f930764609cae7d8b6209ea10d50b1ec081675facb3c224207a0daed4587ea7f9de9f9336e1a2028aa652cbe0647f2003778d7ba81db10fc3ff1156880021e3e01309820cc94bd1613dc880c071d9be58461fb63864c8d70b27c04c6ca2944c422c8bfa2f6fb9407b28e076c39040207ce1453bd9dd07d29fa760894ee20331d3b3efed3e8064cd1a4f306120578843c1eb69287cc8b78532d9d204ead80b2fa62a7c5e1305112ce12004018054d26988025a6a3ec88201dc50f5ea7f72a6847688d9151d0020553704dfa63b883a3ee094952021fdb268d494589e806d583de29d8b1f7676373cc55e47f64d113c93dec1ff6d34db6b7b5680bace2330d28c20a0a1eee705b407ec596998495151f10c6541bc0bd07d57a00b28d773203ca20a22211b47f2790dde19b022078fc7609ac5e07f5f1db91e4837203700380440c40821f2307e6cd96208530b9a87bd50812452ea58453c1ff49ed2853191c81b0ebdf7b860822601047f5913077f64846edab0b69f9b67ce126eb0880384da59124a62004e26fd471b8f7f9a07ee6cf56bdfbb49872d887447ef7c69af17ba41f69f811feb8ff37d5e21b11f8174a078d67e3aef65c7f823704527d96202fa5b7b555e1481b6a19e91c7451fd578f5fc1808e810065ebcc51509fdcaf9040817708121557452972f202f7b1b02b8e3a8079045412ca241ffa87cec59bbde7d098ac7f7328fdf523a5169fe93e7d6181a2eff0daa037c0b8ffbef0e7d61f63d37e6db1f5f5cfb786e7a680b10aff3444ce20f5cd6cbbb14e57ff0f1a0ba55631f6d0e5a8f746087fc2af8c4a7de82020089ab767cf88032fc04edfba13134c94fce136f57d953d8102424fdcf09c855bc2e6083827059438739e0c69ca75c9e347819306cb6f858b2188887ab1b15d878c436f2f67870a06c9cc56e781587f72015d420f8ba051124b504ac9b80eba2b179d6c2defa10f2436739c81de2e7e8e27402070200aa9c9cdb839c480b959a8b9f711ea7e08de1b8009c73c4862996269ba01d87574c87b608a39692f2e3b780639e07304 0x80041685affd588009d48de00ab87ffeefabfc12c07bff2252e42d607f1532ef8184007fefc3fccf6200805fde58e682007f2d3c4b7892507a4c34a2b0f3207cdb0e831dc22089c9f9bd3e1cc07d988367f4ccea806a03d395b48879deb00e6f56bc7bb4de4ae079728074d9d0caf1e77b08311756afcc8443affd85f0d084e703377eb5b47cd759bfb2def47c251b9f34a2207ffe971547e7807ff6e7b03fd16085acea7dbd820080ec828a17d0007ebd46d8d72f007f51aa42592d0080f862fd9b0b007049460975c14083be651a17a7007d4528c9aeab80828b734af8314e7dcde96ced8f1b84ff9b2f244ae0801be607c87efa7d2d6a23ccfd7d7f83ba0315d4128128e502db39707ed756213f508c7feb1b5315070389f6e9af6ee9e07fffef983d734077ea1db49b17587fdb2c69f16100803864acc3d400822568360efe0082ed2360951aa06e37c1c2e5a5708762f7f4e7a3008b88761ce4e6b87d3cd412416d18828f8db2d79dcc8062fbd22eac6c83aedad97751587e67b65981d0928376c44f6ef9b47cc7b4f6779c407e1e88583d5a208201ffc4574ba484be4491dc8d48892be1f9e40f6080789d8e1b69b87c218c8f50922095ad71652cdb407c380fc78b4e487f045877195780854bc8e40b01148290a7210d782e7f0a1704e590748051dd354ceb547f91fb735bcdf48075a4ac151de86e7f84b45055a4807836bfbc14fc8523f09239b1787dedbb3d453cb880a85b37cd2a547dea1d80cb21608bb0b2d219a320816fc09e7dd000878c2b7a9342007835076fc5ec40933b34203e916081b23dad712fc082c2446438c4e075c964dd8f724881eb5afce877c47e1896fa71f8e885ef0b5e794fd87c8b728922a2e4812bca5e7881247b6ff29452d5407b21e686920d4084336cee12418874c310623ccab07f2a63a021fc00827c1ac6a50a007dc9f3e045934091bad6b3fab1c073a615bca1b6008352c48fe73d4081d7bfd8c61e048310ea3b256a287c7defa04cb5f87eb3031eeae688804af8ea6fb6247c5f4de9cb907082647c3177b99c86d2fb3b1161148237c9c88166387e11b697caea388016e62a39cc007b2fdb0ca342809d4375d2dd44807c6a605285b3806417eca3eb772081e5aecacecb787e4e480a9209988120d9c382b7847bc646aee5b8507f0c8922303b7480e0dd218c06387c39c731d5eb4c7ddb5b8c983c108031b29cafb218780de0cc11d14c97ab1ce42d0d207a90e2f830f8707b4449160b1c587dbd39beb97de882304f25c3d7047fe22ed7dcada67fbded0037fb6881934b5e6231c473f3a64f093a58806ed21ed289da8099a5d5fe8200805c0009b76fa07e14bb24f73b447f01735681c5588765a0822adfc07cd8f37a481be07cc28ba49062f07dbf802213d56c7dc507cc25431a8367991f04bcf87deb4f7e70a10a87e7af8db83d9c7e3fca49d72d04803673b6a7492c800e315b76abca7bc1050d9a078a87d809fa8cecac881399fa75c7407ddea2dffe366c82933d06958c198039f7e48849187f3f1cf89f40fe82b219f373570a77dabf9f32c57c80b3d665b7607a802e1fb60f03087ba26ca0b7caf07e35f464fd9e687e8e4726aa431886be23991d2ba47f3c6ecb0fd0148192097f5528fc7d8c9c80f5e8c08125b9588c00e07e2f82e8083a707d035b1dd384347c008528f071307e18159e789d207db22ba0ef93d87809853ad7cad890857f0191d4a17f1faa80a146ab7f210431f08cc88145f8c84467b0837e5feb2ac68d828ac774230a197e45741496ab6f7ed1a9d2921f0c7cb9eed29bd5807a6ffe4e16210d82dfab556002b07eeafb2431677c81222b50e98cb87f42e0df2580f87f748c99f4c8e48082906262019a7f3f20333ee446829f1eb77e64c8824b4ed019942284c7e5023b05487f95a9b82336dc81a635e78cf7f786af08a42426bc82db907085e13c810af3b054c3f67d3882c569e9987a39c68914142c80d0120db3b62080e28fbb8a7ec37fb56564816e3c82a2121940717e800c8f6cb7dd3880b330dde2f6648130a76d81fae2fcbb885e3ec7ad7c6f07b7bf5eb762896cafe885a07e2d039d9997808240790501b90c7f6b109d5d4eaa7d4c6af2de726c85082dd09a35f7833e329a23d2ec77e80bffce637e7b353d560a2d7395d161a569b1247ec5bca8c27e9a84786c78f70bfa7f11f54312babc84cdcf5f434ccc7c2d6d786a04f07dfc0232d7d43986fb522bf5704c8a54bf650350d8958954c6d105ce 54 0x20421d87c0f0c67eb8f9745c8f39fd79fe4d32ebc81abf287e833adfefeec3206ad9808dd279050f3dfd384aefa5bf08077ac67d907e5f9b2c038babe97e97f06fa5aefa0146b1e333f6e7dc5947de2508dfcd1142c0571d818d4f2a5679a2027573af69f98806f1a4d051b9a004b6f600e9497ecca131c42e65fdc6f5b2e430f80036326b3b10e03923f3ec2fc981a47134b98c65f9121a162afd17edcdf70d2637a035ff6b4da4497e936728affa61fa0eb1e25721d801059f8251a7206256c498593581b32d3745ee060140509df3dca8136dd20a2c8be014882fa19fc37fc5385ba38bbdfe78fec9933a6808d49b65e0c0602376920d47bd7efddcf089e129fca386ae5bdce80071f126d512607228e9e41aa58275d095f4d579fd584c17fd32c7eee34c02d660e02043480daf088239f23d40fa6e00acea1db80c3800ec1137ad681feec5e55a734d80a90896f5ab8606d896b3a7ff57fed36a6358255fd21968136ce77fffc76d8efe12002f8673c2e81809ef3ca29cf9607a10991fc570818f57e727273e001ce6121029581c8dca4cbf8ce2ce2b401595af7bcf96ed0a4aca1282bc5d6104683a558de35722601f34607e97a48a6592531fdad609ed4a49dadb881445f2209d63e04cc5ccaee30c810f348bc8e65a01adcfc5269647f5c9dd3278039ef510000c96cc848792188713ae22981a737ad057ed2a94e1aaa4dffff475e4e03680e6164b4610660cf0e0ea12cb77aa529a46e09da08a1bc7db76ba7e307bfd2dacea1442e90abfb69830fedb5afbcb5f891ad5b1c74e7f6cbce53ee4ea1a90869d837c98ab1ebde7681c9e9f5f71b91e4b7fe7322ca73a01f3655f6ff4f9083c04d771fee321670be577dc547ff111acc301ea15f302509995d8373928b604549e2137cfbc849d816bfbfb648ca5fe25aeae9575b7b36e771c1ad5dfc8e91840623f7c197ec96339a5ed7426e5e096a7a423554ca6f32105692bd4f0db7ff5ff03e5ab5dfd53b374796f1809f416c5daa15f43dee88a7f2a7fefeaf0ee9c9215f65300e0c6486bc5ad0ffdbd1f9ff95002164f7e1733232dc5720e478625ef7937e26c8daff91f607d997f8e9d9c821c6e8d311b89fb13378003ad17e515163e063d201a5c03a4d2617df3520442f70dfdf6a770388467f4d1ee4281f15ffc2f1fe9e509857bf59448306e07faaba8362e45843cffbdbc67ded70ccbce5e797f4a959c73b071f28bc57f7166f7985fdf57a7339e4a460dbd146385e032734fc699ef748b23f0ad7831d3303df146a2c481de695c198327655193d37a009fdf920d17b78ffbd7ae503324f31384218e40705d10cc5a30ddf59525842c17c76452f901c07e602f5b92d2ba1b8a1ebd99fa6975fdf9539c91def80673719e36915f4650360b96917727debd89aa1dff03aa279e5788026c6cbe6f185e400be96c8b0c91c3ea62b4db79f3d8469355c308a416bb1b54e6e0e2908de1a7017832046dcc04e1f4e6f9a62be247da3400086372a0591369ee6fa182816fd05e74c9fea6cd93de71c8028eea9693d21e3f23d48d4145855edc19186c62077b0f6c3308f7eb31ff5983bc60633a9958242880649b038b9e7e0e3b48018d62f81e2860fb35c69ffa3db0b536237fae0c409ab939ff017003276477bbda8fc0c4d4e33ed124c6efa576a70fea7bf1599de35a60a0fd788641f0c0ec1ddf1642d2873da880fcd87e230879e311de383434475812cddd00339f01b16a945db87723e23095053e203cbb6d7ed6e800a3c88692fe625aad14eed1c185d3f1183065c2059d4c517e62780d70a2d77c2f9ffff0184affec84da9347f6849e0c7ea0a79f8cf88f1fe22f1d1ea01cc36e251d567b733b971cc2d5fa91647a2c4fc80b5dc33c41db207cd6445067a17c07ceaac70585dc95c8a266f4787bf3111c1ff8a04de2e1df97c97fa5d70ef6b411f4d438aac4e948052301adb3d2205a11a03009a981557569c2fbce67e73bf71e7a14f358ca92cd2b0dbbdd864b46e7925f91608e016a2de67658652b481ed69c12c594e249a04180f3647c91fa9794d0260fa449ae384717292d97af7ba39f748d14881c3998681140fff2e1d69fbd640edad8b8413176c091a079ae0810f1dd902f213a1170edd10560e80fd1f7e520135ae5e525355b29333da194cf4b537a36c2a5e8526d35f8e 10 0x4b03e03d03c03b03a03903802d02c02b01e01d01c01b00a009008007006005004003002001000 0x7121414712141371214127b20010762000f762000e802320d802640c802640b802500a801c404801c4018025a008023c048023c08802780a8023c018023c008027811622281462228136222812801881176200106c2000f6c2000e801b00d801600c801600b801380a8021e058027803ad1c414ad1c413ad1c4128f200109e2000f9e2000e801e20d801c40c801c40b801e205801880380188028016a0080278028023c09802f007803e014803e013803e0128027810802f00f802f00e712000d622000c622000b622000a8023c098f20008802f00780110068f200048f200016220000802f0068023c0d802780c802780b803e014803e013803e0128027810802f00f802f00e 0x1000600060006040604060400040100060400 [0, 3, 3, 6, 9, 11, 13, 15, 17, 19, 20, 21, 22, 23, 24, 25]
def HCB0_1 : Blk := mkBlk 11 1 57 55 0x21d4acb0765ba010173873341f8008c40707baecd0041f7410845078020a500c3460140105a3d1bb71391076e1c773684da042ffc72db36c11204d2a6bae5cee0fbe66b1b6a49f289c8007131796242f04908ac49201ed5cbb5ff9f38102a11a66b95e007e47f9b038e600441003195ff778208ae866afa2880fc396e269a13107e21ae2ad0d28c473335268c19ab1f2aa1dfcb0c871676ec08bf7dba07c10ebdb23ce944160b46315f72e22028757d6a4920f7a7b30f96b1b07eff7092141ae44438396ee39d95166b24f4fa71280fffb5de98912b88348bcf2ce36003f6773b3682440202aa46c45cfa010fba6d4831b44081bf907a4109d03df2b339aafcc62056f078575ed14fbdbfa184d7b1185bc1ac4d8fe003cee0266ca76201f304e9c4c90180f91eb80781e0947efc3ae60852e83d483ffa4d0899208be42b38f9ebb0727886f4765007e2e9225ae65bc413ce0ce704689209e48da58717a4ef35116d42c3fc8107806cb2afbc4bc6bcc074bc7020b306533ea616cfe2b83b78ff6657debcbf72206d04053309abf50a420c616ab07f7f0107498ea71d7e298060c5cd8cd948c2213a862ddf872001becaadcabb0f757ae90cab88081805bc3b3b5006485755bf90da4dc27175d414a442fd847f4cc2bd5f 0x2008b32f6985803f0f5ce617fc406fbbd6ede73000f7c81773619001ffc996cbcf50045d8a92bb997b08f422f68685b80f038c37fb63e41fb72a1f63224d3d9f527590bea672fbdebc279c3103c33756942601cb42860d26fc03ec923371460007f6f471e17d800e821e6b6e6b581cb0396b8e3fe0414ee5ad2637d87eda1f23a8573118387f25a11d620bfff7b903d886eef6969d0728080a9e9f58ebaf10fa6d6e6060c22409b3c43fd5b036b128a753ff807eb886ed06e840fe7b2aded8d330e5eb709f3e6183ea2fcd17fa340808bb7f4a63000f972258cd198020d3640ed974203cad4b9c7754c083ce6fb5912e810ceeb0c5e61b0200f4b03a711f34204a093e2a006847de02cda7801257709150c2a0214f15f4da41203f6cc7c12e4394838500a11a9030f256a87fb8362a04cbb66f65bebd1acefdf6f60c07e9946400fad71058ff8479e2b71edf7e4dd59f0e3e68f9e086985484df263aa4404142a0e9802047020ff0013d85a0a4185091b155da677934bb17e900105971a96c71da23a851651b90603b394a61de766b74eb79e82a1362f5baa7356b619e0c0427c6165f03c43e8387774277d249b14c6190fde488900c90e420892fd307e7f2468a881c1f4377 53 0x217612e0669eed1af8e74f551807afc5a894800ec3b524a0e13a060f9d968d08507204d83f6623b3784ebe0d126d5c54681a4e5e20a2134a5097377502af6a95bfc5d8b8bebff70b9c43ec19ecdd1355f441388f48e8af31b9480ea00a78298827d6a88c3d833ab35f0a5ef77aafeace56f173c22fce46a73d7dd67f296c49b8c26d66b94de173ba4235e735e77ae7505bbe776998e66910ac3d8ed2be7f91a9e72f4fbfd62ac833a807c2a8d799d5886418924590047580c6dc918c1a14942f8f1dd6a29affee8b9a22de4b72d3b398d4835bb1e0e06452110529063bf91370f608dd41f012589b3e23b2395c66b208b1537d0d26b01b6c4f47762795e5bfe864526c55ec5860a971e0579de18ac974e45ba8af0472b8915a5f7781f63e93d4823c18de34a875656780d61430fb6ba71e73f4f921a1591c63e1f0bb56b8dfb37eaf6efd2cfcfe9a1dab356914c221b589e8e1cc7d31d8062263cfc49cade4f0fe99f86dbe8b7e3968eda9c444519578a45be8677f81ada43b00d3dacbad8267e7d2277f2fc8f5c333643aa77ab62bf0a319cf7c2ec570d0bf01bf7f8f0e0babfaaf8d63dcf81fca8fa5ad243a63a33789f932149fe 9 0xb00a009008007006005004003002001000 0x2012808805e006017800800400e01f002805e016017804807c02a01f009807c01e01f006 0x404040001000400 [0, 2, 2, 4, 6, 7, 8, 9, 10, 11, 11, 11, 11, 11, 11, 11]
def HCB0_2 : Blk := mkBlk 30 2 60 58 0x80f1eadfd670b0080031e7b39d0e007f82a4fa18945007ffc0c9ccc67900801254ffd8a02ff8103f5d08884f6780a205f619ef5807ff4ec577daa9007fcdc407dede2627fe6883788af86e7ee0d0e7e1ac8d47ee1dd37e25c4767f858140aca8bc67f594fdb34924be803d1b43e968b8e802e9feb9bd39288001543d8e3192c7fc6166993e0532800603b98c9bd08801241f323aa59a80454e96c30ebbc80dca680ca4c5d07f4c04fff35f2c480667a43f33bbb07ee6346354488ac7fa10d83e35d02682169cdeeb4ecbc7fc96417a3641948047d766b1f107c80b1ad29857a0f080b77a0a5b125607fee29fdcf202807fb7973a3a1ca8080fd9efac98378c801546ea403fc287ff3ad8d7f57cae7fb7120604a21ee8067d4d385fe3497f18796464d1efb7ee5614a7cf55cd7e2adfd5b9324dc804cb1b7d3af0d07f5b67422e660c87fd5771df4904ee8009444ebba47c07fb34dfba67dd3c800f06f38831da880014c53be3016080114e5b51d251c7f32949ab3941387eb9afa0214886881827cee1a3eacc813906cb4d0b866809fd07ba789e02806ad874296d5707f26b79a01a9a1080097782ec3668880380608e7e27f67e439e4a8a80798814eb27c4ed8f007f7131d547cf5f3809d503d408f64580769eb2b63ca6880513b5fb9bb800802405041461a807fd0312f273703d805cd75fcd317987e4c16f2b53782a7eb2f527c29cb04801f6250daa7dda7f2d529b7e2c4d07ff3c514c01deec7f56c352c8f99c8800c4ae623bf23880741da23fe69067f21301a6b611b88035c1efbb09048805f44a49bcf2548024ed1a164f7587ffb6cf6287cee27f8ec2c53be6caa805b12aa0f816d87fc33eb3838eea47d2c50c931da6f280880d7a051610a804ff5d36c26cde815b7f38e24c86c8020bcf61e89ba680d586374a87a5c8039fa1eb83d774804f843be324a6a7fe65a954ce92aa7f9818a0ee31fcb7f7059b8d2c27887f4dfd27ddb57e17fb65c63dad1d587d7b32f1d19cfb87f7e428df19c43e7fcab38105afc5e8054723ffb22f908043723e36846f07f5ceef69d4a6d080c13339109cf347fb0f1ad20ccac8805c75f8e41bcb080130645e0d5c4880a37f2754291a07fd3d704af651747f5e0d80c60e9a08004654a7d1499a81001cb12a534d98044b567231a7b47fbda362b5953d07fbd3ad17a8ce62823c2f1172f30427dbf8f6b7bfdbf0805b8836420066580c725eefdb8b107fb37a2bbca937d7febd917b7ff3547f6465d0396b8897f43134f47e1e338125b0f8a85e11f800c7670e46565f7fc211bdf3a21717f92a03398a5f0580b0fd1514d26b8800b8b139b5a54c80c5edb8d40b84c7fbf61a2013efd081c95d6ca52cbf7815f1e48018310e7f64154156640407d4a23e26c38bcb8039a93efd455998061e2717552d0b7dcae4e6a8a13d480c469253ab27ca7f42b42b4f265dc7d7eea74a57bd2e823c32894ff63dc8045f37586829008000b495c48ca5b8085fc5ad1e2cc380a83858959a45d7ffe2f2fd86d317801ca2fcf86f5e17e7d44f8776c5fd7f94c9fee44ee5f802baabf667ddb0805b4a42cf180307f3cefe78e92da07fe1cc448d298b87f3da49a68031a68031dd90d7595a47e1c10c4c64c8177ea4a004543c4d8809fb3be2e1ab40829d7a7dfe0c41b7f988d72a82690f7fa832e1780e90d825962042f00d837efd14b49cc175e80c120dc5aeabf082bec45328ea1e480ab5b3b15cfd398052b17146addb27f78cdf7e059e7680558de9fc26a7f801861023d7152b81277a3123d5b418167ec177ddfe1a80f410ce7fca2607fba53e950f00407fdef2ae9fb2f97803d6d572dfe3387fd42c21fe2b5af80357446efb4b607ff0ff74dbb5c587fb858eeb8382867fba11d971a54047ee1f13770671b47f9a01fcbea4c807fa3f34184c90ac80a72b7a5ca31237f67412c2b878447fbc1c9d992e2847fc8e3264a89f1e7e33321633d77ed80e919fc6b49cab7fa1ed1be72114f7fcde55c2f701588116dd6b5589add804bf1a23db4f23801eaab64f62e3481d8e477e96077a7feaad78734b32e8002376a3f37c7080271bb4572ec867f65415e6829b508071f489b8a6d587fdf4c4d7bc91507f781347c5faf9a7eeb1d25c8325887f9bf9461dd8f987ff37e9bf1874c07fe4b5a6928b83080a82bcfd476fa87f3d44bf156f3567fa2e1c4e0159b87fddd3be460fc5c7dc1cb76220197881e2f96e221d21d808f6e405b9a9f08080448833a3e108175ad15c90bc6e80ad0dc7cc1faaa7e5093d51a675cf804cc373a0d71cb803dfc73c9f674e7fe30f53004ee9a805814b8f0737ba7ef54caccf6f6f680562f611bfd8c27f9739e9687a29f7f88ac7620507ac806da33dd676f6e7f7032ef366e2407f788e1589f5e487f2929a31fd51888094a7de660e9ca8071e1f5a1c049d7f350974e4f62318479b6bf473238180d4a7ac95ce13381cea1552a62a408096049b6cac1de7ed086c474f19767f8354d312a692f7fdf5ca5cbe63f08026f298f7692907fff0f7f8c92a5880510c66d92531c7f4c7bb6f27b9587fbb2c0775e258b7fa20647cc610c780123a9b705d0e4801378201796d18805cd360b14982e7f6be256a0a63127f508b119e8eed880bd24f28f9f5217f84578a3b9c2ee7ef9e5b9932f49f849f73724f562e08362cc5cfb440aa7e406ee5b1a49407eafbfa1927fd627ecda47fc138130804c2345844fba87fbc8e1c34175ee7fad0f82f7cc7aa7fe6b328cac2ac47fd3fcda6587cd47fb5fd24dc91e347d11770cc4052487fa6081993feda881b9c072e4e8cb082b0e3c77c2857a80155611aa0c3c77f30f582bc6ec7b7fc6a7a5e4fdc1f8085d88142206307fc0fa8655d4ee0822194367c9664d81f34215d1d09f27f443d1e9b9bf647fcdb3f661d656a808518e4b09448e7fe5ab90f85d99d7fa9ce22e8d6d038021ad201f7af687f9d81727b165877fbcc605f70fad081aa386c0ff77b08119eaaeed6e266800e3c486894d907e958e5ee0619027ed41de5bec5c4c7e83549ef2cdcbe812abeebdcc135480085ecb0d056107ff8b26196936f083c7ea5767cdd0684cb5e5ea9ce7cc7fab2b8267670a67fe04e468ef55d47f77922637e13f07fb872aa24be14780812a39afc277a7fbaa19703a2f09807d3d4c1d10fd0820e30f4aef9dfd8043207678c41207f99bb091a9cc587d92222c458f9c08040dd42ad63a0f7f85d6ca4bfc2db7dcc6e88128c15c8084c07fb8d5b6080b301e98c1717a805c4bfe68e264483cd879952bb4377f76d1dd4822b747fee61b22cb033c7ff77daa1a595e07fab7b2923d6f6b82363830cf7e8b87fab996acfd2ac5806e579c430d9fd7ff467fa20ef6487f331d625c8c3de80a627165c431a87f9f02d11cce7a3823b0880d920c51809f92bea91dcbe7ef50dff9e47e0a816d8f27bf0065871bb12a6f739fc68027b398f48413080409222007faf37fdb64aeeaa5a297fdfc2af9f92c137f6a5504a0c02287fb88de112db8947f75ce1cb54e0f67f985a8a503c5a88051df969e0c61a804609f79b421b27f1ecc8eb90e9227f0204bb3eca9e7809b017f3ea656a7fa5cad723fbc0080278659ab221b48271e6bb187dbdc806eb8dfaab97787fd6b4986f6b6b97fdf5e082b353f67f892f9bc1a0bfc7ff0a5bcbaf19dc7f9f96cfbf6d88a800a89bea836bd27ff6ec6a2df5ffe80f64e2d1acf4d0802d9011db65c9b7fdb33db9d3fe70805b0052f7b0aae7eedd42769fb73c7ff8f6fbf453398814cbf2a22511b780dad6764cb09d4805751345cefc347ffe36559b4c7307f979bd99516eac7fd2cf9790a0984809118a408aaa1a7fe8885f3570c9c7fb3e7fd919c2ae7f580232491d7ce80276953203c70b802dca6e4a8a9a77fe9401c2da379e7f8713db0b022aa7f581b4b7c1996e80d8001dec6398c7ecef1ef5a97b6c7fd0d9d570796ae7f1d626364c4e987f8ed1c47c36dca80709d7586bdcdc7fcd8e1e0b7d2647feac6959a15f807f1982db3fe62f27e6df384d2fabd2807f7a314bfbfe2801738d7823ad2c8203920d1c8aaf483de44418d4651a8055deb0f4a855a81a1a3aeaf1d436814733bb406cd857f0b62623e615357e4d28251247bce7f7674aa615406481789e39ffe3eb281afd3566c4b78b7f5f2dd87bda8427fec3a2be2974aa754b176ce5cfbfd811884aec81cfbc803c004b5aaa9e77efd846ba01b15a808c691781ba02e7f25818e80f69d68054d40b2f74f588063ec7e1561be37fd92ebbd418bb08076a8f82f461e9805bebbe4ccba867f4dbfc41c0ceec8872c8e19b030bd7fb6cadb66d4d1a7fb61565a61b955778fb2d9e68f32d7eab6e30327838e80a263bc5c5459a823356a43578b5680cb224808b08d67eb8941617a2b4f7feca38808e763583504b0e24b8c197e5f5c4fbf096a17d8add74134b4bd8107b15176010ad7f38e765aa0165d7e5bb006df3f58d80c91d4cf62e5717f609bc77f9459080a9e0610e37afb83cd3c876ae68487d5ff7388ca52608080df5c12d765b7eb75387cb0d9ab7fdff4d503e1fa181504b0068ba69a7eea6d3dd09a39482d607bdaa3f1398b386c1fcdb87927e8926acee138e380d8fb54c10b38581271a342c15c0f7e097753f714a83839830fd9cb4e187e7e79f40593017827c3ba66522cac7ffd9ab046a38c17be0e442e061a217f59f26b23bdddf7f626e4471627587e50c5767db7c6785001295b0466997e4e810591970cf7fcbd5acf641b5e80483bb56b3511173f5d5f9dfc997c9730aae936dc54a7a95581e5eedbbd8325be635132a63853954e8f945c2c81f5bdf96690b4b7c4c2c9742d6cf183225997414303f82cd39137ac19237ace6ef61464397c73af2ef2038cb0 0x1ffcfdc545163007fda575ef81c881ff016dd3bdb5007ffec018ae47601fa5e89222dfb697f8ebfa802b0245feae41711b1c007ff063aa7944801fe9540ddad11ce802c5b5c848421a03c70cd1b5aca681bb03db0abbaea0301543c82b91282b5d851a36dfd9fea0e00f521a328030a901ddcb8a1fdd21629ddb7887fc95126c3a242a01631c02a5e678801355252e6abb1fda4e4af543aa47e36d8f268d486201c4d761a3eb4480fcb2cea4e236203307d573049d880f8611a00bebea08c6983d970e107eca5556fbc425201d5237238daf88067aedeadd1489fea0d8366e66508001274bade5801fff9dfa6f2a3807df84580b3be4a200a04f3810ae247fe250b669c4d920330792a94f3647f8fad23b6c670605e071b76290b18275a2758086cf206a10ffad7ae7c809e68c42dc8ca206a0378412d676804ad47bbe4e6ea0030e4ff726450804d424ebcbf961fe56b5e47340e48047f2c9e6c76b200d124159dba9c80dec5a4924c23202264030bd6a307e005126b781679fbfd811fdaa6e47ec9a9ecc169aaa027d18df73838e8207e97b41dd361fd45aaf59ab374809989c2dd3f5e9f76a497458eeea800b1cae608940200e2f09747bbfa8033dd8acd201ddf7dae57795bd147f79977f75a3c01ff62bd5d0ec780812ba37ef5be095fb6807eb923e87826f3e3459049a20af50284efebac82302e9260943d9f8f7382ff17190801ed22bf86a532035f90ae745d1480470e9b00ec8b2013726bcc5a4b67e93b8a7e2f0fd1fef604c00859047f2dd6e87a4b3a1fe91632c879de880236e7250a26e1fd180d255d37b481429e0ca7dde61ffe81aac62eb547ba573aeb41ea5602ea70547004ca7f561b92b0ff9720bf6c6b6f6bff081460b2656524f9fb8b2a93fecb147f43a302eb744e1fc7153197b55f2803db6766b5e1ca0277e893ad28f481f725a1a52d59e07499fd733c12881618b13dea80e201bff419e0c08081799a1fb20c029ffac3a19aed9967f33dae8843f552001158a9c6b4f8809ce17cda266d20116a061aae100801293a9da40b3200be9854cebb6081dae6a6eba29e1fb10196a2afe847ef1de6fb238c12022766639b9e788055269ba1a09ba04db72a2c2e66a800dc8cdf52c941fa1389dfbb92a4803ccfa2561fa2a1067b933d7da727c5ca60e8577aa1fd037be020ab9b7f8db22b8a53a7600d745ebf40fae7ee3aed6c9e588a00530a90c87e317f2ef97da2cde3a0df147fd25819680208d74c2470e1fb7cec387e93057f611187e53cb1e0143aed449f2b07fbdba5235745a2085f80855a1960802152340b267220dea4fe02a77c1823e2e343759799fe286f0a9bb5f079e7caa4de9c99a05a4d831aa3de981829ba045aa789ed597db911697e8234c979c491a6df8b53f8af8f29c7b15967e93dd10e1067d204f9f02b7fa6af1b449552dfc54e15a37e75d7f6bc959851a782006f790d92c48c80d77710944e3b607096d8b22488a7cfcaca38fd1e86016e6f1dbe65b6814170a119b020a0301f3c6c375267fd09e0c7f3e5e2018e96a1ca67607de1b7a6243be15ffedc196ac16807c3f8fef1b92a55f6eb18659045e8806eba3473c80c2173a8847f8c39a7f0f4d8de2cc955fbc77aae9092b2848f4ea70845925f716dcf565bfed81cb7e9d84093e21409ab6295e1d2808c5a8507564a1fc80449fe825d080cb1da7cfb6cfdf90021dc96b3797d2eea5a2007749f956857979d3c77e43eafd118181a022ce76f2221ca7fef699f7551f5201502d613a90be7f53490d289dfa2010322a3168d747fbc3f216d5a1c2020161ddeb7ca080dc8672cb9a61a02557df1fa0b9c80a3eb608794a82056393c50b86e880c0b41113e643203e4fff7a591df7f357ec2053449a00abea3c4c48d48159d344b57c011f516ec811b8cda8100d6fdb9c1ee1fcea43e0bac2d77eb3e4592e65c45f9cd47705bc7457dda492fd48256a002d2c95f505117d683bd7957a0d5ff9c23b718416c7fb6a2812c068a20070ddd1d775a17ffd963bca543f2031bc9566c9808801ab3ef9a0a7020a2d9b3e018cac820de7b20e46981fe7dd39d3970787f1369ee8a2d0b200e1b9171647688157eaf74a2ed95ff9bf1390191d480c180ec9baa5d203975ae784b0a27c2e5ded2178942043f3b23ba379b7f4fd52b5d9963a0193f54330db2d7dc9986a407c529fd236787c275a87dadac2808e7011fe1c66610c24207fa15ddb6962e89fefdf73a2ceeb68026996d9e5db81fc698ecd1463a58047937421948d6023acfc6c138f7806ea77abec6dc605950e289dbe3380696948181a7fa01f3ef626f8ed87f5768a22aa8a79ffc7c7bbdf28ef80a8c8d22382e11fd7247b1604f18878befe538702ee158de8e6a9c9727e817c5a0f59ffdfe1789a58b305c7e162c64de16165fb4b200bd6dd6d80a8b32446ccd520072392dd0c8608048fb78fb7f8b1ff6ade998e00447e740484f641101fd07004ed00deb7e4c6b4d5c64a69fd002e823917e981f9d3175534d36084b0022ad34cc7fe7dd63fa548bdfb4e31cf1580378304b247685fe3204bf60129b7390800bb0c1b7b24f221e8445f8f6d988381a685eba0351f86b4319bacc107f46ff6930654b1fa5a8de260ac3880397b4bf6e5a2a01a993d503d03680cd8abca92ae1a02b26d3005f2977f2a8d2f4f3f9a1ffc54344b162cc7b1d61607257981fff1b0bbce17f87fc6dcda8b4fc520dc7feeef1e7427fa979e3827e35df9fe26f5759ccf82085a9cb02e44a01c04e215286507e91c006e69f50213b28d02df7b52858ea304efc25a1f6b13992a7e69c7e668dacad7c681fe8d826052860980479311bf015e601bebedf8e4ee2806b56cd10f92a1fe6f6651bbbf11805eddc7d6069ea0ccd9382603c287f99db3ef7f0371fd62ef4a95a3007ca1ec5a36656ba0700cddaca60f37ed19466409548a014dd8f412d9ca7f2a0fd299e7461fd8a4c147e9a68866f0e4a784fc1e2891d6f3c3edf17dbf89edc0e36aa01e6aa5909b960809e55c0cebee29ffabfe279506b17ff4f90f3ceab35fe7c980a8e424580b8041ce3c075a0caf43f25024a17e0fef9ca1e1261fd234cc02559187cbbf99bdddcc8a04a206d426c33a7f503213e1500a1f2466a6281d0687f56a31d07acaaa07feb74e612dc6810eada7fdb371a25ff7a210e81297f6bf4cd1645772008e940d27557180497df8dff7e01fb2c0fef1b9f1f84134257afc6c59ff72c296c6365a7f491666bde5dea0193a0d5f5e0f07ef1a0afabb3baa02f48a25d5302e80d2247ea0a8cee147dc5b8bf42f87eda160a1ea4ce9fda79a201092f67ff7e58098bb59597e1e63e1d3ef080e9ea5c8d2e9120095a6bded5d5d7fe7a3360dfb5660336ebce07add27eeb1603b98be41ffd6c9e1d526407f7049e76d5adb1ffef74efcef2c87ffe0a3a60eb01204eb6757f9ed748170bc528edbafdfb8bf9111ae8f680f7ae8d8f43011fe725ee9ea9b5680758980ea3d05a11d0186367f8d27ff4953bad4275200149a78ee5bd3805519139a85a49fd85dabab049367fc18e48a8fd0a1fe826756a8e83e7f8167fa06dbb91ff7ed16efa56a2805e3d20e0cdce1fc6a8b2e72ac1b7f90b8bfdec669607c8bce00ef28e8103d71e494a55a01fd50f158ec74825a6e67657a9f9fddd28e85628f87f3900b61deb2fe0402075e3612287fd89cc484b5e6203994d23ae327a80cf65468abc641fc4eef17f8877c7f36616dafec0d206bb0d74c027c68087d24cfe2c349f354db42e33df8810903c612352e9ffc99b2b36ebc87e5cdb91e9335020137dbd9de20947ec2205e759f8a201a25a4a384c427f4520c5a4c55e200ed180a5a9b8a809c9f47cf10d7a03e2a51aa7ea5e81521eeac9ab971fbf7c7a49c19ab7e551c36973a595ffe8666e6707007f8eecd61d940c20f825cbd50254586e46b658b4a8aa00e6762f7ebdc7831b246e487c71a05bd049eb0bc5b7ee77a924380d55f2d712093bae518044c3d06df5dc20b10ace81ee5928338899481dfb5dff173ad596980780584532b48f079b3c9e53e6aa39b81a47811aa5ef120325b66714428b7ead67a646e651a04ff03fca4305f8045510f0a93839fcf6f5d33077a4804b1162ee379b201fb37a3cf54197f80cb4c146a2f1ffbd358bb0ff0b7ebb2602cd3d5f642bd78f3a0b6a181a32d3fade4465fcaf5d2931ad4472f837542e7658df847317c30a65f811cf5ec52e9b92170730b39b11668148018d9437b05f830086d2667a480a7cf4c33ab08e20008a3864d5e87ccac436ab46fe1f5bcd8fe0b79c780dc2a0b683aa3df9fcb41a26f49e7ed9ba1eaf4ca9dffda0a8fb64fb87d5064f2104a76e06000a01853c6487f6f6fe3c8bf69f45908841916c6810b3b517d512a5f78ca3f7174ae07fedaed1f21b952088c823c1d1a577d4d7b23a049b4e14beaf555646219687c0886b571e1fd40cd11c13a3981ed82f01a537f60a546127c914817b6b3199f8942160eab8ef4e111727d417047071c99603857e263a54327e90d98a5490c65e49f1df6d0b45382d79239de822ca04a958122ffa5b7c9156cc3c96a0a1c56edf8915d217c943d3910d1f32023ae84657f92680e886babebb025a7ce5848a2d7d9aa02c9da1d81761d5aa80cadb4cfd8376d94f2f7f28e24c8b0635c03e08842b11727a164df137594e261a8685300555531b89a1db836008a6689767578055e80763fbddcde2b05ae8 55 0x405bc28577a6c37fb1368c65a61aff516be363d6ddfe48463c6b97bbfc7a021b0b6a78044e74b7329cb002bfe5ee99231ff2f7ef063c0a40316024da4b1c7f6f1ed38beefcfb8e068839ff5e03d33f77820f8403a768efd00268347f6625136dafef520a25d733e0af89aa5be423be9c1d73181df17ebe689d4f87ef0057f75950371e02771483effe2bfbfa4fb16f7467fb74b68457d9cfd2029bd228606041d642b6f5de40533e09aba32181ca773520ad3104a2cc4d28adfdf61a013f1ffccc0f96866711cf3809e27ecc1b05301689122900185fe4427ad5f2dbc024c33540b3187fc48cbf2cf3710110b3d693814dfba844cbac39f402aa9b86d65338015fdf037bdd101930789a52b9a031306249c2babf0495ef75e8b881e31ef2e636b6fadbd4ccc2462e014195113e10bc07870b812e4a27f8d73f617dcfafde35d539ce02602e5ab387bbdd3fcadf02edf146805a164047bf8cfee54c55c7a48a0817e440c44c8c057cc5ff476f680b9024f42d9150240344de2caaa03e0b3a40ea3ec0371cb4fbf191811589307e5c40fc0f2e422a85b6044bfc85346113fccadd96c561f7f89d45a043be300f015cd51021203cf775234bc13fd530259a2c597f8d2736113130fec90abe7c1979fdaf3e2ac0b61c033097c9c6251807c83b0bb04acfb69ccf3615b9a03e4dba923b8a3f14a0a4ff16ae81be45750f161f030424175cb2bdf989486eccdecbfe80a6dcc33c380f6ea2eb8f0defea0de9eddeb2e0161a339a38503ef1667fb1a9c58186e051d29c8b014b6a2518dc69ef9890b412d57c2e6529f428a468088be9f384b3104110d3956b44e02e60a857de5c3ffbd2459905637e9481bdf3c4caffde97d3d40c75ffe6470996058bff1415daa605a8056e9c8e86bf10037ad1bff97c9febd1049ded9fbe64b2fd2d782a811a9e8fc87fc70041d9c2a51441fa027426e342b40a3111dd11809815d0b5deefe6b01cd3f34810372003c6ef13ffc2c04d11c9ff758980f8edda28432cfcc774a8776b3a031d18c9d244a403f83cfc80145805ccb1a3358ef00fc91f69fa0d9f060eb4801195be3be78933fe6c7fea0059f63ee101ff416656f311ef537de060e2d4069c2f6f6d63a7f9f15288dc5d0fe90f9de6b5a2606655814afe443f4b2d88b3186c7d399f97ac340d0bf440a0f6fbc5f9fbaf61a8339bfd7e045406edb7d39ca5f7d76f90569d129f69c620afe2261d0c163f1db0fc0bbf7b7ed88e2f869edcf881818a83e231ff990278c366e3cf21240c5f368780993557721bb05cbc365f06735fee6953def8313efda67472281c8241bae9016370f22a2771499489f1e6369d2999c42290db07fab4c7f23a3279cccfb009f0eb4d3530a030e432857502bf39bc3ff39c1e7ea73536b0f2b902f4d6f50b6d2de5aff4417018bc067976d4002567f8c67058f3dc104ce8931501afdf591f3ed8c48d3e6177a5781ac3819d7d2348b71d02163bf587dfae045afa8b1a36b3fa98c891215bf874fac3ce795490e94f1dd019a15f7eb0cd121a11c0e19f4d17f7eb800a94ed5e6c68f8703fce2b87621bf0f495495c6c1dc6d50b3dd9d818253bb95f78100e9bff850ee7e05aa15e5ecb3e3f1cdb85dea59e7dc27a697b9581048a0aae09cec5ff241cd90b464c0948ea13917b97e03722da48045042761765970f5f28f1c26ddf04c085a2b1a654477e58f16e40404702ae7f9a33c5fe0219a670d66e5c0c32bfc6180177ed9340f15ee88fed3012b86cd02013ba191d0e9c41345572b173277f8f567f3ec9f902b6c44dbbcbf603c81351d5ef73ee25c6ddf25af82a6af0efd9bf0fa630222de3f11f84b46939bff3400b77710886917dcf4190f1a46cfdff7ab965cd6202e61c2b240a1c1b077d97f5f967f027f3c30573b05152227682419eeed4f4534b59c09b460093f2427e470ba35a50b8fe7de60b467fae04c786b7e264cbf0e72ff0c00a67e6f031c6976ab0258c3afa7c4d209314a6b011864098a0b749146081b842cb5e211b004891d30e35a9f43f29bcbdad1c2763df432a4647e1e3595b7968b023fd858a8b281fd1f0823d7e3c409c97f4cd0733785d46af2cd2aafea7f0043320e5f9210559534f53f8a510c7dae7f81f4a1bca7eaf2fd0ca34022553e0da00d1a489464086c79d5c9ff181a9091c9196b7039896dd6db39a03f446a641cf44095292ee910e480b9fadb76098501cff00d9fc6c60032af0248eb5bf2f9ba1c038dd85d5dafb59b7051447fab2eeabcdfc4c8dbd2df9abf49be1108a534805855cd3f940f05af4e9a166645f825d0ed9b0f1bf73aec2d2692581c85af1ee29e308fdd1154f881e09ca13bb6016dbe792cde15ba7282a9631689381704ad704bab439e0c7671a299ace41faaa3d6589db7fe1255540fbbf02240a293c2af20168841f120983e8a4bed46c8487f04d3145eeced0c910feaa38376156057af52d453d1d46292ef2a68157c404215e0afbe50ba3df0ab20aff6695e1881be0744b2f1c7b2854e90bcdb7a34fdd7dd8398e39203314a8c0accabf13e07f1e962679f389e0e74032ff4b0b4cf754220217ef209e943c61345f0d03f7d7ff76f449d0bc6f905f167c0ab76093e2c62cd3ca3fe8b2d19d875d7dcbf7cc8900f5068e5c33da7ad2214678f3d7e0cbbc08a1f38c27b80d40f03ac81a0fca3f51da4c74dfb88d9b5cf5d03f934ad6bc014381c85bd5bd48af01c11a03b940360bbec8cdc640bc28d8086e15c6880d4d920b5488b0424ce61d7c389e0f03573b4637be1ab536acc83d7d3a0727917a8cf8e0b0fd8014ddf176a55af5fd2c047e5467b23b384f3a19d831b4f20eead2d45c481ef0e438a59fe5bf89dcefd5b3d08359037f9cb856f9d8159010a979f7bac470ed6b9be82beffddb1f2803837b160b4c0f4ca9e9a2fb62df1f805f4ab965be7e8ee23239257467e0bb88ef5b01a073c3907715f60d3abc4958ac0d1d0e5a3a2e48a8fb9a48e44630c280d786bb3ce028e07ea7d64944ae50afe97e127c90a8925501ff0cb72fd396ab49ec910612c48f5bfaac93d6566fb7f2572608783f8fb58741455b0da03bae2bca4dc94076ca1f396bb580ceb318614b1302520d624af07df55572ca1c4574049d26cebcc867f82e06f8de47cf69b38ca922ca5f6a7bf8aedfc8b6540426def86081e474cdfee01d032dde3fe3d92e01c0a313af2893f1f40f017f3a97f61059032cb8afd1e97fbf69fddffc5632aec902bfbfca9c419ae581e8ab50e02b3f0164a819890d4df967c2e9e10d8bed769d348b4217f347dc3a6e59efeac5d714881660a01b8c0e3e1641a7eb1041cd2b8370fab647e8c4ffad4067e01b05fb1c4821a332fbf6d50bcb80e627f6181e3c867b101ce813fec9e7a0055c6fc45e6740529bc072bcd0814b9e2b301faafe836d85070b12029146e1f04aebfed58732ee3787e97b4d90d3ed902dccc6c4f1b56070579c38081dc1cb360372b15b81dd9a43c19ac30230737760d429f7c1561662c71c00570143bdc108073090c2dfb6afb813f337ea96dfd5f78a769d70c0100c7ef5fd408051e1e375b5bafc99d80329c6ea008fba25dbdf6bf0104a1560b1e7ef20c7f82d8e706164edd2d7801ef374e9949c77c03656532936287f872785ab6f16feb254510fe6da09664fb832f9ec0614d0218cd717f54b230171cbefa342a6c999a2df57320f637ed0c1569d7631a059807eaf5c1c5b89059ceee802a7aa2903155a6c74bc1a7e9089049ad7b4ef21b60e464fff9e078c0b03de842da1da60f03dd31b14b30ae17f5ed8411f897afa746e883a10f611e325a561e9b3c9cd44336b5267b464c376e8256e3548eb17a7e562556c9cf1c544bf49b1626219c27e4d85154bcf0505ed6a66d145bdfb6eec7425c97c106efbff62c8280fa8f4124fca907403b5769b29a0a8ebdf26dbe5c05a0f6fe200b67f0e79a9d714ad0ca065f95fae5dfc51934a10a1a3e80c1db3e240c62b12a62434f62f9e226a5fbca960dfaf7499dfe345e92b9a3ba5377cc80941ad22ecf0ddca9f18ba6e00c7df1da6de1430efdcca43915705390c349fe52fb50e524e6e5b208b7ec4461ac6bd3c25bb35d878766cf039932c8af367c2971cef6de6113fe3f915f40810cd858b6178fe6eb7b16e28d046c90a16d4e9a297de0c1382e1bc608ee23b0ceb8663ad833a065704cf8166428fdde414378859315c1ecb9459828429ef587c8cfdf70e59ce1f097926221f513a3d48c53eb09de8b0ce9b81b3f56500812322e9535409b825f7d68e30d8ab5c37ea52920cf087a2c6c656dcae2ef0f7a3eafd6a215c02ba63cf16bfa0bf63e527787d94e39f73006922319cbaa28fb601771b54d635940cfb594bcd01e7cba9e0dc0c8e0df4afcf9a581de789753278243e2b8b5a5649d25f92d95db47b2cd70de9c7f12df8d22a151bffe2cabb76e157bcb1b91840ccda1395daf27bd6a44dd06e5e3bcacc8675abefad48e48e20f6 9 0x7d07107006f06204a04303503403302c01a01901801701601501401301201101000f00e00d00c00b00a009008007006005004003002001000 0x200e819803a06200dc09803702200dc07803701a00c405803101200f403803700a00dc01803d002013c05804300d88c41a803106200c411623103e793c0e9e31035893c0c803102600c408803101e00c406803101600c4047a3d075e8f41c7a3d06e61301a8037066011818803a04e00e812804c04600f410864f03de8c40e7a4f03618c40c744002e31000a8043026010c08804301e010c06803d00e00d002803400600f400624f07588c41c803106588c417624f05a008813802204a30d01d8c52071b90c1b6e4306a0118198037062193c178631059d100157440052011813804604a00d0118034042013c04804300278c41d9e4f072793c179e3105a00c410803100a00c401744c075d0b81c923d06e48f41a7a3105de93c168c40056310014803a04e00e812803d046013010803a02600e808803a01e00e806804900a012401804f066013c18804f026013c06804f00a013c08804f01e013c01807c03e01f00c805e02e01f00e807c03601780a805e04e017812804f046013c10807c07601f01c807c06e01f01a807c05e01f016805e056017814 0xa000a000a000a000a000c00100c00100c00100c00100c00100c0a000c0d0a00100c0a00 [0, 4, 4, 8, 12, 15, 18, 21, 24, 26, 28, 30, 32, 34, 36, 37]
def HCB0_3 : Blk := mkBlk 10 3 57 56 0x442d1ccf0220c0208befe0bd71b00feb862cb2910007ed20efaff4b803c6580d3c307611f4d36064313c610d703278b781808678b8bc5bfb5a42f2ec4da3308ba1c3f8df059996120b1fbfb0ac9808a3a1d9d452faa3ea2c0243377c01fe923efb3ff410fb3b5d6a688b2c7c117ea6f350113ede31f9fcf19f1f4915826586cdce6ab5bc676fd148d1d69f3c92d903fe812e99f0b8021ef06988da600101a6202b2fc0e07d3bfcade2399ec1786ff0fe568ca1ba929c6288dbb14919c2eb2b3cc82ebe91a5515d03d3dbcec63d0601df8da8204d221100b73838a265c07b29c9d643208c440c7f0925d2abe168468a225b4a146a16b04c42d208cfe64b62f15c23cdf63438ceb685f86854d4503b6102f95952b817977afda0aad2168853ad1b760b0ae31f41375e20a8a1506c407dfffca2079a2e9ee0cdc382747f5f303ec161f08c8057eee4e0fd8a76a389b150821e4719bba2a6be2a7889a7d4ed60dcef5dc1005c10800e1f6ef80c37c4a95cd1a1c3d5ffccc7eae902c2380b60546a2fd5d3614b1f64e15c 0x7e99bc1a55e4c08011e94145df80811ddb813fe280849899d8bf47808b67d04fba178c7b3b084ebd431878d39fb2f880687b256fb76cc34c85303fac6e4dc878a7e03a63b38880cc505f0e00c07a8a34a2eaeaec8127b66c55aa008b2c426163e3b082fddcc15a39dc7f68800c861e7682b3a338db63d47f62b8c6b82eb07b1a8de5e64f147e5725e3c0be40839abcbfa82e007ebfe96a64a8e07d50b508f8f1a07d694a959906837916fe591482208080e01b5a37eb7ecbae62120252858eaae1683a10824b7876efd2107b12b7d4db6c787d9431d0bdb3a07ded0f028a291482ad86a28913bc804155692ec76992ccabddaef0e88116b3c449b3647bb6c42bbf19cd82e3e7228684257e951095d581b97e71d4146e552097257871add0c4816526a1a1cef08204ce47cbe2867a2084fa27f4b262ad4d537519c890172c6b5d65f089ad8aa445fb5a7e5b900040b73c81d99902f609ad8a1ac3f79b51907f41460d9e09168013dd80ccfeb2bfaf47a51eb9be927e8419e1ab2ce3e26702be61c0 54 0x2085ffb40fab93802ebb3fc9de55f2cebc617493b855b6ebc8a31fe0e52218a21f9f75839872482f79f12fdfc64b0808102343dd2a7d617d05afc45b1b7f8e3e6176ca4a19d24d3d57add8c925d354db41ddcd61e34d877d849413f9dd48f1d89c400d52f0675b0aa33bd2f2202ca7e88c9c077fb2857a6f4b2de3f0a94ec03748df213836cc86a1dea3ab9d005d82dea9419de70a04ba33188ad727b0d49cf632945e342ebe80fc3883052446e4d0420dd370c0440bc8686629ca61cbe0a20b8a768f7578013850931c0e14d627f22c7847504aee91eb4e2144d7ffb2454c82498e7ded66ce889988271583e83e6724c2b24599ea1fec9f1af381c6d187c258ee01fee08dbf39d7d63eb33bbbf7279830445050ed760f72694cb2b2194e1665904c8803349923a751980cfb0ed49f108fa27bd025e8963907e5b1ecb2e80456f0f5955c1fd86743268e2b956dbe5fc7731207869729898437e996d8f735652ff873f3d70f428d6a2e54d616c34afc574784e02 9 0xa009008007006005004003002001000 0x8031002013c01802200a0178038022016008804800402601f008800401e001006 0xc100c10100c0c0a100c [0, 2, 2, 4, 6, 7, 8, 9, 10, 10, 10, 10, 10, 10, 10, 10]
def HCB0_4 : Blk := mkBlk 6 4 54 54 0x3a317d5a2fad009f3535860ee1017b45c98e4a5054ee90b7384508dbe58686a52bc081b6e79f64c21b46f315542d1004ee90b737f40c23fa19bc058ba781b6e79f34a499b77cc9ed1cd309264462525d74a0f0d3843bf44770ea246036229df7be11c9e35ca8ea0f6c83a86b9f7be11c9a480f6c12b646fa60675f8395b3974168fce7f14fdbe172049995beb13e 0x1fdeb596e15d007b5f1c664c47822e5659e01be528d1ab4df67a491cddae8ee5a028652f60afe7e50e01d06b62f24008d1ab4df6610c9f9eb8662959c2652f60afd510a6391d662efc6108a5e634cc6b92a15b8d6845243b8e193ff6d166d5eda3568d5f0ad84f02e4027ccd9eda3568d4567e95c70cc84b302f09913fbc756fc8132b283e966fb04c675abf4c98 52 0xb76037a5a933ca074777294d0c8b312a10912a06613ac719268f6adf01377bc745f650950aeebbb2428dd17e4c75af8c27dbf4d78be14161d98c75fe9228d3c44f87b9a24c7498da38dc74051fefa24842161ea58897817f134f2679192b6288db1a3292e827874b77f217c3bb375901ace5fa1bc5f6a872e27c5588a59183dff429f254110d7f279 9 0x6005004003002001000 0x8022006008800807c016001004800400e001002 0x100c0c0a100c [0, 2, 2, 4, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6]
def HCB0_5 : Blk := mkBlk 28 5 63 62 0x20070f8a35686ac03ff2360f435d46007fe8eb9934337e730025796aa1764801ff4b103d2c0f227bffec26f6b7f40b87ff8cadd0de7df86ffc9fd53a617a74a001a223ea4484164012ab144c649666801e1556baf55cecffb9c8a7ae682966002eb71c38d150dbfecae99e3d8acda7ffc04a9d2ecbde0ffff8b3fe4c202a5ffb05bc96af06004001bd87de7139998014b39b9d42d24b0015141a36e7058dffbcea670cd907b40161134180bdb987ff9f811a3911b12ffe6a27db39c5a4a005c5f4120654d2c002c259885794fc7fc6e669db0f30e70094ddd2e006037a00ff16fde5355f94005487c15ee41007ffa851986e9d800ffabccc6e67a0e32005ced6da95c176bffc1d877171221c7fe25c1077617beeffefe0bc4389b736010c0100527ade5bff38bb4184e5aea800da5f7c89ba522ffd86746994ce501ffa836b5a94093fc0005f7d78a71b887fff82d855f6d50f0059b3cee890d711ffd506cc06b240fbff749680524354e7ff7d0b09e988732ffbe65f201d8eafdff3e4fff5403d313ff27ac62abb1e3c7ff244686096469affd67e1f962a3471ffd28dc599c9a74c02dbb8318d8e0037ffd9bdc1b39036d00481af4362d54020005326ba57a673400e8fd49ed949ad7ff8e2867f16ec7700180dac206266fa00bef9e79fbd89dc00d3f8328b5f1d0801c5388afbb8b9b00259d323233b345ffe695a85bc8fa5bffacd8e347e40a57ff401a401fa493cfff41570b26c4711ffde90a8f8b1998bffb86fc095b6e2f7ff1a79df9323362ffc2a4d0265e2b16007379f8602c88ec00add80d9a9b0708028f7bba7df1b62ffe8eb083616b87a005e8182a2e54e0c011fddae567d2d48047e0879e0fc482ff76548d56f820da00a1486497efe5440124ee8566f8c267ffc6c309f7af7e2ffe09d7a02061339ffa60e175ec35ee3fecdc3dea7599e1802cf0394bde99e3004c6952f376e4a6000aa870e31a4cec0045e4103e5a396803d286c9fe03b17000aacff4d0ad439fff22512da6fd90c00d1166ed719ec680122153f05cdd8cffcd5e578289f9560051197d4bf60833ffc61e19b37a9217fef0be351e5b7e7000513169aa9db61ff47a13eb479f6ebff930d45bf12d957fa76eafb50a1145001c8daaa2797069fee3b049dec75ba40c9e630c47f9cd780d036f6f9058572ffb1c9ce7ead4709ffd0b438bc02ee8c001c38e0bd0361980027cedc67cc9c8fffea0836ce78bea00934f45feb7dbc3ff71635ad946f1c7fe98ca709c692fd001ea1d090993c0dffe1816bd6662ca3ffffc30bd5ab5fd801ff77e3d2a33350012601cc66f758a002902a723f5029400937fc854c616280537ebeef45fcd10007a44017b4f635ffcca47432ca51b401781d53a19c213801b214b697dc5c7001a5efdebb26a5dfef943d7491f6c33f9b78d4714f7b7d8033a60ee23fdb4affeeb731d9667ce5fffeb120d1d881bbffa3826e544a717800d39f4ee394d54fff89fb761c57a35ffe6673c0afb78ec01463924185bc177ff21ab4349f21fcffe1722ecbd1049600057c809c2b8844005bf00d5f3b8907ff63679bb44c58cffbdaeb681f83a0200035925d8037713ffa992a9cb188027fd43d0da9b73576ffc2198c7ad31099ff9a1fefe4e3616c009f06e9f02453b802d9e5a1d007d9b0069b5a87d1a099dff55c47facca051400a6c386d3f9f2e7ff47a303f428034ffed239103fa9009ffe4f02f5ea4bba3fec5531cc91ae607ff34efbb40975eaffe6a3d21715259e0086a84c915804b3ff5963a36c7d15a801c155c1ffe5184ffcfed79e24aa966000cd080d9e1838c00a514b9f88b0ee8014610f9a6f9f54ffd28d7aa44c2d8e0048ea873ff6e97c00d2a5bdec6e3fd7fda615525679d58ff7da5ec4137bbc1ffaf290faa7baf33fede7ca4c75f842808be8a9fbdd320efff4734d15de45e20004fb0d0d6beb3c0021760c9b8bdf17fe55fb1d3a3561100105d5f831dfb1600875d2d9bc0b3f4005883bd78398b77fec640946d4f5250000161bcba87aca0019f853ebee6abbffc497d176806297ff7c0141c079b830003b5d7f09b6735ff88aa5fe11f5a03ff288377ae036a57ff16e8b6dc4278affc08bac52455265ff86cc7ffc3af5e3ff649fc71f7d60d7fcfdb3386d2fb9900f46c5733370aee009b20c01304ea73ffbd666dfeb52627feb6da07dd04947001817dbda41cda5ff77353fd396532c01ffb2c20fdb1997fd2c4425fc28ccd002ac08e2736a331ffb80b21f7bb3e63ffd7338a64de6018029baa5503f96eafff7e464a9a322da00037c35a6aed42c01224d685c868888019ef3ed4c42c24ffb3872cdccb3aa5ff6623addfb14903fbe21719887bbe67fd6a3e4fa3f742300ea1a83e7d2edfa0094816a0067a7f4000bf9a238801e48020eb1f5574f8d90010d46620c76731ffa7fdbfe33615b400cca5c809f157a7f868f809f07cd99001ece28fb727b720010c4467695cd4bfee3dc0bf073ae17ffd1e33d08d7f00ff786f831a86af85feda7c7a202f0083feb26071ce2a6db8016b6f73bfdb640ff9cf24d686561820246560c6adbbbb4037ef57429f689b7f9b6ecefcaa014f007aad5248b643e9ffe57964b78f7c63ff969b25459a889800c440e074dc4aefff3769a51c25065ffddf7fb7c2b303400996fbe9785bf080010d3b3c373778ffd8686651ea3d2a000e792280b112dbfee67b0b51d8dbc8012c3c19843f4f8ff5718ef38a78fe1ffa190965b88fc7bfff1d7e385c60427ffb8c9303eb35b6ff0863d15c35678dffefffc2bd602efc00d23ebbea68a24800323bfdb79291100183b4c941078c2005b9e8e41321344000b4250a4178398018f9a3ccbc8fb5000619f27ce05701ff9f19a1299d41c4004f6e8311564627fd58da933cad1dcffa8f60ecd1dfe05fed221465bf97cf4011fc9e0facd2d1800a323bed772fd10039780ab094928602eef25e5d04c79bf9c6cbae50169bc80703a6ea389abc0fffdae255656ef92001a7b486e69e9bc011222a63d1cd7c8029c295a493a01efffa7d3d6950fc59ffc0164d7a52e28400320831db9d735801e3eba32ea212b00236f4021a3ea79ff5146a3f785f0fbff185180684a6317fcab543a26a10e700393357dd1119c5ff295a3133dee3b412f50027f2e8a56805ffd2e4107721f001dc10ec05e33e2008a549bfe40670c0079c5e02c275fb800b602ead7ea4050085303482671b15ffea51b948b3a7a3ffc62a6d05bce897ffa29f372412e11001e251c33a078c1ff4cea83da5ecafbff9e4aadc3fb2b57ec0142a98600dc10056d50402cabce6016fda2a2e4a7d5c03a498b84e95e237ff57adb891db6c1005d40e9380458ddff265ecba99f6d73ff6bc1ce982f99f7fe8bad915aee19cffd771ba80fa5191fec604ec9673458bfd4f51f3aa3b80680382042496428caffec372c951ac76a00c7d67a00a9ba5c03a21ecafef34c37efe5b045939913904845af8a419567e002ba44a71fafd4bffcdd39296752b6806f782b69d00732ffe1dd0a941d8d160137d24c7ccdff4402109c966c40d418032446e71a00254ff0ff112766fe265fdc8739ef2d20efbf3072f02e9c3a3f7efcf4214089c0e1049c2c8bc3bb7e4a0167996f137a2e04010a98b6aae644c7fd097daca968bd100063ed51ec28391ff43778041a3914bfdae3f2cc65d6397f855ca7bf0603b500e44efe852eed6600359143c3af134c02d80b642ab8b7680a928701ecf3a06fc7691639abd979e00f8e45ea55ad203ff11efb26c853977fe00d29b981e461005a63d471d2d281ffd42c2676bdde1bff16c117e65a2127fc7c96681d1bfc70008cb5b2aa29b65fff0040d774a5bdbff192080e63017280211fa7164fc8cd01128b759bacb50200814e4beb4078440395ed69b00767b8056e7ebd8a7807b00d47cf3ac7c3d65fd44abdd4717eda3fdce9880c0bfa507e9b6c6976f8ddd0fdadd663e115b0560d4f9ee7ed7ea21c00f363bc8ce95e27ff27e699d7076f5000ba7a068e26ce1fffea162c2f7d46c0155a26249b679f7ffa2add6789ba46fff8e8f2dbba7c11ff0a3fca34decb7bfca492757802cb681b070c0d9241cdd0248d732f039c362038ccf9c4b7c3173efbf7f4f4cb96147f5b635cf65cbee8fd2f35fca547b3b5eb45ad3bd65c34844c1a7034de83bd881dd06a93d5820590119fea5a70d2079f8d89138d24cc193f92fb2560a49bfa7eb1ef7801977d36f588864969efc23e26627b97a5e820bc0a86b501643d1cd7eb69c2949421640ff37af64b3b794cdfb3fac41cca2a3e3ee3c4b37f1c13f684dee6ab26ed6b850770ebefc1115616048f0a1ab3eca83c17a565234f7d63e8747dcf9f8932298dce3dbd3d481980604058e8722772a4c063ae1bdd72525f8216ae6467c0c010ef8aea156ac5ee161aef10a54484eabc276baeaaaf625e8736ec31ddcd46ed927f07d822648f7256d0be63e3befda771e157142c7336e1 0x7ffe73618da2a202000fb12672f13c0801249295d91f465fff483d7051aa00801ae0de727a849e001943f2bfb783f7fffed37d5f228ca00524aae7dbc3ad7ffc366129a1cfa9ff8cc39eceed4aa7ff875cd5691b11600307ebc1dfe0a08004a95fd14e103a008383b59bb9b0f7ff9bceefe3c96720000b87595950e3800a8babae0da965ffd3cba9da257847ff6efb6c0d1da5dffeeafab8bbc04a800dc39802dbdafa000dc6cba0a9f937ffd85a3f970655a00045d98f3664c17fe022265a9d37c1ffecfb48502f1cf7fc2950bdcfb235e01728e045427a4b8014b622bc9ad7c9fff6f0f1ee998007ffbd96d8c211002004cebdccb1299a7fe9b7886a5f31ca001c10d6daecef88027d203a61bf76e00232ff7739dac87fc8be26c2f422ea002fa4b9f4848bf8028de5bb6d8a18a004d8ce785d9b57801de6936f7e1962005c6e0bf3e4ffa80005eaff6386f96002ce77394c5cf88009b60c6a5fd999ffd06efd9956f627ffdd6734bdaf4c200339be074063767fe3c09663c79561ffc3c72d88e4fcc800a849153d30ffe000ab3caafb01207ffe6cdeb7b779c60197f9e0df50d49800bfb86a0eb221a0004f8a02ddcd007ffa7b3f05ab51d1ffa69a4045a58d87ffe452b8d13b80dffafbafa81daa357fd50366eb262a91ff5d934d5bf34fc7feaba78af187da2001acc190dfafde80077499690a919a000efa408aa6fc47fda1bc04b8a78de0009be3aa6996cb7fe49cd4d536c3ba004abfa8745a2e380015a464bfa1651ff9b433b0af7f287ff3281fe93fd501ffdedbd047e838e800556eff490c8ddffc36fba1832dc07fe5ad6bc677b205ffc3ebd471ca84d802f9964808c76d5fe68dbe468edd21802147944834b8e6008d669f77e674680027ed084e15e02002cfd698bdddcc80119628f54d2c720086eb609f85c977fd10333d038bc21ffe4afad1a7955c80042944d9b60989ffe51a8beb56fff8028d39431b1faa9ffd25941db165878011068f609b19e60066163f47d12e2801029bd13741e01fff2ce0b12c26a67ff3c04658216a92003367bd5331060801301bc82cd52720089a53c664862c7ff9c36e85ed71ddffe2f5daa307ff37fea0d42d83798aa003bf8b329386dc7fe81a24263dfa4a05badf862c0a3bf80e6604da5e3d0a1ff4f22f7ff24860800016994b2e051dffdd3f7b989ade17ffb1dcf6ab2c451ffd86f87a4ceed78029c48ced7d6e85fff4746e89b993f7fe2a1c02329b2be002e829993328548009b5140b7f0a19fffff6671a7b12f800f79ea4c89a58a005d2f6e27078cc800861f5392f92fe00368f469c07dd88029fe1e1fc04f11ffbd27728ab1f308008a06767b627aa005d7247a1b06707ff7d1d4d45fa406003d9041e3663e57fb65d5ca6814d49fd10760f61f1e5380358bb8fa27ff16001494f70c47c687ffce9906837d332001699c2c6c44c18001beed943a3af2000c6628de166887fe57569765cba0a0068f9ad08e949f8000e2da9065a366004d9f07767363b7ff0acc6d6261f5dfffb2f5d890298e802b03c0229970b1ffe8aa2fa1718707fde665b7c1c10f1ffec1d73ea34d087fde970f9b5ef4c9ffeae7a8dbc155e7ff27ecab6ec8e120063ea04fa9c473801be3024a66d87a00e71b280b1ebd57fd8b61c3218536600411badc0c07c48010262dc00216a20077a73e4dbbb7e7ffa274404301929ffe98fc3556d3fb800224740faac711fff6c2b6dd9eb4f7fe15e24bbd2102dff99c3e34122eac80010428e7c4ac1dffc811956a0de157ff98a4de1f3e2b6001100fc91b93377fe6d6fdbee8858200c032519d9a9198005a580737f8f9a01290c114f21d6f7feed380a6c20c46004e4e070c045dd7ff5ff984331a98a003a267a64f762d809515477d5929760073e4be8eb7e308001c30e10511c71fff43dffbc3e9548014d77bfc7bda62000ee8f44e285127fe89a7b15d6acc1fffa8bf947f06567feda71023e44f95ffffb13e8a0b1b87ff9cda2dedeca6a0024570f2236d9f8006183371b2d995ffe5a3e4fd28b3c80335064ca4844e6009ba9f479fd657801de167947a71f5ffeb740885dece2800fa5e92c43def5ff9bc4a049c4665801433788d7f2fe601a1447c444c53a801ecbdea4e39ba5ffb5eeeb9093e968009b5341aba1cb9ffeb149b2ba5c8c800e3e2d985af682003c2d78efbb0267ff36457aec57fa2003b2d884bb6daa7ff7bf6d08384f6e000baecc0f896f480147604914792ee00131a154d842318029342bda0dd4420043630d9e2fad2801aed5f9f7e8e91ffb0e59bfbd1e90800fa5232640e28dfe2128450437edd7ff1de7b2124a44e01ff5f193d3c2df8037c559f25e5872000c34611f9556c7fec85ff7821934a00d10e76d4af1277feaf909507bec0dffe959a34a702457f973e8e9401db32001da26f78eba637ff4048c1a0f8e11ff945d20a8d93de7ffc7f9d93534a620001006b1c652ff7ff8ba56ab93c581ff64d5157cd48298053e422f8d8d6ca0117e2b86b57a358095b4c5cf49941202412b84295ba787fd073888591c38200bdca9f4cf5c988000149501c53a1e0046e015f8345817ff3b926e9e9e5260006e37fdf1f31b7fe924f300e58562005e8b6219ea85f800a0e42690b3fc9ffd03193eec3a80800cd033faa7dd66004779191f9d8598018a072e3477a45ff534423b23f4ad800c8c4c536f6fb60090d40ab55c8c18011df388582a689fed009a4d4bdddd80011aff4cb0b99a012a58b5c8e74207ff4c8b5b6638d1dfff3c23a8441d4580020ae591574ae5fffa84602bee8c48017b56af1e788ae000328c71eeb7ce80086709ac46bb05ffd2a1f37c6fc797fec217a8437e2b1ffa1c11707f3deb7fd4fffa1398b77a0108daebc143e997ffabbb874e1f372002c8568a3ed9ef809c065177b4cbc5fd1b3e7e2e4a5dd807275304de502e5ffe42043ead9f828012a7e3e7aadcd2004fe729b7db558801916e1ae6188d5ffeca62a6a7d9cf7ff5c376eccc44c1ffc18af722365d1801535dcb7875869ffe725c73fd30317fbf8363a8356d79ff9a5764c075e587fcce6b4a45ad4060052904e43577387fc3e285de978bee086b6767ea16cd68069f1e007fbcbe5ffc307a67ac32c1801f0c72c68d9481ffd65d8a003248d7ff8534d6de76a4e00e38407a54ac898010fbcec6a9bb3e0099f0e31bcfa478002741480ebde46003f4b67f08c3267fe9286c36b0cf09ffe5f19d769c6a47eecdc2a6511649a0082dfb2a0db2df8051e1cf178fe622019a56ac76123e67ff1c246b351358200a82c22754cefa80211285e3a6e9a1ffc43a460ed7060800fc9aac52ce2c9ff4c728dfd60c9b7fc2351dad9ea275fee3a36e10ad0cf802f4a7ad7b10f5e002a5e58ba6ed4e80389eee494f6fb601a1f11c3a1d9a37f1eb93f4de7ed6608133c15d4e943f800a827f5d4557b2002db9e95b07850806397fff42718e5ffa420a49e079ea803f2a31d59b048e0134047bed6b1d1803914b966592dd9fe29f6a347ea2417f78f8e2ee5d95edfa379c7584d930d7f1d78a6a4d1a1fe0810bc4d53487d0804d7008c6794141ff8d47b834b3f737fc72356ba237b020007d692cd97e677fc636a3cb528f55fec040355ad3cfb7f88f8c7e1770e8a014a225b88164e3800501d3fdc7149601502b73142524a80fdd46c7fc17acdfc0ade9f51943e2802f1d76aa2439820079bac9c68cf3f80073ec04ef9960200ab429b32d94817ffb9f8bbecbd212006ea8ba496d9d37fca51c85a5707460053ec92a325ebb7ff4d1b4a2873f11fef1b9ccd910c1a8033a5053354ac6e02197e95b04c7667fe422b5e491b3160147378167b04f8805501c9463029360197be38a3ff57b7f80389d15cbea21feb33cec68ef2017eb09c4509d48161fbde0285c26f412823f446100f5e52e00d89cafff7e1647ff76a3bc8acc5ca0050266e49eff3b7ff9bf8e51b394ce00b35ae3c15ed62801066e103ca1079fffe9ba93cb3fe3803013f2ac602df1fe7ad08a9ea254f81b0f89576d1d33e0451b5560d9e78b80bc8568394a63edf8f2625ff7a9e8a7f8c9f79f31f0781f9f898a4ceacf597b79d67ee460254a22502449a171a81818cb548f348acba0222f4733071a597e7869bedc85686dfe2f2d5a231e1727edba37ecc08f66ded711c529bf5e0088a58d208eef202604f1a7a6f238f327f00e0caaf165715fed6e3856c2f6817ef7be643583c099f68c567678a58c68477ac5d142bdea20dcf060ee5ffffa8113d61c45ff1ca20a419e5db0fe627869eea87ff0743f1c132ee6da03dffa811722fb2b6ee8ca02dc7229b488bbd821661e05b4f1391e30274dfe6437908609b54d9d4dd4f211b9c14b1118cdc7582f46d091addf247ce90580eb7b4b5f46176434513bdf64fc6b440f89574 57 0x200fd320d9f369d01354aa9f177147f59bb1f684ed8c0314fdf15057c5fecb30b3ba6b78ffb1c7c7dee22e7fa2ddd28d9dee402ec41f9331e8e0102b5efd929410082ded3c5ae5a7fffdaf5f07900bfec56603a6ff9602230c83c9ffa900bc9c5b4f6fad7fa1c82352cc973ff32ff8b1d6425ffec7e55b2138700608ea8c0f46280683d7d610218bfeaee3f59682e5fd8f07bb3acc5f005a27d30b73a27fd1d7923fc84240454fa1416b999ff852c0bdf088b005bed4411688b7fa1a5d9773f364023a4aed46ade601f7f20e26f1dd007d1514c498b67e8366caee4251c0052ecaaf4949e0272e5434b789cff60ba48fb0be58087ff0778e210400f4adab3437f9ff6c41c44ff5f5004455ab3f744081087c59ff52793f842acec81537dfe1bd280a0180300275ee66a0b8680055997bcc456c076405162033d1fd414eda9b0bc4fe2a98ae015e078044235ee3bb10c05a68b89f1c8adfe0da54d08ac6efece4d8659d9307f7ad3c6cfc872c01a18de726e3c1ff42b33bd28d43028f361b139f2b80046850147ee1c03d939fee687a9fe4b13e0bc5eef004d1813473d418026a958995ec5c00b980c2671d91ff9c8ba97b49ed00199b777e9a607feb746e2ba8b0400db4a3aecd4c2014793c88d54ccff711a729e39407f60e50284bea43fd3ba594bc69d2009cb42c495924ff9dc343400c527fabe8af9954e43f95418c76e7146017d1e99f581c8ff027ec73d288b7ff609aa09d984bfcbda64737d8ee01481b82eda2890096a3160fdc0680ff01983a9b773f878119208a4b6007c311beb6463018f9daae5ff137fdfae5cba3aa13fdb5ecdbfd7182003f96a14cd28aff7699fa4d52ce801ade463d9bdfc0122ce95090976013da6e82c2ea8ffc07c5b338b498092d8f4fdbf9ec02726bb1dc27760088d18bdf54a90152a7b0ef437480843ed9a052e23ffe0571a9c5bf20140323221fee6ff9ed0251f53517fd86c2731bfc63fd20615f96bdddfdd3cfa0f0ea71036143c2e1efe17f7ecef3e2dd7a4064fda12120b1204eabd05565d3b028bcf418cbb5881ddb4c67d78163fa9a5ec33852de0239de3f1fd1bafbf98c433ca62f7f46c882ac45563f92ceab290073e1175b2c2e195fefaa54be01444437e2edaf418341dc0704405710277dfa96a97b0d0110fe394704a47238811afa2c7c42a2c04a59adf60e84e01ca8b68555d2b01eef91cb3d53f81f1f486f779473f1492262688595ff7721e3809f6f00fb4e4ae39ade7e9fa7d3707545c001dda0007b719f8b1863d579e7efeb6b7ccb5c48c81091a41ff7f303ffda38b156cba20248b19301cbcb01304d76789b627f8525b984410b3f9fdf452a406adfea946e85fc97b0496c97939dc8c809f63ec7228c03ffda056e8c9aea0297770fd36ed2ff76206116b8258056baf26efbffc002f3e3dcc9db9fe08c4b841188d005b739850990f7f7d56ea73e2e0bfb312600e7921dfacbec3dfa6dfd02cf2ad2208fd2806901cdfc29754042f7cc8cdc70dff75764e5bc427008dc056c406527fe9476956c252403928227d07ffdfe4f204b04412eff3578eff6e0257f81973efbfcddbfd27e335c25e81ffec2c10d12a74ff987b5ad1e23f80664886bb0ef6401b4ac64eb1c2dffced76b01d672ffbb1e4bf1d9c47fe2da68b78895402700525f3592e0266e450c28987031696e71f74717f910a0950418f3fe80bff7488f35fffa4152cc56f70121f99a30ad19807ac7bc9cb0a4405c7dae7ef7955fbfea1ed7f6f96ffa41234488d4f80097f91c74ffac01bd6f57fad529fefc689454612cffdabf73b2866c7f46e3be6d0ce5400fe21c1605a32009219ce5ac8950019c3e89535257f8b8dcf5f9ca0bff4fd06761ba02021bb49341bc47009a13cb3a313c803ccaaa191de6400e1a26e6bea5a0172efff0a3906ffafe85f7fc88a806145813a7ff0402fd31baceb2f206594f3412aa82ff2e8e6ac2249d7f9e96f44b5b43bff5a6b05aa4fd9fe694d6935606501bab689b672ad7f177f62dd0ba93fe3633ceef1a51ffa83fb2c8f05cffe7817c35f6117ff9c62025dcd53ff94acefe91ca602ee30a3a893ef01d9426c26c86380764b280ef716c023615c73cb975ffd09781082760fcc3c04673fb92803c03b4210a7640340ee8b0bb66e03e3836d6e75b10119195cc8d1058012fb85dd2e224054b6be5f12cd9fe438c37b50e190016a3f25fe3e17eb685dcee6979bffb3bd386aa071ff2554172bd113011f32eb5a287c7fc895bd357dfcc0360aed1147155fed60749b534e6ffe1d00c167e8c810194892fea2c40aacf835d818a2079c829420346f02a59641626b6e7fc26fa8a0b62d40bb63b4b6263a200dcf2589cd79b00736d8db3e237809080876386b83f2def22bac059dfe15bd86bc14db004d8d5d85ccc38078ef316074de40121a583c9389201d975dc7a70f6fe00223e1b6e4e7fb7a9c904307d3edbea9788554da01e682f56fa2c100bf4f515e2aae803552fb106b3a3f5c02b79606139fffb9268cacb6303beec60e326e67e2feac2bdfa13bf8d3633031c45e00793f8ae1921100594ebaf29b9a80113901722173bfc8c132cdbd882007fe4226751d90072c1c9b14f88814438037b8844c03b7d2dc83a2ddfaa7930e183627008931bca1b2dc7fe540b03d8a85bfeb3032927c636053369a57f9458febaa87aeb20a4829ecebad7c9a5c053f048a0a91ea01c6b9cf8f106703226c852353ae80208914ff9a2940316981eec60b5fffd64a08fd204febd00e8aa9ea480ff8a6835646dbf65433305fcc75fae1118980c2f504cbb58f07ca0a80dda0171dcec4c0995a12cc87db207e6e071a10fab03c8677a15b91c824b3691c84edfc00f419ee564a8dfb1122cf0270cf00a0dabc1af7a380240d3f0cc09ebfffb53fef917c2019311b27c632b01a938dca88336803772e3f257553fe28717d0324ba0246482cb9cc34ffc8a6838257907bca788a7eb269407340fcd128f420125f65ebbb5d9074a3ff67b1e037f0c017ba04b44c00387daea450bdfab8415651602300a8a99ad9c1947fedb266dac17abfcde20982ca715f6482604c211ecfb71a5416009b07fd86de16a2314bf8ff7cfd44a4a6014f1951de9613008f534606a5027f33f481e4f68d443649bcc1de7e602fc4983c6841f0325a3824f9f287f37274b1dd05c3ecfc201ca1eab1fe267c9b53dbe4fe53b87fd82f077ef51536c99dbebf9c48d3b67db11e7dea92652ede8f6b25dc40a48287f7daa1ff0db1640e9b70cc8af0d207e773f086b9a8ffeadee1d4da657e726bf6ca3a2ac02834e8a045c5202a218c12d475efcc2a65a1f90a07d0724723497b0c0688c9ab001a35fe32fb35ab0709011f2519f82215811d55b355e7d3bf6ca5beb36b7f60a6a5d801fe15d01115da79b630d8056ea408ce77ec0c112b20d7d6f9fee390d82bb5d8fe9b926cae9d467e183d5b0b69dec05b0d6715d4cb9fffe308a98e6baff21f5cd5ab6378024637561352c41b6ced424f7311fed69f9e737edd00b95d4a5b49208047f20ca0260cc0a881a763ea232001581523caee2fcba45039366627c4430bca8897ebfde1bc69b23812095af088d9a68f05b5a35b2e387e7f88abe677a525c008f5442ca407201465dd4bcc72b03058cc8b2c5977f905a2b636df13feb1648f39f039fddf08dc05e904ff52d4222b243e84e41e2fa1a4c23f1ef87bea0473e05f4d709a3ed6afe75bde7b2799d80173e354313f03f88cbc46ab9dc9ebddf0a3c548c10f4d0db3cd7c3384e48fa8156b63bff4ffb808d28aa069a486113fe4cfd79029851eb088003324823d47fbd635f389c007961edb9f7c944d130f2e02c6d1f5657da02c562f1b4cbfb41b04833337df8a5f48be93198fc21f2ccb40aba83f36b24c28339429efa995b0bec1f8841eb5d8cfd504f62ea19eb4da82c8a3a1a0174638f85464f45e7c212c77c88fc738efef7d6b463414e7d87ce3541524f3cbad3f8ed57496492adbf41aa2ad02fba97d41f33376456195230235ca3bdf9f6a22aa98a89aa83f89e7b9fcfbb7f67b361 9 0x1c01b01a01901801701601501401301201101000f00e00d00c00b00a009008007006005004003002001000 0x804f036010c0c804f016010c02804f006010c00803105e013c16804f01e013c04804f01a013c03805e02e017809805e02a017808805e046017810804f03e013c0e800406e01781a8004066017818807c05601f014805e04e017812 0xa000a000a000c0010000c0010000c00100c0a000c0d0a00100c0a00 [0, 4, 4, 8, 12, 14, 16, 18, 20, 22, 24, 26, 28, 28, 28, 28]
def HCB0_6 : Blk := mkBlk 7 6 54 53 0xd3d17709b47801472a05594f780c12da71205f0016374b8cc922007fd420d2e0d001ed25ec43328747480e0e13ea993369544168c100baf4b03f00594979aff567e19926362899fe8124aa9991fe916660710f5cd17b966284bc90cda06505bfd94e1e39002dda9f9b3c640068726750f0bb024de76ec453882991989ccfef001eb52301ff64008a7a418b419c81e706d8af4b1e8813cb6b300d00221bb6df8ea658811efd2200f701c7756295eae78a3d5b822d701f9c40a75f8d79b0 0x800991dc2770055e61c902e7401bc66e191bc801132ad8723ec0084dff6b5aec0044d5c9d02dbda1a9cf519e9cdc0b7c91d50b3b803faf5c4fea82355ae359a2c7c1a483bbbd64658cd7fd117356e1086c3995f06a3c555d43939b4bc210a96196f3000d41889c98b8009d1c0ac863dec2b2128d5bff9ca736a76f427801064e310c4f100663386ba472d449794977f1d9a25979762f3480109ba17f67aa9a7dcb788289c7465cc70ec770b6189943651e96d5458b99f6f5828 52 0x9206bd1e8a54859518bfe8cbe882c1303b917b77c02ba38d71c781ff381c45a6489cabc6e814a345852119f82fa8e25d0b8730297f4babc25f499a21d7f9665a9f6a4b364cfadc794098f42625bc73e06d7ac05f49adbf3a3525556dfad3ee1e83facb0ea0d81e3d8ba3818c199a75351015cbd1f2b371bedcf9bbe85699a08805f06cb94ddc2f6f6988d3a420e1bea67f7fd434f858d750a252f9847dca6d67231d0c2b42b8710be6847e9e90fddeda6f2559e3b288 9 0x7006005004003002001000 0x201f001807c00201f006807c016017804807c00e01f002 0x605060400 [0, 0, 3, 5, 5, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7]
def HCB0_7 : Blk := mkBlk 7 7 54 53 0x85ad45c048a403d59843be223007d3be4f1b856024d77b3e2eb400561ce090cd3801c5e7cbba546e0908b595ff81ac29b07e9f5abe008ad3bef1bbc40208ab30fbd4000715bcbd7d558026932ab0167438a181317cb1a082068e962a9dd006eefd0f9a368028709abc9d03806f2e061c96b88161c607cedc5a88b37135300c001b49de57a4fe00956a43770bce01c2f9546f75808a9174015853001b502a42413e50a1f4dfd9ff8e62634839114ae4889b302a7980471fc4d20251dc70 0xe712deaf34b402561193eac4c020100be3e4df01037e6bc2ef6008b69a3eaeee004724056d45b582ac21535e6d2c101ef7c6ab33807ff1df8a3fb0041a42884dbe001d7db210941000d6f35353e44387f7fab440840844b2c0fa2dd8022bcb0adef7a00af661978f19409165aa4c3f4e051f73ca8c285620fbb1a68d00010a75369af0a006cd810cd5c2e047f0aa3a620701fea5f5103080125548c385148a5792f7a0f669c391ac6900dcf41bdb22adb47afd6d207fc037528 52 0x88464f891c97b86ac08dfbba7767671d233afae9d8e57f3b0814696ce3d30d137a03957d62f5e4c3cce7bfb043e837fbb6ee8f727916b625df5ce7982e3e72427965e1f9366f33597e8e5391cd41a28bd8bb5477186855ba8e18966abbeca797f59712ba10440df887cc36b0f1e0c80a5623c12f029a705b2b2b57e6f94c4a62a42281146aaa6438c829e9bdbf24d2b0de9b57cc4ce812ffa4690d6f74365c98c8484965b3151b92e976bcb63eaafbebd0831f2406ab 9 0x7006005004003002001000 0x201f001807c0020178068004016001004807c00e01f002 0x406050400 [0, 0, 2, 5, 5, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7]
def HCB0_8 : Blk := mkBlk 8 8 56 55 0x9032715476900077e3c5b79326c089c847e52de75d7768cbaf4db01185de0f9b4a2771797fffd51c19b17ce09feb2cb3a87731451ee87ad4980b0450d8cd008d80157c155f187c53380d46a1987cd39682f8321d7398fde5d00e85611972bb74a1d085dee1dc54b9807f92915a5652b988f9be76b5d4a4976b47d123252e66dc023354892b8595c189c7d5b87e01e0ab3458608cef195f80ebcf72d586a372c9016e2e8cfcd8fafe8015f77fa65f4086d6fd71bb47567f6c1c33e9445d77a0a0ebbccf999cb9a49748b3f480b4b558dcd878ec4d940d9109c35ab2bea383bad883da35c5e73d87d855f4b3cf87c48a534f610ba1c0a75cf21e0ad288 0x90191df353ae010e12409c518401fc947c2398348bf64f2f2b5428d80f075d20e925b03411785b1f3b5fa56d7cede4443f21a009dfb3a28021d601424c00f7c41333aedee21676f01245e1c3ae68bdfa6ad11838e6ef6b74a82ef387b9aa690ba03f8d4c3f9e7c498e72f6669cad7d70fe028764aaef362363f45d1dbc0ec8f522c7a3f76123b5002187c0ebf112e75910eb271402890f62ab9db6a66793bade89ac4942d4839002bdf3ee6112856b6615835a9bce77ff1491b2fccf070d39ba99a47e6c52e0f72f1c3aaa62f55c37f4115a3e2c73af23cf212aa1656fbbedfaed4ba3a840f72e19fcfa0914472711856da16e8bfa106a0 53 0x9668105dd460f31b6be18831682423373ddf76d0dc61e65de6f7a8bc3e7b7358ce3da0b8082d3a51f8245c8e629b0ee073da6c1b428f32dcd007396c90dc32c6d35f1e835be3c22874f63d07567d5f6709a0fa15c058b350c9285269261757572ae30152875eeb2a56198499fdb5dc8fcc6311e86a59b5996ed91f6f048f067dd7772655c7aa65fb7f3c3f4e1ea3dc4fa4d5e595030f8c72ce0442d46a0d5b810461bf1b7a6c72f9ea8cbf77288452ac8fc870e730734a92085a45a75ef9226d3cf80f451e9d03a1ab1079c37b2a63f1f85243147404c68a97379740bc978c12d9a2b026041bd15f9920cd709699b 9 0x8007006005004003002001000 0x805e006017800807c01e01f006807c01601f004805e00e017802 0xa0a1011100c0a00 [0, 0, 4, 6, 6, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8]
def HCB0_9 : Blk := mkBlk 8 9 55 54 0x9fb27885390600ad4f49ab3eb20221dd9e7d0c7e03d0c613e5d2e8073736b8c132446a78108af660fea46346d041be364897fbebf9a740ff57a80a922f00e7df4de05b640295513b9a91c0036eb1eb20d135d6526c85eef0e74d563c360b898720846f7e34083349799c6244c10087c37d058c350106347322c635f5af3de16a67a434820c169cbf068883a3f7835475cc5642ddfd4d6020d267ac551651c304a690df14c66b2efbc47ca5b8df72bfec6936fa51793b5a4543851a750b423b50075df3b2acd14d4f421177961fda1b163b94fe5a5c40d9a2b4f5d67a8291ba11219fb33a32783889c982292fe226c4ac04c4524b55bdff0 0x802769ec5dac030f22a5d971a0082f6e6ab2a2c0201209fc6e2e00890ddcc959f19e6e1b7031712d8743867006a61a234779d72574ca5ac83da2c8b401fb445bba81b0055a35f67714001e75d31056d319773a168220b6922b56aad380bb09a977196ebb132022ce7d9f88007adc483a881e0215b73f1a845f995cc3149226ca1e451a0831e26883a47acae63bf27bc31299aec007b671771b4ef9de591c024d8cdc91cca5895b5ec2201808cf3a718983b7c2c825f41dd3b37df02b006135f478fdc6a9be7a11edd4f6cac199e62b374a1eef042ba134b274aa0f2e294897916fd28762ec0be0eb5a28194cebc33003472db0 52 0x82c16f92769af7d512a7cf2c0e91a9c07b97e667e5c9c42c18708b6dd453bd12c73ad1bbb9f4b355cd9fcfffa44a911dcd723ab982a82b5a175d363c84b1eec566612feb933ae53714825bf08ea5452d7792b225e41d8a9622cf43a9006d1cc25fea03dbbf2202be97e171bf9673a945a2d1c0a7d58daf35122648879c8c4d63495e8fdbfae68111e94db3ac55fc6a8320d5bc628d679318f4fef31f89cf0b10ffe3a7694a41034e29a51f27983c9bab5c63ca766fea634704f4e40cc60bba9b9d14acbb29233687c308ae85ad76536a72f8b6fbcf732d6b3ea57f1807e6bc85de02304e345d282d731e 9 0x8007006005004003002001000 0x805e006008800800401e0178068004016008804800400e001002 0x100c100d1100100c [0, 0, 2, 6, 6, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8]
def HCB0_10 : Blk := mkBlk 7 10 54 53 0x83536f8abc200211b87a9f7c18082b5545af60c01afe6b091236fe6096d5bc8dba92b43c2ce6fd0b27124ec278a05b25c4b9648f880080d88cd4db8001fb92ebcaa5bec6d31beb2fff3424b0b99d7dfefe6e0bd649d650b1fe8f30257a2a05d9bb7307e5aaa1bc5c5806c288afa38c65db5781f7912268cad60697d736734f5d325209d4b7a5245ebaedbf6fa4f248abae870f4fee8bf649e762eda8558d4839d86c8eafdcc3430d929b90e51b9579c88ddf737da28b6de6b7f3cda850 0x8000ec3c8b1e0400189ba3d3201f1b1b815fcec12692f8d12aef89d94c0c8732e52b45b4c17eb75237070dbc96611005620bd62f00801baf184d8403f3cf786ced4c26dc72129abb60d0c7014c52a289037b2c3713a040e6c2dfa04e0277b11822d3a28f81ca608ff79056977eeb5ce274006b0a9d909826bcce9c2efb5c5d86ebe12dbf899f5b5f015c38352c284599023343282d872fcdd2407a33f6f1009ec20cca3cb703a80185540a7c1ff90c5d0651b8c7fa4acf6afc8 52 0x84fa1c1a4661785b4b62130d1d75f179b1dfc5c85b0491559f3a83cee27b4d5627d807ea87b1db80dd9e61ea24f8e028bbbad08e7656c0c0b50dd785221615cd5f9f13e3fa49d44730a82863a463804b2b2b86ece86b444034bb757c484e49d894284aa443367391838a8dfcd7a437c9e888b7435e92f7289ca69b17d97442edeebc7ca2ddd2ea704760865fd8059bb06a38eee4030bb47531a873e9d0f0529c8d924a60b0935b030c8e6c84040cc8ca6ce152c77e1c 11 0x1201101000c00b00a007006005001000 0x8011e00a004f000800c40120047802710e2005c438800800c4006005e0068008801a004f00562100012004f005800c4012786d006800c40167840004620c400e0022003 0x100c100c100d1100100c [0, 0, 2, 6, 6, 8, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10]
def HCB0_11 : Blk := mkBlk 12 11 57 56 0x2153e6606750f5903c712044b59567d7a1d1e2e92bec00c7c1e0381d19fcd809022459c0fb69cf0e1571c883382e00d270823cd6c3537cba0b626eac6fd288f28fdb19da65d99ee7ca3bf542151d13e6d6401fce48da1ce301ecff18a8f732fc43cf1f0c7d6aa819fbd2e94080bdeb8b21879f3ff662f21fcfd001e408bd8257e7ca3cb3880c25bc0770adc5bf1a322d6c9ea11c8d34eca29907b54a1f833809450e2fc943bd2ee6593e6aa24da582398b89d18c135a8feddd682000a57d7d6023e7f6f0470434c1ffae697afa21f6f7c5206a859cea859bad00bbdce53ecf584131b777a17b32d5c4940050bccf6035d312080a947a4f5e0eabfba5ca164067ee0827f1fdbc7680eeb3e7d4d76d96829a99000cda3dbf98d485948219df5714b0408eeeb09a0fa9150e1888947d872b5273b3fcb10a3a1e6585fcb4a9ace240c6fd95b7f0eb7d877e7616ef904e74c6cca4e4df874f9da78d31420a40b0ef30831674c20a5e4284f9f6d7b4414979fcf8d405f934d1c144bb770dd9148e72a7cb84ff8f5424a7ceba589d49d4adeadff58ff6a0640e505135e49418870876095975e325042061a4159beb15ea333a4fad0c8afa9749d753eef2742c754197045446d993eb865dbc20885a5e88f8ca0f6b716f1589b62854ac96f900c5c3aeb51df8b6892a46b11ffc1e7596f5a4b55287e4447d866034524b723c7103c1d8dc58bb190ba14679a06e45c7ac8e3ce699113daa602a171499a345dd8c15ea1e12a9080e0f711cf4180876e9d4 0x815458411c71d27eb8dd6a4105e97f2b96f648de1f81a1766f6f87767f1d2aa8805eda81db7be2ce54d87e77c1971ce0697d8f246d46d8077d99409804a7f381fecfcabd285d8067a2360608e7808b19f4d590b880081c8e62d62e818c59b610d481816ae863ee29bd8302dcdd3526f1806c5e63876f937f065a7554ca9e8067acd8f3ab1882ccf9d24af57b861296323f61307df6cc7b7099937e77a0f8ae948188b443966ffc8983545a80d692cb825cb73d872ffc8062bb073a907b7f731477dab5087cc44187ed719a7b3f6d5daafc557ea7358908501b825227b1f72aff7ff53ef78af0e08e1aea12da1b4f871d039bd139eb80a8f6864297747c473e78ac89c07762841651971d7e5615ba648dcf7f5c0ca5769b0381e38c118471ec7fbf1702a301b08ce48fce514fba82ab5e820a288f7da23b2d8fb6397d1cb7b9da3bac7afa00cbc0102c8bbad67bfdabf07adfdce9a790217fe911962ceff8a1925ba09cb2f7801cb5ba5a2bcf848ae633f4c15e7f82dc4d76f4c6659a8a29bb1c1075fd6e23788e8175c1495ff952e28a537854ac82a08124093c00786e879643ce02c33c7df7c59617b2267c4cca867f4a757dd459d793e1d89c4c34284f2020728e147c5df8237d7bcbb44d66477fa49047e677207b3b172c0c0b999744f0c42f1fc37aa56526225596791bb54163543e7d4ebf1e581fbae25628116afdf46c2d7a79d95051902f13af7898d99bbfabe7ffbe068103e4929c606c8c64bfe577511e 53 0x2132073f887bb4e1fab9e6f97d37717deb5a0ce33cab7b99095539f73c35978ecaf011f58a6678ff7f36f1befcd5136eae91ea1e7462b1956cc17427044e5eb099ba37c7f6fa038f9bbd4ad3576c18622817c50ba97b8e420bcc2af2f27f5e0a544970540060e52d20499e1d523cc14258ec36a14c0bfd282573f0ae38d5c2a8e81ed1f4260fd5975af454ad715ab66437c0833646e0c496b47cecd4298225a40d786a4cb127455d16d426acb83aca062b8a8843b65beaf06f7de87862ba30ba8e3af59505c31e7b254f716726e3eafdb2e824e6a322bb9849ef9f42782f5684f2294f283a92a052408cbaf653fc3e2a68d3b767b4ec39d2bf4e34ad8317676712c42bb6e866a9d2409f3564bf2fcaab135624aca2283a9f3a0505bcfbbe599b4635b9f20ec1f3c8c270300ce3bdb804da731067d0feafec01fa3fc764b758d7de57546a891f78d61037dd1d27753a87c89c47c1217f96fa922d5d234ab6292f91e92216ccd46320fbcd5a00cb06af2225d519d9cd7a0d06d9812f9d533bd0793871542ba5807bc6b7406ba907f21ed6a60382682f7eacc08546de61961df9f26665bd9461a874a618a739016af9ff2b357658f15ed8fe98757e1f2baf783412ded17b1896cbcf5dd64f4f478f5357e1745e38a8b26d13531eedf696883fdce8ea07008c65d35732282edcb0cf1a85c6c966dc776662567a49dbc43873d0577f8cb38b1110 9 0xc00b00a009008007006005004003002001000 0x803100e00f40280220120088018022016017800800402e00100a807c02601f008805e01e017806 0xa000c0a100a1011100c0a00 [0, 0, 4, 6, 6, 8, 10, 10, 10, 10, 10, 10, 10, 12, 12, 12]
def HCS0 : Sec := ⟨240, [[0, 1, 8], [0, 2, 7], [0, 7, 26], [0, 0, 6], [1, 5], [1, 8], [0, 3], [0, 6], [0, 6, 24], [0], [0, 0], [0, 0, 0], [1, 11], [0, 9], []], [HCB0_0, HCB0_1, HCB0_2, HCB0_3, HCB0_4, HCB0_5, HCB0_6, HCB0_7, HCB0_8, HCB0_9, HCB0_10, HCB0_11]⟩
def HCB1_0 : Blk := mkBlk 25 12 59 57 0x431adb804905682804d246e7e1771afe1a4e3057bdd120b6b5759e52f00420be9158ffa00080a78cadfa735e300988ee2fd990e1febee729cfd0e03f2fca7efbd21c084d481c9b003a01009263997b3c401fb4608bee55d003fc28f6162636ae8048d55586bd968ff0648df17b66ba00b3bf7a23b586bf613b7581deea87d94c885d391269012fc85e3864fc1f82ecdf038d30040186a005ac8bc28056f92e5eaaaa1022bba3098ff2c1fb8b323880c22dc0a5eb0b940d59982b8d226de62d30ff1128a6cbdb8bdf3dfd61b45f229c16674b4fe15a537c82ac934fb408902657bdd52184620bfbe45a8138004026498c38c38007e95d5bde9bf2010073c3490c4d8020290ed974fce603f823e8d8cf145d80809b3ef881126fe31ae4870b32f5ff90b4be140658befd8d14828a0787fccf4da06ce198ff56af923609561fea8b5441e044c405473b13e5706e7f2cb75021a588102794775b5e37e1fbb83fbfd80ab540ad2679a8f201c81f20f07d74360cfbf9923bba76c020bc56f086e67003f39c184f175f817cdc9122fca83b0fec4a2b1a3db001f84dda578e90003fd0ea26b408f8080f6d3cb7254c0101de6fdfe509002017532adf8ca8c3fbe95a2d3bdd3e80b970334f3abd100b27a958aa9e2a019bea488f371440f05d4f13b45b880975b141565510fdd82a9649529620265e15130e9503ede42a5590c5807eac9b55b6bbb00fd65d5abccd80aa04d6513121933bc2a811af97e48108050a3cc99f0690f7a5123e4ebeba20251adb1d81dc03f66d0d02998dc080a61a3ed072ae0fec88a2df42c089fe65cd588e75d13f7c30ea1735b1c7ead027a60ad600feb39a7e6ce948202eed6dc567df040092235080579580b88d42a712680fe65bda8a4587a1fb50a1e63ef69c3f7e6a660ffe9e0804119d4d3f7a970066ec70bbc970203e2dbb17a1e1c4006d95a882ad3d80e14f2d350ab1701331fc2f2de901fac6b9b13dce4040313b5b0d6afc0807a76c6d686180fe1e5c698575501fc327c376e82003eb100517cfa0007f6c08a64c4dcf4ffc9eed738daa81fbd93c339553f04040daf9c303ba0802e865e8b2c36f01b865f465b8dc20463b18ecbb1443f44a56076f8c90801ac4b4f4894810158070ff305755fd22c1ed67ee8040034c8d2bc4f607f936cd6665411f0154538ca05af9a0fe8294d82ff003f88a3a4eea4600807631a62a2b981009ec9ceb94bf02060c0fbce79400409388acb55400080b7b1faa4d9af500611101b677402041d2800e112e03f775099e8072d080215c61d53e152fcec088c8356941fae464513ed33640af646d902fd708094feff369e7910055501824eb9b2021ab7d6f702d83f53c30f57ec7308011efa095ea25f01c351c4e033a220341d018576b513fdbd5cb117a381807f67f38da556b0138aab5e369ff201110e3829400fbf60f2be73f6bd37f5b657e6b40034fe7cc5f16a870420480962021ee6bc017516800df70c81455ad830d70610182e3d65168b0e0153ab138367074013dcf7118cafc8001c067ac6d8c8fdcd28db54b3921feac990155e6153fbc013778869b37f94cc89f42f41702a049dd1309241fe6be48f84b2b83f4322b4e49134f7f352e3de7690a503da58cdefd169a01ec24f29e6887bfec7dc1bfe086d7fd84f78bc2765900bf6c00f5ec9b1fb5359854de0b840254f826cb53527f8ad85279920090096c477592ba81fe5e37f7c4f1cc4022a143fd339b4819629fae059c5900345247befd00dfe91ebdb02b28f4063a73e18de0b080858f5b2b613930096aedbf138231fc3586335089304041b09ac0918e180f6fed42792e5efe2a128479bbbd9ffffaff261a9ee402ae994a374cce7fcc83d90df704102a8e73f787da61feacd58e30ba4c3fc4b2b5272afff7f5fd46ea8b42e1008b522e8969741fcf37521d187d93fd4e15508ef6e78a1e6b892824f00f9e16a18099ea01f5c2d7b7886fc040f1fdff36d24857c62ec671af510104fd704c5e22c01ffe46a4e09dda93f10487b1470da07fff4e461175fe100e715af35a1cc202726712484d2c3fe947bd4893d567db0ddaa0f0a9c0fdc6dbbdbb2bb61f72f6147c6308cc1180d7f12cf98d81c9759878c1b00fe80b5e1edca401f96b92711eb886c1831cabb4811687ddb48d9ae62710ffdfcbd4c608a7201833b5a4e75183f505c88ad5f6b880d64c8b20b1aacfa3736fe8530909fff75e261f4561400ede1402136987f4375eeef11a80fbdf35524f827ee08187647493ca14143f9317a0688080ddcbca7ccae4affded12ef61fc0204a0348998cbc040414848a90a07f7dec992ab2856dd016c58983fa2a61f89c45ddf11ac8400e2c337cd37407fffd00379528c2fd2992f77a4328202016f722116703edb645037bd85181fe4241bdd5c3d0cae2cc2880869df4f5416de3793c4181432d539bbf480a8ae1df35de2cf6d9817538c4e620193d3d4df3a6240a1603774b0ed48111ab06266b410ffb9cecac9ea5d1ffe280459ca0e83fc6c309c1e77587efc03178a14a9cfd15afa6ea5446a1099d76dc3570cc02fe683b4261d5808ca1cf4de56c90197c9dd15943e201648801edeaf63f80c635bdb47387ed495bc50666f10049d9e3c09bcba00c05eec27a6f840b9dc2bee9b6947f0b6d7397e467efdd42260b17968602cbcfbb0ca81cc06186f69aebef5803a779e8d40c8100d780572eed252039bb1694e1cfe3fedb79bea2b8607ffa2caf1837f26fd324fd01715891feea133e60c1623fdbc5592627b2b7f43897aed8a835033d7010a3f1281fd41f6a4210a70c01385e11e58a1e7fbc935d8276ce4ff867d8aec3a82202d81b12a23327bfe37f61c9e23507f986dc8348ddb8fe504c4dda82e61ff702e50438ae64688214c3eaa6a682c0940fbd745c6ffac3d9b79f8bbe097c9aae993945407d1427241afdb7d688e8fee273eb0341bf326a81bb60f64f74caeda693b63f3575b5ee2a857ba82a0e8baa5039295aeb88517a0bb5202d2b8ff5412e20e50c995a27e97c8bcc3662ff00df1422f3e595e0306bf7bd117a7bb33f49602970c580d04583469a2d9019df5081a337660d27f338985de041a4afeba110bd4824407ea29a756100c88096f56ab29dbfbaa7982dfbb422e60b3bd9f02281ab8e39910ec6cfee9c6d3b85fb16061199f2bbb0bfc20d8a10c36bac2770d6cb10e9d1d707ebbca92bd84ba0621b2fbfd47e441a0997b8cebb34813a584c58473f2e949f62109a24661d578d02a6af324090306bb6e9ba583a939d0567a4f6ee72da84ebe73a2099fa922e28ffa403ee9117cf0a54777a05490e37d850ef169b6e4e5029daea0ee9a95678e4ada903838c047 0x120d409b4b28a4c7cba9655e6a3d73ce8bc598452fda04699bb8c51e00f278766d8b62007b7d0d8fbed4903f64dbd9dc096b5ffe6c3d0b92e6706a36d526ba7338ca3552940dc00407bb77fdc4e401e67da04d257a00f9028aef8829ba822f9886e137b0c022c6c212081ea008fe7af865854fb304c276926687d2a28d54c503e3fed2684530b371fe4dfff14cdbe0ff8431780b0c027fe6e7943ea4d83fff33c74751361f9bfe7aebe923304983a67cc29cb80af864f661d883fe63de685ae7621b50911e116e58f5e6dda0ce602c85e67ab83128e63ebe00c9197eb69ebee01ff167800fd963e023560007ae9d92833848040b690bad29220211d4203d427280fdfd94940557f27fd91817719d44c1156322f2c314a0298a3460fce0d0214a0880584a080380b5648e20e3f04cd2c4aabb21f95e29d999d180fdd66fca01cf4e7f4bdadc357dfa3fd6cc99d53e781f96e6826b8281b04659b82ca5f4e84a5d691849dd03fb491da8afa001eb45d6a38db8010a3583b18897b085cf668e349f0d4044bd8d0f9d0020d922687cad8010286467b36e0807f550d30548a80404c49cb939b60210d10d41cf1918fd7987a21e09337e5eb3ac330bce3fea5c47cb576d1f9c3fa24712ab0ff4144a35f6d38804ea85c05183040360eb39061931fc1b529a46ff9d00809b70d58e507ec7f74842cc7c3f62bf929fe6ac209d2153df82cdf075cc1f4dc8f06810ca4fc3aaea1c0702d1fbfeb68dfcbc0683b3b68102be9b1a5b40c0800a1db6ffc07040500af8a79a422046b2c4449671102b00c80821a517c9febfd2aeab03f4c8ba1863fd0208463c966789c10026a4a29fecbf7f3f3e73e8eb403f016a7854115320166c0934466310025120f6d7a407f648794765197c08b13b4042ce02037ae6794b22f100eb13868935f2816017bb77bc2e409275a459f450203b1b831968680ffa5f355adaf007fb115b618ff2040b5ec12302a7820ab47258c0100108241ec884a40080d0d139ead8e4bee3fbe445949020729b15e58aa80fc9daa6b1899807fe0c5627d6fb7c0796fb93efe2020481f7d80ba53101186a8387c600815b568fa0ecd03f52a22db222079f9e08d577d6680ff43462a6f3c10815050a76fb052c0e16ca658f73a9fcd5a7703c6881032cd1fefc97207f8d8de2b85f903fd306de0c6ae01f0d7149010b000fc06fc0c26ec007ed796f57c1464c1715502aa46181f5cec03e3cb140fde66cef4168c07ff847f2ff93ee3ffc7a302547742003a6113f17210ff4990ad3fc0607e429bd664037c3fc64cb18297c36047e964acaa7c101277b5f3f5f40806e0428892ac2c0b00afb9643bde05bfa51d3683f0ffcccb727d3ebc804b72fe7b14f43f7842fbb495b91fba99ceada33ed03ee865bc1fa297ff67f43565ffcc1356e77066ef39fa73e782df5cfaff5c9c76afb63f8302dbef270dfa3f5d30abfb2f791fbb02fe5e957a900d4c0dd4c56a87fcaad39a4ad5ebf7d8455e518d3204a8825295368102436c9baba3db7f62f9e07520fdc059cb265855d41fff29c8c1e1ac10356ee4b4f451e80be54800a42a83e6e97a9c73058df9f78d2231e66b04bc3574bbb6327f9a99ae70f294bfab3eb50bc0131fc954ec0314ed100d9a73c244eca7fc409b685ef704083d99cb50c4e2022271041bef6aff900ba4f2b0407dde46042426bc3fffd93cb32934dfd1c121908949301865da7180b007f2c0de1fed0dabfcd21b7a32409e02a92794c5737502d7c7946275d87cbe845c739d82c18cb66df126bd20007676fff94cf001ac5bed246f27f80160ec7b8183f8585a66cc0091fc27bb1e8864210143ec7270c18e82b25cee229ef83f52eb396721792062e3bf65cdd32fe7af3b7d0e78c936a1a33af4180413ade0b4098201ee23fcd0480601078f3d65673ae3826b5a6d641ec03e9191cde3df20200ec25a412c602f6289336d6b6308019f2a7ec47e040832d38808a8e208cb0d10a3b9c0fd7bf9e12005637d1afa37556ccc3f17648568e4f31f4bddccb7e5c9908af0463a87293837b6ea4eb0280416f76bc0458001fbc56649eeeed4fb6b85b2c0486783d9f820f65123c025c9fd3df3f6603efa483fb2fa0fe602c1323fda07f5f2add9505f93ead0fd73973fe9f9c20913d16ecefdd3c02764d4688027edf2fea4b83e77910c5dc77d6128bf917298daf0a552d5bd3ff80800178707c69e1c013e9f812f3401f900dfaa71bf00fe8a60624055b07e51afeaa90b57400284894b9a231fe5fd9b193e3e0fc36e949b7d6707e6cefacc4a9c13f879e753d6536200f79dfc45f000faa983798df86a84b15e699c851a48191860f12f4dde8b3fcd7c15c6cff719884060e098121f22dae56c23b82d21dba495c20dc70b461913a8fd6aa0a5fd8ed483d0655c0146504034da4e7d9ab49fbffd35b65d4f0fce066301f129c7e536861c8210cbe89baf92e8054e1fb8c46258580afaf28d7c65fbe8815446e7a7a2b1c262db3d65d2c71f4cc4f31b8562903d877ac5438507b25a68b29b4843ff47ba2eb2f58dfe6959de9c86b0fe0c520116da707e3787fb175d413e34484001a6c2a18ad905332cda701e5bdef5ff7b47e11fdc820776040038599c612af1f9bf54022eef0100dc26d7bee1e880356ddb3aaae23f97dc81d8495c202e392fe520838fa0780ada228dd7bc891cf3fd51141a244ee46ef6c1fb42da7b4ac87cfeae20269c15f680157b384a9bd33f019e9c5db05fe00ddb898f1c4c4fbf8f960ed9d9980562c44d9bd8fbf2725130fa8d05fbaffe0cb771613400c2f6651c7c82df31a7ad9d51c0c1a7b23bf05d20950b54abf777501a33a369c88617ce986f1147e7840b2ae32fc088a219f1cc577c99cede7a0616d142368dd31f3c5dc43d3e86f4f29e6521218648e1b3f241d06d246943871d97cb634f93875d7c0b3a9fb891c74207443d3d25f4d4dcca8dc4336aaa8ad4d6c20cc15a3e31477ef774e6a06ff3c4934590b0a35f295ebbcee7dc947e9e5dee8413c1b14a5b360db55e76b46cd1c51d923991e731da7f941857ca93853f511a83fceda2e0cda8bc88e1f130c0e1b40fc442b6ec17016dc41e4c3df7e195b82d21ff4b788e342d2b039f11db3578688181a40ce0e91c34a9fbb0e6eb3be4275933335ef34fea82c5d0d0eb486d2bc4daa6ebab73973ab129db7a1c109a5a2ec3d90494ba6f2d0f106c7b818dd9288ec61a016e5c7d719b0c87fc8947553fc1f74eae29ba1 55 0x40c59ea4cb258f7ee6c26af6900cf5a68ee8f6a4da015e941ac493d3fc195f4221ac87df4cac8567f98f506419d22b495f91a5776cfafb4133ecc2670eaa87e31549d9241afe35a496fa84d1be56f5ed0c8abbdfef17ce101b2814254d99c17a4fbac3fced28b55ff0776e103d7abf05558cc25b927c30ce43763c1305f5f9bb4489c5f81b094f6c472402307161e7c3282f89ebad8eadb07b1df3954813df51fff468c052c09bf3868173cd81052f2ebd308cfb7f882d985e55fadba7c1852af400bc7b0514e8681cd19bde7016cfbfff200ec7b8a0027030a3dd544051e1aff662127f5d8d9de3f50d02e3fa2e2065f61570e63f16e14be64843444d45b7e87c3376bfb0301322859acddc5ff0a7c4137eedbf3c8d54c45214810441e28c9712f95977b8c1af49fa447d5db4860400017353e7b63807657c0ee1197078bf93ca3faa9f51f72d9329d5409c0695f6d44084ebe59d9e482300866a15e36351fd2dc5e39f2aa3f7ed368c2d77f84ce8dc6d3b4570254397029e9c5fac033021d284c013f16302b6cd80c28c7e585947080b5b0bcd7d8a055e9931252db3e509a3e84b9147d6c49f57991f2ff8076ef5c1ee1fa14dc75997f74086dd2b34aee081da4a235ba8cb016cf4b48851620741d533ad6b9be87f13c6d5b257aa515ff0d5ddafa8fe814fc57b204e03c3df93aa41eb10f1fb3eab7f7fe7e7d22f0ef30eaec576f2a1fb4b673745287c06c1c4868f87c81dfca9e580bab02640456d1f671f95387d21933c3e92899da0815f7979f3597e7be0fa5fbc7f8417aa208278c1ede04407e6ba915060d80c229cda3434affca1d8c827a85f94b89ac05e35bebb0533a312c07fc46caa28fcc504c41d4bf1b1ca1497d202f77cd4074b0d0794b0180c74f851122c3046a3765c18b59f6b2aab86379e405ffd29dd3f8d810e7da9ba042b02c61ec63510b600ba2c0b955f63f9d544c0889757eca072a30ce62fb7ff0bfa2988dff54e9f62fcfd3f877d88a34eaa80fbe1e6f01037015c4420c068c2085a4ee7524633f13908ff72a25806f5bf7104a1d00be98e11c40d1f5ad7f094659fc022492d03e58380e970ea97921d018ead9ab1e19a184791522febec042d86058a5af80fb153273648b02f2471e25d491f85fc1dbfb12e4084b507c449aa82426ef919df89055cbf07579279f9fcfd265582abd528d190287a280facc22476e64ff0920ed716479f987fc7a2ae02c17e54e8ae5e29813e86b9a83fbf02e2d4c9fe17fa05ac80bc8082a3ee0fcddb1543280e984e8e15897018ef2d1652cd20994690b1d19cbf27c4816a5146848a5a3ce26ab2fe8bb8f96ce599f6d0ab9901341c03935877f3df1808b5a15ebcf2d01318f278bd46201b188df014103ff7e7a87f6ddd8096deee4b750cffcfe36875f8da05561eec4a114bf044cff0c12937ed53d191f601afa69a9c16842be02929bca9b2893ffe9a30a411df7fa3f0bc85e93b0a559fca4b8f960221c94c8d89f3f0e092c63e380807688d004e7f2ff81b4b9c6ba99fdbf875b10d6241991ea7dbe2267e41b35edb45fcffe01be84686b9f9cc68762a2333fefb14673e9757e2da29e7e2cfb034362449f3011fc889def53fc2c0223f564e02be80de23c9c247dcfffa870cfaef51fe8fdc255df33c1f0af762a68bc7f145447a0e44efe29d6c95b5489fbd0c4b376fbec0d42fdfc9f8ad7dfd92bbecfac30537b50767c895ffbd9d6568e743fdd14a14829e77feb5e4aa55d3901e281c2f3061dfa520083732893fec1645965f5980f0791e2f0968fc7fe83fe327a5fff4fbb9b2d8d3fd1f843358a538bf83c3595a4f8f211b793c69b79c29bfd2ddb467beb7616ebaef128085e99efb3de8fbdc4f5bec6831fb49417c91c763ec64a3f06466d7b54cb5e56abb10f1e47971539da208383ac1ccb7bfb255c84ecf0c7b94a703b836eef5710822bfdd75eb0f2177736194116e976aec40186850c73c69720ffe9761b4a51fdf924760c8ab7dbf65737ca912097f4392330efe6afda915a506eb6e080f248cafe21c09be7b22f04b58110d5fdc75be2f5effb88711cc9fc613fcd93e97c1193ab5297d957f1ff24f300eb0f586fb0ce65e3208b7afed4700ec4de18d4e4d8997fc700309953d2fae59fc42a66cdfcec46b9fd8f23f6acd099f369b7f7cb73e72bb4b035089bb1333f9ee22201071970c0a4e6e813c49b7dfb449e980715012b041a8dfe960bd2f2671e994bd61c1d519c90f822e01ad0da8e71a6214be29f459e0e55226abe5e41ae07abe4b221813bdf40c20b0cf29206c2bfe801ea4e8565393e9bf6d9f3acc41fd8abefa8504f77afe766603f0af1dfb5be64c1a2aa3d1a50d63a88957bfe857d38dadefd147dac2093422c3a32b38a4b7bd132d332483db813e45d339fd9702a26c777cb761ffb15b31ade3a3e888631fd185376f9d8bd699216fbc96d69943cc2048e78992d302406b599bb2b56e7bfe2a8cb720acfd1432c4f7788a2580abfb5ba71c09e90f14dca647e2b09dea108baf9d056ea23c5a9fd784bfa1ba433fe33604cf9d267e0b8fbece5534fb45c8da631531fa213c0e14cfe3dff2313b5d8d17e8a1d03a583130f299cd86742260169c95b389753d9decc8d37bbd7cbb3e1a4ac47afcd0d4438518b6065e6dc759debbf523fba7e36d97e9189f16239e4f9a520cb628b7dfe98b47ba6945c691f6baa6eed888481273f47d5d0c16ec2a5b3a9dc381c1870f6cbbd73a1ebe51eea71a0156498ed9301d815d0d2fbfe2074251b9ec96bb9c8f90e5026f8aef0190de871af1ac9913d4141a1a19f343437b941451a3840be397635574b079ebcf716ace9e84879f96a386f048463b696df2963cb68758627164633cfd7d6cc01da6da11e060082ff7f42d41ba08125ed7af8ebcf9f26e2fcb5400f0f05eddb4bed921292045ffdb691de8327ae5286f6fbdcaee5bdae74faa8a0e796bcb34309c40ebf4f1cc9b2773954bc5c502716232d6a1c41e5fade23ca26535c156a1db17f5147dc2ff15d784e4e94f154db027c64d2c21562241b3dfe055b2bc37a881d889d0934beee72c1b612cba62af6c5635ca77bf2d44fa4fd0fc76d30286ba27a7262e05701ec0b9d994e39ca520961e33aa54f38f8 9 0x1901801701601501401301201101000f00e00d00c00b00a009008007006005004003002001000 0x2017800805e012017801805e026017815807c05201f013805e04a01f011807c042017808807c01601f003805e06201f017807c05a017807807c01a01f002805e03e01f00e807c03601780c807c02e01f00a 0x60100060400060400060100060400060004060400 [0, 3, 6, 9, 12, 15, 18, 21, 22, 23, 24, 25]
def HCB1_1 : Blk := mkBlk 12 13 55 54 0x23910b0ff7f4a03cde29137d8540889b2758deee0113f701b7729c01eedfcc7b744803f236aba3fc400871c0a8e94b680fa900b1debca01ed266cfc460a64270104775dbe47d0668d3963cc1064621cc88698a3f8bb963d79a034630764dabc008806ef4517b4f0fe2ef0f8a90401f57505b6958003e135ac4f67fe086d25412b0d300f8c3fd55b6d1e2040fcaf6428b342a9fb1ab693c666380a2030ea61b657ecc10ceb01572556d7edb303dfdf826625d8067c085be522240efa04e5509780248394077e3880410431951003306ab2f9c0c24eb0f763fab3f5ac41fca7a0dac5cf06567ed624260807b907c32cb2ac10e4ccd5ffb34c21d3314a037f00404e9bd98d180086a1347f36d8e109a75430540cb244a674617a61443f8df54fa6f108042ae2b4faa80f0efb9b41f1e620aa7cb165e6804702d7fcf6ee007bda840b697a4906dfd70088131210ee967318bf13fd30edf6a9d649688f162beb160f7e77653354002675964e138c003d5caabc8c43388e6493332c1a30ef7176a2ab26a24eac477bc69ae470a25caf07160657d8101d97d00fb8ab660119582080a946d2e46440390b5cf405b07b16157548ac61691ac0635fda02170c4b2af9f404103af13e8ce187e311da9a5feece4d7217c273ae21302c54b92d12414847a731c8147712ec7f3985310aa1c7643c1ea213e5790c0875e45ec9e92477e8570fbee458819a31aeb63449a1f2144294d00ca5bc5fc6e9b5733cac 0x9415edd39ed781c91e2843320a881830756499801b2815446b2700825ea8ca45c80204ab952c502008f47f302d11e01d0b4cfa6800c0848e53aea59531e49b9fe7b2460791bb6c016fbfa10c9509f8d22e92be011135d0821ab9a959362007d33e9fc56ede206103bf462c007ee327b92e0001e7dd8c4fa988088022f808494021e21e968fdbb08440794c7d22b2146f9f6a0961870e531966a4a81d50018a8883c07daaad59e5638207c83f8bb2d008df9ae3eb8da0203fcf50fbfe007ee9dc91d63c01a867b9b71dcb08a3c05c0492261f428dee81eee07bae22d3090701e0df0d76c344082fdce0a8c8381f3d6e5ed31b807b66823a967801ecc208137200082ecf32b2020c1efb9d504b60087aec6e4e4fe2c1e88646da40e90810356044877f214716fea393c07d1042bfd3c201d178a648f0400831810aa0487d1f8ec1b24df20e7fb4c08da53231fb48e94ff99808265725dd842820e897d8c3a600639cfe546360021f10ac6d110a06efa5a2b3cd2a205a7eb6e839d07fb10cbb823d4249f18946b18e0700b282f7772020e38f1eb62b5080feab9bdaf5ea0bbdbbf57854e8d83ca4b12cbd2c51ed4f830f006e90a86e900701d9962b5c66a7a83c20143d97e99b74f3d56fa7508ef02123c43591fc790983e60da7c7637b477ac5227d8f95db66b48d18158d4a37220e462e96a9e987fae3d4ec0077e65acdc748c7548244a6432454ff73ab46afd1b08 53 0x203d9e61e98bb8e615dd31af85287796cd5cb6f0bfa262cafc56b2108cb2593d905021d47f4de59f9a7f877b831fbbacde52f23cdd5eb5366ea3ac750409df7434fa7771cda0825cd7c1b6f1820179be585c6d5b4ba76eda44335139867c11ef50e5949bf3eaf6365c07a007a34613e43cf5b1115047c4887b0b37a29d21c5f96f322aa40a0c13e5c264e32ff53f54d26af76d4f64f3e8ce34d397da065837da54f5a7ae7f88f765404b3bbca77bd71ee5919cbe3c19cc832e59f9884879bafbac06e752df3c83758b1607767e43b487b66fc410df6129d232d789408d29c611d856d23ba0280b6740cab0a6f44e59fde0cf8a4f7bb0455ef6f24cf396a7dc8b5ea33bcbc4a8b74bd0a3108ba817812f0136197168ce78508a605fad8c3f0f08e385970dfc9fecb17d9010204b49548b0c80b9a963f484f3ff5aa76b4b45a0e4f5e9f7831efe89afe41926d9a649617bfb413e87e97d69f0e1f98e36649a38d065dff22134967c8ad0ca2dd97bf32c463ced98621db40761bcb52c2657313193968a6731992c84c1607d40205d6e096f7b72f92d30d5329ed32c4084775930f78255a9417e112c8a1d0d16c133cc42e39eb58487a3679238734a8f27b893797714f04a55958ef41cfdb13c644831f9687736213f761a0439a82562511b2533f82cad16e7184951275a24979442b3396f034f793d4731ba1db22a5950348e3921c6bb23d283 10 0x1b01a01901801701601501401301200b00a009008000 0x8011009802f008803e007802f006803e001802f000800200b803e00a803e002bc2f00bbc1100a441100580110044411002bc2f001802f00080020058011004803e003bc2f00bbc1100a802f008bc2f007802f006441100580110044411003 0x100040004000100040000040400 [0, 2, 4, 6, 8, 10, 12, 14, 14, 14, 14, 14]
def HCB1_2 : Blk := mkBlk 36 14 62 61 0x80c3ca98325abd79ff169f013b1b2547f76a3b1ff4db549ff89baeb6d879948017e3321d2ae1cdfdd9a3ef2dea56180084d37dd35f43a0034d9504617cc87f8fab43c389080200600f902e284008009cd9bc903671a004e17bf1f61bef7fce18b6fd60400201c97a25de2b6b67fd79ea791870e6dff9de8354410e317fdb9378dce18961ff3b1bca67955f0802ac1e5e914d4b1ff701e12a364730800e8bcb3d85512dff6fe7d5412a86d7fd2c7358eab09b2009b79e83b780a87fa08069f785bc01fdf7be7cfd72c677fe4f46ce713574e00a4e41d817a26e7fc622ba3fb45caa01eb0a8de36b5617f70db204296b7a203902c994c8ef7780273e07fc374d8200e8b99cb10e166804e64105313b8d5fceaa0d6c705ab98108bf7def334c29ff024b1afe982b8802828679d3d642a00dee52cd6eebc97fd54da90f1302ddff437cb58fb11e47fff50a63a6e907a00219a567079c23802e8319f96f60cdfe20d0d71a430898026078555f0c7ca036228181178e787fd907c8ce339b39fdee2362c2776437fb8ef67dde19265ff99931664fc03b7fee148682f68b8e0000c834e8bc17f7fc873efc411f00e003743d8ef29b297fdb3f204e8fbd2e0015a7cf6caf46980114894a4cba3d2007c354ba49eb3c7fb6c7d69adfc5d9ff3fb8cf7933996800eb0e818579655ff175eacccd9fc77fbbd69efbf80385fe2981cba455b478025de90be5da01a00235161effb1d88071f118248c145dff3ae66d8f96d6281f284b45a871bfa040bed388df7d067fba7a2b0c453589fef0c144ad906037ff62a5cebc8f3c5ffc367fac4a71328013f607f403b5d1fee0f3af35dc200807afd47d0045c02011031aea35a82e7fd94f5b8a59ba95fec71a0fc17f95a7fd59fa65434b38202ed2ac6e49518d80963639de13bb7e00d19828b0b8cf180262ad48b81a0a5ff06574f19085717fc1d0cd22dd57fdff8f20c211667e78085f52e7d5e9775fff8b0aee2c05ed7fd5b78cf2fa8d2e016d1fe2686a9c3805cd7613e2bf41201632f19a15ca567fdf154ebec396c600a12b6d2aa97ef7fadc69e787a9cba03566f9ca092ad37e399b256a7b89e9ffb84b5302f8bab7e8a2ea558709f6601252d3229d10267f9bf6cd2497bf120334f287cae3f687f9aa2dcaeef2e8a027ef962c7707907fea8fd257e9a215fe85d0db301fcd77fe87c2ad57f3462006cfa4f0dc910880097d6ed98b20f9ff295b53a51405b807a67b86fe329f1ff827d2d443dc327fd68d81e5be7265fed9fd6b85323e78018117b452d5ffdfeefd6be23947e77f9393e3ecbe714e00528ba16bdcc9f8026ee954fa8039dfe1acd3841dc3437fa77d0fa8f925c5ffab6e3b0b6c1758022250b612f9b05ffaac43fffaaa967f550592da69b0b200446e698afd74b7f8c092efcfae4ddff91fc37599d2ea7fef652551e01eba0360dafbabfb4e47fe2646a0dccca7604e1c429d39c2807fe858a838cb026a054d26d381077a280ce5a3b54249249fe24173bdbc00977f7738766c81e66e0088780973e7235800b6fb07d7f01420036cfe17ad93c07fcead76878eff7dffec0599f2cee1c7fa0870048888001ff1d58c7a721a0080527932a1353a1e0045dc14c4aa2d37ff6a5412f2b0546000da7abfa3640b800d9a356c2d8b4e00e4603ba1cd1ef8013752b7f1ae279ff89a7a5a842eb47fe3b0053d2580c1ff9555873b4ec817fe63cfb3cc6fd59ffcdf29d8696d00803b39fbc766bfea0088a0f9a690ee7800e30984711c81201969df2c791f307fa78396d8034752000f6ee6aaa6fba7fedad5e66e850d1fef0f9530fea1d880817dc916921865f79fcf18b87372e8101b22728ece072012bf7d07d8a0c07f65fff336c9b2e9ffaff5cc80edd177fedbcee7ff38a4dffb807229cb803a80291fb3960df2fe016ce36cddf83e68000cffa1f638c99fedd7e68aa714ed7ff4048290b740e5ffabe7adb9c03b8801c5e75c6dde6da00377a145c1c74a7fb924677ec37fba004d0d31d3224bd7fe2380a5fbe6b4e004c54e207a4d007ffc5c8260d1396a005658cd48b9ca37fde1f3e281ef6020018bc0317c45467feea442d97f16e1ffcdc44a00dd51e8014a395d76540c60170c4ef95052d98004166ba90ef049feb963f234d0781806438f9f1b7621a0124e7c0ab7c0957f223e2eccca6f8a005fb696996b4bc8003f623cd8e6b7a005aceff143d6707ffadfdd84203dc2003b45abdde5a637fd8574b9755d922001ed581d63b00080564c13c09b48020035f6798fab1f37fc94122bdee06ae000370aeb4f2c668001713949b52af1fd7248bc869f68c804928ac288c9091ffae3f99f6a5e46805fe2db634a65ca004651bee0ee43c7ffde4a7e2ccaf0e00ae8091cce0d68801877294d8004f1fea51d00f22f78a7ffb5091a1b659a5ffe3ec21b69b4517f869a097c3b33ba012a9c6aa3dd4e6800e18f6a7f6556a003e5077a755a1a80368a8b71df0b8dfe3ab574997935e82de3f8185c41a2602ffbff400833dc7fd74d632a8a0c59ffe41b739fcfe92804cf4b0c9f05185ffab93319192f5680087ebea41c5c31ff58499529609cc7ffe340a499fd3460153a9c91a8478b80019519eed25ad9ff8fe3b7a8b49dc80a098fe796e9581fcf5bbb3468d79280050921a0fdbbfdfe725308b9d2d237ff1092756a80c12008a8f33603afda7fb4c72118a4748e008ba3d0e88b7847ffb4d987150e44a005713196dea8458007f1ffa05b1e21ffecdf00694680d7fc4faec4b062761ff5942ab473f58c802e8a818c7ab9e5ff3336931b2308e80488ac97e61dd69fe1428a1e01fce17ffea4da43476a1200309855efc7f037fef9337f5398df200360665564ee307fffeb384dd64001ffdaa3332a8f1ea7fdc02782c6b63a1fffbf6771f5cc007fc929b1c22420d6007a9b2c0d1ef1d803ecfe3ba0bf845ff76f234f7785667fe0f327e723b16e012c4afc3d573aa7fd2a546f99576b2011d48e453fb8cb7fe64c6a539d7dd9ffcc405cbf14ef5800c33c58fae5dbdff8674f7642b249800c99858aa4762dfeadc90bca1593d7fc972f82f817cfe0072061aa3c6f167f6cad73cef36ac9ff6bc420d56c2fc7ffc12551930b915feba23dac6dbcbf80574f85be474de9ffb09572c6239557fad329828dabb75ff5690e6a844a00801382e5edbd6069ffb9ecac71864887ff651b443138002007bfb56c350b10800ee53d34087932003667b7d2844f47fbae32dd3bcb64600a6285cc7665557fde2559008500a1fff516b28342bac8005c814ccc1a311ffbd1cab3c51db37ff1ca44a314a2adfed4f05e0ba11ef7ff64430f5adcd8a001a6d4e8abaf1980375513132811ca0022a51b1be4b94801e1d7af7df5501ffbe3bb26850a197fe4f2cb2c708a19ffc906e24471d5480119dc29fe5df2601de6d670903fe77fda3d076abbb3f9feb5937b031a52b802f7dec4e6cfb96008ab7fc3087fb37fe91e44e178243e016bee1d89ef3457ffb1c8c13db81360060b09023bcc197f705893e37af152002ba1833931a487fb4978d0101a762006355f8ec8901c801ff87efec7578dff54246cc99633c7fff17e03090c16600bd48530f42cc57fe91cae3c6c2725ffb9f93ba8fc0f67ed09788d15f31a2052505ae7e968bc7f91bb16d96ed9120091f4562706168802c543ec5c1290e00e66dcc43c6e187e7f3a3b717ab97e03e33e18229a77c8056934f7f9f38e6008140c679423f37ffa5a71014c7b85fcdd05b0b0fcfff7fc1eae4400cc0b1ff3429d4101fa4c7f8abafdeeb1523a056f11f9bcda9fd8007d2741160bff5ffe9136218ca1427ffffd9ba1b2994dffa0de1662fb4887f8df7f3edc5bab5ff8ee48c22c7a44803df646c71d17aa0144cfdf68be1277fc9dbc61a1c8049ffe46f05069f10f7f57cab135834a91ff6cde418d693b27f292c91c30e8b1600515d67a3f1cda7f9e5f082db2a45e06d4202cc0a279f8109ea0033d35e01ff5c39aa6039ae07fb6ba0814332199fe16dd6ef73f0fa803296d1a1bdb015ffc256ac43ccdbb801bdac32144c959fea2a5f1ffeab00801b1c8fac30c91dfd91f216b42a5db7f8a23e7c94483cdffe52d693e05478800b2047f84aac81ff158c198211acd7f6156d8ef2ab6da0094890c0eb3aa37f4b99642beb808a001451d8aa5c5417f72dca6d475771a04b880780f1a4b07ff8019e3620126a064e3ec6f4128d77ffe66f60d94e05605e9010a2c92f528105fa6832051401fe4ecfb893e32a67f90dc6fdee494e9ffc253cd81eb337802449f809652bb600030b7701de6387fc548f6b312598a0053d43c5a49e797fe13d67daa809b5fefb49cd019e5a87fe803ba658b411dfed456937fd53b27f93a11dfafe6c5601fd60daef5b98780146fa03a1b9391fd8e2055af8efba7fe757735a7a01e1fefe6925cc71103802055df09ed9f0dff8679ae2809f93814797096391878e016d5a8ed5823607f9ffe1f1762dcce056c24ff9d239848103bc1e59292601ffdfb87d9c4c89b7ff94ba7e3ea5205ff83f188a91284a8068e5e339a40289ff6f442d572b70d80a631d55ac70dde00d5cf5d9766c907fd4e7ca53cee5b5ffd99124a181753803590a0686cd851ff0936515ea3ba67fc2c5a786676f66019b9d6129525fb7fbdf2f68dc9f28601d20b52484bbc77eba3bc5b5cd7c320131154bddb57e57c9956311687db7201143776b6aa009809a3a0c67fc0ac607619786bbf17cc7fcc82ec9a8ab0bdff32b9a143bb49580366e39fa25276a027ffb0825777507fd6756ff04ca03e033ccc59b16fcd480620b3c8564c461ff022bc52261fe07fbcc88dc5e88c8a01892a991167fac7fb6aae2ce596a49ff170992af0fe008084101e1cf8249a00bfb8c2f857c2a80b9c67cfdf69111f885fc7fa893866802a831bdc840995f17e57d4d4fc8cb80819f332c46d2a5fb7eb7544cf29a380aad6f75beade55ffe35496e24b3a4805c2bd1d474fd11fce8d074386cde88044e124dd6c3335fc3e45f0c7c99a07faf7c4b66c3d7b6005505f3f851e68805d1246669fafedffb578f99cf367a7fb8f283306e8931ff86f0df0223acd7faffbbc914c5addfe9ead022e2dc5f805bbf3c830d88e202744563a5bdc62802181db4e71855a03b11ba695e1f287f9f9b1745f037b603158b313b69031811be86c0a751b3dfdb85ba133e45437f3f7487d46cd47e00f617eeeca2a977f4736184f703fc9ff6cd9f3d63d41b801fe2bd9762d9960069a0d35fd6d2f7fb5573b2734df12018d638563853307fe042bf348340c1fef8df9e5212d057fc9c6d279a5c7220067b30cbf3debb8048961eb20e643a00a26e510fbeddd80ba275a982bf769feca901bad3bace807acff763176a12077c6793b0510797f5dcb07955a2f6e00e5d760b14cde07f53fc6e9f336605fee537d47d7ac9a802e9ee3bb4ba5d9ff01c37c40d0303806ded3039d40fd5fcf8c1fd64dad2a7ff2feff9451c0e1ff844e23942d95780937c4796ffe03600a77ed75976bf28020cc0010924e91ffccc019d8a2d897ff192ebab93bdb2025eb078adfb7937c013911591683b613dfc3065ac53f17f3a09c03567cc3612070a0cf5fb1ce80e6d719318d41da0017e7032fe87497fc79f22e05196ea002dfce3adf1a618030ceaed5e11c060153e334d47f22980959f460bc490fe025ea80d99e439c7f1a11f67514b05df6af8630ee370797fa72a691042bea9efc61a5143df0387fad4fa5989e6176016e1a9b7556c47808b108f315b3959f9d9a612cb8e67e7f9ecf9c6687ae2a00223ed974cc7ed80153a93cb320efdffdc7176e433fd37fcea3e6b63f8001ffb643aa03abf087fdcb58d3d73f075ffac50ddb99f1858009579731d62ce2019b8ac4b2165be7fe04e6a23911e1a02d1de74fe8265f8004d2e78ab71c29ff1a03107ceec088908cad68a42f6c602a2ff91d2b140c7fffe405d55f26edffedbb2ed36446e80692c3e09c69c2a0003d2ddbd25647800a1abc2bc192fa02d2e59a556a8ad7fdd17bde709f8e604b541b0821ede77d2c30b246d9f3bdff88e85d69754a77b25423647f89461ff0c3e14e28601680f0faa147d8ba46042598b3a3b590a808e479e03b99716000628631bb5df6807265eef3723dd2003839eb33b02fe8020d24c22f4324e03424dbcfdaaa808019dfa12d41ee1e0311f28d681447a7eb0b5532f865c21ff44f353bd755ca7e648f83b6daa765fc39d2f9df0eaf781163d783465f07e023a6afa8a292817fb4cad997995c7e00bb1594c065a2680064a7b28de001e02108c805af73dd8045bd4e3a1f265e00a13b6fd9830827f5b4453875b7119fde42e9f92e26f88040e5f1c38fcc91fcc6035306e221d7e2285eb91cbd5e204081eaba2a4de7815b5d217f4ce9d2002ef605ec35af080931b8bd5cee69a026d25dc6c1369a7fe3003a09f472f5fef9fb0bb4ea99e7f0c6eb204922172010236a4186e44d7f33cca1402e1eda04a83502bf2d8427e4c7944daeaeafa02247c1731af109812773deb72c8991ff5c09c21c7d19080054d8f5eefd3f6036f0204045d9a2803316d6dc2526be051216fd372de847edf3412be42de0a00ab3e33b7359d27f07f062776b04adfadfd95c807a3637e8e6a10eeb6f5020e3f2b002d73452802306837719224e00d0a236bd5d954804dfb47df854532014ca4a5920e5167e6f61ae19ad2759fe3cd5f934829f4813b560ddf5cf3da04d68d6cf502a2875cb6d2dddcbbc36053612d5bcb857d80286433636aa361fe6886967d0f45e7c4d23d62ddac37a03868360816c8e17ff5f304ffe6c5ee013573d4f5f93227da809958393b7b208c573644ae9832818ea6de8722b2da017ef1c9441a24b804e2c9bb18d40a5fd0ad3734ec5f737fbb1e69fc19c331f7e30b75d5516227ec0cb670154a7a5fbe20a47b89f87c833be041e63339820984f724c630092800c7eb9e11415edfbec3f6841dea587e97be13f770580e0481dd9edaf931b73e32cf0238116b656c4ff082f9378c7bf774342716d65a0846f5be0685bd47f5fbad7db15275e08d9265a68b4acb67b5b403144db08621b497dc180f57c81420a1b777c5dfa1a76697b16adab07cf8fb04849f2fda15ac959020b7cfe8440643ae4fc1b6a04549f51d2502017e77c1790fffa2d609fe611b8f34abb9008cfc2371688f9fc004004eb170c17f41b9ec7b7c8afe31117cc622291947855fc6557de21bf730327578ce7f0a 0x203d824211d0c7e4ff4a35ef43f9dca7f7b6765bfb4fabbfeb9d4a9c087a1a007a30031ff76e100aa3575a7d047a7fd4e04e78dec7dc00304ca61be2826017ce4414679600ffa7bac6a38c2007ff23b6f8b8c7a6c00bc4884e21041dff3c94f92affb9901362daf3d77b367fc61dc697fa2793fdbc45bb88a5fa6003c1428b77cac5000c489748ea6b4801231cd87d931f4029c9048fc9adb600235c69bf637dcffbd88f37d50dcf7fde38d6f40708ec00ec4ced71f9401fde2e4fd1410280ff0fdc4868fd1e980029a241c167c2c0078955ec028d11ff6d55625f1d3e100ae46e2c3de96a7f85dd4e4316dc8406d91d6775d562e00d2f9bc9b6c851006119e6d1a72df8056b33225e59653fad893ce609018e036437fd3914f84ffea170d8f667ff8034ab193ba6e5f3fd9f15799a0667a00a235103a9e151007d0742eeb35e98016625be116a1bbff653aa9d6e6dedff363d38ce799d700cb097cb5adcc87ff91c20cef1601403b23ea08de47b9feb50cf16718630ffd9773d12a96247fcfd5fcc0e484dc0137bfdc7787cddfff9a6e5412adf2ffe7b29624a8b83803da614cd869b94004bdd3e14a3f4dff7da41c4590368ffda2f7999ef91f801779b808c31263fe85c2b9e0c3881ff9e55635814cfeff39340a28dd597802518f602489bb3fe21d821291f5a5ff93ad72de0971cfeedc5d9d0eae06806077461d396a6c0065de6419a18e201cddbcddf36268ffa2f3cf68b667081c58d3c4a48b35c04e7badf62a1071ffc25f02c2b266300289ea08290bf48021092fcf568ff4011bfe8e24173de001c6be4dca98f30081d641a9cec007fa1e7ce74589003fdebf29918bd825ffccb7348de074eff9618d1faa0e1f7fc49f68adb37acc03fd4444cc80db602583f89636cd60ff9b77a221eb7c57fff444ca07704bc018cdd842234395fff9cb62f569150ffec36af53048fd80634999b1a0401400a7310e4f44fa9ffeb0e480f895490065d1552fb317c80731217591cc0940019eadc7079189ff4b8f852859d450031b81ce0a19117fdcfa37a1c40ca405f698878fec959fad4091c298dd70ff5a3c7f4be7fce7ec86d3d0053c3e401ea0e47f518959fe7432740359aa30114e1bcc9c5f67806a29b461c5728bfcb527c3920196e009a8ecd03ebf78ffead7055eb7d4a801615d9ee0be7dbff514522a32562dfffa21965118c91001c009d203a0fb8096a1b8c62cb22bfee60bf00fb213dfe9ecc7a318ec7aff8177c13a6858e80011e7bbddb50c402a2793dc7be56a0015227ac77ce26ffd3ccf5bda6558800d90bae0953a93fd315fabd1ad1f9ffbd40cbab157daff4a82cd29ae06680893a27b52f40f3feecea95e1688d5ff45e0236d728e8ffea1d11bd212ba7fb91f29dca13eb3fd218b9c816a062000dc4fba65239900aa730052ef6037fff27803a2782a407e34e5e0daf595ffd272b09e28b790255d30ac80b754800f8397ca1b8ba4004e6f4a877c1c200532a3d8323158ff75c4a8837e0a28006f55208ed1d840010724f45d9b4200509c1ffa97a56ffe48acf4e6f466805332a7073e6004007c3e9e9c5c801ff10e34f4815097003fcdce574c0407fd568af0e6af7abfd096bfb526a3ee00b07f0dd969d9700c635343595cb27ff852a1f41dc72bffe9d044362bef9fffe93cb486fea0ffcf309a3821c8d7fe37ad8582ac883ff2e752fd3bb08200c7dfe41ad0a4cfffbe36e848671980164b54b6a8e5f40205603328a7101fecbd73b1e1b2570026a0ee5263ea2801c8952c9327acbfe1be1f52189a72021dcf135598d08fc1b82a2925e977801dd6f1ec150d63fee1de2949c38a201173f24b9cfd3d00184b6e5d7dfb9801f4bf82a5a19cc0028531a8e2cbf1ffa2c29d61b554eff78b083745dced800e1ed8b615916bffe9cc217ce44e2001f2a45774be5affa713e3980196c80240e7c8a49a7f3fea1810654c3eca004ddfb75d84be2fff0fe21a38db5c7ffd6677646e91abffba9f2b5871481ffc8487a910750b004923a28e6854c80080e6e9229a1040075a9be0aed099ffb9fcba5eb7be0ffe0645dea37a3b802bd37272fb77e402297c45ad3f71a000d1662fc7f84cff3b2cfad09920980630f0db4cc872c01a5d82bad819a5fe33dbe1fd7020100f6adb829f7d5c7fc493e71c6344d3ff9523d92a17f01fff40239939cdc0ffaf8ac6520552380547c602c0096f3ff8a7218543d001ff6f81aa91de400ffd313c2acfb5837febc7470841e1e3fff538dde43976200dc6fbc3b52a24ffa4c732707de4a7fbfd7a38a1a654bffae4da20769db60131372060bb369001a804be2651c28000d5f94e8af20400fa373dc24531dffe2845a5fe649cffc914c5d987cc87fe8b6b0257fbcf3ffde99ede6f4539fec3b8197b2a8af006ebabc7b401b280042e61b647b6a40011ad0d7c6df0200e17b9a9310cb0ff13270877b9bda82d8be7ec30d8dec0497ff6ce187282003ac32faf43fecfffd41ffdbcc7b68040e3f23567f38bfee4da423f0c1d1ffc527fc6c78738fffb61aac62ff5c8031172c31dc106bfeaa68d33c546e20157d381f9ad156ffa6ceda376e6d5804fdc3a59da43cbfae1b308cad9ce200ab15f1e2ee582ff003a5f3e1f5027ffd86d0e11e8f6401a20bc409a63b1ff15b818f1d18d70047bfd9c35de547ff343d77c8e4c83ffe72736e6224aa0060cc8002783baffcb54f8a43bd837fd2893e9bdf8cf3fe7088ceddb60d200a16b533d1bfe8ff8bebd75e789b9802547a97e4abf63fc93d1055fb216600cd6272e00db450015c7a01d3396e800c0fda32fc392bfda52c3cec7f585ffdf4e0277e3c00ffffee0cca446428028d27a9ad78c8bffc73f74944b00200a1ea4ee349beb000ec22c36bf53a7fc7c3d07b3a035c00a2d2b5dea2b76002f4ea8cf2835d001a4ac4ffd24cb7ffcfb64a0a5eda3fd04bde6fe0604e00b2086805995330026a5ca031f9717ffda638b2e6c32c01567aef107f995ffe427c3716fcb100f0c581ff735a27fd08008b67686fc019c0cc7703232201c280133da824b003b0d7080162d98007781ced10b263fd758d2218034e9ffdf5bd109bb6ad0029571997cfa877fdda47ddad7ad3c00ec05dbead5801ff4ae2ef4582ba500170cd9f816471803498a8fcc0900400387d2fc7c9e9a001071d1e6be417007168b114d842c7fba9842626e9773fed93524dd94d5a0075486cd4163ff001a62283a467087ff73525f42614e40033cda3d39f6f2009a3eb114ecf42ff9446305b2fed780030fe318cbcd53ffea30cc6c66f69ff8d961911cf13700048c16a88ebb0802256fff5daf0e400babbb58c555f200683103f5c4226ffd233b3cdbc6c9801abca663a84d940259378e1d28b39fee34a2d987b3450091b7b998454f07fc21ab1235c0d13feb0a10cf175e06009f0d0fb5d1b3b00104196bcb9f0a800d405870bca7fc019f0e5ad8650d1fe71ac82558eff3002a29aaf58c1237faa06d81943f004000dd7a7394d595ff6cbb322b33588fffffdc3f30c5bc8010c3f994002f3401bd1c32fedfd39fea390a6b45ae0900068cdf89123de80bab81db508990c06f22b9bda3c1a9fef429e8b1e671b0128ebfecc0a289802685ae230779440207b051efc3a19fa6cf16cb37b8c5025f410391bc0e77fb43ede147e2c5c00f28a62c1f48f5ff99bac5f49d6f3006fc27b31955197fd3ada92800bb93ff32fb8081d21ddfeff90a8038ab2701e48ec8019e8427ffa11ba893adb340004cce1061ddb600dccce5450e8e500d1b26b474ba5f80775e499f33b12bfe9c812edcc038e0151c1b4891cfcafff87303cd2081e803f5d077564747bfee5b18c3b47cfdfcac5fcf70fba5aff7ea669341d17a802462ff2b1a80dbfda1b0ad4124449fe7a6a6139b11eb032394459ab4fd180c84cfa3945bc03fd71482ebe47d81fe203b07e88e91aff51c8c1e9a281380086208e835cf5400eddf2af916b29ffeda8525403496ffb4d033d8563ee8025931d0319864bfb3cccc5a5d7ecdff12e8d76963ad6ffaed8dd0d92e8e802fdd92039fe94bfe89d1ac92ff0c9fe5337f77476cbaffe7e66bb08375f7f96d09f7c2bb82bfd7c539ec0fec8dfdf4b95adb1cec301988245e53fe937ff292eb157de35c0a15c9618907b7600531a0fe7f7a8702ccbeca9c01bf480fa441011113403fd7ebe1b9d3f835fce75aadbd93b27003b78d396b8353802c19917d89f49bfd850fdec7fe511ffd836cdd512a4effec3261fba3e93800127877d9196ebfea7f182c69073e009ac413331a7e9004deeac566eed17f9d34aaec639bac03cb35163602455ff95885cf3d732aff2f454e5417e09800e2ae11024f64bfe533c2eaf02aae006bbfb15ea6996ffdb61d79e467d18116e5f7e0c5eefc034fd4ee44fdd81ff2d3f7081076c301cff4c7a71be3d80cf736670f78403ff450e5d3922121ff751932f0bf1710058216405b277b804be7689019dc3bff54456a79ca86e022709a4257e632fff6d3b672fde66800fca917b31c603febb11f8627dede0194d0ff734179aff578dbac7d092b7fed5e395d58245402bbc68de0c11a600d0f7c5bede8a900e04aed89de7b77f003ec141f09d4c0047c0db9f3ee6df404016dbd7c3b3005667054098c46807f470d9133953c0bf72b487bee19dffb5094073f3c16ff92f48df92ecbb805f38e4f23ea57402b55ec00367615ff7d48fa44197330169b7a1e9e67308062b32a12e2a9b40201463e768a831ff9e7f51de476c7006498f76dda34d7fbabe7d3d5b72ebfe6309c900dddc2012bcfe32fbb2f3007214870aee7bd80cadf5c13cd578bf3e2548e395a53dff1dd936d3db54af9e2c01263be6eb809e8296cc59015bf5b2800ef254402019cd46c4d8bfe10083446b4398f1680436fca4062bfc3f6e2a791e05fbfe011c0135a0062eafe3c5290cb987f57fc751850360037bfe7fa06d33def95ff9e3913e99f82f001a011a84cad327fb4e44d6eb6badc002275f136b325dfeb406d3f96ed62ff73685f02f999d802e2f25ba6d26c4037e013efb22ce20151e626d19304301c25e1c581333d7fa796978a0c586c0576e5d6d379ce602f816418088af0ff21a93752921f67ee775948372fbac01c046f4b8caea1fd6140d7400d260ffa7006fac72a027fbbbe1050eb15a401c010b5fb3afadfe32e9357002b7300ea929e3d45f36801d787620773ce3fd829727b892fd9ffcdf17be800f72ffe4d1396bea5358060efdf965b277bff109531760f0ce02f711b8de6ca64ff611f738b0b9f6806b76a5d7b6aa5408b4d6ebad5b405fef360510c2277d006ecd6949004b57f616f86cf34dd03fef28aae9c1ee86008db8ee3a77d72fec05488a154c38803660a195a76693fb4cafbfc40e35e0007ee891cbce12ffb7f71cdd07776809eccad5f2c244400da8404be3ab7e00848a6fa48a0d700343620c4263ab7ffcab21286bc86403cf1ee750fab0df1db977f011ca0509984821d9abd447f3d07c403c1d26c20c9439f42e80a60261956b272240d00a21dd4c4f4da980101d0363997d1401d07adcece7b4dffed2e432b75a68fff2699ddd37b9a80b483f357bb13ac009caed13ecaeb5fe2274c9fe5d77cfc0a70dff68f3277f69e0c55b5374e3e18d796e8fed0b5feeeada2cf433ab0090530f38dcebc80883d4848e36543f4c84e2a766a419ffc040ea23ef8d6ffe209c8a7694d37fdea5417f15405bfd00f03d39ca35e001a7a0e9a17ca9007871f3dfe2b8b7f91b3190c22b93c009e744c8deb329feaabb614e8d7b900fd17438324b2980208dd3542abe3c077c7006688c0a5ffe4f628107012cff8c111ee88d29b881c87a5f41b10ac041d022d0f44529fffe522bcfa95bb004d07f4e8d64b880c110c80fda745bfe9d82b8ce74e1dfead1624ab7f0ff01df914c01cc56f7ff3665dbb899a0408097ea06febf0df56ebd6a2ed7044ffc337b9a40074c7b5131c911e10c0bfe17a244fbbd8a2033fd8b647ce3cb0272b140a403c7680695868d3432cdbfe506057b8fa2da01752e55c46c7a30091e882cec4ebb7fcb78aef2d2209c0708726480c84f9fffaf55e5817a370175c96c46473407e89f663ae2e9ee400b190b60026305f9a9620089d4fc6fcc19c526b5df927ee027fdbc939cac053ff96e446d629ffca9bcb4a7e883002ee101b7a03027fcbddaa39399484027692b1d1b264a00f8b3c39bda937004e723c27fedb07f95e55f3fbfad5bfde9a4be3498621ffbd172e4ad5940fef484494356b677ee2c43ff8ddae3bffeadba7223fb7604bcbb51f006cf7007a61d5fa509fa805ce45cbc471fe402bf3ecfba86129ffaad2849bb0052ff33121830ff7a07f4bb9c5b6a31e540159beca4be88c5fd4ad718c412823022716be2c5c4657eaef2c4f4e4868404dd4609a0a7e5e041b8592db95fd8ff8fc9626798eba7fb36cf6b791f19c047693aa871b13200279ae302939190277a03b7988cb87f41e774304665f3ffd3f2b9096461dfd06d80801c54c6fe5a0467b19a7717eaa6947969577dc1bdc343c96e98e5ffa042bd2dc3f9b00c280eff4be56f804c3ca5edb5138c041b02ca6733ea1f93f383201998f0fface34e8a8340781186d98801bde2bffdf7c3e01d63addd8ac2ad0bb5a8d029190c4384817d80094c44c00c6b9c00fb6cfba83b641f27d2cb9c81f8f101c8360f15022647fd23da8b5a113bc01e2eea4562e889f73df27c065ab4106a7c0135f2e643814c2551806fe29c02fe4545c4ebf4200f45e215cc2d86fe81b96e017a94c801fdb8416c3290befaaa72f9b4ba4dfb5ca1815da48defd2ef40e40df71d8240583215cfcc6c0f913ad6420755e00df59169c4029efd37f5c3da3d7b57eed2bf2360d345404cf8f43c0c8829d612f284967a4f7272cacf02d94f257c2f8aca83c5a744102c4f89a14555dfd8185b5dc32d6306b0a5e3bb54e266b108eef423aa5043ed2f443e85f18202d8e405bcf7a170c46f1f9ecccd067e0bcb774fd4c97c2f856d5c6f65f960c33dc135ad78b7018c461703513817df9bc0a0b4ec2b41027f0d029e847239fbe57d6d02942fd3c767618e23a07e9f1c834dde5acc589b97166286bc9e426cd95eb6875ba61e0bc8e369870 56 0x8024e252ddf8a18021be64deaf667fb10d4d024126821fb5de5f63da7f5c4b71be1dc87e568e773673cb80ce9ca0a7f5c5803b455d6941ac8039a1da8a671d7fe5af59b59f3d80d55b112c72cd7f5563fd4bd87e7f570ed53e87bc859433148b606c806c100cb2812e8073fd0b763e5380e0990858d3527d5721c630d25b800b422d525d0a810157eec67fdf7faac08f00054281947d3815825a7f2de7cd48a6f58129c4e7b1d1167d50c9859910077c3b5ab6d7beee81b930bb66e55e801923bd22e45e7eafa82791eb3982e7c0c37d726a7e34ea2376327a84897a6b77f4d38173b624b1cac380b07c469ea0b180ed9b236a8aa17f1fd15c55d6ca816373152713a27e9084e98c24707d1b6ffb8f377380396662b6e46e81fb98f418b2f27ed97c580a8660801b84f5c6e68d80a3cdc5afc1ae8093804b7a95dc7fde7b67ea33877eb5b131745f8b83fe3f2a76a04e784e58657ecbdb7cf18bc88c97fa7e97e293a1db217fb628ffb23ace7e3470f9f3a8cb803320d5d67503805505b03bf70b7fd33e0ae7a54d805f6e6ce619417fe077ada2223c804817a2c6d1c28007863e6013d67e483d6c778b717f9fb921cfc0c37ff8632224885f7e62b9f524ac8b81dc610ae71a35800a180ef164a67fbf12bf31e3d57fc948cf4695418166f1aa21dc2e7fe2e7962c3972824e8f0b9db8d581584fc8a2360b7ef2c6f2a08acb806abd9ac424e08077dd6e712ebd7eb3fb23e03c627f86bfd50dd4b77f9b57d1f02f838048c120ff67ec7f1bd2a6f4c085814005fe0e216d8016fa54942c0b7f4486e2746886826f1c79c664bf8125e23f2dfbd27c81269242220780fa88059ac3cb80552128f3d1707d7b4c8a83492c800cfabe071e3a7e9d39a740bd597e1af320ede96d7ef898edcd8f2c8121b5d7a654cf83f43cf7687b4a7f2f7c89b2d51b80c48cbf4a5a2e7f4e3429f327447d475f6c18f9a580f3dc8614fe7e7b2fe0992054a17f6486163c0e877c11cd2d5a154080cda80edfd7a57f844858f2ef27810b9270cd45577efd6a78c5ede0807836af43d2ef81a763e4a00276801108a374f0648001622edfb6527f9a6be7b53da6809902d0f0e8ad806e84b8bd3f7f81abc51523a1a17f15c717a8c8797ed3630e7edabe7f0374be29125881a3dbfd855a947fbafa739fa4117b6fc5535ce20781a0c187699b877ffcae18c4f3cb7f248a6671a52d810145775a04c97f082a619835518475fccfff95507f688110d5ffba7db771f668e7bb809fa12510fbcc7dbddd1c394d607f0170ce08bc8a81b3ad5d23b1ff8043b01732e0d57f1b26c47a9bab83597b26832eea802092d770ab52818b839251b4fe81851d44d21a277ea1afc92e7d207e81688f92974f7eebf8e2437cc181c05c0f473f02809804e56d027f7ea93507335bdc8131a0405684747f6f43b9b1771e7f9799f5f3a919812983231fe20a8005aaa016c0cb818d9df2ba30657e072caa1de24c7eec617bdd80d28125d2320452b58088fcc60a769f7faa32db755d4f81452b27d4ee077f2a0a2201694a825c9ac1d97fbc7f5aee41edfa6d7f568194c04261809d4f9da9b38280ba8783dae0ac806f07fd574edd7d0b06c587f42381bcdce350a30580e54c04af4fa87f4c97f344c666813a64380ec61b7d7e0e7d57adf182c36b88d8656681d030f303c5d37f345f3efd1a9c7c4a4d964b1d8682ed8c6b37bae080448f352e1e547fe7bd7c55f157803aecf0863df181295f96d02bc77d8646a3ca3bfd800e45ff34dec87c19f36b1ed3ee821947dd9bdbc47f1fb549d8d7bc7fb9bb9a9dbc9a80711301b338ca8058714379e2ed807e1ab9b3ffd780a17cc2ac907a8042d8c73a214d7f48aadb41f60880031ea4e7304d805f14fee89f01800b37e036d8717fda1ef1353ebb8169a4d98b78207fb7822322e28c7de217caf790818135e00f39227e80aa83bb0c7e667f323d26a1492a8143cdd992f6f3805ad37009804d80ed8ed274c4908102b9c6b5c75480893fd1f538dd7ee6a5fb33aff27f98326c2c45ef80457fcb2d55128023413140770c801bee1599df457ee952bc7a1d4d7fafbbad8d32c57fb7d0631dde2f7fb6e3704042ac8057f949a0e063811c29e9e7700c7f8e2a41d1aeb47f91cb7f3bab207fdcc71a7a773580b613cf7c702a82037e76db86517fe5822ed5fbdf80422d594cdb2f80366c053959108354b8dc7eb3a47e873ba9468d477f780481acbf7380ae34e770b5077f3eb4c3df8662838daeac15fb8882e0b7414ce20d8056cd6bab32597dec15053df7e383c097b35ae7f981e8906f529b80804c66243785dd7ec4e63ce2277f7f6d7b59b9cb9e7f6db4aa65bb6380123b1f4732a97e6f5473ca8f8f80e8e44a0bb21e7dc24ee15c41b480adb072dd16967e7adedd80d4767e84e4052bc36c8283ee977463ea7b59f87ef5182481196dfbc9c4be7d8b92b9a32ad3809e2bc4e05ae680af1e497705f57f5a5ba364ed3e7e18513a1c48787fb9e0437867038162e2d8a299627f66cfd60e4bc3809b405c82ec257f6fe0d8dea81381bd5db19e253a816798114ad1ad80d7cbaec2e6b97ed793796cfa1c7f4703c4a42b9a7ff0f0ff2e3079800a26077bdde37f913682538f5380170b4905ff1e80f3881fbda14d7fbcdf406d954a7f0731f7c01cde7fe29692e3e2d980a8b169f551617f93ab3ed3216b7f1703fbadf82e80df5f556af08980bf6178ec92ea7ffca2203b90b17fd2dd63b2b8567ffc3c4c1e3d407fe32137533c947f6a35b3dad50080f99af6c03c267fc93e44bc88857ff59d06965f9b7fef91abd23c607f9ac61fda6859822ec4976a79437f62b6229e455c80bd7572357f987f2731ea5ad5d27fe51630554cc8804573e71775017fe6731c9ad7c9809410011e82c9805a5163e8925f80965f2b18131a7d625d851505e87ff6a5a74e774b800d39db8efa29805c5512f80b327fe4a7e5d866c180ed9b5d75cdb17fa74f1fb160c17e20eb0739b6977f94d0e8e67b7280012d3337b839804c50d74dbedb805189c6f6a1078094b9b8fdb5ba800a311bccafc37ffde452a61b007fc56b89637f72801be6875e378883c9d9b18be8257fde9ec6786ce77fd867a16f46f5800025e7789e387e64c9cde55fe27f4147616bc69081be80a68df9957f9e3eb48a7c6c8010d503fed3697ea46587011d45802260499f46f47eb4a45ecb37117fb5a891d7f43581902f456f07c57ee380f3c6a5c77ef9574f6a1c077f10f806f80f3d7ffa15d2b2129f7feecea6b592027d672f56a4661580aaad2cde11a97e4f0744f1404082b2613a7eebb58078efccaa2298806b97a86fd3637e33ca25fb185584787aa6ec30157f42d7fbe776377f5ba5fb66f85a7fb01e3a7e9c4d8116a9f17d1b5d7e53f521adb85a7fbadf96a7762b8095a93faec90988e9d5dd59dd977ffbe0c7decd197fd95eae9dab2e7eafa5cf3a1ee47fe8acff3ed7c57dd8804032a9827f50c7e921310a84480adf5bf1457f4eec8488d5168005ee23dbd6ea81b5ea56799b127fa527a603cf407e8e15c9cfdc2b7d7b24b4324b987f9e35307a62cd7f244610bd751d82087698dccdb583ea92280b6b5f7a12e67069de627d7dd4c57d6b367f4c7e6306ce0f813f4bcabb55eb7fca9c8e4994987c3fab249decd38191d73cc65d637f70a0d9ac3b477fd4b78b079267808a9088ba2e4980706cfbcdb1108093b405a5b3467ffc7557d2d1157da52acadbc2be7f64fbdbcea0657c509ee00a49a480573089018c93808b02c6561e7a81bb5ed0565a667f2bf6daa01ab08456dd23375f08808f223f1f108e81c96fc112d66e86deccef71e78581b069bc9c95307c7307cc8b813b7fad3e333f32997dcf02eab48c0c8193d6a771bdbb7f5fae28f470407f298455fe8a5381fde1b8324f837f7a594a60a4337ff320848e1c9e7e2bd7f07b86337ef18ca17d74eb841f6dab324f2b7ec013e047c3587ca517bdc0d945829115b0424a107ee45549a078977e6e06a06985057f63bd0018e58f83a7d9622291ee8145f883f9c5ae7fa5061ad532098429881b41811281353f3cad21957da69822fa73c38065212d3e6b4c7fc70f383128c37fb9f8a4433d3a7fbbf5a7c9d2fc7d8c31b6748dcf7ea76f36a5ec547f86aa36a21f768028ce4e9164828310a53435c4277fd5585204395a8016a9f1f300c07f4e43fed043787c7a76dd79a4ca809d6bf178a6f280d64c827b761082327ba26b211b768c4e636754c980eb1c982dbca080ae240f22a73188b1bf936d70967d4538ea0725247fe6c48878fb2481919ddfacbb817d820210b38f7d7fa15e78aecf067e5d039b4960928192fc8df11fdd807694de483eb5829dbe069db5a87f811798eef01a7cdd1ff08887807fc7951da926547f6f8e7b9404c57db00cfd7c68317fe015e8ced6317f0a8b9e9542148174180ab5e38e76235f720bc5ba81a161cf778c587e7e35efdb684f8367c1a97e169e7f2052950d00ca82f177bc28a8c77e0fde03d2c1778109ef3a2af3f47cf72ea718cf4d7e3ae0edd0941f7f95b8a64891927e1fcd1431b5cc8088cf9f847b007e1bed1cbc50457f7b89ffa8365f7d465f1510b3b57d7d8aa48be12181805cc120934f8044379877821580d5352c335f60829f52fa6e16a27ef2f661d8373e80e6baef2b2b6c859b7b7939d1da7dd3e908e3a8c47ad6de0400c07380f9a6fc471f657d7b271847f48b7eb9b201d16b567d990bcef6cf677fcc890a4fd0977e2e25a406a9ed855d963530ba6e7f149c86e940c57d6a6461e2084f7f7fca2276d29580d7c07b51865a7fd62e0dc5c54e7f87a0beec6f2d822059651957337f0e6ac6a30664808eaebdfa0fb784c0d9aea1dc357fecb0d2275aad80d1e25272110a7ea98e78e976b97f234374307765814da86b60f8337c5099092290c680c88e5543450475539a849757b87f11adc57ef2207e22d74f8d5d7c8139ef5aaec2687d3afe480d24d3823ea141967a5681088f1fca37bd7fd67742c245a980c442a473620d7b55147ec8fac4901ddb7c3b6bbc7efaac6982798c8cf098108c3d5a827c23fa46a2bc7c29f2c21ad615858cc06240b3cf7c9706edbb566480f8a3fcfcbe047e9b5814437f8180915391bc6786823521f9e301257d667755e395107d032aa93a87257df03fdc690aa474246ea37ee8907f10671e9bbf308065217f70aa91848aba29ecc7017aaa2d11687b9f80248f6c12c7987df754e42d59a27dfdc2b8614baf7e5a5d98f618bb7f2311f0d4701a80cc92b5140b667dd42cdeab4ed1801ea2f33e10507fb05b4313123680a95d0191f0667fcdf6393f6c238276da2d537b137fea9f483083f17fb82c85b9351b9d9ea894c18f0a8024cb964a9cae7ae6e0f43fdeb28294488148f385821409ad246d0e80abce5f690ee380e752b5c1e0b7815c8a0ccf3ca87d06668bff458a822b66d8d8c7037b778278564e66807e1459b48a6f71add27b67189b7f6b66582c05d3811610470524dd83dd2a0c51c282833a749af07812802e8c910d327d7bc47c0fcc720a7ffa90dfb128c37d87d6db0513cc8554b5cbac347f8158048559912d819f9db3bdfac57b486c676498617f18e7e7d72fd97ac01c9b9448c27b69cdd11332f17fe6684f8c53c883986c335f5ce57c69fc30d842f37e3894a282ffeb7f5308b903905c8055369aacd0c17fe62804e526928409cbd0eb2fac7ea588a82c9a277e3e5d76dea26e7f660ce5541e487d8b77e1cc9c9a7afcf00d8b5f1d8095cc216101a6854435c95265e1834e6dc6369ba8819133d3c360098311bb6fe8be3a7dd53f00b4a19e7a1d13c5148c1b8098af84ad7cc57dcbb80da00474798718e9a77ed582ddb11947b3277aea350e853cc780b6baf336bfbd871925467e9f6e7b0ae3fc6223157de7a649fe6d0384cc12c2e668057fd0f268e7f0f2825230a74af9607caab7fd86a8d37fe830d8be87a57cfe1d70b6adb77bf2fe752da3e57e46ac20e1bd188ccf002b0158777ffba1e4c7f87e8365130ec139567b409d9d761bf97787403980c2e77833f774d6c0677f1f5e13cb1eb9830edd3df89e447f3d44741398947459bf66fe13ef869b61b5de37ef7ece4898d4335381c6d0a2adc52878d633571961c881d4fdc8116f9d7ce5d62feb724880310df95362f878e23156f2925a8378ff93258f758b2ac7e68c9c3e7f6c5867742ff6802adb048c13d48016b063d2d1887f4ddc3d7421cd7963a32c91de167b6e6ff6d904067e788bf958c6ce879c48424b9a3e820d2fe9759d4d87d939ab40ab1a7a69bc818f9da07bdc08d074bfbc7fb1bad30415e0720132691f7bf0a731a545e0ecff749d67db2e177091f6b4bb745b007d9f489e03bbe2834796521504d763fd44ccb0b78b999320ab364039816c86779c8bc0929bc0294f55547908dbd6afefe98715148001492c951c0b8739230382475f8cf139887a5f64cbb054da82cb100ccf5522ad2c74e2f759677b7913c56782a37ea88e9e9862bca6aa27feb48a0c76ed8adae32bebecfab4cd0ac85a 9 0x2402302202102001f01e01d01c01b01a01901801701601501401301201101000f00e00d00c00b00a009008007006005004003002001000 0x805e006011800805e022011805805e01e011802805e03e01180e807c07e01781e807c07601781c807c06e01f01a805e066017818807c03601f00a805e026017804807c08e017822807c086017820807c03201f00b805e01a017803807c05e01f016805e056017814807c04e01f012805e046017810 0xa000a000a000a000c100011100c0a00100c0a000c100011100c0a00100c000a100c0a00 [0, 4, 8, 12, 16, 20, 24, 28, 30, 32, 34, 36]
def HCB1_3 : Blk := mkBlk 12 15 57 55 0x2134f59c5437160fb6f228a5df56881570b470af5a03e9135e5e6cbc01ff696c1025f500f5e83f6007918080ab090d353e343cd3732bbc02ff1fd9bd20b6100a0fa6f81eb11befe7d8bd25178d0643fc80d8235a55c9d9fda8776d1f4101008dbe496cc081d4d3932a85403b398327852558205618bd506b720fcfabf071c26f0830b5533a1e7583fa006791c40c021caf7f33c0d681049a60e2314a84827a6382087c6440b40c636b4a441f213ac3cdc94a0fc42293dd3ae42814582fd4489b641ec23b6918cb01f53d895c13890100224e24d4f3577bfdcc7c3df92c3f3fd0c9dfde951fb56422ff400490c33f28b4485007b55898e37fab03fd209a56dd9fb1ff5875f38f6401063f8928e71f2080753b429db7d543e5b9e056f2ba20cc3a73172eb810216e91662983888bfe4a592be833fded857a4a55d9cd45cc460a1de100c8e9ef6d590080ffb2988b2aef3f632e3903720c1fac95c1ae29c28fff18271b5e5707fedb07bb323ca3deb4fcde869d4209dbdf98051600f67085527bc5807e9005dd2e91b0400eabdd40c3a01fa160db9821c6d2bf17312607aa080955300ab368040f4c6e61778dc1e070c107ff698cfbb5a942da856c805843977e716444b64387e33d0e207afd37ed68a68fe593120bcb4f47fb5bfd878db7c3f822dfd8c152a2161c8717aa8d9cfa31003bd2b03481c8b5a696f3b33f767eb5e12bee34536d626bf70692d689b546f327f8215adb7c2695dc4fb3b5948421a1f75870aff0bb5cfc7b26febd5d54 0x228c460327e3a43d58257b0418487eb8d799738981086643c9a56601f9f1427a61d8044a7340ea807808888fa8f6f39f0e7a6462ffa2c32002a390f329343cb6f38a3ccd107eb575da726345039887632e1baaf7f06108597203f49d09f259fa07e5d9ad962a0011e5ed221889d01f207660fb8678496e03b987e6307e2d133213400106fa726eb47bc23295c6c4a0e1c3c3c075bcedcc88556fdf2534c5107d49cf10e1e01fa734abac9ff0409f2a62ea32207fe6b9be97eb00f52d7349c92a020f45d767cd9e03f6f4e89ce62b57ccff2b3c41dd8f959b66ac1608a065d85ff21f5f42f20a06c2c2c081cbacffe60810fe84debbaeb381fd44503cd9d003d382b4085d7207b9f017aac6c1d04b50f56e49982069cbe4c1c5043f66c97f3aaf5881ebea1a668c9d03dd59ed14daba4e9df7f0af91840fa3b76b14700837a494928b260fd5857da8d8daa04465ed4e9368412979425351848738d6d425801915aef09562fbc1ee6eee58881004190d7be84d7e47e6d35885b1638fd71d67079f8ca0a80c49de897b4972fdef0fbd6076a4dfbb8afa81033504870a5781a48d78571ad8c39e43c37ce4c0c79e8fb3395fd1123dd5bb4ede7a1fbaca38fe33b639454e1ec383e081193532b10054fad687cd68b40a09a6529f78c8e3dff4da41d82f87b7d575f3d5da4f89206a609684bec34e92d18d9b55a32fbff483fe8163f8de387e032773f2911dafd1f035e2f2fa3674a691e8642d584 53 0x20f603f2932908f92477860ccb283f7335b791b03fbc10d63d98960a9a51009b32efc661c13656a9815ac470bde392e93846d282309f172796f2fee3037e0459a8847786840987f99d4106307e53c44a3ac41f9a59262c50d9cff68fe182954c9d14199380af0985d530e07474476ebfc12cd7e51029e6a8ede9807af465c602a7dbe7190a62f4e901f050702b0444ead57293b3ceb743b57c1b65cc76aa7a5c94be08311770f1c46e783d3ed8588ae80c37e5bddcb21058520a009ecd6bf82f8f49f53abe057886d47bc93a5703b7a2f827fef9dfc0410c4f1443388bdd7879e0a7b87afc708e4db991e7d44cbc3217119d26f59e900409697dd29c79bca86d1cd2c3df63cecd84e2a2c7c3cae820e902b592ec1763995bd709d8079c4ac08520483f89f792c94999cc1050e83f90d4ea906e1927ebfac3dd7bb399ef1adfe877a8f37a15092aa23d3de06902cd126ea91e425f1af04b23ee0244f0ee96578e28db31b95fd07e4c692446fbbbf37174c75769dffd8c3ad347836cd920996af6073d9b6a2c0293c0e8ad5a9365a6384b4791ff4daca52d1da1360b74f7404801d08579f88bedf3c0e0da6c1164b2b2e6fc9cacc7d607e0b321bcfe5cbba033072882226aa203dd2bc0d05389fda50f857a7364be83b36ba517a275d8f2eeaa804230b7ddfa339bcb40cab8a5255254353658a4365733ef41c0f49f407236346fbff64fd117 11 0x1c01b01a01901801701601501400d00c00b00a001000 0x801780260031008800c401e0031006800c400a00220008017802e003100a6204c02e003100a8013c0158831004800c400a784f0019e13c002005e0018013c01600220046204c02e003100a9e1b402678400088017801d88310068013c0158831004620c400e0022003 0xc00100c100c0c00100c100c100c [0, 2, 4, 6, 8, 10, 12, 14, 14, 14, 14, 14]
def HCB1_4 : Blk := mkBlk 14 16 56 55 0x7b2befe7950e4087315bc8bb4e306e8ff929d9542f6c5d61ac76e1b4893a1db60be34a8b75f86df0c4e488c83cbd6a9dea81cff3c8880489756c98b91bebdd7e7207a97dc4326abca6e9b2ae1c7ac8f7abd15f2c7a6c50d46e6e577290c3ccbb5b5c7502717c7aba406c5d61ac73809d8232977d679dd18b75f86df530127dc42548158d5681cff3c88a0f1d86f848f4e33a067e7207a97fcc9176fa910fa070d37290c3ccc7f3e67a6c50d474984d805cc9d13dc208782bccb4d0eec892a13fd9cabe408b4edf049682407f47321e135a2385995aeef69e7a6ada80d59ab300899d66343579f587362153c257637ccd524153795a7a7ce7c344c5887ddd37e4197b387d134a9aed8d797bca449b2f285c87525ca7cc5d0085995aeee9b7cf79add72f23e6d5899d663438428b9054ca93cd42007ccd52414faffb8a68cf126edf917bca449b2f935c7d134a9aeea1db80d6f78c72d0e87eb228b5f97520836c014db0f6e283cba51adfa52881797810fb46ad75bc13dbef413176a3b105e92fa58490cd512ae479817df9f4319f0e80b13b3b402b8a833ca6c1faf8627d9e43a02417a97e01b00f3033ce75bc13dbec46728bbd64350ba6538490cd5126a93a7212e3b4beda9f7d9e43a025cac18340835160fa4f7e96a678a8dac883dfb6540ee41e96be22cb7da8bc8cac7f4b0c29927a94fc13fadb327b3a118206908277197e1e7742967f26f20442dbd8811037bda79ed379d58e44610b518366906f543e047b31e4ab5fb9dc7f62168580e0ae79d58e4465cb948101886cb1f4667deb5d1cdd8ff37d43efdadd8bd9acc363c605859c9a8f511f0a01346b8ec350666b3c7b067391cb5e477bb16c403879a477807f26eaa2ab92ffc61a58d28877807f26f10ce97bb16c4a1c79687f55074d5b3f8e740702c7934950de1d7992fa431cb2516fbb82c9e4a50bee76e284c5b1f17980445f38b488e296541c6199629c66c13f19a564cbfe1e700f99c3368efcca788d7f27066614fdaa5749abcf9d10 0x49ea39060d7b806e15fc33aa040120fb3b06aab3f645e29c038d9f2bc003cb642bdc276e38dc2c0f3ccf17bb127779ebdd2bcbaebd355fc8ba98d169aadc82c89be9ff870f06051542176262150df3c254726412a3582c77c9b86b7561f3c137749a4e8b8eb750245e29c03867ef3f827b4135b34376e38dc2ba1fb10239d753911bf9d2bcbaebdf441420754ec6240c182c89bea018d3b1d592b71a93e521add587d086b0c12a3582ca7e4d82eef2d07bf750f89690f899c9c1ea5bb790acf203b870baab59900836d117f1f5610fdd86399adcb924f53b9dc56e803bfe2e52760c5d7bcce7430ac1890904716760d18dca41bcf1c29023ad489eade12807b51a0e3d87d68f57b2c779081860e23696415fa03f7618e670b6448480dfb24212e0eff8b949d8fa8dc6e674e1a908042411c59db5741774aae8f5773b0f57b2c778fc21ded46838f716f43d25e47b33a83877d3469dbbb4e1018f5ee8384b29f48307d6d0fd440a7121744e66e8b098dcd896a290f7406abfd8df5ea6f37897785a3a3e035b9bfb587dbf61e75230e0f658403ac6d055f1348a0565daac28ce937307ae28b098dcd8b1f1cec892cc1f9bf49ea6f37897dff1c68f1ab9cec4b37c4d228157f182f65157522d5156063f3fbd546db3c17721af08ffe968452151966210d3fa38af7ad221b9f6404bb91642e5d0d7e2006a787a748f55382aeadd80bbb8b5ede72240a81633cbd209511484b8295db5ae465e0610ba5e3281d30ea045734c5b010a3d2095114be82679d5b2824aae84f799f28aed9e4df8e529b21c77941ce36937cbbda7e5fdc4c33c7c2c4d6ff8cb02e01daf9fb26d8967bbf789a021d8197080fbde92f4cb090cbd8373cba9c203ef7a225b2bbf78999c11de87ecf6b8fbdc390e3e20265653c431d14c50d7f9e44c50e6a085e6f993f5cee6d3b8c7493f97a987d7a2b27591c07aa48cc733ee0db1c0093a648e4e821fb29e8f5775d17c211e1c81f078db522451df5bde70 53 0x11534f7b6ca7108b4ad512d29d3c180b3fca21371e5f33d72c64fcf28be2e5c398387bad690e45bc45b68cb65d86b5b65a1a46b80670e1be7f295eec7f5e061465f3bbc422610afc226295334a27a2befc11358f16bdd7acade4bd6a39c56e92c52b5449df049b8adb17f0f17de96bb8b8884e2f14ccb5eb8e836cd7bb2a98e75b838935a7237f5ebdd3a717676b8a4237b6c2baa9091166fa0c387795c9b0100003a3239f9d8786d046589223abd414c9019262e6d8ce9df04d07441053314aa8d9425595c73cc5dadf3fdb9719fb93f0645a948fcf97c5d2181e75a386fa78903c014a7a06c4a05d97f54b13a992fc07b509f6b5978f5a22c68244bb90f9d1eb8c5229f9c1a4b1f89167bf5c32a91182dc206f0ebc0bf90b71531efa5fcd9f0d6421bd1ad3cd4bc3ca677bfc5ee0f4e1c563c467e3f13e0e0d616fc4018f85af2582694e76d268e8d0110c5bbb26985dafa027b550c0dae901f57e6ed2cb181b08ad3bc485c0a241ed47e511de2785fc636f6fe38856ace56b859e637256e883f9446b3a6b381e9173e80c5257165e9a35695158126d0c2cf5adc04c7282aeae39de7cfba156f1efd42617280b567bd611da173f9c00d4fcf10bd2606c5f16c59562f772b1fcbb61dad1a31f364689cebc9f30f36b4dfdc5951fe4740f805e4e3029fb7d1407d5e4a85bf42bf76837e0df153e7b5a9186e9df54afd44eca91f5b7bfc1013ec479513b8825f9b614d528146ff8688af09c1d842adbd8b1d7fbc96ef716d5b4def67fd236761b2f0c80b0ef572a5afb734b52f2b76378b4388fee400d0a4d3edd8edf8f7b7fba5d694e569a79837ceb417a9d1b3f2184e44bce41e5091171584e28f84fc36455de1a33d51eb9b7d06e90cb31557d7ccb8f2ac8085941ae94bc6e3bbe867f025e352a31a9e1079ab0d37b5f4dd1b15cb43b42b4171fb2685ad856eb2659a24103b4ee38f3591a66a261af08 9 0xe00d00c00b00a009008007006005004003002001000 0x800402e00100a8004026001008800400e001000800403600100c807c00a01f001807c01e01f0068004016001004 0xc00100c100c0c00100c100c100c [0, 2, 4, 6, 8, 10, 12, 14, 14, 14, 14, 14]
def HCB1_5 : Blk := mkBlk 33 17 59 58 0x41311a59cb6f92080482e595842721001dc14c00d4ab1fe822d22d744003fa77cc11b9f2f481884fc687ba079020f1e5d68c5901f88db45733bcf63fc6b51e23729ba811f50ff06dfe050021c497e1527f9ff5ff9f2bcfb233fe696587848435805020cf129df44fe7d8bd1c4d226a03294b28107a5c40323fcd560df9f7f9b71d8236dbc9007dc44b68dd112016a4c3480b942402a60a126c408d7fabd3044c070c10318785545c5ed209d5ec5d272e543f64ba6ef5380907fc121db8fc047102ebd98d591f671fd687f6ac62352400c2467482df3c82cf3b5c3ab2a38fe874230cd7edc207c6338fc2f16e3ece25b3999158681e075afea393ed01076150a986896062ebbae08c45a40cfdbdd11548187e7e9d0abc94378ff355f8bce2fdaa0663c1105a2759bfd4ba482ed68647faf0c0315690890260e505eacef7200dcbe1962b1423f683ed81f8dea27fcdd55f3578e4affff9b13e5576560279f61e37dfb7405955ae72827aa806bc213d30d020ffc633feb10cbea00d6b5522dd2893fa0c7201d8457680fafc5bde981acfede312c9c461f1f9e16e7f918d5440d402d6714ed9481911ccdd2ed4a0ff173fd664b7572087736142ca67b403a09d7e8811887fd919477baf008fc64c82684238120674935cd895183fca497db7919e882186112394f9bd0114f4bd9ae5fbdff4b74496bc2d840271692adb95d27fa982fb65689d4ffb6efb9ad03e9603d775d0cb542e400caad23220b727fc03980091ee00fe38b0397b3b955feba2864251f9abffc7fd9284a9b87d3141fa8be831504f470d6dd864460347af3b526d21bfe392c5bba943681024ab62c1081afde67cedb277e51fcec26067f6bd4c0734b19bd18c467fb300588b0102cffff38aea9fd72203ee9db287cd864183eb0c86b0dac810294a376969f103fa5031e0b6965fe5a7e13ac0f7fc06073ceef290d47a3b11a7259686d01ffd23cb240d61f21c45abbb8594c2e38a942b47d567f69711bb3d4a7901440e2a8e9ecd1fe029cf75aafe73f58d6276bd080c801562a1cb9858903aeff891a61832000c868f1bec163facd3e943343d87da98213208f65b0199b8b3f54d60dfc27f2224ac66f40660a9a55ee99480c6925e42068e4fe0891941f6a0d20491ba27f1b960402e86f4b60c0d07f852bb1012ab4505493321adceef1fe8b94c54f2ac0400343b6359b2c27fc2a22076eafb10e49c38a91a4939fa953cac7b229a430377178a9bd0a7f292fe39b491c0fe9be358909de65fce38829eb7675409dbcc4f5a14e47d62eca639e5ed9090cc0d76771c4202d3dfe981c8ac3f36622b957928681014793e3c9e88fe3a0b0eb69985201e9ed4a1e062e404a43933751f50803daff967fd800ffcd750ceaca219fd3f16c5887c2f3fe20e877b9bbfe7ff007239f287450036bfbda328129ffe61200c4b11f3fd40c9c8453db0807dc817654839d01324cf24508ab5fb8ec64a57fe1840deed3629bb0188159d955c052541019667c206744e1ffc4888530e90e3fece28416f7c9a7f1e31bffcbec3b022e022e9425d61fd9c5cea346bfc4046b7f8aa94a448170c82558564c0ffc7154b34c61421607e09633182c400f0a9a6d4ba147e53ee9f6da2c4100219e890c75202017b345bed61b0400af041b2743308009ebb1621f08101353545d0e36da00927b28ad1adc409b9e8bd0beb0e7f165ad29043d350108e4f8a53e175f54d1a16e96b02bfb04051ebe03a27dd33a427bacde0fd2b88e37e6d0a200d979621a79e6401378e2dbe1880825a3ee889e6de0fe2a5f9969222620be3e11a702024400c2617f45be887f4b41f97f87850ff21b6eadadf2920064466fdad7e13f67dc4fe30610483cbc2485ac1dc0ee8fd8a0a31e14200d96bade94ca93ff8b3919455ee280380c243b5f7bd00ddb5deb730eba003bc57dd57a703feed927dbdd5ac804eb6143a2766effd4f31c8dd246203d88a9b4757fabf53be8fe19cae17ff5f31b5fb6905005a63231ebbbd20401f8f550e0c63fd234cfd846aef80320edb7ce0e46ffdb406853610d1fdcd00cfac7bc4402305fab3c40be7f3464e61760a3d0230e468ffb39f20361d8aecd8a22c00b168260bafc57d5c56f96453008fdc03b8a734db49fd962921f4ec7c3ffac4bc655fe487c316a966a746f902a2fa79ca2e26e02e434dc402adc403e5b8f94634687f586841de669510019af1075fcba1fff5fca77ae285402ad74891815447ffe82b23f3bbd1008d2fbed71eaee00785ac5890c443fcc3e10328c8c47efa9e9c76d5ac0fa6f23f8b21cb19fd54a17ba99ea2bff1a39538360dc7fab55a52ace4a9005eb1d37adea4200c22534e5655c3fb4a7244d0e78c80ac622fddad32afee3b190603d1d9fdf060b5c7a3ae3fe395050b6c373803a7f2a0e0b68b00f4f6e8bb53df1f12c1ecab54bc840b280dece25e948028186cff538b502f84f8fdf845d5f8fe6d7c1a0d9ebfb8882ec783a707eda9a4b03358b8fe58c08bd14be32021f52444e55c83ff22ce63efdb4081161e59baef7a901f782c687cc10dff8ce2cffca4a2bf9fd0be959a4b67f999f123e38bb900ad0f264e8937a00d2ba0ddc59e8bfb371c84a17c8a800cff5ba94b1d502b78840dccd27602a03fecc6e75abfdcda14aa573de812d98e42ab6454fe7adc947a46e22002f1905772ace401ac6ff53b031980f3979954d06990287cdb496bda49ff29458f0d5e963fb64a2561d4f827fb8415fad217f8fe3ab4c384bc071ffca76c978941c407dd966728f790810df87856b1a21040a9e37517ef160543be87d6dc75c02c816c36db5f280b90f38151d4a0fee4317b54ff691fce3ae714a11aa405727514a1184c8063f4d8042a078fec76d991bbb04202ae4933e287db3f77213c87e488080bed8f4c7f1e5affe2d31959d36c2024fcaaaac6da23fc006ffc696e2683b7f11f828f60eff41baddb667371f95d96166f87d93fc1ba706442cae7f4aaef1e3e2cc900a8caf58c1bfd20390fe990357d3c075056fc86adaa80e21bfa612e4330361e55d4cc69a60173f49457248140044962cc4263c80117a1960f5adcfe953825eb10331fd3ffb9e6bcc6940670848f71a5b27f82ecf3144d90afe36e4c6705f0aa01ce2c307fb6c13eac2739b06500180f9a3488435f48fe13aeeaee7d4ce031d3b384125a8c379fda4be60ae07f8382037254c80fed06b9531539c20528525438424c3f2cd3870bcd3328076b966c556835013a0b466196b8a047dd479fb2d1dc318d13237a0a477fcb83b0efd122f0008c65a18d45da032ca4d22d97bd3fed0d4dc84813a80867d575ebdc78fbd9760e6ee7772029575ae6e5f533fa3554c65335ce7ebe2c8d59d7846fa78db4b5a34d1dfa6faa0d91b6c5c1029122a69067785f8fde1d289cd903d664f9323f3820077c1655c17fe4047d8e54e118d37fc2625d99cba4700eade81105574201df1bb94ee33a4051623c320ce44804f6894ea0a88d02c5ef72404d169fadc8c4fde5dac3fe718185f94874800ef3e182d7044fca490fc5a18249f2982d47b9571e401d34fd759d9c07a6f7466b88de8d007cb3e7cb316aa07671601b584ae3ec814175d206d37ffcad978434b0901cacd92912ffde01558f9a991f303fb4581023e65437f856a00390249b00a52c8447e3ef9fe5330b9d7cc45c049b52ac24ecf48090b9f8b8b2bacff5cf6e415d9d51fe32fd784c535c3ffaf0df17ba78e805884c9e84678cff2c5af748534120471983104bce14006090f12e062881322149df789aefe13b6cf6a4d1b20108434d887f284000027e3b6096f808a5a9786e7d08fb0d4b653fb47ae286b6ebd6d75923c4d6510bf0c48080000df63fa9051017c1d1075e87fa0415d664f975493ef0a644344e8bc7f5aae2e3ef76f4fe37b782dc94fe600a2691fda5bda400775d717eb146822c340058c165cf984d669981de39f7c85c7b1aa6b83cc8009ecb6b7de7fe41a067cca53506988ce3460e62a23335abf1f097c4029f53c7e03c5384fc0ded4583ea11ab5afd905c72b1ffff0f85f31d5b4028ccc9c17a9b47e49ef90a542ccd06c892bc483f3ea035ce68e5963e03fca8cac82def1e80a2c9997288dc8fff8db47e1644f5fd8a551b8829fd413641a3c6fe20c82a3148d2cb3d5d0818807e4d3fc7a09c3cff4d224e43eb177f9f46b51f74ae9a2695cc8b0fed10b9d08c7a0a0319296ca78d51c113d5285532485808f27c60a8e90f09b679a93aa3e65fb6c431940ec2cc16b8f5aefb90067eb04902e55d644ff256fc0d79caba036cd2323db0123fce18d88c39d137fcf2acb36cf71100554c275f38301f4b4b126dec3223f8986935deb2387e9c9da7585cf10fda9765c9d4420e024cfc00ccae683e4e8d51ae49774828f8f865d6646d013a9894920f745fcbbfab38c0651c14a47b02c70fe07f43bdc30ab7010fffa9beae62aa79fff60ac7425ed33f8470574523b6e7e024eedbe4c220fd4ffc0c97651b1f56e60f35c64b4c034b6688cdfacc8059677c7da36c0fe9762d8a526c2e008e4a7d3b768e40e00ea3337c6c78d6217aa5a7fd9cfb40ddd10b24d6210c2527f8fce053fb402c9918ac947f4c94663efdac90127a721e7b1391fc4dd4d7b361043ed1a027c6eecb980188f8af02ad28fae29e2d374bdb5f33d4b9fc9299ac01c5e83eb71ce37fa1e8f91a7338301120740ad66701f1944384869660ceb8f6342b449168114b4040e334acfd027731fc9581a0400e7bcac543dbfc2e52b1556db47f192e51a0e73c0fe3417b15967401fd7f551c9935173fdf61c6d8a16308372875f7fb3b2af5589186e8bbab5d1c07f63951e5640b1333650f353893a9c1624c9a4d312ad04221b957f1f6d11d954b8bafc060fe8d59fcb387f822e23e838998feee28870d285ade72c1cf6466c50c0648789c728ae1791e539a2c2ea1d048d143e95d36f209bac202fe2b0ac0728e3e24be6637f3d632eeddc7150cd45cf82b738e2083dc10d743932401bee3d284998581fabee4e76c7e2ff8326d6b91600a18b3e4c46eb21240a41024ac3647e86d5dc7d07ca900fe212ee0debad5e077bc69dda24df3f6a2306a03da5482fa5ce8ad60130f12bcd5066516ba0040b1f27792b13f8a44497c0e5118091c8ce9bb004afa7c3e07bd2647a0be38c0dfc7f7a3f9edc75631fa7a82a9cf3ac498c5f02f4c388e0d6faa03684275f8b5d2be6f7690660247086bb1f16674449d0284be2444124da07963ab384b834c0b80cbc85c5b0880cbaedfb0b974100c703aa1dfdc39fb618a416d0ed43f136ab17884a7681305997b159506fc4e15cfc768a85f3f8ad0207a433c0f2141f7429d8c7e4653498c5bdd0ff4b6b27022855a03ea6f5fd039e640fc8068cab17997d79fbc948ca0dcfddd416c07525adfc7ca120d74a7f434b2d00f51ebac9c0f15f9779e070f6368440acc726a3cadd2793f27ff3d99c71ad39d08d75379cc9781f39eebf1a2c9f5e7a9a1b121c30004193b1154d2721cbaf08f780dc3ed4ad53064fd6df4fbd79e050ac44ae1b28a43ab7dab64136f27d3f1a45847dabafb386ee773db79a189e03cf848d054d449a75303702d7e0d37e145d908100977e43d7f70c5f413e764ccda0b415a121f377c0587387b79fd2ef307190a6cd6c86cc39d91e485aaa338441f1f4a5a0c9dba7855bbee7a6a6e130ae7c3ae19d5c33b7c3773c36fd43a6eb8c9864cc5397a3e61ae8fe104edd49c0b82a385eb74171d701dac03ee70d3f6d0d38d89c4615bf117c1d2d7cd9017c1be09ac9f1ca1f82da46d0452a473d842c 0x203c9bf99a36728809c808e881e2b1fe94de7b233a9d7fc6a3d5b133782045f99d0870e4c806d09b51d1c541fa60cca3ae861e8208f24bad8af720290cb8b21bdbc7f4d1947d177db200d19efeda08b8805a185317281c202fd75f4b9e8d97fd39b8739284f9ff549e62b21430808ce3fccabcb3a01fd84c6bdd498807e2c48bde82b1fb2c0b18dbc4bc806c4979395cd0200c8fa1f1e82818050161ecd90ab9fcf491a17fdf7c7dbe21c40a328b1ff3a0a32db76927f203794fd84fb1fe6dfa4384d7587f1e9e3945d5955ff1008b714cfc48294244c4c16e91fd96bbb1d2774c81a891d609d7901f85faf10f51dbf814c84e67e5fd8e0028baaa9e15de82043eddc554e81fd9377c9865282825c847e8a9c2220189238bcf04c57eb9c52d8da7bda022d2a99a8112a8071a2c47bad3b1fcbf3f7c85c4987fc938a874e5ab1fd90babce4b105803330a6b463441fd6b0d79f4e6c680793eb7e79e3ddfee49921100c277fa426ecd9610ba01d94f207183d480dadece4d5c4d9fd637ae671c04880f4b8d60dab8da047e53796d385681c9ef8077f91720091db7a48c6ae8278f2277b7e352046a0557eca56481fd4aee6e2e7ddfe1af47d15a95c7f5c6553fa39221fa0b711183f6587f9fc495c0246d1fab891faa129f980cb2de3370baca01fd379bc93edb7fc83ded7914189fefa11fe6c6264807d920d494b33e01524fd02123df7f6a43148b8471a00972aa3aca142808eba8a6b6c252004c48c743550e7fe0e7a0c7f4aea00041c5edd31da7dc7aa6afcf4a3609a161039819407f4dd68b85e6452002958490040707f353e0d337f6ea017011b9f367c68065311e88d7aba03df97770b6d867fdbcb693373761fed9a3153613807f8e5986240965207f51d18a31a527f3be3a48574f0205394ebaaa5f1a7fec95cd422c025fefdb7975eb25c7b6f15c66ae4971fe6207b973ac237d99b8ad106bc3e11239806ddad01812a52cfca70bd1fe69b87807dd7880cd06c86be3fda01d16703b5497880765fcd2ea5511fb49c4e9b58c808069301671df961fd95664f586ba97db1d287fda176dfd5703baeb97ef7f4cbf39ca2b0720312adcf7467647f22801b4fc4a8205507299a06f6a80c7da16e60d815fe164d5a2eb83d7e4b92103ad8002057aa12bbf849c7fc7cb2f8056a31fc4251970aaa868217171c91b50321abc78190081f17e70b02e7638c421d325948eb95e07fd0e81ac1ee041fe7a44633639127f58267bc34fa42095b3c550ce04a7c2481cc75b5abdff097546b74e908024af9c09a42a20517dcbedfa06a7f95a607b42b532012552936ff234805275b69fa8f61fe1a816a7dfb10800aea463c4f421febbe1376b735980be38101d06ede009806bbc5ae608029c5df28e00ba041d77da4cef2c80df02e5248b2b1fe91174de4d7ac8149f4c2d06644a00925432bdc7d580375ff9e28c781faa80f6e9217187f8fdce5dea5481ff3021cc3eea0880142caeb0cac81feae977142ad447f8957c4ed0d2adfe39ce1d441b507e5b346c11f60aa01c1ee80b21ea87fda25576328001fe569dd0abebd883da25c78ce54a1fe93c48030469481bb3e425671dc1ffd5fe79248cec7e587127dbb8b81fe24de1ce8bfe87fc41f44e0c2e01ff4a3ccd4d35658009f39f83ef50e02eb39edea5dc47fc7b62f02b39aa0414d4ed469fb580e94004c248245ff58b76c28c4727ee93aac91929a1fc8f87cfc41bee80c163a3caea751fde7550b6758287ea35dbfab51622007013a2753e8082eae72f22ff911ff12938edff0ca807a9bfdd7169e1fb3feae3967248805c806ff503491fb17757033825882a253b0c8ace11de23f01c1047d080ec5a6d12da74a00e4783ac46a5a7f7267ed1aa1b79ff10af15e707d07fe7fe4f0375702037dee0d9d33c47fda33cb343652a00ba05f69cee737f6b4705d50eefe01802729119a3c8097e2e1f5b0a9a011f273d1e96d282039bb61256931fcdf61e6b9f6a57fd1fdee6814d2a021ff4b3c39be87f9780623ccfc520089eb5ac5c847804f7a86f2797f20468d257bca00c7f5e67ff3ad2f6a0152af36800b337ee8b3756d365b200ddad10687b407f59d6da63d5442052532be0b21b87d25814cb8e40f20300be4e7e2b5a7f45572d9e0d299fe0d3334a131b47f0b91ce3f3f4a1feff7c425f68008021a82c67c6dfdff93da679c85c57fbf8b7425d0849ff7671a6fc424a8009ce0409a8ae200cbcd25cf7c467feca4d1bdad141f8d6b2bf25b8ab7fd9f0bb2702a460155ed0bd8d6887fefdf2731897c20247375eaf3aa07fbd39b0cacd8ba0158af71a14a0b801fd50556da7d1ffac96757a1d2e7e51206dc25a6f200dc8b25eb30c47fbdcbd78e35cc60371cbcddce7787c18849d4fb52e206d453ad54af3c8179bbf5dddae7a033c09591df87b808f024b272641e00a10f0536c16880e089c381cf101fff9f992949d08809624e2c13179a02bb53205bf7a48004d33677bc0ca012b7154c279617f18e7a397cd285ff1f0b2cdc3e6880056efaf3d2a49ffcb221ef22af87f8cd5647671cf9fd6f673571d9347ff26844ffe736a00ad644861280e7f9727aa75cdd5e00a85e01c1a04e821dfc0e88cd04dfa8861a6967c347f5038fb8a6510201e48057b1b97081ee512ff563af205c7de7519e53480af690d5328dba008851530b71ca803df332c8baa99fdfe5e258b8988803474776596daa0187ec7ff7f8dc8072d1f1cdf9b0a03db7b0bf5a0d38017b32e2441aee00f0b007f4b06a7f9ce181df9634a005c9382cdbf1c800e5bf1038a7e1fc46fd893b4dd27f62cdd7211a261ff9896d8828ef87fcb74f54911d9a00306443b61f787f68fe341c33a5e012241ddd11fb080a4ee65dd4053201db08cfe22b9882444f2b13307da00668d51f8920881054b4add739fdffb68413283cd57f855e616fae5fa010b1c2bef85eb80a2464cb3ee9ea048abc97c9b06181c264440049e3606443587f65d8a8048acbd24fbd420370a70fdfdaa2803522b4313756a026a0e2cfd08577ff15817b28011a02f6586b91cb227f52db05f5a107dff91bbe10e7e79809158e20eecf41fc47d2cd78b1d280f51a96bcd1011faa8e37d58da11811e0d62748558e17508eba5decf380e24215f27624201e38504b2144e805b6b1813b3bcdf8e86574f012387fede1a22049129fe294ec8b3277880f82b1b13adf52180f0bbf97691f80294a255c053f5ff75623956816e7f416a679132bda00fba6bd6cc75080354b9d93aa5d1f797634cf8755c80001d4bb75b339fc5cc122301cd47f69254d49938e20c3eb04ea3a5197f0cf05f1395b61f25ce3eb3389ee85d9c552cac8fd207261480fa55c08033e28f22e924e057e7b84262f237e6fa6536ea2d4e01e13e27ef0f777fdba36b7f5af2600f8a84ec80981803183856de5e1202486ac57c56d57ed1a2db4001b72009f685be8ebd68024e7a6f1da41a001fa375f1b8e27dd7ee750829a99ff26f5776378587bdd95c70382b61fcbc32a19aef5281f38e328b29d61fe44b68fa69f2d80de6e9e8168831fec428cb34192780c8ce27d5674020019109e3198d37eccfba249f6175ffba693c62c67680514ba39e46c45fee1ccbcde307d7f2acc662107c3a01c07b55a464c3803876c1ad7e8b1ff4a4438c04bd4800a0a47e7094a1feaa1eaabbfa6a8030a6ad6437739ff9e11e9e87e9480a9f174159b781fefaced120a39a813540b16438b81ffff7b2b28c7d280836a8d49638c1f867900eb744a1885b6e9987d261ddc771efaa1f10080539afa6b3933dfcd7d23dd25287809fa27354df049f5e8a459f43c6f8004a2a87cd8829fa46afcfa99b2e7fbc7b69a11986200974d458f98907f9da80ed784125f02e35e0ece54e7f7e12609889e21e8e27bd7add20e7fed02a0a28c92e06d51c9d5dfc84878a50e8481bf92039cd6dfbcc7848413173cf1a133629b3789840b19d7fff6db62b08a01fef06c22507d627da027b0ee4b5920a0d7918b4d9968016a029c82a1a202ab2b70c1cad280d1518527eb791fee05dd430c63480244216d0bf5d20baeb2cde5cd5482d0a1b3f1fefca0db83e7a1821a882452d026301329ff73efef79179576066aa1597664a0066b4265b9bfa7f94bb321f424de07b4cf64725a0f8171662b88437f205cd7e1ed25fd38108e031aa5d7ee08f347276912d47f48d082079a871ffefd74be2d2ac7fa018cc61b80c9fd3f54eb7aaa097fb6d404d3e2ab1fad1004740e3c47d8fa78b09f84b1ffe70e0dc749d87f5bd41ce002681fbe77c6180631080e1cdda2ba5609f6035f3dde0f3e810012e80e1e50608397f0ed7a21081597c66068e59a08ac43f44111d57f9623619d2674dffa4fc05bd49448041f09df170fa1fc98cf93c5df4481989fccc5fb292026a3c719984ac7e2b97259e56559f9d1d67f9e28187ff45b4345bbc0204009d3cdb5b787f653073384c821fbb6629a8d04608a0e9e12a129835f566c081543dd9848b9ab4719bea1fdeb273e36e0407fb0dd136d62b91fc8dcf34c6e5208019e8079b27341f73863af7edb3c8081aad8f2a2021f7d9dcc6fee8627d1d4731186247605b0d0f6c8580d7f4e2bc52a80706033c4c44ead5f07b66494d08816766b1837042c351a7fcc48943afb251fab1b9e2e2d112806b12633563d49fc4a0a64ef72ac81b926334bf4c02005b48d47c9eec7f99d80736fa4aa0487c93d378897820e3137074b889f925b9da6ca44375507e2f92def19edb1c97d74433b90b1d9bb76f6ba629ee31eade236c7dca076cfdefd7e03138735949e047fb857c2bd0a0d9fb64fa9734dc2a79d2384a5d33dae01f5f8c4b8f78a7954766659d2372080a6dbb16b20081d9aecfe5ed4ce0471720afa674d7f5a4c85cd302aa170d3d2606e78e85906a053f454d9fe86eb400fde257e36847a272b9a608ebeeff491dc584f3b0f3c0d086dfd2d1f7e20243e84ffe02577dbfd9f4a8e2016559bb80ff840da249e45fa22f25f7a9a9e81090b78be21a1de29063777d38f283501acb4ae1f9a077384db1ce47880087ecc63b7591f3365ee11fd79583fb3c4814e84c2008db9124400708320f8bbd0b344206d37cf4f6052d80efa4aa09cb8b9fb446cb0b2e90986629f1a7b3526e08f96390d97df47e2f8efdc9455c1fe140d81d410ca827614c9f0317c1f9a96e55907942804e259f7bbd075fa67a6004d5ce17fcad7c82442791f97d122e657be27deaecb2dc4db8e13c45352b4fe7480a914449ae8789f3f481e8851470818f0f7886d3b9a08b95844b350507e00d1257cd1b260032bdd9c1c7227e91805c7b3db121409d048c4184299fe0d20e66deadeb0431412216a28d5cc28292306c1ed3bdb8aa4ddc87602cb869bf0d85dbb6533297fb2885ac764c28144058c53a57967bace8eed3eab3d2d66609a9ab98c66aea8264473b0d3cca21a00cd23dc15a87d63eae68dacab1f9829bfa01cdd5862ddb7ae34bcf660fcb6233e05457dec231cdabb27200319887838ad27d7367a53bdfd260785e31a90bf21754d71b099767b2335b899e25da02776f2004e257ece0e42af858ec9eb7974eb08a1270ee55a715d1f15449c66d9576a9542bdd71c04700ba2cf94de3cf78b72c2dd72ac4b2f4d992a9e01899593f461f5cf70900447b48a577cfbae557ae50fb23365129446a02e57dde9dcbb471327b60e82da 55 0x404761136b813c82e15e879102cef94800604b4f3a063a1afeb9707c10541dfc4fdcd7e8df813d318d70236dc9d9768d1fd32c7b825d4f3f791b13e92c4380e70b0b6c8c6d0050a8f1a5b6f203122ac7de631beeff4190eebd5804763bfe7cadd03b330236b0c6dff65fcbc47208c1afee932d3dd2809f7affe25534fdb0251ad1dd95fef9d81a73751bf5edc101cf690814fa02ae06fef08bf788ce59a3204bb694e6a8a6beca857f4017d77ded5e8051391f02999491bfaa2df8611c9134187c126b7d1d519bd80f674730c6b6efeecd04915b1f20a58cb13d4ca63f0cdc519fb2df81d5f32ac04d3efc01e36c8f7779fdf4429d6e422bfdbcc93eafb967e6d6130a6b17cff206cc4fe0b0dfc7ba454b43ed3fb7e4046b47ff7e1ffff8dfaa28ff5ffdedb9aff20042f7a4c509c3d7ebda93565687fc4f319853f66fdd1db3d93e3d9ff1eacf10fcd9c0e0cd7bf11d96818fc19ad693b500f1a9455b8549fd0029aae1181bff1caacba29ff7e075b67bee93708aac7f5a19c7203978354b917341fccd51caf2ca815cc8009afb81010e58b1c0a63a0c8fff1c04dc2403d50a6316e507e75f41c8b5bfafc1f9cee12473602ca514bc6e15bf9a1467b6767780d709ed5b397cfe967c86d6da89fe8460ce18811c08153aa9b6c29800e133516631300550ecb4d1951ffd765b63485b3f2b735903e1897eb192dad0f93eff5a8756a5672a00cdb5c1fafa2407e86d21df52b7ce044bdc6b74305a68322ab07fe01eeca2d6f3a3401a0ea4df8e79807f17780cdc20fb972a1d83d88a0527175421ac6c16a775e34e4987f772c2e29cf9efcab0a65c0a8ba026aa182cb2413ff52eb7e192617f6cf28fa3b223034535539c483a0779d7d2ca4e6bfa0989617a9e779f43a77b2bd82fe11910d0fa765f5a7da979edf341021a34983ce5808611ea4c2e0903c23aee1a5ebe030bdbcab71dac0205933eddf327f268b721cf416febd2373c8b5d9f87a9e7695b26c006596095e3ca7964b161de25e8fa6cc4c81f9131fae934a43bfcec0afb1959105337f7f67218bf05102a2fdbfc3eb960bf1595bf012cbf0a717b2164bc82d392758629aef59be4a7f1d066109d755c997c23f2d8f43534049826da97c1bcac90d68865df9a65def17df57d5fed4545fb3ef6ebb680d93c0e7d2ec8fab0ee452c6601fe4bb191528a0c10662b5cb6b607d170591bf181706cf2c005ff0fa06b0f9745795bbda2b3f2dbc2c77dd07632aedbbcf84c48581e022204cd0bc1eb41c3f649989894d6f80f9b79d5308eeff98e88dd04441f3a32d3aace853e7c59766b1bec7f08bb328cc2e7017bd292ba4b1a125d1470899de3f2eb5e0fed13080eafb28eb9f47017d71a7f84a5df773f6abdc836409e011c38f74383b86ae73914b502e10f51cc1445fd8154e3b13ad4032d8f4c497a17ec70181cc2c6d0172215e1237fdf7b764fa4f65ac0540c8d24f3a681190c61e30408ff842d20407f2a0ee4d2732e26abf1782dfc21ed17ab0c28bb9fe3b06e514efb929cdf31ef19e3f40c417a6921a54e357f6acd3e20141afe68816fdfed2deba3df021e26a414697be8056717e35a2f5134a350fbafc086bbcfdef6d2c88d06343fa18669a46c8881202ae3b18a3af91193ef30b01df9ba0263eaef6c0fbc675d37c8c80897a10c632fd02c18b6b07369dfe086fbea2c5b4100b889eba1827d89415369a851090706ac854ad9f61e27aa679633fde62e3f3302a821ec40fec7ddef0b88374846c0a035e5c85747da3ffadab286d8c47eaa4cf82f12c4fdaf633c8d19e5ffafc088139a540805ee43a830a80d0043240d35f01119bbe3bb472016ad7ccd62a1c000b6cd1687da7f112cc7254583004f7b62d38d4e097f1c94a613a3ff9b941b39c40815bd6b06f4ac4fece147f875319fbc22c41a26593fe289d9f09fd880ecae3480e1a90148d995aeb58605323149e4b54bfec687a4c00347c98faf58e8b02fe77294f2e2411fecd339260cc93fd3bc198d7eb47d0f62a4d4fda703b5854f6abfc205c32cf28fe73c07d9b9a4ec4477d2491a00f92cd054a7732f005edfb48310d2aeea404dc634c746337f34fd79b5ec9eff204dbe54354600bad6bf70c59c0dec870b1b3137d095166f77598fc8812ba16ba05fc1fffdc9515abfef2ffe907dcc7f1af0b18045f500e95fb221c7f607dc67ea4112c3ebd5af8648e7a81e79be1c821a0fd5015582b06b1fdff3ff7b7a37c001ec63a4f60180887e204ea2b2fedeeb6a4d2339f26f2b8f113e9c2a5ba9cca0bf082145ba7a31c6903991d9478ceedf7e2e19a152173f03aa0612b9af8032d15fcf62bcfdb148cb6d2bae03ae28e97996ec0d6d54b590bc284b563fa55874105ce74d89d14ddf921c2fbdf841beefef9ee513897f39ec1d1ed8d9003c17b8619df5fb0fe6fbd8b843ea817eed87270817814f94e9b57016ba12d0e92ea00c4be8ea0d4fc0137f7b7ee1688221be77962e4efd2c7db84dfef1fdea8864ffa6ac027b3043501f8840e9ffe3496f3016ac142f18f4dfc19cff7de1b5bfda218f311a2c80fb09ab6a9a92fb2d547e13431600c137e620f3bc1000474fcf30d867358ce4476a107feed05c18011ffcac33de6926c07dbc23230e7781aca65476c95b01471a2c06a15dfd458bc6fa0b3bf48e078be99bd7f13fcac5169e8ff36ad87a7d576021683c0488213f28a9d9c314737f2b5efda6318b004b1fc5a05006050f2326b0cc0400103cc5ff02e85a57592f255a6f78b597de5723a01b5a122abe9e40717c1ff3a34d7eaa126d02cb81052f8f4d10e3ea0d71a05cb09684355c9f4a2e01c85bd84eafd64dd04208067e95c8a038e0857e1fcc41f9c922dfb1ae82eac986a59b16fea1345108ef61f84992096e87a41a89d63a928e37ec5987704ba02feb3fb615d4f1201b898db0585e3fd08771c74a6881166e4720dadafc38d3a79383d60368705c2a16fc6c698f6a9cfe080eb3bb8e87b06fb37aa13beab26021c9d8ea2cafbeeed9abf5501986ca89e503efc4fb268de2b2ad7e10be242b6fb88c279b531bdefc680dacf50f6a65f0a2936e697d0fa00878db9075e741e102f57b59ee805c91911ef66701a724d7ca5b2e01392f2bca11fc045e3d254ea8677f09d7a40204cff744679f2a5adf69c9789e87d5c0a70a0c8e6c998541f865d9a77509a42f9b5914060d2af9dd98877c037d692c56fc47d978623f7a2a6ffbc2ca2c710f5f75d784eab1fb401cdbfb9d9668800deb0d478d66fcfa52b49353f6011b229587428c018a9321dfa168091a0f60d6532fc2d8aa9ac0e6dfac5615c589b640858903afc26e77ee6b5286e0c2fe96b4204c2b5604aff4830d3723f1b68f63e16a481108153d6299d0076958b78ff2a07bdbae9086f3bed4cb27eac1b17c673ba4d7926f00b07f402c00b5faa134b8c8f55400af4edcff5b37f856fb70720af01d8189e681739fcf881ab0522f3fe8d13368cf5e823718262bb89efd0be9faf32b7dfd9d47dc01d4bbff2f0b172d9c08112e00ec9fd5f00456cc143a37202dcbe4e9c628c02943c758e08f7ff6a4a8886bb4fc231a5140d85a1d5815f5a9cf53b38c2b63e80798303aea8c1e9aafdd08e46e0639e02c32cc3ade93c2ee3de03d77677b91558a4abdb4f095887ff8e1a5f169eee158df73dc145cb0efb4f87cb9788e86ee50d38a96ebe4e05fc378334c00d93bcb269f289ca87c616ed7cdd8690617dc5812b53a26557499e6a9fc1cf3f29141f4084021de19874212754de0c75f87df583c0580077641808f222d0cde7bdafc0e3a54c0f5fbf6fca1545e0780219db102e40b9b337a0236e8284d7783e92970661cdb2877ba1ec5c39b507c303dfc0102d5136a83bec58cbb2fdd0a1cbf7e07acfa1dbd8e495a4c2bde7f292da6ece729596e0f8f854ff37c6daed434a0083b135ee6f2c2463e9a4743c0832671939c4b05085a4a2a3b088e03414f8a020e6c290fbc498de467bfd143098e7bf02d5de13a6f16e04735c2950e8cbf66bec499d47a7e4aadf7b9d2d300eb7f1c80321deb00d62f4df3d4054e1b8e79e447e30ded9716226fe1b9016735bca000d1935689b8beb3c48abdfe1b860caacb9f66d901ca523e021bddf951d5661bd10c2d333b04f53a77f4893c8997d9f04100ebd2205e602ecbd367cd163e7e1f9d7412a883abb74fa8815f0010f5c11f660df1f824f3e68563ee15180fc9ace8087bced19d369006bbe6a1bdb5dfe7395b02b041c01db028c5d90395d995e1ae667aff9ac091724fa22c1218e56a86b3c7ed9aed35ffd8215c4efbb9e18f5ca9a12301b2e068e4e8d8184b3d717ebb24b50482a7e698b7a95af75fc1943faee1e6c943c84f1cb407d9918a93c867fef811cba5cb4fe89d1d8903629f14c08e1949034d45a117dc53c88121e6ac121f970acfb01a6a0b5625f1f4836dc5b4750ad643cf2eb76654e0ba2142d065dfbd177980df1331402cfc92426aeed79a706d7838dbb4a3704eed3042c5492f2dbd0f02f10587b42d9ba7b421cbb901a88fb4d7b692bdc2bc15d5731f6f50135588be412ea2479f20067e053659bef080f814db5c795f15f2435b27d033dc0ccdf69e1488d75cd7dda46191d0523e04b2a03c208fd24736875bc02e6f43ee338581affc2305e5e90acdf3bf9aa8aa1d62c660c5c3e426425bc65d5a47b956a53cb023b0d9a8438d4b5de0d0eb58b7992ebff3709a9078b0883cacdc37628b008e9aaf024cba01a9b17acb88a3fb5e45969ad80803590758b370ef2db226588751210ca261b35facc0c1690fc7719c818b898841a7d30062cf29bc84ea151cf19a6b239c056ce3ff85eac84be3267c4ca630712992dc5605600a7f7a1668cdbf86b59c40cc6985d3d17a35628b0e1fa411e3d4460ee9f114bff504106a03cbb3aac84265f6f0a0496fc5d0a375da2da027c14847d931c0b773e7707c1d80f89fbb2e60ecf648c0d7ca7365f70897be03d65c6420fe2542f6b7dc0d4446ddfccf58c2dad119ee20d2aa391c298b40a55cb3abe0ee7d5bcb42502adefd13a3a2ebfd3a023c0cd540c9b428f788210e50f9592d4638b9aa0f20a85120884c640b614f63b08b42fc651963f8986f965a9ba86962f0b2679d5981b1f66afefce2ce232f0ce782496459d401b82bbf71d0b9abf811b247a0d47e13e11ada446e903b76cee87bb5206e69f98afe31b7fe0c087215f40b8270067d3f5f731eb0fb183409dfd173718fe562e98efec3df8fa742cc3ab23f5c81cc3a69e075bc59b78a434f2860cd47300849e9c0640a95cbb40a97b0922906f7d3406ba2e484928922381205ee2e11f64358594d39e1bc499a5135a89be1df8f87aceec68fde5cdda6d6b341bde5c49c0258e3bc0e6f188f62b34eda2c541ee86df72698db3a70f77bfcb3e614e8c58f7f1d 10 0x5a05904704604504403203101c01b01a01901801701601501401301201101000f00e00d00c00b00a009008007006005004003002001000 0x8027800802181c801d01b921e81a7a1b81986248187a24817801e81686200157a1e810861e80f802180e7a1e80b862180a7a21809861e8088021807801e8047a2000080278068021803802780586200207a2181f862181e801d01d7a1e814861e81380218126e2180b921e80a6e1e8099221808802600786200067a20005801a004802180386200027a20001802780c86200207a1e81f921e81e801b81d801e81c802301b6e2181a86248197a1b818861b81780218167a200156e218149221813802601286200116e21810922180f802600e862000d7a2000c801101c801881b803e01a8011019802f018802f01780278168027815803e00b803e008802780780278028011020801101f803e01e801881d803e00a803e00980278048027801803e014800201380188128018811803e010803e00f802780e802780d 0xa000a000a000a000c100011100c0a00100c0a000c100011100c0a00100c000a100c0a00 [0, 4, 8, 12, 16, 20, 24, 28, 30, 32, 34, 36]
def HCS1 : Sec := ⟨120, [[0, 0, 7], [0, 1, 6], [0, 4], [0, 6, 25], [0, 7], [1, 1, 8], [1, 7, 26], [0, 0, 1], [0, 1], [0, 10], [1]], [HCB1_0, HCB1_1, HCB1_2, HCB1_3, HCB1_4, HCB1_5]⟩
def HCB2_0 : Blk := mkBlk 15 12 55 55 0xd326b6894c9000f1f1c4a6138002bad0383e7060006c41e8cf214007dd2d891a05200cb55b9248219c1b44ce3ff12a0021cb976ac75c00860b67de5500e48d515805955841d4bd3dc53a34c3d6ae7c0c0f71e8527f859f982510d4cf6491e39f1eae29ad0292f659180c0120b0008a1cd97426b0010d8afd45868002405605ae15a003b39766351dc0077cf8c97726600fb5d24ddaa64021861c33c2c35748e00a7d628a707e51aad640c5b0f695ce8feb10b1d51a26bf3ca5840824a1a18dda07e3578fe2f6deb4082ae5c230001a0a13fe636800481fd43c25c00091f69d36bdfc015975f3e703e80282df051f673004326ff60fe29767ac0f78a35a2910aece56e34a3a1ef76ac4c2142c3ca9813734cb4c81ac49a6ee2e40fa37a81459c1277698c194ed60041df1c14a5d000925fed9acebe01009eab8da9510205e963db38300429f5a7f9129926dce7e46c5aa50e0c0323f7b4501ffee3f7fbbeb13db6192856d5488773b01f6ee430f2f493064bffd60a7210df9e4003fbec85d03dc007fe3cda99e16010192f49aa12c020eef81fd54c6abdb1eb7c49529887da683b8db05102d2e0482fa191f957ecdb8eda03d744bbb1a7ac07eeb3a7331eea308779d316330020219462381900416c816aa74a007d0b56b2566204eab7621b9be0a2164683d4f1928430ff0e4ec7afb83d7575ff08200ff3542293fb521fd29a100abb83bfedcce42bdb007b9e7de8e39400f7f7eb6413169dedbe1b0f075a03eabd2f417c8e07c3747fafd23d2f739924ac3f201e7269cb17a2783eba3a9186fb1c8b33fd8939c400e3aa40d4899f360d2e74fd111e04042bccb8b7458822ba5972dc746f9fb4545c1a82202aa3a02f92203eade060b1389c8b36b652e5e48cf34efe60674af9f5529c7eefd9b44aa971e2cf9647f0c5fe8ed7d14f4f3bf87d5f6f5f6ab48a44c1c2f6655f104402189612513bd3120af46df3616c54e1cf1f361d417d53f3208f7e11dc68d1129d0104b8338ebf11a2c893a45fbb8333f3d43f32026b277fd683299d0b7631c5040d31592d03eb23f8f7e92e392bc290a1a87d2b38afc795e67305eeb2bdf3016a23205e665c529362497c6f68cecc548ad04e533d6f86f23f484eb9b9621b9e6506b747e524b50c7e39f3d 0x85208420f9f000eaf17cdf829001d976f0580d000604297feb52400809ea44319f601170aedc2980a42336272a32ca004c94d474e90e0083ff129c20b050c94dc1937afe2202b9aafcfd7063e5620ad859f728407bef7e5cd80f661489ffff9d1f3a312a8b32f5c1a0f7e62410007b5b86b90f0000fb1889b3faf001eef760787850041f55494cef60083e6b80db72001030c873f00c0020fe5f560cb0ac44e878121ebed87a8636ee1101c0f8f04fbeeb7e09e5c637e420bd03f1d0e4ce0e4a07b590b2c8e7688fda100e1a840022379cc73302003c598616fb12007b2c3f3f7cec00d9593a1cad6001d3a9e4bd5360041f0b96ed391cb7d435dd9a356c10039dc64cfcb81f0d98022d2d83beabe80b1797547bbcecd4904880f7ae4bc397d7f5911fed2117c003f8a77a9b3bf0075bb76417b7601065c3a2d117001f355e670184803faae062033b667231e82a8c7a90fb7a190c5801c1fdc167af05009c23d8d0a763b687dbeec155c2e30fcff31e5478bda002c3ea016c003ffb9881f3ab007ffdf307ae6800fffadf93340401fcaeb53d95ea7c0c62ecc1947607a6c60e9abb2a0fe2b1f19e878c5fd62c3675fea841168b7a4b02407e4626653cba53000a0df19c7801ffef983d734004000419f0a330082298c531e2b7f0f69994f536cc2029c285c8da183e7cffb8cdd4347c04eafac54500fd8c6f2a8a1921f86e48c3fc3e4c0d95ed1c8f000810b0c37b4bf0105381170989f69ece3b156de2b04075f33e4d0a387fe4ba70f4d1f303927c1179a222090fd21b3dfd03fc5615a895ec97e9f6368cb8e010e4c9befaefb1213a9822b628d03fa1f212df31807d3b10cb6edb6afbbc0b62a7e841fcfddf2dfbcb43fcadd5ea45c3f861b38a938d3d4f7861292fea43208300399f0a624033702fc9521879592ff1041b5506a595d80fd36de1c560620092e58cf1c4d8addbe85821e0d1ee0eefbf449321ac5fe008d862a17a8c405c8d3a6a22ff86c1d779639c831e6f46c913d922270fa446c43cb405c8a4d52f9fb84ca67293648a4fe22522d6635b294c0e0caf755a3f695c23b5b9ce8cad43e561742ef17901f817a8fe4fb7260caac9c3dae73e4d90b5d87c467d7546fe11d74e400d27be1f38ab856eb53c41812f1455161d 53 0x88bdb088c82fa402903a3aaa9b6205da29a786a315c51b50c85e17d173f2613bf7bb0851ad33da1a1915822adf6a1180a0ad0928768c0ad7fdefc432d182b01e2f52dfd8dca9bdbe74f587c850650c59b33536aafa99bdb2a710de78a9d5c29d0c9f1a7197993d44b4d37f39756a44589c1f7d1019e1a1e39103534e22e905a47eb15d013846ecdf6527beb722378340068a303b49d4501331f8de6c893e54770fb58fa7c03b9a2205d51f93db4c4ec015e0faf9611ee756d25756fcbbcc68d3c5ad68df80ad4a18b1e2f055893020908142030e84641aa1e3f28414dec3168bbd2409fa7d8ad0f51827a1b4c3f967a29069728025c49e2536dbd095e9afcf6269d24fb9c2088bb32577347713fea333ab80ad95f23a217e45a29d2db8f6bbdf8f35f6475f4f40421de5478e01c5b77781deaa016c72ba8fefb3c8b07984777c10bd6557b38c4b84136ae91ea59ae3c4cfdf19b8526b17bf782ad8b5894a1c3bb875dd78b332190961ec852cefa9586eff42ad7e6165d57005d3fbc9a65cc7555ff068dc5258410446bd1088b977d01ec5473600beedc7b30f7c4a010133e330670ff7b1d173618d7bb8554dfeb02c278dc047804a60b8087b9de977099520e3b1eb27fc5ed620276240f79238fc99de1aed74d14b9d3012d3f1478c657f271a260c41a3e3e8d60df0b95eee13a33c3b8d0e74f737a066a7c8520f142f69bfc4c635925a05ebd109299171f02251529eed487d7908dd81b50415af75e38516dfadadf5c4030cf9d0f157830f18d2ad384f106c3fc531f0ff69ca1383001ee805cff9de1ab98a847c2967d12ded63d13ba2e37d6a5fb70da804b3acf9d0a2a105ca2955f998697f29bdf37c23b9125e046d8d774a2b4f8c4d51e4f5a67bae99232a05a410cdc4eac277dbd5c4a4f0aa498798a7abd91dc96fab481a22273fe89a409730a1733e463346d4b001af084f79569868bd77345e8d3ea6ee00633862bb0408048e78f5569f4907a6e8f7f4c0ee9d63bff94d297f0036c60cdd1f993acf25457a26d693abe4001ffd516b47433f44113266f1ec7498ddb7134e90abf777d9869dfcc6a3ce4e5323c106d355ffcb1c715767749e0cd3fc3c19 10 0x1401301201101000f00e00d008007006005004003002001000 0x8023c03802780080278068023c05802f0028023c04802f001801880b9e2780a62278099e278086227807803e008803e007802780b803e00a803e009802780e802f00d802f00c 0x6000600040100060400060400 [0, 3, 6, 9, 11, 13, 14, 15, 16]
def HCB2_1 : Blk := mkBlk 8 13 55 54 0x992111df548000a6951eef818001e63d4eb6f500048063dc6a8cc006589345993e8011579b18f03f00225a6e0132968441b5562ad2e7ccd4d29e4679200149841ea08a70019735fcd8dd0804e6c7363ab8a008de34dfab7f000d29a281cf82131ed332947fdabc4c4813ff11f0007c9877c08aa80150367035cc7001ab2041eaafe0046727b4d1db6ae7c60ebc715b8412049d10e51b0016e7923c60d400466e08aa5e7a007d37697bae4598f3d12b59278872b6b5bb9d4cc003fbfd9304bbe008e2d0aa9b199e8e6b8f378e258a222edfd298c0003d2f7d33f8d6808a630cccfc94293a7b9658771382256b6b92647e23f2efaba00476c 0x8eb6a8e30900021864f49ff58009933c8b5ad0001a23cbfe0d6500982fde834070018656550d364009b72b7d5a4a401f50f441684e007c79b533c2c0015bedbbe750000a9e1ab49fa1401c93c3d22848007c26506c21f0015b6f75528c3e883fa34b1ad6a41ffb14126f60007dca04480820017946edf8c3000800991dc27700238e0ee1c0872284507d67195f81fffcb80c4a400a79bdb30dba001ffa539540640075283c092a8e321398dd75cd8086c37ca19440001e932716a072007907681a0f42e230535ae19d59893c8dde446c001b6eea59d333507564538486854383971dfd13c5473b2763fb505820c1f0d8a02bbc 52 0x8571261b0276b50ba4d5ab71e9832f6b8ddf0c18d7ce1a3165d4743d4b8e922f660575731f65bba96b3dfc6b31e8313708fbdbf5b29067862b0ae89fac5f9ec1fe9b56bc1b3ee83a99fdad4d49816f0cb55457fb439f7e624636797dd43f89a39e895e56dbba322097a5f47748433799401a12d60961d78370c4f7da02659d92ea5f8a4ec7e68936e99b2550ffc0479a6f393672a0693f12a6d456206f609d54089617abc934990520b49a3762d9f25762e38ad0ea6388a9c0f5ea71687728f0f21b06b580c4e355a2861ed225a52435735e510d2a304feba7b6023a205a4657880e5f28eedf2011da8d 9 0x8007006005004003002001000 0x807c00601f000807c00e01f002807c01601f004807c01e01f006 0x10004000400 [0, 2, 4, 6, 7, 8, 8, 8, 8]
def HCB2_2 : Blk := mkBlk 22 14 58 57 0x21f6570e5c1cc007f15224fbfc90020933016241b27780f981638923626020fc1b53118fd80f1aa05f8fe23df68e0badea681881177dd0478cf3a02a2e11bcf1f3580aadd30cbae4620065044cce3e6f7d6de24b3cd9ec2082c49f47d59ec7cc4cf46f0813e1fdfa0cd6cf023c82d361255022d61f864edfc32f2c08221ce980fa36a1fa036d62e4d8ce82aa69fe0f0a449f7498c611c71bc862653fa6340b823f1c4b1a914400770a1476547d1ddae97ac5721d3897fd1e9481524131f195f84f6b893682d59b695fb4519f26b66aa84ef1c7d068b9e97490a20724b46a16d53b80c52372fa66aa9ee5aa35f3d50f38292c23524f5c79fe66df2b0d62a87fb14170541a962080c74c60225987b16779d8349ee1fc940bf5b879d67ad619308c440e20da57d913f035e7d9031a97b4252239cf7f5e093d0a8ab23db817010f9f04706648ca40080c747d38f33062076a8e4b6ed31a8641b2b505e7409fc7a3c2dcc67207e83b70e8008119f69c4964b6332181daa30a566c9920358fb28f63723817f48a279ca1ddfe81f4840a826280412b344157e55f6e0609608ddd1869cbe01e38e76207fe6619d7843980a5ac8f8f6b801dce03c54269c10823ae02c6e71da58563af0b4b97e4a321806d986798600595b4b169299819d36bb603b96df8089699b999a085ee5eadf3108f20854b1fab75f4e7f03e74b7c4fda5efbf067aeba18c893985b57c1cd49e9d6a4795378c7831165fdea5995a04457bae8e3eab78459854f60b97e0af9bcbb74c3a477a0656183039860b99cff486373876db56c0eb097da158bd35fd46cab6eb11c7381b7702026a52627776007ece8cdc97c968200cd064871b54c7db3e03d96d24d20875c0a29a26c47da465f5f7d82c201cf1beaada50c7fd1e8b971193b1ffcb8d5aa6d7487e81e269d5b1ca1ff4783d46c2b6081fd1fab8509891f9446ddead2cd8808a786d0989d99f9d5ac2feb673e7f72ca63e193ea1ff30d563000f888242b1a70ffb57203bdbfa82647007cacbcfb434923205b1b699e6c274821c1b3a8a769ddf833f9d552af1b7dbc066ca3ba03e05f49abaa4ede780b977725c0c76a0114c8eb75ce107ef15478f93d391feec3506b1dd2c7e659bbb5e4781201e4c20158a6fc7f42fecd52128d20689858d9f9f007ea0231e24349a20da1c66f8f46ea89fa2ddbcff337df4184d97e8f8007f6dd55ec52dbd1fd56f4aabb6b4c83e81adb2d0d561f999dbce6d7aa57ff541d73ca96a20c5ff2f16e48e08037be90c90ef01f7d278b1a5e31085d30f5a6da8b6201ab78510cb48884b482d39e76029d698cfe223329081d7098347e5995954e29723ede6286d4a3900e06389f74046df54f9188263d1dc974e6c1fb26e7b6b42cbc8330a214d954961ff1cef7aedb4327cca26b83804061fced38d2d5920881361b4afffa842034e1332a1d3d881a5dc947835f01fa8655da7415fa83ce5ee800f5d75ff159f08fb51cd80d7dea092113f60db6ad1ef9df00828fc578d95b821f97d26039bd30081e5e952dfea4e1fc7a800f7d1a987f4b226f2a66c01f9b159a29af6b8820c8787e0c2e41f6212a55551f4080a952a30d43479fc23d004880bc081c3cb9a1a6e4c1fdc7d832f7c554824c5a5eca25e720ba27cab553e007f7a58db5b8c102009a6a3d999c007f2bfbbec3c1609ff5b7b38324bec7ffc5b830f4daa1fc3b65860e8dc87f6a978a16e2301fefb7d55a4c4ea7f0eece623f043e038b45f9092540800426ab219618211ceb3f4aa74c97bf31e7e6ddffa1f25c05b66f82b17f798697f0e60e2015e604d25d480802c7b228918b2209c98fdd3533c081ce8a844e996620560c66439c32480ede4200906b11f38f46bfce31e07e467516b503be1ea1a9834d8d5a883d45fd097d8615f67dc9fb2587757fab2d39d4734c205b9ab51c31cdc7bcd4d0157ea101fc2459a60dea607d19b6a9715dc91fe4d27edb157da807c825c9e209ea098a735dc24b60807162f314de3160d3b068215a8aa7df74f1d90159c1fd5bd0dd7ecd51808987a7b56f301f61caf750a8050820b0fe5a695cc1f9ee41f87797f282444441408a245fe489cb5826a3e82949a7839266c22bfd57aa0f4fa484ab671879efcd1f781351b67c168838f16d38e87ac1e4325fe0f8a19c84cb2e09102dffdda2de896aa5c907fde1e440f58341c9520d2513fb8c83147514a9de899fe9a6f5c08b310820f9a206455cb20236386da2b1fa814f9aaa5ceedc9f1375586b8027d807f79926cb1681ea815cb1e2588e8c47eff0e76b301f84bad26b9398088b6eafa2427a31f77fdcd27a4ad887be2b3342d3975da32ef09386a108fd4e86c220daaa3d8944e3de50907ff6245113a2e5a1e6ac6dab0dc06710171b667e11820d1392a7b3d5a061fb81eea28162a533286d2aba3c97dc50d01d65760e1887f30b214c367c670f4e10472960ca941f086fb6d881bc739c175755e08ceedba9d1cf824499e996b5101b4c454478783139ec3f01adc32fddf81ca8ce676b2bb176746da744cf6364ee9576c4f4475777eb8f392937bfd6244d23982a 0xfee28c2d3bc00082d52003dceb00409d90e28b2f31dd88d463d5426730118a9adb65e2b7f5b6ea0bb72f6c084175a8d755c1fa1e55b78f63d901480199cd166b7f3c0129e69755407ddf157126a1dfeeb790529fe3103c760965b64667ca9475154b9a43f5b389174d06ba021affa72d3048fedc6e0618b330821e793733eebf3eedc94030a465607ddb0616fea64fdd1734cb04b8483b99a6e6664a64068123a2ce2002042d7cdfefe18f051840279e4339805cce88286259c2c13238c0b1775e6e6cad1444ba100303ec0974fac83dd0107db7d2b407c07650850b95fe1d9aa9a2007500ceb78bbf8a3382b96b1780c3c93ff9fa34e183ea1fe5b3627386ed5052368fed86eec7840b0c918f4403f17c6d51a58f91f77b2acb206ff90ab0f311c7940a7cc5a25d22a5b24651325a16bfefe33f97263af2536ff1eb34bea80007e92c1db2074833e4efed5a395422247a3d12a3bbc8fe51d318f6e3158035b888458201406a34817e0efa60a3efec6ab5a14f85e35d20baa89813ce25f7783543f59f3a80e72739fc55c8250fc612fa54b332a4ce4b8829b638d3d77c40e886cd2eb2d161b75081d273450ee85dcc118a03081d809c85a4ea7b703579745329b2844247c65eed3cffbb19acaba4627cf098302438f23ffc56e546e35e219dac578b437d4f882bf86281af87f3881d598005fbf59bc11a532d1a239d90832069f2f5e2ed5940e01483db643962f33e40915ec0623a67de5f9de9714950307fcef1ddcb78c788a2ab0b696adc11ef08cedc0b51dbeef85f93ce810992c837148b7e6f20ce84069c88c008ac160fbfc02045370f99ec0c0fddfa0f75cf06e81d00924f7fd093f3659adc78a532087b29e32bc4acff2c45339a4bb880210b4010f59c401576ece3c7552034eca2388c770ffbac00f03d5707ee6b6c7c8f2e04051c3d9997c641fb8156e804d1cd00472cabf25c8280f3db5023184a3fb6af4859095920372a2d14dabe100497e3570dd00819cd8a6164a573ebc97549c39d49fab9f3a360a54f05399ccff53d798199608b166e41bf0e230987581adffee79d91f0ee0fecd27bc41dd40812a7451d6556a3fa78c6f3868531f936f16ab5b248fe73d74eb0df567ee97487b69dd6408e1b0f4686e320648aec177c5b904c240d3ece6248616cd60ad5b4f3fa9aac361b4001fd139b1463e7d0ff0793b976ba3c808860168ff0a43f10671527f89b5ffdb6d4f2790a50314193d2cba9a8027f52af08e063ee83eeb3ab3e821ec91adbc2adc100169073c2f34c841160d791cb4d3b1bb0fd350fc22051c6c0ac711fccfb40862ff63bc85e75426be59c9406c5044f7df6c1f26fb4066acf88fffaf1daf758b283ff2ee5aa74a83fe413f8a050149f975bf2d5e64f4fe523d33d5fb1c82755bc08be3ee3f56fa687cb2c0204de7ab28e3bacfc8b01fa7883987fda2bbf376647beb973cd0ba0a3e1d87137550ffcafc0aebb2bdd9007dbbe136aacb0440885fd12d11801f6cdfaffee8b3102cc9cb6c90c227ffb0d1aa29e2440a2a741c995ba1f7379affffcd00fe50ac6523dc187f13858bad49553fc820d8d340f4203f97a23214041014d70c1ebb790820c45d1d06c403fae26175248202013ee59b4f6800fdf4c5e7e08e00815947dc912a0f3f5a226fb2e2bb1fed7e640446221015e265a26e9c47e4ddb8b0db0bc3fb81c87f601a61fc698ccb3393550378f7368b2c448019309fdc98744128e54c200cde21697ab5ec85101018232f6f4b59d80f204143883ed3fb82fac8110561fe3c9f3b09f1e0ff8a9c22cb073081ccef177f4cc8406e9387f253b0601e26a5f216a48fcfbda3f28e4687f8566c17a7c963dfedb9f9251a32104744a77c899101205fd6a9fbbf814a7ab0d647b63f9692cf8cccea2001b037fed6cf9002d9942cb65207d377c50380052bfdc0cd417b3bc5f8dd0dca36292301951a5e2a77f480837ac3a0e0c7c1a1488da80e061f63bf1e2543a0100481749921ebd7fe1ba905f14c53f3f70dd8c9b9fa038df98273c2f8fb3917e1fcd54080a410c823a8ec408e34a354bf8d60e13bfe29106171503693b9ecb7082d84fa5e17c4a3eba537458ae4220f63b3e7fbbb40f39d8815fd392b847135642d50d2bc50da0be5dad01ff6692fd21fdf0e6f6ef163202c9842dd1bb1ce72b3ff24b67c3b6ec206d750eeacac5102983d7ce3a04580cfc793c056673d85030d062b1ee03d34629aa7440f5b082bd20a9408e3054fd6947883d882298bcf08a2266108551d4cd2f85a49ff200de8867c153b9093afbbce87b14cb24c239acf7336fb981210783261a25107f358bc15ddf2dc3df93bb09567a1ce9e2ce069d70104fae5064e39f065037a350760f149deaeb34913cd1f4e73f951038830893e2a4d593677d39dce342b7d3c1909b29245ae16159ed5aeba389af269e5ffd69de681b105b29088a6b74b74538b16d7a666ea16c33ec04fddab21dc6d92aabc85296d0a256c59aef46ae7e759db1f7962252625c81874ea01481e 54 0x20a906cc66f2dd813048a10a8fba097ddd8a5db4583c98b92842ed6149e712fd5a4f7cefebbb286399ff680be8041107cc8869c7b3f021429dca2ffe6a77d8bcd2e9071204d2cbaded0e47babc2ed9fe9e624074c3b0e269781e27dc438a51f45f93fb166b97d49e04fd5a1ee129c502a49d32822dcdaa5049c1e6b2b45e195e681eea7f9a5b579f01df15566b3a8589876e4032221b1c9d0c4a6397c83cd2f16aa25f8a940ca25c198203dab37cae8a2524c6a79b4047d7279d70c1c0218e28d55f298a82befb2c6016d21e0334ca1f0c78293272d561dcdd984402591e978f94451e44dfce0cef9786ced0c81b4228e058d6e09f3bca7769a677f19fdba97b31e61b00dce540b793238af6f03c1eb5b12fac804d7a80d0d192398a3d5e434484d878a6746987ef19e183022dde2dec830d5ed62a05f9e57749a9716168bb9f1a3807501f76d0cb64935f7c9491db225be1fc6fb2bde178988d532d40fb9a5f6c9ae82d313f8c00c54469d445d8ee4089ca65b78ef7bf0bda585f5764eab017d986f70127a38d5a0c63aaa6dda477da07b52dbca1e2289bb78bd1847f3aeb2db159fd930661d6f2e1993c2704363355a1453fed12fcfb84648c4b5b6235caa4cf65cb6e37805172af61ff601269940b110686e14fe85fdd6dd7ce892a2dc4aa5d1a2c22b3b9967c703bf9292d7b92b26ea705420ac06883746c6812e3ecea26065f7f7ce3e33c3370a3aa6f5479e9f9eba6ec96e997540039b8fb9f6300083b7620b66c94e31c6b4e32066a9743f9cc27d970a4f4a6da9fddf4769a551b7d8c08c2e802f60a501a73ce8877e3c452a738729fca81d70f38127eeee89c1eb4c9fda0e3a366e458069d90d6936d1fe12029ee9a3281156c648c610e05e9c6e5b22157eac64d410e2b5f73cf04488ed57e57ca9aa26e81fc78342cb690a81bb1c0dcaa8be0a3b15fb509468009a1b9f9b8f9fe4feb9da0db4814f19414d74a2093f46e04dfe180813a87055d5df349c0b377c8380524af04ca025ff3a39ecea37f8326d0a5ec3addf44ad5447efa77dc06fbe7f0091fab93c86861d87d44777f0bd431ff8959d77e221818e06b1d100ee0d07e052d97b88370e1bf19d8de075dcb86464aa7eb74f8065ccbe0a17302eb93d287741b41f546cde7746f6ec081a85fd294afafeae06fd47048281b7ae5c049d39d260d51defa92f4281abfe83ff2d01fd0fae74c8c897f4b859d32100e190ea07e701597d1c2941972b018cbed038d6d3989a6ef2d038829fccbf6a2bd5f47f66400bf54c620d368353fe51a981fe4ddee1359ea4de763380c17caa20cbed4675f440aeb0a659880ffea61f16dc61e5b566446612814e3be1c144c5ebf7a70b7eb12805e663a6b5c6df1709f45d61f684e2251612b59212522a62efff27c6f1ecb4d83cdfad944789a8da7d4ad26d857b6e021a1648d04fc7e366a3f4a656207db4bd1b61af7ea74869fd08f5f4811243152707e1b5157e20395f73b5756a05668177b08f53cf3e03f27687ef4fc827686d7b87b5625736c539c6117f867f8bd557e1ed78a96c046498012f165c45615f673d9c52d8ae80abbb1c63d8f5fd0739753ce018057570179206dfa11bda0b6ce77dee5225da2fe9fbcb36f7eaea481496736b3e4920f20e7dd305b5855fd16dcfc8a9ed1c9633c9fa283017144d97c01fd505583d0e677cd26e8db56ca20923db564c33382cbee7183998207cf9ef7c7b3a7f55e23bee856a039cb0d2c7f4b7ac793f64a8fb1ea9ed5992bf139394e51beeeb35e281521c01bd37f4021c474ea4e04e380c33dd168012201ed4e419ffb836fb1a63d7ae99f38dfc721fb9ad20300b607a050a3e46e8ce15ff53e440302808bc9399cc1ae47b68be26d4e67c1309f33a472dfc9d3c9186d9f7f022261533991fe34cda19877381e07005d438addbbbe59cd4c947f6fe4a16227e2094fa60c2dac7837f64362e3d223ff14c172b58293a6b6ceea8e4217cbb147db2b97790ce9b59762dd86f79e26c5549043e42fd96331d7ff74cb0ab627b44672116e7e9c497bbb6dbd51903e81f20c47a20dfc2c994ce387c12a75b01ac6e220b26c715713821b1614c749fdda390a5cd3d7b80da5750dd3805e815742d08fd7961051f5a9dcfe081aaa4c6bfdc8f20e2979635f5f462d570952668a4b1e0e55e331988a0e2e5f02291274b3549526668663206625be8972f5070ae64647f16708c4ce77b43ca2c3f1dfe02a4adb2afedf5fb012850a2312b29697d658691716188ebe8eb7e50f2de9ebb60c7613418cf94c620e4fa099b2af195b15563d2316a0b94f7b93650880ed46b4eefc01adcfd32c206459e143d4cdd545a27a3f7f998914b4d517df3051a69ca81bcfda2c774cfd3994a6e4bdcdc918cf549f 10 0x3203102202102001f01201101000f00e00d00c00b00a009008007006005004003002001000 0x8023c04861e8117a1e810802180f861e80d802300c7a1e80b83224087d1dc077d22406831dc058020c04801e8037a20002862000180218008027803802180080278097a1b8157a248148620013862001286248117a24810801a00f802180e7a2780d7a1e80c921e80b7a1b80a8021809802780880278058027802802780780278068027801803e00d802f00c803e00b802f00a803e011803e010802780f802780e802f015802f01480278138027812 0xa000a000a00100c00100c000c0d0a00100c0a00100c0a00 [0, 4, 8, 12, 15, 18, 20, 22, 24]
def HCB2_3 : Blk := mkBlk 8 15 55 54 0xab59c89e7aa8011750a9aae1f802513539e9b48a834f16ab7fd50407257f39ca7e70107f9ef17409901e5a426a4df4a6395e8c7227ae88afd35ddb697800d2aa8f497ff1c1c06ff3dd523b845f901fd05c2d07d1ff58f72e740ea932a075f5b01b79da55c55e4644fd760ef33a009dbb3050efd4011f706cfc9c6a01a965cede2c7203ea721bc77aefe7aebfb238b35bd7b1f0f8007ec02ccd1fd741eb20399037177658e0989be09aa260291dbbddc48ad601da96e544589404410d5437b49e0919094a321e3312b147ae5ed1f82460d2b3dbed003fbb4601f606107c81d0f5178b2995709fc72f49e2b3c418864ef405671d61e3448e8 0x95aebcc85390024d265b041c2007f4672469b4bc23f99e6196a080990f5b4c588c02192f3a37b75206693f7d78e3791cbc639e28ba1c78d4e6d9d1a00253022353450d09b22ca38657bc20da83385ae3d07a4a40925f2781d68ca125f0ff473d6f96dba4ab22f3c5b110fa005e5f11eb42ec01ed8afa78150009f3f739dc0b101d608d70bdda8c8aba57ef19fd296fbbb091bd30057824d7bcb21021c4159da2972079166e21c11261bc2d34998c7c49b24fa24533001c4423c35296e06997451b077f21c33915f0d41c889ef26c9fda001fbd944ca857f882f0bf9b032fc36477bfabeacd6bbb7a198091c82d66716cffb1b2 52 0x8820840b6c1bf829f4e9d0399e62b48c57a6a6d44c38f5243864b3a9a24946b6b96f7e91c52af87808055d9e8786127598da525595445a5c8ec7a7820128f58a4d707ebf9105980b144da159fc366ce67028feb1591c56a0ed92de5ce8f1976574c8c40ccc0322e77251d02f95b5e9afe38c4b53ef9af2dd23906985e97c08d1a0d387a857f1460f49bea8006d24799bbc0cb0f9a2076a6bbeee6f15a08a3420986917b7899013f41aac0e5934040036d2511b5cc0b06d145832c4abe850a5c83b0e5dbc5d45d79fd4c7dbd011b22f8f7fc5c6900af3bd39df17fd885bfbafb61d96dd1f39a7468d06e1 9 0x8007006005004003002001000 0x8022002017801800400e01f0028004016001004800401e001006 0xc100c0a100c100c [0, 2, 4, 6, 7, 8, 8, 8, 8]
def HCB2_4 : Blk := mkBlk 5 16 52 52 0xd4aa2007587789de8a56385a44328a8f95536285a08c5362ce5493ab537345896bc33b95657c884a3a9ac32aea68a02c9d72201082e3e0ca5e3876ae0796cea4145fc3154523b6cde286ca9d0bdfebd6ee4d002b00a8e01e308f89109a17072e26e 0xc4b097f020e968dfaf30457eb5b0d77adf4cec08d5ae65ae2bf0716fed6488848b44612f67b96a963c3c10e7fb09b8c8ffc563e072df1d40ba5f393fdf53e4afaf8d89f33fcebd1501beea681b997b4f62537e444a66cad3d5cf9abddcc942aab1f 51 0x18ce835cc6988f14f83bb1aa9655c698ae5e1bf5a6b69f5df42cd2185990f130325ec84ad8fe3b785f5969669ca857ddcbb827ea1c708b1448462461f5715a2731426a10c5c6f68fc1d3f46f1f6025908bd1f7d1f87b7b74fe851fa11d43c45d 10 0x8007004003002001000 0x803e000bc2f002802f001bc2f0008002002801100180110048011003 0xc0a100c100c [0, 2, 4, 6, 6, 6, 6, 6, 6]
def HCB2_5 : Blk := mkBlk 20 17 58 57 0x9103dde403530020d393a74a6e18391cfa0d79245b85c0d49dd925fee17ebedd1480b24a604f703705bbd677dd1fa0542c9e11fcbe3cdf99039978cba600b4055960c2c117aad8589803ff122dd0f2e203e90533fd47a284a43f5ade4aad204fc2d2dd62d8c788993272233cca0050fe49aa7d637869f2bcbef55b609b4752d12f94584b6a57f217d3ae075fb8660575c98c707587d01f002292b6785387ae1823beb52ef8047e012923cedd40617eccec6f7c064aa0a1805036f2a8782e9d94f60ae279f5a510422c2c1d8316cca6134606a0a67eeba1e6b6283c8601228642760aaa774e1dc9bb7fc6e6765774d860126aed9a8ff0c81431db26aaae4201ab1b19dc29ed7df189500de5331f94a517919a9cb80a9aa59d0087060c8c6ae399e01877d85b0bcb1c001fc8efb59951e48842052247c51e1a1a0b27726cfa2c7f9b27de7207b0df802a328a3ff5a85484169e3e5f59f584acdbef91907eaffaadebdf2d6030d70fedbe8ad7c814146e322681f0ec5727b1e965792e24d3e8c7121f379ee2117ead0895c97aaf316f620355716f854b4e9453f6a8f0bde5243f351cc67aa87810307b30d21886053e2bae64e7497f3df609dbe92be169a100ab37c787fa3050928426a5fdba1d66ea45317bbfedbc48414ae31585e649cc49a82205b1d79036b65edecc558384a280de387de134dee12a5f4aa6bcc7a86ef68539c0ca51d9a5feb16538c2814081c053af809c529ce91b6fff88231da9eb552001fb91f30165e4a183aed17a3c84169fff1233d68325a81a88610ac8ee9defb14b3a0a5bcc7a78e96b51b802dfd7612112613aa85a65293174e54a07687772e97c3b7bcff36ce018999fd95a6cdd477a4789e40399326142081b7005f3e0f881f1a1e20399a9a04c638fb7ce5f1859bdb37d2c4002078ef762ed6fda86eab9286cce49a06c0586ee0181a81f9cd636a5b895f8d3dfecf9ceec83ac60ae5032f5e03d2a5e636653384426f274ebad420d7c0715a1b7a9820fc6f258e1ff21566f3c63156007d1f6bed67739a9faaeaf5d7c660380800cdd2a0bb4610890ea50b8aa57ad3bb805fff00205191eebf2ad917f6b003859121c1e5fbaf4735dac7815f7b908c67819f2080c2ffbc02882a0cf2a75cf49dfe58eac1a88bb87d932bbf67a9255fdc6fa7b2a67be8901da8f21a6435f2d80373312e1a94950f954240e1e091822d351671c7bb49cdcd2c82861479f9ac2e0a8280db48f2e13b23618fee485cba256803037463fee6edfe4eb111c8cfd98365c1a9e2e0a41ff22734c6a9b8185dd1d017492c3df81362b4f78bc68059ee939ceff7dfbfb588e937cd7846522a6813847a00b7882703f2c68192f7a20784e89f2bf20639ea3e47becad18e76e5560151d6a48340a382209c926f6f1e60c7be325c11902816878a4169b8b60fbc6e5d8b28ab7d34603fda404160b9694d11fccc085f5d8f1ed4a4a2009bf293a9df8b821ed87c068652a055db09ca4db927fbdf5a8194c42a13d861ee0473037d79e4842d1266212da1609a462dc7ffdb816869a992105da07a72e99a8007e904602bbee0f1066685321747f7790d50ca5b95ea5fbd86333c9f82184371518475dfac5b8bffdcb587e97504185a9a8608889d830a90a9740a7de5e1d3d6dfbc2581802d8ae770d6750e77c0fa29532519daf3087d988ee9317562a229772197bca307f2a1c0c3182b6e166719079fb82282f9d6f7ff2f665f9abcf614c0d62812b6215538d561f8913047f2a5fe8569587ca545562002a3269bab0b07cb64f717a217f5e123c5ace2b80e7d74ecf1555987e0d00d7a9a42e0c7bc2990e14b3ae2087b4e64a1169ea5e216381b88f9e07ee1e2e0d0bbf82422b4be86b4b2087c749c6f26cb735f34903633a7a0387d8c203cf456bd31466b5e3d1651c86f0b108c9a829ab2ae330cf6a3850788e302a3a72cb5eefb33fb25e5fbcdb6fd087080c2575597dccfe4fc8582b85c10683037db97029e61db8fc51e6785708038fc54b31a579d190d3ce2941488ca7f6500094105e1911b231efcf87c307b0cd0313fdf0725d9c31231ba22f431a0041fd60a69055b5728e4a6c75091e58d07250acc3dbb91d5e7daa41e5828b81b3df954979e4352 0x1f977117a62380106aa61b90c50fd7c2a5d367d28c9c4b2b913a9fa64e143567d6d54554fcf2e4c27bc5a7843e4dc6aafb05bf0a838b316437a050ee1f90fe0f501f5a14b87e5007b2202a7c9aaaabf6cf13c0f6fb7a163d6381846c62f5f1343b5e28b6798fbf9398ffee3f142205a79b3cdeb7e0baacfb9490390c8084e352283a8d9724b56694016a48984ea8a5fd75f082f6c800fa4fac421707937f26c4342d1836bfa2b0672b550fe10bc08329e3e70fe1cc96c8017787ed651c6f6948bbf2d420de5a19f2153ffdac77f5def5fc57bc1bb6ae7f86b7534d24f3c295b11e9c20dd200cc476420937afe0a929c8840de7e987d34075f8fc0a62ad0ed14f6e015bb80f38e4e5060598d7515ba97ee06be2359a064a6cb666634f8b5fe2f51cc93a80105ab8dfeafdf847d72b835864422c2f8f85b1acc29df98c326c0f4256fcd68414df5f27820266edd3026d3cf62fa34dbe00a05fd25139322e513d056212f9dcf7bc79805ad5923be9914db3a712f9f7dd8ca44c9800f900d8e51eaa5687f610f1f4549341215c856416a3a419d538e99eaf9433a198531230c7c38782ebac1eec0390041fe58bf1fb4b0f30d8779909e5dbd045608380ef302ebb9108c119172532ba04a04f4a12e2edd7919d0a5992b370e7b102553984df44bf29cf6a66fc0e03d345f21641390df852c71615e4813c95c3aa4bff3b65c9f7b0a9759f95e5ebc5ebab2e4c7a543437ebd81c52670114600404520fc55bd415f860874e240726fbb52b22b3a7937ca6e4f51057c041132b96652067a0b49f44fc9a142fd005b9b1895397c2337654d4e40bda2a3b51b8d715f8ae5e95dae736ff6947a26037d47fffe9222d81a3c0b06672403e829fb4750157e77bf02e01c83f302817eb1bde40c38003fcba1abd900c4dece5efe0e62bdaf8c7cd5c0aa44c8308b103bb9ae84057a9c140c3305f83d2f984acde2feb4cf02afd8647c30cc129ff77d4178f67133bdb260129cc1718d7bf038ce9f89bfef17fd899f431f340bf6b6239d95869200662d6938bbab0f84187163f316842d40e67af0003f19e05676a660e09c305833d629efdaf9fa18ee9a680976f85e885f742adf18f39886a1e6a2b57039278100d2b740eb468e7e6df98c1635ed3fbfb0862699c9a1aa422c8d3dc1b071e706c7a53db900174e0c6b37a43cff77f7132c6a0f042eb9ae403cfa9204bb5e5d7a80108b7f985bf0c263103424e680df736e141138f850ad29c8f1b90b483629d40ae8e9a3f9e2eb9b0c09420b744a8b47fd68fdee6c94d2e12e7ea2b502336904bfe82c6fb9c021608eaeb8daa97f2fbe9f3f229a7ae803c49a76b1a7d413af54f5559e9e042a78591ea5f4ff690a8554da9b82ae1bd7610ec23e6d1c667a755a60125a666fc9de8fea8778c1efe537ff9d7a7d8b3124138507655f5cf62433c975f3d3a2f8d5a9084f086082132b12c1ea9240890db2077dd3200ecd045cef223061926753649ed83b27e6e4bf75ac193cafc293a3d1f23ba26c3be99f01f5a4df4e215e7f733fbad206d0c23a6036dfa9d55f7b9dd29f8727f0421aefb0421f37ef53ad782c592432d0caab44d5bdff7ac8b749d98703addd5ebe4e3f80e134973c5af63eabc674b08a4d1e40b70fdaea0c9176c10c5e77db381d13ebd011270c2a3d74f884417a0a25f8aecb13f7018769bc7c89dd8138abca7aafebbd3fb5982d976c61138adb487b580fce29e9ea7cd3888e1bad7c07c26bccc44979d1fbc1e7fc548ef9c8130ff4a6f2311a4b7af9de8d972c93c1912fd142373c60fa8d40c5e59430c6f144707e4dba2b10f673d906d40af4cf05b5780df4953dd06021430c6f9c0d9eae75735f92346c9077c0be417604cdeedb647cffaf3c02f25019a8a89372c7fce746a9323e8c812bcdf067e4bdf2ecae516b65aaf2d3bc0c0360b08184cbb1644b07c89ac22cd7a9401fc5cd1e98cdfc2f33af2dfa43ca0829f8f4edc96f53a933866822af8e45823353326c66f3124c7f7a649779ada88a7c7f8a3f0831b2505cc0a551a07785e2234ff9c1e21ecf838a405f4fd77c8b949ea97856065f79efb3b816211a419092647ec750c8 54 0x82b7862b27f1760092175898e1d83d6a72bc17c55f03f6497c342f822e633f424871fb4f32137c32b7cf325b8a9aaf611c6b2765e14f785b90fdb876ca0edbabb7bbf8975a59df13b6795ff5004aba43729066ae749058d5f11c26493e86d7a56ae91761c81f50df3e1316ce6fecfb8a184572106f0e4e6947e8afa14969abd4e0529587cbfd0c841561bfc835d9ee3d7a78cf72684195736bd6909dfe83758c9a8181e9af5e369025f0091c7ae5f3481a7aacceb29f1f0266a81cab8188b8d85d6b6609e1cf389a9b902828fab8a03d65648e4f992359f57c2c31ab1723fdda573306a86457ed7ecd26112da09230f7c37ca17cf8351d1b536a08367a2fafa457fa000eaa34ada27fda4e67aa79772a578a0f5a2e0aaeb743cc260776ed7be76835a0c658023a27c282a39be49ff9a9fc7c9cd49f9b285de5a155aa761c3a240ab1b59c7ed8745d8c60b646263539dcb047e3fb598ec424dd9ab3d9317d8a7a2c00d4b58599dde8c7a24533a7d26d2fe476f6e18cee1d68ed1c98719ebc536d6e1bd8284be4a438530e1c96ba76a0bb35e0d19023823d40a07b4b45e27fded2c8a0c83246759d20db9f68e5df9970b37d68998479bd6a716dee9acb2a07f42e18ef6793a9e299b1b418966c94c0a9f1c55e2673ad88ac896868d5fe22620c1db933568386277dab12f408f441b45479a736ed28387d99abb815a1357be367eb2b7fef2ab6f2adae01ff696c139a7789299122b56adf6a212cb238bd7942fbda2888c9fbe6021e3acf47f0f273deff2f5fe6bded564af9829bd4fc797d4dfe7add9c29b97762b8be76bbc320fa5e417632be80eb5279eabcba0715244ece55d8474fe111d16ee0913527055cf07d7a59da5d96e5e853173af2fe8857d47201d15d5ebfd3850345d97f962f1191fdd60b640acdda2917dc183ad6c75b1f2116eca7e08482cc9c3c87feae2120edf1050027a609b5e503c2df3282336aed118063002ea724f2100122c52ccf97f2818e5b925f5ff7107c2adf547de7a2d7fc5e49d3a0a95a6b3877fd6dfa99edf09fe8ba54d5b90a833521e44cf63de89db802e918f80d5d4e4900a41fb89de2e3b8bd7a9f922099c7a20b9539106258f9852c5080de05e2769cbb06c73a7b3429ce5fa281f7d82cc3f51ff8426224cc035be4a47eb3ffa59f7f5b5964af590606bde83a716917b0b225de23e49f7ee2913c3a008c40406787cbcdee30eb718cf397e7c7ad4b92291fcef050bda3a08e35f48b565b95f9f0f00c3430685da0a283e1c460b854ce7b2b517d95a7a1c0fa9a136bf4fcc9d548b6a052e4d8b9a04a5378eedef382d1d301587c1e05bb3249bd76c7cd0a3f6c712460e392ef47539f9444c5821f2ec5c6c8f08fd88fe8440d24d30f6762f005b8ea97bf7d17049577313a030d76315a0f380a03f088af2862fb6547a708e377f5d0eb05f166197c53b2520f77fa185c970691e45755297c82027d6f47cc8594cdf93fb4239fcd97bec04a0388a4616cf0ccf8cf327a21d32928847a078cf1fd131877c277169913b71e8883552750d975678035bf78527f159fd033f587f904e437abcc6248c1f38ff5de73d4b8382a56ea156f4aa5f4eb6832de2686894d1cd3406ce232858731a91c663c99f6e604d8192509a9102e9306c21ed6ff3fe3a3fc77676931ff51520f5dbf9223a857549b18c4e9e2210914e6b15f2480a6a5f898c04616eff6c480ba6bc4a3da2a190b1bf5248034247e7433e57cd4b5c61a21b3536db12735e2c30f24f9e03e68153c5ccc66387399bdda564d53efc1bd31f801358219a9946813b6af23ce6e619bea12c61ec1bc0cc7ba1135e818da3bae0a1f2bb1d833153ebe7e33d50d0c4dcddbbfb66950cba82a264b18dcfc5c3f9362a6acb1a660cff55a1d09b27fff61fe04372402e6cff7005f0b1e3bf22d66a21176cf0f6dee1c90dbd94a1fab1f94bcff30a32cf6552f65036d7ba4eeb9824e3394f7b5e19e85e 9 0x1401301201101000f00e00d00c00b00a009008007006005004003002001000 0x805e00e011800805e01e011806805e016017802805e012017801800402e01780a8004026017808807c03e01f00e805e03601780c807c04e01f012805e046017810 0xa000a0010000c000c0d0a00100c0a00100c0a00 [0, 4, 8, 12, 14, 16, 18, 20, 20]
def HCS2 : Sec := ⟨120, [[0, 1, 7], [0, 7, 7], [0, 7, 25], [1, 4], [1, 7], [0, 1, 1], [1, 1], [1, 10]], [HCB2_0, HCB2_1, HCB2_2, HCB2_3, HCB2_4, HCB2_5]⟩
def HCB3_0 : Blk := mkBlk 6 12 53 51 0x186e8838f2f80453010ea312acbbf7e8a61d8c81a2be7c7a90d567434fbd265c22683612b01b0ece723ffa4b7779aa3bfbee65938231bf84260d3fde78c23c3f9c3d8bec1b57d77687a49c8a270179ece6265912b9871a1c08650e3ab341560e298f756f185222a3dc358ecaa7afa20dd57e5cbf4bed423cd69e18df00f39f84d05483d512f8a6125af5538 0x502cd30af7bd066ad24ae786d9c0c8b661808fa1ed20aedda49aa52eed29e1e490c0bf30b172dcd06e5bb8f3a0cb239eb6c328ccba947e276c6cf284a1bb88af367e092b5758b67ab06a553d0c860d90348f0e57a1c4a86ef75231642f07d5c0c94fdc7ff755d802cb1fd60839940ffe41a926e506d7c8f37ee6711a7b1fe6b4f1abc16336c4 51 0x466d42121f5bb7012a7aefb939b78edd1e58ec246569c58778fb986a086f8f0aa84de786812ed4595cd847d028c8a702be2b78bc658cd58305ce9e661361197d509b4f433726b076450e6014725cf3b337b8fb7bc4689cd3c674eee374a4abe692bd6ebae8cccaca5efc5bd2aa7774e832806d3b6cd795d553e9ddcdb134bfb543cd35c4aa40 9 0x6005004003002001000 0x805e0020178058054012017803807c00a01f001 0x100060400 [0, 3, 5, 6]
def HCB3_1 : Blk := mkBlk 2 13 52 51 0x5c1862ca4fff83136df084aaa052c97e1201b40 0x15b2cd7af4c0e2ac9b575c199072c175ce42ee0 51 0x10adff69646d1185d98d8aa1bbe000d126901f7 10 0x4002001000 0x44110018011000803e001802f000 0x400 [0, 2, 3, 3]
def HCB3_2 : Blk := mkBlk 8 14 54 53 0xb0387bd528474186beefda1fc208b83c9b2bb6602640e61de0d7c075cdfb24ec69757e8e142354a5f70f080a4aa0981d9a0c6d374ce1b031ff34616302011852b42740072c6c92ff51c02545258ea66c8dab3ecc0573c67e30d1dcd3423d58e1e27bcec9b3a3d26b5fd9519a877ef7785c6e65faa02d4c706d56da4378bf70f2651bcf617ec6c25dc5ff4936624a974f1449c4920722eb4658c4fa963aa28b6a395a77cd34d41d84c9cb7ccedb2499ead04516262e3be25480329199027021afbf50905a979f166aa75f2f5137315113d55fbfd6bb64399cc99977827aacb5df61ea65371df7a0469719c1383772f00d8e2123 0x8ccdb2eab2d503df446d07fe002384882baed9012c3171defebc06bd40bf17f60b33b94e61d5feba7a472eb72d2eeaa917f5a529f08cd2e4e21aeb83cd7532d3f8a01c69ea8346310139766b67f349ea11c6b5ae375b37b12128454c6ac841f828299b71902d5a5e8ef485c58b98c0e1340c2ef52a8e799bf9d5ca585fcef631430ffe7a87d3b6744ac5dbc64e5381d66151c05b210848be4ed003e605b7ff981384683a4072cc1a8e0168806222fe7ceff4795796975ff4d668c202ae6f2f9dc4f55d4ed8b482a8909d79ebf8ad06f17e53ca4adb0c3e82068dbca45ce40acac9d99e4b39231e61d3341e2512e40 52 0x895fc3e0ab92c7988b1444259c90062076135129cd27f03146586b389dea7e62a65e786077c21a99b8be4e92796603acb03d7c738928bff0c956d891a5498d0ff982500317fcd9995a687070ea7ea8b471d26f1158dfa7cd84eba3a6d40b48fee0494a96f8ae380785a68d847d83b906a62216e0e67351ec26420a4977358a35d7a96b5347b2d42d095ac1dbb7ffc55da1f9d27e8e97810f46f722ae992fcfe158c8760e3f381a697aa63d1431bf1a6a019cdb7a055a8f7f6b87fa6769b23ecb7c8033a031a66f0877283d9ea7666898e1298b661329997f20d2a11ae86ce03168ba263f387d6d51fed2 9 0x8007006005004003002001000 0x805e006011800805e01e017806807c01601f004805e00e017802 0xa000c00100c0a00 [0, 4, 6, 8]
def HCB3_3 : Blk := mkBlk 2 15 54 53 0x35c7fe7e3f30ba8c49174de3f24a27164a02f48f4 0x1b42218b27bbc9ec55623e034d509ed21cb663f4 50 0x26c7671214339c015ce6af67b7b1e40932b78b 9 0x2001000 0x8004006001000 0x100c [0, 2, 2, 2]
def HCB3_4 : Blk := mkBlk 2 16 53 52 0x5d48b9f49b0a83fde4acffa977e9007b1d778900 0x4f94946f4ade81000334f61367b4060130cc314 49 0x568b6e66ee27f3f38a12c488773b4c2cf8bd3 9 0x2001000 0x8004006001000 0x100c [0, 2, 2, 2]
def HCB3_5 : Blk := mkBlk 7 17 54 52 0x8bb703d9e280c1fad85d15f1aa08124637c5a21a1ff6f2bdb269f47a7c745e0113c1ebc65004dd9407ed837496c331e545ba837a11646f33d02aec1b21f4c3f8bc78dc46985856a56d08285c4c9be487c87bff126725fa0292c453336bcd086e83513603f729a60b905d319066491569935eb22d1db80f76e24ae56b27cadcf21ec86e32db263f694d0e0ff23b9e092ff081a9898afda63090fb67541dccac4380608b796a092c549b9f6b001b0c19b7bbd3c8f336c9631d7a67c4e210 0x8d28b03b2ed58865175cf937505ccc4194cc9787c32bab35a9a282b71c9b853908e7f6c9501f607459b24eade8a8c7011654b6ac704a3f940c0587a8e10da3a0525a41f6f184530a0a6ac28797686ba55eeb0f5efabb47bc295866910f425e99c468c90c871594cd83ccd7f53c0b7b00b18e383af640f43c62949d09a09997cb14c1a682372ef701196fb6b99ede1fb622a18ccc7ec45425f8e63e4ba53cfe9a8864bc79b514f35a1b691577aff404ea35f749ad82c8 52 0x8c4797052824d6e0ca2050b54f69accff2b17c889072b596bef286c9c53cd46557f406e6f9ce57751c3c9e82b3d84cd0832204c4772972e7c92a7770a806ca45c270f983f282d779e2a55a2657726a279c539d7629cc61c47a40097c9d55d9c55b68b050215383d37ddd783872220b62923b502a3c8e0234e7a51937b090b8dd2d5084d8a5648cffc9581fb7bbcdfe9f11c4ad4b65e543b5558877bbaddc1485830afdc1eae74ac4f567c16185879f4ad106f3e298d2 9 0xe00d006005004003002001000 0x805e001d11806742e01600d004803400e00e8028c40006310000800401a01f005807c01201f003805e00a017801 0xa000c00100c0a00 [0, 4, 6, 8]
def HCS3 : Sec := ⟨120, [[1, 1, 7], [1, 7, 25], [1, 1, 1]], [HCB3_0, HCB3_1, HCB3_2, HCB3_3, HCB3_4, HCB3_5]⟩
def HCB4_0 : Blk := mkBlk 10 0 55 54 0xe10ee1faca28f1578c6ff87d672206fc54353f9faa732aca7bca25cef6190c3bd1f6257c2f1585f09633af97bd4c1a746460ef2262f6515d36ccca40e4cb324ee7d68fa62539e3af286638ca402c8be70c968ce3f3154222df215345776edb3b48ee39fec1c75685e58b47c27c6d0d6934a04a65ca41ef8d4e5195237a4079f917b7471f1ee5baeb3e8b5671e934dfe91e63c00fdcad085a0845f168fd7c73e9576e727a7111301445f942d9eb21e3caafcca4b1ba659cc7bbec7d5a069c41ef10d1611ffaacee982f8ee55a0b95409a9f6e145f2088a7f8cecf8d58ce264b68144a923e4a5bee004ce4288ed34b307208620152970e8250ae861ac6bb40e07ff2ca5f9d7a4268631c948bf5850745803e4af07ee99f1c856ab229e09242141a2435cb2e2be6a00032e08936b8d9c30cd1ca1750319e07a95d829a403e6d5f27b5094085d6e5333ffba3345c2875afd5122afff74d04c44433915314ce91a931cdc965ee69166c07a3b63c8b1cc5defcbbfbaa1559513815fdf8 0x2398f0d5d0d62da59aaec0a2cfe2e1c421dde64065cf03365f567b21b822dea3c7e86c6b9be3046792587f5a0b47dc898ce0d28f0269158af453ee9d7e3b7fdb7a379a717565a3e266e805fba6dff712712599da24898cc47b4f58652e3a09bffd6d5a796b07ac6fb55ce05ede7a7e5323d922716e85a47061923bf6584c6dc648cb8075e920522858eb5e65e91085db8cbac52ad945e7d2a2d8aa88abee737b4d5d9e15d1e4eee4f384861e45dd3db1b07c5a198193f3fede198b4f151e89172b83b4d09bf437250cacd1fbaff00eb5145783ee635aff492597bc342510927217f94f4cfd92189bb6aab7b2879f3a1574c1541e50ec08c256497f6983fb0e6ce9f04c493c393a77b6535314d38e2ead370db75bb07610f91544a9c1e945996604c3aef18578e6fae3b7399150b53696885a2707812dc2075dc15262bb07b289f8d4a6141a1e83a19b5f047792e5a191fe41e6e6c15d0b2166ed84a04092b214ccc1f474756c8bac4eef78217331fd90e837f4c 50 0x275c70725386c7abe4af7fe781f3a668a1ef73805dead2a4809fa736595a1b27db46c56b5dbe3f096e3879c681aa63c76b051e5c8e75635297f1f7dd8643b659c1f91352267518923c2208641ac72da597281fca2d34220a104a678342a77fe291a4b9db1fec29c2fd3488732b65d9e3e61058d41be57b8e486bcb1d76614e16282e00d7f8b80628c6cde99932a61e397c3ca441113c9f80cb49a3bc27972379de5e9dfc7e065af72593318eff28099ff712551ea08817baaf6d851202d493dee330813a05deb27760be232d4b51b827301a6662c79754d3bcbfcf53c68324bdc34cb7c8e359457c5efcc68541a256fe9cea3972743150a81ec4e4ab38e1aea3c7c1e87cca13260f5f16bc1d495e1606431670668aaa6bdf6d09a9f53275712d5f2755bac4ff95bfa5672fdd1d0c54814b4fdad27b11641ff1a642b87a7ef8795e32618182abf414e8368248e10104293cfa5316d86d1091 9 0x1801501401301201101000f00b00a009008001000 0x803101200c4018056802013c04804f022013c01804f002011e05805e00e00e205802200e008802801a802017802804f02601f007804f026790008807c01e0010069e40012790001444000201f006 0x600060006040604 [0, 2, 4, 6, 8, 9, 10, 11, 12, 13]
def HCB4_1 : Blk := mkBlk 4 1 53 52 0x22a1d4c977044c5144c3cefb01e91fd9bf121e2f436bd22e78d473341b430802cb0f019e8e809e4a9f23731151be642b110a7ac47a1fa1a4e27124b11320d9e4c81a8 0x7947e40eade20ce3d47da755327000b7fd4a6f0792c50ee5ff643b84ba7edf7d2872004605e8cc63ebb71ce2b2489890ef4c23687eb607ba6d2b07b984aacd3088 50 0xa0cca96e0de42064a023766917c0dd13a4fd69d9a6720452e48cfd7d1e55851fa6a740994537ce7e596ed2ff2114335625545ca253285a94ea8d3c3a0e2ea 9 0x4003002001000 0x805e006017800800400e01f002 0x404 [0, 1, 2, 3, 4, 4, 4, 4, 4, 4]
def HCB4_2 : Blk := mkBlk 16 2 55 54 0x28850ae3ecf8e105519fe43d3d5394139aa1b93c7538a6f617ee1044a6aa808afe1991bb68d9cb35c31e0ae257851c946f4e6f98917d20918ef809f8f6c91721e9a0b4cb82587c1d7609d0c482a8ff1ac6d509e08b3b9d3c7590bf228b549815210c214c22c4353809627729297819533c66f651b0f4f0e8586f3ee1106e7be30d63d66548b6ccf606c89dae5a5394da12b5307e88c24e2a030b743f1b46450d6e46c98bd4926a6695c4f2a91139805e08f65213a418dbc750037829c533662df7fafa885cb94e0f046f401655025d69535547ca66680079b56a66507398b5f751ee6933e657b4df5c717746e89aa4cf056e88bca03d52cda3aea9707fe11187f93dcb5bbe21468a48ef5f004840c367e98d9c88fa981c9445c8e7f49002febca9d2a1a6ffe261839ccd4abf9813e71aa9ff3e2a0999fcdb557725a42b928aea95663c42b8735832e390e797b988c65db99645396da658625a804bf6113744991ed776b3f048fc8099ef1b9b1295f281377f6a26cc4f946d732f3ebf3ecf547bbe8616d57706bb20d64d442a511fd2afedafcaf8adcc77cdc85b7b3ae1e1cf4ac0bad653ed9a0ce0a6465b9144e3067d29bccabf67ed551a78da94684603c8d8911900ff86110cd44c9f74dc140e48a76a317146ad1f71835e8ad379bc40f1fe0e25708c28c7a209ba7bbbe8816bea81cc619199dee0e99edb605fd229d90fa32a2580a3c303a039bd480772f7da4998d48d5a3eeedd8894a0e4c222bbdebf4092b7eff2d9cb768785a09acefd90e2c49687fa926c26f9e8b3e4145bed7a57800dc97387544d041a9184203996cabf24276b962c28b44bf5dca8d216cc7f8bd4285947750526e2f328a591ab93544c4c450ae93e5ddfbccc483b86fe515228b1d5a27e34d35ea3246fc08850de458d0bb3b5a4545eb5546d4a115f0011ded66ec55e1cb45bcb74b353a43a788097b59912f138dd8f2e13854b2ab639e4269dba718ce8244a6be6b210086073402618b0f410f43e9261e5f181ddecf9cacd4db2d87d1de2d3668a42a2f919c1711530800f041cc625e9d55ec6bc1bbc0d42ebe51d987c3f09fe7f8bf0f43ff6a90eee2169e797fc927cc5231e02a38fda89aac85e6af0e30e6559e8a05bfdde6a6b80329f2cbd0246d77ee4705ba30cca497b41211a1d25c62321d441f539ee9b43d08bd02c3e8ac777e886e2bf860bc216cf1c04e89cf6bf75fc25c43df8ff73a090387494048b7dc43d252daefeb11022106711a640f7240e30c257d5c318ef6344db73d4929833421647121e4cc34f626657d197c6f0f69f36 0xceb565dc932ba1f78dccf7d380825e7cb689cb1f174e441f5a28f2afff84f041cb31cb7cdbdf6d8f086a7e5fb7ee6b0abaa0eb54a2c86fd8148315ec81d6c6f0f69aba86c4d5c10ae6f91c73f2aaa7d27864b02069626809ea58e6f5ae3207da4ad781f12723945368d476acdc5852ce94ba82148722f1f75bcb5c47c4c4808b0ef4f38f8a6f1876225ea1600ff1b0e7d681b24685bd4bd650753f1dbe1798beca746f7e957ce6e191e10af856a80e07bd1287b95b5823c5a9052c63f88010ca98c4ee621ff289bb968a689798701ca94e0e48296fe66cb08b20f013a7ad31a4605fc617b2c9df8dcc0d0df515b2c1062350682ec56aea5a46f1d2504d31be9107b6973aec19271c4acc71c8358c788bd283ad04b22ad3d5b82bfa28a09063132399a2f2331154671a8ce7f2e2483630e52b102e62aa056ac69e82ac221e9811a1e3c0a822b3af3bc1aa80f2864b9b93a046be7130c66f7a1bd2ac8cbcb83871b44261d459d1b3730a1aa225c672ed91d9f8d020a8aec003710a7c2d627b3c5992496efcf05ea8859922e61cd7d8dc2ba04cbeddb8d7377d9e9883fd8e9e3db5da3d5901020b73cfc7616ea9efcbbb06862c8a623443f246ad433044f18b6390eae219659f94618c58ae6894c147292483319d03f1717c40478a5f0c1de70ce2cb0676e48d618080ee48c5885a252c99c22e63c883951e24369521d814f00b554888058d0f53ad72530516fd747907d88c5719f4211dbe2a0eaf678b8814655f84691d01f527068562468825839594755d7ba5e1e7ec586ae7fd96f7ea21d57ae28e1949a71407feb5c97f1ac7cff56a42e97ffaf69a081775e905446f64b759312405d7e629a818bd002ca7307d21b5631fc07dcb73ec8652f7474cb02d19bdf3dd525114fbef509e272d92c166f2012e86ee37c857829e468442276281c5be0fcab474fc73f13698e193cf5453d994068dd6b6b9f1fe1a92cdad77724a8c9e904af0743217bad56d18e4083d44496799fae829ff007ffec862aa549c765701637740be5e2486b4d7f3c6db956179384915bf2083243a610588a2202c0b03c38e8a0f6864c49540195b91550f40486458d953e175022c7c8254dea378750bb9f44448a104f386de7784a10734bbfc5221e3798b6a1b8a889fa3d1b1993620aa83725e282488ea645e066d427d145e179abbc8d3884f69587420d6fc642987bc854c75706bdc09be92c016ef28c804406c3daf8020829a37389d1671c2ff01d48c82330ba3c93bd18857f7e78684f31860403060fce8 52 0x8397c0aaa28ab8393b6a100cb27fbf150df63c981ba486d1f5fa7feef899827ee80a25c143f22d7f871b3f6da657c3e0c635205b7f55a454d4d7f7f0c21a441e5081712141aad0a814a916cbbd137ddad3d0631117eda4210976b38330d12ac0b1480e7b1f44cfb484b2589bfac177e996a2cb5c9e81cce43483d5a82b41a20ba3b37edc6999394e97d1bef752c3177d43834b38bb281fe00b33eacc7f93f043fa7407f72ebe506ae97ee8f8a64890f806dc433717c37f089f798bb33826ccbdbfe51582ac1109a98c68304894c1ed8b83eed97d99d8584f521047e3df80f3c1c16cbcb81ef85f1503707a898170859777ea1cc6efef33804af5181fa2681d3cf0ecf80981d694885c86c80bd00c11232c7f32f65d17f3181a98e8edcf228112c52badf6e856c19a304a1b7df807435c3f77e459632e98567ac248837b2417da214bb709e07f8ef21f644997f59004baaf317db52bbd9fc927dd8f3af41bfc7e3dabbd8892e7fc8256a2b5728331c0642026a7c6057a8b4b94881e04beaab797b76ca892397c7f6e1bbb7defa7e9c69c5974b381f43fe99d25c7e78a42ecccfc7ebe5ab4391b07db2f6352810b81964651d34da7ebe951c93f2684324b6305bd081890ff653b629644a10cb354575d37e45cc6559153b3841b70573655fd4cdd9d873202e9e909b8513f00a2bfbc8a5aed347f12c839a29b6538ab89278f63263226dabbd4ce5d187b1b383f4da1887fe6b952a9228726d5fbce3447fed75f75c7a48078215e5f9997f8ee596cccdc817aa7642fb457ef05ebf79ff080cb44c5c44c278a2274443026826b817def9d78b75e113afce97e5220b738caf80afc06d9c9967eb649017530a7e4c923531339816dffd05130582075a6d0fff77c85584dc9c427d16ad6b9f1f08883d34fb133d711d7231702157b437ea4e1b90743f6541b6a4d858511f2d9273857e84c98b5d8770a0d16f1fd47b3543fd68e898dd2915fe08ea7806b18e5919b81be00ccd5f497bc622c459e387862013704e0a85573297cd81178802c8053f21904ac31437694745dbcfa1515874d62e5872b0b906102aaafa097de36028f60e9864e7329ef85a9986b5a2b9cf88647441c1cd63715f61c8c0700843535b8a83aa8b7bbd273fcc58dc35e9f2466c839b718ef7fa97576a19a270858360ebbdf18e1936605560ed4c86d6d507525407549b81d5d723c07105ef398a978af6cf2a646f8b6ff427a0f3b 8 0x3b02e02401701601501401301200d00c00b00a009008006005004003002001000 0x98800f68800e68800d98800c80bc0b808c0a988009688008808c07808c06808c05808c0480740062620f9e9e0e9e620d629e0c80440b804407804406804405804404804403869e0f7a620e7a9e0d86620c80740a688009988008808c07808c06808c05808c0480740180b00080bc0b808c0a80bc03808c0180bc00806807806806806805806804805c0080bc0780bc0480bc0280bc0680bc0580440280440080f80f80f80c80f80980f80e80f80d80f808 0xa000a000a000a00100c00100c00100c00100c00 [0, 3, 6, 9, 12, 14, 16, 18, 20, 21]
def HCB4_3 : Blk := mkBlk 4 3 54 53 0xdf328aa788613550894d4c48a3885f22816378b71cd629f292045ba0204e10fd3b2a0594efe0339fea057433071b0ca2275e97d36cb886f0861f5f07e6160bc1cf5445b 0xb3e5be3c0571750d0b89386eca7aebd04270ce44466b02d924eb591ea3cf99a2c0fe1c272c6ddbd616f0b9ea858647d469b8a042d211f75cbaad6bd268c047ee5315 51 0x230a6c311f91c47cede79eb6ed8824eb8c2d314ec05b7649d91a38cbe6bb08fcc3008c5a51829797d37157d8cb7907bd00f1642a9ed708bdd4ee40a36a9ef0c2 8 0x4003002001000 0x80440080bc0180080280f803 0xc100c10 [0, 1, 2, 3, 4, 4, 4, 4, 4, 4]
def HCB4_4 : Blk := mkBlk 12 5 55 54 0xe3d241a4c0a5e5070400f52bcea7617fa8f29e6948c46469a40e375fa7e5fc5a9298408e801ded839f6bfa6e6c659cbb0089286ddc16c1f978c7017f979447ddf35754f8a854ac7336928d8fda9851b1cc8964c8f75290ce3e3cffb377e4c1d772cf1e9b8b852904a5574269bbda0a065ea72c03a3d2f868c1174d47e0ce5b89922e90441d09d95a7aa08021c8d6da22bde4d049607b8e7ffd6c58fba6b74c09899779d902834b72f4fc41140224ec39b2ad87ddfcd231fc73d415b0ae05bddf9fa43c8e69753bc07e162dbd7bd86f54b0ab7e53a2f33ccb67c517020c2796894aba0e962e6158a9c248044f5521aaf8b0441d1527690ba0dd908459af35412bba1406316684a267725554fcfbf5611408b239f672a0dbe387d3f0810022f52dd87c63f70b765b0fdeb0aad0a0dc1fda2ab3eaba23c03568ee325dc57daff2e8fae9e1016549e7cd5ffdd79892374ce304190dcd54b6cca81714df7f5044afa1a4480274cddf9ee88b94fa044319186e5f84517cdd62c8a119faf29f8161a2784a17687db23dffe4ab6d05d9d95d880b9d6128cfa36fe15d63a9159edf9c4ebfcc1c46402144e79c2a88810b58d2cc981f02a16582b2c04dfbd61cbf98f144034db6de8ade97f6e65580cbda4e68806ce07d42a1d2fa304a06c3be038335b245a579cac7bbc8b5e2ece6494d039df2550a560a103d0408c290e43ee627a23f3b86ef2e3192a6c826316d99d36e941d8079e384e35821df73 0xc0b462e34443118c4e99e61b5ca883360b3744d5acfa6f03ae0a918152239f490af1fd286698fbc7890c2c4051b29a5fdd035cba817881b0bf0dbdf12de02c6b7f819317aa2078c850472060c0dad02700701b982831befa142df276162c48bf81f588456b9f8884312bc1537daadd7ade9a9e12c069f8d35c981a2c741115151f8553a950d12f7e3d005cc427960f81593a53e98800a640bfb04fd7f42d12b0ad34631fd9601044e5fdd0184b3425c81d8c98ecc4f858d8a1490ad41b81add8ee196a4dfd9dd24bfbc1c8c009336a4730e1907b2a11efe27b7701ad28d030dd74bb37d02447fdca4fb2cbdddf8553bbdcf1597cbea79d6a481df877248a5cc1f7bc0414c02552a03d26d0c15fc98234bf345d73ca08146e2ecc4a97d009044fe7cd200da66e9ec27c81c6291d47a261f90ccd5b085f17f823783b6b6e202dd61b66cf0383e7f4cedcb8de229dca90e9f6186c508a66ef5160092f9a1fd9cf7f83c7ab9fcf41e21ae0c002d2d83a3d1b2eae325f6da87407fcc989e3c50222bb51ccf6730e516b07f65f21fa91ea2001be167b4d737ed2f0c486b2ddf6c4c5fae537f8172823bc563ce1093381955a188036967b193b92084b9d96ef2ee88ccf4b76e1205e35d32e69fec47f9a15420420e9f6f217bfcf92788fae2db79dae5edba293cf8f248ce1f64457cbc2059bacc7026a07add2a741326f63a0c4f351bef5677273c010b75b04a2263178ae2 53 0x20c8542e121dcd0206d821ffa247c67941922d28c037385027e7c1f87b03e43cbe0fc3c8efbfe2e57d0807a21adf93ffeb36579ef0a03033be6156bb00151bfaa97677f0cc6c9df643401fb76b90df6217fe299ef46eefbc9db15887c080caa95ac8fed4034dc23935391fd35457b6f566fe0ae07b494ca7f383c67ed685400a3ce290a3ea0039dfb962c2f007ea10c4f6a480044c0f31559c31e86e3caccd60848752e0cc3cfea951bc9ce8781010a6c02e883fedbed227d429f9d85a1447590fb661f1da199b7ca892f7ec1e9bfe0a4effc5151fc2316744ecab0d9c7266cf2b77fe84372b1b99bfa709b4102f5dfcfa5f76a8d65011e65968942b7f2bbeb73ae933f90fc7997f6de01727607460cb004e3527a53f9845fdd22614d23c50ffdbda271e042ae4b635fbcfa8763bcd13057c58785c97e38c12745abaf57bdf8817992b629d0c2cd0d40fd9f8a85d98ec96383bfb3061c2cf4a0ce084072c898fce8f43ad9ee581c11f659656ebd3918243e4e36202611a1700871adf436e63fc67d92d544230453d879349a538cdf4cc646cb88a8fb11fa62272468143f86f695bbc28117ace5dd59e1cbab363cafb028c2abb1058283020df6d40aabb1244f647e34e282c3597a9b60f083672cd83397d1f5b2a8dd513c8438c0c4069e83bf614957018fa14c80fb0c427a7c45a5d9c19c8b2e139a696d99cda97f54014f86a5a260a95b2 8 0xc00b00a009008007006005004003002001000 0x80bc05808c0280bc01808c0080bc0780bc0480bc0680bc0380f80b80f80980f80a80f808 0xa000a0010000c0010000c00 [0, 2, 4, 6, 8, 10, 12, 12, 12, 12]
def HCB4_5 : Blk := mkBlk 2 6 54 53 0x83258da521d205a87973a7c38917e1fa839ab7d8 0x6aca989843f782870029140692d3aed29517fa24 48 0xba1ffd22ed17b8b1f97e4450cc23be1a95eb 9 0x2001000 0x807c00601f000 0x0 [0, 1, 2, 2, 2, 2, 2, 2, 2, 2]
def HCB4_6 : Blk := mkBlk 2 7 53 52 0x57864a082518c8aa9c84f1d858456482a1cc656e 0x569b69a857c3cccccaac3ade08cebf0073006c8 49 0x4fe6421cef01a3c9dabe02c838bd11d849706 9 0x2001000 0x807c00601f000 0x0 [0, 1, 2, 2, 2, 2, 2, 2, 2, 2]
def HCB4_7 : Blk := mkBlk 2 8 55 54 0x10dead8e43911241d0f8a41ee4263f68417aba508 0x3b690b5b41f484722bab5c1b707d08e3c74eb60c0 50 0x2fabaf5e93ea99eae4d02f474308f4814eda0a 8 0x2001000 0x80f80180f800 0xa0a [0, 1, 2, 2, 2, 2, 2, 2, 2, 2]
def HCB4_8 : Blk := mkBlk 2 9 55 53 0x107bec55e5f3e3db9c100584f3879f57639ec8a5c2 0x3d709e4b3641f6816f5107f3fe1ec27ce405fe7e 49 0x5af21b9ab7d3f0975aaf03a83823d31f9a2a1 8 0x2001000 0x80f801800800 0x100c [0, 1, 2, 2, 2, 2, 2, 2, 2, 2]
def HCB4_9 : Blk := mkBlk 3 10 53 52 0x82fd4ede962e9984f2359070e88ae49674e7595a059654f43c3b1a020fdf21bafc3072367aed65f 0xd6b40255acf603c51fc62e9c9a774d6e1c72718b99e3e8bde12495ff94de8bfcddf4ace9e36c1f 49 0x29cc3f18c15990e6375b86cb1a4be37526c21d2dfacf6d71be4edca2d54599824aaa6fa68c 9 0x6005002001000 0x807c00af08802bc220060088008004006008800 0x100c100c [0, 2, 4, 4, 4, 4, 4, 4, 4, 4]
def HCB4_10 : Blk := mkBlk 6 11 56 55 0x6fa087ce3fd96a84a2ca5cfcff3b7b2dba43cf5596863abbe66dfaff7c4cf26603e5fc7ed4555559f866873873ea846e66805d555da5f88b83672110a875be911b4bb05e44d49cdadc868e41e46445bce7cddd318bc8e1f4f5fc6288c376d6cabf4971db43725b75ac7ccd23ef1b258b818ca0460a0e7c7f2acac85dd3129857b29cdaef3484a96559af4223149260a6f60db0 0x479682c1051a0e7c261bf27c2ccd098358f3d452b5e9d72a915d258c19e2f83dd40cb80c55eb121a098f4a33446101a79ff119261f35933e61d3b6fcc97c70a53ce8b25cf0cba55e6e32d29266cf4296154c3baa85ba26adcdb781cbab5ebd24518e36d9a799d321d375294274173f602afe4a9c5a81d6e2900a9448d5e69d6d3fc181f080cdbad25927072755215b804 50 0x23ced3a16564278ab3f1a9abda55443985173e9fa0cdd2622521949447da5f067ff8edb868ae7735843bcc4d72c01694e49767ed725b03e818ce96240f62d17fdd8565706cb3b0e0f1de2de3b491cf809ed853f170864f81b84c9263f0ced4fbd86a6c83d5d111b7a728adf2c5679ed0bab2624ee0465399ae949afa0d6d2a7131c3dd0 8 0x6005004003002001000 0x80440380740280080480080180080580f800 0xa000c0a100a [0, 2, 4, 4, 4, 4, 4, 6, 6, 6]
def HCS4 : Sec := ⟨240, [[1, 5], [1, 8], [0, 3], [0, 6], [0], [0, 0], [1, 11], [0, 9], []], [HCB4_0, HCB4_1, HCB4_2, HCB4_3, HCB4_4, HCB4_5, HCB4_6, HCB4_7, HCB4_8, HCB4_9, HCB4_10]⟩
def HCB5_0 : Blk := mkBlk 9 12 52 52 0xb8739b4c615d86f5bcbed6bbcb42115cc7dd3786fb647bf48ee8800731575b939652c85926ce02a3867795952a25714c1f2003bc8d4f886563e9e8b9c35cdd42d89815c7616579c547b8f15ac67cb77a0e2bff21d91183c2465368bc6b3d8b4511c89bc004f889db671379259caa2e67f0592b469a691ed4bc79840d55a32618768e84af2f88a8b4a8db319d5e1de8960934999099751e95f7babfb4bb76d8a27cf388221aeddaf91f6f80d6a5cdfdc741c6e1665e162d4cb82566360a059779a88d3e002819923ff548107acf6fc66ad562c951c8df2eb210c3a3d0d35e0ca829fa7a7d7d3167f816081e33f28a0134e2e5abd7935676a0ab6853b8367b9b6987e5ca3896a8c7342bcd1549bbb030ab3a1d8bf922e9c606b1052b0c53b3b84fd092369a5 0x74ad698092ca880e56d2a3b10f97657c6979f108665c7e9f563c7eaa9ae728d4f8a33d524c821c76d3f7a7f72429497a71ec51cc75288e459c35686de61ca3eec077cf13afa05bc922c6bb8be5526909e988912947c0ed6fff089e608424c51b14a7a589ecdc0323865d1777626a5593ee46e64dba8a1cefb0b9f165bad8f3f97ae87f50f550d547275b6dabe9d3ec74d8402634c418fd423ff05c836dbb597e762ac7db9c9ae1c1f483d80279317ac8538c83e2a8d4a74710b3fe7866ca4dccd6c4c2c04b83d27a9797e37e78fa60a75ba9b7a8b810c4e815aa8e07058919ca2fb294e6180af1805d38a79d8e3ef3534a6ce4f4b7357f6c803706aa5fb70cb88e8f9c187490e316847508e9f689bfc259b2b14886c3ef483aaced8e6a639358d70401d4e 51 0x45a9926c784646c1760d9e3538eb747179d2551b0959846f4c23bdcf38e6afcd818aca1c85bbf36586cba3286a211ed295d06f3b7964711f3a0985ced5b36a48db1e9ab83f5a1fdb271c7ab9fc200cb6c72e548564ab65fd5ead1f456d0d0c85d83756439bb9bb928e6c5bbe98fb384a5fa3b2efe09b5d6aa8e056218ca6149bd2fe09d5b2246a34f4217cd92ec1ba42b6ff35dc94750017cbc88b1ded0f8e5730c731ea03f6d09a48a152479feb67b3a3f5dc423d929640c176f2c7383f2953357235dba3d9e7beb4e6d6e1409989557e23a73b38db8f6fe4e97a23cac0f526fa881e7f66037b692220ff3b8847b3c2c20e8ede58bd87033a8dcb26c076c53b06e937eafb677251fc287bcb3833ad2ce1bcdd5d159c0f76a66a5a62ec83f5 9 0x9008007006005004003002001000 0x2017800805e012017801805e02201f005807c00e017807807c01a01f002 0x60400060400 [0, 3, 6, 7, 8, 9]
def HCB5_1 : Blk := mkBlk 3 13 53 52 0x61c56db92233486b1b2a724fe077c19103bb61e3bdff849f77982f9b24b69d245eac614d4b6c9a8 0xdee39707352bab81930f87a65f855a6907c808589bd69e52c48c451618f9068a0acacaa1b760cc 49 0x26e22d824ffa1633ee9bd49e0569f18ad57d5505add6b522cd03b12b20d0e5df99edafb386 10 0x6005004003000 0x803e001802f000803e0024411002bc2f001802f000 0x4000400 [0, 2, 4, 4, 4, 4]
def HCB5_2 : Blk := mkBlk 14 14 54 53 0x2639b090cffe9866c9aca48d4f41ea52fb5bcb1906573b5db635d71f72ddba85b87a7de1dec1e02c19bbe7460464f828ad7113f4e1c3612b2cbf9a441089fd07caa562120b26d13c3baf77c53f328f1a429f8cd4233531a08a39acd0f6614610c555dba8cbc878f36dbf1d3721d37c9cd3b72c7f95582ad8c2ae3ae5ea09017b88191a78e50e786406a8cb6488bc7b9db688b4476e01d94c11584c17e17022795885a128c37e68d56a72a3a0f6bceb7e117df7c35c7099541c5aca62161db4d73fef45d4707837867efce24de61c79bff4483928a30daefadf309611a69c1c7e1a507210e56236e4770dfcb28815e0a1fb7ac41f93137bb223397839e705c21d9a04cfb715323539bbc646823daf1fa462749d145e805e0fc143bf91b52434fe341bf688732ada0e29a020d759d5f1d8845ab594d74e1224809279c2cd482d99cfc4f2c76233e01e76242b7f523d02a66d1a2c07dc8b8e59881a8f2a6e661c9e4d48238a31d07d59d6070cf591c72a89cf4a6e67e7d75ec5ee6322589e1a636e2e8a69650a59c95a24e378b585f8970dd08fd60a119a6a39c5b4c12793f1be93e23de606074edcfbe697b81f0f8155345e17933135dee3811ec83b95e81605557a998a9d77771ade73e1406016d6ec4c9aff6641eaace0afa21534df08c36d182396d3400e7edf9cc52f133c657e38df82523cda05b8ce74b44e378f4cda5dff0f611bcce1b3c5ae7f3c405bdda18a1cfc22aebb69086ac8a1334954a0e8314aa305437935d758959d560560735175f6670be3ef3d3397a9934e0afc6f848eeedfea052d4a2efac8c25aff77a8a15ad83c82e00dd2830c9acb753b471f0f8aade85b6442b0e8a65065cbc162549e032ff5ed50718020c208dd2fbdf58e3e2ac0c928ed350bf87f3820622dac8027a87c2d3f00e8f47deb5b7ba95862e98ab98196ffee211c0c00acf8006aca0bfc9085e23a5189d012cce8252ced66d4293372c988750ee7 0xda65848d081b796bfd761d3b8a431f69999daba25f26ecbcc959901c9a477881498112ff89dccb048ab223bc93bf5d94330efa856ef7e9343edc27a764ee8c714e3a3ca2a0d0788409fe7332eca57d4fba1f75f0a6027b2746a1159dd3fa3a993dceda1e4b547988c990f590f83801cf080c4e105917e2ba79fab98fa60df5d83d22d6cace466ce298c2fc7eda2ce29c018bd909803111dca00cc979573074fb41dd81e61d5894e0419f03dd3d7bf8cdcee355c8e18c33bdf610d11a29fa98fc8d83eaf18308e37f176a1095401f333ff9a6a5c50450ff88ef4f780b79ea52220db9cefc7947bb11e8d1d3c6eac00fb47f47c48f8182f3d92623695424a12df1219d9b40a643f9cde901ded08f18cea7fd3dbefc280848dbcf5adaa83e564d81c765c90f59809a04128675eb7605c22423b77d01ddeced1fdc0051af5aa4e94a1a1b081948350abd74a1a0c16754dc1949aa01464634e12710c4d6024a87987cb2122f52e463fdd45570a6445f2ac3ccb00512f86aa20fdac5e7d2ff6fb54411bc0cbc0e8322c1f487bc0caee99347e28a3bbfd86cd69a8f2dea93f74ba76238f29e7f80d3600e5104c61e1b9c8867d6d87721f50ac055568d998842106fd53db06dafe4d61a0864af9ccee8f28226c3d6bd1786b04edff7ae6bbda8210406855b43444806224e3650473adcbeb96eeaf6089d591ca8ddaff5b68e417b6e8c0fac1026ce9bee1ed9c810431f5f4370604ed6ed3969c54b0c1844007f057997bfb7ab5a1f8dddf07275e3931fd49cc77ba48d3f84e0183f12804417227bc0d6229db538226612b4fe8dc89c22db57a086709ed16d4e7d594fe596fe73154eb59ca4d15b861fdf01af7f6832ee1120ebb07b9fb6d80aa2806e4801f67d01855af0ec2b681ba0554a1b4e3f5de0385443feaa4329990ed60ff59b6195d1c36fa90aac4076bc6e6335a43ab05f501e978223df860b8e586f086 52 0x85e5bc66a88a57dd634c584c957b6353e1d19147a8099653f6ee805f56fb472147c0465ea4784782fe53cfafa287c64fd38d1c56829d2186380f080a2ff8b0f42a7867113f5ce2c7da4d800e218779cad329582978322d9a41ad7c8810ee16897fc7c4435b2bb2ae7eed6d8898ef67cac5b063275480a1f093f55037bca8ab3222558317d366804127f211333c7749781f2df0cae357cdde14a8f207821b1019be88a7ba301804d37d7f2ed2c0116c6891ddd16a24027b76e7a9a2b91859e2bca99c3681fc88ee38b677837d0ad8891979df905fe5ca180faf5ca66fcb82220323bfd1477e191aeb0a257dd7a3286a9ce79764e28b47bf841ff485339948afcd293d258380b577e3a4b1f7a42491f0f28086c4b7012001e86b75367a9da481718ad89fcf675511cfb1d70d7e1df90fc6b7083a090d763aa47a4d9e43276a381f9b50b8c65f85057f1bb621a8013c2d7b58c481000e4784ad96e7958e3c3474714d3c62c2a117369f1ea34f8186e5603901d87827b4a801dc6780703160c0e5d74084651aa2dc8f95d590597de7a29d3a76d03882e4055d391fd791c8a1c9303f783ebf27c19797cb088b4c035d8283e8caf64c17a29ecf00b1de7f9d163e40c688fe093f9f49eb7b75af2bdf5aa7f75d3c557c538224987e0c50e7ddadf42b7e2c775fbc7b01e407934a0d36e33582a8a3510d1079413eee8081c882406a9bd426a85c5775e0e9e473ec61a4a2ac27885816583fc780e7a9885aaff73358ff6d74abb8d398476d7d49ac1c9257489197130374460986b358caa900827efffd7c1cf34749f06003a2bfa734871bf6cce873d6f8a4902e80afc5833c3c27f1c9dff675df770bb467bb8b9a82623a0a4baa80efc6866cc957d2a5922c015c7bb57dca894e6be2fc355f02de85b593e8fc8f7663dda6851c0eab79f02126c1b7f82e39ca9267e2173ea0fe159 9 0xe00d00c00b00a009008007006005004003002001000 0x805e006011800805e022011805805e01e011802807c03601f00a805e026017804807c03201f00b805e01a017803 0xa000a000a00100c0a00100c0a00 [0, 4, 8, 10, 12, 14]
def HCB5_3 : Blk := mkBlk 3 15 54 53 0x5ce4db71cf5e92da82ff7ded8d47ab8e42073c1b903dde60a3f4a07da57fc29aa67087f498df98efc 0x288e099f16f8609c57eb8286aa486b9a916753265d4faf106e9112072048e7bd9f1b0ae47533dbcc 49 0x301a0c97686a4afab567814d3cbf223fc7ed76b925eef09ae1cef93d4152cff1c207cb2d89 10 0x6005002001000 0x8002002442f002442f001802f000803e001802f000 0x100c100c [0, 2, 4, 4, 4, 4]
def HCB5_4 : Blk := mkBlk 4 16 51 50 0x35ccc52f65a9b4c9563d1df2b01ec2c638251b0ca7a9f052175a07bd6e31984e3a0d2a82b7a481ec26d5fee0211b011e71c6ad3e90b7dbc213678e6b94915c12 0x78e8f098b66626340ac5d7ff0f6fe3dccd5022ed93677ad503c294dece11a62ab2bda00673ef6fe8d43ea4426055d31e3d3221f323b3e4fa0f6a09e5cb887 50 0xa9f35edcd3135d9a32982f69e9ea877b73591f49157ca81999aefcb49bf0cd290f1042dbda6ca4acc870de7ed8b963efd092a381d6f70bbb6f6b7b65a5c60 9 0x4003002001000 0x800400e001000807c00a01f001 0x100c100c [0, 2, 4, 4, 4, 4]
def HCB5_5 : Blk := mkBlk 12 17 53 52 0x7afa3c50d0a341aea592dd3d9480e7dcc8e8603a5a83acd84a2acf9ea67297efe174c477a324b5e75750dd07cd2e3b45514c00c55d956dd0efdcd4750dedf035f88695711a01e39533d13e0aa1e9a6c776a523968f697ba043bc3a4966a78644fe6c2bb4fed6e66d6146ddcf62729662107fcea59d2e5e9d2934661b1e4449edd28f07142bbf85c5e9225777c6a64b8fd245c3e32dc4cd0a2b43e4f6004a60d3a7508bf24c2ebf9babd626eed5cd89165712a4469fc635234494d359718e3ebec5155bad4057c5986100da63ca455d934183f362523994adf4e4a300f3bd7bb3da4b4dc41f8ab5f4c679396fa9a19d2d5138eaa67893f7b2fef10869a22b3fa6c279377777fc4af619c5cccc666fff8ffbc7e54ec74a6cfec4bc79740436466796b54f9e0200b19520d4feb0c8fbeb2f85d98d87dd48dfbd4415f72ade6df85d3c1a536dd16598eaaef9f7bea967ce590003d83a3acd69382761e44db30df915a8a0990d2507d29cd01ebc9e39a14c0eba3f29ad3e2afc3553f0d64aff3983308ad4f1abc46e53ab5c203241a31d4e7526156d0104c2aa09292f07c7d1ec31ce8c2f295129bbf6623479040fbf11d13039eb9dbad87f09b06677f3c3f57cf67bded87381a509ec2fc11949fa5e928789e8aa24637dfa2d6de46edd2961e45fff92d7bb0d317d5d5588dc8f6f889ba182dcade4b30996ce1beeee8b1661579ee6e768ef248 0xda03eb550af0ce75949c900ad68001517742a53b0112215944b2bd3fb442388014e68fe78ebd688b6bb62771c4c8ae273c1dab259bc7cb01e24c459f972452830e6aca8acecbe637fdf5bbf8b4a6da5835044170849808f0507b5b93ad8c2588b09949dc64b01a5e5237efa04aa067f23d539a628067c4020f346cc75c41ab2799ba5271a8578b23e47b5aff3111a0a4123a9109c6ca940f13d25024c55d5aeec8ec48aec930091bab3503a54d8fede7603b8114a042a8ff7cf77856d97dd5b5789162a184175a228dc7362f652bd3cd6c841f9ada58ce0bf4323174f4b036c5b8f5aa2683e2761c57de8a4180169b3eab2fcf4c991c926995e9eee4fb48d5badbf03ca28b68f5c81356a81ae31940270ca74ea5649eac87801a234064808afd70f6b567a8d9526240c3048eb270022e74d827719697418e81f88006a114667475db20787c62433a28437b88ebc0da71ce006aa5eb17e57806ab3be8d865e88340912cb723484e28e823b74ea0a1578296ddb8dafac04f3850767ae841b54d882b900292c584820692945d2f87a724ac0471b8849585d4acadfb453a3058d4026586a72ad2c7f7ae9aa9bf882f80b35b6f1d4428ad0037d77523bd3725c3a77b077046e3b11f68800b86963e85c7a611942272a4ab94956fe32a0aaf8cb889c5c879fbcb9de99f08f64f1589c5a084da76d994cde7cc1495d2eb23 51 0x21a7fb41ceb84c4504edb432ac7d2e2c1429617083c3865860ddf33066196507c1ddda3391b4686eb618386fe113ac37b6e814e100963820b1b413a17a6039e67a1152ef9b7e6f0315683c965e2c3e9c265357c281c49193b248157ac9982bf90c85f2f151dda13fbdf3bebb0c28faef1d2d3284540be6ebb9101a2c1903255de49542a7703f3dc4fdcdd445d8608fd703e40f08c3f3dbf197e492c6b5d603b4475efbc64ecb87435dd63ce44f4d4b8803c16a0cc51fcbc587bfde88cdf56fd847bdc08df0caf2a30a484e4b9f984d27f61fcc9b8b01323c1b7e435e396e014f17a545e89cedfe6d78a9d7f943dd73cc9516b82e9d9e776af2f9f6529913705f472bc3fa875c1272e3c9e990957e53e81924af02b64ccce41a1eb3cde336ec5169ed6ecf5ff6231e7ce44da70429fe7b19315efef00f7e28535220a81c2d3fae4b079afd1ad3c883412bf55e21cb4a51a88f40905c34236cc868e0972d16c0ed635f57818b65363870c3ed1d86e9ada0dea67f6c64829e000ef51548dbc855c334735e21993c9f87d7e23368221667a3403f686927dd07eddd085fb4d1bc541e18eb83660782a791b9f7d951c7277ed289abbc36b198e8fcb322d79474b62ad7c575cb54848d59908e0395ecb3fcb6bc67dd9467c1b091eb8b7f268931807881afe4c0cb0dc6c2582d617af07b6a1022bc4 10 0x1e01d016015014013008007006005004003002001000 0x80278007a1e80b862180a7a21809861e8088021807801e8047a200008027806802180380278056e2180b921e80a6e1e8099221808802600786200067a20005801a004802180386200027a20001803e00b803e00880278078027802803e00a803e00980278048027801 0xa000a000a00100c0a00100c0a00 [0, 4, 8, 10, 12, 14]
def HCS5 : Sec := ⟨120, [[0, 4], [0, 7], [0, 1], [0, 10], [1]], [HCB5_0, HCB5_1, HCB5_2, HCB5_3, HCB5_4, HCB5_5]⟩
def HCB6_0 : Blk := mkBlk 6 12 55 53 0x3454015421889089eb8d93f5d73100d4ab77a73315ba725dadaa24e3b148d175475ff7d8404ca7122593d8396ebc3e8da1eef960ff30c9bb13e9369ec3839209ae6be18005098e0a2a90433a54f22b0cbd3de40f43f9925b8099e3bd4250010aad0fa944e2675acf13e5e28e04ac2a3f062e5fe21f7486e986efe3ab07588c14c1d5924458d2b95cd92d333a890d29518 0x15747d8ed2b8946eef2e04ec5123f7b3b489c67367debe16b1bb01232bce733acba84da0a66495d0256992ce9f1ca9cc0281b3c94e92330630d86e436020b1a46b8593ba6b15a85ec1d70e92f1b068c0f895a9dd60ef04ac0f25b447a1d4ef5be548365be78db185994c99bf953669bc4594ee628ef4663bd1e6451495b3185217db4847c477d9f9ce83900 49 0x1835979ac63e1b0d4fc71573db83c15056d49619153dc7709d0e537f3acd4da410938b0950e78026aed5592704deda90178f75409b3a06e9c56d505ac94394b5017ddbc6e6afdd9def009e8f3e10c998bee5ee3a5c0fb7ba3007feac2aa3a35ffdd3b2a0f59344598a41091e2410cdcb86d1975fd5ca5a7b7bbf756787c0a84b62 9 0x6005004003002001000 0x804f00e017800804f01601f002804f01201f001 0x6000600 [0, 2, 4, 5, 6]
def HCB6_1 : Blk := mkBlk 2 13 56 55 0x7d638cfc572ae47160cafd8318f434a0236ac55788 0x105df98545d74723448d5c30bbf3e1bfe2d6603494 49 0x6d69641edd7d1f083f6fb4801432fe3b737d8 9 0x2001000 0x807c00601f000 0x0 [0, 1, 2, 2, 2]
def HCB6_2 : Blk := mkBlk 9 14 56 55 0x88de2f8ebb8df07f5d0224c8e6948dd9787f991e006b4aad61e85be081ecbc4733b8be83681f7899f45262d7ffd3932dc06e000fdfe4bba078b5341f9c7db47e67ac46c714269304ae6a1df670760cd357c59f4084ecf9e0fa55327b8bb98b16bf7f9c70b9126fd4909085e594b2bf5088e291feb6e722c26379f5cd12b07912466b86ee288fb36adc3c78f8785457bb2529a08533682bea6bb0a4e5c8ccca806080edc4f5a0ec126f14740ee4cd407738963e44568e7de2386553771e7e7e532565975067d6317c2e603089d5a119223d768af1ab485cf07872d0092744dd6f881ac57ea4c1697e4fb673e7211f814492070531300782ca0512fd08787b0b7d09de1a8e78154c908f6e977f9ec714ef4a8c71f371ed58407e29f1b44f07ae7d058b20b50ba88dee5ed411e58e7df4df69fecf3485c4201511db80 0x3c48ed9ba6332280ddee5958eb80e79778cba854424b2ba831b52e83f2ab348b517ce7d2591b172a3f533a3f7d9e31cc23ed86b0f181a0431514711c80b281f1d526f5a0f8de6bce1d55750224a3fa4773eb03dfb957d712e6684070ceaa75d4ccc3176bcaa6c41c402a3adf90d03bcdc7c823f285454d83709ac8010c79edbb114ac1c9851a0eba32f436dfcef20e2ae7b37717a6a15e0bd3a9febaf5501fbcbead64175047fd7d207a727087e10295e016b9044ab2fbdc251202fa571d61cd84ab39b36dbae10768cdf4f7eb580ee4072b4b5af0a2f777551611bdbc39663d871aaf81580f1bea5fc8fc74a680ddc6a3b01c6f5438e28434acf0a5552e272e71329c579a0d5368263fefde5d8f9a568b43ef412a829126ef0583fb145383886ce952eb559ccf82098495b3d6c7d3ec96d9e74f870 50 0x2378e17177eb59e531fef1a73a220d1e557eb787ac6e7a72311f697e5471b0a9154e9caa164217526c645eff6a4c0cd5100c5c380039b76e19f4e229d2dc2e09b258f41c5789e898f7b91de579dd7ee615c8004f4d97c9c9b9032abb12cc776e80c0e7be9b4aa89649fc99fdb2e1e2ecf64ac6d8ccc0b89afa7ee30d4e5ca415549e1298c3b083a92d51a24504554b4276b0b440113a6975ffbe5ee4c791ff1e7c653e7dc24ca2258b690b24332d8bdeceebd4ab718645ce4e72d75ee25f5126f3af7af00e71bd8360eb8ce995cca7dfcc327b2775940af462d1459c0e160154e9620b106a850b67ac73cece8441c06c26859de8af5cddb6a5f7271508187dba5b7b164f6a0e37068aabdbb1a197559f749375bb120bca4173e 8 0x12011008007006005004003002001000 0x80bc048ca408745c0774a4068c5c05808c0480680368800298800180980080f80380980080f80880f80580f80280f80780f80680f801 0xa000a00100c00100c00 [0, 3, 6, 8, 10]
def HCB6_3 : Blk := mkBlk 2 15 53 52 0x3b1329f6aa492366027844b9068df1b82ed40550 0x9021ff508ec683289de6aaa84491db2c588f0fe 49 0x6bd554a38401f42f747f188a7930240711310 8 0x2001000 0x80080080f801 0xc10 [0, 1, 2, 2, 2]
def HCB6_4 : Blk := mkBlk 6 17 54 53 0x1e3b194950cac89516261e944ef5d134addfe794689f75307c9afca249da72c24d844a0544d293e2ca077cef622c3169838618ef17695cdd5f97af86bcacd2a351f47ce9c47edce79d6c332f6184133a6800517dbc7da9e4680d9aef8b9581aa39f1a316bfc73b02509916ec254589820ee217942b193abeb12299dc4e9f687ec84b317f120557ddbfb1c49441b0 0x11782956873e1c6ea1d5a6bcdc7c65f184af4c725d7789eaa1d978ed3e2c2e424acb153da1a17f15c1aaaf40ca4659a9af688f7b587111127348c8fc5903f73e5ed5bc627a846f1bc171c93fa90f13f1e1768bcc2697394f68dfdee5ef496db01d73874a469fae40bb20cdd43ab257e4027322d0e42d933b1dadac0a86121ee0a453d7918b25f56b23b56f8 50 0x2870eeab45f6c89eab1287c62ed8a501aef14c5dbf14a933829b6fa2afe2cc28c5fe6961fa9a9a88942c41337c83b7713aae91a0699d597ec90f16b74311bdd0eb1033aa17aaf8916333cd5e9440b39be22789dd7b70c47df0becb0f1f92b0b6742b72b4669db78891d0bbd2c070ae232b2195f3f78c067c9cf0e7bbadb836bc63c24c4 8 0x6005004003002001000 0x80f80380980080f80580f80280f80480f801 0xa0010000c00 [0, 2, 4, 6, 6]
def HCS6 : Sec := ⟨120, [[1, 4], [1, 7], [1, 1], [1, 10]], [HCB6_0, HCB6_1, HCB6_2, HCB6_3, HCB6_4]⟩
def HCParts : List (List (ℤ × ℤ) × List Sec) := [([(1, 0)], [HCS0, HCS1, HCS2, HCS3]), ([(-101, 0), (20, 0)], [HCS4, HCS5, HCS6])]
def HC : Cert := ⟨HCTab, HCChs, HCParts, tcHigh 4458563631096791040000, tgH (-(10 * 4458563631096791040000))⟩
end

set_option maxRecDepth 100000 in
theorem HC_1 : HC.chk1 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem HC_T : HC.chkT = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem HC_2 : HC.chk2 0 = true := by decide +kernel

theorem HC_parts : ∀ p ∈ HC.parts, p.1 = [(1, 0)] ∨ p.1 = [(-101, 0), (20, 0)] := by
  intro p hp
  change p ∈ HCParts at hp
  simp only [HCParts, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr rfl

open OMA.S_heisenberg_icosahedron_single_metamagnetic_transition in
/-- KEY: every unit configuration with magnetisation at least 5.05 has zero field energy at least the envelope of the decagon family. -/
theorem KEY : ∀ s : Fin 12 → EuclideanSpace ℝ (Fin 3), (∀ v, ‖s v‖ = 1) → 5.05 ≤ (∑ v, inner ℝ (s v) ez) →
    -5 * Real.sqrt 5 + ((∑ v, inner ℝ (s v) ez) - 2) + (4 + Real.sqrt 5) * ((∑ v, inner ℝ (s v) ez) - 2) ^ 2 / 20 ≤ energy 0 s :=
  fun s hs hM => key_of_cert HC HC_1 HC_T HC_2 4458563631096791040000 (by decide) rfl rfl HC_parts s hs hM

end IcoSOS


/-!
High branch: from the key inequality to the uniqueness of the magnetisation.

KEY says: every unit configuration with magnetisation M at least 5.05 has zero field energy at least
  e(M) = -5 sqrt5 + (M-2) + (4+sqrt5) (M-2)^2 / 20.
For 0 < h < 5+sqrt5 put t = (h-1)/(4+sqrt5), a number strictly between -1 and 1. The decagon state with
parameter t has two opposite spins along the field; the ten others have height t along the field and
azimuths in steps of 108 degrees. Its magnetisation is mu = 2+10t and its zero field energy is e(mu).
Since (e(M) - h M) - (e(mu) - h mu) = (4+sqrt5) (M-mu)^2 / 20, a ground state at field h with M > 5.05 has M = mu.
So all such ground states have the same magnetisation.

The planar parts of the ten spins are the vertex positions with the golden ratio replaced by its conjugate: they are
eigenvectors of the adjacency matrix for the eigenvalue -sqrt5, which gives the term -5 sqrt5 (1-t^2) of the energy.

The inequality KEY (for M at least 5) and this consequence of it were first published, with a different certificate
and not in Lean, in the repository RyGuy108/conjecture-lab, December 2026.
-/

namespace HighBranchAssembly
open OMA.S_heisenberg_icosahedron_single_metamagnetic_transition

/-- Adjacency table of the icosahedron in the vertex order of the statement: row `i` is a bit mask. -/
def adj (i j : Fin 12) : Bool :=
  Nat.testBit ((![1364, 2648, 1441, 2722, 835, 908, 3091, 3116, 565, 314, 2245, 1226] : Fin 12 → ℕ) i) j.val

theorem edge_adj : ∀ i j : Fin 12, IsEdge i j ↔ adj i j = true := by
  intro i j
  rw [IcoGraph.edge_iff]
  revert i j
  decide

theorem sum12 (f : Fin 12 → ℝ) : ∑ i, f i =
    f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 + f 11 := by
  simp only [Fin.sum_univ_castSucc, Fin.sum_univ_zero, zero_add]
  rfl

/-- The energy with the thirty edges written out. -/
theorem energy_edges (h : ℝ) (s : Fin 12 → EuclideanSpace ℝ (Fin 3)) :
    energy h s =
      (inner ℝ (s 0) (s 2) + inner ℝ (s 0) (s 4) + inner ℝ (s 0) (s 6) + inner ℝ (s 0) (s 8)
      + inner ℝ (s 0) (s 10) + inner ℝ (s 1) (s 3) + inner ℝ (s 1) (s 4) + inner ℝ (s 1) (s 6)
      + inner ℝ (s 1) (s 9) + inner ℝ (s 1) (s 11) + inner ℝ (s 2) (s 5) + inner ℝ (s 2) (s 7)
      + inner ℝ (s 2) (s 8) + inner ℝ (s 2) (s 10) + inner ℝ (s 3) (s 5) + inner ℝ (s 3) (s 7)
      + inner ℝ (s 3) (s 9) + inner ℝ (s 3) (s 11) + inner ℝ (s 4) (s 6) + inner ℝ (s 4) (s 8)
      + inner ℝ (s 4) (s 9) + inner ℝ (s 5) (s 7) + inner ℝ (s 5) (s 8) + inner ℝ (s 5) (s 9)
      + inner ℝ (s 6) (s 10) + inner ℝ (s 6) (s 11) + inner ℝ (s 7) (s 10) + inner ℝ (s 7) (s 11)
      + inner ℝ (s 8) (s 9) + inner ℝ (s 10) (s 11)) - h * ∑ v, inner ℝ (s v) ez := by
  classical
  have hE : (∑ i, ∑ j, if i < j ∧ IsEdge i j then (inner ℝ (s i) (s j) : ℝ) else 0) =
      ∑ i, ∑ j, if i < j ∧ adj i j = true then (inner ℝ (s i) (s j) : ℝ) else 0 :=
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      if_congr (and_congr_right fun _ => edge_adj i j) rfl rfl
  unfold energy
  rw [hE]
  simp only [sum12]
  simp (disch := decide) only [if_pos, if_neg]
  ring

/-- The field enters the energy only through the magnetisation. -/
theorem energy_field (h : ℝ) (s : Fin 12 → EuclideanSpace ℝ (Fin 3)) :
    energy h s = energy 0 s - h * ∑ v, inner ℝ (s v) ez := by
  rw [energy_edges h, energy_edges 0]
  ring

/-- The spin with coordinates `(r x, r y, z)`. -/
noncomputable def spin (r x y z : ℝ) : EuclideanSpace ℝ (Fin 3) := !₂[r * x, r * y, z]

theorem inner_spin (r x y z x' y' z' : ℝ) :
    inner ℝ (spin r x y z) (spin r x' y' z') = r ^ 2 * (x * x' + y * y') + z * z' := by
  rw [IcoGraph.inner_coord, Fin.sum_univ_three]
  change r * x * (r * x') + r * y * (r * y') + z * z' = _
  ring

theorem inner_spin_ez (r x y z : ℝ) : inner ℝ (spin r x y z) ez = z := by
  have e0 : ez 0 = 0 := by simp [ez]
  have e1 : ez 1 = 0 := by simp [ez]
  have e2 : ez 2 = 1 := by simp [ez]
  rw [IcoGraph.inner_coord, Fin.sum_univ_three, e0, e1, e2]
  change r * x * 0 + r * y * 0 + z * 1 = z
  ring

theorem norm_spin (r x y z : ℝ) (h : r ^ 2 * (x * x + y * y) + z * z = 1) : ‖spin r x y z‖ = 1 := by
  have h1 : ‖spin r x y z‖ ^ 2 = 1 := by rw [← real_inner_self_eq_norm_sq, inner_spin, h]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp h1

/-- First planar component of the decagon state; `w` is `sqrt5` and `a` the sine of 72 degrees. -/
noncomputable def px (a w : ℝ) : Fin 12 → ℝ :=
  ![a, a, -a, -a, -((w - 1) / 2 * a), (w - 1) / 2 * a, -((w - 1) / 2 * a), (w - 1) / 2 * a, 0, 0, 0, 0]

/-- Second planar component of the decagon state. -/
noncomputable def py (w : ℝ) : Fin 12 → ℝ :=
  ![(w - 1) / 4, -((w - 1) / 4), (w - 1) / 4, -((w - 1) / 4),
    -((w + 1) / 4), -((w + 1) / 4), (w + 1) / 4, (w + 1) / 4, 0, 1, -1, 0]

/-- Height of the decagon state; the opposite spins `8` and `11` point along the field. -/
noncomputable def pz (t : ℝ) : Fin 12 → ℝ := ![t, t, t, t, t, t, t, t, 1, t, t, 1]

/-- The decagon state. -/
noncomputable def dec (r a w t : ℝ) (v : Fin 12) : EuclideanSpace ℝ (Fin 3) :=
  spin r (px a w v) (py w v) (pz t v)

theorem dec_unit (r a w t : ℝ) (hw : w ^ 2 = 5) (ha : a ^ 2 = (5 + w) / 8) (hr : r ^ 2 = 1 - t ^ 2) :
    ∀ v, ‖dec r a w t v‖ = 1 := by
  intro v
  apply norm_spin
  fin_cases v
  · change r ^ 2 * (a * a + (w - 1) / 4 * ((w - 1) / 4)) + t * t = 1
    linear_combination r ^ 2 * ha + r ^ 2 / 16 * hw + hr
  · change r ^ 2 * (a * a + -((w - 1) / 4) * -((w - 1) / 4)) + t * t = 1
    linear_combination r ^ 2 * ha + r ^ 2 / 16 * hw + hr
  · change r ^ 2 * (-a * -a + (w - 1) / 4 * ((w - 1) / 4)) + t * t = 1
    linear_combination r ^ 2 * ha + r ^ 2 / 16 * hw + hr
  · change r ^ 2 * (-a * -a + -((w - 1) / 4) * -((w - 1) / 4)) + t * t = 1
    linear_combination r ^ 2 * ha + r ^ 2 / 16 * hw + hr
  · change r ^ 2 * (-((w - 1) / 2 * a) * -((w - 1) / 2 * a) + -((w + 1) / 4) * -((w + 1) / 4)) + t * t = 1
    linear_combination r ^ 2 * (w - 1) ^ 2 / 4 * ha + r ^ 2 * (w + 5) / 32 * hw + hr
  · change r ^ 2 * ((w - 1) / 2 * a * ((w - 1) / 2 * a) + -((w + 1) / 4) * -((w + 1) / 4)) + t * t = 1
    linear_combination r ^ 2 * (w - 1) ^ 2 / 4 * ha + r ^ 2 * (w + 5) / 32 * hw + hr
  · change r ^ 2 * (-((w - 1) / 2 * a) * -((w - 1) / 2 * a) + (w + 1) / 4 * ((w + 1) / 4)) + t * t = 1
    linear_combination r ^ 2 * (w - 1) ^ 2 / 4 * ha + r ^ 2 * (w + 5) / 32 * hw + hr
  · change r ^ 2 * ((w - 1) / 2 * a * ((w - 1) / 2 * a) + (w + 1) / 4 * ((w + 1) / 4)) + t * t = 1
    linear_combination r ^ 2 * (w - 1) ^ 2 / 4 * ha + r ^ 2 * (w + 5) / 32 * hw + hr
  · change r ^ 2 * (0 * 0 + 0 * 0) + 1 * 1 = (1 : ℝ)
    ring
  · change r ^ 2 * (0 * 0 + 1 * 1) + t * t = 1
    linear_combination hr
  · change r ^ 2 * (0 * 0 + -1 * -1) + t * t = 1
    linear_combination hr
  · change r ^ 2 * (0 * 0 + 0 * 0) + 1 * 1 = (1 : ℝ)
    ring

theorem dec_mag (r a w t : ℝ) : ∑ v, inner ℝ (dec r a w t v) ez = 2 + 10 * t := by
  simp only [sum12, dec, inner_spin_ez]
  change t + t + t + t + t + t + t + t + 1 + t + t + 1 = 2 + 10 * t
  ring

theorem dec_energy (r a w t : ℝ) (hw : w ^ 2 = 5) (ha : a ^ 2 = (5 + w) / 8) (hr : r ^ 2 = 1 - t ^ 2) :
    energy 0 (dec r a w t) = 10 * t + 20 * t ^ 2 - 5 * w * (1 - t ^ 2) := by
  simp only [energy_edges, dec, inner_spin, px, py, pz, Matrix.cons_val]
  linear_combination r ^ 2 * (w ^ 2 - 10 * w + 5) / 2 * ha + r ^ 2 * (w - 5) / 16 * hw - 5 * w * hr

/-- For every field strictly between 0 and the saturation field: a unit configuration of some magnetisation `mu`
whose zero field energy lies on the envelope `e`, where `h` is the slope of `e` at `mu`. -/
theorem trial (h : ℝ) (h0 : 0 < h) (h1 : h < 5 + Real.sqrt 5) :
    ∃ (mu : ℝ) (u : Fin 12 → EuclideanSpace ℝ (Fin 3)), (∀ v, ‖u v‖ = 1) ∧
      ∑ v, inner ℝ (u v) ez = mu ∧
      energy 0 u = -5 * Real.sqrt 5 + (mu - 2) + (4 + Real.sqrt 5) * (mu - 2) ^ 2 / 20 ∧
      h = 1 + (4 + Real.sqrt 5) * (mu - 2) / 10 := by
  have hw : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hw0 : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
  have hd : 0 < 4 + Real.sqrt 5 := by linarith
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t * (4 + Real.sqrt 5) = h - 1 :=
    ⟨(h - 1) / (4 + Real.sqrt 5), div_mul_cancel₀ _ hd.ne'⟩
  have t1 : t < 1 := lt_of_mul_lt_mul_right (by linarith) hd.le
  have t0 : -1 < t := lt_of_mul_lt_mul_right (by linarith) hd.le
  have hr : Real.sqrt (1 - t ^ 2) ^ 2 = 1 - t ^ 2 :=
    Real.sq_sqrt (by linarith [mul_pos (sub_pos.mpr t1) (sub_pos.mpr t0)])
  have ha : Real.sqrt ((5 + Real.sqrt 5) / 8) ^ 2 = (5 + Real.sqrt 5) / 8 := Real.sq_sqrt (by linarith)
  refine ⟨2 + 10 * t, dec (Real.sqrt (1 - t ^ 2)) (Real.sqrt ((5 + Real.sqrt 5) / 8)) (Real.sqrt 5) t,
    dec_unit _ _ _ _ hw ha hr, dec_mag _ _ _ _, ?_, ?_⟩
  · rw [dec_energy _ _ _ _ hw ha hr]
    ring
  · linear_combination -ht

/-- The completed square: if `E` is on or above the envelope at `M`, and `E - h M` is at most the value of the
envelope at the tangent point `mu` of slope `h`, then `M = mu`. -/
theorem square_zero (h M mu E w : ℝ) (hw : 0 ≤ w) (hmu : h = 1 + (4 + w) * (mu - 2) / 10)
    (hE : -5 * w + (M - 2) + (4 + w) * (M - 2) ^ 2 / 20 ≤ E)
    (hle : E - h * M ≤ -5 * w + (mu - 2) + (4 + w) * (mu - 2) ^ 2 / 20 - h * mu) : M = mu := by
  have h1 : (4 + w) * (M - mu) ^ 2 =
      20 * ((-5 * w + (M - 2) + (4 + w) * (M - 2) ^ 2 / 20 - h * M) -
        (-5 * w + (mu - 2) + (4 + w) * (mu - 2) ^ 2 / 20 - h * mu)) := by
    rw [hmu]
    ring
  have h2 : (M - mu) ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right (a := 4 + w) (by linarith) (by linarith)
  exact sub_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp (le_antisymm h2 (sq_nonneg _)))

end HighBranchAssembly

/-- The high branch statement `H2` follows from the key inequality. -/
theorem high_of_key
    (KEY : ∀ s : Fin 12 → EuclideanSpace ℝ (Fin 3), (∀ v, ‖s v‖ = 1) →
      5.05 ≤ (∑ v, inner ℝ (s v) OMA.S_heisenberg_icosahedron_single_metamagnetic_transition.ez) →
      -5 * Real.sqrt 5 + ((∑ v, inner ℝ (s v) OMA.S_heisenberg_icosahedron_single_metamagnetic_transition.ez) - 2)
        + (4 + Real.sqrt 5) *
          ((∑ v, inner ℝ (s v) OMA.S_heisenberg_icosahedron_single_metamagnetic_transition.ez) - 2) ^ 2 / 20
        ≤ OMA.S_heisenberg_icosahedron_single_metamagnetic_transition.energy 0 s) :
    OMA.R_heisenberg_icosahedron_single_metamagnetic_transition_R1_H2_R1.H2 := by
  intro h s t h0 h1 hs ht ms mt us ut
  obtain ⟨mu, u, hu, hm, he, hmu⟩ := HighBranchAssembly.trial h h0 h1
  -- a ground state at field `h` with magnetisation above 5.05 has magnetisation `mu`
  have all : ∀ x : Fin 12 → EuclideanSpace ℝ (Fin 3), (∀ v, ‖x v‖ = 1) →
      OMA.S_heisenberg_icosahedron_single_metamagnetic_transition.energy h x ≤
        OMA.S_heisenberg_icosahedron_single_metamagnetic_transition.energy h u →
      5.05 < ∑ v, inner ℝ (x v) OMA.S_heisenberg_icosahedron_single_metamagnetic_transition.ez →
      ∑ v, inner ℝ (x v) OMA.S_heisenberg_icosahedron_single_metamagnetic_transition.ez = mu := by
    intro x hx hle ux
    rw [HighBranchAssembly.energy_field h x, HighBranchAssembly.energy_field h u, hm, he] at hle
    exact HighBranchAssembly.square_zero h _ mu _ _ (Real.sqrt_nonneg 5) hmu (KEY x hx ux.le) hle
  exact (all s hs (ms u hu) us).trans (all t ht (mt u hu) ut).symm

theorem OMA.solution : OMA.R_heisenberg_icosahedron_single_metamagnetic_transition_R1_H2_R1.H2 := by
  exact high_of_key IcoSOS.KEY
