import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1

/-! Normalize the masses and edge counts. Cover the mass box with rational
intervals. Each leaf gives a nonnegative linear combination of cut and degree
bounds whose lower bound exceeds its right-hand side. -/

open scoped BigOperators

namespace Erdos128H3Certificate

private abbrev Id := Fin 31
private abbrev Point := Id → ℚ
private abbrev Lin := List (Id × ℚ)

private def ev (f : Lin) (x : Point) : ℚ := (f.map fun (i,c) => c*x i).sum

private def times (r : ℚ) (f : Lin) : Lin := f.map fun (i,c) => (i,r*c)

private def V (i : Id) : Lin := [(i,1)]

@[simp] private lemma ev_nil (x : Point) : ev [] x = 0 := rfl
@[simp] private lemma ev_cat (f g : Lin) (x : Point) : ev (f++g) x = ev f x+ev g x := by simp [ev]
@[simp] private lemma ev_times (r : ℚ) (f : Lin) (x : Point) : ev (times r f) x = r*ev f x := by
  induction f with
  | nil => simp [times]
  | cons hd tl ih =>
    rcases hd with ⟨i,c⟩
    simp only [times, List.map_cons, ev, List.sum_cons] at ih ⊢
    rw [ih]
    ring

@[simp] private lemma ev_V (i : Id) (x : Point) : ev (V i) x = x i := by simp [ev,V]

structure Row where
  f : Lin
  c : ℚ

private def Holds (r : Row) (x : Point) : Prop := ev r.f x ≤ r.c

private def mi (j : Fin 7) : Id := ⟨j.val,by omega⟩
private def ci (j : Fin 7) : Id := ⟨9+j.val,by omega⟩
private def li (j : Fin 7) : Id := ⟨16+2*j.val,by omega⟩
private def ri (j : Fin 7) : Id := ⟨17+2*j.val,by omega⟩

private def A : Lin := V 7
private def B : Lin := V 8
private def Z : Lin := V 30
private def S (j : Fin 7) : Lin := V (mi j)
private def C (j : Fin 7) : Lin := V (ci j)
private def L (j : Fin 7) : Lin := V (li j)
private def R (j : Fin 7) : Lin := V (ri j)
private def T (j : Fin 7) : Lin := S j ++ S (j+2) ++ S (j+4)
private def QN (j : Fin 7) : Lin := S (j+1) ++ S (j-1)
private def ST (e : Fin 7 → Lin) (j : Fin 7) : Lin := e j ++ e (j+2) ++ e (j+4)
private def K := T 0
private def EL := (List.ofFn L).flatten
private def ER := (List.ofFn R).flatten
private def EC := (List.ofFn C).flatten
private def JJ := EC ++ times (-1) (C 5)
private def SM := (List.ofFn S).flatten ++ A ++ B
private def TOT := EC ++ EL ++ ER ++ Z

private lemma ev_flatFn {k : ℕ} (f : Fin k → Lin) (x : Point) :
    ev (List.ofFn f).flatten x = ∑ j, ev (f j) x := by
  induction k with
  | zero => simp
  | succ k IH =>
    rw [List.ofFn_succ, List.flatten_cons, ev_cat, IH, Fin.sum_univ_succ]

private def geom : Nat → Row
  | 0 => ⟨SM,1⟩
  | 1 => ⟨times (-1) SM,-1⟩
  | 2 => ⟨A ++ times (-1) K,0⟩
  | 3 => ⟨K ++ times (-1) B,0⟩
  | 4 => ⟨times (-1) (A++K),-15/31⟩
  | 5 => ⟨A++B,5/8⟩
  | 6 => ⟨times (-1) (A++B),-1/2⟩
  | j => if j<13 then ⟨T (Fin.ofNat 7 (j-6))++times (-1) K,0⟩
    else ⟨QN (Fin.ofNat 7 (j-13))++B,1/2⟩

-- The normalized constraints needed by the certificate.
structure Model (v : Point) : Prop where
  geo : ∀ i : Nat, Holds (geom i) v
  cyc : ∀ j, v (ci j) = v (mi j)*v (mi (j+1))
  capL : ∀ j, ev (L j) v ≤ ev (S j) v*(1/2+ev (times (-1) (QN j++B)) v)
  capR : ∀ j, ev (R j) v ≤ ev (S j) v*(1/2+ev (times (-1) (QN j++A)) v)
  capPair : ∀ j k, k=j+1 ∨ k=j+3 →
    ev (L k++R k) v ≤ ev (S k) v*(1/2+ev (times (-1) (T j)) v)
  rootCap : ∀ s : Bool, ev (Z++if s then ER else EL) v ≤ ev A v*(0+ev B v)
  deg : ∀ j, ev (C j++C (j-1)++L j++R j) v ≤ (69/200)*ev (S j) v
  rootDeg : ∀ b : Bool, ev (Z++if b then ER else EL) v ≤
    (69/200)*ev (if b then B else A) v
  cycleLo : 3/500 ≤ ev EC v
  cycleHi : ev EC v ≤ 11/250
  totalLo : 197/2000 ≤ ev TOT v
  totalHi : ev TOT v ≤ 1/9
  rootA : (1/50)*ev A v ≤ (1/2-ev B v)*ev Z v
  rootB : (1/50)*ev B v ≤ (1/2-ev A v)*ev Z v
  peak : (1/50)*ev K v ≤ (1/2-ev B v)*ev (ST R 0) v
  peakOrder : ev (ST L 0) v ≤ ev (ST R 0) v
  peakCapA : ev (ST L 0++JJ) v ≤ ev K v*(1/2+ev (times (-1) B) v)
  peakCapB : ev (ST R 0++JJ) v ≤ ev K v*(1/2+ev (times (-1) A) v)
  triA : ∀ j, j=0 ∨ 1/2 ≤ ev (A++T j) v →
    (1/50)*ev A v ≤ (1/2-ev (T j) v)*ev (ST L j) v
  triB : ∀ j, j=0 ∨ 1/2 ≤ ev (B++T j) v →
    (1/50)*ev B v ≤ (1/2-ev (T j) v)*ev (ST R j) v
  nonneg : ∀ i, 0 ≤ v i
  capZ : v 30 ≤ v 7*v 8
  capLA : ∀ j, v (li j) ≤ v 7*v (mi j)
  capRB : ∀ j, v (ri j) ≤ v 8*v (mi j)
  adj : ∀ j (root : Bool),
    let r := if root then R else L
    ev (S (j+1)) v * ev (r j) v + ev (S j) v * ev (r (j+1)) v ≤
      ev (if root then B else A) v * ev (S j) v * ev (S (j+1)) v
  wcut : ∀ (a b : ℚ) (w : Fin 7 → ℚ), 0 ≤ a → a ≤ 1 → 0 ≤ b → b ≤ 1 →
    (∀ j,0 ≤ w j ∧ w j ≤ 1) →
    1/50 ≤ (∑ j,w j*w (j+1)*v (ci j))+(∑ j,a*w j*v (li j))+
      (∑ j,b*w j*v (ri j))+a*b*v 30
      +(69/200)*max 0 (1/2-((∑ j,w j*v (mi j))+a*v 7+b*v 8))

private abbrev MId := Fin 9
private abbrev Ends := MId → Nat
private def denom : Nat := 31 * 200 * 2^16

structure Box where
  l : Ends
  u : Ends

private def InMass (b : Box) (v : Point) : Prop :=
  ∀ i : MId, (b.l i : ℚ)/denom ≤ v (Fin.castLE (by decide : 9≤31) i) ∧
    v (Fin.castLE (by decide : 9≤31) i) ≤ (b.u i : ℚ)/denom

private def initial : Box := ⟨![0,0,0,0,0,0,0,denom/4,33*denom/100],
  ![7*denom/40,7*denom/40,7*denom/40,7*denom/40,7*denom/40,7*denom/40,7*denom/40,13*denom/50,69*denom/200]⟩

/-! The certificate checker works on `ℕ` only. Masses are scaled by `D`, edge counts by `D^2`.
A box is a pair of numbers with one 32-bit field for each mass. A linear form with natural
coefficients is one number in base `X`; digit 31 bounds every other digit, so one comparison
excludes a carry. -/

private def D : ℕ := 406323200
private def M : ℕ := 4294967296
private def X : ℕ := 340282366920938463463374607431768211456

private def U (i : ℕ) : ℕ := Nat.add (Nat.pow X i) (Nat.pow X 31)
private def G (B i : ℕ) : ℕ := Nat.mod (Nat.div B (Nat.pow M i)) M
private def setf (B k e : ℕ) : ℕ :=
  Nat.sub (Nat.add B (Nat.mul e (Nat.pow M k))) (Nat.mul (G B k) (Nat.pow M k))
private def bit (m i : ℕ) : ℕ := Nat.mod (Nat.div m (Nat.pow 2 i)) 2

private def S7 (f : ℕ → ℕ) : ℕ :=
  Nat.add (f 0) (Nat.add (f 1) (Nat.add (f 2) (Nat.add (f 3) (Nat.add (f 4) (Nat.add (f 5) (f 6))))))
private def S9 (f : ℕ → ℕ) : ℕ := Nat.add (S7 f) (Nat.add (f 7) (f 8))
private def Q7 (f : ℕ → ℚ) : ℚ := f 0+(f 1+(f 2+(f 3+(f 4+(f 5+f 6)))))
private def Q9 (f : ℕ → ℚ) : ℚ := Q7 f+(f 7+f 8)

/-- `P*y+b ≤ N*y+a`, with the scale `s` that makes all rows homogeneous. -/
structure NRow where
  s : ℕ
  P : ℕ
  N : ℕ
  a : ℕ
  b : ℕ

private def zeroRow : NRow := ⟨0,0,0,0,0⟩

-- For each geometric row: 9 bits of positive terms, 9 bits of negative terms, and both constants
-- in units of `D/248`.
private def geoTable : ℕ := 9491670801852753266077269646462765191771158394162400347660716399444082622927499590027457179479473332314195122949059031180353557139145784979664516716833352496970129324884218265345896414883438761619751423
private def geoE (r : ℕ) : ℕ := Nat.mod (Nat.div geoTable (Nat.pow 17179869184 r)) 17179869184
private def geoP (r : ℕ) : ℕ := Nat.mod (geoE r) 512
private def geoN (r : ℕ) : ℕ := Nat.mod (Nat.div (geoE r) 512) 512
private def geoA (r : ℕ) : ℕ := Nat.mul 1638400 (Nat.mod (Nat.div (geoE r) 262144) 256)
private def geoB (r : ℕ) : ℕ := Nat.mul 1638400 (Nat.div (geoE r) 67108864)

private def mask (m : ℕ) (f : ℕ → ℕ) : ℕ := S9 fun i => Nat.mul (bit m i) (f i)

private def rowGeo (r : ℕ) : NRow :=
  ⟨Nat.mul 2304 (Nat.mul D D),mask (geoP r) U,mask (geoN r) U,geoA r,geoB r⟩

private def rowCyc (L H : ℕ) (j t : ℕ) : NRow :=
  let k := Nat.mod (Nat.add j 1) 7
  let p := cond (Nat.beq t 0) (G L j) (G H j)
  let q := cond (Nat.beq t 0) (G H k) (G L k)
  ⟨Nat.mul 2304 D,U (Nat.add 9 j),Nat.add (Nat.mul p (U k)) (Nat.mul q (U j)),0,Nat.mul p q⟩

private def rowCycLo (L H : ℕ) (j t : ℕ) : NRow :=
  let k := Nat.mod (Nat.add j 1) 7
  let B := cond (Nat.beq t 0) L H
  let p := G B j
  let q := G B k
  ⟨Nat.mul 2304 D,Nat.add (Nat.mul p (U k)) (Nat.mul q (U j)),U (Nat.add 9 j),Nat.mul p q,0⟩

private def rowCap (L H : ℕ) (j r t : ℕ) : NRow :=
  let k := Nat.mod (Nat.add j 1) 7
  let l := Nat.mod (Nat.add j 6) 7
  let m := Nat.sub 8 r
  let B := cond (Nat.beq t 0) L H
  let p := G B j
  let q := Nat.add (G B k) (Nat.add (G B l) (G B m))
  ⟨Nat.mul 2304 D,
    Nat.add (U (Nat.add 16 (Nat.add (Nat.mul 2 j) r)))
      (Nat.add (Nat.mul p (Nat.add (U k) (Nat.add (U l) (U m)))) (Nat.mul q (U j))),
    Nat.mul 203161600 (U j),Nat.mul p q,0⟩

private def rowDeg (j : ℕ) : NRow :=
  ⟨Nat.mul 2304 D,
    Nat.add (U (Nat.add 9 j)) (Nat.add (U (Nat.add 9 (Nat.mod (Nat.add j 6) 7)))
      (Nat.add (U (Nat.add 16 (Nat.mul 2 j))) (U (Nat.add 17 (Nat.mul 2 j))))),
    Nat.mul 140181504 (U j),0,0⟩

private def rowRootDeg (r : ℕ) : NRow :=
  ⟨Nat.mul 2304 D,Nat.add (U 30) (S7 fun i => U (Nat.add 16 (Nat.add (Nat.mul 2 i) r))),
    Nat.mul 140181504 (U (Nat.add 7 r)),0,0⟩

private def rowTot : NRow :=
  ⟨Nat.mul 256 D,
    Nat.mul 9 (Nat.add (S7 fun i => U (Nat.add 9 i)) (Nat.add (S7 fun i => U (Nat.add 16 (Nat.mul 2 i)))
      (Nat.add (S7 fun i => U (Nat.add 17 (Nat.mul 2 i))) (U 30)))),0,Nat.mul D D,0⟩

-- `m/50 ≤ (1/2-t)*e`, with `t` replaced by a lower bound.
private def rowRoot (m t e : ℕ) : NRow :=
  ⟨2304,Nat.add (Nat.mul 3301970857164800 m) (Nat.mul t e),Nat.mul 203161600 e,0,0⟩

private def edge (r j : ℕ) : ℕ := U (Nat.add 16 (Nat.add (Nat.mul 2 j) r))

private def rowTri (L : ℕ) (j r : ℕ) : NRow :=
  let k := Nat.mod (Nat.add j 2) 7
  let l := Nat.mod (Nat.add j 4) 7
  let t := Nat.add (G L j) (Nat.add (G L k) (G L l))
  cond (cond (Nat.beq j 0) true (Nat.ble 203161600 (Nat.add (G L (Nat.add 7 r)) t)))
    (rowRoot (U (Nat.add 7 r)) t (Nat.add (edge r j) (Nat.add (edge r k) (edge r l)))) zeroRow

private def cutW (n k f i : ℕ) : ℕ := cond (Nat.beq i k) f (Nat.mul 4096 (bit n i))

-- An integral slope for the secant bound of `max 0 (c-x)` on `[q,r]`.
private def slope (c q r : ℕ) : ℕ :=
  cond (Nat.ble c q) 0 (cond (Nat.ble r c) D (Nat.div (Nat.mul D (Nat.sub c q)) (Nat.sub r q)))

private def cutLow (L H : ℕ) (w : ℕ → ℕ) : ℕ :=
  Nat.max (S9 fun i => Nat.mul (w i) (G L i))
    (Nat.sub (Nat.add (S9 fun i => Nat.mul (w i) (G H i)) (Nat.mul 4096 D)) (Nat.mul 4096 (S9 (G H))))

private def cutHigh (L H : ℕ) (w : ℕ → ℕ) : ℕ :=
  Nat.min (S9 fun i => Nat.mul (w i) (G H i))
    (Nat.sub (Nat.add (S9 fun i => Nat.mul (w i) (G L i)) (Nat.mul 4096 D)) (Nat.mul 4096 (S9 (G L))))

private def cutEdge (w : ℕ → ℕ) : ℕ :=
  Nat.add (S7 fun j => Nat.mul (Nat.mul (w j) (w (Nat.mod (Nat.add j 1) 7))) (U (Nat.add 9 j)))
    (Nat.add (Nat.mul (w 7) (S7 fun j => Nat.mul (w j) (U (Nat.add 16 (Nat.mul 2 j)))))
      (Nat.add (Nat.mul (w 8) (S7 fun j => Nat.mul (w j) (U (Nat.add 17 (Nat.mul 2 j)))))
        (Nat.mul (Nat.mul (w 7) (w 8)) (U 30))))

private def cutRow (q p : ℕ) (w : ℕ → ℕ) : NRow :=
  ⟨279,Nat.mul 282624 (Nat.mul p (S9 fun i => Nat.mul (w i) (U i))),Nat.mul 200 (cutEdge w),
    Nat.mul 282624 (Nat.add (Nat.mul D (Nat.sub 832149913600 q)) (Nat.mul p q)),
    Nat.mul 67108864 (Nat.mul D D)⟩

private def rowCut (L H n : ℕ) : NRow :=
  let f := Nat.div n 5120
  let w := cutW n (Nat.mod (Nat.div n 512) 10) f
  let q := cutLow L H w
  cond (Nat.ble f 4096) (cutRow q (slope 832149913600 q (cutHigh L H w)) w) zeroRow

-- The low five bits select the constraint, the other bits its parameters. Cuts start at 1024.
private def rowOf (L H n : ℕ) : NRow :=
  cond (Nat.ble 1024 n) (rowCut L H (Nat.sub n 1024))
    (let t := Nat.mod n 32
     let a := Nat.div n 32
     let r := Nat.mod a 2
     let j := Nat.mod (Nat.div a 2) 7
     cond (Nat.beq t 2) (rowCycLo L H j r)
      (cond (Nat.beq t 0) (rowGeo a)
      (cond (Nat.beq t 3) (rowCap L H (Nat.mod (Nat.div a 4) 7) (Nat.mod (Nat.div a 2) 2) r)
      (cond (Nat.beq t 10) rowTot
      (cond (Nat.beq t 13) (rowRoot (Nat.add (U 0) (Nat.add (U 2) (U 4))) (G L 8)
        (Nat.add (U 17) (Nat.add (U 21) (U 25))))
      (cond (Nat.beq t 16) (rowTri L j r)
      (cond (Nat.beq t 1) (rowCyc L H j r)
      (cond (Nat.beq t 12) (rowRoot (U (Nat.add 7 r)) (G L (Nat.sub 8 r)) (U 30))
      (cond (Nat.beq t 7) (cond (Nat.ble 7 a) (rowRootDeg (cond (Nat.beq a 8) 1 0)) (rowDeg a))
        zeroRow)))))))))

private def dig (P i : ℕ) : ℕ := Nat.mod (Nat.div P (Nat.pow X i)) X

private def massProd (B i : ℕ) : ℕ :=
  cond (Nat.ble 9 i) (Nat.mul (G B (Nat.sub i 9)) (G B (Nat.mod (Nat.sub i 8) 7))) (G B i)

private def topEnd (H i : ℕ) : ℕ :=
  cond (Nat.ble 16 i) (cond (Nat.beq i 30) (Nat.mul (G H 7) (G H 8))
    (Nat.mul (G H (Nat.div (Nat.sub i 16) 2)) (G H (Nat.add 7 (Nat.mod i 2))))) (massProd H i)

private def lows (P N L : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => Nat.add (lows P N L k) (Nat.mul (Nat.sub (dig P k) (dig N k)) (massProd L k))

private def highs (P N H : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => Nat.add (highs P N H k) (Nat.mul (Nat.sub (dig N k) (dig P k)) (topEnd H k))

private def finish (L H P N a b : ℕ) : Bool :=
  cond (Nat.blt (Nat.div P (Nat.pow X 31)) X) (cond (Nat.blt (Nat.div N (Nat.pow X 31)) X)
    (Nat.blt (Nat.add a (highs P N H 31)) (Nat.add b (lows P N L 16))) false) false

-- An entry stores a parity bit for the field size, the tag, and the multiplier.
private def leafOK (L H : ℕ) : List ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | [],P,N,a,b => finish L H P N a b
  | e::es,P,N,a,b =>
    let z := cond (Nat.beq (Nat.mod e 2) 0) 1024 33554432
    let w := Nat.div e 2
    let r := rowOf L H (Nat.mod w z)
    let n := Nat.mul (Nat.div w z) r.s
    leafOK L H es (Nat.add P (Nat.mul n r.P)) (Nat.add N (Nat.mul n r.N))
      (Nat.add a (Nat.mul n r.a)) (Nat.add b (Nat.mul n r.b))

structure Step where
  row : ℕ
  coord : ℕ
  upper : Bool
  endpoint : ℕ

private def stepOK (L H : ℕ) (s : Step) : Bool :=
  let p := geoP s.row
  let n := geoN s.row
  cond (Nat.ble s.coord 8) (cond (Nat.blt s.endpoint M)
    (cond s.upper
      (cond (Nat.beq (bit p s.coord) 1)
        (Nat.ble (Nat.add (Nat.add (mask n (G H)) (geoA s.row)) (G L s.coord))
          (Nat.add (Nat.add s.endpoint (geoB s.row)) (mask p (G L)))) false)
      (cond (Nat.beq (bit n s.coord) 1)
        (Nat.ble (Nat.add (Nat.add s.endpoint (geoA s.row)) (mask n (G H)))
          (Nat.add (Nat.add (mask p (G L)) (geoB s.row)) (G H s.coord))) false)) false) false

private def narrowThen (k : ℕ → ℕ → Bool) : List Step → ℕ → ℕ → Bool
  | [],L,H => k L H
  | s::ss,L,H => cond (stepOK L H s)
      (narrowThen k ss (cond s.upper L (setf L s.coord s.endpoint))
        (cond s.upper (setf H s.coord s.endpoint) H)) false

inductive Tree
  | leaf (c : List ℕ)
  | narrow (steps : List Step) (sub : Tree)
  | split (i : ℕ) (left right : Tree)
  | known (n : ℕ)

private def mid (L H i : ℕ) : ℕ := Nat.div (Nat.add (G L i) (G H i)) 2

private def isKnown (L H : ℕ) : List (ℕ × ℕ) → ℕ → Bool
  | [],_ => false
  | p::ps,n => cond (Nat.beq n 0) (cond (Nat.beq L p.1) (Nat.beq H p.2) false)
      (isKnown L H ps (Nat.pred n))

private def check (ks : List (ℕ × ℕ)) : Tree → ℕ → ℕ → Bool
  | .leaf c,L,H => leafOK L H c 0 0 0 0
  | .narrow ss t,L,H => narrowThen (fun L' H' => check ks t L' H') ss L H
  | .split i l r,L,H => cond (Nat.ble i 8)
      (cond (check ks l L (setf H i (mid L H i))) (check ks r (setf L i (mid L H i)) H) false) false
  | .known n,L,H => isKnown L H ks n

/-! Soundness of the checker. -/

private lemma nadd (a b : ℕ) : Nat.add a b = a+b := rfl
private lemma nmul (a b : ℕ) : Nat.mul a b = a*b := rfl
private lemma nsub (a b : ℕ) : Nat.sub a b = a-b := rfl
private lemma ndiv (a b : ℕ) : Nat.div a b = a/b := rfl
private lemma nmod (a b : ℕ) : Nat.mod a b = a%b := rfl
private lemma npow (a b : ℕ) : Nat.pow a b = a^b := rfl

private lemma cast_S7 (f : ℕ → ℕ) : ((S7 f : ℕ) : ℚ) = Q7 fun i => (f i : ℚ) := by
  simp only [S7,Q7,nadd,Nat.cast_add]

private lemma cast_S9 (f : ℕ → ℕ) : ((S9 f : ℕ) : ℚ) = Q9 fun i => (f i : ℚ) := by
  simp only [S9,Q9,nadd,Nat.cast_add,cast_S7]

private lemma Q7_eq (f : ℕ → ℚ) : Q7 f = ∑ j : Fin 7,f j.val := by
  rw [Fin.sum_univ_seven]
  change _ = f 0+f 1+f 2+f 3+f 4+f 5+f 6
  unfold Q7
  ring

private lemma Q7_le {f g : ℕ → ℚ} (h : ∀ i<7,f i ≤ g i) : Q7 f ≤ Q7 g := by
  have h0 := h 0 (by decide); have h1 := h 1 (by decide); have h2 := h 2 (by decide)
  have h3 := h 3 (by decide); have h4 := h 4 (by decide); have h5 := h 5 (by decide)
  have h6 := h 6 (by decide)
  unfold Q7
  linarith only [h0,h1,h2,h3,h4,h5,h6]

private lemma Q9_le {f g : ℕ → ℚ} (h : ∀ i<9,f i ≤ g i) : Q9 f ≤ Q9 g := by
  have h' := Q7_le (f:=f) (g:=g) (fun i hi => h i (by omega))
  have h7 := h 7 (by decide); have h8 := h 8 (by decide)
  unfold Q9
  linarith only [h',h7,h8]

private lemma Q9_split (f g : ℕ → ℚ) (k : ℕ) (hk : k<9) (h : ∀ i<9,i ≠ k → f i ≤ g i) :
    Q9 f+g k ≤ Q9 g+f k := by
  have h' (i : ℕ) (hi : i<9) : f i ≤ g i+(if i=k then f k-g k else 0) := by
    by_cases hh : i=k
    · subst i; simp
    · simpa [hh] using h i hi hh
  have hs := Q9_le h'
  have he : Q9 (fun i => g i+(if i=k then f k-g k else 0)) = Q9 g+(f k-g k) := by
    interval_cases k <;> simp [Q9,Q7] <;> ring
  rw [he] at hs
  linarith only [hs]

-- Digits of packed forms.
private def Rep (y : ℕ → ℚ) (P : ℕ) (x : ℚ) : Prop :=
  ∃ (c : ℕ → ℕ) (t : ℕ),P = (∑ i ∈ Finset.range 31,c i*X^i)+t*X^31 ∧ (∀ i<31,c i ≤ t) ∧
    x = ∑ i ∈ Finset.range 31,(c i : ℚ)*y i

private lemma rep_zero (y : ℕ → ℚ) : Rep y 0 0 :=
  ⟨fun _ => 0,0,by simp,by simp,by simp⟩

private lemma rep_U (y : ℕ → ℚ) {i : ℕ} (hi : i<31) : Rep y (U i) (y i) := by
  refine ⟨fun k => if k=i then 1 else 0,1,?_,?_,?_⟩
  · simp [U,nadd,npow,ite_mul,hi]
  · intro k _
    dsimp only
    split_ifs <;> omega
  · simp [ite_mul,hi]

private lemma rep_add {y : ℕ → ℚ} {P Q : ℕ} {a b : ℚ} (h : Rep y P a) (h' : Rep y Q b) :
    Rep y (Nat.add P Q) (a+b) := by
  obtain ⟨c,t,hP,hc,ha⟩ := h
  obtain ⟨d,u,hQ,hd,hb⟩ := h'
  refine ⟨fun i => c i+d i,t+u,?_,fun i hi => Nat.add_le_add (hc i hi) (hd i hi),?_⟩
  · rw [nadd,hP,hQ]
    simp only [add_mul,Finset.sum_add_distrib]
    ring
  · rw [ha,hb]
    simp only [Nat.cast_add,add_mul,Finset.sum_add_distrib]

private lemma rep_mul {y : ℕ → ℚ} {P : ℕ} {a : ℚ} (n : ℕ) (h : Rep y P a) :
    Rep y (Nat.mul n P) ((n:ℚ)*a) := by
  obtain ⟨c,t,hP,hc,ha⟩ := h
  refine ⟨fun i => n*c i,n*t,?_,fun i hi => Nat.mul_le_mul_left _ (hc i hi),?_⟩
  · rw [nmul,hP,mul_add,Finset.mul_sum]
    simp only [mul_assoc]
  · rw [ha,Finset.mul_sum]
    simp only [Nat.cast_mul,mul_assoc]

private lemma rep_S7 {y : ℕ → ℚ} {f : ℕ → ℕ} {g : ℕ → ℚ} (h : ∀ i<7,Rep y (f i) (g i)) :
    Rep y (S7 f) (Q7 g) :=
  rep_add (h 0 (by decide)) (rep_add (h 1 (by decide)) (rep_add (h 2 (by decide))
    (rep_add (h 3 (by decide)) (rep_add (h 4 (by decide)) (rep_add (h 5 (by decide)) (h 6 (by decide)))))))

private lemma rep_S9 {y : ℕ → ℚ} {f : ℕ → ℕ} {g : ℕ → ℚ} (h : ∀ i<9,Rep y (f i) (g i)) :
    Rep y (S9 f) (Q9 g) :=
  rep_add (rep_S7 fun i hi => h i (by omega)) (rep_add (h 7 (by decide)) (h 8 (by decide)))

private lemma X_pos : 0<X := by decide

private lemma digit (n : ℕ) (c : ℕ → ℕ) (t : ℕ) (hc : ∀ i<n,c i<X) :
    ∀ k<n,((∑ i ∈ Finset.range n,c i*X^i)+t*X^n)/X^k%X = c k := by
  induction n generalizing c with
  | zero => intro k hk; omega
  | succ n ih =>
    have he : (∑ i ∈ Finset.range (n+1),c i*X^i)+t*X^(n+1) =
        c 0+X*((∑ i ∈ Finset.range n,c (i+1)*X^i)+t*X^n) := by
      rw [Finset.sum_range_succ',mul_add,Finset.mul_sum]
      have hs : (∑ i ∈ Finset.range n,c (i+1)*X^(i+1)) = ∑ i ∈ Finset.range n,X*(c (i+1)*X^i) :=
        Finset.sum_congr rfl fun i _ => by ring
      rw [hs]
      ring
    have h0 := hc 0 (by omega)
    intro k hk
    rw [he]
    cases k with
    | zero => rw [pow_zero,Nat.div_one,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt h0]
    | succ k =>
      rw [pow_succ',← Nat.div_div_eq_div_mul,Nat.add_mul_div_left _ _ X_pos,Nat.div_eq_of_lt h0,zero_add]
      exact ih (fun i => c (i+1)) (fun i hi => hc (i+1) (by omega)) k (by omega)

private lemma rep_dig {y : ℕ → ℚ} {P : ℕ} {x : ℚ} (h : Rep y P x) (ho : P/X^31<X) :
    x = ∑ i ∈ Finset.range 31,(dig P i : ℚ)*y i := by
  obtain ⟨c,t,hP,hc,hx⟩ := h
  have ht : t ≤ P/X^31 := by
    rw [Nat.le_div_iff_mul_le (pow_pos X_pos _),hP]
    exact Nat.le_add_left _ _
  have hd := digit 31 c t (fun i hi => (hc i hi).trans_lt (ht.trans_lt ho))
  rw [hx]
  apply Finset.sum_congr rfl
  intro i hi
  have := hd i (Finset.mem_range.mp hi)
  rw [← hP] at this
  rw [dig,nmod,ndiv,npow,this]

private def Good (y : ℕ → ℚ) (P N a b : ℕ) : Prop :=
  ∃ x z : ℚ,Rep y P x ∧ Rep y N z ∧ x+b ≤ z+a

private def GoodRow (y : ℕ → ℚ) (r : NRow) : Prop := Good y r.P r.N r.a r.b

private lemma good_mk {y : ℕ → ℚ} {s P N a b : ℕ} {x z : ℚ} (hx : Rep y P x) (hz : Rep y N z)
    (h : x+b ≤ z+a) : GoodRow y ⟨s,P,N,a,b⟩ := ⟨x,z,hx,hz,h⟩

private lemma good_zero (y : ℕ → ℚ) : GoodRow y zeroRow :=
  ⟨0,0,rep_zero y,rep_zero y,le_rfl⟩

private lemma good_add {y : ℕ → ℚ} {P N a b : ℕ} (h : Good y P N a b) (n : ℕ) {r : NRow}
    (hr : GoodRow y r) :
    Good y (Nat.add P (Nat.mul n r.P)) (Nat.add N (Nat.mul n r.N)) (Nat.add a (Nat.mul n r.a))
      (Nat.add b (Nat.mul n r.b)) := by
  obtain ⟨x,z,hx,hz,hh⟩ := h
  obtain ⟨x',z',hx',hz',hh'⟩ := hr
  refine ⟨_,_,rep_add hx (rep_mul n hx'),rep_add hz (rep_mul n hz'),?_⟩
  have := mul_le_mul_of_nonneg_left hh' (Nat.cast_nonneg (α:=ℚ) n)
  simp only [nadd,nmul,Nat.cast_add,Nat.cast_mul]
  linarith only [hh,this]

private lemma good_cond {y : ℕ → ℚ} {c : Bool} {r r' : NRow} (h : c = true → GoodRow y r)
    (h' : GoodRow y r') : GoodRow y (cond c r r') := by
  cases c
  · exact h'
  · exact h rfl

private def Lo (y : ℕ → ℚ) (L : ℕ) : Prop := ∀ i<9,(G L i : ℚ) ≤ y i
private def Hi (y : ℕ → ℚ) (H : ℕ) : Prop := ∀ i<9,y i ≤ (G H i : ℚ)

-- The model in scaled coordinates with natural indices.
structure Facts (y : ℕ → ℚ) : Prop where
  nonneg : ∀ i,0 ≤ y i
  geo : ∀ r,Q9 (fun i => (bit (geoP r) i:ℚ)*y i)+geoB r ≤ Q9 (fun i => (bit (geoN r) i:ℚ)*y i)+geoA r
  cyc : ∀ j<7,y (9+j) = y j*y ((j+1)%7)
  cap : ∀ j<7,∀ r<2,y (16+(2*j+r)) ≤ y j*(203161600-(y ((j+1)%7)+(y ((j+6)%7)+y (8-r))))
  deg : ∀ j<7,y (9+j)+(y (9+(j+6)%7)+(y (16+2*j)+y (17+2*j))) ≤ 140181504*y j
  rootDeg : ∀ r<2,y 30+Q7 (fun i => y (16+(2*i+r))) ≤ 140181504*y (7+r)
  tot : 9*(Q7 (fun i => y (9+i))+(Q7 (fun i => y (16+2*i))+(Q7 (fun i => y (17+2*i))+y 30))) ≤ 406323200^2
  root : ∀ r<2,3301970857164800*y (7+r) ≤ (203161600-y (8-r))*y 30
  peak : 3301970857164800*(y 0+(y 2+y 4)) ≤ (203161600-y 8)*(y 17+(y 21+y 25))
  tri : ∀ j<7,∀ r<2,(j=0 ∨ 203161600 ≤ y (7+r)+(y j+(y ((j+2)%7)+y ((j+4)%7)))) →
    3301970857164800*y (7+r) ≤ (203161600-(y j+(y ((j+2)%7)+y ((j+4)%7))))*
      (y (16+(2*j+r))+(y (16+(2*((j+2)%7)+r))+y (16+(2*((j+4)%7)+r))))
  top : ∀ j<7,∀ r<2,y (16+(2*j+r)) ≤ y j*y (7+r)
  topZ : y 30 ≤ y 7*y 8
  cut : ∀ w : ℕ → ℕ,(∀ i<9,w i ≤ 4096) → 67108864*406323200^2 ≤
    200*(Q7 (fun j => ((w j:ℚ)*(w ((j+1)%7):ℚ))*y (9+j))+((w 7:ℚ)*Q7 (fun j => (w j:ℚ)*y (16+2*j))+
      ((w 8:ℚ)*Q7 (fun j => (w j:ℚ)*y (17+2*j))+((w 7:ℚ)*(w 8:ℚ))*y 30)))+
      282624*406323200*max 0 (832149913600-Q9 (fun i => (w i:ℚ)*y i))

section Rows

variable {y : ℕ → ℚ} (F : Facts y) {L H : ℕ} (hL : Lo y L) (hH : Hi y H)

private lemma rep_mask (y : ℕ → ℚ) (m : ℕ) : Rep y (mask m U) (Q9 fun i => (bit m i:ℚ)*y i) :=
  rep_S9 fun i hi => rep_mul _ (rep_U y (by omega))

include F in
private lemma good_geo (r : ℕ) : GoodRow y (rowGeo r) :=
  ⟨_,_,rep_mask y _,rep_mask y _,F.geo r⟩

include F hL hH in
private lemma good_cyc {j : ℕ} (hj : j<7) (t : ℕ) : GoodRow y (rowCyc L H j t) := by
  have hk : (j+1)%7<7 := Nat.mod_lt _ (by decide)
  refine good_mk (rep_U y (show 9+j<31 by omega)) (rep_add (rep_mul _ (rep_U y (show (j+1)%7<31 by omega)))
    (rep_mul _ (rep_U y (show j<31 by omega)))) ?_
  simp only [nadd,nmod,nmul,Nat.cast_mul,Nat.cast_zero,add_zero,F.cyc j hj]
  cases Nat.beq t 0
  · have := mul_nonneg (sub_nonneg.mpr (hH j (by omega))) (sub_nonneg.mpr (hL ((j+1)%7) (by omega)))
    simp only [cond_false]
    linarith only [this]
  · have := mul_nonneg (sub_nonneg.mpr (hL j (by omega))) (sub_nonneg.mpr (hH ((j+1)%7) (by omega)))
    simp only [cond_true]
    linarith only [this]

include F hL hH in
private lemma good_cycLo {j : ℕ} (hj : j<7) (t : ℕ) : GoodRow y (rowCycLo L H j t) := by
  have hk : (j+1)%7<7 := Nat.mod_lt _ (by decide)
  refine good_mk (rep_add (rep_mul _ (rep_U y (show (j+1)%7<31 by omega)))
    (rep_mul _ (rep_U y (show j<31 by omega)))) (rep_U y (show 9+j<31 by omega)) ?_
  simp only [nadd,nmod,nmul,Nat.cast_mul,Nat.cast_zero,add_zero,F.cyc j hj]
  cases Nat.beq t 0
  · have := mul_nonneg (sub_nonneg.mpr (hH j (by omega))) (sub_nonneg.mpr (hH ((j+1)%7) (by omega)))
    simp only [cond_false]
    linarith only [this]
  · have := mul_nonneg (sub_nonneg.mpr (hL j (by omega))) (sub_nonneg.mpr (hL ((j+1)%7) (by omega)))
    simp only [cond_true]
    linarith only [this]

include F hL hH in
private lemma good_cap {j r : ℕ} (hj : j<7) (hr : r<2) (t : ℕ) : GoodRow y (rowCap L H j r t) := by
  have hk : (j+1)%7<7 := Nat.mod_lt _ (by decide)
  have hl : (j+6)%7<7 := Nat.mod_lt _ (by decide)
  refine good_mk (rep_add (rep_U y (show 16+(2*j+r)<31 by omega)) (rep_add (rep_mul _
      (rep_add (rep_U y (show (j+1)%7<31 by omega)) (rep_add (rep_U y (show (j+6)%7<31 by omega))
        (rep_U y (show 8-r<31 by omega))))) (rep_mul _ (rep_U y (show j<31 by omega))))) (rep_mul _ (rep_U y (show j<31 by omega))) ?_
  have hc := F.cap j hj r hr
  simp only [nadd,nmod,nmul,nsub,Nat.cast_mul,Nat.cast_add,Nat.cast_zero,add_zero]
  cases Nat.beq t 0
  · have := mul_nonneg (sub_nonneg.mpr (hH j (by omega))) (sub_nonneg.mpr (add_le_add
      (hH ((j+1)%7) (by omega)) (add_le_add (hH ((j+6)%7) (by omega)) (hH (8-r) (by omega)))))
    simp only [cond_false]
    push_cast
    linarith only [this,hc]
  · have := mul_nonneg (sub_nonneg.mpr (hL j (by omega))) (sub_nonneg.mpr (add_le_add
      (hL ((j+1)%7) (by omega)) (add_le_add (hL ((j+6)%7) (by omega)) (hL (8-r) (by omega)))))
    simp only [cond_true]
    push_cast
    linarith only [this,hc]

include F in
private lemma good_deg {j : ℕ} (hj : j<7) : GoodRow y (rowDeg j) := by
  have hl : (j+6)%7<7 := Nat.mod_lt _ (by decide)
  refine good_mk (rep_add (rep_U y (show 9+j<31 by omega)) (rep_add (rep_U y (show 9+(j+6)%7<31 by omega))
    (rep_add (rep_U y (show 16+2*j<31 by omega)) (rep_U y (show 17+2*j<31 by omega))))) (rep_mul _ (rep_U y (show j<31 by omega))) ?_
  have := F.deg j hj
  simp only [nadd,nmod,nmul,Nat.cast_zero,add_zero]
  push_cast
  exact this

include F in
private lemma good_rootDeg {r : ℕ} (hr : r<2) : GoodRow y (rowRootDeg r) := by
  refine good_mk (rep_add (rep_U y (show 30<31 by omega))
    (rep_S7 fun i hi => rep_U y (show 16+(2*i+r)<31 by omega))) (rep_mul _ (rep_U y (show 7+r<31 by omega))) ?_
  have := F.rootDeg r hr
  simp only [Nat.cast_zero,add_zero]
  push_cast
  exact this

include F in
private lemma good_tot : GoodRow y rowTot := by
  refine good_mk (rep_mul 9 (rep_add (rep_S7 fun i hi => rep_U y (show 9+i<31 by omega))
    (rep_add (rep_S7 fun i hi => rep_U y (show 16+2*i<31 by omega))
      (rep_add (rep_S7 fun i hi => rep_U y (show 17+2*i<31 by omega)) (rep_U y (show 30<31 by omega)))))) (rep_zero y) ?_
  have := F.tot
  simp only [nadd,nmul,D,Nat.cast_zero,add_zero,zero_add]
  push_cast
  linarith only [this]

private lemma good_root {m e t : ℕ} {a b c : ℚ} (hm : Rep y m a) (he : Rep y e b) (ht : (t:ℚ) ≤ c)
    (hb : 0 ≤ b) (h : 3301970857164800*a ≤ (203161600-c)*b) : GoodRow y (rowRoot m t e) := by
  refine good_mk (rep_add (rep_mul _ hm) (rep_mul _ he)) (rep_mul _ he) ?_
  have := mul_le_mul_of_nonneg_right ht hb
  simp only [Nat.cast_zero,add_zero]
  push_cast
  linarith only [h,this]

include F hL in
private lemma good_tri {j r : ℕ} (hj : j<7) (hr : r<2) : GoodRow y (rowTri L j r) := by
  have hk : (j+2)%7<7 := Nat.mod_lt _ (by decide)
  have hl : (j+4)%7<7 := Nat.mod_lt _ (by decide)
  have ht : ((Nat.add (G L j) (Nat.add (G L ((j+2)%7)) (G L ((j+4)%7))) : ℕ):ℚ) ≤
      y j+(y ((j+2)%7)+y ((j+4)%7)) := by
    simp only [nadd,Nat.cast_add]
    exact add_le_add (hL j (by omega)) (add_le_add (hL _ (by omega)) (hL _ (by omega)))
  apply good_cond _ (good_zero y)
  intro hc
  apply good_root (rep_U y (show 7+r<31 by omega)) (rep_add (rep_U y (show 16+(2*j+r)<31 by omega))
    (rep_add (rep_U y (show 16+(2*((j+2)%7)+r)<31 by omega))
      (rep_U y (show 16+(2*((j+4)%7)+r)<31 by omega)))) ht
    (add_nonneg (F.nonneg _) (add_nonneg (F.nonneg _) (F.nonneg _)))
  apply F.tri j hj r hr
  cases h0 : Nat.beq j 0
  · right
    rw [h0,cond_false] at hc
    have h' := Nat.le_of_ble_eq_true hc
    have hh : (203161600:ℚ) ≤ (G L (7+r):ℚ)+
        ((Nat.add (G L j) (Nat.add (G L ((j+2)%7)) (G L ((j+4)%7))) : ℕ):ℚ) := by
      exact_mod_cast h'
    linarith only [hh,ht,hL (7+r) (by omega)]
  · exact Or.inl (Nat.eq_of_beq_eq_true h0)

private lemma slope_ok {c q r : ℕ} {m : ℚ} (h₁ : (q:ℚ) ≤ m) (h₂ : m ≤ r) :
    406323200*max 0 ((c:ℚ)-m) ≤ 406323200*((c-q : ℕ):ℚ)+(slope c q r:ℚ)*q-(slope c q r:ℚ)*m := by
  unfold slope
  cases h : Nat.ble c q
  · have hq : q<c := by
      by_contra! hh
      rw [Nat.ble_eq_true_of_le hh] at h
      cases h
    have hsub : ((c-q : ℕ):ℚ) = (c:ℚ)-q := Nat.cast_sub hq.le
    rw [cond_false,hsub]
    have hq' : (q:ℚ)<c := by exact_mod_cast hq
    cases h' : Nat.ble r c
    · have hr : c<r := by
        by_contra! hh
        rw [Nat.ble_eq_true_of_le hh] at h'
        cases h'
      have hr' : (c:ℚ)<r := by exact_mod_cast hr
      rw [cond_false]
      simp only [nsub,nmul,ndiv]
      set p := D*(c-q)/(r-q) with hp
      have p₁ : p*(r-q) ≤ D*(c-q) := Nat.div_mul_le_self _ _
      have p₂ : p ≤ D := by
        apply Nat.div_le_of_le_mul
        rw [Nat.mul_comm (r-q)]
        exact Nat.mul_le_mul_left _ (by omega)
      have p₁' : (p:ℚ)*((r:ℚ)-q) ≤ 406323200*((c:ℚ)-q) := by
        have := Nat.cast_le (α:=ℚ).mpr p₁
        rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub hq.le,Nat.cast_sub (hq.trans hr).le] at this
        simpa only [D,Nat.cast_ofNat] using this
      have p₂' : (p:ℚ) ≤ 406323200 := by exact_mod_cast p₂
      have hp0 : (0:ℚ) ≤ p := Nat.cast_nonneg _
      rcases le_total ((c:ℚ)-m) 0 with hm | hm
      · rw [max_eq_left hm]
        have := mul_le_mul_of_nonneg_left h₂ hp0
        linarith only [this,p₁']
      · rw [max_eq_right hm]
        have := mul_le_mul_of_nonneg_right p₂' (sub_nonneg.mpr h₁)
        linarith only [this]
    · have hr : (r:ℚ) ≤ c := by exact_mod_cast Nat.le_of_ble_eq_true h'
      rw [cond_true,max_eq_right (by linarith only [hr,h₂])]
      simp only [D,Nat.cast_ofNat]
      linarith
  · have hq : (c:ℚ) ≤ q := by exact_mod_cast Nat.le_of_ble_eq_true h
    rw [cond_true,max_eq_left (by linarith only [hq,h₁])]
    simp only [Nat.cast_zero,zero_mul,mul_zero,add_zero,sub_zero]
    positivity

include F in
private lemma mass_eq : Q9 y = 406323200 := by
  have e0 : geoP 0 = 511 ∧ geoN 0 = 0 ∧ geoA 0 = 406323200 ∧ geoB 0 = 0 := by decide +kernel
  have e1 : geoP 1 = 0 ∧ geoN 1 = 511 ∧ geoA 1 = 0 ∧ geoB 1 = 406323200 := by decide +kernel
  have h0 := F.geo 0
  have h1 := F.geo 1
  rw [e0.1,e0.2.1,e0.2.2.1,e0.2.2.2] at h0
  rw [e1.1,e1.2.1,e1.2.2.1,e1.2.2.2] at h1
  norm_num [Q9,Q7,bit,ndiv,nmod,npow] at h0 h1 ⊢
  linarith only [h0,h1]

include F hL hH in
private lemma mass_bounds {w : ℕ → ℕ} (hw : ∀ i<9,w i ≤ 4096) :
    (cutLow L H w : ℚ) ≤ Q9 (fun i => (w i:ℚ)*y i) ∧ Q9 (fun i => (w i:ℚ)*y i) ≤ cutHigh L H w := by
  have hm := mass_eq F
  have h1 : Q9 (fun i => ((Nat.mul (w i) (G L i) : ℕ):ℚ)) ≤ Q9 (fun i => (w i:ℚ)*y i) :=
    Q9_le fun i hi => by
      rw [nmul,Nat.cast_mul]
      exact mul_le_mul_of_nonneg_left (hL i hi) (Nat.cast_nonneg _)
  have h2 : Q9 (fun i => (w i:ℚ)*y i) ≤ Q9 (fun i => ((Nat.mul (w i) (G H i) : ℕ):ℚ)) :=
    Q9_le fun i hi => by
      rw [nmul,Nat.cast_mul]
      exact mul_le_mul_of_nonneg_left (hH i hi) (Nat.cast_nonneg _)
  have h3 : Q9 (fun i => ((Nat.mul (w i) (G H i) : ℕ):ℚ))+4096*Q9 y ≤
      4096*Q9 (fun i => ((G H i : ℕ):ℚ))+Q9 (fun i => (w i:ℚ)*y i) := by
    have := Q9_le (f:=fun i => (w i:ℚ)*(G H i:ℚ)+4096*y i) (g:=fun i => 4096*(G H i:ℚ)+(w i:ℚ)*y i)
      (fun i hi => by
        have := mul_nonneg (sub_nonneg.mpr (show (w i:ℚ) ≤ 4096 by exact_mod_cast hw i hi))
          (sub_nonneg.mpr (hH i hi))
        linarith only [this])
    simp only [Q9,Q7,nmul,Nat.cast_mul] at this ⊢
    linarith only [this]
  have h4 : 4096*Q9 (fun i => ((G L i : ℕ):ℚ))+Q9 (fun i => (w i:ℚ)*y i) ≤
      Q9 (fun i => ((Nat.mul (w i) (G L i) : ℕ):ℚ))+4096*Q9 y := by
    have := Q9_le (f:=fun i => 4096*(G L i:ℚ)+(w i:ℚ)*y i) (g:=fun i => (w i:ℚ)*(G L i:ℚ)+4096*y i)
      (fun i hi => by
        have := mul_nonneg (sub_nonneg.mpr (show (w i:ℚ) ≤ 4096 by exact_mod_cast hw i hi))
          (sub_nonneg.mpr (hL i hi))
        linarith only [this])
    simp only [Q9,Q7,nmul,Nat.cast_mul] at this ⊢
    linarith only [this]
  have h0 : 0 ≤ Q9 (fun i => (w i:ℚ)*y i) := by
    have := Q9_le (f:=fun _ => 0) (g:=fun i => (w i:ℚ)*y i)
      (fun i _ => mul_nonneg (Nat.cast_nonneg _) (F.nonneg i))
    simpa [Q9,Q7] using this
  rw [hm] at h3 h4
  rw [← cast_S9] at h1 h2 h3 h4
  rw [← cast_S9] at h3 h4
  constructor
  · unfold cutLow
    rcases le_total (Nat.sub (Nat.add (S9 fun i => Nat.mul (w i) (G H i)) (Nat.mul 4096 D))
      (Nat.mul 4096 (S9 (G H)))) (S9 fun i => Nat.mul (w i) (G L i)) with h | h
    · rw [show Nat.max _ _ = _ from max_eq_left h]
      exact h1
    · rw [show Nat.max _ _ = _ from max_eq_right h]
      simp only [nsub,nadd,nmul,D]
      rcases le_total (4096*S9 (G H)) ((S9 fun i => w i*G H i)+4096*406323200) with hh | hh
      · rw [Nat.cast_sub hh]
        push_cast
        simp only [nmul] at h3
        linarith only [h3]
      · rw [Nat.sub_eq_zero_of_le hh,Nat.cast_zero]
        exact h0
  · unfold cutHigh
    rcases le_total (S9 fun i => Nat.mul (w i) (G H i)) (Nat.sub (Nat.add (S9 fun i => Nat.mul (w i) (G L i)) (Nat.mul 4096 D))
      (Nat.mul 4096 (S9 (G L)))) with h | h
    · rw [show Nat.min _ _ = _ from min_eq_left h]
      exact h2
    · rw [show Nat.min _ _ = _ from min_eq_right h]
      simp only [nsub,nadd,nmul,D]
      have hh : (4096:ℚ)*(S9 (G L):ℚ) ≤ (((S9 fun i => w i*G L i)+4096*406323200 : ℕ):ℚ) := by
        push_cast
        simp only [nmul] at h4
        linarith only [h4,h0]
      rw [Nat.cast_sub (by exact_mod_cast hh)]
      push_cast
      simp only [nmul] at h4
      linarith only [h4]

include F hL hH in
private lemma good_cut (n : ℕ) : GoodRow y (rowCut L H n) := by
  apply good_cond _ (good_zero y)
  intro hf
  have hf' := Nat.le_of_ble_eq_true hf
  set w := cutW n (Nat.mod (Nat.div n 512) 10) (Nat.div n 5120) with hw'
  have hw (i : ℕ) (_ : i<9) : w i ≤ 4096 := by
    rw [hw',cutW]
    cases Nat.beq i (Nat.mod (Nat.div n 512) 10)
    · have : bit n i<2 := Nat.mod_lt _ (by decide)
      simp only [cond_false,nmul]
      omega
    · exact hf'
  obtain ⟨hlo,hhi⟩ := mass_bounds F hL hH hw
  have hs := slope_ok (c:=832149913600) hlo hhi
  have hc := F.cut w hw
  refine good_mk (rep_mul _ (rep_mul _ (rep_S9 fun i hi => rep_mul (w i) (rep_U y (show i<31 by omega))))) (rep_mul _ (rep_add (rep_S7 fun j hj => rep_mul (Nat.mul (w j) (w (Nat.mod (Nat.add j 1) 7)))
        (rep_U y (show 9+j<31 by omega)))
      (rep_add (rep_mul (w 7) (rep_S7 fun j hj => rep_mul (w j) (rep_U y (show 16+2*j<31 by omega))))
        (rep_add (rep_mul (w 8) (rep_S7 fun j hj => rep_mul (w j) (rep_U y (show 17+2*j<31 by omega))))
          (rep_mul (Nat.mul (w 7) (w 8)) (rep_U y (show 30<31 by omega))))))) ?_
  simp only [nadd,nmul,nmod,nsub,D,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at hc hs ⊢
  linarith only [hc,hs]

include F hL hH in
private lemma good_row (n : ℕ) : GoodRow y (rowOf L H n) := by
  have hr : Nat.mod (Nat.div n 32) 2<2 := Nat.mod_lt _ (by decide)
  have hj : Nat.mod (Nat.div (Nat.div n 32) 2) 7<7 := Nat.mod_lt _ (by decide)
  refine good_cond (fun _ => good_cut F hL hH _) ?_
  refine good_cond (fun _ => good_cycLo F hL hH hj _) (good_cond (fun _ => good_geo F _)
    (good_cond (fun _ => good_cap F hL hH (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) _)
    (good_cond (fun _ => good_tot F) (good_cond (fun _ => ?_) (good_cond (fun _ => good_tri F hL hj hr)
    (good_cond (fun _ => good_cyc F hL hH hj _) (good_cond (fun _ => ?_)
      (good_cond (fun _ => ?_) (good_zero y)))))))))
  · exact good_root (rep_add (rep_U y (show 0<31 by omega)) (rep_add (rep_U y (show 2<31 by omega))
      (rep_U y (show 4<31 by omega)))) (rep_add (rep_U y (show 17<31 by omega))
        (rep_add (rep_U y (show 21<31 by omega)) (rep_U y (show 25<31 by omega)))) (hL 8 (by omega))
      (add_nonneg (F.nonneg _) (add_nonneg (F.nonneg _) (F.nonneg _))) F.peak
  · have h8 : 8-Nat.mod (Nat.div n 32) 2<9 := by omega
    exact good_root (rep_U y (show 7+Nat.mod (Nat.div n 32) 2<31 by omega))
      (rep_U y (show 30<31 by omega)) (hL _ h8) (F.nonneg _) (F.root _ hr)
  · cases h : Nat.ble 7 (Nat.div n 32)
    · apply good_deg F
      by_contra! hh
      rw [Nat.ble_eq_true_of_le hh] at h
      cases h
    · apply good_rootDeg F
      cases Nat.beq (Nat.div n 32) 8 <;> decide

include F hL in
private lemma massLo {i : ℕ} (hi : i<16) : (massProd L i : ℚ) ≤ y i := by
  unfold massProd
  cases h : Nat.ble 9 i
  · refine hL i ?_
    by_contra! hh
    rw [Nat.ble_eq_true_of_le hh] at h
    cases h
  · have h' := Nat.le_of_ble_eq_true h
    obtain ⟨j,rfl⟩ : ∃ j,i = 9+j := ⟨i-9,by omega⟩
    rw [cond_true,F.cyc j (by omega),nmul,Nat.cast_mul,nsub,nsub,nmod,show 9+j-9=j by omega,
      show 9+j-8=j+1 by omega]
    exact mul_le_mul (hL j (by omega)) (hL _ (by omega)) (Nat.cast_nonneg _) (F.nonneg _)

include F hH in
private lemma massHi {i : ℕ} (hi : i<16) : y i ≤ (massProd H i : ℚ) := by
  unfold massProd
  cases h : Nat.ble 9 i
  · refine hH i ?_
    by_contra! hh
    rw [Nat.ble_eq_true_of_le hh] at h
    cases h
  · have h' := Nat.le_of_ble_eq_true h
    obtain ⟨j,rfl⟩ : ∃ j,i = 9+j := ⟨i-9,by omega⟩
    rw [cond_true,F.cyc j (by omega),nmul,Nat.cast_mul,nsub,nsub,nmod,show 9+j-9=j by omega,
      show 9+j-8=j+1 by omega]
    exact mul_le_mul (hH j (by omega)) (hH _ (by omega)) (F.nonneg _) (Nat.cast_nonneg _)

include F hH in
private lemma topHi {i : ℕ} (hi : i<31) : y i ≤ (topEnd H i : ℚ) := by
  unfold topEnd
  cases h : Nat.ble 16 i
  · refine massHi F hH ?_
    by_contra! hh
    rw [Nat.ble_eq_true_of_le hh] at h
    cases h
  · have h' := Nat.le_of_ble_eq_true h
    rw [cond_true]
    cases h30 : Nat.beq i 30
    · have h30' : i ≠ 30 := Nat.ne_of_beq_eq_false h30
      have hm : 7+i%2<9 := by omega
      have hd : (i-16)/2<7 := by omega
      have := F.top ((i-16)/2) hd (i%2) (by omega)
      rw [show 16+(2*((i-16)/2)+i%2)=i by omega] at this
      rw [cond_false,nmul,Nat.cast_mul]
      exact this.trans (mul_le_mul (hH _ (by omega)) (hH _ hm) (F.nonneg _) (Nat.cast_nonneg _))
    · have : i=30 := Nat.eq_of_beq_eq_true h30
      subst i
      rw [cond_true,nmul,Nat.cast_mul]
      exact F.topZ.trans (mul_le_mul (hH 7 (by omega)) (hH 8 (by omega)) (F.nonneg _) (Nat.cast_nonneg _))

private lemma lows_eq (P N L k : ℕ) : (lows P N L k : ℚ) =
    ∑ i ∈ Finset.range k,((dig P i-dig N i : ℕ):ℚ)*massProd L i := by
  induction k with
  | zero => simp [lows]
  | succ k ih => rw [Finset.sum_range_succ,← ih,lows,nadd,nmul,nsub,Nat.cast_add,Nat.cast_mul]

private lemma highs_eq (P N H k : ℕ) : (highs P N H k : ℚ) =
    ∑ i ∈ Finset.range k,((dig N i-dig P i : ℕ):ℚ)*topEnd H i := by
  induction k with
  | zero => simp [highs]
  | succ k ih => rw [Finset.sum_range_succ,← ih,highs,nadd,nmul,nsub,Nat.cast_add,Nat.cast_mul]

include F hL hH in
private lemma finish_sound {P N a b : ℕ} (hg : Good y P N a b) (hc : finish L H P N a b = true) :
    False := by
  obtain ⟨x,z,hx,hz,hh⟩ := hg
  unfold finish at hc
  cases h₁ : Nat.blt (Nat.div P (Nat.pow X 31)) X
  · rw [h₁] at hc; cases hc
  cases h₂ : Nat.blt (Nat.div N (Nat.pow X 31)) X
  · rw [h₁,h₂] at hc; cases hc
  rw [h₁,h₂,cond_true,cond_true] at hc
  have hx' := rep_dig hx (Nat.le_of_ble_eq_true h₁)
  have hz' := rep_dig hz (Nat.le_of_ble_eq_true h₂)
  have hc' : a+highs P N H 31<b+lows P N L 16 := Nat.le_of_ble_eq_true hc
  have hc'' : (a:ℚ)+(highs P N H 31:ℚ)<b+(lows P N L 16:ℚ) := by exact_mod_cast hc'
  have lo : (lows P N L 16:ℚ) ≤ ∑ i ∈ Finset.range 31,((dig P i-dig N i : ℕ):ℚ)*y i := by
    rw [lows_eq]
    calc
      _ ≤ ∑ i ∈ Finset.range 16,((dig P i-dig N i : ℕ):ℚ)*y i := Finset.sum_le_sum fun i hi =>
        mul_le_mul_of_nonneg_left (massLo F hL (Finset.mem_range.mp hi)) (Nat.cast_nonneg _)
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.range_mono (by decide)) fun i _ _ => mul_nonneg (Nat.cast_nonneg _) (F.nonneg i)
  have hi : ∑ i ∈ Finset.range 31,((dig N i-dig P i : ℕ):ℚ)*y i ≤ (highs P N H 31:ℚ) := by
    rw [highs_eq]
    exact Finset.sum_le_sum fun i hi =>
      mul_le_mul_of_nonneg_left (topHi F hH (Finset.mem_range.mp hi)) (Nat.cast_nonneg _)
  have he : x-z = (∑ i ∈ Finset.range 31,((dig P i-dig N i : ℕ):ℚ)*y i)-
      ∑ i ∈ Finset.range 31,((dig N i-dig P i : ℕ):ℚ)*y i := by
    rw [hx',hz',← Finset.sum_sub_distrib,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rcases le_total (dig P i) (dig N i) with h | h
    · rw [Nat.sub_eq_zero_of_le h,Nat.cast_sub h,Nat.cast_zero]; ring
    · rw [Nat.sub_eq_zero_of_le h,Nat.cast_sub h,Nat.cast_zero]; ring
  linarith only [hh,hc'',lo,hi,he]

include F hL hH in
private lemma leaf_sound (es : List ℕ) {P N a b : ℕ} (hg : Good y P N a b)
    (hc : leafOK L H es P N a b = true) : False := by
  induction es generalizing P N a b with
  | nil => exact finish_sound F hL hH hg hc
  | cons e es ih => exact ih (good_add hg _ (good_row F hL hH _)) hc

end Rows

private lemma M_pos : 0<M := by decide

private lemma G_lt (B i : ℕ) : G B i<M := Nat.mod_lt _ M_pos

private lemma G_setf (B k e i : ℕ) (he : e<M) : G (setf B k e) i = if i=k then e else G B i := by
  have hk : 0<M^k := pow_pos M_pos _
  obtain ⟨lo,g,hi,hlo,hg,hB⟩ : ∃ lo g hi,lo<M^k ∧ g<M ∧ B = lo+M^k*(g+M*hi) :=
    ⟨B%M^k,B/M^k%M,B/M^k/M,Nat.mod_lt _ hk,Nat.mod_lt _ M_pos,by rw [Nat.mod_add_div,Nat.mod_add_div]⟩
  have hGk : G B k = g := by
    rw [G,nmod,ndiv,npow,hB,Nat.add_mul_div_left _ _ hk,Nat.div_eq_of_lt hlo,zero_add,
      Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hg]
  have hs : setf B k e = lo+M^k*(e+M*hi) := by
    rw [setf,hGk]
    simp only [nsub,nadd,nmul,npow]
    rw [Nat.sub_eq_iff_eq_add (by rw [hB]; nlinarith only [Nat.zero_le (M^k*(M*hi)),Nat.zero_le (e*M^k),Nat.zero_le lo]),hB]
    ring
  rw [hs,hB]
  simp only [G,nmod,ndiv,npow]
  rcases lt_trichotomy i k with h | h | h
  · rw [if_neg h.ne]
    obtain ⟨d,rfl⟩ : ∃ d,k = i+1+d := ⟨k-i-1,by omega⟩
    have hi' : 0<M^i := pow_pos M_pos _
    have red (t : ℕ) : (lo+M^(i+1+d)*t)/M^i%M = lo/M^i%M := by
      rw [show M^(i+1+d)*t = M^i*(M*(M^d*t)) by ring,Nat.add_mul_div_left _ _ hi',
        Nat.add_mul_mod_self_left]
    rw [red,red]
  · subst i
    rw [if_pos rfl,Nat.add_mul_div_left _ _ hk,Nat.div_eq_of_lt hlo,zero_add,
      Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt he]
  · rw [if_neg h.ne']
    obtain ⟨d,rfl⟩ : ∃ d,i = k+1+d := ⟨i-k-1,by omega⟩
    have red (t : ℕ) (ht : t<M) : (lo+M^k*(t+M*hi))/M^(k+1+d) = hi/M^d := by
      rw [show M^(k+1+d) = M^k*(M*M^d) by ring,← Nat.div_div_eq_div_mul,← Nat.div_div_eq_div_mul,
        Nat.add_mul_div_left _ _ hk,Nat.div_eq_of_lt hlo,zero_add,
        Nat.add_mul_div_left _ _ M_pos,Nat.div_eq_of_lt ht,zero_add]
    rw [red e he,red g hg]

private lemma Lo.set {y : ℕ → ℚ} {L k e : ℕ} (h : Lo y L) (he : e<M) (hy : (e:ℚ) ≤ y k) :
    Lo y (setf L k e) := by
  intro i hi
  rw [G_setf _ _ _ _ he]
  split_ifs with hh
  · rwa [hh]
  · exact h i hi

private lemma Hi.set {y : ℕ → ℚ} {H k e : ℕ} (h : Hi y H) (he : e<M) (hy : y k ≤ (e:ℚ)) :
    Hi y (setf H k e) := by
  intro i hi
  rw [G_setf _ _ _ _ he]
  split_ifs with hh
  · rwa [hh]
  · exact h i hi

private lemma step_sound {y : ℕ → ℚ} (F : Facts y) {L H : ℕ} (hL : Lo y L) (hH : Hi y H) {s : Step}
    (h : stepOK L H s = true) :
    Lo y (cond s.upper L (setf L s.coord s.endpoint)) ∧
      Hi y (cond s.upper (setf H s.coord s.endpoint) H) := by
  obtain ⟨r,k,up,e⟩ := s
  dsimp only [stepOK] at h ⊢
  cases hk : Nat.ble k 8
  · rw [hk] at h; cases h
  cases he : Nat.blt e M
  · rw [hk,he] at h; cases h
  rw [hk,he,cond_true,cond_true] at h
  have hk' : k<9 := Nat.lt_succ_of_le (Nat.le_of_ble_eq_true hk)
  have he' : e<M := Nat.le_of_ble_eq_true he
  have hg := F.geo r
  have nbound (m : ℕ) : Q9 (fun i => (bit m i:ℚ)*y i) ≤ (mask m (G H):ℚ) := by
    rw [mask,cast_S9]
    refine Q9_le fun i hi => ?_
    rw [nmul,Nat.cast_mul]
    exact mul_le_mul_of_nonneg_left (hH i hi) (Nat.cast_nonneg _)
  have pbound (m : ℕ) : (mask m (G L):ℚ) ≤ Q9 (fun i => (bit m i:ℚ)*y i) := by
    rw [mask,cast_S9]
    refine Q9_le fun i hi => ?_
    rw [nmul,Nat.cast_mul]
    exact mul_le_mul_of_nonneg_left (hL i hi) (Nat.cast_nonneg _)
  cases up
  · refine ⟨hL.set he' ?_,hH⟩
    rw [cond_false] at h
    cases hb : Nat.beq (bit (geoN r) k) 1
    · rw [hb] at h; cases h
    rw [hb,cond_true] at h
    have hb' := Nat.eq_of_beq_eq_true hb
    have hc := Nat.le_of_ble_eq_true h
    simp only [nadd] at hc
    have hc' := Nat.cast_le (α:=ℚ).mpr hc
    push_cast at hc'
    have := Q9_split (fun i => (bit (geoN r) i:ℚ)*y i) (fun i => (bit (geoN r) i:ℚ)*(G H i:ℚ)) k hk'
      (fun i hi _ => mul_le_mul_of_nonneg_left (hH i hi) (Nat.cast_nonneg _))
    have hm : (mask (geoN r) (G H):ℚ) = Q9 (fun i => (bit (geoN r) i:ℚ)*(G H i:ℚ)) := by
      rw [mask,cast_S9]; simp only [nmul,Nat.cast_mul]
    rw [← hm,hb',Nat.cast_one,one_mul,one_mul] at this
    linarith only [hg,this,hc',pbound (geoP r)]
  · refine ⟨hL,hH.set he' ?_⟩
    rw [cond_true] at h
    cases hb : Nat.beq (bit (geoP r) k) 1
    · rw [hb] at h; cases h
    rw [hb,cond_true] at h
    have hb' := Nat.eq_of_beq_eq_true hb
    have hc := Nat.le_of_ble_eq_true h
    simp only [nadd] at hc
    have hc' := Nat.cast_le (α:=ℚ).mpr hc
    push_cast at hc'
    have := Q9_split (fun i => (bit (geoP r) i:ℚ)*(G L i:ℚ)) (fun i => (bit (geoP r) i:ℚ)*y i) k hk'
      (fun i hi _ => mul_le_mul_of_nonneg_left (hL i hi) (Nat.cast_nonneg _))
    have hm : (mask (geoP r) (G L):ℚ) = Q9 (fun i => (bit (geoP r) i:ℚ)*(G L i:ℚ)) := by
      rw [mask,cast_S9]; simp only [nmul,Nat.cast_mul]
    rw [← hm,hb',Nat.cast_one,one_mul,one_mul] at this
    linarith only [hg,this,hc',nbound (geoN r)]

private lemma narrow_sound {y : ℕ → ℚ} (F : Facts y) {k : ℕ → ℕ → Bool}
    (hk : ∀ L H,Lo y L → Hi y H → k L H = true → False) (ss : List Step) {L H : ℕ} (hL : Lo y L)
    (hH : Hi y H) (h : narrowThen k ss L H = true) : False := by
  induction ss generalizing L H with
  | nil => exact hk L H hL hH h
  | cons s ss ih =>
    unfold narrowThen at h
    cases hs : stepOK L H s
    · rw [hs] at h; cases h
    rw [hs,cond_true] at h
    obtain ⟨hL',hH'⟩ := step_sound F hL hH hs
    exact ih hL' hH' h

/-- No model has its masses in the box. -/
private def Closed (L H : ℕ) : Prop := ∀ y : ℕ → ℚ,Facts y → Lo y L → Hi y H → False

private def AllClosed : List (ℕ × ℕ) → Prop
  | [] => True
  | p::ps => Closed p.1 p.2 ∧ AllClosed ps

private lemma known_sound {ks : List (ℕ × ℕ)} (hks : AllClosed ks) {L H n : ℕ}
    (h : isKnown L H ks n = true) : Closed L H := by
  induction ks generalizing n with
  | nil => cases h
  | cons p ps ih =>
    unfold isKnown at h
    cases h0 : Nat.beq n 0
    · rw [h0,cond_false] at h
      exact ih hks.2 h
    · rw [h0,cond_true] at h
      cases h1 : Nat.beq L p.1
      · rw [h1] at h; cases h
      rw [h1,cond_true] at h
      rw [Nat.eq_of_beq_eq_true h1,Nat.eq_of_beq_eq_true h]
      exact hks.1

private lemma check_sound {ks : List (ℕ × ℕ)} (hks : AllClosed ks) (t : Tree) {L H : ℕ}
    (h : check ks t L H = true) : Closed L H := by
  intro y F hL hH
  induction t generalizing L H with
  | leaf c =>
    exact leaf_sound F hL hH c ⟨0,0,rep_zero y,rep_zero y,le_rfl⟩ h
  | narrow ss t ih => exact narrow_sound F (fun L' H' hL' hH' h' => ih h' hL' hH') ss hL hH h
  | split i l r ihl ihr =>
    unfold check at h
    cases hi : Nat.ble i 8
    · rw [hi] at h; cases h
    rw [hi,cond_true] at h
    cases hl : check ks l L (setf H i (mid L H i))
    · rw [hl] at h; cases h
    rw [hl,cond_true] at h
    have hm : mid L H i<M := by
      have h1 := G_lt L i
      have h2 := G_lt H i
      simp only [mid,ndiv,nadd]
      omega
    rcases le_total (y i) (mid L H i:ℚ) with hy | hy
    · exact ihl hl hL (hH.set hm hy)
    · exact ihr h (hL.set hm hy) hH
  | known n => exact known_sound hks h y F hL hH

private lemma closed {t : Tree} {L H : ℕ} (h : check [] t L H = true) : Closed L H :=
  check_sound (ks:=[]) trivial t h
private def box0 : ℕ × ℕ := (15526174039823932009395632669295203637843695778138092559240430408415136719259372617728,16231909223437354666673648494019906742692217790468584792015385548241016211852902727680)
private def data0 : Tree :=
  .split 6
   (.leaf [2365504,2365568,2311168,12728388,12093636,10625348,635462,11260356,10412612,10412868,12728340,74866714,367919330817,317433814741,245501264341,24053352885,4578215341,214830289195,151211085099,51021205851])
   (.narrow [⟨8,0,false,17268736⟩]
    (.split 2
     (.narrow [⟨2,0,false,25395200⟩,⟨2,4,false,41648128⟩,⟨18,6,true,27426816⟩]
      (.leaf [10304,16512,5120,5248,71748,71876,28998,53572,53636,45894,27140,74308,35522,99140,131092,770074,104480,4994594305,3830458069,1289374165,745603501,1493672373,1167706459,347887067,1153442143]))
     (.narrow [⟨16,4,true,43679744⟩,⟨2,0,false,23363584⟩]
      (.split 1
       (.leaf [913472,1896576,74624,420864,72832,4931652,4931780,4968774,4247876,4229508,5653318,559620,9321028,19462,1593986,9898820,14309396,84170778,553676666369,440105991893,81015308757,7947225525,139191189933,177329996213,161621078363,162820743519])
       (.split 3
        (.leaf [882752,1949824,55808,545792,38016,4792388,4792516,4516166,3860804,3142020,1024452,5143366,9871940,2103938,9308996,14448660,84992026,576963442177,458628038357,41823732181,136538294693,186993672629,44599779675,112505684315,189932724575])
        (.leaf [723008,1591424,525312,5095492,2240644,2855108,2343174,1554758,514308,4583748,5095812,3898118,8993348,2380418,993986,8993604,10340372,42768408,60821530,16988192,278440738517,170001662421,63848909237,63848907189,2166006111,126514848095]))))))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok0 : Closed box0.1 box0.2 := closed (t := data0) (by decide +kernel)

private def box1 : ℕ × ℕ := (15526174039823932009395632669320441923782330885274181586843812062782857829177833816064,16231909223437354666565250881331610580603894302703708355103029477460125248273274306560)
private def data1 : Tree :=
  .split 0
   (.narrow [⟨2,2,false,25395200⟩,⟨2,4,false,41648128⟩,⟨16,2,true,27426816⟩,⟨16,4,true,43679744⟩,⟨16,8,true,136118272⟩]
    (.leaf [2176]))
   (.split 2
    (.narrow [⟨2,4,false,41648128⟩]
     (.leaf [925760,1994880,787456,6414404,6414532,2652486,5906756,5906820,2517766,645958,3162628,5907012,3201666,12497732,12496916,73510938,20019232,471803852289,366755194581,125507881429,125836531133,16661467483,125854296407,73555519839]))
    (.narrow [⟨16,4,true,43679744⟩]
     (.split 1
      (.leaf [903232,2003072,371584,267264,4970564,4970692,3834182,4489540,4489604,4315974,8806980,1034882,11137860,14506004,85327898,586358683137,466077122261,26053149141,25328424365,158518542781,121830965677,160799193435,8890455387,195250913623])
      (.split 3
       (.leaf [962624,1990784,252800,455680,56512,5390404,5390532,3051846,5062980,5063044,3380038,8442436,449218,11768644,14522388,85428250,588506166785,467821952725,22831923669,110737031613,165911003565,173625270619,25672607067,186325434711])
       (.leaf [784448,1951872,578560,5507140,5507268,3631366,848198,5507396,5507460,4479750,9048580,938564,926338,2118338,11819844,12609556,74178586,18665504,450798777857,358300286677,154633732565,146774491581,115525583191,91374653783])))))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok1 : Closed box1.1 box1.2 := closed (t := data1) (by decide +kernel)

private def box2 : ℕ × ℕ := (15526174039823932009504030282033976371809289480175147051359549787931469902675924451328,16231909223437354666673648494045145028630852897604673819618598557456901081001492414464)
private def data2 : Tree :=
  .narrow [⟨2,0,false,25395200⟩,⟨2,4,false,41648128⟩,⟨18,6,true,27426816⟩]
   (.leaf [1425472,1734784,1371136,56448,9660484,9660612,7514372,2146628,9660804,10240516,129604,5319364,10791748,10956820,64446490,32745504,45796783617,296038600321,296033347157,184765008341,21549351357,1783079349,16139690327,20950557023])
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok2 : Closed box2.1 box2.2 := closed (t := data2) (by decide +kernel)

private def box3 : ℕ × ℕ := (15526174039823932009504030282033976371809289480175147051359718433083306143445802057728,16231909223437354666673648494045145028628433266750633247007910577176117890219783421952)
private def data3 : Tree :=
  .split 3
   (.split 5
    (.leaf [16448,18560,2944,13312,90180,90308,94532,80324,74244,123588,9478,19782,84804,129044,761882,632518145,4249259585,4244211349,1282474413,1179713973,1843167563,297443675,895349083])
    (.split 6
     (.leaf [14400,16512,2944,11264,79940,94404,78148,31108,47556,17222,88580,113284,17092,74564,24134,7878,129044,761882,498300417,222727809,4245696065,4247631509,1091633581,1504772521,1625252187,844818775,342952375])
     (.narrow [⟨8,0,false,25903104⟩,⟨18,4,true,43171840⟩]
      (.leaf [16448,24704,15360,45124,45252,45380,37252,8644,102916,72324,19718,46470,97092,5638,129044,757786,153632,4245696129,5722091073,1215370685,342950389,1014044087,141625719,1476964703]))))
   (.split 5
    (.split 6
     (.leaf [1294400,2105472,48000,1211392,7270468,7884996,448838,7704900,7704964,629574,9138692,8843972,8602436,13690900,80533530,237862352385,73035845249,219400277569,219395229333,73030796885,154759102165,4108550613,190271521197,62238294441,47015068085,196173848923,85737531735])
     (.narrow [⟨8,0,false,25903104⟩,⟨18,4,true,43171840⟩]
      (.leaf [1361984,2140288,1207296,5431364,5431492,6019396,6019460,2540294,10074628,8780420,2379014,3577222,8559428,12167188,71569434,18487328,515887238721,301400182417,97322126997,104862910901,32756531701,19278135725,28090368437,35843545463,70683527639,74223118687])))
    (.leaf [14400,22656,15360,59460,12420,47300,63812,63876,29446,98820,92804,17798,92996,122900,722970,196640,565409281,4581240385,2567974545,1494232725,812717501,544276981,162595245,350183895,477170103,1073753439]))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok3 : Closed box3.1 box3.2 := closed (t := data3) (by decide +kernel)

private def box4 : ℕ × ℕ := (15526174039823932009504030282033976371809289480175147051359718433083343227773983686656,16231909223437354666673648494045145028628433266750633247007910577176154974547965050880)
private def data4 : Tree :=
  .split 3
   (.split 5
    (.split 6
     (.leaf [14400,20608,13312,75844,75972,8518,67908,63940,17222,84484,6724,90820,90948,137236,806938,2377348609,1497796225,1497796161,1492747925,1492747861,1549565653,1550909869,1448149429,702316875,1834873179,136180063,274790751])
     (.narrow [⟨8,0,false,25903104⟩,⟨18,4,true,43171840⟩]
      (.leaf [14400,20608,13312,57412,57540,26950,53572,53700,107012,94852,17670,38278,84804,122900,720922,182304,5188783681,2967064197,1088016021,74516981,911280565,688980445,911278517,173087067,477170039,537586015])))
    (.leaf [14400,22656,15360,88132,39044,49348,59652,2372,61828,96772,86660,19846,88900,120852,710682,206880,498300417,4581240385,2031103621,1963994773,1014044093,208732661,879128923,752837079,275843511]))
   (.leaf [933952,1941632,922624,8583236,8583300,2562438,6091012,2206020,8296836,584454,3263366,8296964,4741764,8571716,11413524,67139610,27656224,106261870081,154304679553,112831401537,22901960337,196844572309,261201972821,40004291061,85511332317,8324385115,1280826715,92557763031])
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok4 : Closed box4.1 box4.2 := closed (t := data4) (by decide +kernel)

private def box5 : ℕ × ℕ := (15526174039823932009395632669295203637843695778139460729462654335495254505042122113024,16231909223437354666673648494019906742692217790469952962237609475321133997635652222976)
private def data5 : Tree :=
  .split 6
   (.split 0
    (.narrow [⟨2,2,false,25395200⟩,⟨2,4,false,41648128⟩,⟨16,2,true,27426816⟩,⟨16,4,true,43679744⟩,⟨16,8,true,136118272⟩]
     (.leaf [2176]))
    (.split 2
     (.narrow [⟨2,4,false,41648128⟩]
      (.leaf [12352,20608,9216,81988,20612,61636,26950,61700,20804,82308,27398,107076,49794,107332,112660,657434,274464,3652417025,2823825109,2497333717,493257141,352821685,159394135,742402399]))
     (.narrow [⟨16,4,true,43679744⟩]
      (.leaf [12352,20608,9216,77892,77956,33094,78148,78212,33542,111172,111428,116756,688154,262176,3786634753,3025960661,2296611285,833685941,296812981,299663703,844796247]))))
   (.narrow [⟨8,0,false,17268736⟩]
    (.split 2
     (.narrow [⟨2,0,false,25395200⟩,⟨2,4,false,41648128⟩,⟨18,6,true,27426816⟩]
      (.leaf [12352,18560,5120,5248,75844,75972,31046,76100,76164,33542,7046,14852,92740,47810,107332,114708,669722,253984,3652417025,222727697,2958042837,2363115989,426148277,621257141,144712031,885006687]))
     (.narrow [⟨16,4,true,43679744⟩,⟨2,0,false,23363584⟩]
      (.leaf [774208,2021504,574464,6578244,6578308,3903750,6578500,6578564,4756230,1670022,3904004,6578756,1512066,2724546,10480452,11829268,69584922,21925920,351142114817,54715125265,311659626197,213823750613,63983126965,63983124917,2166006111,126716174687]))))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok5 : Closed box5.1 box5.2 := closed (t := data5) (by decide +kernel)

private def box6 : ℕ × ℕ := (15526174039823932009395632669320441923782330885275549757066035989862975614960583311360,16231909223437354666673648494045145028630852897606041989840991129688855107554113421312)
private def data6 : Tree :=
  .split 6
   (.split 0
    (.narrow [⟨2,2,false,25395200⟩,⟨2,4,false,41648128⟩,⟨16,2,true,27426816⟩,⟨16,4,true,43679744⟩,⟨16,8,true,136118272⟩]
     (.leaf [2176]))
    (.split 2
     (.narrow [⟨2,4,false,41648128⟩]
      (.leaf [8256,22656,7168,75844,51332,24772,24838,76100,76164,39686,29574,100868,45698,109380,112660,663578,253984,3115546113,960925201,2958042837,2228898261,812712381,696265047,473966943]))
     (.narrow [⟨16,4,true,43679744⟩]
      (.leaf [737344,2011264,160640,388096,6156356,6156420,3772678,6156612,6156676,4502278,1430406,9929220,1317506,2128578,11473732,12138516,71403546,20869152,387045357057,46863388177,335550381781,175169044949,123621933501,97339081047,76946248023]))))
   (.narrow [⟨8,0,false,17268736⟩]
    (.split 2
     (.narrow [⟨2,0,false,25395200⟩,⟨2,4,false,41648128⟩,⟨18,6,true,27426816⟩]
      (.leaf [10304,24704,11264,104516,20612,16580,104772,104836,19206,56198,104964,27268,9478,9606,105284,104468,610330,352288,1028034113,1624886929,1826213457,833844741,953798293,2564442581]))
     (.narrow [⟨16,4,true,43679744⟩,⟨2,0,false,23363584⟩]
      (.leaf [948288,2314368,904192,8605764,2521220,467204,8139076,8606084,1032966,4576134,8606212,4721284,8786756,11808788,69457946,28682272,122770650625,136051068545,250934316689,285965143633,101020241477,36783065589,96450077149,99000213975,5986906455]))))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok6 : Closed box6.1 box6.2 := closed (t := data6) (by decide +kernel)

private def box7 : ℕ × ℕ := (15526174039823932009395632669295203637843695778138092559240430408415210887915735875584,16231909223437354666673648494019906742692217790468584792015385548241090380509265985536)
private def data7 : Tree :=
  .split 6
   (.split 0
    (.narrow [⟨2,2,false,25395200⟩,⟨2,4,false,41648128⟩,⟨16,2,true,27426816⟩,⟨16,4,true,43679744⟩,⟨16,8,true,136118272⟩]
     (.leaf [2176]))
    (.split 2
     (.narrow [⟨2,4,false,41648128⟩]
      (.leaf [12352,18560,13312,88132,45188,45252,84228,65924,18884,6918,115268,53890,88900,114708,673818,280608,4122179073,3159369429,1759136213,493257141,621257141,564020699,280783199]))
     (.narrow [⟨16,4,true,43679744⟩]
      (.leaf [12352,16512,11264,86084,86148,22790,86276,86404,23302,111172,111428,114708,669722,294944,3585308161,2824634069,2565046741,565250485,229704117,232554839,576360791]))))
   (.narrow [⟨8,0,false,17268736⟩]
    (.split 2
     (.narrow [⟨2,0,false,25395200⟩,⟨2,4,false,41648128⟩,⟨18,6,true,27426816⟩]
      (.leaf [12352,16512,7168,7296,86084,86212,47364,33092,78212,8966,29188,86596,51906,86852,116756,686106,266272,4323505665,3293587157,1490700757,560366005,755474869,417463771,560185695]))
     (.narrow [⟨16,4,true,43679744⟩,⟨2,0,false,23363584⟩]
      (.split 1
       (.leaf [1126464,1906816,855040,273536,9107524,9107588,577926,2032070,6570244,6570372,1209094,11594308,3689090,697026,7779140,12015636,70674458,21901344,389259949569,85518093829,360313552597,93967319509,82303846837,82303844789,83147894235,39608869215])
       (.leaf [919616,2031744,799744,373888,10496004,10496132,2613638,2703620,9386372,10889796,5905090,9386820,11194388,65849370,31285280,303427712513,85648748037,283675229909,234023518677,24657332661,24657330613,28603015643,14044270043])))))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok7 : Closed box7.1 box7.2 := closed (t := data7) (by decide +kernel)

private def box8 : ℕ × ℕ := (15526174039823932009395632669320441923782330885274181586843812062782931997834197073920,16231909223437354666673648494045145028630852897604673819618767202608811490427727183872)
private def data8 : Tree :=
  .split 6
   (.split 0
    (.narrow [⟨2,2,false,25395200⟩,⟨2,4,false,41648128⟩,⟨16,2,true,27426816⟩,⟨16,4,true,43679744⟩,⟨16,8,true,136118272⟩]
     (.leaf [2176]))
    (.split 2
     (.narrow [⟨2,4,false,41648128⟩]
      (.leaf [8256,18560,9216,77892,61572,16580,20742,30980,78212,21254,82436,16964,45698,121668,120852,706586,262176,4256396801,3293587157,1960462805,879826365,897591639,541075807]))
     (.narrow [⟨16,4,true,43679744⟩]
      (.leaf [792640,1849472,627712,6281284,3172484,3109060,3881222,242054,6281476,6281604,3758854,6568452,3473988,2515586,1006274,11580228,12240916,72009754,21295136,418854958593,7940247045,337630756565,178860032469,123152171453,96936427863,76677812567]))))
   (.narrow [⟨8,0,false,17268736⟩]
    (.split 2
     (.narrow [⟨2,0,false,25395200⟩,⟨2,4,false,41648128⟩,⟨18,6,true,27426816⟩]
      (.leaf [1097792,1794176,990208,11392,8773700,8773764,3291396,8452484,8544772,4229764,2299142,8774468,12169236,71579674,28653600,398782271041,87874041361,398775144069,67886502357,33928230325,50215899613,10562795867,104577425879,6723477855]))
     (.narrow [⟨16,4,true,43679744⟩,⟨2,0,false,23363584⟩]
      (.leaf [962624,1857664,961536,3940356,4911172,8851588,1802630,4077828,8851844,7094788,1757764,4911748,46342,8852292,11966484,70385690,29503520,152492740161,101161596433,162223525521,18409229905,229929242245,221205089861,102087221725,32890749429,96248750551]))))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok8 : Closed box8.1 box8.2 := closed (t := data8) (by decide +kernel)

private def box9 : ℕ × ℕ := (15526174039823932009395632669295203637843695778139460729462654335495328673698485370880,16231909223437354666673648494045145028630852897606041989840991129688929276210476679168)
private def data9 : Tree :=
  .split 5
   (.split 6
    (.split 0
     (.narrow [⟨2,2,false,25395200⟩,⟨2,4,false,41648128⟩,⟨16,2,true,27426816⟩,⟨16,4,true,43679744⟩,⟨16,8,true,136118272⟩]
      (.leaf [2176]))
     (.split 2
      (.narrow [⟨2,4,false,41648128⟩]
       (.leaf [10304,22656,9216,100420,100484,100612,100740,19206,35718,100932,62082,101188,100372,589850,340000,2041804289,1162251793,2286954197,3034204629]))
      (.narrow [⟨16,4,true,43679744⟩]
       (.leaf [8256,22656,7168,100420,61572,10502,29062,100612,100740,21254,50054,100932,55938,2754,101188,100372,585754,337952,1840477697,692489745,953798165,2220654293,2967699925]))))
    (.narrow [⟨8,0,false,17268736⟩]
     (.leaf [1278016,1699968,881664,392320,595972,9824324,10299524,10299652,121350,9824644,596420,10289668,131652,10300036,10419012,10461204,61540378,30871584,283295053377,232203816597,297978941845,3172585949,2174632413])))
   (.leaf [958528,2316416,900096,10602564,10602628,622854,1829254,10602756,10602884,770822,2118534,8151556,2452036,1348228,10603332,10602516,62367770,31182880,247391811201,9483750929,21556219413,38400544405,233143340629,141615288661,166110024149])
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok9 : Closed box9.1 box9.2 := closed (t := data9) (by decide +kernel)

private def box10 : ℕ × ℕ := (15526174039823932009395632669295203637849917686048482603096619060209941184084211990528,16231909223437354666571627211491230254023466716196508132166026230734259835068591570944)
private def data10 : Tree :=
  .split 5
   (.leaf [1749056,770176,506880,1141888,7161924,7162052,10287428,6820228,4407812,4497988,3468294,7162692,10815508,48930840,63627290,354411607765,119729619373,68325468597,217381931307,17406495067,84583082327])
   (.split 0
    (.narrow [⟨2,2,false,8126464⟩,⟨2,4,false,58916864⟩,⟨16,2,true,10158080⟩,⟨16,4,true,60948480⟩,⟨16,8,true,136118272⟩,⟨18,6,true,10158080⟩,⟨1,1,false,7110656⟩,⟨1,3,false,7110656⟩,⟨1,5,false,24379392⟩]
     (.leaf [2176]))
    (.split 2
     (.narrow [⟨2,4,false,57901056⟩,⟨18,6,true,11173888⟩]
      (.leaf [12352,14464,7168,7296,102468,102596,74052,74116,29510,102916,47746,103236,116756,684058,237600,3786634753,2958851797,2363720149,275841469,555387317,216139179,893393243,211818847]))
     (.narrow [⟨16,4,true,59932672⟩]
      (.leaf [12352,16512,9216,5248,90180,90308,72004,72068,19206,107012,37506,105284,120852,706586,243744,4189287937,3294396117,1893958101,544276925,633596341,626739547,480438623]))))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok10 : Closed box10.1 box10.2 := closed (t := data10) (by decide +kernel)

private def box11 : ℕ × ℕ := (15526174039823932009395632669295203637849917686049850773318842987290058969866961485824,16231909223437354666571627211491230254023466716197876302388250157814377620851341066240)
private def data11 : Tree :=
  .split 5
   (.split 0
    (.narrow [⟨2,2,false,8126464⟩,⟨2,4,false,58916864⟩,⟨16,2,true,10158080⟩,⟨16,4,true,60948480⟩,⟨16,8,true,136118272⟩,⟨18,6,true,10158080⟩,⟨1,1,false,7110656⟩,⟨1,3,false,24379392⟩,⟨1,5,false,7110656⟩]
     (.leaf [2176]))
    (.split 2
     (.narrow [⟨2,4,false,57901056⟩,⟨18,6,true,11173888⟩]
      (.leaf [18496,18560,9216,9344,106564,106692,106820,106884,18948,88644,107332,106516,628762,358432,3048437249,2354872021,3169026517]))
     (.narrow [⟨16,4,true,59932672⟩]
      (.leaf [14400,14464,7168,7296,102468,102596,102660,102788,8966,17286,80388,23108,60098,103236,102420,602138,350240,2511566337,558272017,2287763157,3034808789]))))
   (.split 0
    (.narrow [⟨2,2,false,8126464⟩,⟨2,4,false,58916864⟩,⟨16,2,true,10158080⟩,⟨16,4,true,60948480⟩,⟨16,8,true,136118272⟩,⟨18,6,true,10158080⟩]
     (.leaf [2176]))
    (.split 2
     (.narrow [⟨2,4,false,57901056⟩,⟨18,6,true,11173888⟩]
      (.leaf [10304,22656,7168,5248,98372,98500,98628,98692,21254,48006,98820,57986,7430,17798,99140,98324,579610,331808,1773368833,1028034065,551145041,2220654293,2900591061]))
     (.narrow [⟨16,4,true,59932672⟩]
      (.leaf [10304,14464,7168,5248,102468,63620,102660,102788,23302,43910,102916,60034,103236,102420,602138,350240,1840477697,1430687249,2287763157,3034808789]))))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok11 : Closed box11.1 box11.2 := closed (t := data11) (by decide +kernel)

private def box12 : ℕ × ℕ := (15526174039823932009395632669295203637849917686048482603096619060210015352740575248384,16231909223437354666571627211491230254023466716196508132166026230734334003724954828800)
private def data12 : Tree :=
  .split 5
   (.split 0
    (.narrow [⟨2,2,false,8126464⟩,⟨2,4,false,58916864⟩,⟨16,2,true,10158080⟩,⟨16,4,true,60948480⟩,⟨16,8,true,136118272⟩,⟨18,6,true,10158080⟩,⟨1,1,false,24379392⟩,⟨1,3,false,7110656⟩,⟨1,5,false,7110656⟩]
     (.leaf [2176]))
    (.split 2
     (.narrow [⟨2,4,false,57901056⟩,⟨18,6,true,11173888⟩]
      (.leaf [1273920,1407104,289792,986240,7723076,7723204,7723332,7723396,8944132,8633026,7723844,11958292,70346778,25960480,476434363905,378634272469,37193220565,41178454421,120149551581,120134130135,18659977695]))
     (.narrow [⟨16,4,true,59932672⟩]
      (.leaf [1312832,1499264,668672,646272,10100804,10100932,9060612,9060740,1041158,5073412,5028420,1393282,4479682,10101572,10930196,64292890,30978080,332888503809,264616312533,263350092245,11827476917,22288787893,32716859739,15674615259,8289358175]))))
   (.split 0
    (.narrow [⟨2,2,false,8126464⟩,⟨2,4,false,58916864⟩,⟨16,2,true,10158080⟩,⟨16,4,true,60948480⟩,⟨16,8,true,136118272⟩,⟨18,6,true,10158080⟩]
     (.leaf [2176]))
    (.split 2
     (.narrow [⟨2,4,false,57901056⟩,⟨18,6,true,11173888⟩]
      (.leaf [14400,18560,9216,7296,96324,96452,80260,96772,84610,97092,116756,688154,323616,4055070209,3227287253,1759740373,969759189,712307165]))
     (.narrow [⟨16,4,true,59932672⟩]
      (.leaf [14400,18560,9216,7296,98372,2180,96452,6404,92548,6918,113156,57986,99140,116756,684058,317472,3786634753,2958851797,2363720149,410059197,298052021,356109787,224792919]))))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok12 : Closed box12.1 box12.2 := closed (t := data12) (by decide +kernel)

private def box13 : ℕ × ℕ := (15526174039823932009395632669295203637849917686049850773318842987290133138523324743680,16231909223437354666571627211491230254023466716197876302388250157814451789507704324096)
private def data13 : Tree :=
  .split 5
   (.split 0
    (.narrow [⟨2,2,false,8126464⟩,⟨2,4,false,58916864⟩,⟨16,2,true,10158080⟩,⟨16,4,true,60948480⟩,⟨16,8,true,136118272⟩,⟨18,6,true,10158080⟩]
     (.leaf [2176]))
    (.split 2
     (.narrow [⟨2,4,false,57901056⟩,⟨18,6,true,11173888⟩]
      (.leaf [10304,16512,7168,3200,79940,16580,16644,62022,80260,19206,35718,80388,100994,80708,116756,690202,266272,4055070209,1162251793,3831267029,2037950941,536882655,741911007]))
     (.narrow [⟨16,4,true,59932672⟩]
      (.leaf [10304,18560,9216,3200,100420,98436,98564,2566,100740,19206,35718,59908,41540,60034,101188,100372,593946,342048,2041804289,1162251793,2287763157,2900591061,89162205]))))
   (.leaf [12352,22656,13312,98372,80068,80132,18950,98692,2950,98820,80516,3462,99140,110612,651290,290848,3451090433,81382993,2825719381,2163069269,628664797,406366687])
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok13 : Closed box13.1 box13.2 := closed (t := data13) (by decide +kernel)

private def box14 : ℕ × ℕ := (15526174039823932009395632669345680209721657315511425063764281510813766610267637022720,16231909223437354666673648494095621600514345019788610088904242903822440388907550343168)
private def data14 : Tree :=
  .narrow [⟨2,2,false,15237120⟩,⟨2,4,false,49774592⟩,⟨8,6,true,17268736⟩,⟨16,2,true,19300352⟩,⟨16,4,true,53837824⟩,⟨16,8,true,138149888⟩]
   (.leaf [2176])
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok14 : Closed box14.1 box14.2 := closed (t := data14) (by decide +kernel)

private def box15 : ℕ × ℕ := (15526174039823932009395632669345680209721657315511425063764281510813766610267654291456,16231909223437354666673648494070383314575709912652521061300542697501176655545208078336)
private def data15 : Tree :=
  .narrow [⟨2,4,false,49774592⟩,⟨18,6,true,19300352⟩]
   (.split 3
    (.split 4
     (.narrow [⟨2,0,false,24887296⟩,⟨2,2,false,7618560⟩,⟨19,5,true,44187648⟩]
      (.leaf [16448,22656,5120,17600,71748,71876,72004,72068,109060,45698,114054,72516,108564,643098,239648,2243130881,3705261633,3159574229,1222408661,544758205,700490205,711190965]))
     (.narrow [⟨16,2,true,9650176⟩,⟨18,6,true,9650176⟩,⟨2,0,false,22855680⟩,⟨19,5,true,46219264⟩]
      (.leaf [16448,16512,3072,17600,94276,94404,94532,94596,94724,53890,38150,112006,95044,94228,548890,313376,833844737,3638152769,2086641365,2766526933])))
    (.leaf [20544,22656,7168,15552,84036,84164,110916,115076,2822,115204,3206,113284,13124,114708,673818,258080,2645784193,150438177,1156436305,431191685,2557283925,2095960405,909227183,154459551]))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok15 : Closed box15.1 box15.2 := closed (t := data15) (by decide +kernel)

private def box16 : ℕ × ℕ := (15526174039823932009395632669345680209721657315511425063764600062767235065055189368832,16231909223437354666673648494070383314575709912652521061300861249454645110332743155712)
private def data16 : Tree :=
  .narrow [⟨16,4,true,51806208⟩]
   (.split 3
    (.split 6
     (.split 0
      (.narrow [⟨2,2,false,23871488⟩,⟨2,4,false,41140224⟩,⟨16,2,true,27934720⟩,⟨16,4,true,45203456⟩,⟨16,8,true,138149888⟩]
       (.leaf [2176]))
      (.narrow [⟨19,5,true,43171840⟩]
       (.split 1
        (.split 2
         (.narrow [⟨2,4,false,41140224⟩]
          (.leaf [16448,12416,7168,11456,104516,104644,96580,96644,8966,96772,41604,8900,30086,105284,104468,616474,327712,3772370497,2841570965,1692477909,240819637,280371547]))
         (.narrow [⟨16,4,true,43171840⟩]
          (.leaf [1505344,1190016,123584,707584,675008,8695876,8696004,1794374,8464708,8378756,2026310,8313348,6478468,11230020,11229204,66052122,28911648,56467092993,343209004609,343217729173,70479063509,85168556533,4984576331,25799421275,11104057687,53793065303])))
        (.split 2
         (.narrow [⟨2,4,false,41140224⟩]
          (.leaf [1562688,1415296,713728,847040,10502212,10502340,57670,9607492,9607556,895750,9607684,2089604,2642628,2483590,10502980,10502164,61777946,32847904,5867009537,364146970177,1897337157,282819751573,172283210197,16951335381,29345503579]))
         (.narrow [⟨16,4,true,43171840⟩]
          (.leaf [1613888,1304704,916480,697536,10238020,5978244,4260036,1247492,8991044,9054596,8120836,1180292,5317316,11154244,11153428,65611802,28241952,54856480257,333612437057,333621161621,90813049301,61814671861,69409085771,9426336087,20708395351]))))))
     (.split 0
      (.narrow [⟨2,2,false,23871488⟩,⟨2,4,false,41140224⟩,⟨8,6,true,25903104⟩,⟨16,2,true,27934720⟩,⟨16,4,true,45203456⟩,⟨16,8,true,138149888⟩]
       (.leaf [2176]))
      (.narrow [⟨19,5,true,43171840⟩]
       (.leaf [1353792,2234496,967680,171200,4485188,987332,987460,4485508,9812484,13126276,1641862,8071940,5111302,3028614,14022676,82489370,880672,558769802881,513262865985,256239534525,76855703907,61219334499,56389339575,146968423775]))))
    (.leaf [1759296,1656960,881664,881856,10348612,10348740,10348868,10348932,10349060,10349188,10349380,10348564,60878874,31363104,277657908737,227573304917,300394860885]))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok16 : Closed box16.1 box16.2 := closed (t := data16) (by decide +kernel)

private def box17 : ℕ × ℕ := (15526174039823932009395632669345680209721657315511425063764281510813840778924017549312,16231909223437354666673648494070383314575709912652521061300861249454719278989106413568)
private def data17 : Tree :=
  .split 2
   (.narrow [⟨2,4,false,49774592⟩,⟨18,6,true,19300352⟩]
    (.leaf [1368128,1548416,685056,685248,11014212,864388,10152132,432452,11014532,11014660,11014788,10152708,11014164,64794650,32880672,295508866561,242203037253,319722213701]))
   (.narrow [⟨16,4,true,51806208⟩]
    (.leaf [1470528,1515648,883712,588992,10387524,6924420,3463364,6924548,3463492,10387844,10387972,10388100,6925060,3464004,10387476,61098010,31475744,278664541825,228378611269,301468602693]))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok17 : Closed box17.1 box17.2 := closed (t := data17) (by decide +kernel)

private def box18 : ℕ × ℕ := (15526174039823932009395632669295203637843695778140828899684578448972107862789528223744,16231909223437354666673648494045145028630852897608778330285438983849164847775975669760)
private def data18 : Tree :=
  .narrow [⟨2,0,false,16252928⟩,⟨2,2,false,16252928⟩]
   (.split 1
    (.split 3
     (.split 5
      (.split 6
       (.split 0
        (.narrow [⟨2,2,false,25395200⟩,⟨2,4,false,41648128⟩,⟨16,2,true,27426816⟩,⟨16,4,true,43679744⟩,⟨16,8,true,136118272⟩]
         (.leaf [2176]))
        (.leaf [716864,3295360,693248,8149060,661764,10017092,596486,11272580,8360838,795140,7635524,7092866,8428356,11272212,66304026,26546208,204710573569,273952656913,294818127573,183626891733,93175480813,30159030743]))
       (.narrow [⟨8,0,false,17268736⟩]
        (.leaf [4160,32896,5120,47172,125188,125316,84870,47620,6788,47940,135188,790554,141344,2108913153,1826213393,1296050449,3832352401,692070737,968062469,544018133,2578514413,689557975,496912855])))
      (.leaf [6208,34944,7168,81988,28932,88388,115076,84870,88580,82756,118804,700442,256032,1490669201,3161263697,1559089489,2444457605,1289342485,485347669,967901677,286904791,161368535]))
     (.narrow [⟨9,5,true,33521664⟩,⟨17,5,true,17268736⟩]
      (.leaf [12352,67712,53508,84292,53636,84420,234246,137236,811034,12162289937,4496305647])))
    (.narrow [⟨15,3,true,51806208⟩]
     (.leaf [792640,2560128,9877572,8648836,4915462,8648964,1229318,9877956,6286086,4027270,9861636,9282372,10313748,60672026,29001760,46669198977,112637212225,131950300817,184623631893,206845104405,206241124821,32499159517,22105965021,603991531])))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok18 : Closed box18.1 box18.2 := closed (t := data18) (by decide +kernel)

private def box19 : ℕ × ℕ := (15526174039823932009395632669295203637849917686051218943541066914370176755649696759808,16231909223437354666673648494045145028637074805519168374141927449247233740636144205824)
private def data19 : Tree :=
  .narrow [⟨16,2,true,18284544⟩,⟨18,6,true,18284544⟩,⟨2,0,false,14221312⟩]
   (.split 1
    (.split 3
     (.split 5
      (.split 0
       (.narrow [⟨2,2,false,8126464⟩,⟨2,4,false,58916864⟩,⟨16,2,true,10158080⟩,⟨16,4,true,60948480⟩,⟨16,8,true,136118272⟩,⟨18,6,true,10158080⟩]
        (.leaf [2176]))
       (.leaf [800832,3010688,801792,8169540,8669508,2454022,352902,11125124,8692614,8169988,7260802,8170308,11280404,66351130,25931808,207462036993,284824292881,309381560021,115847543253,11293218285,39807732189,90692452845,40600874463]))
      (.leaf [22592,36992,51524,119172,183046,17286,119300,25734,177414,118804,704538,12320,2163386657,148491793,6860689745,1215106769,552456657,416927381,1677733295,909636703,234851551,1207971295]))
     (.narrow [⟨17,5,true,17268736⟩]
      (.leaf [6208,63616,133380,133508,242438,139284,819226,12296507665,2080386543,2486740463])))
    (.narrow [⟨15,3,true,51806208⟩]
     (.leaf [6208,34944,7168,49220,22660,100612,4420,27142,131460,99206,33284,49988,131092,768026,143392,2712892929,148491793,1900030225,2161757777,4302114453,2712732141,872426975])))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok19 : Closed box19.1 box19.2 := closed (t := data19) (by decide +kernel)

private def box20 : ℕ × ℕ := (15526174039823932009395632669295203637832634608519621370162565982455575613492133101568,16231909223437354666673648494045145028625322312796806395302527375464249392132046422016)
private def data20 : Tree :=
  .narrow [⟨2,2,false,49774592⟩,⟨2,4,false,15237120⟩,⟨8,6,true,17268736⟩,⟨16,2,true,53837824⟩,⟨16,4,true,19300352⟩,⟨16,8,true,138149888⟩]
   (.leaf [2176])
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok20 : Closed box20.1 box20.2 := closed (t := data20) (by decide +kernel)

private def box21 : ℕ × ℕ := (15526174039823932009395632669295203637837819531778279740042973036953966357542290817024,16231909223437354666673648494019906742686687205659349197476603242062867872986954661888)
private def data21 : Tree :=
  .split 6
   (.leaf [22592,22656,19328,19456,114756,43204,43332,76294,115140,105028,105284,129044,759834,4860376577,4237145813,2825978285,431030697,431034699,81924395,81923371,2825982299])
   (.split 4
    (.narrow [⟨2,0,false,24887296⟩,⟨2,2,false,42156032⟩,⟨14,0,true,26918912⟩,⟨14,2,true,44187648⟩,⟨14,8,true,136118272⟩]
     (.leaf [2176]))
    (.narrow [⟨16,2,true,44187648⟩,⟨2,0,false,22855680⟩]
     (.split 1
      (.leaf [1099840,1708160,457216,732032,263168,6086724,6086788,1683782,6086916,6087108,1684294,11952708,400066,7770948,14516244,85393434,595082835457,475673894613,24241112493,183751475629,183717063093,30686648667,168796688731,68257124703])
      (.split 3
       (.leaf [952384,1839232,317952,410496,435200,5965892,5965956,2130182,4768004,5059012,3038022,11158084,1229506,8096580,14557204,85635098,596760557057,477016071893,20499552693,165798435237,179422095797,59553945947,135990939995,110065946975])
       (.leaf [548928,2058368,127872,496640,9062468,9062532,4100358,8040838,9062660,9062852,4408070,8555398,9062980,5223106,9063236,9062420,53307418,30461984,39354332673,16869299729,263490801173,201131531989,266974124501])))))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok21 : Closed box21.1 box21.2 := closed (t := data21) (by decide +kernel)

private def box22 : ℕ × ℕ := (15526174039823932009395632669320441923777145962015523216963742298588139566667437408256,16231909223437354666565250881331610580598363717894472760564247171281976909407326240768)
private def data22 : Tree :=
  .split 0
   (.narrow [⟨2,2,false,41140224⟩,⟨2,4,false,23871488⟩,⟨16,2,true,45203456⟩,⟨16,4,true,27934720⟩,⟨16,8,true,138149888⟩]
    (.leaf [2176]))
   (.narrow [⟨14,2,true,43171840⟩,⟨2,4,false,23871488⟩]
    (.leaf [931904,2050176,289472,734080,771072,5881924,5881988,3197190,5882116,5882308,2941702,256838,9079364,3039874,12483396,12482580,73424922,20105248,464488986113,367225571029,118998772181,127245817277,96205869399,120223068503]))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok22 : Closed box22.1 box22.2 := closed (t := data22) (by decide +kernel)

private def box23 : ℕ × ℕ := (15526174039823932009504030282033976371804104556916488681479480023736751640165527027712,16231909223437354666673648494045145028625322312795438225079984896430588982905415860224)
private def data23 : Tree :=
  .split 0
   (.narrow [⟨2,2,false,41140224⟩,⟨2,4,false,23871488⟩,⟨8,6,true,25903104⟩,⟨16,2,true,45203456⟩,⟨16,4,true,27934720⟩,⟨16,8,true,138149888⟩]
    (.leaf [2176]))
   (.narrow [⟨14,2,true,43171840⟩,⟨2,4,false,23871488⟩]
    (.split 1
     (.split 3
      (.split 5
       (.leaf [16448,14464,7040,9216,81988,82116,102660,82372,76356,125636,21766,82756,126996,55320,747546,229864961,4182150721,4176897685,1282474413,2108756299,85006683,554766683,76987831,1213893047])
       (.narrow [⟨11,4,false,25903104⟩]
        (.leaf [1925184,1759360,983936,1027072,8327236,8616132,10737924,8362436,8092228,12382916,8616772,12673044,74543130,5640224,66197878273,415287488065,415289228949,40205615549,80280093101,29354951081,189137463627,10822424923,30339562935,34293047671,36454433207])))
      (.split 5
       (.leaf [1728576,2308224,1373056,1104896,7315524,7315588,463110,287046,7418116,7418308,645894,11563588,8764100,8063812,11737108,69038106,25008160,59554100737,384622300737,384617047701,22987015597,32219664861,59935621597,116270268853,29803747679])
       (.narrow [⟨11,4,false,25903104⟩]
        (.leaf [20544,28800,17280,17408,61444,10308,71812,71940,61892,21254,92740,14980,82628,92996,120852,714778,163872,900953601,3977260609,1561341585,2433756821,812712413,812712381,829991243,701405527,671100343]))))
     (.split 3
      (.split 5
       (.leaf [1720384,2308224,1203072,1274880,7379012,7379076,692486,7379204,7379396,637702,56134,11551300,8684228,8072004,11724820,68968474,25227296,59486991873,384219647553,384214394517,21312999861,32219664861,62552867293,115464962485,27589155167])
       (.narrow [⟨11,4,false,25903104⟩]
        (.leaf [16448,24704,11136,17408,77892,77956,8454,18822,78084,53700,78404,121476,99140,126996,745498,69664,1035171329,3578171009,621817477,4175023685,208732637,1215365565,1903733067,701405527,67120567,618299831])))
      (.leaf [8256,22656,7040,7168,81988,82052,10502,47494,82180,82372,11014,45958,82500,43652,82756,110612,651290,276512,1236497921,1028034177,1095142977,84946565,2564411029,2564410965,946934237,487653877,756093399]))))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok23 : Closed box23.1 box23.2 := closed (t := data23) (by decide +kernel)

private def box24 : ℕ × ℕ := (15526174039823932009395632669295203637837819531779647910265196964034084143325040312320,16231909223437354666673648494045145028625322312796806395302208823510706768688165355520)
private def data24 : Tree :=
  .split 5
   (.split 6
    (.split 4
     (.narrow [⟨2,0,false,24887296⟩,⟨2,2,false,42156032⟩,⟨14,0,true,26918912⟩,⟨14,2,true,44187648⟩,⟨14,8,true,136118272⟩]
      (.leaf [2176]))
     (.narrow [⟨16,2,true,44187648⟩,⟨2,0,false,22855680⟩]
      (.leaf [18496,14464,13184,7168,106564,106628,106756,106948,107076,107332,106516,628762,360480,2981328385,2355076821,3169180117])))
    (.split 4
     (.narrow [⟨2,0,false,24887296⟩,⟨2,2,false,42156032⟩,⟨14,0,true,26918912⟩,⟨14,2,true,44187648⟩,⟨14,8,true,136118272⟩]
      (.leaf [2176]))
     (.narrow [⟨16,2,true,44187648⟩,⟨2,0,false,22855680⟩]
      (.leaf [755776,2324608,861056,7458948,332038,9574660,9574852,4713222,8592262,10492484,586370,5118658,9907012,10592276,62304282,32186400,107939591681,281543085585,255019949781,256572250581,30096120245,22483984855,10879045983]))))
   (.narrow [⟨11,4,false,17268736⟩]
    (.split 6
     (.split 0
      (.narrow [⟨2,2,false,41140224⟩,⟨2,4,false,23871488⟩,⟨16,2,true,45203456⟩,⟨16,4,true,27934720⟩,⟨16,8,true,138149888⟩]
       (.leaf [2176]))
      (.narrow [⟨14,2,true,43171840⟩,⟨2,4,false,23871488⟩]
       (.leaf [766016,2236544,1049472,4489220,6342788,2832646,6342916,6343108,3851014,1997702,9175620,344706,3015362,12190532,12189716,71700506,21686304,394360223233,65452543505,350515463893,139064322517,112683193789,85200015703,106465751383])))
     (.split 0
      (.narrow [⟨2,2,false,41140224⟩,⟨2,4,false,23871488⟩,⟨8,6,true,25903104⟩,⟨16,2,true,45203456⟩,⟨16,4,true,27934720⟩,⟨16,8,true,138149888⟩]
       (.leaf [2176]))
      (.narrow [⟨14,2,true,43171840⟩,⟨2,4,false,23871488⟩]
       (.leaf [10304,22656,11136,3072,30724,86148,86276,86468,11014,48006,86596,45700,86852,116756,688154,292896,1162251841,2497302161,2698628689,1236497925,1162251909,215600789,1014043101,487653877,823202263])))))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok24 : Closed box24.1 box24.2 := closed (t := data24) (by decide +kernel)

private def box25 : ℕ × ℕ := (15526174039823932009395632669295203637837819531778279740042973036954040526198654074880,16231909223437354666673648494045145028625322312795438225079984896430663151561779118080)
private def data25 : Tree :=
  .split 5
   (.split 6
    (.split 4
     (.narrow [⟨2,0,false,24887296⟩,⟨2,2,false,42156032⟩,⟨14,0,true,26918912⟩,⟨14,2,true,44187648⟩,⟨14,8,true,136118272⟩]
      (.leaf [2176]))
     (.narrow [⟨16,2,true,44187648⟩,⟨2,0,false,22855680⟩]
      (.leaf [18496,14464,7040,13312,106564,106628,106756,106948,107076,107332,106516,628762,360480,2981328385,2355076821,3169180117])))
    (.split 4
     (.narrow [⟨2,0,false,24887296⟩,⟨2,2,false,42156032⟩,⟨14,0,true,26918912⟩,⟨14,2,true,44187648⟩,⟨14,8,true,136118272⟩]
      (.leaf [2176]))
     (.narrow [⟨16,2,true,44187648⟩,⟨2,0,false,22855680⟩]
      (.split 1
       (.leaf [577600,2773120,814080,10309700,10309764,2627846,12888454,2203908,2204100,4164358,6365764,6247106,6366020,12234772,71972890,7403552,184846349825,422337482245,400914620117,84454300085,75437789685,52049471925,139558197595,126203531611])
       (.leaf [8256,34944,7168,104516,104580,41222,96646,115142,12740,55876,90818,56132,104468,620570,188448,6930050565,3428818645,1342189045,1618022875])))))
   (.narrow [⟨11,4,false,17268736⟩]
    (.split 6
     (.split 0
      (.narrow [⟨2,2,false,41140224⟩,⟨2,4,false,23871488⟩,⟨16,2,true,45203456⟩,⟨16,4,true,27934720⟩,⟨16,8,true,138149888⟩]
       (.leaf [2176]))
      (.narrow [⟨14,2,true,43171840⟩,⟨2,4,false,23871488⟩]
       (.leaf [763968,2310272,852992,9459780,9459844,4825350,8778118,7366916,348934,9808452,5102210,643778,10451780,10543124,62023706,32342048,108879115777,287649992197,256495945429,253149391317,24093846005,11415912893,32511783255])))
     (.split 0
      (.narrow [⟨2,2,false,41140224⟩,⟨2,4,false,23871488⟩,⟨8,6,true,25903104⟩,⟨16,2,true,45203456⟩,⟨16,4,true,27934720⟩,⟨16,8,true,138149888⟩]
       (.leaf [2176]))
      (.narrow [⟨14,2,true,43171840⟩,⟨2,4,false,23871488⟩]
       (.leaf [8256,22656,11264,86084,86148,12550,51590,86276,33156,86596,45700,86852,116756,686106,290848,1303606785,1095143041,1095142977,2765737605,2765737541,1014043101,487653877,823202263])))))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok25 : Closed box25.1 box25.2 := closed (t := data25) (by decide +kernel)

private def box26 : ℕ × ℕ := (15526174039823932009395632669295203637837819531779647910265196964034158311981403570176,16231909223437354666673648494045145028625322312796806395302208823510780937344528613376)
private def data26 : Tree :=
  .split 5
   (.split 6
    (.leaf [704576,2252928,201600,220160,9613380,8554628,2355462,6773126,8554756,1059334,9613764,2202374,6472582,9613892,2650754,2650818,9614148,9717780,57157658,28698656,141896676865,9886404101,212078284309,223012042453,231006046677,19066327517,19066323421])
    (.leaf [845888,2476160,107392,547840,9947204,9736324,2140422,6158726,9736452,209414,9947588,2001670,5886854,9947716,9947972,9967636,58630170,29691936,167934916097,9013988933,222137486997,32362058133,192885149269,248922362325,3765506525,3765502429]))
   (.narrow [⟨11,4,false,17268736⟩]
    (.leaf [8256,22656,7040,96324,88196,20742,59782,88324,6662,96708,21254,60294,96836,70276,70404,27460,96276,565274,288800,766735873,968062593,1960431253,2221739605,1894633813,686674389,141627869,141623773]))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok26 : Closed box26.1 box26.2 := closed (t := data26) (by decide +kernel)

private def box27 : ℕ × ℕ := (15526174039823932009395632669295203637832634608522357710607013836615811185057632092160,16231909223437354666673648494045145028625322312799542735746975229624484963697562681344)
private def data27 : Tree :=
  .split 0
   (.narrow [⟨2,2,false,49774592⟩,⟨2,4,false,15237120⟩,⟨8,6,true,17268736⟩,⟨16,2,true,53837824⟩,⟨16,4,true,19300352⟩,⟨16,8,true,138149888⟩]
    (.leaf [2176]))
   (.narrow [⟨14,2,true,51806208⟩,⟨2,4,false,15237120⟩]
    (.split 1
     (.split 3
      (.split 5
       (.leaf [362560,3815552,1532800,7133444,4336134,11469252,12456838,7234116,2978434,5956290,7234372,11468820,67469338,21594144,226319627777,408170384913,375818925781,132346085853,138809508333,21560873431])
       (.narrow [⟨11,4,false,17268736⟩]
        (.leaf [4160,41088,13184,45124,6276,110852,4614,125380,129926,55876,21124,45892,124948,739354,135200,2444457473,1624886801,1094723857,4100787793,2094648981,2377187821,1092669911])))
      (.narrow [⟨17,5,true,17268736⟩]
       (.leaf [12352,69760,7040,137476,137668,234246,137236,808986,12162289937,4496305647])))
     (.narrow [⟨15,3,true,51806208⟩]
      (.leaf [4160,43136,88132,22660,241926,28932,64006,92612,236294,98324,575514,190496,8672629013,946934237,1282474461,229704173,738209259]))))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok27 : Closed box27.1 box27.2 := closed (t := data27) (by decide +kernel)

private def box28 : ℕ × ℕ := (15526174039823932009395632669295203637843695778138092559240130594812020628536755748864,16231909223437354666673648494045145028630852897606041989840991129689077613523203194880)
private def data28 : Tree :=
  .narrow [⟨2,0,false,16252928⟩,⟨2,2,false,16252928⟩]
   (.split 1
    (.split 3
     (.split 5
      (.split 6
       (.split 0
        (.narrow [⟨2,2,false,25395200⟩,⟨2,4,false,41648128⟩,⟨16,2,true,27426816⟩,⟨16,4,true,43679744⟩,⟨16,8,true,136118272⟩]
         (.leaf [2176]))
        (.split 2
         (.narrow [⟨2,4,false,41648128⟩]
          (.leaf [10304,16512,11264,59396,38980,77956,20998,98692,111172,70274,99140,114708,669722,333856,3987961345,3092260565,1960462805,426148277,219795933,832455133]))
         (.narrow [⟨16,4,true,43679744⟩]
          (.leaf [10304,18560,11264,112644,53380,2438,14596,113028,113220,51842,113476,112660,663578,383008,3115546113,81382917,2489089749,3370353109]))))
       (.narrow [⟨8,0,false,17268736⟩,⟨10,2,false,17268736⟩]
        (.leaf [1462336,3455104,289408,2104320,6483972,7307332,6484100,3309828,450948,2859460,3310148,2833028,13792068,13791252,81125402,10901536,543677445633,445610004101,16994128261,145365207541,213760201181,104056165499])))
      (.leaf [1284160,2123904,1283072,10438724,10438788,35078,100742,10438916,9726340,715204,446980,9994820,10439300,72452,9864004,10438676,61409306,30703648,278463215105,3302608389,229586570821,303012106565]))
     (.leaf [14400,28800,15360,108612,57476,57604,51718,96644,12740,68100,8964,60228,126996,747546,198688,4524832257,611126805,1290653973,3094154837,1360646621,966672861,1342189035]))
    (.narrow [⟨10,0,false,17268736⟩,⟨10,2,false,17268736⟩,⟨10,6,true,17268736⟩,⟨15,3,true,17268736⟩]
     (.leaf [12352,24704,2688,11264,122884,71812,51718,49540,2500,51780,47940,141332,835610,153632,4927485441,4033678853,1693307141,1360646621,966672861,2348822011])))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok28 : Closed box28.1 box28.2 := closed (t := data28) (by decide +kernel)

private def box29 : ℕ × ℕ := (15526174039823932009395632669295203637849917686048482603096619060210089521396924284928,16231909223437354666673648494045145028637074805516432033697479595087146506383371730944)
private def data29 : Tree :=
  .narrow [⟨16,2,true,18284544⟩,⟨18,6,true,18284544⟩,⟨2,0,false,14221312⟩,⟨10,0,false,16252928⟩,⟨10,1,true,52822016⟩]
   (.split 3
    (.split 5
     (.split 0
      (.narrow [⟨2,2,false,7110656⟩,⟨2,4,false,57901056⟩,⟨10,1,true,43679744⟩,⟨10,2,false,9142272⟩,⟨10,6,true,9142272⟩,⟨16,2,true,11173888⟩,⟨16,4,true,59932672⟩,⟨16,8,true,136118272⟩]
       (.leaf [2176]))
      (.split 1
       (.split 2
        (.narrow [⟨2,4,false,57901056⟩,⟨10,6,true,9142272⟩]
         (.leaf [16448,14464,10880,17408,65604,65668,65860,98692,113156,33410,25282,78660,122900,720922,223264,5061703169,4032593621,577591701,427338205,1088848165,1479084511]))
        (.narrow [⟨16,4,true,59932672⟩]
         (.leaf [16448,14464,4736,13312,5248,96324,94340,90372,2566,96644,80388,29252,60098,97092,108564,636954,321568,3451090433,2690416341,2363720149,418970037,161069349,434247131])))
       (.narrow [⟨10,2,false,9142272⟩,⟨10,6,true,9142272⟩,⟨16,4,true,59932672⟩]
        (.leaf [28736,12416,12928,25600,92228,45188,47622,92548,45572,47684,111298,47940,126996,653338,215072,5330138625,286000673,356522501,941766949,3629940437,1498448349,508010973,537085659,696879579,1103328731]))))
     (.leaf [1189952,1538176,127616,1190912,8106052,258180,4376772,3473926,8106372,8106500,4635268,8106820,10149908,43921432,59703322,24199200,294816386629,101685514565,113841318365,66974658015]))
    (.narrow [⟨15,1,true,51806208⟩]
     (.leaf [1411136,1822848,391808,1412096,9787460,6094980,6095108,3695110,9787780,9787908,9788228,11962388,70363162,29218848,371476100609,42441340609,169591246485,169591246421,142017941973,121089075677,71202516447])))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok29 : Closed box29.1 box29.2 := closed (t := data29) (by decide +kernel)

private def box30 : ℕ × ℕ := (15526174039823932009395632669345680209720965992410270614446893903547462848373678145536,16231909223437354666673648494095621600514345019788610088904242903822588726220294127616)
private def data30 : Tree :=
  .narrow [⟨11,4,false,34537472⟩]
   (.leaf [77952,143364,143492,143876,143380,841754,3652417025,1639151121,469773893,4707799365,3087019733,4729697579])
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok30 : Closed box30.1 box30.2 := closed (t := data30) (by decide +kernel)

private def box31 : ℕ × ℕ := (15526174039823932009395632669295203637832634608519621370162565982455723950804859617280,16231909223437354666673648494095621600514345019788610088904880007729525635795364282368)
private def data31 : Tree :=
  .narrow [⟨16,4,true,34537472⟩,⟨11,5,true,34537472⟩]
   (.split 0
    (.narrow [⟨2,2,false,49774592⟩,⟨2,4,false,15237120⟩,⟨8,6,true,17268736⟩,⟨16,2,true,53837824⟩,⟨16,4,true,19300352⟩,⟨16,8,true,138149888⟩]
     (.leaf [2176]))
    (.narrow [⟨14,2,true,51806208⟩,⟨2,4,false,15237120⟩]
     (.split 1
      (.split 3
       (.split 5
        (.leaf [342080,4171904,1766400,11444292,7420036,13093254,4026886,6992452,2972290,5941954,6992708,11444244,67319834,20871200,214911120897,429041241605,375013619413,25990058485,120199385565,145923051995])
        (.narrow [⟨11,4,false,17268736⟩]
         (.leaf [4160,41088,9216,120900,116868,145798,4614,27076,47684,23172,41732,126996,751642,122912,2310239745,1490669061,960506117,1423560325,4167896645,1423560213,891343349,2645627355,201338295])))
       (.leaf [4160,43136,28676,61508,18564,241926,18692,70150,90564,242438,96276,567322,210976,8538411285,1282478557,1282474461,603991531]))
      (.narrow [⟨13,6,true,17268736⟩,⟨15,3,true,17268736⟩]
       (.leaf [12352,69760,7168,137284,137348,227590,10630,137236,802842,409800197,11893854469,4496305659])))))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok31 : Closed box31.1 box31.2 := closed (t := data31) (by decide +kernel)

private def box32 : ℕ × ℕ := (15526174039823932009395632669295203637837819531778279740042617008300089849250357116928,16231909223437354666673648494019906742686687205659349197476284690109399418199436853248)
private def data32 : Tree :=
  .split 6
   (.leaf [2363456,2363520,2308992,11122756,10481860,12126532,641606,12765636,10431044,10431300,12765204,75094042,364966540801,318709282517,241139485141,55048194477,146513465643,216843554091,1759640923,28482537815])
   (.split 2
    (.narrow [⟨2,0,false,42156032⟩,⟨2,4,false,24887296⟩]
     (.leaf [938048,2005120,785280,5791748,5791940,1990918,1196358,6564164,6564292,2417478,12577348,3068610,3187460,5792580,12576788,73984026,19466272,474756642305,371117475541,119199791573,70267918781,25318967725,126860843445,126843165023]))
    (.narrow [⟨14,0,true,44187648⟩,⟨2,4,false,22855680⟩]
     (.split 1
      (.leaf [974912,1849472,576384,203904,4952068,4952260,3443014,5480772,5480900,2915142,11844164,371330,5919492,2476868,14563348,85671962,588506166785,470439403221,18939763157,24868531629,177383680429,185990009269,162287128923,112817410399])
      (.split 3
       (.leaf [778304,1998976,467840,97280,5203972,5204164,4505862,4077892,4078020,5632838,10062404,352898,1120962,9710340,14376980,84570138,555555714561,444132728533,75176991189,23455548845,129526868397,176796094901,170552004955,147646910815])
       (.leaf [804928,1861760,537472,5380100,5380292,4591878,4235524,1147204,5380548,1147654,3447622,11895364,1921666,989890,9974532,12705812,74737690,18087968,454020003329,362931003093,148728306133,93656969653,119820669365,150465483103])))))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok32 : Closed box32.1 box32.2 := closed (t := data32) (by decide +kernel)

private def box33 : ℕ × ℕ := (15526174039823932009395632669320441923777145962015523216963386269934263058375503708160,16231909223437354666565250881331610580598363717894472760563928619328508454619808432128)
private def data33 : Tree :=
  .split 2
   (.narrow [⟨2,0,false,42156032⟩,⟨2,4,false,24887296⟩,⟨19,5,true,26918912⟩]
    (.leaf [10304,18560,4992,5312,51204,53444,31046,67908,68036,17222,82500,31362,51972,45892,143380,843802,6068336129,4703078101,1011571181,1489146301,563610029,778914217,1014042971,2097041751]))
   (.narrow [⟨14,0,true,44187648⟩,⟨2,4,false,22855680⟩]
    (.split 1
     (.leaf [895040,1878144,31424,519040,138432,4503556,4186308,4022598,4946244,4946372,3586886,8532548,1979074,3048196,7390020,14589972,85825562,598102734337,478089813717,67820060077,182349736381,90829640109,3462091177,144390031699,197663986007])
     (.split 3
      (.leaf [897088,1802368,516992,259264,5609476,5650628,2562310,4987204,4987332,3224390,8211012,1401474,10113796,885572,14571540,85717018,597297427969,477485833941,100682431933,50883471805,140884650413,22655226281,162545078619,197865312599])
      (.split 5
       (.leaf [895040,1978496,580480,5517316,262212,5855428,4223238,5667076,5667268,4410182,10076740,1860290,9173828,904774,14006292,82391066,531530741249,424872484565,95041214933,124091050429,143032134061,42720776617,20440633781,149190414683,151425978711])
       (.narrow [⟨11,4,false,25903104⟩,⟨19,0,true,43171840⟩]
        (.leaf [929856,1650816,729984,81088,9967620,9967748,2144518,4594054,9967876,9968068,1796870,3574662,9968196,832130,5081860,4887364,886342,9967636,58630170,34369568,158204130817,33434488389,150544760469,117115678293,79664088789,274221574613]))))))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok33 : Closed box33.1 box33.2 := closed (t := data33) (by decide +kernel)

private def box34 : ℕ × ℕ := (15526174039823932009504030282033976371804104556916488681479123995082875131873593327616,16231909223437354666673648494045145028625322312795438225079488330150182273971922567168)
private def data34 : Tree :=
  .narrow [⟨2,0,false,42156032⟩,⟨2,4,false,24887296⟩,⟨19,5,true,26918912⟩]
   (.leaf [1421376,1730688,1364864,58560,9723908,7676036,2046148,9724228,9724356,10842692,5210820,7494,10304260,58180,10954772,64436250,32682016,45528348161,294159552065,294154299029,188187703765,19407212989,17279881653,20945375583])
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok34 : Closed box34.1 box34.2 := closed (t := data34) (by decide +kernel)

private def box35 : ℕ × ℕ := (15526174039823932009504030282033976371804104556916488681479302009409813386019568812032,16231909223437354666673648494045145028625322312795438225079666344477120528117898051584)
private def data35 : Tree :=
  .narrow [⟨14,0,true,44187648⟩,⟨2,4,false,22855680⟩]
   (.split 1
    (.split 3
     (.split 5
      (.leaf [1753152,1706112,1420160,119808,8235076,8235204,10891588,8864196,7774788,12772036,2202950,388550,8235780,12855316,75618330,52574778881,432940682817,22158683797,398106328725,2766526933,151412550061,103387189685,205515723083,64375296347])
      (.narrow [⟨11,4,false,25903104⟩,⟨19,0,true,43171840⟩]
       (.leaf [1505344,1943680,1278848,6125636,6125764,3549510,8591684,6515140,1084230,9482820,12593796,6615812,3061254,13228052,77811738,69083559425,433473990209,433475731093,47922781629,32763443645,98739843501,182830879051,17935964507,139392518583,28797114719])))
     (.split 5
      (.split 6
       (.leaf [14400,20608,13184,63556,69828,16710,78148,78276,6982,90692,90820,86788,2884,137236,806938,2377348609,1229360769,1766231617,1761377941,1224506965,1549770453,71560637,342305213,1835084205,769544617,1550913883,1381044567])
       (.leaf [1628224,2173056,1559424,5380164,5380292,6959364,6959556,1655622,10750532,9646724,8614660,12576788,73975834,18087968,40562292225,412136934977,412129808017,50360186373,45197253045,73417108925,51696970157,5676683701,37849410935,21952010615,81410460119,60740933983]))
      (.narrow [⟨11,4,false,25903104⟩,⟨19,0,true,43171840⟩]
       (.leaf [1265728,1734784,1016704,7211012,6088836,6088964,7211460,496390,1489734,9196100,7236228,7211780,4154886,12767252,75100186,14888992,92236117505,418378059393,191274536529,227110669909,52161483229,42144378301,98328803773,94850511203,129191971287,19334760887]))))
    (.split 3
     (.split 5
      (.split 6
       (.leaf [1341504,2113664,1291136,33792,7796740,7796932,30982,430406,8282436,7498180,8796740,9312964,8796932,13654036,80322586,221018027521,152559849089,152559849025,152554995349,152554995285,142344167125,192013412781,96340758965,79485276491,176044446043,32787992919])
       (.leaf [16448,22656,17280,65540,24708,41156,22790,57668,57796,109124,92804,86788,124948,731162,196640,900953601,3242626625,893816401,4107914885,301423029,1207971261,240865717,229710171,536882551,879823319,410065247]))
      (.narrow [⟨11,4,false,25903104⟩,⟨19,0,true,43171840⟩]
       (.leaf [1355840,1906816,1047424,6352900,6158468,194756,3422470,6353156,5452228,9775684,6765188,6353668,5592582,12771348,75122714,13555744,92236117505,359255150209,59211419281,418505150021,8406501877,93768978909,75833028029,79416119627,94698015191,115635980727])))
     (.leaf [901184,1953920,881536,8331268,2459780,5871812,897286,4194694,8331524,8331716,113414,2349958,8331844,4549252,8332036,11354132,66783258,28006432,108812006913,132427189889,102161092161,60482924101,239660027541,209393929813,78066741749,45921597917,98992982487])))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok35 : Closed box35.1 box35.2 := closed (t := data35) (by decide +kernel)

private def box36 : ℕ × ℕ := (15526174039823932009395632669295203637837819531779647910264840935380207635033106612224,16231909223437354666673648494019906742686687205660717367698508617189517203982186348544)
private def data36 : Tree :=
  .split 6
   (.split 2
    (.narrow [⟨2,0,false,42156032⟩,⟨2,4,false,24887296⟩]
     (.leaf [12352,20608,13184,24580,55364,80004,6406,86340,86468,86596,51906,117572,116756,684058,272416,4256396801,3293791957,1490844117,157334005,565251565,283250109,620646743,559987031]))
    (.narrow [⟨14,0,true,44187648⟩,⟨2,4,false,22855680⟩]
     (.leaf [12352,16512,11136,65540,18500,84100,26886,84228,84420,8966,19270,111172,111428,114708,677914,280608,3652417025,2891947733,2498091477,711193013,232673717,296816983,632359255])))
   (.split 2
    (.narrow [⟨2,0,false,42156032⟩,⟨2,4,false,24887296⟩]
     (.leaf [843840,1833088,762752,7632900,2832516,1904902,5779716,1853764,7633348,1905414,12159556,4475586,7684868,1854276,12158996,71528474,25657376,433686017537,339039438549,172685556181,72549620157,75790997941,20104618453,75773319519]))
    (.narrow [⟨14,0,true,44187648⟩,⟨2,4,false,22855680⟩]
     (.split 1
      (.split 3
       (.leaf [786496,1994880,678784,5855236,5855364,2912518,9394436,9394628,1731398,4623238,10959428,3396290,922372,7846724,11888660,69935130,19683360,295844410881,151486107153,327296196309,173558585813,115987261869,51302519221,16583297399,78860325215])
       (.leaf [913472,1943680,689024,10395652,10109188,502278,3778948,6832580,1444614,3419014,10781252,5614274,10601284,10780692,63412250,35635232,221890442753,19619032641,112022531601,19606498965,228914601685,291871513045,5878576557,16456624605]))
      (.leaf [710720,1919104,484224,9551876,9226372,2799878,5972358,9226500,326150,9552324,1884934,4432774,9671236,5176002,4543236,5010244,9670676,56885274,32108576,128676230657,12975255105,50490840581,145241419285,12962721429,207775309525,267846539733,3932418485,10886588893]))))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok36 : Closed box36.1 box36.2 := closed (t := data36) (by decide +kernel)

private def box37 : ℕ × ℕ := (15526174039823932009395632669320441923776454638915736937868222589747928744951567810560,16231909223437354666673648494045145028625322312796806395301890271557238313900647546880)
private def data37 : Tree :=
  .narrow [⟨11,4,false,17268736⟩]
   (.split 6
    (.split 2
     (.narrow [⟨2,0,false,42156032⟩,⟨2,4,false,24887296⟩,⟨19,5,true,26918912⟩]
      (.leaf [1519680,1792128,756608,765120,8210436,4817028,3393732,798982,9009476,9009604,9009732,5143170,893700,10537796,11429908,67231770,27600928,402883048961,314880247509,173222427093,43771839981,37325069757,61287059799,44180748631]))
     (.narrow [⟨14,0,true,44187648⟩,⟨2,4,false,22855680⟩]
      (.split 1
       (.split 3
        (.split 5
         (.leaf [8256,20608,7040,32836,30916,65862,67844,68036,27398,2886,96836,23234,92996,7750,143380,837658,5598574081,4435451605,686152149,1219487165,73869757,2245939629,1112607059,1706103127,296814935])
         (.narrow [⟨11,4,false,25903104⟩,⟨19,0,true,43171840⟩]
          (.leaf [1300544,1806464,816000,484544,8122372,8122500,1016070,5650692,4639044,10289604,4502470,8188484,371330,11178820,11321364,66598938,28012576,280744916481,147515993681,147524861589,174220478165,140138064341,49459244525,19400393197,2186971565,50091594071,50091592023])))
        (.leaf [1038400,1960064,842624,369856,9900036,1947780,10541316,10541444,1508230,9900612,5866114,11127620,11151380,65595418,33277984,310809687553,49409961489,273139343061,257042012629,14044886509,13357103597,20161040727,20161038679]))
       (.leaf [8256,18560,7040,3264,98308,98436,28934,55686,98564,80260,16836,13062,27526,98884,47746,8898,99140,98324,575514,327712,1370715649,964498949,890252821,2153750229,2900744661]))))
    (.split 2
     (.narrow [⟨2,0,false,42156032⟩,⟨2,4,false,24887296⟩,⟨19,5,true,26918912⟩]
      (.leaf [10304,18560,11136,86020,32900,84228,4420,88516,88644,41604,86788,24070,122900,716826,286752,900953601,1497796225,4040805969,2504429189,559987189,96044461,766579165,79860157,1314136533]))
     (.narrow [⟨14,0,true,44187648⟩,⟨2,4,false,22855680⟩]
      (.leaf [968768,1841280,955264,8818692,3571844,8818948,4010372,4807108,1555334,8819268,4807300,7602948,1217348,341510,12021780,70713370,29642784,99550983681,138735423041,189731032721,98261651025,204233674373,156981907029,82764362229,48673061341,104965671383]))))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok37 : Closed box37.1 box37.2 := closed (t := data37) (by decide +kernel)

private def box38 : ℕ × ℕ := (15526174039823932009395632669295203637837819531778279740042617008300164017906720374784,16231909223437354666673648494045145028625322312795438225079666344477194696774261309440)
private def data38 : Tree :=
  .split 5
   (.split 6
    (.split 2
     (.narrow [⟨2,0,false,42156032⟩,⟨2,4,false,24887296⟩]
      (.leaf [12352,20608,11136,61444,20548,61572,20676,26886,82244,82372,27462,107076,49858,107332,112660,659482,272416,3652417025,2824029909,2430368213,743135677,159308213,419320151,492878167]))
     (.narrow [⟨14,0,true,44187648⟩,⟨2,4,false,22855680⟩]
      (.leaf [12352,20608,9088,77828,10372,65732,33030,65796,10564,78276,33606,111172,111428,116756,690202,258080,3786634753,3026165461,2296764885,845410741,299782581,363925847,833685847])))
    (.split 2
     (.narrow [⟨2,0,false,42156032⟩,⟨2,4,false,24887296⟩]
      (.leaf [8256,22656,7040,77828,78020,37126,31110,55556,22852,78276,23302,109124,45762,101124,112660,657434,258080,2981328385,1028034053,2891138773,2296150485,407591357,629070261,745607519]))
     (.narrow [⟨14,0,true,44187648⟩,⟨2,4,false,22855680⟩]
      (.leaf [620608,2490496,410496,10258436,10258628,4944134,9695622,7303620,10259012,5913282,10259204,10258452,60348442,34484256,46669198849,317714763269,227706642133,302206278101]))))
   (.narrow [⟨11,4,false,17268736⟩]
    (.split 6
     (.split 2
      (.narrow [⟨2,0,false,42156032⟩,⟨2,4,false,24887296⟩,⟨19,5,true,26918912⟩]
       (.leaf [14400,20608,7040,9408,79876,80068,22790,10630,80196,80324,19270,98884,47746,37636,76612,112660,663578,268320,3652417025,356945413,3025356501,1960606165,817847741,620646743,492878167]))
      (.narrow [⟨14,0,true,44187648⟩,⟨2,4,false,22855680⟩]
       (.leaf [632896,2007168,465792,10473476,10473604,3952902,7752070,7455172,10474052,6036098,10474244,10473492,61605914,35203104,100356290049,254028451333,232471371477,308514511317])))
     (.split 2
      (.narrow [⟨2,0,false,42156032⟩,⟨2,4,false,24887296⟩,⟨19,5,true,26918912⟩]
       (.leaf [1130560,2220160,920448,9310212,9310404,2752774,3877254,6512900,9310660,10746436,2876036,9310980,2215430,10745876,63215642,31297568,92840097281,150076821121,127051353733,138325642821,138795404885,218051148245,14428417469,32627659197,39901733333]))
      (.narrow [⟨14,0,true,44187648⟩,⟨2,4,false,22855680⟩]
       (.leaf [921664,2318464,877440,8564740,8564932,1081606,4895110,3176708,8565188,8565316,4577924,8565508,11749396,69109786,28788768,72774546945,52172125713,112294530705,112294530641,272677588613,272677588549,82294600181,48404625885,104361691607])))))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok38 : Closed box38.1 box38.2 := closed (t := data38) (by decide +kernel)

private def box39 : ℕ × ℕ := (15526174039823932009395632669295203637837819531779647910264840935380281803689469870080,16231909223437354666673648494045145028625322312796806395301890271557312482557010804736)
private def data39 : Tree :=
  .split 5
   (.split 6
    (.split 2
     (.narrow [⟨2,0,false,42156032⟩,⟨2,4,false,24887296⟩]
      (.leaf [10304,22656,11136,100356,100484,16646,33158,100612,100804,100932,60098,101188,100372,593946,340000,2176022017,1095142917,2287158997,3034347989]))
     (.narrow [⟨14,0,true,44187648⟩,⟨2,4,false,22855680⟩]
      (.leaf [8256,22656,7040,100356,100484,22790,53638,63748,100804,8966,27526,100932,58050,101188,100372,585754,333856,1706259969,893816325,886689301,2220859093,2967853525])))
    (.leaf [10304,22656,11136,106500,106628,8454,20870,106756,106948,4870,15238,107076,21124,86788,21316,106516,622618,311328,364082689,2176022081,222727749,2355957397,1357762965,484036181,1760416213]))
   (.narrow [⟨11,4,false,17268736⟩]
    (.leaf [1278016,1734784,938880,392384,10424324,10117252,10117380,307718,10424772,10424900,9198212,10425092,10539028,61988890,31117344,289401960065,237169872469,261069066581,30147465685,5531308509,8273316317]))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok39 : Closed box39.1 box39.2 := closed (t := data39) (by decide +kernel)

private def box40 : ℕ × ℕ := (15526174039823932009395632669295203637837819531778279740042335933047029447967255199744,16231909223437354666673648494019906742686687205659349197475966138155930963411919044608)
private def data40 : Tree :=
  .split 6
   (.leaf [18496,8320,7040,13504,69636,36870,106692,72004,72132,72260,51972,41796,106516,487448,628762,3498948309,829987253,2363624747,1148260699,745607511])
   (.split 4
    (.narrow [⟨2,0,false,59424768⟩,⟨2,2,false,7618560⟩,⟨14,0,true,61456384⟩,⟨14,2,true,9650176⟩,⟨14,8,true,136118272⟩,⟨19,5,true,9650176⟩,⟨1,1,false,7110656⟩,⟨1,3,false,7110656⟩,⟨1,6,false,24379392⟩]
     (.leaf [2176]))
    (.split 0
     (.narrow [⟨2,2,false,6602752⟩]
      (.leaf [12352,16512,7040,5312,71684,71876,20742,92484,92612,105028,39618,105220,118804,698394,245792,4055070209,3227092693,2028022229,412885437,693301677,632361303,477172063]))
     (.narrow [⟨14,2,true,8634368⟩,⟨19,5,true,8634368⟩]
      (.leaf [16448,10368,7040,11456,90116,80068,6470,84292,12870,96708,96836,47810,111364,114708,673818,276512,3719525889,2958657237,2363566549,545823165,551681387,85004631,477172063]))))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok40 : Closed box40.1 box40.2 := closed (t := data40) (by decide +kernel)

private def box41 : ℕ × ℕ := (15526174039823932009395632669295203637837819531779647910264559860127147233750004695040,16231909223437354666673648494019906742686687205660717367698190065236048749194668539904)
private def data41 : Tree :=
  .split 6
   (.split 4
    (.narrow [⟨2,0,false,59424768⟩,⟨2,2,false,7618560⟩,⟨14,0,true,61456384⟩,⟨14,2,true,9650176⟩,⟨14,8,true,136118272⟩,⟨19,5,true,9650176⟩,⟨1,1,false,7110656⟩,⟨1,3,false,24379392⟩,⟨1,6,false,7110656⟩]
     (.leaf [2176]))
    (.split 0
     (.narrow [⟨2,2,false,6602752⟩]
      (.leaf [1280064,1712256,795520,466112,8660996,5990532,2187460,1372422,9548100,483910,10033604,10033732,905858,5016258,10033988,11106324,65327130,29360160,351410550273,277769455317,245029218773,24667819501,12383817149,43185193389,44977750359]))
     (.narrow [⟨14,2,true,8634368⟩,⟨19,5,true,8634368⟩]
      (.leaf [16448,12416,4992,11456,92164,82116,84292,8774,92612,92740,64130,105220,112660,657434,307232,3853743617,3025766101,1893804501,674798077,293116381,97032621,505544019]))))
   (.split 4
    (.narrow [⟨2,0,false,59424768⟩,⟨2,2,false,7618560⟩,⟨14,0,true,61456384⟩,⟨14,2,true,9650176⟩,⟨14,8,true,136118272⟩,⟨19,5,true,9650176⟩]
     (.leaf [2176]))
    (.split 0
     (.narrow [⟨2,2,false,6602752⟩]
      (.leaf [1374272,1788032,777088,601280,9490436,393478,10002756,10002884,10003012,5882562,11371268,11579412,68110362,32573472,368254875137,291124119253,251136125397,29954407917,12907114933,23113830743,34635583839]))
     (.narrow [⟨14,2,true,8634368⟩,⟨19,5,true,8634368⟩]
      (.leaf [16448,18560,9088,9408,75780,76100,76228,76356,94914,88836,124948,733210,262176,5195920897,4099507925,1611106813,1237883349,688986455]))))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok41 : Closed box41.1 box41.2 := closed (t := data41) (by decide +kernel)

private def box42 : ℕ × ℕ := (15526174039823932009395632669295203637837819531778279740042335933047103616623618457600,16231909223437354666673648494019906742686687205659349197475966138156005132068282302464)
private def data42 : Tree :=
  .split 6
   (.split 4
    (.narrow [⟨2,0,false,59424768⟩,⟨2,2,false,7618560⟩,⟨14,0,true,61456384⟩,⟨14,2,true,9650176⟩,⟨14,8,true,136118272⟩,⟨19,5,true,9650176⟩,⟨1,1,false,24379392⟩,⟨1,3,false,7110656⟩,⟨1,6,false,7110656⟩]
     (.leaf [2176]))
    (.split 0
     (.narrow [⟨2,2,false,6602752⟩]
      (.leaf [12352,14464,7040,7360,102404,102532,6406,14726,102724,102852,102980,60034,103172,102420,604186,348192,2578675201,491163141,2287568597,3034655189]))
     (.narrow [⟨14,2,true,8634368⟩,⟨19,5,true,8634368⟩]
      (.leaf [18496,16512,9088,9408,106500,106692,106820,106948,107076,107332,106516,624666,366624,3048437249,2354677461,3168872917]))))
   (.split 4
    (.narrow [⟨2,0,false,59424768⟩,⟨2,2,false,7618560⟩,⟨14,0,true,61456384⟩,⟨14,2,true,9650176⟩,⟨14,8,true,136118272⟩,⟨19,5,true,9650176⟩]
     (.leaf [2176]))
    (.split 0
     (.narrow [⟨2,2,false,6602752⟩]
      (.leaf [10304,20608,4992,5312,102404,102596,28934,57734,43332,102852,102980,60098,103172,102420,600090,346144,1504933377,1900449285,2287568597,3034655189]))
     (.narrow [⟨14,2,true,8634368⟩,⟨19,5,true,8634368⟩]
      (.leaf [14400,14464,7040,9408,102404,102532,6406,12678,102724,102852,102980,60098,103172,102420,604186,354336,2645784065,424054277,2287568597,3034655189]))))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok42 : Closed box42.1 box42.2 := closed (t := data42) (by decide +kernel)

private def box43 : ℕ × ℕ := (15526174039823932009395632669295203637837819531779647910264559860127221402406367952896,16231909223437354666673648494019906742686687205660717367698190065236122917851031797760)
private def data43 : Tree :=
  .split 6
   (.split 4
    (.narrow [⟨2,0,false,59424768⟩,⟨2,2,false,7618560⟩,⟨14,0,true,61456384⟩,⟨14,2,true,9650176⟩,⟨14,8,true,136118272⟩,⟨19,5,true,9650176⟩]
     (.leaf [2176]))
    (.split 0
     (.narrow [⟨2,2,false,6602752⟩]
      (.leaf [10304,18560,9088,3264,98308,86148,18694,35206,86276,12806,98756,98884,66242,84740,13124,104468,608282,329760,2377348609,1162251781,2556004053,2497784277,240194013,424866269]))
     (.narrow [⟨14,2,true,8634368⟩,⟨19,5,true,8634368⟩]
      (.leaf [14400,16512,11136,3264,79876,8324,16646,33158,8516,64070,6854,80324,80452,101058,80644,116756,686106,272416,4122179073,1095142917,3629745877,203763421,1208453629,2105055709]))))
   (.leaf [12352,22656,13184,98308,80004,2310,6534,80196,18950,98756,98884,74372,99076,3590,7814,110612,649242,294944,3383981633,215600773,2825719445,1894633877,284021205,406362621,628660701])
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok43 : Closed box43.1 box43.2 := closed (t := data43) (by decide +kernel)

private def box44 : ℕ × ℕ := (15526174039823932009612427894722272533891736721580210669074092458597313996246536355840,16231909223437354666782046106758679476652280907696403689595404069625732601615987671040)
private def data44 : Tree :=
  .split 5
   (.split 2
    (.narrow [⟨2,0,false,42156032⟩,⟨2,4,false,24887296⟩,⟨18,6,true,44187648⟩]
     (.leaf [1544256,1429632,711552,834688,9539588,9539780,1022214,10561860,10561988,10562116,3037828,1678020,9585412,2428550,10561556,62130202,32067616,10833065473,363542990465,284027711061,3025356501,171678923221,33506249133,18426411351]))
    (.narrow [⟨14,0,true,44187648⟩,⟨2,4,false,22855680⟩,⟨8,6,true,44187648⟩]
     (.split 1
      (.split 3
       (.leaf [1550400,1153152,215552,889728,687232,8957956,8958148,690502,8739140,8593860,912198,8796740,9046660,855366,7193348,11939860,11522072,70234138,8298528,354349076097,354358609493,36916141781,97717266861,109687230901,107749833035,104914305371])
       (.split 5
        (.leaf [16448,14464,2560,11136,9344,81988,82116,92484,92612,123460,35522,66308,122900,727066,178208,5128812033,4032798421,1281829293,1029777845,962675035,611387863])
        (.leaf [16448,14464,11136,7296,75780,75972,78148,78276,117316,72324,76548,118804,702490,256032,900953601,3917289025,3903024785,489836981,845410741,67120557,153352669,141627863,1282476503])))
      (.split 3
       (.split 5
        (.leaf [16448,12416,2560,9088,11392,94212,94404,82244,84420,123460,37570,66308,122900,722970,184352,5061703169,4032798421,979628453,1298213301,1306421595,208734679])
        (.leaf [16448,14464,11136,7296,75780,75972,76100,76228,121412,74372,60164,120852,706586,258080,3984397889,900953617,3970133637,624054709,845410741,149170653,1416694231]))
       (.leaf [18496,12416,2560,9088,9344,102404,102596,102724,102852,102980,103044,90884,102420,604186,344096,2780001793,2288848533,2968375701])))))
   (.narrow [⟨11,4,false,17268736⟩]
    (.split 2
     (.narrow [⟨2,0,false,42156032⟩,⟨2,4,false,24887296⟩,⟨18,6,true,44187648⟩,⟨19,5,true,26918912⟩]
      (.leaf [20544,22656,11136,7296,22532,18628,18756,27076,84484,86660,17670,121604,104070,137236,688154,141344,7597575809,3779497537,205330081,90225365,510278173,1515572413,1347971447,681374295,954483039,824441183]))
     (.narrow [⟨14,0,true,44187648⟩,⟨2,4,false,22855680⟩,⟨8,6,true,44187648⟩]
      (.leaf [20544,20608,17280,5248,45060,45252,45380,45508,90692,109188,19718,68356,56966,126996,745498,153632,5986963073,4182150721,1362252213,134229437,611387863,488894839,1562638687]))))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok44 : Closed box44.1 box44.2 := closed (t := data44) (by decide +kernel)

private def box45 : ℕ × ℕ := (15526174039823932009612427894722272533891736721581578839296316385677431782029285851136,16231909223437354666782046106758679476652280907697771859817627996705850387398737166336)
private def data45 : Tree :=
  .leaf [1521728,1667200,1080192,638080,10412036,5206148,5206212,5206276,5206340,10412484,5206532,5206596,10412676,10412804,10412052,61243418,30621728,279335630401,228982591121,302206800277]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok45 : Closed box45.1 box45.2 := closed (t := data45) (by decide +kernel)

private def box46 : ℕ × ℕ := (15526174039823932009612427894722272533891736721580210669074092458597388164902899613696,16231909223437354666782046106758679476652280907697771859817627996705924556055100424192)
private def data46 : Tree :=
  .leaf [1603648,1822848,877440,730240,10405892,3469444,6936772,3469572,6936900,10406340,3469828,6937156,10406532,10406660,10405908,61206554,30603296,221957551617,57272399377,228781264517,302005473685]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok46 : Closed box46.1 box46.2 := closed (t := data46) (by decide +kernel)

private def box47 : ℕ × ℕ := (15526174039823932009612427894722272533886551798321552299193404328845862850913293991936,16231909223437354666890443719472213924679239502598737324333365721854536629553207312384)
private def data47 : Tree :=
  .narrow [⟨14,2,true,17268736⟩,⟨19,5,true,17268736⟩,⟨2,4,false,15237120⟩,⟨18,6,true,53837824⟩]
   (.split 1
    (.split 3
     (.split 4
      (.narrow [⟨2,0,false,59424768⟩,⟨2,2,false,7618560⟩,⟨14,0,true,61456384⟩,⟨14,2,true,9650176⟩,⟨14,8,true,136118272⟩,⟨19,5,true,9650176⟩]
       (.leaf [2176]))
      (.narrow [⟨18,6,true,44187648⟩]
       (.leaf [1873984,2183296,615296,1627264,6326276,6326468,6326596,6326724,6326852,5147330,10230532,11476614,11620372,68352026,20328480,247995790849,376025239169,380784981717,123113871837,60966201687,62182914391,50338105695])))
     (.leaf [14400,16512,9088,7296,112644,112964,113092,57924,113284,113412,112660,663578,335904,2490175121,3303920017,3048437253]))
    (.narrow [⟨13,6,true,51806208⟩]
     (.leaf [28736,36992,9088,21632,153604,8326,131268,88836,153620,899098,4055070209,3631025797,3706573189,671100413,686674179,4294978939])))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok47 : Closed box47.1 box47.2 := closed (t := data47) (by decide +kernel)

private def box48 : ℕ × ℕ := (15526174039823932009395632669295203637844387101239247008557518202078324390430749163520,16231909223437354666565250881306372294665604857118196552158023074772161733170637996032)
private def data48 : Tree :=
  .split 0
   (.narrow [⟨2,2,false,6602752⟩,⟨2,4,false,41140224⟩]
    (.leaf [14400,10368,94276,94404,49478,65860,78276,64326,94788,46406,113476,28230,139284,589850,1167586817,3585308161,509663881,979425925,415370901,482479701,1884915413,2699110869,819624373,1490713005,685900371,283250987,820120875,618792523,2032195931,690018647]))
   (.split 1
    (.leaf [16448,2944,100420,4422,94532,94660,11078,100932,76484,5446,101188,145428,389144,364570,2509764097,229864961,375446153,351692373,1083029205,1225296341,753009317,2180391565,220252597,3105933741,2925578833,1636526419,1689657691])
    (.split 2
     (.narrow [⟨2,4,false,41140224⟩]
      (.leaf [14400,8320,104516,24772,16710,24900,57926,104900,17222,105028,17092,17734,105284,17990,151572,634906,2107110913,3987961345,979425925,2757330645,1759586773,771105421,3441478061,771101273,979421777,3441482075]))
     (.split 3
      (.leaf [16448,100356,4164,104644,70084,33606,100932,62148,4868,97092,3654,145428,305176,450586,2845308417,632518145,2455820933,284583573,1687008981,1023969749,1421218221,958450101,965433765,1844843097,308333129,618791507,72051163,3374373211])
      (.split 4
       (.leaf [14400,10368,67652,53444,72006,82244,82372,56134,111172,21830,92996,40518,143380,612378,764933633,4390614529,618790569,418903573,79826581,2623112917,2095131093,685900453,1025558965,2501953965,912312913,509659721,81924395,81923371,2027587931,953846103])
       (.leaf [1841216,186496,10301444,8986820,8986948,1315398,10301828,10656324,10656580,11522068,67776538,31834144,189743494657,62372673025,46462578305,46462578241,46452092565,46452092501,192678815445,223758207445,11614771645,59880032685,59880036699,11614775647])))))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok48 : Closed box48.1 box48.2 := closed (t := data48) (by decide +kernel)

private def box49 : ℕ × ℕ := (15526174039823932009504030282008738085871345696140212473073255927226936463928838782976,16231909223437354666673648494019906742692563452019162016673760799920773806668718981120)
private def data49 : Tree :=
  .narrow [⟨2,2,false,6602752⟩,⟨2,4,false,41140224⟩,⟨18,6,true,27934720⟩]
   (.leaf [12352,12416,9344,86084,86212,24902,86340,86404,25414,35332,76356,72386,74564,38470,110612,649242,243744,3518199297,2757330645,2430675413,819624373,416971181,685899227,159396191])
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok49 : Closed box49.1 box49.2 := closed (t := data49) (by decide +kernel)

private def box50 : ℕ × ℕ := (15526174039823932009504030282008738085871345696140212473073255927226936463928847417344,16231909223437354666673648494019906742692563452019162016673760799920773806668727615488)
private def data50 : Tree :=
  .split 1
   (.split 2
    (.narrow [⟨2,4,false,41140224⟩,⟨18,6,true,27934720⟩]
     (.leaf [16448,10368,7296,110660,112964,113092,6660,100932,5446,80708,34374,11974,161812,598042,1503131137,5195920897,375446153,442555013,2891548373,1222715861,1643520653,139155949,3575695789,1987693137,1011575251,1101304147,1631181147]))
    (.split 3
     (.leaf [1634368,559232,875648,7436356,7014596,1102150,8026436,4524484,7127620,3019846,260802,5741380,2680390,11358228,53207064,59861018,8287298185,25004399237,8274142805,325218842325,13783231117,128592515501,203962763701,38807022163,151229178187,59967084891,32573712731])
     (.split 4
      (.leaf [12352,16512,2944,5248,65604,65732,35142,78148,78276,21318,98884,43714,66372,36422,135188,794650,5263029761,4099507925,887171541,958450101,2300627373,307927371,1303451995,626688347,903510359])
      (.narrow [⟨18,6,true,25903104⟩]
       (.leaf [1570880,356480,566400,1028100,5851204,6879428,930118,7809348,7809412,9208324,2876100,8323844,12158996,24942616,71518234,9504800,109481293313,137259028097,137253877333,249855588053,27397753301,45854280117,172958468525,29901289819,112694712667,74315426135])))))
   (.split 2
    (.narrow [⟨2,4,false,41140224⟩,⟨18,6,true,27934720⟩]
     (.leaf [12352,12416,5248,92228,92356,51526,92484,92612,52038,10756,82500,88770,52550,37636,56132,52806,92180,538650,313376,1840477697,1415153365,4511050197]))
    (.split 3
     (.split 4
      (.leaf [12352,12416,5248,67652,67780,59718,84292,84420,43846,102980,68290,25926,86788,42566,106516,630810,233504,3115546113,2421786325,3101764053,548802989,622905781,165312855,621877599,148539743])
      (.narrow [⟨18,6,true,25903104⟩]
       (.leaf [1630272,254080,648320,8163332,8163524,8163652,8163716,10574340,1424068,8686340,11403284,17770520,67076122,24948768,107602245121,139339402881,139334252117,196772476629,91016956373,49806709165,79006058933,24453540187,39273496027,42491847007])))
     (.split 4
      (.leaf [1159232,1142912,76672,244864,9299972,9300164,4518150,268678,9300292,9300356,4361030,9300548,8428226,4361542,7738116,1563460,4361798,9299988,54700058,32344096,188403119617,8816236037,154960234197,425954716117])
      (.narrow [⟨18,6,true,25903104⟩]
       (.leaf [1704000,133248,414848,10129412,5064836,5064900,5064964,5065028,10129796,10129924,2652866,517446,10130180,10129428,10080280,59578394,38041632,103709931009,79211703873,79202733717,64696968917,71144683221,283082525141])))))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok50 : Closed box50.1 box50.2 := closed (t := data50) (by decide +kernel)

private def box51 : ℕ × ℕ := (15526174039823932009395632669320441923783022208375336036160899856446045500349210361856,16231909223437354666565250881331610580604239964254285579761404729139882843089099194368)
private def data51 : Tree :=
  .split 0
   (.narrow [⟨2,2,false,6602752⟩,⟨2,4,false,41140224⟩]
    (.leaf [1269824,1491072,443584,8695876,8696004,3742022,6990148,6990276,5448518,2036228,6117956,6949506,4287814,10718020,1721926,10717204,63045658,23496736,307924006401,243476825813,306500938197,777065909,66321454525,55920613723,66322487639]))
   (.narrow [⟨19,5,true,25903104⟩]
    (.split 1
     (.split 2
      (.narrow [⟨2,4,false,41140224⟩]
       (.leaf [18496,4224,11456,135236,151876,152004,2886,52166,88644,66822,75206,68420,87622,32454,174100,7142077953,3385061033,72976085,2564893141,2445537957,2085313005,6475354705,2918584745,778095177,1011575251,354474323,817242459,1085677911]))
      (.split 3
       (.leaf [20544,7168,11456,102468,18628,86340,86468,17222,15302,70212,43716,34118,67014,103236,54982,133140,641048,2074,1784732297,1083029205,1359514069,2699166373,641824173,2233518509,1710625353,3261123153,1837853011,1555439963])
       (.split 4
        (.leaf [14400,10368,7360,57412,51526,110916,111044,2886,15302,90692,21830,15814,97092,15942,159764,585754,1100477953,5665682945,2891548373,820062677,639763109,1515887245,1548442093,898324917,1770740141,2515931729,368447913,1616548187,1557825879])
        (.leaf [1630272,254080,648384,8163332,8163524,8163652,8163716,8686084,1424068,10574596,11403284,17770520,67076122,24948768,107602245121,139339402817,139334252181,196772476629,91016956373,39273498093,42491843005,24453536173,49806713179,79006062935]))))
     (.split 2
      (.narrow [⟨2,4,false,41140224⟩]
       (.leaf [12352,12416,7360,94212,94404,16710,82244,82372,29510,39428,25156,74370,46406,86788,25412,112660,657434,217120,3652417025,2891548373,2296457685,440497589,608917997,1025562971,548806999]))
      (.split 3
       (.leaf [156473408,36475008,50269376,658563076,658563268,84214086,568277316,568277444,174500678,772493828,164469444,835195652,1226838036,3913357336,7216699418,7906591766017,7929806097985,7929800947349,21059507236565,11211820086997,2816194213293,15805163030957,9232259439029,21579813673307,5787957123415])
       (.split 4
        (.leaf [12352,12416,7360,77828,78020,35142,82244,82372,29510,76356,70274,36166,72452,41796,110612,653338,245792,3585308161,2824439509,2296457685,551683565,426519997,215648603,953846103,237109591])
        (.leaf [1704000,133248,414912,10129412,5064836,5064900,5064964,5065028,10129796,10129924,2652802,10130180,517702,10129428,10080280,59578394,38041632,103709931009,79211703937,79202733653,64696968917,71144683221,283082525141]))))))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok51 : Closed box51.1 box51.2 := closed (t := data51) (by decide +kernel)

private def box52 : ℕ × ℕ := (15526174039823932009504030282033976371809980803276301500676637581594657573847299981312,16231909223437354666673648494045145028631198559155251044277142454288494916587180179456)
private def data52 : Tree :=
  .narrow [⟨2,2,false,6602752⟩,⟨2,4,false,41140224⟩,⟨18,6,true,27934720⟩]
   (.leaf [1570880,1181824,978048,570560,10555460,10555588,10555716,8546692,2011588,10555908,2632386,10556164,554502,460422,10555412,62095386,35483680,186792506881,113905143425,98868313685,146705843925,285495863765])
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok52 : Closed box52.1 box52.2 := closed (t := data52) (by decide +kernel)

private def box53 : ℕ × ℕ := (15526174039823932009504030282033976371809980803276301500676637581594657573847308615680,16231909223437354666673648494045145028631198559155251044277142454288494916587188813824)
private def data53 : Tree :=
  .narrow [⟨19,5,true,25903104⟩]
   (.split 1
    (.split 2
     (.narrow [⟨2,4,false,41140224⟩,⟨18,6,true,27934720⟩]
      (.leaf [16448,12416,5248,9408,100420,104644,104772,104900,104964,29958,44422,88836,22022,9862,104468,614426,301088,289836673,3175517761,1760978581,811173589,2564893141,569774505,172360023]))
     (.split 3
      (.split 4
       (.leaf [14400,12416,3200,5312,75844,75972,47430,104772,88516,21318,76356,60036,66822,13702,66308,58886,120852,710682,296973825,3846606401,3438700181,1558260181,1495321005,1099651509,1977252171,565254491,173087063])
       (.narrow [⟨18,6,true,25903104⟩]
        (.leaf [1742912,813184,330880,601280,6121540,6121668,1308998,6121796,6121924,1309510,8198660,4567684,1776902,4789638,8198916,233094,12242964,23975960,72011802,137191919233,176987475521,20080060053,129668834901,251466200789,200607320493,68074297781,200607324507,68074301783])))
      (.split 4
       (.leaf [14400,10368,3200,9408,100356,100548,8454,14662,100676,100804,23366,100868,2692,40198,15750,101124,24070,100372,589850,350240,2638646849,2163631765,3235981781])
       (.narrow [⟨18,6,true,25903104⟩]
        (.leaf [1738816,318592,380096,7290884,7291076,7291204,7340420,43910,7340548,3969668,3130630,5436806,9364228,1617414,7177862,11190292,29407258,27385888,17008992,18760160,111824768641,323016363585,18928283297,146315161233,121958207109,77525549557,99262018013,56644823511,67940084055,3168928215])))))
    (.split 2
     (.narrow [⟨2,4,false,41140224⟩,⟨18,6,true,27934720⟩]
      (.leaf [14400,14464,7296,7360,100420,100548,100676,100804,100868,12994,21766,30086,101124,17926,34438,100372,591898,344096,1095143041,2303102529,1358325397,1079609045,2632002005]))
     (.split 3
      (.split 4
       (.leaf [14400,12416,5248,7360,98308,98500,14598,22854,98628,98756,37702,98884,12930,2754,46342,99076,38406,98324,577562,342048,296973825,1967558209,1962305173,3705743829])
       (.narrow [⟨18,6,true,25903104⟩]
        (.leaf [1738816,570496,128192,7340036,7291076,43398,7291204,7291268,7291396,3969668,2428166,3962246,9413380,2319878,8652422,11190292,29407258,27385888,18760288,17009376,282079956609,152828284481,121958207057,146315161221,79136162293,99262018013,18928283203,56644823511,67940084055,1558315479])))
      (.leaf [1343552,708736,140416,287936,10534916,5105796,5427396,348422,821638,10535236,10535300,10535428,2579076,10535684,1220102,10534932,61966362,36640800,62035326465,221480652417,26928492165,248384179797,260733522389]))))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok53 : Closed box53.1 box53.2 := closed (t := data53) (by decide +kernel)

private def box54 : ℕ × ℕ := (15526174039823932009395632669295203637850263347599059827755312863843167233687575003136,16231909223437354666565250881306372294671481103478009371355817736537004576427455201280)
private def data54 : Tree :=
  .split 1
   (.leaf [2091072,242688,1252480,7917636,6611140,10758468,143942,8114564,7795204,2966084,4658182,7918404,10758164,44113944,63289370,352535580373,86718970293,135976876461,23116540325,259478651171])
   (.split 2
    (.leaf [16448,6272,13440,71748,71876,92484,65988,94724,27654,21186,52036,24134,108564,493592,632858,3566057173,945455541,1155168685,1893863723,81308123,494446939,612936151])
    (.narrow [⟨16,4,true,60440576⟩]
     (.leaf [1540160,362624,269312,1096832,8888388,7110852,7276868,1778246,9054596,9167364,5552834,6538052,2352710,9740308,34301976,57298970,24553504,245359294165,178728241621,4397860269,81887132077,77051212251])))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok54 : Closed box54.1 box54.2 := closed (t := data54) (by decide +kernel)

private def box55 : ℕ × ℕ := (15526174039823932009395632669295203637850263347599059827755312863843167233687583637504,16231909223437354666565250881306372294671481103478009371355817736536967492099282206720)
private def data55 : Tree :=
  .split 2
   (.leaf [1902656,1217664,111808,7325764,4499652,10971460,9546116,9546244,3556358,690882,5272388,2897478,10971156,44980248,64532506,359514902229,212082936237,72302156201,38546397605,22629886419,66328242515,106464276771])
   (.narrow [⟨16,4,true,60440576⟩]
    (.leaf [1634368,269312,1184896,7804996,5122244,6932804,2683462,9615748,9937476,3343042,4463428,1658438,10274836,42131480,60444698,18212896,336697888469,10555017653,168931936685,109525912027]))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok55 : Closed box55.1 box55.2 := closed (t := data55) (by decide +kernel)

private def box56 : ℕ × ℕ := (15526174039823932009395632669295203637850263347599059827755312863843204318015765266432,16231909223437354666565250881306372294671481103478009371355817736537004576427463835648)
private def data56 : Tree :=
  .split 2
   (.split 3
    (.split 4
     (.leaf [16448,7296,100420,100548,94660,6982,94724,25284,7494,3526,64324,40518,18118,137236,526360,319514,1301804545,577059465,2785661573,1351464661,1091078613,1219891629,1897974181,710986329,1975775827,163837515,1285304795,2102591835])
     (.narrow [⟨18,6,true,8634368⟩]
      (.leaf [14400,5120,9344,84036,59588,25158,92548,92676,45892,40518,129044,622616,450586,1780001413,2495745749,276834849,2293633453,757123493,1650510425,163836499,1759029723,1026074971,483961175])))
    (.split 4
     (.leaf [1445952,247936,984192,8720452,6768836,7743812,1950278,9695620,5159428,4534852,5481154,6140676,2582086,10323988,27035672,60727322,23060512,58277230081,34992256513,271397512917,161951025621,116519913901,84567405019])
     (.narrow [⟨18,6,true,8634368⟩]
      (.leaf [16448,15488,73796,30916,53572,102788,107012,51906,35588,34374,118804,485400,630810,222819845,3502378709,210593501,72047037,343943713,2099300781,234230489,1382156577,219314691,1155049947,540584415]))))
   (.narrow [⟨16,4,true,60440576⟩]
    (.split 3
     (.leaf [1560640,222208,1096832,9177156,6521028,6324548,2654790,9240964,9349636,3240642,5665540,10205204,39491608,58497050,23121952,24857015809,8898558597,325557817045,3561707965,117184008621,83894817,6817892953,2116158035,115034829275])
     (.split 5
      (.leaf [1824832,269312,924800,9168964,6459588,6459716,2712134,9169284,9308676,3586754,5585732,10182676,37507096,59897882,22794272,48009573889,169997760213,163691237077,5337384365,116714246573,117517857243])
      (.split 6
       (.leaf [1857600,375808,7680068,4565188,4565316,3115590,7680388,10406404,998018,10263364,11165716,25104408,65681434,26066976,171288557057,119597262549,223485234901,55516285397,89326836157,42364619181,42361919835,84628523359])
       (.leaf [1773632,207872,398464,9779268,9779332,9779460,9779588,9779716,430788,9779972,9779220,20713496,57530394,39919648,125251876353,35991844417,35988188821,50941392597,213687340757,41761640917])))))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok56 : Closed box56.1 box56.2 := closed (t := data56) (by decide +kernel)

private def box57 : ℕ × ℕ := (15526174039823932009395632669320441923788898454735148855358694518210888343606036201472,16231909223437354666565250881331610580610116210614098398959199390904725686345916399616)
private def data57 : Tree :=
  .split 1
   (.split 2
    (.leaf [1837120,725120,1021056,818368,9617476,9617604,9617732,9617796,9617924,4838018,9618244,9617428,22192152,56573978,33452064,51366819329,203550471893,270130514389])
    (.narrow [⟨16,4,true,60440576⟩]
     (.leaf [1925184,254080,517120,722048,505024,8824900,8825028,8825156,8825220,9290244,4444802,9116484,9361428,30593048,55066650,33144864,22287658709,195296081621,234829849045,8067381693,7211739573,9539694943])))
   (.split 2
    (.split 3
     (.split 4
      (.leaf [18496,10368,11392,9408,104516,104644,100676,102852,2886,100868,66178,5382,99140,7750,104468,610330,337952,2981328385,105977253,2354677461,3034655189,106596777,144454107])
      (.narrow [⟨18,6,true,8634368⟩]
       (.leaf [18496,7168,7296,7360,102468,92356,49476,2630,102852,43974,102916,51842,44486,95044,11846,104468,311320,292890,348192,1821226709,2903017941,341309149,1755318817,375032233,1448774233])))
     (.split 4
      (.leaf [16448,10368,7296,5312,104516,104644,104772,104836,104964,62082,105284,104468,610330,360480,697824769,2310239745,2287568597,3101764053])
      (.narrow [⟨18,6,true,8634368⟩]
       (.leaf [16448,2176,7168,7296,3264,96324,59588,59652,37446,96644,96772,51842,97092,96276,299032,495642,364576,2156771029,1493731797,213297629,1021389277,211814945,359522819]))))
    (.narrow [⟨16,4,true,60440576⟩]
     (.split 3
      (.split 5
       (.leaf [1548352,260224,148480,869504,6979652,6979780,6660420,6660484,320326,9689604,4962946,4172612,2809414,10336276,45125656,60803098,15665184,252336844501,56783386325,71756712405,81551587757,99276714421,87117541851,33388887515])
       (.leaf [2523200,84096,654336,928960,6486084,5589188,5589316,5589380,10615300,3424898,9680262,6486788,10614804,25217048,57581594,24094752,318382288449,134557296341,119060412117,96381620693,28293020309,35465556693,63029541309,74656147893,74657960413,27115564611]))
      (.leaf [1658944,438400,547840,410752,212160,9310276,9246852,63684,9310468,9310596,1026822,1725318,9310724,4932226,9311044,9310228,22972440,54767642,34969632,56530638353,75298418389,116040513237,275365005781]))))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok57 : Closed box57.1 box57.2 := closed (t := data57) (by decide +kernel)

private def box58 : ℕ × ℕ := (15526174039823932009395632669320441923788898454735148855358694518210888343606044835840,16231909223437354666565250881318991437640798657046053885157508563720828047058512805888)
private def data58 : Tree :=
  .split 2
   (.split 3
    (.leaf [682048,683136,683200])
    (.split 4
     (.leaf [1462336,383104,896128,324800,9123908,8519876,8923460,9978244,9574916,5235330,6306564,3272262,10096660,30939160,59394074,19720224,19488306689,237239121621,226711079381,51699734957,68752380329,34577118499,38457625051])
     (.narrow [⟨18,6,true,8634368⟩]
      (.leaf [26688,7168,13504,114756,4420,129412,50118,129540,66178,40198,134534,43780,56132,22086,129044,161816,415770,2772864577,2294419157,879931101,2834506205,1954556449,160127405,703992233,1650510417,3395422497,405619167]))))
   (.narrow [⟨16,4,true,60440576⟩]
    (.leaf [2306112,601088,1000640,9404484,9404612,9404740,9404804,9404932,1568134,8361414,9405188,9404436,12097560,55320602,38385696,325298064961,224756852437,83429035733]))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok58 : Closed box58.1 box58.2 := closed (t := data58) (by decide +kernel)

private def box59 : ℕ × ℕ := (15526174039823932009395632669320441923788898454735148855358694518210925427934226464768,16231909223437354666565250881318991437640798657046053885157508563720865131386694434816)
private def data59 : Tree :=
  .split 2
   (.split 3
    (.split 4
     (.leaf [1757248,503936,967808,771264,9310276,9310404,9310532,9310596,9310724,4684418,9310980,9310228,27103256,54765594,34967584,3919050241,197040912085,261473470933])
     (.narrow [⟨18,6,true,8634368⟩]
      (.leaf [28736,9216,13504,129092,18628,18756,129412,129540,64130,62726,79238,42438,129796,129044,14360,477210,100384,3913715265,2697072341,275951325,3371377117,947923489,1360165379,3530783779])))
    (.split 4
     (.leaf [1718336,145536,101504,849088,9926660,6465732,6465860,684614,9927044,1549190,304070,9927172,5370498,1598726,4988294,9927428,9926676,19587096,40235034,37287968,5614048,22709532161,102697963073,108994082517,278854666709,96303492829,17191840221,101216952865])
     (.narrow [⟨18,6,true,8634368⟩]
      (.leaf [32832,5120,17600,112708,2244,113028,35782,115204,72386,68870,173446,90884,122900,423962,84000,106976,4517695041,155710981,2227310293,881702621,2227884509,218663389,236497373,158084541,1619012129,441014749,174115537,3126987041,81308123]))))
   (.narrow [⟨16,4,true,60440576⟩]
    (.split 3
     (.split 6
      (.leaf [2623552,1033216,867520,9687108,8708292,8091972,979526,4137348,4934084,8188420,2224770,9687876,9687060,27400216,56983578,33030176,48205565505,48202165909,83559802581,121412652757,156515125717,32115881389,52294031707])
      (.leaf [2383936,652288,1017024,8548356,1259588,7610564,7561476,49476,9644420,9644548,41604,8439174,9714436,9807892,17127448,46327834,38854688,5857888,276509920833,166308482773,81753209301,63351289565,8750158301,63354351171,4125731107]))
     (.leaf [2351168,662528,1150144,9467908,5296260,3205316,8503556,9468292,1315718,9468420,2327170,8183174,9468676,9467924,13686808,50016282,38647840,1755616,225037422145,24109919825,243282349781,111548223957,31675395805,31692169761])))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok59 : Closed box59.1 box59.2 := closed (t := data59) (by decide +kernel)

private def box60 : ℕ × ℕ := (15526174039823932009395632669295203637844387101240615178779742129158442176213498658816,16231909223437354666565250881306372294665604857119564722380247001852279518953378856960)
private def data60 : Tree :=
  .narrow [⟨2,2,false,6602752⟩,⟨2,4,false,41140224⟩]
   (.leaf [12352,12416,81988,59588,31046,59716,23110,82308,4870,27462,111172,47746,3398,113476,112660,665626,276512,1436022273,2377348609,2891548373,2363566549,908198325,81426869,81924447,944466271])
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok60 : Closed box60.1 box60.2 := closed (t := data60) (by decide +kernel)

private def box61 : ℕ × ℕ := (15526174039823932009395632669295203637844387101240615178779742129158442176213507293184,16231909223437354666565250881306372294665604857119564722380247001852242434625205862400)
private def data61 : Tree :=
  .split 2
   (.narrow [⟨2,4,false,41140224⟩]
    (.leaf [1302592,927872,269504,8814660,7739588,1401158,9140548,1075782,8270212,1946052,758276,9458244,5827202,10216260,11153428,65603610,30136352,186455160321,173572060673,275286427349,256571943381,24590224877,7923784125,38016520621,4508219735,41411111263]))
   (.split 3
    (.split 4
     (.leaf [14400,10368,4992,79940,16580,33094,84292,8774,92612,21318,109124,27332,95044,20038,161812,575514,1100477953,5799900673,482479765,2556004053,685844949,2183266981,1280006645,555796917,3045808557,2046169681,158082627,371327555,2623181147,484084055])
     (.leaf [186562624,9087104,869861444,731910340,138203462,870113604,137951814,1008064900,588059140,504949316,41976450,1004651332,4333126,1116432404,796667928,6567245850,3167232032,15738531739137,120215219841,11133786435137,11133775949461,120204734037,16511675492053,21447003556309,2783479290301,5399806433709,871219208539,4416707717471]))
    (.split 4
     (.leaf [10304,14464,4992,59460,47300,39238,86276,10822,96644,96836,8834,43714,97092,122900,722970,202784,1033369089,3451090433,3428419285,1625369045,699469293,206264765,1106645421,618301783,706871639])
     (.leaf [1728576,64704,8945668,8528004,8528132,418310,8946052,10138116,3943106,10259268,10444820,14743576,61440026,33597472,202762614273,185092011733,66245736149,220067301845,34700220861,4448111029,14984206679,28123556191])))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok61 : Closed box61.1 box61.2 := closed (t := data61) (by decide +kernel)

private def box62 : ℕ × ℕ := (15526174039823932009395632669295203637844387101240615178779742129158479260541688922112,16231909223437354666565250881306372294665604857119564722380247001852279518953387491328)
private def data62 : Tree :=
  .split 2
   (.narrow [⟨2,4,false,41140224⟩]
    (.leaf [12352,10368,38916,59460,82052,82244,16966,96644,96836,21122,43714,109380,110612,647194,331808,2174219777,1572042241,2824439509,2296457685,569778653,216142175,206268767]))
   (.split 3
    (.split 4
     (.leaf [12352,12416,63556,49348,43334,76100,14918,90500,17222,105028,45762,103236,3654,120852,704538,217120,1436022273,2847110657,3294201557,1893804501,820121021,898324909,551192919,841089367])
     (.leaf [1763392,88192,9132036,9132164,928006,9132292,9132420,928518,5030404,5030468,1196674,3713730,10062660,10287124,11202584,60514330,34301984,202292852225,201332356821,22557865685,274089937365,18929637821,11494541749,11494545751,18929641823]))
    (.split 4
     (.leaf [10304,12416,4992,100356,92292,8454,14726,92420,8710,100740,100932,17026,49858,101188,104468,616474,348192,1234695681,1639151105,494736901,2488895189,2699110869,232421853,227236317])
     (.leaf [1718336,63616,9332740,8167556,8167684,1167878,9333124,9333252,744066,5411522,9333572,10086420,15898648,59332634,35055648,177462572545,121335099093,111477110485,236441864661,31506964957,31506960861])))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok62 : Closed box62.1 box62.2 := closed (t := data62) (by decide +kernel)

private def box63 : ℕ × ℕ := (15526174039823932009504030282008738085871345696141580643295479854307054249711588278272,16231909223437354666673648494019906742692563452020530186895984727000891592451468476416)
private def data63 : Tree :=
  .narrow [⟨2,2,false,6602752⟩,⟨2,4,false,41140224⟩,⟨18,6,true,27934720⟩]
   (.leaf [1271872,1427584,656512,8671300,8671428,2777414,8671556,7856516,232198,2546502,2673156,7961156,814086,6740674,8672068,2778694,10633236,62550042,29145120,324768331265,256764380885,260866910677,54058418613,36991302069,51755745751])
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok63 : Closed box63.1 box63.2 := closed (t := data63) (by decide +kernel)

private def box64 : ℕ × ℕ := (15526174039823932009504030282008738085871345696141580643295479854307054249711596912640,16231909223437354666673648494019906742692563452020530186895984727000854508123295481856)
private def data64 : Tree :=
  .split 2
   (.narrow [⟨2,4,false,41140224⟩,⟨18,6,true,27934720⟩]
    (.leaf [12352,10368,3200,3264,86020,20548,61636,106820,106884,18948,88644,64194,107332,106516,626714,364576,1570240001,1572042241,2421786325,3168872917]))
   (.split 3
    (.split 4
     (.leaf [1097792,1462400,437120,355456,8015876,8016068,2402566,461126,9363780,9363844,1516294,10879556,6836930,2190084,5962564,2729542,10878996,63993882,27881504,335908402689,265555642069,258719427029,49665497533,44183542189,60772391255])
     (.narrow [⟨18,6,true,25903104⟩]
      (.split 5
       (.leaf [18496,2176,7296,84036,71876,14662,84292,12870,96644,102980,47810,92932,7750,102420,176152,600090,315424,1503131137,743962325,1687008981,2299038165,239168941,421579181,419936607])
       (.leaf [1505344,416896,10115140,10115204,10115396,10115460,10115588,166532,468230,10115844,10115092,16431128,42991642,37992480,8505696,8505824,57941685761,82162742849,4588377665,86718926481,30879364821,295162120661]))))
    (.split 4
     (.leaf [10304,14464,4992,92164,110852,110980,111172,66242,74500,37700,110612,651290,385056,832042497,2377348609,2488895189,3303090645])
     (.narrow [⟨18,6,true,25903104⟩]
      (.leaf [1773632,104576,10356740,10356868,10356996,10357124,10357252,5177988,10357572,10356756,2191384,60917786,38895648,250544125441,36920585873,304625422737,58318124757,111342892757]))))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok64 : Closed box64.1 box64.2 := closed (t := data64) (by decide +kernel)

private def box65 : ℕ × ℕ := (15526174039823932009504030282008738085871345696141580643295479854307091334039778541568,16231909223437354666673648494019906742692563452020530186895984727000891592451477110784)
private def data65 : Tree :=
  .split 2
   (.narrow [⟨2,4,false,41140224⟩,⟨18,6,true,27934720⟩]
    (.leaf [12352,10368,3200,3264,53252,51268,75908,28868,104772,104836,105028,62146,35588,70468,104468,612378,356384,1503131137,1572042241,2354677461,3101764053]))
   (.split 3
    (.split 4
     (.leaf [8256,12416,2944,102404,102532,18694,31110,102660,102788,102980,60098,103172,102420,598042,352288,1301804545,766735873,1031607813,2287568597,3034655189])
     (.narrow [⟨18,6,true,25903104⟩]
      (.leaf [1720384,125056,218240,10174468,10174596,10174724,10174852,10174980,5087876,10175236,10174484,6776856,59854874,38217760,205178533377,36585041557,298585624981,54358701781,112349525717])))
    (.leaf [12352,8320,110596,110852,110980,111108,55940,111364,110612,653338,385056,2241328641,900953665,2423066261,1424871829,1827525077]))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok65 : Closed box65.1 box65.2 := closed (t := data65) (by decide +kernel)

private def box66 : ℕ × ℕ := (15526174039823932009395632669320441923783022208376704206383123783526163286131959857152,16231909223437354666565250881331610580604239964255653749983628656220000628871840055296)
private def data66 : Tree :=
  .narrow [⟨2,2,false,6602752⟩,⟨2,4,false,41140224⟩]
   (.leaf [1038400,1251456,425152,7819268,872516,2830468,5859524,2160966,3700996,4991300,8692100,2161414,8692228,7004802,2161990,10851140,10850324,63830042,29214752,47002940929,293428491777,266763601621,252679629269,65672370645,70804793695])
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok66 : Closed box66.1 box66.2 := closed (t := data66) (by decide +kernel)

private def box67 : ℕ × ℕ := (15526174039823932009395632669320441923783022208376704206383123783526163286131968491520,16231909223437354666565250881331610580604239964255653749983628656220000628871848689664)
private def data67 : Tree :=
  .narrow [⟨19,5,true,25903104⟩]
   (.split 1
    (.split 2
     (.narrow [⟨2,4,false,41140224⟩]
      (.leaf [1202240,1233024,713920,9541636,9541828,2439494,9541956,7725444,1817028,2440006,9542148,7328386,2024710,857414,865670,9876292,2106950,9875476,58087450,32620576,230346159617,28341341761,198916540117,354685102549,10173340117,10943687007]))
     (.split 3
      (.split 4
       (.leaf [1271872,1337472,859328,8280068,8280260,2640198,8642884,8643012,2278214,3254788,4346436,7174786,3319110,1305348,9616196,10919956,64235546,26441760,345639187969,273273161429,240667142613,79078106605,19131961691,10565709147,79068563799])
       (.leaf [1806400,239744,531648,10094596,10094788,10094916,10094980,10095108,2865794,2865924,7230276,472646,10094612,10246168,59383834,37916704,108340442625,72232382081,72223411793,64562751189,77117372117,283015416277]))
      (.split 4
       (.leaf [1364032,1106048,777408,10182660,4661444,510214,10692932,10692996,10191364,5560962,503046,10943300,11118612,61411354,35416096,72638526977,254304024065,14854303361,221599336149,300595358165,22213555885,11638214125,12702501357,37069265489,17798170967,7149322583])
       (.leaf [1673280,159872,552128,10102788,10102916,10103044,10103172,6945284,3947140,7895812,2208580,10102804,14047256,59428890,37945376,140015826433,296840794453,49661081301,152077973205]))))
    (.split 2
     (.narrow [⟨2,4,false,41140224⟩]
      (.leaf [12352,12416,11456,100356,20612,80068,2310,100676,100740,2886,100868,60034,21830,38278,88836,13124,3654,100372,589850,344096,1907586561,1229360705,2220459733,3034655189]))
     (.split 3
      (.split 4
       (.leaf [10304,12416,7360,86020,32900,55492,28934,88388,88452,29510,88580,74370,30022,64260,41796,11846,104468,614426,305184,3048437249,2421786325,2967546325,551682549,148539735,438436183])
       (.leaf [1708096,137344,339136,10178564,10178692,10178820,10178948,9026052,3986052,7971588,2206532,10178580,9541656,59873306,38228000,181958866433,299726475605,52949415637,149997598421]))
      (.leaf [14400,8320,11456,102404,102596,35076,67908,35204,68036,102916,103044,103172,102420,600090,354336,966260225,1840477697,2221739605,2968375637]))))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok67 : Closed box67.1 box67.2 := closed (t := data67) (by decide +kernel)

private def box68 : ℕ × ℕ := (15526174039823932009504030282033976371809980803277669670898861508674775359630049476608,16231909223437354666673648494045145028631198559156619214499366381368612702369938309120)
private def data68 : Tree :=
  .split 0
   (.narrow [⟨2,2,false,6602752⟩,⟨2,4,false,41140224⟩,⟨18,6,true,27934720⟩]
    (.leaf [8256,16512,12292,57412,10436,4422,69956,70020,47878,70148,62726,72516,50694,124948,739354,231456,295171585,699627009,1229360769,2907082305,2899955345,1222233681,643881429,1770744285,1749772759,134229343]))
   (.narrow [⟨19,5,true,25903104⟩]
    (.leaf [1065024,1214592,347328,8562692,3434692,8356164,8356228,8356356,4262532,1160454,2274694,8563460,2448902,1203846,12054548,70696986,27062304,431061634689,74512240193,390722080337,8337084881,80008577525,1217010221,52646257117,6785481043,114435424727]))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok68 : Closed box68.1 box68.2 := closed (t := data68) (by decide +kernel)

private def box69 : ℕ × ℕ := (15526174039823932009395632669295203637850263347600427997977536790923285019470324498432,16231909223437354666565250881306372294671481103479377541578041663617122362210204696576)
private def data69 : Tree :=
  .split 1
   (.split 2
    (.leaf [1521728,231552,808064,9377860,6613188,809286,7422276,2812486,6766980,7934468,3470342,4473538,8624964,1611334,9377812,30404632,55167002,29999136,24387253761,237440448213,169198782933,21489651125,39746342381,50974494125,26279053737])
    (.narrow [⟨16,4,true,60440576⟩]
     (.leaf [16448,2176,7296,100420,100548,100612,100740,100932,51906,101188,100372,118808,585754,372768,1637348865,1282584277,814593749,2835909077])))
   (.split 2
    (.split 3
     (.split 4
      (.leaf [14400,8320,9344,104516,90308,82244,14918,94596,4870,4934,104964,70338,86852,20038,108564,639002,299040,899151361,2578675201,2623112917,2632002005,373386669,291140013,614216155])
      (.narrow [⟨18,6,true,8634368⟩]
       (.leaf [14400,2176,7168,9344,86084,30916,43332,55878,17094,98692,23430,98820,47810,78660,9798,98324,276504,577562,294944,759598609,2492315349,487098837,1625225693,425357741,307923369,205040095])))
     (.leaf [1339456,788608,490624,10504260,7710916,6828292,1442116,2794054,8792452,1317766,8231428,2274310,6273730,10505028,10504212,61790234,36536352,94985778689,186322744833,43168837137,263948449493,194297498069,32028823021,59555490269]))
    (.narrow [⟨16,4,true,60440576⟩]
     (.leaf [18496,2176,5248,98372,98436,98564,98692,11014,19334,98820,51906,99140,98324,100376,577562,368672,1368913409,625380881,1077765845,948811477,2903017941])))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok69 : Closed box69.1 box69.2 := closed (t := data69) (by decide +kernel)

private def box70 : ℕ × ℕ := (15526174039823932009395632669295203637850263347600427997977536790923285019470333132800,16231909223437354666565250881306372294671481103479377541578041663617085277882031702016)
private def data70 : Tree :=
  .split 2
   (.split 3
    (.split 4
     (.leaf [1466432,352384,953472,9168964,8411332,8411460,1446470,9857412,9976324,5358274,5284676,4572742,10240020,27826200,60237850,18632736,54988895745,244017116885,221677914581,3897252285,56061811117,104387187113,45436946907,10619427163])
     (.narrow [⟨18,6,true,8634368⟩]
      (.leaf [16448,13440,77892,32964,16644,47428,8902,113028,4998,113156,45762,45892,34374,118804,360472,698394,697824769,155618833,3636596437,688425437,2106284461,1583483169,1082698203])))
    (.split 4
     (.leaf [1867840,242816,1214468,9461828,45252,9509124,1169990,10678660,203654,10678788,5683906,10679108,10678292,8308760,60631066,40103968,219674048001,130532505301,94565676757,272747760085,38332453341,11760837153,826284547,6643789331])
     (.narrow [⟨18,6,true,8634368⟩]
      (.leaf [18496,3200,114756,16578,37574,135556,23302,134022,119300,76418,115524,135188,565274,1100477953,766735873,1759340049,1628450321,1958874837,1418573533,2567473629,1283467809,555796973,3932293409,1006644755,469932511]))))
   (.narrow [⟨16,4,true,60440576⟩]
    (.leaf [1779776,91136,121984,4911108,5003332,9244804,9244932,9914756,1031046,10635780,670402,9915204,10635284,17672216,62564378,28835872,217191020033,33777159697,89732067029,258851606229,23694367165,21984496093,93380516131]))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok70 : Closed box70.1 box70.2 := closed (t := data70) (by decide +kernel)

private def box71 : ℕ × ℕ := (15526174039823932009395632669295203637850263347600427997977536790923322103798514761728,16231909223437354666565250881306372294671481103479377541578041663617122362210213330944)
private def data71 : Tree :=
  .split 2
   (.split 3
    (.split 4
     (.leaf [1826880,30848,253056,8853508,1099844,8853700,8853764,1100358,9953668,10138116,5374658,9954116,428174,10137620,8880152,59631642,37384224,208198432257,132411553493,87183701717,238656457173,44305142237,6044735933,5809723869])
     (.narrow [⟨18,6,true,8634368⟩]
      (.leaf [2189376,203776,455808,9861188,2294020,4913862,12679556,453382,5847942,10150404,5692034,2194114,9661188,12714004,73887770,9457696,248061097473,191617207825,5121766917,250664324821,100873909981,112690395613,50281875933,5041564193,82891379181,5133177561,256664275233,2631444955,69860497887])))
    (.split 4
     (.leaf [18496,106500,10372,47300,59652,23046,21126,102788,9094,107012,29314,29378,107332,106516,73752,550938,397344,2375546369,1418573525,2500364757,805828317,685844957,419439137,268447251])
     (.narrow [⟨18,6,true,8634368⟩]
      (.leaf [20544,57412,67778,53894,127364,162694,59908,78466,58180,126996,561178,90592,96864,832042497,1303606785,886924817,4447022609,339568341,606252765,2156771037,151554525,2233518573,98732561,1986136353,1275080159]))))
   (.narrow [⟨16,4,true,60440576⟩]
    (.leaf [1824832,13312,109696,9762820,9177220,9177348,586246,9763204,2048902,9763332,2542274,9763652,10219540,8833048,60119066,39847968,211017004545,67130265105,74427754197,216036150997,93569683925,18422026717,15810480605]))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok71 : Closed box71.1 box71.2 := closed (t := data71) (by decide +kernel)

private def box72 : ℕ × ℕ := (15526174039823932009395632669320441923788898454736517025580918445291006129388785696768,16231909223437354666565250881331610580610116210615466569181423317984843472128665894912)
private def data72 : Tree :=
  .split 1
   (.split 2
    (.split 3
     (.split 4
      (.leaf [16448,8320,7296,5312,104516,104644,104772,104836,104964,62082,105284,104468,610330,360480,697824769,2310239745,2354677461,3101764053])
      (.narrow [⟨18,6,true,8634368⟩]
       (.leaf [12352,7168,5248,108612,20804,76358,115076,15110,58246,115204,66178,32134,109380,114708,407578,434208,295171585,2243130881,893816337,1955444437,889752021,2497784285,1553992225,618298077,1046121041])))
     (.leaf [1323072,784512,238784,10299460,7323844,9031940,2976326,7870852,4018950,820102,6164996,4135942,5377286,10300228,10299412,60590106,35827744,63513523841,26861383313,327777980753,1836934661,141024261637,194692101845,45400762837,97527074285]))
    (.narrow [⟨16,4,true,60440576⟩]
     (.leaf [1601600,161920,310400,101568,5677060,4163652,9842820,9842948,9843076,1501958,2943878,9843204,5200514,9843524,9842708,7417880,57894938,36966432,125386094081,96456838673,60264281813,142347187925,290330282453])))
   (.split 2
    (.split 3
     (.split 4
      (.leaf [12352,10368,5248,3264,104516,104644,104772,94596,2822,7046,104964,62082,105284,104468,610330,360480,1100477953,1773368833,222727697,2354677461,3101764053])
      (.narrow [⟨18,6,true,8634368⟩]
       (.leaf [1546304,607232,2062340,8054852,7856710,10948996,1379078,5610374,10949124,1432194,480518,3851654,10120004,10948628,33941530,38002720,15692256,15082080,13381400065,223366837761,6605207169,57735024145,126178938449,27189268773,46926432725,1207971549,84764362461,238117005789,34728186333])))
     (.leaf [14400,10368,104516,104644,104708,104836,104964,53892,105284,104468,618522,364576,2576872961,498300417,2288848469,3035484501]))
    (.narrow [⟨16,4,true,60440576⟩]
     (.leaf [18496,2176,40964,61508,100484,100612,2566,102788,13062,27526,102916,23172,3334,7558,103236,104468,608282,383008,2174219777,692489873,215600721,2568425813,738209493,1351464661,419989973,95316445,106596829])))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok72 : Closed box72.1 box72.2 := closed (t := data72) (by decide +kernel)

private def box73 : ℕ × ℕ := (15526174039823932009395632669320441923788898454736517025580918445291006129388794331136,16231909223437354666565250881331610580610116210615466569181423317984843472128674529280)
private def data73 : Tree :=
  .narrow [⟨19,5,true,25903104⟩]
   (.split 1
    (.split 2
     (.split 3
      (.split 4
       (.leaf [20544,2176,13504,86020,22596,53444,53572,108932,15238,92676,60034,38150,60806,109316,108564,163864,481306,249888,563607041,1430687297,1955444437,1762167253,472035037,1354148317,889201185,436212305,1358230819,222303811])
       (.narrow [⟨18,6,true,8634368⟩]
        (.leaf [36928,3072,23744,106564,129412,97222,117252,62082,70918,210310,68356,129044,387098,3980824129,1557778001,226321925,351794709,1287786197,1351464669,2429211101,2088774177,414585325,361454293,1845498449,575232477,308332969,3261204769,442632489])))
      (.leaf [2361408,174208,765120,9068612,8362244,1831494,15046,11209092,9069060,6365828,3327238,2184582,9069316,11208724,6264856,60045338,34062368,159410288129,188251074129,259326939473,51900147205,76257070661,33322028701,32833020449,70147688941,32841407057,60022237661]))
     (.narrow [⟨16,4,true,60440576⟩]
      (.leaf [2076736,494592,976064,9367556,9367684,9367812,9367940,1966982,9368068,2431618,7118214,9368324,9367572,11030552,55107610,38238240,28615112193,168733085249,64438783569,31006568149,227176222421,64302262741,64243110357])))
    (.leaf [1906752,75904,238784,10016836,8345732,6470,8345860,930438,10021252,8212996,8282756,50566,10369796,608398,10369044,6068248,60194842,37625888,231149663745,88602117,1547087397,167581544021,265568063829,54827953885,13591161309,2902467105,17944979805,3309311555]))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok73 : Closed box73.1 box73.2 := closed (t := data73) (by decide +kernel)

private def box74 : ℕ × ℕ := (15526174039823932009395632669295203637844387101239247008557836754031792845218284240896,16231909223437354666565250881306372294665604857118196552158341626725630187958164439040)
private def data74 : Tree :=
  .split 1
   (.split 2
    (.leaf [16448,4992,55364,30916,61766,67908,84420,33606,92740,99012,17734,107332,139284,426008,286746,1637348865,972432009,687236757,955672149,76396245,1292405205,2023142053,361458317,2765781421,291140021,710576713,2358686291,1823875419,1703635287])
    (.narrow [⟨16,4,true,43171840⟩]
     (.leaf [18496,2176,9088,7168,65604,2244,41286,51524,33350,96708,9030,96836,107204,97092,129044,600088,229402,769292937,754345621,754345557,822643157,2433813157,3168434605,769288777,2423327315,2153419099,1104836951])))
   (.split 2
    (.split 3
     (.leaf [16448,3072,96324,96452,14662,14790,43460,82758,90692,90820,13638,105284,139284,434200,286746,1033369089,897410577,3126909573,687236757,485910101,344831701,1158187477,1415217581,1499099573,1037724249,1582991945,829170259,139160027,3038828891,428566871])
     (.split 4
      (.leaf [12352,12416,67652,61636,88390,61764,68036,88902,98884,54598,99140,54854,137236,575514,4457723393,442145417,415370901,415370837,1817806549,2699110869,882291365,102892973,2228910509,962228661,442141257,882291283,2228914523,102890843,962232663])
      (.split 5
       (.leaf [22592,5120,129092,108740,90436,21062,37252,86468,2886,123460,127812,133140,92184,591898,3247961601,368452233,912317061,214044309,350053973,1754117845,3037235669,811237805,762061395,3462453515,350357067,139160027,757127515])
       (.leaf [1808448,249984,388096,8210500,8136836,1173830,8386820,74246,8460676,924422,9972228,625282,9384772,10706964,23037976,62978074,26220576,55458657793,92698834497,92690099861,178584202965,192686885333,48466917805,49549046197,40284248411,2777377111,35706857823]))))
    (.narrow [⟨16,4,true,43171840⟩]
     (.leaf [1792064,1271936,861056,861184,10543172,9433220,9433348,1110534,10543556,10543684,10543940,11116564,65394714,33267744,298193221121,260391679701,251474250197,55244913069,55244917083])))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok74 : Closed box74.1 box74.2 := closed (t := data74) (by decide +kernel)

private def box75 : ℕ × ℕ := (15526174039823932009395632669295203637844387101239247008557836754031792845218292875264,16231909223437354666565250881306372294665604857118196552158182350748858876236223905792)
private def data75 : Tree :=
  .split 3
   (.leaf [18496,9088,9216,77892,4292,4420,21062,78276,98884,115396,99140,133140,755736,180250,616697557,2761339557,1099655821,2562068909,1099651673,696998325,2761339475,2562072923,697002327])
   (.split 4
    (.leaf [16448,2944,45124,82246,94532,94660,15174,15302,105028,90820,88900,13894,139284,436248,286746,1033369089,1582996105,897410565,485910165,687236693,344831701,1158187477,829170341,1037728397,139155949,2971716013,495671733,3126905425,1482330459,1499103575])
    (.split 5
     (.leaf [20544,9088,9216,108612,24772,39236,37446,108996,109124,88772,109380,129044,557080,260122,838214281,418801301,823307861,1362104789,1821815461,629893773,2427851181,442550857,2425795155,1164714275,2427855195])
     (.split 6
      (.leaf [22592,13184,5120,71748,16710,55620,51782,111044,29638,111172,78532,72516,7750,118804,493592,421914,979425929,957525653,954033749,1287786197,359408293,435561101,3307260333,1650510417,359407907,2085316955])
      (.split 8
       (.leaf [20544,3072,51268,49348,33094,71940,72068,11014,59908,33348,82756,120852,389144,716826,1302418945,3499542229,482479829,2365268397,694530485,1620080987,1097187671])
       (.narrow [⟨14,0,true,48758784⟩,⟨14,2,true,22855680⟩,⟨16,4,true,48758784⟩]
        (.leaf [14400,79940,63684,43334,90436,90500,33542,51716,74308,51972,74564,178196,368666,2442040833,4792008193,5176475349,285495765,566594189,405277165,271059389,1213399593,2567618989,2035479073,1297353141,536882771,2085818891,2627307867,1431574871]))))))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok75 : Closed box75.1 box75.2 := closed (t := data75) (by decide +kernel)

private def box76 : ℕ × ℕ := (15526174039823932009395632669295203637844387101239247008557836754031829929546474504192,16231909223437354666565250881306372294665604857117512467047070387208837067673030787072)
private def data76 : Tree :=
  .split 4
   (.leaf [14400,4992,81924,49348,24902,28996,19014,72132,35654,98884,78532,99076,3654,135188,458776,370714,1436022273,442145417,687236757,418801237,1015920341,822643157,1956033189,2293633453,428563033,898324917,703992393,1553379923,2698676571,559579479])
   (.split 5
    (.leaf [22592,4992,13312,112708,55492,43462,53830,74180,23366,74308,111300,5446,113476,120852,479256,342042,2187385477,1492543125,1427287637,348262101,2085312941,368448089,1516292681,359407907,359408211,3374373211])
    (.split 6
     (.leaf [20544,7040,7168,92228,37060,25030,33092,37446,82372,11078,100932,105156,92996,122900,534552,339994,241228425,1225961109,1021142613,683806421,2023142053,2360742317,629889461,1240863305,1217835603,292299043,2696290651])
     (.split 8
      (.leaf [20544,2944,71684,71812,10502,49476,51652,33606,82500,60164,33604,120852,389144,716826,1302418945,3499542229,482479829,1620076973,1097183669,2365272411,694534487])
      (.narrow [⟨14,0,true,48758784⟩,⟨14,2,true,22855680⟩,⟨16,4,true,48758784⟩]
       (.leaf [14400,90116,90308,33030,63812,80324,43846,51716,74308,51972,74564,178196,368666,2442040833,4792008193,536882853,5176475349,285495765,2085814825,2627303853,1431570869,566590041,2035483139,1213403659,405281243,2567623003,1297357143,271063391])))))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok76 : Closed box76.1 box76.2 := closed (t := data76) (by decide +kernel)

private def box77 : ℕ × ℕ := (15526174039823932009395632669295203637844387101239931093668948717571888822437849251840,16231909223437354666565250881306372294665604857118196552158182350748895960564405534720)
private def data77 : Tree :=
  .split 4
   (.split 5
    (.leaf [20544,118788,94404,10566,96580,10822,119236,9030,119364,7494,125764,135188,83992,612378,3449288193,375036553,348262037,350053973,1955444437,2768800213,680964773,1152782765,375441993,680964691,2789304611,1155172699,224035159])
    (.leaf [1826880,215168,332672,8228868,8228996,420102,5705988,2079044,7784900,865094,9275972,242372,4385540,5796676,10881044,24934424,64002074,24883232,60357604865,98738632257,98729897621,193885023957,154770377173,48860191165,38002543021,52560562523,63977455959]))
   (.split 5
    (.leaf [20544,2944,5120,92164,80004,80132,10758,92548,102980,105284,104468,155672,614426,372768,1637348865,2561144533,1964732885,440494517,407595359])
    (.split 6
     (.leaf [2285632,725888,510976,7911428,5032068,5032196,2880006,7911812,9519684,1731202,8842052,10229780,40759320,60180506,21428256,255090058965,40546471637,96318474709,52685396413,87260449197,82018967899,35737697627])
     (.split 8
      (.leaf [1704000,10641412,10641540,10641668,10641796,10641924,10642180,10641428,62597146,43434016,81698838017,85787235969,85787235905,33777159701,52027207317,52027207253,8998966997,85576519381,12161481173,242013999573])
      (.narrow [⟨14,0,true,48758784⟩,⟨14,2,true,22855680⟩,⟨16,4,true,48758784⟩]
       (.leaf [22592,77828,67716,37126,67844,78212,37638,115204,25218,25282,115460,129044,788506,3247347201,1302347265,3632971477,1692170709,82964981,202947061,807930301,424937909,293700061,2587158819,357833047,875043167])))))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok77 : Closed box77.1 box77.2 := closed (t := data77) (by decide +kernel)

private def box78 : ℕ × ℕ := (15526174039823932009504030282008738085871345696140212473073574479180404918716373860352,16231909223437354666673648494019906742692563452019162016673920075897470949734304890880)
private def data78 : Tree :=
  .split 3
   (.split 4
    (.leaf [16448,4224,4992,9344,90180,90308,8518,45380,68036,19270,94788,47812,58180,30278,124948,587800,339994,828015241,1918540421,348262037,824884821,811173589,685844949,1213890989,1901752757,375032393,1902912083,1440381259,1571887451])
    (.narrow [⟨18,6,true,25903104⟩]
     (.leaf [16448,13312,5248,96324,96452,51588,39750,96772,96964,24006,84804,18118,137236,682008,86042,1435200137,3395345029,891993685,755534293,1415217581,1767535029,777685577,3379307091,562784587,708933979,1965087067,301343063])))
   (.split 4
    (.leaf [12352,16512,4992,7296,65604,65732,12614,78148,76164,109124,29378,64324,15942,141332,831514,5867009537,4636378837,1624930733,1968861621,979016011,900798811,358252891,890313055])
    (.narrow [⟨18,6,true,25903104⟩]
     (.leaf [1546304,327808,125952,1027200,7438404,7381188,7381316,57926,7438724,10910212,117442,5040964,1734214,10909716,38567960,64180250,16896032,94108028545,94102877781,263478687445,96382646701,113772229045,96406174043,19284111711])))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok78 : Closed box78.1 box78.2 := closed (t := data78) (by decide +kernel)

private def box79 : ℕ × ℕ := (15526174039823932009504030282008738085871345696140212473073733755157139146110141399040,16231909223437354666673648494019906742692563452019162016674079351874205177128072429568)
private def data79 : Tree :=
  .narrow [⟨16,4,true,43171840⟩]
   (.split 3
    (.split 5
     (.leaf [682048,682880,683136])
     (.split 6
      (.leaf [16448,9088,7168,92228,14468,51396,8518,8710,55748,45894,109124,109252,36294,92996,139284,692248,36890,492470921,546751017,623558229,1023887829,3564178085,1817870765,89813593,1171941961,1775921589,3507554899,3034220891])
      (.split 8
       (.leaf [1611840,524416,93056,263168,56448,4325380,4331716,4032838,3764548,3760580,4600646,8993284,5163716,576838,8350468,12120084,36384792,71229466,36390841985,44045522497,88608675393,209013385,132283192981,36190293589,227978098389,375036565,123550390701,171155734965,142089214299,353438295,131544736095])
       (.narrow [⟨14,0,true,40124416⟩,⟨14,2,true,31490048⟩,⟨16,4,true,40124416⟩,⟨18,6,true,31490048⟩]
        (.leaf [14400,4224,7040,9216,79940,80068,37190,117188,113220,113284,5382,48582,109380,196628,71706,9556737537,688370313,5838483109,689253973,611390893,3224422829,2238495321,1576428105,3575718483,94200139,2635305307,2626283991,939535735])))))
    (.split 5
     (.leaf [2015296,403584,760704,914560,7862340,7862468,8845636,8845700,9484868,4317890,6656772,1094468,9484308,35911704,55793690,28909600,148653649621,100135712469,163291800021,37586895277,21027778997,5464201563,36525115863])
     (.split 6
      (.split 8
       (.leaf [1769536,432256,115584,187392,5414980,5415108,2615622,5800260,2943364,2857412,2231110,8206916,3488452,8291140,11796500,41408536,69396506,102091198081,22839121473,22828635797,102087706197,34366117589,227374118613,190063661485,78813938101,18540978523,158925152603,85801650519,19063861599])
       (.narrow [⟨14,0,true,40124416⟩,⟨14,2,true,31490048⟩,⟨16,4,true,40124416⟩]
        (.leaf [14400,14464,4992,5120,67652,49348,39238,59652,72132,37702,107076,19140,107332,151572,675866,6402620929,77502101,3025049301,274097877,1021235669,68967077,816820901,420713101,342336041,2361029037,1167937973,103217737,1286582867,2226815323,908527959,405854559])))
      (.split 8
       (.leaf [1726528,927872,656256,50176,775296,7114820,7114948,5538052,4622660,10160516,11624964,6054532,2409156,7115524,11624468,68380698,26724384,204707010113,380924186257,41431778821,5925946949,170414380613,19538276829,99802239405,48010969525,84101603799])
       (.narrow [⟨14,0,true,40124416⟩,⟨14,2,true,31490048⟩,⟨16,4,true,40124416⟩,⟨18,6,true,31490048⟩]
        (.leaf [10304,10368,2944,3072,108740,12614,53572,53700,66310,66116,25220,19718,36166,103172,167956,540698,7207927297,1686778529,2298983049,1360342613,1549166293,2031325661,1763346857,429740469,1762890075,872427095,1747062359,1149888983,1476406647]))))))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok79 : Closed box79.1 box79.2 := closed (t := data79) (by decide +kernel)

private def box80 : ℕ × ℕ := (15526174039823932009504030282008738085871345696140212473073574479180442003044555489280,16231909223437354666673648494019906742692563452019162016673920075897508034062486519808)
private def data80 : Tree :=
  .split 3
   (.split 4
    (.leaf [1136704,1777792,195456,644224,6518852,6518980,1866054,6621508,6472132,1762118,10476100,3721922,6251332,2133574,14022676,82485274,581258409473,459500259029,132747264429,210543210933,84328225099,79562873179,49825872219,113230551391])
    (.narrow [⟨18,6,true,25903104⟩]
     (.split 5
      (.leaf [18496,5120,11392,108612,108740,51654,37188,70084,2886,41476,31300,82628,5446,64324,126996,548888,305178,93844993,3187024517,1019350677,1695723093,708929957,1692039605,2113282379,750542411,1774450251,1481337307])
      (.split 8
       (.leaf [16448,4224,3072,3200,71684,2116,73924,6470,61764,51652,17222,76292,25284,15686,19204,60228,118804,405528,698394,1364284993,1353799317,2559424213,808278445,1630357941,1238399307,828752219,477169115,613448031])
       (.narrow [⟨16,2,true,22855680⟩,⟨16,4,true,48758784⟩,⟨18,6,true,22855680⟩]
        (.leaf [12352,8320,7168,75844,75972,24902,18756,94660,6982,96772,4676,33476,3526,101188,170004,567322,1099863553,6805274113,2922828421,2691225301,283250093,2757394861,355289525,1912607321,1032739411,67120715,1680349659,760486235,2577238359]))))))
   (.split 4
    (.leaf [1071168,1538176,531328,509056,7430148,7430340,788742,7430468,7430532,789254,12026436,4852418,4897540,3320644,12025876,70742042,25841696,455160854017,359843595989,97456826837,97077258677,53575578037,76581089751,45047945567])
    (.narrow [⟨18,6,true,25903104⟩]
     (.split 5
      (.leaf [1744960,256128,947328,9871428,9871556,9871684,9871748,9871876,4999874,9872132,9871380,13506584,58062874,37072928,139076302337,20742403797,187377235669,279190211029])
      (.leaf [1638464,417920,433152,617600,10147908,10147972,10148100,10148228,10148356,367236,1103110,10148612,10147860,11331608,59686938,38111264,83370702401,85253232193,168591740565,20671803093,33093957333,266775071189]))))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok80 : Closed box80.1 box80.2 := closed (t := data80) (by decide +kernel)

private def box81 : ℕ × ℕ := (15526174039823932009504030282008738085871345696140212473073733755157176230438323027968,16231909223437354666673648494019906742692563452019162016674079351874242261456254058496)
private def data81 : Tree :=
  .narrow [⟨16,4,true,43171840⟩]
   (.split 3
    (.split 5
     (.leaf [1970240,399488,707456,928896,8751108,8751300,8022340,2507140,5579204,9538116,4061890,6310660,1039172,9537556,37414936,56100890,27181088,154693447381,104564897493,140340568533,27821935013,47602889141,49632319835])
     (.split 6
      (.split 8
       (.leaf [18496,4224,3072,71684,28804,41156,8454,61764,51652,19270,80452,39620,82756,118804,397336,698394,1159466625,290543169,280057493,1155974741,2492315349,1143822765,1571635637,900550987,100018523,1361926491,474706271])
       (.narrow [⟨14,0,true,40124416⟩,⟨14,2,true,31490048⟩,⟨16,4,true,40124416⟩]
        (.leaf [12352,12416,2944,7168,65604,63620,2244,37190,28996,94660,11078,102980,33476,103236,170004,526362,8013233665,2751475365,211719829,2690016981,81711573,3090205101,1503482457,295522741,237435465,1230973523,409448971,2168727899,1753868759,908527959,340488543])))
      (.split 8
       (.leaf [1710144,927872,560000,50176,808064,9517060,9517252,6926660,6926788,11684356,8761988,7344900,11769876,69240858,26013728,373150258753,43176609297,12636833361,135775506053,249927683733,55399981493,6059547101,15243309533,6193760733,100624318901,84927885659])
       (.narrow [⟨14,0,true,40124416⟩,⟨14,2,true,31490048⟩,⟨16,4,true,40124416⟩,⟨18,6,true,31490048⟩]
        (.leaf [14400,14464,2944,5120,3200,51268,51396,41286,51524,51652,41798,90692,10948,90884,141332,864282,5060443649,1157428865,1159016021,1076014805,2421581525,745608621,942721453,1436373429,839823707,899506523,671100279,1284106591])))))
    (.split 5
     (.leaf [1982528,372864,691072,195584,691328,9179140,9179268,9179396,9179524,9179716,4944578,9179908,9179156,29079576,53995546,34476064,65502275285,132012422869,64974672341,200337295829])
     (.split 6
      (.leaf [1855552,426112,242560,437248,10065924,10066052,10066180,10066308,10066500,268996,441670,10066756,10065940,13879320,59209754,37804064,75582582401,3913715329,76726924865,7403376209,7403376197,84101680789,72092757589,57313242837,263755172309])
      (.leaf [14400,8320,4992,5120,5248,100356,100484,100612,100740,4870,2886,100868,100996,101124,100372,507930,378912,43616,43744,2373785153,491163217,1554214549,2903970197]))))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok81 : Closed box81.1 box81.2 := closed (t := data81) (by decide +kernel)

private def box82 : ℕ × ℕ := (15526174039823932009504030282008738085871345696140212473073574479180404918716382494720,16231909223437354666673648494019906742692563452018477931562808112357412056842938777600)
private def data82 : Tree :=
  .split 4
   (.split 5
    (.leaf [682048,682880,683136])
    (.split 6
     (.leaf [18496,11136,3200,83972,67780,18758,28996,49604,54086,102980,103108,38342,88836,133140,618520,133146,1239054985,1225961045,1023969749,472234661,2291577509,1622544813,93018713,1770740149,1240863305,2694230611,2765785435,98203991])
     (.leaf [1765440,778368,656256,638080,6920196,6920388,1118534,7856452,6715844,183110,7432772,4770500,609606,8119044,12060692,33943576,70942746,172688944769,93500649045,79211458133,222542280405,112821932461,130753976757,144650697035,82163958107,55578487135])))
   (.narrow [⟨18,6,true,25903104⟩]
    (.split 5
     (.leaf [682048,682880,683136])
     (.split 8
      (.leaf [2099264,72576,218112,1294340,4819012,6115524,3066182,5945668,5945796,3236678,6576644,5995204,3001670,10367748,12060692,28045336,70944794,50820025985,67667136129,77935498817,77928515221,118532869717,198789172949,194826496429,20692971957,200403530075,139348441431])
      (.narrow [⟨14,0,true,48758784⟩,⟨14,2,true,22855680⟩,⟨16,4,true,48758784⟩,⟨18,6,true,22855680⟩]
       (.leaf [18496,9088,7168,3200,90180,67780,24902,115140,115268,101060,50630,115460,30406,204820,10294935041,969247369,5838483109,143310549,424942221,1571886509,335556317,2157541805,1096026549,2510125657,1645134409,3768361555,2514729307,484626779,2711456087])))))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok82 : Closed box82.1 box82.2 := closed (t := data82) (by decide +kernel)

private def box83 : ℕ × ℕ := (15526174039823932009504030282008738085871345696140896558184686442720463811607757242368,16231909223437354666673648494019906742692563452019162016673920075897470949734313525248)
private def data83 : Tree :=
  .split 4
   (.split 5
    (.leaf [1925184,639104,887680,887936,9248836,9248964,9249092,9249220,9249348,4735682,9249540,9248788,27848728,54409242,34740256,92684857045,101477889749,4512227797,259594422741])
    (.split 6
     (.split 8
      (.leaf [1738816,368768,181120,5300292,5300420,2826566,6668612,6668740,1461062,8303172,3846852,8405764,11968532,37605400,70404122,27072222721,109607390849,23174665793,23164180117,109603898965,258244196053,3103801813,4834308589,213623972269,58475262389,173689102683,101765173591])
      (.narrow [⟨14,0,true,48758784⟩,⟨14,2,true,22855680⟩]
       (.leaf [14400,10368,2944,61508,61636,39238,69956,70084,29510,90692,10948,15686,99076,135188,837658,495883777,4255137281,826185281,815699605,139368149,3228096213,820820437,203950525,2299183533,492046773,2027587931,1303204183])))
     (.leaf [2142272,868480,1043328,855168,9246724,9246916,9247044,9247172,10533444,5327492,9247492,1777286,10762260,63305754,34725920,96654601857,268527539777,268516839061,29676627541,8745553493,47726373333,77796510165,16729027037,24499673533,17675540917,35913118167])))
   (.narrow [⟨18,6,true,25903104⟩]
    (.split 5
     (.leaf [2404416,742272,849024,7419972,7372996,8300868,47686,8348036,9622084,3328706,6036228,9836564,41558040,57858074,24023072,239185258197,64705662677,44778867157,80676786605,41760639413,50302384475,37387497943])
     (.split 8
      (.split 0
       (.leaf [1808448,74880,5240836,5241028,4178246,2164996,4178244,6343044,3076870,10115588,2542274,9419524,11208724,23971864,65927194,21393440,167866619393,124963083989,185634125525,47125199317,92829673941,35002584493,33501456813,91289817525,9895442775,127046547807])
       (.narrow [⟨14,2,true,21585920⟩]
        (.leaf [20544,2944,83972,53444,35078,10500,51524,90500,29446,59908,59972,41666,119556,126996,114712,743450,2913031681,3433559765,1558280661,487877077,941994429,284893613,2777999651,220258655,1083210079])))
      (.narrow [⟨14,0,true,48758784⟩,⟨14,2,true,22855680⟩,⟨16,4,true,48758784⟩,⟨18,6,true,22855680⟩]
       (.leaf [20544,67588,73924,33094,78084,86404,27398,115204,115460,133140,92184,737306,3180238337,892567169,147800737,433257097,957689429,2425011925,1692631509,295086557,203950525,554353069,693373365,509086293,2318723363,417517915,228428119,879855967])))))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok83 : Closed box83.1 box83.2 := closed (t := data83) (by decide +kernel)

private def box84 : ℕ × ℕ := (15526174039823932009504030282008738085871345696140212473073574479180442003044564123648,16231909223437354666673648494019906742692563452018477931562808112357449141171120406528)
private def data84 : Tree :=
  .split 4
   (.split 5
    (.leaf [18496,4224,7040,9344,65540,22596,88260,80196,80324,96836,39618,72452,96276,376856,565274,266272,1953672917,680376021,1359514069,273373613,555796917,575740251])
    (.split 6
     (.leaf [1648704,309376,134016,6344708,1204356,4948164,1591558,5615940,191046,5806532,2128710,7127620,2296516,1846598,7936772,11960340,40329240,70354970,136051160641,136040674965,249050281685,16593226197,190265561517,43311126965,56610617691,151286088027,103244527959])
     (.leaf [2129984,899200,867200,996480,9156612,9156804,9156932,9157060,10177092,5286532,9157380,2174598,10813460,63195162,34392096,215648,215776,116653043329,262554850881,2366647953,262544150165,47796020821,101083285973,46391144925,33446123957,33698525655])))
   (.narrow [⟨18,6,true,25903104⟩]
    (.split 5
     (.leaf [2385984,768896,881792,8404996,438340,8437956,7504196,404038,7909828,9411140,3723970,6683396,9664532,37947416,56846362,27277344,189860243157,91012337365,87124560341,40136038829,49209723317,70737684955])
     (.split 8
      (.split 0
       (.leaf [1843264,52224,201856,6090756,6090948,2365702,5253444,5253508,3203910,10347012,2687682,8456964,11094036,28618776,65255450,21442592,146593109505,125432846037,201337599701,50346424789,44041529813,58961482165,107999924661,2439364955,30407722459,102551812447])
       (.narrow [⟨14,2,true,21585920⟩]
        (.leaf [1818688,8775684,5552260,3133702,5552452,8360324,299782,2835270,10297860,1970756,3850946,11909892,12791828,13332504,72812570,272019576321,8880477761,326092977877,99134568917,98601036245,15672765077,113013797309,1429236149,287588018467,13576969739,47934660959,76446464351])))
      (.narrow [⟨14,0,true,48758784⟩,⟨14,2,true,22855680⟩,⟨16,4,true,48758784⟩,⟨18,6,true,22855680⟩]
       (.leaf [20544,86020,49284,28868,30982,53572,72132,45894,107012,10820,117508,133140,77848,749594,3113129473,959676033,374534789,957689429,2425011925,1759740373,160868829,606603709,894699957,370066009,89326083,2385832227,492050779,1014073695])))))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok84 : Closed box84.1 box84.2 := closed (t := data84) (by decide +kernel)

private def box85 : ℕ × ℕ := (15526174039823932009504030282008738085871345696140896558184686442720500895935938871296,16231909223437354666673648494019906742692563452019162016673920075897508034062495154176)
private def data85 : Tree :=
  .split 4
   (.split 5
    (.leaf [1787968,411776,678784,468096,9506820,9506948,9507076,9507268,9507396,3390146,443718,9507588,9506836,23527448,55922714,35706912,49484228161,49471950485,79259592405,69869614805,273553066453])
    (.leaf [168818752,41803904,37200768,16579712,1043273732,1043273860,100874502,197788038,1043273988,1043274116,1043274308,37327492,112907590,1043274500,1043273748,6136903706,3918399520,10589134386689,3130649998913,8072885769793,6481127050821,17684609224341,4608634648277,306696795861,28047563065813]))
   (.narrow [⟨18,6,true,25903104⟩]
    (.split 5
     (.leaf [2367552,666496,410624,445568,8837124,7536772,7536900,1300998,8837508,8837700,3261122,8837892,9676820,26529816,56924186,36071456,62100694593,62089973397,24366282453,176106376917,144097343957,9146733013,35130843613,35130839517])
     (.leaf [1581120,99200,156672,132224,10072068,10072196,1622406,10072324,10072452,1481478,1311622,10072580,6208132,10072836,10072084,40341530,41107488,9738848,9738976,133841810945,25526343233,95114661457,100409134741,146720958869,53168057941,27727931861,98869645781])))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok85 : Closed box85.1 box85.2 := closed (t := data85) (by decide +kernel)

private def box86 : ℕ × ℕ := (15526174039823932009395632669320441923783022208375336036161218408399513955136745439232,16231909223437354666565250881331610580604239964254285579761564005116579986154676469760)
private def data86 : Tree :=
  .split 3
   (.split 4
    (.leaf [16448,4224,5120,9408,67652,45252,18758,90436,90564,9030,57924,47812,30022,95044,124948,587800,339994,375036553,824884885,348261973,811173589,685844949,1902912165,1571886509,828011081,1440377257,1918536273,1213895003,1901756759])
    (.split 5
     (.leaf [16448,2944,11264,49220,26820,49478,69956,88452,13126,88580,109252,24006,109380,46790,137236,657432,10266,95647233,1509302921,824884885,1023969749,3298210469,2899999149,1641704009,1009105491,2291577427,1622548827,1904961879])
     (.leaf [1658944,723072,633856,496832,6496324,7641284,12614,6730052,6730116,922438,8718852,4868804,6947652,706118,12083220,35455000,71073818,164300336705,164302251669,231601977045,7074813357,69941692861,68540854701,144919128489,105507070299,122231155031])))
   (.split 4
    (.leaf [1136704,1777792,195584,644288,6471748,6621380,1761606,6519108,6519236,1866566,6251076,3721858,2133318,10476356,14022676,82485274,581258409473,459500259029,79562872237,113230550461,49825868205,84328221097,132747268443,210543214935])
    (.split 5
     (.split 6
      (.leaf [16448,5120,7360,79940,69828,94532,2630,96644,48070,76292,90820,76612,5702,129044,460824,331802,697824769,1650514569,1561505429,1623330389,218581461,493626021,569778829,1178695085,1977248169,366635445,2589624913,1145792859,1361107287])
      (.leaf [1648704,309376,134144,5806148,5615812,2128198,1204484,4948292,191046,6345092,1592070,7936516,2296516,7127876,1846854,11960340,40329240,70354970,136051160705,136040674901,249050281685,16593226197,56610616749,151286084013,103244523957,190265565531,43311130967]))
     (.split 6
      (.leaf [18496,6272,7168,9408,96324,96452,96580,96644,96772,29314,97092,96276,231448,563226,358432,554708545,554872469,1552791253,2567473621])
      (.leaf [2129984,899200,867328,996544,9156676,9156804,9156932,9156996,9157124,5286532,2174342,10177348,10813460,63195162,34392096,215392,215520,55322678913,119001853505,262544150097,207190038149,47796020885,101083285973,33698525685,46391140829,33446127959]))))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok86 : Closed box86.1 box86.2 := closed (t := data86) (by decide +kernel)

private def box87 : ℕ × ℕ := (15526174039823932009395632669320441923783022208375336036161377684376248182530512977920,16231909223437354666565250881331610580601301841073695085051713986670833899028656340992)
private def data87 : Tree :=
  .split 5
   (.leaf [16448,9088,9216,55364,43334,63812,10758,92612,4934,92740,113348,107332,36550,139284,694296,40986,1171946121,690667157,889752021,3507554981,89817741,3034216877,559575625,3497069139,546749963,1817874779,1708816727])
   (.split 6
    (.leaf [682048,683008,683200])
    (.split 8
     (.leaf [1611840,524416,263040,93184,56512,3760196,3764420,4600134,4331844,4325764,4033350,8350212,5163716,8993540,577094,12120084,36384792,71229466,44045522561,88608675457,36390841921,36190293653,132283192917,227978098389,353438389,209009225,131544732093,142089210285,375032405,123550394715,171155738967])
     (.narrow [⟨14,0,true,40124416⟩,⟨14,2,true,31490048⟩,⟨16,4,true,40124416⟩,⟨19,5,true,31490048⟩]
      (.leaf [14400,4224,9088,7168,116804,80196,80324,37702,109124,113284,113476,5638,48838,196628,71706,9556737537,1576432265,689254037,3575718565,2238499469,2626279925,688366153,2635301293,94196137,5838483027,611391835,3224426843,939535799]))))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok87 : Closed box87.1 box87.2 := closed (t := data87) (by decide +kernel)

private def box88 : ℕ × ℕ := (15526174039823932009395632669320441923783022208376020121272489647916307075421887725568,16231909223437354666565250881331610580601301841074379170162825950210892791920031088640)
private def data88 : Tree :=
  .split 5
   (.split 6
    (.leaf [22592,11136,3072,79940,57540,12614,80132,27142,106948,52166,84548,78532,64324,30278,118804,444440,364570,1717213833,1293069973,422231701,1688729173,621234645,296815269,843150765,962228653,1775921577,2052754001,1381042515,760906071])
    (.split 8
     (.leaf [18496,4224,2944,51268,61636,18758,28932,41284,72068,8966,82500,39620,80708,118804,397336,698394,290543233,1159466561,1155974805,280057429,2492315349,100017581,474705341,1361922477,900546985,1143826779,1571639639])
     (.narrow [⟨14,0,true,40124416⟩,⟨14,2,true,31490048⟩,⟨16,4,true,40124416⟩]
      (.leaf [12352,12416,7040,3072,94276,28868,10566,63748,2372,65988,37702,102980,33476,103236,170004,526362,8013233665,237439625,211719765,2690016981,81711573,1230973605,1503486605,2180392365,340487613,409444905,76143093,2653354421,2751475283,3090209115,295526743]))))
   (.split 6
    (.leaf [2373696,381056,297856,803840,1023168,1495044,7336004,8814788,9001284,3094916,5906884,8643076,4752002,9204548,9203732,31414296,54134810,32352288,224689764053,220802775509,12722443693,7152404819,12236521815])
    (.split 8
     (.leaf [1710144,927872,31616,578560,808128,6926404,6926532,9517380,9517444,7344644,8761988,11684612,11769876,69240858,26013728,373150258817,385688915537,43176609285,12636833413,84927884717,2828173789,12233562589,12424737245,100624322903,55399981399])
     (.narrow [⟨14,0,true,40124416⟩,⟨14,2,true,31490048⟩,⟨16,4,true,40124416⟩,⟨19,5,true,31490048⟩]
      (.leaf [14400,14464,4992,3072,3264,51268,51396,41286,51524,51652,41798,90628,10948,90948,141332,864282,5060443649,1157428801,1159016085,1076014805,2421581525,839822765,1284102589,899502509,745609563,942725467,1436377431,671100343]))))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok88 : Closed box88.1 box88.2 := closed (t := data88) (by decide +kernel)

private def box89 : ℕ × ℕ := (15526174039823932009395632669320441923783022208375336036161218408399551039464927068160,16231909223437354666565250881331610580604239964253601494650452041576558177591483351040)
private def data89 : Tree :=
  .split 4
   (.leaf [12352,16512,5120,7360,75780,78020,65860,65988,13126,64068,29314,15686,109380,141332,831514,5867009537,4636378837,900797869,890312125,358248877,979012009,1624934747,1968865623])
   (.split 5
    (.split 6
     (.leaf [1681472,504832,267456,7921732,6645956,1595718,4389188,119172,5104068,4295494,8147460,8225476,8864580,13142036,57282584,31508506,32373208577,81510062729,104573611669,81481168469,54233229013,30954441173,177579930277,133436288429,37662390701,104586701385,171829782965,82412157523,95237354067,259589022043,30956116311])
     (.split 8
      (.leaf [1738816,368768,181248,6668356,6668484,1460550,5300548,557444,4745668,2827078,8405508,3846852,8303428,11968532,37605400,70404122,27072222721,23174665857,109607390785,109603899029,23164180053,258244196053,3103801813,173689098669,101765169589,4834312667,213623976283,58475266391])
      (.narrow [⟨16,2,true,22855680⟩,⟨16,4,true,48758784⟩]
       (.leaf [14400,10368,3072,69700,69828,28998,61764,61892,39750,98820,10948,90948,15942,135188,837658,495883777,4255137281,826185345,815699541,139368149,3228096213,820820437,2027583917,1303200181,2299187547,492050775,203954527]))))
    (.split 6
     (.leaf [2064448,536704,885760,885952,9463876,9464004,9462084,9447812,14788,2886,9458180,3267202,9468740,9467924,24092696,55697434,35516448,46859824705,46859988629,163553588949,75310758357,178325588437,162600365,140149237,213262683,153147735])
     (.leaf [2142272,868480,1043456,855232,9246788,9246916,9247044,9247108,9247236,5327492,1777030,10533700,10762260,63305754,34725920,268527539841,96654601793,268516838981,29676627605,8745553557,47726373333,77796510165,35913118197,16729022941,17675544919,24499677535])))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok89 : Closed box89.1 box89.2 := closed (t := data89) (by decide +kernel)

private def box90 : ℕ × ℕ := (15526174039823932009395632669320441923783022208376020121272330371939609932356301815808,16231909223437354666565250881331610580604239964254285579761564005116617070482858098688)
private def data90 : Tree :=
  .split 4
   (.leaf [1071168,1538176,531456,509120,7430148,7430340,788742,7430468,7430532,789254,4897284,3320388,4852354,12026692,12025876,70742042,25841696,455160854017,359843595989,97456826837,76581089781,45047944637,53575582039,97077258583])
   (.split 5
    (.split 6
     (.leaf [1796160,403584,678912,468160,9504836,9504900,9505028,9505156,9505284,3394178,9505604,443974,9504788,23547928,55914522,35700768,49417119361,49404841557,120399066837,28597663445,273687284181])
     (.leaf [1779776,370816,478208,10442820,10442884,10443012,10443140,10443268,1172164,10443588,810566,10442772,3379224,61421594,39217184,61498455553,67801446017,56262203009,68334825025,3175517841,3175517829,65180544661,127118462549,36106841813,267647486421]))
    (.leaf [1724480,471168,498688,896192,9367556,9367748,9367812,9367940,7805444,9368196,9368324,9367572,22435864,55097370,35180576,48936635985,48936635973,48935120533,101076659797,247851323733]))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok90 : Closed box90.1 box90.2 := closed (t := data90) (by decide +kernel)

private def box91 : ℕ × ℕ := (15526174039823932009395632669320441923783022208375336036161377684376285266858694606848,16231909223437354666565250881331610580604239964254285579761723281093351297876625637376)
private def data91 : Tree :=
  .narrow [⟨16,4,true,43171840⟩]
   (.split 3
    (.split 5
     (.split 6
      (.leaf [16448,7040,7168,86084,37060,2374,43332,18950,76228,17222,78404,86724,86852,133140,667672,225306,576363145,1024634517,547878485,210593493,84363733,2568030885,1289386485,2027583917,1029337673,500853161,106596789,2557545043,2488963419,358252887])
      (.split 8
       (.leaf [1769536,432256,187264,115712,2942980,2857028,5800132,2230598,5415236,5415364,2616134,8290884,3488452,8207172,11796500,41408536,69396506,22839121537,102091198017,102087706261,22828635733,34366117589,227374118613,18540977581,19063860669,158925148589,85801646517,190063665499,78813942103])
       (.narrow [⟨14,0,true,40124416⟩,⟨14,2,true,31490048⟩,⟨16,4,true,40124416⟩]
        (.leaf [14400,14464,4992,5120,71748,59524,37190,49476,68036,39750,107076,19140,107332,151572,675866,6402620929,103221897,77502037,3025049301,274097877,1021235669,1286582949,405850557,2226811309,420708953,908523957,68966995,816820819,342340107,2361033051,1167941975]))))
     (.split 6
      (.leaf [2410560,383104,189312,945152,1023168,3749892,5322820,9072836,8657220,8657348,8657412,4803202,9196356,9195540,31416344,54085658,32512032,2019030741,222475171541,220601448917,13568334325,13629034843,3982131543])
      (.split 8
       (.leaf [1726528,927872,50048,656384,775360,10160132,5537924,4622532,7115076,7115204,7115268,6054532,2409156,11625220,11624468,68380698,26724384,204707010177,41431778833,5925947025,170414380689,380924186181,84101603829,19538280925,99802243419,48010973527])
       (.narrow [⟨14,0,true,40124416⟩,⟨14,2,true,31490048⟩,⟨16,4,true,40124416⟩,⟨19,5,true,31490048⟩]
        (.leaf [10304,10368,2944,3072,53316,53444,65798,108868,13126,102916,25220,66372,19974,36422,167956,540698,7207927297,1360342677,1549166293,872427189,1747062453,1149884917,2298978889,1762886061,2031321565,1686778435,1763350859,429744471,1476406711])))))
    (.split 5
     (.split 6
      (.leaf [1873984,528512,850816,271360,8783876,7192708,923910,6215940,1591814,7807428,1901318,9708100,9440068,269894,9707540,33929240,57106458,29325344,185159120597,37590251221,230938937813,62282957245,49474043227,4054911319])
      (.leaf [1855552,426112,437120,242688,10065924,10066052,10066180,10066308,10066500,268996,10066756,441926,10065940,13879320,59209754,37804064,76726924929,75582582337,3913715265,7403376273,7403376261,72092757653,84101680725,57313242837,263755172309]))
     (.leaf [1777728,542848,392064,459776,517312,9181188,9181316,9181444,9181572,9181700,5950084,1616580,5950212,3232580,9181204,27004952,54011930,34486304,131745410645,266641805653,52949415637])))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok91 : Closed box91.1 box91.2 := closed (t := data91) (by decide +kernel)

private def box92 : ℕ × ℕ := (15526174039823932009395632669320441923783022208375336036161218408399513955136754073600,16231909223437354666565250881318991437634922410685556980848761214392660538304079757312)
private def data92 : Tree :=
  .split 4
   (.leaf [16448,9088,5120,5312,51268,39238,96580,96708,84548,96964,17862,97028,24262,137236,682008,86042,777689737,891993749,755534293,3379307173,708933037,1965083053,1435195977,562780585,301339061,3395340881,1415221595,1767539031])
   (.split 6
    (.leaf [682048,683008,683200])
    (.split 8
     (.leaf [2099264,217984,72704,5945412,5945540,3236166,6115652,1294724,4819396,3066694,10367492,5995204,6576900,3001926,12060692,28045336,70944794,77935498881,50820025921,67667136065,118532869781,77928515157,198789172949,200403526061,139348437429,194826500443,20692975959])
     (.narrow [⟨14,0,true,48758784⟩,⟨14,2,true,22855680⟩,⟨16,4,true,48758784⟩,⟨19,5,true,22855680⟩]
      (.leaf [18496,7040,9216,3264,114756,67908,90564,25414,115204,101060,30150,115524,50886,204820,10294935041,1645138569,143310549,3768361637,2510129805,2514728365,335556317,484622765,424938073,2711452085,969243209,5838483027,1571887451,2157545819,1096030551]))))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok92 : Closed box92.1 box92.2 := closed (t := data92) (by decide +kernel)

private def box93 : ℕ × ℕ := (15526174039823932009395632669320441923783022208376020121272330371939572848028128821248,16231909223437354666565250881318991437634922410686241065959873177932719431195454504960)
private def data93 : Tree :=
  .split 4
   (.split 6
    (.leaf [18496,4992,11456,69700,37060,2374,108868,108996,52166,64068,82628,41732,31556,5702,126996,548888,305178,93844993,750540457,1774448297,1695723157,1019350613,1481333229,3187020369,2113278377,708929875,1692043607])
    (.split 8
     (.leaf [16448,4224,2944,3264,51268,61636,16710,74052,72068,2500,6982,18948,59972,25284,76548,15942,118804,405528,698394,1364285057,1353799253,2559424213,477171181,613444029,828748205,1238395305,808282459,1630361943])
     (.narrow [⟨14,0,true,48758784⟩,⟨14,2,true,22855680⟩,⟨19,5,true,22855680⟩]
      (.leaf [12352,8320,7040,94276,18628,6470,76100,76228,25414,100932,33476,97028,4932,3782,170004,567322,1099863553,6805274113,67120809,2691225301,1032739493,1912611469,1680345581,760482221,2577234357,2922824273,283251035,2757398875,355293527]))))
   (.split 6
    (.leaf [2385984,769024,881856,7909444,7504068,8438084,404038,8405380,438724,6683140,3723906,9411396,9664532,37947416,56846362,27277344,189860243157,91012337365,87124560341,70737680877,40136042843,49209727319])
    (.split 8
     (.split 0
      (.leaf [18496,49220,49348,43334,61764,61828,31494,94724,25218,92932,9028,112660,247832,661530,204832,1705072129,1214338773,1957164757,752974293,622094805,1013148093,424415661,1097187671,606454111])
      (.narrow [⟨14,2,true,21585920⟩,⟨19,5,true,21585920⟩]
       (.leaf [20544,4992,96260,39108,35142,76036,106884,27398,129540,3462,121604,13830,133140,223256,557082,2107725313,219164241,355122837,1688729301,1223401941,1561618901,1303693989,744169917,758147501,433160777,1111878225,2777999651,412121435,740671839])))
     (.narrow [⟨14,0,true,48758784⟩,⟨14,2,true,22855680⟩,⟨16,4,true,48758784⟩,⟨19,5,true,22855680⟩]
      (.leaf [20544,71748,53444,45382,49412,28996,86404,31494,117252,107268,11076,133140,77848,749594,3113129473,959675969,957689493,2425011925,1759740373,370070157,1014069693,89322017,492046765,160864733,374530641,2385832227,894703959,606607711]))))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok93 : Closed box93.1 box93.2 := closed (t := data93) (by decide +kernel)

private def box94 : ℕ × ℕ := (15526174039823932009395632669320441923783022208375336036161218408399551039464935702528,16231909223437354666565250881318991437634922410686241065959873177932756515523636133888)
private def data94 : Tree :=
  .split 3
   (.split 4
    (.leaf [1546304,327808,125824,1027264,7438340,7381188,7381316,57926,7438788,5040708,117378,1733958,10910468,10909716,38567960,64180250,16896032,94108028481,94102877845,263478687445,96406173101,19284110781,96382650715,113772233047])
    (.split 6
     (.leaf [2404416,742400,849088,8347652,8300740,7373124,47686,7420356,6035972,3328642,9622340,9836564,41558040,57858074,24023072,239185258197,64705662677,44778867157,50302383533,37387493877,80676790619,41760643415])
     (.split 8
      (.split 0
       (.leaf [1802304,56512,6361092,2324612,4038852,2724102,5048644,5048708,4039494,9085444,2212546,10496772,11298836,24967192,66465818,20602912,171624715777,127244785365,193821406933,41957816789,79676336597,121674885565,10632591797,43100352859,95385141591,40133575007])
       (.narrow [⟨14,2,true,21585920⟩,⟨19,5,true,21585920⟩]
        (.leaf [14400,88068,88196,22790,123204,29124,102916,21124,41668,94980,19974,143380,284696,438298,1705072129,699627009,696698385,2244212389,556449429,1420293845,1091856853,78961317,274407869,1153806765,1969598901,164653533,2043773513,748687939,2904693067,208738655])))
      (.narrow [⟨14,0,true,48758784⟩,⟨14,2,true,22855680⟩,⟨16,4,true,48758784⟩,⟨19,5,true,22855680⟩]
       (.leaf [20544,86020,77956,26886,74052,67972,33606,115204,115460,133140,92184,737306,3180238337,892567105,957689493,2425011925,1692631509,509090453,879851965,417513901,295082461,228424117,433252937,147800643,2318723363,554357083,693377367,203954527])))))
   (.split 4
    (.split 6
     (.leaf [1744960,256128,947392,9871364,9871556,9871684,9871812,9871876,4999810,9872132,9871380,13506584,58062874,37072928,139076302337,20742403797,187377235669,279190211029])
     (.leaf [1638464,417920,433024,617664,10147844,10147972,10148100,10148292,10148356,367236,10148612,1103366,10147860,11331608,59686938,38111264,83370702465,85253232257,168591740501,20671803093,33093957333,266775071189]))
    (.split 6
     (.leaf [2367552,410496,666624,445632,8837124,7536772,7536900,1300998,8837508,8837636,3261058,8837956,9676820,26529816,56924186,36071456,62100694657,62089973333,24366282453,176106376917,144097343957,9146733013,35130843613,35130839517])
     (.leaf [1581120,156544,99328,132288,10072068,10072196,1480966,1311110,10072324,10072452,1622918,10072580,6208132,10072836,10072084,40341530,41107488,9738592,9738720,133841810945,25526343297,95114661509,53168058005,100409134677,146720958805,27727931861,98869645781])))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok94 : Closed box94.1 box94.2 := closed (t := data94) (by decide +kernel)

private def box95 : ℕ × ℕ := (15526174039823932009504030282033976371809980803276301500676956133548126028634835058688,16231909223437354666673648494045145028631198559154566959166189766725133166761391341568)
private def data95 : Tree :=
  .split 4
   (.split 5
    (.leaf [1314880,1267840,224384,7245892,7246020,5505350,7747908,7016900,5006150,9296388,5876356,5362950,1121670,4829956,398148,7525958,12167188,71577626,26536539649,386232913473,349519111829,140070955477,161276918189,143375624629,92574218571,97805998427,47133131099])
    (.leaf [1083456,1540224,601280,6010948,6011076,4092230,6011204,6011332,4092742,9445892,3654276,2139398,4547974,6011652,4093446,11737108,69042202,20906016,504877821505,355830775445,28795569877,12492124661,146852091325,28359428533,161004040663]))
   (.narrow [⟨18,6,true,25903104⟩]
    (.split 5
     (.split 8
      (.leaf [22592,5120,59460,59588,26950,55620,55684,31558,80388,80580,13574,92996,122900,247832,720922,161568257,1095143041,823922241,826707521,1558627989,1088865877,1418573525,1823297965,766329269,1962619227,835746135,209187167])
      (.narrow [⟨16,2,true,22855680⟩,⟨16,4,true,48758784⟩,⟨18,6,true,22855680⟩]
       (.leaf [12352,2176,13312,81988,67780,16710,61764,84356,15174,100868,156292,105862,127812,54918,73414,165908,3986701825,3979574913,2765046433,148102741,2498971221,2689960613,560737709,98810461,2228910509,833438133,3456111177,2694619731,2699219291,1503496535])))
     (.leaf [2607168,774272,912384,1086656,8544324,3979460,3979588,9953668,13388292,12262020,15162758,4584196,2366982,13387796,51660826,3590176,207186464385,749086977601,150931418785,5114783381,75450113693,112555882941,108007164329,174029334947,150948811331,120326693215])))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok95 : Closed box95.1 box95.2 := closed (t := data95) (by decide +kernel)

private def box96 : ℕ × ℕ := (15526174039823932009504030282033976371809980803276985585788068097088184921526209806336,16231909223437354666673648494045145028631198559155251044277301730265192059652766089216)
private def data96 : Tree :=
  .split 4
   (.split 5
    (.split 6
     (.leaf [1032256,1527936,76672,5423172,5423300,7418182,6283588,6283652,6558534,8874500,1322246,2647366,8692484,4632134,13148180,77336602,318460098049,126118956673,126113703509,236363286229,194496244181,47250571709,205912699309,37679163829,177718593883,107136842071])
     (.leaf [907328,1550464,342912,2764804,2916420,5679300,5679428,5679492,4131654,9753092,4711044,3943686,3571078,6316804,3497478,12146708,71450650,19757088,515014823489,398036946577,48059822581,129127333309,34793482677,149931078103,36122466655,134500703]))
    (.leaf [1083456,1452160,642240,5507076,1558596,7063748,7063876,7063940,2208582,8086020,2810500,2675974,3501446,7064324,4206086,11751444,69126170,24571936,287717101185,114706886209,385084935761,13181875717,97396362885,95237353973,58402608573,42032853469,130872160727]))
   (.narrow [⟨18,6,true,25903104⟩]
    (.split 5
     (.split 8
      (.leaf [16448,6272,51268,51396,80196,80260,11014,111108,98948,28038,88836,124948,731162,192544,3980824129,3104845457,688926289,226936325,687953541,344831701,435561901,72052157,556616109,1236091317,229458397,537370975,680556895])
      (.narrow [⟨16,2,true,22855680⟩,⟨16,4,true,48758784⟩,⟨18,6,true,22855680⟩]
       (.leaf [12352,6272,3072,125124,35076,35204,2822,88902,35332,53892,91398,125700,15878,40582,172052,358426,6201294337,2301853313,1355760289,3386047113,1559447125,2488633845,695998941,363235925,1169852841,3864191573,1038334299,2028130651,1369278807,538495327])))
     (.leaf [26688,5120,13504,98308,65668,2244,67844,80260,125444,107140,15622,208262,27396,52742,22150,124948,243738,186848,2034667137,5856308801,1691995729,2772439713,402665053,606704093,2646247849,970984009,1582991793,872426847])))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok96 : Closed box96.1 box96.2 := closed (t := data96) (by decide +kernel)

private def box97 : ℕ × ℕ := (15526174039823932009504030282033976371809980803276301500677115409524860256028602597376,16231909223437354666673648494045145028628260435974660549567451711819445972526745960448)
private def data97 : Tree :=
  .split 5
   (.split 6
    (.split 8
     (.leaf [2408512,469888,470016,6330436,4772036,1816902,4772164,6330820,1817414,9034308,11793092,9034564,13000724,30406680,59488282,10957360769,137728790145,10957360705,137728790081,143091222165,143091222101,14974564053,5577444021,89071356581,24724441813,213014892973,83050183093,89071356499,213014896987,83050187095,5577443927])
     (.narrow [⟨14,0,true,40124416⟩,⟨14,2,true,31490048⟩,⟨16,4,true,40124416⟩]
      (.leaf [12352,12416,9088,9216,94276,22724,6470,20804,94660,9030,102980,37572,103236,188436,440346,9489628673,3635393189,2099323605,487821965,3105938861,76143093,487817817,1713830325,3635393107,3105939803,1646725463])))
    (.split 8
     (.leaf [1663040,1325184,457600,648192,5869636,5869764,5869892,5870020,7924228,13705860,3564806,10328836,13705236,80615450,439513788033,420189998657,9013988945,9013988933,56663739925,9608189589,10886760021,192345362861,67279600053,192353753435,72074931575,10539802999,3355726175,60073795935])
     (.narrow [⟨14,0,true,40124416⟩,⟨14,2,true,31490048⟩,⟨16,4,true,40124416⟩,⟨18,6,true,31490048⟩]
      (.leaf [14400,14464,4992,7168,38980,94404,14662,59716,59844,49990,64004,105092,46342,99076,137236,708634,2376089089,3439130241,478818977,621261449,3776261717,85168605,139161021,1024688605,1964673449,1158910299,738209367,304394583,1610624375,210364767]))))
   (.split 6
    (.split 8
     (.leaf [1663040,1325184,648064,457728,5869636,5869764,5869892,5870020,10328580,13705860,7924484,3565062,13705236,80615450,420189998721,439513787969,9013989009,9013988997,56663739925,10886760085,9608189525,3355722173,60073791933,192353749421,192345366875,67279604055,72074931639,10539803063])
     (.narrow [⟨14,0,true,40124416⟩,⟨14,2,true,31490048⟩,⟨16,4,true,40124416⟩,⟨19,5,true,31490048⟩]
      (.leaf [14400,14464,7040,5120,59460,59588,49478,94532,39364,15174,98820,105092,64260,46598,137236,708634,2376089089,3439130177,3776261781,738209461,1024692701,210360765,621257289,1158906285,85164509,304390581,478818883,1964677451,1610624439,139161951])))
    (.leaf [24640,4992,5120,83972,84356,127492,137924,7430,195974,60164,60934,210566,149524,5185220225,3104845377,4912939681,3306171973,1610624669,470041053,1423604157,622496169,1956862371,4912939587,622500171,275843511,1423608159]))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok97 : Closed box97.1 box97.2 := closed (t := data97) (by decide +kernel)

private def box98 : ℕ × ℕ := (15526174039823932009504030282033976371809980803276985585788227373064919148919977345024,16231909223437354666673648494045145028628260435975344634678563675359504865418120708096)
private def data98 : Tree :=
  .split 5
   (.split 6
    (.split 8
     (.leaf [1415232,909440,320384,181248,4945988,4946116,9511172,9511300,9996804,11985540,8987396,12894228,75849754,13045792,385024953921,395624590993,26928492113,51632326149,26927519365,10620065349,905323949,9265966525,196984261037,8425126325,48270205275,107075160407,53423599967])
     (.narrow [⟨14,0,true,40124416⟩,⟨14,2,true,31490048⟩,⟨16,4,true,40124416⟩]
      (.leaf [14400,12416,4992,3072,38980,20612,20676,51526,41220,41412,49990,92676,92932,143380,882714,5395987969,489913985,489913921,485705365,485705301,1142509269,2690016981,756257245,608923069,1363417517,1109850549,1287291227,1109854551,676032863])))
    (.leaf [14400,12416,9088,3072,3200,100356,100484,100612,100740,113156,121476,3334,30086,74500,9734,120852,651290,81952,229864961,491163201,3503935121,152055377,215319201,289413769,3980824133,2568653225,509249969,1019515219,685410655]))
   (.leaf [14400,14464,7040,5120,3264,126980,55428,86276,102788,84484,125572,13702,72452,26118,126996,747546,565409281,4182150785,420490817,4040805969,289417557,152114621,2713356713,509253971,681793891,1148885339])
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok98 : Closed box98.1 box98.2 := closed (t := data98) (by decide +kernel)

private def box99 : ℕ × ℕ := (15526174039823932009504030282033976371809980803276301500676956133548163112963016687616,16231909223437354666673648494045145028631198559155251044277301730265229143980947718144)
private def data99 : Tree :=
  .split 3
   (.split 4
    (.split 5
     (.split 6
      (.leaf [1032256,1527936,76800,6283268,6283460,6558022,5423428,5423556,7418694,8692228,4631878,8874756,1322502,2647622,13148180,77336602,318460098049,126118956609,126113703573,236363286229,194496244181,177718589869,107136838069,205912703323,37679167831,47250575711])
      (.leaf [888896,1525888,148608,5480452,5480644,4936006,5443908,2300292,3144132,856902,9634308,3338884,4656390,3560838,5446404,4972038,12107796,71219226,18933792,513337101889,396761878149,43697746421,158521015741,16137218485,1246828891,205161673175]))
     (.leaf [8256,16512,3264,53252,53444,49478,53572,24964,29124,9030,92676,31364,27910,34182,54020,71174,122900,720922,186400,229864961,4047933057,1091579457,4040805957,278311413,1695618493,307923381,2023141847]))
    (.narrow [⟨18,6,true,25903104⟩]
     (.split 5
      (.split 8
       (.leaf [1310784,608384,8278020,8278212,6885700,6885764,10619396,8645252,2356614,8270596,12009492,68378650,25858080,1167968,1168096,241411984961,11559589521,205106089553,364418969221,4910569109,11560562261,16647938549,30539476413,8810176989,95456936373,80961421789,45389037915,342951387])
       (.narrow [⟨16,2,true,22855680⟩,⟨16,4,true,48758784⟩,⟨18,6,true,22855680⟩]
        (.leaf [14400,8320,3072,88132,88260,6470,4420,20932,84806,84484,135812,15622,101124,137236,743450,2033417857,1899200065,1903418897,1962735237,575861381,2029209173,76987837,744128957,685406637,1303200181,436212313,227433043,2907969883,295536983,70834527])))
      (.leaf [26688,3072,9408,77828,61828,133636,121476,15622,230790,37636,46598,22150,133140,268314,264800,491163265,7332703809,1632013969,416927317,707117653,402665053,338268637,1826257341,702548553,2566187427,2369786435,1207971167]))))
   (.leaf [1005632,1085568,160640,160768,10321924,10322052,372998,2400646,10322180,10322308,373510,2401158,10322436,3033732,10322692,10321940,60712986,35899424,79684957697,85450985089,85450985025,164095446677,164095446613,238856032725])
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok99 : Closed box99.1 box99.2 := closed (t := data99) (by decide +kernel)

private def box100 : ℕ × ℕ := (15526174039823932009504030282033976371809980803276301500677115409524897340356784226304,16231909223437354666673648494045145028631198559155251044277461006241963371374715256832)
private def data100 : Tree :=
  .narrow [⟨16,4,true,43171840⟩]
   (.split 3
    (.split 5
     (.split 6
      (.split 8
       (.leaf [1415232,909440,224128,277504,9510916,9511044,4946244,4946372,9996804,11985540,8987396,12894228,75849754,13045792,385024953921,51632326161,26927519377,10620065361,395624590981,26928492101,11091893677,62349077949,37122560429,115530873269,22313052507,175643646299,273379679])
       (.narrow [⟨14,0,true,40124416⟩,⟨14,2,true,31490048⟩,⟨16,4,true,40124416⟩]
        (.leaf [14400,12416,2944,5120,41028,41092,49478,20740,20804,39364,52038,92676,92932,143380,882714,5395987969,489913985,489913921,485705365,485705301,1142509269,2690016981,756257245,340487613,1287287213,1445394869,1363421531,774310231,1011577183])))
      (.leaf [14400,14464,4992,7168,3200,102404,86148,92420,98692,72196,125572,25862,84740,13958,126996,745498,632518145,420490881,4182150721,4040806021,222308757,945455549,209357229,509249957,748902819,2646251851,219224415]))
     (.leaf [14400,12416,2944,9216,3264,100356,100484,100612,100740,74244,121476,9478,113412,3590,30342,120852,651290,81952,229864961,4047933057,491163281,152055429,1019515301,3503935061,685406653,289409609,215319107,2568657227,509253959]))
    (.leaf [10304,14464,4992,5120,98308,98436,14598,47494,98564,98692,15110,48006,98820,27268,99076,98324,575514,366624,900953601,424054401,424054337,1960431253,1960431189,2364395989]))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok100 : Closed box100.1 box100.2 := closed (t := data100) (by decide +kernel)

private def box101 : ℕ × ℕ := (15526174039823932009504030282033976371809980803276301500676956133548126028634843693056,16231909223437354666673648494032525885661881005586522445364498939541272611802169376768)
private def data101 : Tree :=
  .split 4
   (.split 6
    (.split 8
     (.leaf [22592,4992,55300,55492,31046,59716,59844,27462,92740,80580,80644,13830,122900,247832,720922,161568257,823922305,826707585,1095142977,1088865941,1558627925,1418573525,209183165,1962615213,835742133,1823301979,766333271])
     (.narrow [⟨14,0,true,48758784⟩,⟨14,2,true,22855680⟩,⟨19,5,true,22855680⟩]
      (.leaf [12352,2176,13184,83972,61636,14662,67908,82372,17222,127556,156292,54662,73158,101124,106118,165908,3986701825,3979574849,3456115337,148102805,2498971285,2694619813,98809501,2699215277,1503492533,2689960531,2765046339,560738651,2228914523,833442135])))
    (.leaf [2607168,774272,912256,1086592,9953284,3979460,3979588,8544708,4583940,12262020,2366726,13388548,15163014,13387796,51660826,3590176,183829016193,207186464321,207182900881,150948811425,358110736005,5114783317,75450114653,120326692285,150931418707,174029334883,108007168331,112555886943]))
   (.narrow [⟨18,6,true,25903104⟩]
    (.split 8
     (.split 0
      (.leaf [2015296,4530180,4026694,4026692,2802052,12589572,8143492,8228230,10640132,4408966,15220756,55670810,9345056,166054680065,236244602497,361469742657,91895893525,99399235285,21086960085,188645909173,111498425045,75571095997,151277513133,56602163637,54193879331,188663992899,19276706139,70427638103,71405967711,106242799967])
      (.narrow [⟨14,2,true,21585920⟩,⟨19,5,true,21585920⟩]
       (.leaf [18496,7040,71684,59716,25028,64004,78404,156292,177542,115460,24070,192134,161812,4182150785,5054565953,353289809,2101351073,891993749,2321603221,347396773,1760647837,1892004269,1432727989,1372684873,4305457731,1368713507,958536011,421585247,337680735,881883487])))
     (.narrow [⟨14,0,true,48758784⟩,⟨14,2,true,22855680⟩,⟨16,4,true,48758784⟩,⟨18,6,true,22855680⟩,⟨19,5,true,22855680⟩]
      (.leaf [18496,4992,5120,51204,51588,131588,111300,200070,115460,173702,176148,3584048641,2972941953,3442703937,4711203489,685598293,353709653,1045961365,2717283997,2699215277,89322017,1637710261,1045957205,4778312259,2699219291,698190167,407062879]))))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok101 : Closed box101.1 box101.2 := closed (t := data101) (by decide +kernel)

private def box102 : ℕ × ℕ := (15526174039823932009504030282033976371809980803276985585788068097088184921526218440704,16231909223437354666673648494032525885661881005587206530475610903081331504693544124416)
private def data102 : Tree :=
  .split 4
   (.split 6
    (.split 8
     (.leaf [1310784,608384,6885380,6885572,8278340,8278404,8270340,8645252,10619652,2356870,12009492,68378650,25858080,1167712,1167840,231815417473,11560562321,364418969169,214769766021,11559589445,4910569045,342953453,8810181085,80961425885,45389033901,95456940375,16647938519,30539477343])
     (.narrow [⟨14,0,true,48758784⟩,⟨14,2,true,22855680⟩,⟨19,5,true,22855680⟩]
      (.leaf [14400,8320,2944,20548,4292,84294,88388,88516,6982,100868,135812,84740,15878,137236,743450,1899200129,2033417793,1962735185,1903418885,2029209237,227433125,436216461,70833597,2907965869,295532981,575857233,685410651,1303204183,76988767,744132959])))
    (.leaf [26688,2944,9344,61444,78212,37380,121476,46342,21894,133892,15878,231046,133140,268314,264672,7332703873,2168884801,416927377,2369786529,702552713,707117717,402665117,338268637,1207971261,2566187363,1826261343]))
   (.narrow [⟨18,6,true,25903104⟩]
    (.leaf [1953856,494464,134144,468096,191680,11264004,9070852,9333124,1782662,9333252,10103428,8969606,10302212,11613830,12298260,16906266,14217248,28555744,138534096513,235506404929,143362371153,242095235721,278657404549,115179786917,71878959581,118336123305,116197040467,73387010339,33834803551]))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok102 : Closed box102.1 box102.2 := closed (t := data102) (by decide +kernel)

private def box103 : ℕ × ℕ := (15526174039823932009504030282033976371809980803276301500676956133548163112963025321984,16231909223437354666673648494032525885661881005587206530475610903081368589021725753344)
private def data103 : Tree :=
  .split 3
   (.split 4
    (.split 6
     (.split 8
      (.leaf [16448,6272,79876,80068,10502,51524,51652,88580,98948,111364,28294,124948,731162,192544,3980824193,226936337,687953489,688926341,3104845381,344831701,229462493,537370045,680552893,435562843,556620123,1236095319,72053087])
      (.narrow [⟨14,0,true,48758784⟩,⟨14,2,true,22855680⟩,⟨19,5,true,22855680⟩]
       (.leaf [12352,6272,2944,34820,34948,2310,88390,125252,125444,53892,15622,40326,35588,91654,172052,358426,6201294337,2301853249,1559447189,363240085,3864195733,1038333357,538491325,2028126637,695994845,1369274805,3386042953,1355760195,1169856843,2488633815])))
     (.leaf [26688,4992,13440,79876,67716,65796,2372,98692,27140,107140,52486,21894,125700,15878,208518,124948,243738,186976,2165321345,2034667073,3708825233,970988169,1691995781,402665117,606704093,872426941,2772439619,2646251851,1582995783]))
    (.narrow [⟨18,6,true,25903104⟩]
     (.leaf [20544,7168,7360,94212,90244,18822,113028,102916,100996,124294,94980,83590,122900,170010,141344,285280,3578171009,2571537985,424054353,1427123781,743563741,347476413,1172443557,2449478233,88085059,1094718035,775219491,1231159627])))
   (.leaf [12352,2176,3264,102404,102532,22790,22918,98564,98692,98820,25220,107268,106516,428058,360480,104800,104928,764933633,1102280193,494736901,1427123845,1423560277,2632831445,158084541,96115019,152738139,163223895])
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok103 : Closed box103.1 box103.2 := closed (t := data103) (by decide +kernel)

private def box104 : ℕ × ℕ := (15526174039823932009395632669295203637844387101240615178780060681111910631001033736192,16231909223437354666565250881306372294665604857119564722380565553805710889412732305408)
private def data104 : Tree :=
  .split 2
   (.split 3
    (.split 4
     (.leaf [12352,12416,4992,51268,4292,80198,61764,14918,27012,49604,56134,109124,17092,23878,109380,22086,147476,634906,5665682945,173709961,146935381,2757330645,1558260181,560734885,903510669,1312910765,2371514797,1448774225,1683657051,1901756759])
     (.leaf [1714240,356480,240640,9660484,7874756,1251654,9124100,1786438,10912132,10975748,9661252,1252934,11683860,68730906,26906656,227324458497,107201394177,8344743489,8334257813,277907072725,235166714325,2319543725,122563490221,81817641307]))
    (.split 4
     (.leaf [10304,16512,4992,57412,39108,53574,69892,19014,88452,25350,111172,41602,101188,13894,120852,704538,198688,295171585,3786634753,3227092693,2095131093,85003757,911281581,903506349,492470615,977365335])
     (.leaf [1691712,5204036,2357510,6637828,5204486,8716676,262918,10685318,4436484,3124230,3046018,3046082,7562052,10209300,20717592,60057626,19544096,19756742145,350124781073,320853243605,33236224469,93433433581,86718970349,77273393581,77247244639])))
   (.narrow [⟨16,4,true,43171840⟩]
    (.leaf [2175040,364672,1037184,640000,9388036,9388164,9388292,9388420,9388612,9388868,9388052,29775896,55220250,35258400,3316872705,204756659925,271001526741]))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok104 : Closed box104.1 box104.2 := closed (t := data104) (by decide +kernel)

private def box105 : ℕ × ℕ := (15526174039823932009395632669295203637844387101240615178780060681111947715329215365120,16231909223437354666565250881306372294665604857119564722380565553805747973740913934336)
private def data105 : Tree :=
  .split 2
   (.split 3
    (.split 4
     (.leaf [10304,14464,59460,53444,49478,76036,4678,80260,29510,109124,19074,19138,109380,120852,710682,202784,1167586817,3182654977,3294201557,1893804501,843148717,224031157,626684333,828014935,843147607])
     (.leaf [1704000,159872,9015300,7878788,1458438,756102,7991556,1137158,8995204,2519814,3054470,8415748,1604164,134150,2773634,1970882,10154820,10154004,5836824,59723802,33863712,150753244673,22308681217,75317546513,24781008405,223344064213,264828914133,37283261869,37250361695]))
    (.split 4
     (.leaf [983104,1439872,267136,9390148,8632452,2179334,2623878,8632580,758278,9390468,1377030,1274758,10332740,2710146,2710210,10332996,10332180,60780570,32661536,104381019649,149144434177,44249716229,41755987477,242335975125,273886030293,30907918773,30907918679])
     (.leaf [18496,2176,96324,6406,16774,88324,20998,88452,17158,68486,76292,21510,31362,31426,97092,96276,94232,567322,362528,899151361,1695559185,551144981,1545776853,680376021,2231929301,688983533])))
   (.narrow [⟨16,4,true,43171840⟩]
    (.leaf [18496,6272,7040,3072,94212,94340,20742,47494,94468,94596,21254,48006,94788,27266,27330,95044,94228,34840,552986,354336,1303606785,1561341461,1883072213,2903017941]))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok105 : Closed box105.1 box105.2 := closed (t := data105) (by decide +kernel)

private def box106 : ℕ × ℕ := (15526174039823932009395632669295203637844387101240615178780060681111910631001042370560,16231909223437354666565250881306372294665604857119564722380406277828976662018973401088)
private def data106 : Tree :=
  .split 3
   (.split 4
    (.split 5
     (.leaf [16448,4992,63556,51526,114948,115140,2886,15302,111172,78532,107332,141332,368664,313370,2107110913,844798601,482479765,484271701,351692373,1963493845,1030496933,1574599309,146149869,2434845101,3059796561,1316017195,878350683,1431994711])
     (.leaf [1900608,358528,580480,7421956,6596804,2009414,8157444,825862,8980932,449286,10132036,125570,9429828,10524692,25081880,61904922,27871264,11233916417,110549792321,110541057685,154089467605,194163280341,2028080573,36445051325,51162864045,22437069143,43457276247]))
    (.split 5
     (.leaf [2056256,363392,8665092,5163140,2404548,9570564,1100294,10670468,2440070,10670660,475778,9913156,10815508,5720088,63621146,35371040,206587819521,79948058129,276767962837,175374037461,65651394989,40807131487])
     (.split 6
      (.leaf [2277440,721792,6295620,4266116,8521988,2030086,10553732,4934534,8864324,2820738,8438596,10553364,21708824,62074906,25370656,72101656065,161686654481,319917221589,62898260437,55376744941,86797670829,8887987547,63925479767])
      (.split 8
       (.leaf [2373696,230272,6344708,5998724,11096324,346630,11442564,7490438,7881220,2499332,5319492,11884564,69910554,25896992,217728505345,20221875777,54446689809,211142323857,93500485201,97527017045,143887783637,25916739285,24173967829,116711778797,50355089837,78786038231,22504915287,25839386975])
       (.narrow [⟨14,0,true,48758784⟩,⟨14,2,true,22855680⟩,⟨16,4,true,48758784⟩]
        (.leaf [22592,81924,71812,30982,78084,88452,29446,11142,117252,49858,111428,126996,778266,3314456065,832585217,355696145,3498753749,1826388437,942148029,226232749,293700061,2721376547,626268503,137939415,405281119]))))))
   (.split 4
    (.leaf [1792064,352384,727936,6926340,5144708,1675526,6220036,1780230,8001924,600838,9976388,1536642,1737410,3121924,5780292,9975828,35598360,58681370,26013728,29219091969,251462678229,182687664597,64697883069,35265057197,64730786135])
    (.leaf [28736,9088,34820,104708,106884,4870,146310,49668,33410,58050,49988,106516,163864,622618,198688,551380497,4245696017,2891445973,616697557,1897974253,1007129047]))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok106 : Closed box106.1 box106.2 := closed (t := data106) (by decide +kernel)

private def box107 : ℕ × ℕ := (15526174039823932009395632669295203637844387101240615178780060681111947715329223999488,16231909223437354666565250881306372294665604857119564722380406277829013746347155030016)
private def data107 : Tree :=
  .split 3
   (.split 4
    (.leaf [1751104,278656,283520,8583172,7798916,2437382,1851782,7799044,786950,8583556,1336070,9921092,385666,3773122,3144452,6777668,10078228,14985240,59279386,32239648,116527724033,60691387909,224619132629,255634999765,43759917501,9552167255,34330470743])
    (.leaf [1810496,459648,183296,9140228,9140356,3836294,9140484,9140612,3836806,9140740,9140996,9140244,24727576,53770266,37308448,62437979649,125712739861,133887948501,165637394133]))
   (.split 4
    (.leaf [18496,4224,4992,86020,67716,18694,37254,67844,18950,86404,6918,17286,86596,10882,53954,86852,96276,198680,561178,321568,630715905,696063493,551144981,1545776853,814593749,1963493845,433748445,562780637])
    (.leaf [2623552,721792,5685252,5038212,35078,3789190,9050372,649734,9697668,13570950,5685764,3359362,3359426,5686020,9697300,15910936,57049114,23207968,74706675217,245837606417,124165672469,159251607253,158523854549,131485190637,21306413533,67411841493]))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok107 : Closed box107.1 box107.2 := closed (t := data107) (by decide +kernel)

private def box108 : ℕ × ℕ := (15526174039823932009504030282008738085871345696141580643295798406260522704499123355648,16231909223437354666673648494019906742692563452020530186896303278954322962910821924864)
private def data108 : Tree :=
  .split 2
   (.split 3
    (.split 4
     (.leaf [1071168,1624192,617344,423040,7426052,7426244,788742,7426372,7426436,789254,12022340,4850370,789252,7426884,12021780,70711322,25831456,454959527425,359709378261,97389717973,97077258677,53575578037,76513980887,45047945567])
     (.narrow [⟨18,6,true,25903104⟩]
      (.split 5
       (.leaf [18496,2176,9344,100420,100548,100676,100740,100868,51906,101188,100372,92184,589850,376864,1838675457,274200277,1821226709,2835909077])
       (.leaf [1589312,280704,220160,636032,10301508,10301572,10301700,10301828,10301956,1015046,10302212,10301460,8540184,60596250,38690848,37473482241,87195907649,158592519825,71428806213,8994860757,58326890197,270264732117]))))
    (.split 4
     (.leaf [8256,18560,4992,49156,43076,106756,106884,15110,35718,107076,64194,107332,106516,628762,372768,630715905,1773368833,1158688273,2421786325,3168872917])
     (.narrow [⟨18,6,true,25903104⟩]
      (.leaf [26688,5248,63492,34948,116996,6662,117124,113542,61956,7174,76612,116756,647194,264224,1972893185,229864961,81618449,2769301009,1956867729,155194017,890704277,756035157,1208481493,160131789,1692039661,360215125,973580631]))))
   (.narrow [⟨16,4,true,43171840⟩]
    (.split 3
     (.split 5
      (.leaf [2041920,442496,695168,400512,5912580,5578884,9535748,334342,9867652,5813126,9867844,3977922,3001092,2913092,10053652,29231128,59138074,22204448,190476357137,196834322133,105303094997,66253785557,129668643245,51611658711,39813450199])
      (.split 6
       (.leaf [1863744,538752,666496,168960,7442436,6037636,8808708,1405446,10211716,4070278,10023492,660164,8420164,10211348,23656472,60069914,27951136,35048828545,25791204881,107589783185,142624173649,121066663637,171748919765,6179946989,84579873197,4116345309,41885811039])
       (.leaf [16448,10368,9088,3072,7296,106500,106628,106756,106884,2950,107012,107140,92932,108564,600090,270368,427628097,2560847505,152055377,82694609,148210337,155196041,2843547205,1696010645,1159367081,616862035])))
     (.leaf [28736,4224,11136,16388,106756,10628,96708,11014,160646,47620,62146,47876,106516,172056,626714,180256,4581240337,1151561361,688926293,2348822229,1960475117,1275080151])))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok108 : Closed box108.1 box108.2 := closed (t := data108) (by decide +kernel)

private def box109 : ℕ × ℕ := (15526174039823932009504030282008738085871345696141580643295798406260559788827304984576,16231909223437354666673648494019906742692563452020530186896303278954360047239003553792)
private def data109 : Tree :=
  .split 2
   (.split 3
    (.split 4
     (.leaf [8256,14464,98308,98436,16646,37254,98564,98692,17158,37766,31236,68164,58050,45828,54084,98324,577562,342048,1167586817,968062465,1225797141,2220459733,2900437461])
     (.narrow [⟨18,6,true,25903104⟩]
      (.leaf [1771584,229504,228480,10129412,10129540,157958,371078,10129668,10129796,1188614,2390918,10129924,3842692,2974468,7156548,10129428,2795544,59590682,38047776,182025975297,66257849937,12164541973,296371032469,68585780949,131878205141,5587372501])))
    (.leaf [12352,8320,3200,102404,102532,2310,6534,102660,102788,2822,7046,102916,86660,41732,62276,102420,602138,356384,1905784321,968062465,215600661,2288848533,2968375701]))
   (.narrow [⟨16,4,true,43171840⟩]
    (.leaf [1726528,383104,299904,332800,9105412,9105540,2236678,5263750,9105668,9105796,2237190,5264262,9105924,9106180,9105428,16189464,53563418,34201632,101218004501,163495481749,71287451221,116031237845,60944135893,121417271765]))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok109 : Closed box109.1 box109.2 := closed (t := data109) (by decide +kernel)

private def box110 : ℕ × ℕ := (15526174039823932009504030282008738085871345696141580643295798406260522704499131990016,16231909223437354666673648494019906742692563452020530186896303278954360047239012188160)
private def data110 : Tree :=
  .narrow [⟨14,2,true,25903104⟩]
   (.split 1
    (.split 3
     (.split 4
      (.split 5
       (.leaf [1835072,524416,879488,494720,9218052,9218180,9038084,180548,180612,9038276,9218628,4881090,9128708,90948,9218068,28708888,54226970,34623520,98184292053,91344451285,272479324629])
       (.split 6
        (.leaf [184846400,40960128,66020224,1005402116,1005402244,1005402372,1005402564,1005402692,23595716,45288774,1005402884,1005402132,1430896664,5852905498,3776159776,31541600,31541728,7563992280705,7697609520705,965915717201,739430438469,8436940656277,6598094237269,5645334130389,26526540663253])
        (.leaf [16448,8320,9088,7296,104452,104580,76036,26948,29060,76228,104964,103044,78596,104468,528410,387104,43488,2843547201,222302881,434117257,1554214549,2971079061,145225301])))
      (.narrow [⟨18,6,true,25903104⟩]
       (.split 5
        (.leaf [2512960,998272,56320,666752,8595460,7768196,8777988,827910,9605508,1483654,9036356,2511554,8596228,474758,9605140,24188952,56498202,35082272,40558749249,48601091729,40548028053,33099179605,182213283541,168994732501,18668196333,14447331757,27144884701])
        (.leaf [22592,7040,5248,106500,57476,112900,115076,31622,115204,37508,99076,114708,524314,303136,76256,1905784321,1893322385,704651913,897390149,1158688341,750168533,1561792981,289411749,627175849,100012509,775219491,226996567]))))
     (.leaf [1747008,256128,396160,128128,10027012,3002500,10027268,10027396,258822,609158,10027524,8016516,10027780,10027028,14110744,58980378,37658656,123909699073,45719425425,19949170197,134429765269,248522412437,65900916437]))
    (.leaf [1681472,211072,216192,10094596,10006660,1102086,1851782,10094852,10094980,8661508,1434180,8661636,10095364,10094612,190488,59377690,37912608,199071626753,60691387973,157179670165,290666779029,46976216789]))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok110 : Closed box110.1 box110.2 := closed (t := data110) (by decide +kernel)

private def box111 : ℕ × ℕ := (15526174039823932009395632669320441923783022208376704206383442335479631740919494934528,16231909223437354666565250881331610580604239964255653749983787932196697771937425965056)
private def data111 : Tree :=
  .split 3
   (.split 4
    (.leaf [1065024,1484928,11136,336896,670912,7311364,7311556,557318,9034052,9034116,2286470,7311876,5253762,558406,11670340,11669524,68642842,25434144,379998926337,74914893329,344811210453,106919176661,29000905205,73829627373,73909567831,68958644567])
    (.split 5
     (.split 6
      (.leaf [1742912,254080,287936,8011844,8011972,2363718,10375428,10375556,664326,1303430,10375684,1913474,8887108,2340422,10639380,8894488,62580762,30091296,91831662081,95051146881,42702638609,95038869077,108655015637,33966372565,268788337109,77474720173,19144956247,9567299927])
      (.leaf [1585216,7311364,3158084,10467460,10467588,10467716,594694,1409926,10467844,787140,10468164,425542,10467348,2897944,52768794,39317536,4538720,4538848,133976028673,44246234753,45249375809,91487219345,100409134673,10024195717,29395955413,287914363349]))
     (.leaf [1783872,434304,234496,1125568,9291780,9291972,9292100,9292164,563974,1831814,6195716,9292420,9292548,9291796,22534168,54652954,34895904,893816337,135779520849,59202776725,193284238933,119404958037])))
   (.split 4
    (.leaf [10304,16512,4992,5312,57348,47172,106756,106884,11014,25478,107012,57986,109380,108564,634906,368672,93844993,2310239745,224571009,823143953,212037201,95647237,2287568597,3101764053,76984821,104950103])
    (.leaf [2619456,7639108,11157764,272902,11430276,8661894,7750148,7750468,11769876,69234714,29104160,266180490753,283821223441,183016582741,107258253653,146767097557,9203201749,26056134125,105710778861,8956570077,89053474263]))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok111 : Closed box111.1 box111.2 := closed (t := data111) (by decide +kernel)

private def box112 : ℕ × ℕ := (15526174039823932009395632669320441923783022208376704206383601611456365968313262473216,16231909223437354666565250881331610580604239964255653749983947208173431999331193503744)
private def data112 : Tree :=
  .narrow [⟨16,4,true,43171840⟩]
   (.split 3
    (.split 5
     (.split 6
      (.leaf [1830976,661632,863104,5789764,4980868,4323654,9396484,809478,10205572,1633030,3382150,10115652,6988612,3128902,10205204,24858648,60031002,21747744,110818135569,217438484181,9471637205,260265511381,2958721517,141697903021,39287064919])
      (.leaf [1929280,415872,738176,33792,8706052,7837828,9306372,870918,10176900,2159494,9245252,373444,9646916,10176532,18978840,59858970,32702496,46796371585,56456556097,8074464785,119136071313,109468831317,84559441621,16789187029,189398550997,30540464621,17613613485,30774724951]))
     (.leaf [1777728,542848,586624,265216,517312,9181188,9181316,9181444,9181572,9181700,5950084,1616580,5950212,3232580,9181204,27004952,54011930,34486304,131745410641,266641805649,52949415637]))
    (.leaf [2805824,276608,994176,2011140,10676484,9593220,1083844,203526,14181254,4852228,5681794,4852484,10676244,21370904,62801946,18223136,386430676497,78266773137,130403233365,219445997269,190871927277,125694914007]))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok112 : Closed box112.1 box112.2 := closed (t := data112) (by decide +kernel)

private def box113 : ℕ × ℕ := (15526174039823932009395632669320441923783022208376704206383442335479668825247676563456,16231909223437354666565250881331610580604239964255653749983947208173469083659375132672)
private def data113 : Tree :=
  .split 2
   (.split 3
    (.split 4
     (.leaf [802880,1398912,103296,210112,9875460,9875588,1378566,3244422,9441540,434500,9875844,1411846,3310470,9875972,5794434,9876292,9875476,58093594,34351136,76195296769,139749193217,2101775889,106318278165,220659812053,292810729941])
     (.leaf [20544,98308,96388,6406,14726,96516,4614,98692,19206,37766,98820,99140,104468,614426,370720,2241328641,759598737,353381909,152055445,2031554901,872427221,1418573525,621316565,294349277,234230229]))
    (.leaf [14400,8320,2944,5312,67588,34884,102532,67844,35140,102788,102916,103044,68356,35652,102420,600090,354336,1368913409,1504933505,2221739605,2968375637]))
   (.narrow [⟨16,4,true,43171840⟩]
    (.leaf [1777728,368768,672640,8910852,8910980,2189574,5151110,8911108,8911236,2190086,5151622,8911364,8911620,9154580,17825816,53856282,33470496,168796630549,171078783317,117708959445,68460328661,95110597077,4782623221,5995397597,7985966551]))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok113 : Closed box113.1 box113.2 := closed (t := data113) (by decide +kernel)

private def box114 : ℕ × ℕ := (15526174039823932009395632669320441923783022208376704206383442335479631740919503568896,16231909223437354666565250881331610580604239964255653749983947208173469083659383767040)
private def data114 : Tree :=
  .narrow [⟨14,2,true,25903104⟩,⟨19,5,true,25903104⟩]
   (.split 1
    (.split 3
     (.split 4
      (.split 6
       (.leaf [1800256,366720,205696,928960,9674756,9674948,9675076,9675204,9675268,4948610,9675588,9674772,18001944,56909850,36335648,97133262337,48928126677,153957021397,276237421013])
       (.split 8
        (.leaf [1562688,559232,123776,507072,9766916,5138564,4630724,10428740,10428804,10428932,2697924,10025732,2137606,10504212,3969048,61794330,36685856,68204713601,172494755457,240666660433,2016153301,253822517717,21706598829,5254240599,3187022167])
        (.narrow [⟨14,0,true,48758784⟩,⟨14,2,true,22855680⟩,⟨19,5,true,22855680⟩]
         (.leaf [12352,6272,7040,3264,94212,80132,18820,61892,11078,90692,109316,163860,421914,299040,227448321,6603947521,1164566145,292806149,337817301,812177109,2096230901,3087019693,1367083485,362641845,4258458193,484577627,690837847,609585623]))))
      (.split 6
       (.leaf [2496576,529280,502784,642240,8585220,7690372,8784132,895494,9681284,1608582,8585732,2609794,284038,8862532,9680916,23334936,56944666,35043360,46866982529,10289057297,42427076177,33233397397,46856261205,179193384661,166444595669,35848065517,21239304669,9030429015])
       (.leaf [2103360,457600,345280,10737668,4208772,10737924,10744196,2749318,10744324,2914948,10742532,10743828,53610522,42954784,4942176,144310793729,10356258433,95923541633,58738093713,182953037393,194231341521,31350847125,62288996821,66806878801,5207361833,2117396771,283251039])))
     (.leaf [1759296,438400,480128,605376,9472004,8179844,9472260,6027652,3445188,9472516,8116868,66822,9472772,9472020,21092376,55715866,35573792,51029472769,6453161553,2098663761,7336267333,7324133013,133423132245,270467010901,44426589909]))
    (.leaf [1697856,319616,150400,425152,9951236,9951364,1106182,1857926,9951492,9951620,9951748,4977284,9952004,9951252,8036376,58538010,37376032,127869122049,60892714501,149596368469,175910621525,51002748629,112022983125]))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok114 : Closed box114.1 box114.2 := closed (t := data114) (by decide +kernel)

private def box115 : ℕ × ℕ := (15526174039823932009504030282033976371809980803277669670899180060628243814417584553984,16231909223437354666673648494045145028631198559156619214499684933322081157157473386496)
private def data115 : Tree :=
  .leaf [1136704,1214592,543616,87168,87232,10768388,5228676,10768644,10768772,123654,1880966,10768900,3228292,10769156,10768404,63348762,37457952,77873018369,99812281985,99812281921,161343983185,247177531857,161343983253]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok115 : Closed box115.1 box115.2 := closed (t := data115) (by decide +kernel)

private def box116 : ℕ × ℕ := (15526174039823932009395632669295203637844387101239247008557518202078398559087112421376,16231909223437354666565250881306372294665604857118196552158023074772235901826992619520)
private def data116 : Tree :=
  .narrow [⟨2,2,false,6602752⟩,⟨2,4,false,41140224⟩]
   (.leaf [1028160,1448064,216192,6944836,6944964,715078,5894468,5894596,1766214,10267204,6599298,7660356,12750868,75005978,19812384,128674428417,407983322625,417825654485,57883626933,134790382005,17615429979,51970639323,114962426327,40203151711])
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok116 : Closed box116.1 box116.2 := closed (t := data116) (by decide +kernel)

private def box117 : ℕ × ℕ := (15526174039823932009395632669295203637844387101239247008557518202078398559087121055744,16231909223437354666565250881306372294665604857118196552158023074772198817498819624960)
private def data117 : Tree :=
  .split 2
   (.narrow [⟨2,4,false,41140224⟩]
    (.leaf [12352,10368,96260,82116,8518,69956,14918,84420,23366,105028,27266,25282,4868,101188,112660,665626,284704,1972893185,1773368833,2891548373,2430675413,608917949,146149813,428566875,484577631]))
   (.split 3
    (.split 4
     (.leaf [12352,10368,79876,80068,55622,26948,70084,66374,105028,32070,49924,43844,44614,149524,589850,899151361,4927485441,1784322693,214044309,2354677461,1826695637,2293633453,1092667829,1307972185,241224265,484573779,2639954267,908202327,282757463])
     (.leaf [186562624,9087104,1008064516,870113476,731910468,137951814,869861828,138203974,1004651076,41976514,4332870,588059396,504949572,1116432404,796667928,6567245850,3167232032,15738531739137,11133786435201,120215219777,120204734101,11133775949397,16511675492053,21447003556309,4416707713469,871219204525,5399806437723,2783479294303]))
    (.split 4
     (.leaf [12352,10368,79876,67780,10502,18758,67908,14918,80324,31558,111172,47810,11012,101188,3654,112660,665626,278560,1570240001,2243130881,2891548373,2363566549,944462269,86034869,282757463,706871639])
     (.leaf [1763392,88192,9132036,9132164,928006,9132292,9132420,928518,10062404,3713666,1196738,5030660,5030724,10287124,11202584,60514330,34301984,202292852225,201332356821,22557865685,274089937365,18929637821,11494541749,11494545751,18929641823])))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok117 : Closed box117.1 box117.2 := closed (t := data117) (by decide +kernel)

private def box118 : ℕ × ℕ := (15526174039823932009395632669295203637844387101239247008557518202078435643415302684672,16231909223437354666565250881306372294665604857118196552158023074772235901827001253888)
private def data118 : Tree :=
  .split 2
   (.narrow [⟨2,4,false,41140224⟩]
    (.leaf [12352,10368,3200,100356,88260,74052,14918,88516,15174,102980,6786,51906,103236,112660,659482,296992,1905784321,1840477697,2824439509,2497784277,541809085,435560795,296814043,139159903]))
   (.split 3
    (.split 4
     (.leaf [10304,10368,81924,55492,28934,49476,27206,74180,37702,111172,23170,23234,111364,116756,682010,260128,1368913409,2578675201,3025766101,2229348821,1145788861,86034869,232421723,240190811,841089367])
     (.leaf [1728576,64640,8945668,8528004,8528132,418310,8946052,10259012,3943042,10138372,10444820,14743576,61440026,33597472,202762614273,185092011733,66245736149,220067301845,28123552189,14984202677,4448115031,34700224863]))
    (.split 4
     (.leaf [1032256,1036416,9367556,8345732,1677574,752006,8345860,1022470,3608964,5761476,1358598,10725956,2710146,2765506,9450244,1116996,161350,10725396,63092762,32583712,164510561793,152030115329,24646790661,254214244053,276704602581,44498115005,39294468439])
     (.leaf [1718336,63616,9332740,8167556,8167684,1167878,9333124,9333316,5411458,744130,9333508,10086420,15898648,59332634,35055648,177462572545,121335099093,111477110485,236441864661,31506964957,31506960861])))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok118 : Closed box118.1 box118.2 := closed (t := data118) (by decide +kernel)

private def box119 : ℕ × ℕ := (15526174039823932009504030282008738085871345696140212473073255927227010632585202040832,16231909223437354666673648494019906742692563452019162016673760799920847975325082238976)
private def data119 : Tree :=
  .narrow [⟨2,2,false,6602752⟩,⟨2,4,false,41140224⟩,⟨18,6,true,27934720⟩]
   (.leaf [12352,14464,9344,84036,84164,20806,84292,84356,21318,111172,68290,84740,22086,110612,647194,284704,93844993,3518199297,2824439509,2296457685,706871733,215644597,753009111])
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok119 : Closed box119.1 box119.2 := closed (t := data119) (by decide +kernel)

private def box120 : ℕ × ℕ := (15526174039823932009504030282008738085871345696140212473073255927227010632585210675200,16231909223437354666673648494019906742692563452019162016673760799920847975325090873344)
private def data120 : Tree :=
  .split 1
   (.split 2
    (.narrow [⟨2,4,false,41140224⟩,⟨18,6,true,27934720⟩]
     (.leaf [1290304,1038464,603264,171200,10272772,10272964,319750,10273092,9015684,1257924,320326,10273348,6245058,320838,10273540,701958,747142,10272788,60432410,35123232,84852340225,187732030977,24449027713,225692976853,315627743701]))
    (.split 3
     (.split 4
      (.leaf [1214528,1228928,474240,9193476,9193668,3621126,8444228,698756,7745988,4371270,9927236,8106690,2889030,8444676,4372038,9926676,58396698,29368352,251418342913,198782322389,359986702805,16446609853,32164071861,32155020763])
      (.narrow [⟨18,6,true,25903104⟩]
       (.leaf [1806400,239744,531584,10094596,10094788,10094916,10094980,2865668,7230020,2865858,472390,10095364,10094612,10246168,59383834,37916704,108340442625,72232382017,72223411861,64562751189,77117372117,283015416277])))
     (.split 4
      (.leaf [8256,12416,3200,96260,63620,32964,33030,22918,96516,96644,21254,96836,72386,21830,97028,22022,96276,569370,337952,630715905,1303606785,759598597,1884915413,3638634965])
      (.narrow [⟨18,6,true,25903104⟩]
       (.leaf [1708096,137344,339072,10178564,10178692,10178820,10178948,7971332,2206276,3986052,9026308,10178580,9541656,59873306,38228000,181958866433,299726475669,52949415637,149997598421])))))
   (.split 2
    (.narrow [⟨2,4,false,41140224⟩,⟨18,6,true,27934720⟩]
     (.leaf [12352,12416,9344,102404,102596,6406,2438,94532,102788,102980,60098,103172,19974,28294,102420,595994,346144,496498177,1773368833,759598721,219615621,2287568597,3034655189]))
    (.split 3
     (.split 4
      (.leaf [10304,12416,3200,102404,102532,30982,18822,2436,100804,23302,102980,76482,23878,103172,24070,102420,602138,356384,697824769,1572042241,621817349,2019133141,3839961557])
      (.narrow [⟨18,6,true,25903104⟩]
       (.leaf [1673280,159872,552064,10102788,10102916,10103044,10103172,7895556,2208324,3947140,6945540,10102804,14047256,59428890,37945376,140015826433,296840794501,49661081301,152077973205])))
     (.leaf [12352,8320,7296,104452,104580,104708,51588,51652,104964,105092,72452,104468,610330,360480,1503131137,1437824577,2288848533,3035484565])))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok120 : Closed box120.1 box120.2 := closed (t := data120) (by decide +kernel)

private def box121 : ℕ × ℕ := (15526174039823932009395632669320441923783022208375336036160899856446119669005573619712,16231909223437354666565250881331610580604239964254285579761404729139957011745453817856)
private def data121 : Tree :=
  .narrow [⟨2,2,false,6602752⟩,⟨2,4,false,41140224⟩]
   (.leaf [1011776,1310848,134144,134336,8962052,223364,8739012,1833222,6906116,2056516,8962436,1833734,8962628,6875778,1834310,10797892,10797076,63506458,30126112,97066153473,240345380353,261864654549,261470890453,55793379805,55786395991,4367018335])
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok121 : Closed box121.1 box121.2 := closed (t := data121) (by decide +kernel)

private def box122 : ℕ × ℕ := (15526174039823932009395632669320441923783022208375336036160899856446119669005582254080,16231909223437354666565250881318991437634922410686241065959713901956059372458050224128)
private def data122 : Tree :=
  .split 2
   (.narrow [⟨2,4,false,41140224⟩]
    (.leaf [12352,12416,3200,7360,94212,94404,14662,82244,82372,27462,82436,70274,30022,3462,109316,108564,636954,280608,3316872705,88510017,2623112917,2632002005,643881429,428566875,474704223]))
   (.split 3
    (.split 4
     (.leaf [1232960,1046656,687296,7966724,1093638,9060548,2687238,8433988,8434116,3314502,7860804,6171266,3888454,10654468,10887188,64040986,24565792,335707076097,265421424341,259860277717,37417481645,14977208765,7535118765,65520959835,88061151575])
     (.split 6
      (.leaf [18496,2176,7360,96260,84164,72004,12870,84420,15174,92676,47746,7494,103172,102420,176152,600090,315424,1503131137,743962325,1687008981,2299038165,419935677,421583195,239166811])
      (.leaf [1505344,416960,10115076,10115268,10115332,10115524,10115588,166532,10115844,468486,10115092,16431128,42991642,37992480,8505952,8506080,57941685761,82162742913,4588377745,86718926405,30879364821,295162120661])))
    (.split 4
     (.leaf [12352,12416,5312,94212,41092,53444,41222,10500,82244,94596,2822,39750,94788,84610,42310,60164,35652,42566,94228,550938,325664,2041804289,1616479957,4242614741])
     (.leaf [1720384,125056,218304,10174468,10174596,10174724,10174852,10174980,5087876,10175236,10174484,6776856,59854874,38217760,205178533377,36585041493,298585624917,54358701781,112349525717])))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok122 : Closed box122.1 box122.2 := closed (t := data122) (by decide +kernel)

private def box123 : ℕ × ℕ := (15526174039823932009395632669320441923783022208375336036160899856446156753333763883008,16231909223437354666565250881318991437634922410686241065959713901956096456786231853056)
private def data123 : Tree :=
  .split 2
   (.narrow [⟨2,4,false,41140224⟩]
    (.leaf [12352,10368,3200,5312,104452,67716,37060,61764,104836,105028,62082,9542,17798,105220,104468,618522,360480,1100477953,1572042241,558272065,2354677461,3101764053]))
   (.split 3
    (.split 4
     (.leaf [10304,12416,3264,96260,45188,53444,45318,6534,20804,96708,43846,96836,86658,44358,97028,44614,96276,571418,337952,1974695425,219164165,1683588821,4309723605])
     (.leaf [1773632,104576,10356740,10356868,10356996,10357124,10357316,5177988,10357508,10356756,2191384,60917786,38895648,250544125441,304625422661,36920585813,58318124757,111342892757]))
    (.leaf [14400,8320,3264,104452,104580,104708,53636,53700,53764,53828,53892,105220,104468,618522,364576,2174219777,833844737,2288848469,3035484501]))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok123 : Closed box123.1 box123.2 := closed (t := data123) (by decide +kernel)

private def box124 : ℕ × ℕ := (15526174039823932009504030282033976371809980803276301500676637581594731742503663239168,16231909223437354666673648494045145028631198559155251044277142454288569085243552071680)
private def data124 : Tree :=
  .split 0
   (.narrow [⟨2,2,false,6602752⟩,⟨2,4,false,41140224⟩,⟨18,6,true,27934720⟩]
    (.leaf [10304,14464,7296,77828,78020,18758,45380,78212,78340,23172,40198,78596,30214,20102,120852,708634,260128,431191553,625380993,3980824129,1826213509,2161757845,442554837,1435199965,1414228439]))
   (.narrow [⟨19,5,true,25903104⟩]
    (.leaf [1052736,1521792,8669188,3494020,780484,4385030,3281220,3281284,7899652,3355268,4818182,7758596,7855622,2565766,13166612,70010906,14723104,482936786561,41482323513,32562073221,389983882821,101013651957,91368071645,46238019005,63698244029,135170134339,129266483671]))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok124 : Closed box124.1 box124.2 := closed (t := data124) (by decide +kernel)

private def box125 : ℕ × ℕ := (15526174039823932009395632669295203637850263347599059827755312863843241402343938260992,16231909223437354666565250881306372294671481103478009371355817736537078745083818459136)
private def data125 : Tree :=
  .split 1
   (.split 2
    (.split 3
     (.leaf [1540160,637056,1137792,8566852,8566980,8257860,6431172,8915460,2137094,3670722,5458756,3110470,10768404,45248536,63338522,323675338453,70682970581,81408983477,72147960237,10080647589,198455726379,78805248475,3452479835,46995646807])
     (.split 4
      (.leaf [14400,10368,9344,106564,106692,94532,94596,11078,102916,70338,5446,82756,26182,108564,634906,274464,764933633,2511566337,2556004053,2900437461,274366901,81426861,505549099,418879963])
      (.narrow [⟨18,6,true,8634368⟩]
       (.leaf [14400,2176,3072,13440,57412,22724,55620,33350,88452,100868,37570,49988,9798,104468,475160,610330,182304,3431839445,505546157,1020950957,309384363,1211673055]))))
    (.narrow [⟨16,4,true,60440576⟩]
     (.leaf [1685568,376960,525312,590976,8347716,6844612,6844676,1503814,8348036,9990660,4797122,8348484,9990164,27418648,58763290,31352864,18146129409,68680906241,256967356117,170406742485,53857092021,57216240093])))
   (.split 2
    (.split 3
     (.split 4
      (.leaf [12352,12416,11392,100420,100548,74052,74180,27462,84484,96962,17734,62276,40518,112660,663578,215072,3853743617,3025766101,1960913365,551685557,149032365,274366893,1297285595,339790295])
      (.narrow [⟨18,6,true,8634368⟩]
       (.leaf [1572928,143488,320512,1094784,6262852,3029188,5292356,3234374,8526212,9744900,4131522,6263556,10057748,44779544,59162650,23519264,44836237013,273008146133,30818902485,56535283117,57585336749,116236265951])))
     (.split 4
      (.leaf [10304,14464,7296,75844,75972,69956,70020,8966,2950,51716,16964,111298,9542,2820,66372,9798,120852,706586,239648,429389313,4591941121,92083729,3965290197,1980355029,156434907,1582368219])
      (.narrow [⟨18,6,true,8634368⟩]
       (.leaf [22592,9216,7296,71748,41542,21190,72068,6918,13190,72196,78530,72516,18574,98324,415768,577562,268320,427628049,1955444437,1076014813,683059677,1237887453,872585695]))))
    (.narrow [⟨16,4,true,60440576⟩]
     (.leaf [1792064,399488,570368,554112,8372292,7260356,7123204,1112582,8233348,140038,9536004,4827842,8233796,140870,9560084,33695768,56234010,30922784,13515617793,120934196949,111678437077,195438348757,42717020597,1498612187,42049013211])))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok125 : Closed box125.1 box125.2 := closed (t := data125) (by decide +kernel)

private def box126 : ℕ × ℕ := (15526174039823932009395632669295203637850263347599059827755312863843241402343946895360,16231909223437354666565250881306372294671481103478009371355817736537041660755645464576)
private def data126 : Tree :=
  .split 2
   (.split 3
    (.split 4
     (.leaf [1521728,438400,824448,1658884,8620100,9148612,8886596,1131078,10017156,265030,10017284,6236866,265542,8436484,1846854,10729492,3231768,63119386,31684640,107199591937,160888485377,251130635989,244427737557,51819975085,60481313243])
     (.narrow [⟨18,6,true,8634368⟩]
      (.leaf [1857600,205824,1248384,7229508,3164356,5472580,9400708,9763332,5511874,4305668,2924102,11345940,48128024,66746394,985120,219389884117,152416947925,11950315965,171407970733,133184532739,95783791067,84829317599])))
    (.split 4
     (.leaf [1785920,12416,406656,7651332,2021444,7651524,7651588,2021958,516806,9673092,10097156,5274306,5987076,3687236,10096660,13395992,59387930,36331552,175851959809,117043623637,110067824341,210336516565,53364838877,13829364157,12924799453])
     (.narrow [⟨18,6,true,8634368⟩]
      (.leaf [2334784,767104,10231876,3375300,2777348,701062,598726,9822596,66310,111494,9822724,7770818,9655044,12343316,16220184,69683226,13043744,245175416321,3648853521,13708209669,345623367381,129736047069,94994213341,16315853345,13730106073,224721023235,5925022171,69256518111]))))
   (.narrow [⟨16,4,true,60440576⟩]
    (.split 3
     (.split 5
      (.leaf [1841216,263168,844928,9734148,7039172,5822788,2695750,8518020,8518148,4344514,5462852,10166292,38584344,59797530,22294560,43177735681,251602138837,81482878677,100131363245,139736881627,2655086043])
      (.split 6
       (.leaf [1863744,351232,8255492,5222596,4190532,3033670,7223684,9869828,1436290,9870148,11069460,27211800,65116186,25507872,158336546305,155433395925,188387299029,45986826709,86776699325,31888642477,65721794907,28416672095,44564531551])
       (.split 8
        (.leaf [2068544,539776,8921092,7755972,6971652,8857988,10809860,4735682,8858372,11051028,14729240,65009690,28454944,210212312577,63894017749,236571463381,26388560341,113164980693,56373916093,7532650933,43919929821,23636427227,61823313187,9897907675])
        (.narrow [⟨16,2,true,14221312⟩,⟨16,4,true,57393152⟩,⟨18,6,true,14221312⟩]
         (.leaf [16448,3200,96260,39044,35012,96644,111108,47746,97028,157716,200728,514074,2576258561,2711633409,550452897,437206561,1911546501,2627546837,350454229,881410549,431731165,235114973,685903293,234752477,3186202915,2415930971,1904519639])))))
     (.leaf [1771584,177152,183424,9093124,7889028,7889156,1202694,9093508,1909638,9093636,2144962,4270852,4823876,10033172,20523032,59021338,37111840,147263583745,62570436113,97783379669,231068536533,37883597277,32453478877])))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok126 : Closed box126.1 box126.2 := closed (t := data126) (by decide +kernel)

private def box127 : ℕ × ℕ := (15526174039823932009395632669295203637850263347599059827755312863843278486672128524288,16231909223437354666565250881306372294671481103478009371355817736537078745083827093504)
private def data127 : Tree :=
  .split 2
   (.split 3
    (.split 4
     (.leaf [1755200,112768,529536,6244356,3049540,8018116,1775940,1274438,9292164,6244868,3050052,6245058,9292548,10289172,21647384,60526618,34902048,131895653889,159322207957,86244177621,221812132309,40098189789,34399635933])
     (.narrow [⟨18,6,true,8634368⟩]
      (.leaf [2504768,465920,773248,9173060,829762,3711686,8464772,320262,8786436,8231618,8344324,321094,11896852,33853464,67248154,8243232,120621364737,12429649413,253013135061,93823956701,87860115933,102711732701,16255159741,14101260833,219687858435,12418853595,14788635099,89254959583])))
    (.split 4
     (.leaf [1669184,82048,371840,8726532,4108484,4108548,1872454,2318982,461510,8726916,8727044,1143426,5505730,8727300,10164244,24924184,59791386,32776224,124043916801,164157568725,188324809173,91134359261,57814929885,49566239197])
     (.narrow [⟨18,6,true,8634368⟩]
      (.leaf [2312256,379904,224384,9609284,4029062,9374084,883462,1485702,9374212,7955074,438978,9609988,12421140,16527384,73062426,10379296,241752864257,48678901265,275024842453,18725646045,84230911709,101749008861,110227925469,231633236227,7717531103,84359555551]))))
   (.narrow [⟨16,4,true,60440576⟩]
    (.split 3
     (.split 5
      (.leaf [2099264,627712,275584,9003012,7245956,5959940,1757702,7717252,9003524,5237442,7717700,10172436,26896408,59838490,31496224,100354487809,92215094997,198050975445,109269164501,3375370709,42180149685,21643252189,39146684891,41377924571])
      (.split 6
       (.leaf [1990720,541696,8910852,6760580,5486852,2150918,7637380,9527812,3693186,8217412,10614804,23420952,62445594,31174688,115185546753,31834596993,31823875653,81744361173,188320190165,54909663701,56659808725,36991798717,37921446333,18745590235,18952907099,55537894875])
       (.leaf [2207808,236544,451712,10872836,10872964,10873220,10873348,2779842,513286,10873604,185862,10872852,63957018,44378144,198199211521,14587598465,12570850881,57403053633,69941710469,226443596229,14570139221,13424045781,140603780821,66852399573])))
     (.leaf [1781824,334848,7413764,3944580,1835398,3944708,3467782,7414148,1026822,3560326,7414276,5288578,1581762,7414532,10127380,25509912,59568154,30257184,77470365185,56530638353,60143816213,96236383957,221673295573,17795819989,18676191701,109086101981,93522545117])))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok127 : Closed box127.1 box127.2 := closed (t := data127) (by decide +kernel)

private def box128 : ℕ × ℕ := (15526174039823932009395632669320441923788898454735148855358694518210962512262399459328,16231909223437354666565250881331610580610116210614098398959199390904762770674098028544)
private def data128 : Tree :=
  .split 2
   (.split 3
    (.split 4
     (.leaf [16448,10368,9344,5312,104516,104644,104772,104836,104964,62082,70404,35652,104468,608282,360480,429389313,2578675201,2287568597,3101764053])
     (.narrow [⟨18,6,true,8634368⟩]
      (.leaf [22592,11264,9344,3264,86084,32964,51782,86404,86532,64130,86852,14478,96276,366616,563226,319520,2626533077,1555474909,148974045,499689949,335714783])))
    (.split 4
     (.leaf [12352,10368,5248,75780,26692,102596,57604,45380,102788,11014,17286,102916,60034,103236,102420,604186,356384,1368913409,1169389057,561845777,2287568597,3034655189])
     (.narrow [⟨18,6,true,8634368⟩]
      (.leaf [22592,2176,13312,3200,77892,24772,24836,27142,78212,13062,25478,78340,70274,5382,13702,78660,39054,94228,329752,555034,292896,427628049,420490833,1821226709,805318365,1222715869,768125405,703992285]))))
   (.narrow [⟨16,4,true,60440576⟩]
    (.split 3
     (.split 5
      (.leaf [167573568,27070592,56077312,48288896,741560388,613138628,597086468,128422406,725508484,16052998,984750596,434387586,730172228,11392582,984750100,4013168664,5792647194,2724915232,12717200860885,13938587449045,13586810833365,6290455298493,2204414669237,5372974818779,1039552090463])
      (.leaf [1820736,516224,650240,650432,9306180,9306308,9306372,9306500,9306628,4735620,1365254,3208582,9306884,9306132,19779608,54743066,34953248,105110318657,35511299653,274493542725,56170641109,93626152661]))
     (.leaf [18496,4224,3072,71684,30788,102532,102660,102788,19206,33670,102916,5382,11654,103236,102420,14360,602138,385056,1771566593,763172369,353381969,1763119445,805318357,1217246933,1359514069])))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok128 : Closed box128.1 box128.2 := closed (t := data128) (by decide +kernel)

private def box129 : ℕ × ℕ := (15526174039823932009395632669320441923788898454735148855358694518210999596590581088256,16231909223437354666565250881331610580610116210614098398959199390904799855002279657472)
private def data129 : Tree :=
  .split 2
   (.split 3
    (.split 4
     (.leaf [12352,10368,5248,98308,12356,110788,94596,111108,66178,78596,33604,110612,651290,385056,1301804545,1974695425,2488895189,3303090645])
     (.narrow [⟨18,6,true,8634368⟩]
      (.leaf [2803776,49280,1547264,447616,6631492,1341636,5478788,6631940,7991938,79110,6632260,5652622,9807892,48373784,57688090,24903712,5054565953,10557492817,15583766021,120536807125,99992219357,85234124509,145924598237,127271309789,4227870175])))
    (.leaf [12352,10368,3072,100420,51332,32964,76036,16902,92548,8966,92676,76420,9478,92932,110612,649242,321568,1704457729,1840477697,2758610517,2297286997,566798813,293120475,339257823]))
   (.narrow [⟨16,4,true,60440576⟩]
    (.leaf [1935424,452736,797696,9381956,8208516,1174022,9185668,9382404,4690564,9382724,10137620,26945560,59633690,35233824,70960805377,114901085781,234094006613,90060107477,25242220245,36938082781,26413271517]))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok129 : Closed box129.1 box129.2 := closed (t := data129) (by decide +kernel)

private def box130 : ℕ × ℕ := (15526174039823932009395632669320441923788898454735148855358694518210962512262408093696,16231909223437354666565250881318991437640798657046053885157508563720902215714876063744)
private def data130 : Tree :=
  .split 2
   (.split 3
    (.split 4
     (.leaf [1736768,235648,527488,390336,2488324,7821380,8304836,8304964,109126,9896324,10310148,4967042,408838,292230,10310404,10309652,18864152,48848922,38723616,95791085057,26193858113,129126741717,305765321173,16677196437,65701850845,24108868129,56123988483])
     (.narrow [⟨18,6,true,8634368⟩]
      (.leaf [3512384,1004544,1576128,11663428,749764,346434,3455686,10959236,11825668,6052482,5756166,13696390,10607364,11976724,58986522,8126496,419250474561,22767906309,2564410949,215365062357,65910191837,271200211421,63828929057,28398981565,2387171805,25339939545,26981346883,304043700483,10622642651])))
    (.leaf [1591360,59520,158912,7106564,3061828,8460420,8460548,260614,10168708,10168836,8460932,177414,10169092,10168340,8259608,49766426,38191136,5177824,5177952,146592495105,28743994945,28740431441,28740595205,28735352341,35511299669,294626201941,17515425501,38462666461]))
   (.narrow [⟨16,4,true,60440576⟩]
    (.split 3
     (.split 6
      (.leaf [2564160,830464,765120,8200196,1536068,1536132,8200388,9738500,9738628,9738756,2593410,4101510,9739076,9738260,8275992,57282586,39745568,78275671553,27204085377,134373346881,27193364053,6313998037,225699827413,172081740245])
      (.leaf [18496,5120,5312,116740,104580,6340,117124,117252,19076,7430,36230,115460,116756,38936,405530,387104,140000,1436022273,964499073,424054337,1564479137,2836861381,1759104597,280406485,209334749,88087043,703174947]))
     (.leaf [18496,3264,49156,55364,98436,49412,104836,104964,76420,105220,104468,20504,577562,423968,18912,19040,2509764097,1554214485,2501316949,134739669,77758933,488051157,201338589])))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok130 : Closed box130.1 box130.2 := closed (t := data130) (by decide +kernel)

private def box131 : ℕ × ℕ := (15526174039823932009395632669320441923788898454735148855358694518210999596590589722624,16231909223437354666565250881318991437640798657046053885157508563720939300043057692672)
private def data131 : Tree :=
  .split 2
   (.split 3
    (.split 4
     (.leaf [1857600,26752,140416,9857028,7282884,9429380,10058244,109830,241030,9857796,1876110,11360276,16674840,62789658,36974624,209473500673,19818516033,213156041045,174827878101,9345468885,16744305301,83953200861,52379111901,6979333565,51847940573,4835421763,17670609411])
     (.narrow [⟨18,6,true,8634368⟩]
      (.leaf [24640,5312,96260,20612,90500,131588,27910,101766,76548,147476,665626,98336,2174219777,3443953217,1095143121,618489349,1487105605,1305037317,883125845,136490709,210613981,950174173,762064317,884347325,219314691,2389356803,219314707,673525467,1412999647])))
    (.leaf [18496,2176,86020,32836,49284,117124,117252,17028,117508,116756,583706,440352,55776,2308437505,1236497921,430622241,169183749,1483542101,3639464277,217195149,402665181]))
   (.narrow [⟨16,4,true,60440576⟩]
    (.leaf [16448,3072,104452,104580,104836,104964,98948,105220,104468,96280,516122,423968,49888,1905784321,229295649,3105296709,437619205,203599445,1151561301,134229717]))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok131 : Closed box131.1 box131.2 := closed (t := data131) (by decide +kernel)

private def box132 : ℕ × ℕ := (15526174039823932009395632669295203637844387101240615178779742129158516344869861916672,16231909223437354666565250881306372294665604857119564722380247001852353687609742114816)
private def data132 : Tree :=
  .narrow [⟨2,2,false,6602752⟩,⟨2,4,false,41140224⟩]
   (.leaf [10304,10368,90116,12356,102532,2244,104708,104836,4870,9094,105028,57986,4802,105284,104468,612378,350240,2040002049,900953601,289836561,2354677461,3101764053])
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok132 : Closed box132.1 box132.2 := closed (t := data132) (by decide +kernel)

private def box133 : ℕ × ℕ := (15526174039823932009395632669295203637844387101240615178779742129158516344869870551040,16231909223437354666565250881306372294665604857119564722380247001852353687609750749184)
private def data133 : Tree :=
  .split 1
   (.split 2
    (.narrow [⟨2,4,false,41140224⟩]
     (.leaf [1099840,1022080,9834500,7286916,864452,4972804,3178820,1681990,9834884,9835076,3644034,3644098,9835332,10919956,64229402,33620000,201755981313,162096444929,277501019861,228386220501,45398499805,45398495709]))
    (.split 3
     (.split 4
      (.leaf [10304,10368,98308,98436,10502,10630,98564,67972,33220,4870,105028,4738,56002,105284,104468,616474,344096,1972893185,968062465,356945413,2421786325,2967546325,139155901,81430871,102891863])
      (.leaf [1896512,168064,9906180,9672836,934278,9672964,233990,9906564,934790,9906756,2693762,2693826,9907012,10057748,6852632,59160602,37208096,217056802305,30615916053,119791595221,94498567893,279190211029,6341140957,6341136861]))
     (.split 4
      (.leaf [10304,12416,98308,86148,10502,18822,86276,12806,98692,20996,78404,4738,64194,99140,104468,618522,344096,1771566593,1169389057,625380869,2556004053,2497784277,299530717,361454045])
      (.leaf [18496,100356,75908,18822,76036,25094,6790,100740,19334,100868,29378,41732,60228,100372,94232,585754,372768,1905784321,1427575061,939536085,1754117845,755534293,817482205]))))
   (.split 2
    (.narrow [⟨2,4,false,41140224⟩]
     (.leaf [10304,10368,96260,75908,76036,2566,21062,96644,96836,49794,27330,49924,49988,110612,649242,329760,1905784321,1907586561,2891548373,2095131093,569778653,569774557]))
    (.split 3
     (.split 4
      (.leaf [8256,12416,96260,71812,10502,22918,71940,25094,96644,96836,37506,37570,97028,106516,630810,331808,1436022273,1840477697,756035077,2824439509,1960913365,567966173,696998365])
      (.leaf [18496,100356,75908,18822,76036,25094,6790,100740,19334,41476,59972,29314,101124,100372,94232,585754,372768,1905784321,1427575061,939536085,1754117845,755534293,817482205]))
     (.leaf [8256,16512,90116,61702,63748,33286,102788,49926,90628,72452,118804,692250,313376,3182654977,1827524885,1282215573,1282215509,1693307349,766578157,220252653,1106645469])))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok133 : Closed box133.1 box133.2 := closed (t := data133) (by decide +kernel)

private def box134 : ℕ × ℕ := (15526174039823932009504030282008738085871345696141580643295479854307128418367951536128,16231909223437354666673648494019906742692563452020530186895984727000965761107840368640)
private def data134 : Tree :=
  .split 0
   (.narrow [⟨2,2,false,6602752⟩,⟨2,4,false,41140224⟩,⟨18,6,true,27934720⟩]
    (.leaf [10304,12416,5248,86020,12356,100484,2310,100612,100740,6918,9094,100868,101124,3590,112660,657434,335904,1033369089,1437824513,968062529,289836561,2498613653,2757330645,174119381,428567005,407595479]))
   (.leaf [1130560,1026176,226432,10637316,10637444,10637572,5319044,5319108,10637828,5319300,10638084,10637332,62576666,34455584,171624101377,124716807681,233948647061,134501749141,174297305557])
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok134 : Closed box134.1 box134.2 := closed (t := data134) (by decide +kernel)

private def box135 : ℕ × ℕ := (15526174039823932009395632669320441923783022208376704206383123783526237454788323115008,16231909223437354666673648494045145028631198559156619214499366381368686871026301566976)
private def data135 : Tree :=
  .split 6
   (.split 0
    (.narrow [⟨2,2,false,6602752⟩,⟨2,4,false,41140224⟩]
     (.leaf [10304,12416,90116,8260,100484,100612,100740,4870,9094,100868,4802,101188,112660,661530,333856,1905784321,1639151105,289836689,2364395861,2824439509,174119381,428567005,407595479]))
    (.narrow [⟨19,5,true,25903104⟩]
     (.leaf [1159232,1167488,580800,10903556,10903684,8177924,2726212,8178052,2726340,10904068,10904324,10903572,64139290,35315744,109951055361,189611079169,198993367381,239787118293,117523206613])))
   (.leaf [2112,59520,118788,118916,119044,119172,66052,54534,119556,118804,700442,1504933377,3108408897,3094154901,3365622229,3899725099])
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok135 : Closed box135.1 box135.2 := closed (t := data135) (by decide +kernel)

private def box136 : ℕ × ℕ := (15526174039823932009395632669295203637850263347600427997977536790923359188126687756288,16231909223437354666565250881306372294671481103479377541578041663617196530866567954432)
private def data136 : Tree :=
  .split 1
   (.split 2
    (.split 3
     (.split 4
      (.leaf [14400,10368,7296,102468,98500,76036,22852,4678,102788,76292,27204,64194,103236,104468,616474,356384,1570240001,1639151105,2421786325,2900437461,162425309,106596829])
      (.narrow [⟨18,6,true,8634368⟩]
       (.leaf [1783872,133248,855040,431232,9461828,8262214,4035270,9462148,1495814,2931590,9462276,3166850,2261698,9462596,9461780,23130136,55656474,35536928,96054185489,177847776981,41609768669,56718961117,211810331101])))
     (.split 4
      (.leaf [8256,12416,73732,14404,53380,2244,55556,35398,90500,11014,25478,90628,64130,19138,90948,110612,655386,311328,1436022273,2243130881,823143953,3159983829,1356933589,1101949405,777685469])
      (.narrow [⟨18,6,true,8634368⟩]
       (.leaf [2515008,11392,4882500,4530370,1943876,436806,2335366,11356548,1760006,21535622,4882948,9329282,4883268,4348046,11356180,50241562,18337824,120690275841,91215455761,560511069713,92228554273,14840346325,189448335069,121741346525,212145437165,100097974801,139720666591]))))
    (.narrow [⟨16,4,true,60440576⟩]
     (.leaf [1751104,252032,134144,46208,9883652,8165508,8165636,1718790,498310,9884036,1911558,3748742,9884164,4692610,828098,9884484,9883668,4655128,58134554,37120032,144847664641,122830622225,88919766741,119463065301,240065743317,56316512733])))
   (.split 2
    (.split 3
     (.split 4
      (.leaf [8256,12416,3200,86020,43204,43332,43590,86404,13062,25478,86532,43650,45762,31492,56132,112660,667674,299040,966260225,2780001793,826707473,3361310421,954280405,1370384861,979012061])
      (.narrow [⟨18,6,true,8634368⟩]
       (.leaf [2359360,104576,60416,181376,6041668,909506,4247812,2415174,2441862,11198852,10113926,6042116,9667202,6042372,2168974,11198484,4077592,65875994,22689824,196253054465,331404971537,215898502869,142270803677,7387842269,4041288157,169053159917,145156484575])))
     (.leaf [10304,14464,3200,94276,69764,82180,23046,106884,29574,78340,17156,64324,120852,708634,272416,1570240001,2041804289,957361745,3295481365,351130005,1424871765,756092397,342953451,208733675,876128735]))
    (.narrow [⟨16,4,true,60440576⟩]
     (.leaf [1706048,215168,136192,8445956,5277828,5277956,3166726,8446340,2124550,4268934,8446468,7008898,4530948,3707716,10027028,18176024,57751578,31721504,92301424129,136453721617,8222247429,3433262613,98381606613,154762327765,137858943445,23567387101,77069183453,11634504401,55068756445])))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok136 : Closed box136.1 box136.2 := closed (t := data136) (by decide +kernel)

private def box137 : ℕ × ℕ := (15526174039823932009395632669295203637850263347600427997977536790923359188126696390656,16231909223437354666565250881306372294671481103479377541578041663617196530866576588800)
private def data137 : Tree :=
  .split 1
   (.split 2
    (.split 3
     (.split 4
      (.leaf [16448,102404,61572,61700,16902,31366,102788,4870,7046,102916,51842,4802,92932,11076,102420,75800,600090,383008,2040002049,222727697,1284355797,2567473621,872937181,484518365])
      (.narrow [⟨18,6,true,8634368⟩]
       (.leaf [2572352,148480,191616,8962116,825538,1616132,4678278,11403652,314118,5401478,8962564,8962690,8962820,12814356,75380762,10063904,319263602177,176987475473,266703343317,81359807981,43220381405,85908633309,63631174109,14445742557,44907762157,217205406755,113481100767])))
     (.leaf [1863744,5834756,3141700,2410628,3569924,2548230,3048070,8978820,445190,859014,8006148,5835524,3142468,11241492,20965400,60405786,33720352,2947552,191085671937,34310467281,118189420181,90548146581,78669877589,44705214165,38018788045,93751095005,83518597597,26776448479,47449680351]))
    (.narrow [⟨16,4,true,60440576⟩]
     (.leaf [1742912,8861700,6469764,1503622,6469892,2392582,205446,8862084,3679110,8862212,4229762,887490,6687492,2175812,10278932,10577944,60465178,36171808,170684577281,71291014673,49272180245,75229558485,210130570965,94307881429,19073673693,57009623517,48828041693])))
   (.split 2
    (.split 3
     (.split 4
      (.leaf [18496,98308,41092,47364,31238,35462,104836,2822,15238,98820,55938,6850,99076,104468,73752,610330,368672,2174219777,491163153,98836185,1418573525,1963493845,201338349,805318365,820062685,241224157])
      (.narrow [⟨18,6,true,8634368⟩]
       (.leaf [20544,129028,2694,125316,41734,41862,125444,129796,153620,604186,75808,3247961601,1564904977,692489809,424054481,1372146181,1956867669,144867797,548841885,814593757,1896384989,1041803741,1695709699,3664425219,134229471,674802143])))
     (.leaf [18496,2176,120836,41092,121220,100868,121604,120852,587802,452640,61920,2241328641,1437824513,296404513,571836933,1215106581,3773681941,671100637]))
    (.narrow [⟨16,4,true,60440576⟩]
     (.leaf [18496,110596,67716,10500,110980,11014,23430,111108,111364,110612,651290,452640,2308437505,625380881,146976401,1822649877,3105296661,77758869,469774037])))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok137 : Closed box137.1 box137.2 := closed (t := data137) (by decide +kernel)

private def box138 : ℕ × ℕ := (15526174039823932009395632669320441923788898454736517025580918445291080298045148954624,16231909223437354666565250881331610580610116210615466569181423317984917640785037787136)
private def data138 : Tree :=
  .leaf [12352,8320,102468,102532,102660,102788,102916,103044,103172,102420,602138,356384,2509764097,431191553,2288848469,2968375637]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok138 : Closed box138.1 box138.2 := closed (t := data138) (by decide +kernel)

private def box139 : ℕ × ℕ := (15526174039823932009395632669295203637844387101239247008557836754031867013874647498752,16231909223437354666565250881306372294665604857118196552158341626725667272286346067968)
private def data139 : Tree :=
  .split 2
   (.split 3
    (.split 4
     (.leaf [12352,12416,5120,26628,49220,61636,55622,4420,14918,51652,80710,109124,17092,21830,109380,24134,147476,634906,5665682945,1448778373,146935445,2757330645,1558260181,1683653037,1901752757,903506521,173705801,560734803,2371518811,1312908635])
     (.split 5
      (.leaf [20544,11264,131140,36996,67780,16838,8516,25158,125380,125508,29380,131908,141332,378904,270362,1771566593,2985697925,820122149,3372779989,977365413,2052754009,1245801043,3395344651,213262811,697002331,350359903])
      (.leaf [1742912,358528,500736,7307268,1222724,7274628,4958532,1255942,6214020,2317126,6193668,1710660,594628,1183046,9769796,11042836,36270104,64954394,13842464,87531451969,87522717333,226499931861,115847236053,82818269613,55454626229,158738377051,40605804895])))
    (.split 4
     (.leaf [10304,14464,79876,75908,28998,53572,4678,59844,49990,109124,19074,19138,109380,120852,710682,202784,1167586817,3182654977,3294201557,1893804501,843147701,828010933,693797211,89817431,843147607])
     (.leaf [1751104,278656,283648,8583172,7798916,1335558,7799044,786950,8583556,2437894,1852294,3144196,6777412,3773058,385730,9921348,10078228,14985240,59279386,32239648,116527724033,60691387921,224619132629,255634999765,34330470837,9552163253,43759921503])))
   (.narrow [⟨16,4,true,43171840⟩]
    (.leaf [1947712,544896,344960,814080,8384516,6226052,2277638,346502,5998852,2157062,8155524,2329350,10484292,10484548,10483732,16732184,61671450,30631968,168002024961,11362799109,259718819541,220804096469,76341643701,76340618587]))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok139 : Closed box139.1 box139.2 := closed (t := data139) (by decide +kernel)

private def box140 : ℕ × ℕ := (15526174039823932009395632669295203637844387101239247008557836754031904098202829127680,16231909223437354666565250881306372294665604857118196552158341626725704356614527696896)
private def data140 : Tree :=
  .split 2
   (.split 3
    (.split 4
     (.leaf [10304,16512,5120,88068,69764,24838,39236,19014,57796,54086,100932,41666,13638,111428,120852,704538,198688,295171585,3786634753,3227092693,2095131093,977365429,492466613,903510363,85001691,911279451])
     (.leaf [1792064,352384,728064,8001540,6219908,600326,5144836,1780230,6926724,1676038,3121668,5780036,1737346,1536706,9976644,9975828,35598360,58681370,26013728,29219091969,251462678229,182687664597,64730786229,35265061211,64697887071]))
    (.split 4
     (.leaf [983104,1439872,267264,9390084,8632452,1376518,1274246,8632580,758278,9390532,2179846,2624390,10332740,2710146,2710210,10332996,10332180,60780570,32661536,104381019649,149144434177,44249716241,41755987477,242335975125,273886030293,30907918773,30907918679])
     (.leaf [18496,4224,5120,86020,67716,6406,16774,67844,18950,86404,19206,37766,86596,53890,10946,86852,96276,198680,561178,321568,630715905,696063505,551144981,1545776853,814593749,1963493845,562784733,433744349])))
   (.narrow [⟨16,4,true,43171840⟩]
    (.leaf [2572352,241792,953344,10014724,9670788,10613126,35076,346630,4780420,723718,5505604,3992194,3992258,5505860,10340372,26112024,60825626,17954848,347775970821,324341163733,45848646101,23728294325,90467686901,147855149531,23720524123]))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok140 : Closed box140.1 box140.2 := closed (t := data140) (by decide +kernel)

private def box141 : ℕ × ℕ := (15526174039823932009395632669295203637844387101239247008557836754031867013874656133120,16231909223437354666565250881306372294665604857118196552158182350748933044892587163648)
private def data141 : Tree :=
  .split 3
   (.split 4
    (.leaf [1714240,356480,240512,10911748,9123972,7874884,1786438,9660868,1252166,9660996,1252678,10976068,11683860,68730906,26906656,227324458497,107201394177,8344743553,8334257749,277907072725,235166714325,81817637293,122563494235,2319541595])
    (.split 5
     (.leaf [2216000,570368,10719236,10047620,1044870,8102148,672262,133508,8640964,9517636,10720068,10719252,8939544,63049754,35809312,202024416769,34246921733,265560782549,193493430741,24398358965,63779334491])
     (.split 6
      (.leaf [2375744,342912,609280,10051588,7399556,4030854,3309828,2652678,5960132,2036550,8526404,2613954,9397060,10508308,25751576,61808666,22114336,35460216321,132091645445,299516126933,109069158869,84092344765,17795781037,21419663835,130411452763])
      (.split 8
       (.leaf [2373696,230400,11442180,11096196,7489926,5998852,346630,6345092,2499076,5319236,7881476,11884564,69910554,25896992,217728505345,20221875841,54446689797,93500485253,211142323781,97527017109,143887783637,25916739285,24173967829,78786034165,25839382973,22504911285,116711782875,50355093851])
       (.narrow [⟨14,0,true,48758784⟩,⟨14,2,true,22855680⟩,⟨16,4,true,48758784⟩]
        (.leaf [22592,88068,77956,28934,10630,71940,82308,31494,111172,49794,117508,126996,778266,3314456065,832585217,355696133,3498753749,1826388437,137939445,293704157,405277117,626264501,2721376547,226236763,942152031]))))))
   (.split 4
    (.leaf [1704000,159872,8994820,133126,7991428,2519302,3053958,7878916,1137158,9015684,1458950,756614,10154564,1970818,2773698,8416004,1604420,10154004,5836824,59723802,33863712,150753244673,22308681217,75317546501,24781008405,223344064213,264828914133,37250357693,37283259739])
    (.leaf [1810496,183168,459776,9140228,9140356,3836294,9140484,9140612,3836806,9140740,9140996,9140244,24727576,53770266,37308448,62437979649,125712739861,133887948501,165637394133]))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok141 : Closed box141.1 box141.2 := closed (t := data141) (by decide +kernel)

private def box142 : ℕ × ℕ := (15526174039823932009395632669295203637844387101239247008557836754031904098202837762048,16231909223437354666565250881306372294665604857118196552158182350748970129220768792576)
private def data142 : Tree :=
  .split 3
   (.split 4
    (.leaf [1691712,8716292,3123206,6637700,262406,10684806,5204486,5204420,2358022,7561796,3046018,3046082,4436740,10209300,20717592,60057626,19544096,19756742145,350124781061,320853243605,33236224469,77247240637,86718974427,77273397595,93433431515])
    (.leaf [28736,9216,106500,104580,4358,145798,35204,49732,57986,33474,49924,106516,163864,622618,198688,551380485,4245696005,2891445973,616697557,1007129077,1897978331]))
   (.split 4
    (.leaf [18496,2176,88068,20486,88196,16646,67974,20998,96708,6918,17286,96836,31362,31426,76548,96276,94232,567322,362528,899151361,1695559173,551144981,1545776853,680376021,2231929301,688981467])
    (.leaf [2623552,721920,9697284,9050244,13570438,5038340,649734,5685636,35590,3789702,5685764,3359362,3359426,5686020,9697300,15910936,57049114,23207968,74706675205,245837606405,124165672469,159251607253,158523854549,67411845589,21306417629,131485194715]))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok142 : Closed box142.1 box142.2 := closed (t := data142) (by decide +kernel)

private def box143 : ℕ × ℕ := (15526174039823932009504030282008738085871345696140212473073574479180479087372737118208,16231909223437354666673648494019906742692563452019162016673920075897545118390668148736)
private def data143 : Tree :=
  .split 3
   (.split 4
    (.leaf [1065024,1484928,336768,11264,670848,9033732,9033924,2285958,7311684,7311748,557830,11670084,5253826,7312132,558662,11669524,68642842,25434144,379998926337,74914893317,344811210453,106919176661,68958644661,73909563829,73829625307,29000905175])
    (.narrow [⟨18,6,true,25903104⟩]
     (.split 5
      (.leaf [1800256,366720,205824,928896,9674820,9674948,9675076,9675140,9675268,4948674,9675524,9674772,18001944,56909850,36335648,97133262337,48928126677,153957021397,276237421013])
      (.split 8
       (.leaf [1562688,559232,123904,507008,10428420,10428612,5138692,4630852,9767300,10025476,2697924,2137350,10429188,10504212,3969048,61794330,36685856,68204713537,71361697345,101090924113,240666660485,2016153301,253822517717,3187022261,5254236597,21706602843])
       (.narrow [⟨16,2,true,22855680⟩,⟨16,4,true,48758784⟩,⟨18,6,true,22855680⟩]
        (.leaf [12352,6272,7168,3200,18436,61508,80004,10566,94596,109060,90948,163860,421914,299040,227448321,6603947521,1164566081,292806161,4258462341,337817301,812177109,609585653,484576685,1367087581,690833845,3087019611,362645847,2096230871]))))))
   (.split 4
    (.leaf [802880,1398912,103424,210048,9875460,9441412,434372,1411334,3309958,9875716,9875844,1379078,3244934,9876036,5794498,9876228,9875476,58093594,34351136,76195296769,139749193217,2101775877,106318278165,220659812053,292810729941])
    (.narrow [⟨18,6,true,25903104⟩]
     (.leaf [1699904,311424,148480,423040,9924612,9924740,9924868,9924996,1102598,1852294,9925124,4962948,9925380,9924628,8495128,58376218,37273632,127533577729,60691387921,35377082005,291874738581,55902205653,106712381141])))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok143 : Closed box143.1 box143.2 := closed (t := data143) (by decide +kernel)

private def box144 : ℕ × ℕ := (15526174039823932009504030282008738085871345696140212473073733755157213314766504656896,16231909223437354666673648494019906742692563452019162016674079351874279345784435687424)
private def data144 : Tree :=
  .narrow [⟨16,4,true,43171840⟩]
   (.split 3
    (.split 5
     (.leaf [1763392,370816,103296,281600,455808,9060356,8843396,4915590,5497092,217606,5714308,9683524,4209346,5714692,10156052,33361944,59744282,21463072,161082674693,193613096661,119261738709,48201501141,63714691509,66393371061,109594710491])
     (.split 6
      (.leaf [1929280,415872,33664,738304,10176516,9306244,2158982,7837956,870918,8706436,9646660,373444,9245508,10176532,18978840,59858970,32702496,56456556161,46796371521,8074464773,109468831365,15989747269,103097052757,84559441621,16789187029,189398550997,30774725045,30540468699,17613617499])
      (.leaf [16448,8320,2944,7168,5248,102404,102532,102660,102788,102916,103044,103172,102420,516122,385056,45792,2843547201,84946577,702552709,1352887957,2971079061,78116437])))
    (.leaf [1787968,376960,691200,9097220,9097348,2179334,5372294,8978692,8978820,2206470,5190534,8978948,8979204,9134100,16662552,53735450,33720352,5994089989,96788819477,168193102229,73300717141,116836544213,65910191829,104908491221,6609576405,5177257435]))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok144 : Closed box144.1 box144.2 := closed (t := data144) (by decide +kernel)

private def box145 : ℕ × ℕ := (15526174039823932009504030282008738085871345696140212473073574479180516171700918747136,16231909223437354666673648494019906742692563452019162016674079351874316430112617316352)
private def data145 : Tree :=
  .split 2
   (.split 3
    (.split 4
     (.leaf [10304,16512,5120,5248,106500,106628,10502,24966,57732,47556,109124,58050,107268,108564,634906,368672,93844993,2310239745,224570945,95647249,823143941,212037253,2287568597,3101764053,104950197,76984791])
     (.narrow [⟨18,6,true,25903104⟩]
      (.leaf [1790016,497792,594944,595072,9326660,9326724,9326852,9326980,9327108,7750276,9327364,9326612,23259160,54865946,35031072,24924124673,12773928513,136174595733,270265684373,51674347221])))
    (.leaf [12352,10368,3072,7296,102404,102532,102660,102788,102916,103044,103172,102420,600090,354336,832042497,1974695425,2221739669,2968375701]))
   (.narrow [⟨16,4,true,43171840⟩]
    (.leaf [2805824,276608,994304,9592836,1083460,10676356,203014,14180742,2011524,4852228,5681858,4852484,10676244,21370904,62801946,18223136,386430676485,130403233413,78266773077,219445997269,125694914037,190871931355]))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok145 : Closed box145.1 box145.2 := closed (t := data145) (by decide +kernel)

private def box146 : ℕ × ℕ := (15526174039823932009504030282008738085871345696140212473073574479180479087372745752576,16231909223437354666673648494019906742692563452019162016674079351874316430112625950720)
private def data146 : Tree :=
  .narrow [⟨14,2,true,25903104⟩]
   (.split 1
    (.split 3
     (.split 4
      (.split 5
       (.leaf [1736768,292992,463744,445568,9797636,9797764,9797892,9798084,9798212,2153154,814406,9798404,9797652,18073624,57628698,36796448,10428610049,91024614977,91012337301,59395368661,56984712917,275163679189])
       (.leaf [1521728,26752,95104,197760,10080260,10080388,825606,1941894,10080516,10080644,10080836,125572,361798,10081028,10080276,12787736,45498394,37857312,7105120,7105248,88207783425,37199803969,63637040709,100811787925,30535055061,295631882709]))
      (.narrow [⟨18,6,true,25903104⟩]
       (.split 5
        (.leaf [2496576,502656,529408,642176,9680900,8784004,1608070,7690500,895494,8585604,8862276,2609858,8585988,284294,9680916,23334936,56944666,35043360,46866982465,10289057285,89336172165,33233397333,179193384661,166444595669,9030429109,21239308765,35848069595])
        (.leaf [2103360,457728,345216,10743812,10737796,2748806,4208900,10738052,10742276,2914948,10744580,10743828,53610522,42954784,4942560,144310793729,10356258369,95923541569,58738093637,66806882949,182953037461,31350847061,62288996821,194231341525,283250109,2117396771,5207365899]))))
     (.leaf [1583168,73856,214144,10053636,10053764,973062,1907078,10053892,10054020,8956420,1098308,8956548,10054404,10053652,1003544,59133978,37756960,194843768321,62499753477,168655285909,286371811733,35970363093]))
    (.leaf [1544256,314496,9949188,9949316,723206,2089350,9949444,9767300,9132548,637508,9312900,9949956,9949204,4485144,57538586,37310496,170281924097,55718194693,184224542341,278520074629,20401106645,12768703061,469773813,5439401483]))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok146 : Closed box146.1 box146.2 := closed (t := data146) (by decide +kernel)

private def box147 : ℕ × ℕ := (15526174039823932009395632669320441923783022208375336036161218408399588123793108697088,16231909223437354666565250881331610580604239964254285579761564005116654154811039727616)
private def data147 : Tree :=
  .split 3
   (.split 4
    (.leaf [1071168,1624192,617472,423104,7426052,7426244,788742,7426372,7426436,789254,788996,7426628,4850306,12022596,12021780,70711322,25831456,454959527425,359709378261,97389717973,76513980917,45047944637,53575582039,97077258583])
    (.split 5
     (.split 6
      (.leaf [1744960,305280,396288,238784,8622084,7852164,5235012,428550,342598,6005124,2618182,8622596,2183810,10101572,10469396,33202200,61589530,22554656,47875356161,24049968769,24037690965,200795485909,51079132885,162823440853,85771059645,85784058203,48471529815])
      (.leaf [184846400,40960128,66020352,1005402180,1005402244,1005402372,1005402500,1005402628,23595716,1005402948,45289030,1005402132,1430896664,5852905498,3776159776,31541856,31541984,7697609520769,7563992280641,739430438545,7563992116869,8436940656213,5645334130389,26526540663253]))
     (.leaf [1765440,516224,599040,787648,9056260,254020,254084,9056452,9310468,9310596,9226756,9310852,9310980,9310228,21739544,54771738,34971680,56255065665,244965642565,56249986709,142147284565])))
   (.split 4
    (.leaf [8256,14464,98308,98436,16646,37254,98564,98692,17158,37766,45572,53828,57986,31492,68420,98324,577562,342048,1167586817,968062465,1225797141,2220459733,2900437461])
    (.leaf [1802304,321664,179200,9877508,9345156,635142,1493382,9345284,532998,9877892,1968902,3734406,9878020,9878340,10147860,4919320,59695130,37099552,147800454657,73442072081,48940199573,186111168853,91603611349,121275004629,93365766613,14387210717,11976468957]))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok147 : Closed box147.1 box147.2 := closed (t := data147) (by decide +kernel)

private def box148 : ℕ × ℕ := (15526174039823932009395632669320441923783022208375336036161377684376322351186876235776,16231909223437354666565250881331610580604239964254285579761723281093388382204807266304)
private def data148 : Tree :=
  .narrow [⟨16,4,true,43171840⟩]
   (.split 3
    (.split 5
     (.split 6
      (.leaf [1933376,526464,422784,525312,9971716,7958660,4186502,3782916,2015750,5798340,2040646,7838276,9972548,10293268,31246360,60549146,21776416,137191919109,257099822805,28530554581,125175368149,41147612605,35372302781,24101679605,136782186843])
      (.leaf [1863744,538752,168832,666624,10211332,8808580,4069766,6037764,1405446,7442820,8419908,660164,10023748,10211348,23656472,60069914,27951136,35048828481,25791204869,142624173701,50010377797,57593679445,121066663637,171748919765,4116349405,41885810109,6179951067,84579877211]))
     (.leaf [1777728,542848,195456,654336,517312,9181188,9181316,9181444,9181572,9181700,5950084,1616580,5950212,3232580,9181204,27004952,54011930,34486304,131745410629,266641805637,52949415637]))
    (.leaf [1726528,383104,332672,300032,9105412,9105540,2236678,5263750,9105668,9105796,2237190,5264262,9105924,9106180,9105428,16189464,53563418,34201632,172487618069,163495481685,116031237845,60944135893,121417271765]))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok148 : Closed box148.1 box148.2 := closed (t := data148) (by decide +kernel)

private def box149 : ℕ × ℕ := (15526174039823932009395632669320441923783022208375336036161218408399625208121290326016,16231909223437354666565250881331610580604239964254285579761723281093425466532988895232)
private def data149 : Tree :=
  .split 2
   (.split 3
    (.split 4
     (.leaf [8256,18560,5120,106500,106628,14598,35206,49540,43460,107076,64130,107332,106516,628762,372768,630715905,1773368833,1158688261,2421786325,3168872917])
     (.leaf [1898560,397440,713728,9185284,7295108,590086,1388934,1890822,8429956,9185796,9186116,10145812,31453208,59682842,34500640,27809805825,43772817029,1621323333,353833285,1762668181,210270359893,112340250325,126710822613,50961541597,42511002077]))
    (.leaf [12352,8320,3264,102404,102532,102660,102788,51716,51780,103044,103172,102420,602138,356384,2107110913,833844865,2288848469,2968375637]))
   (.narrow [⟨16,4,true,43171840⟩]
    (.leaf [28736,4224,11264,10244,96324,106628,10502,160134,16772,47620,62082,47876,106516,172056,626714,180256,4581240325,688926341,1151561301,2348822229,1275080181,1960479195]))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok149 : Closed box149.1 box149.2 := closed (t := data149) (by decide +kernel)

private def box150 : ℕ × ℕ := (15526174039823932009395632669320441923783022208375336036161218408399588123793117331456,16231909223437354666565250881331610580604239964254285579761723281093425466532997529600)
private def data150 : Tree :=
  .narrow [⟨14,2,true,25903104⟩,⟨19,5,true,25903104⟩]
   (.split 1
    (.split 3
     (.split 4
      (.split 6
       (.leaf [18496,2176,9408,100356,100548,100676,100804,100932,51842,101124,100372,92184,589850,376864,1838675457,274200277,1821226709,2835909077])
       (.leaf [1589312,280704,220032,636096,10301444,10301572,10301700,10301892,10301956,10302212,1015302,10301460,8540184,60596250,38690848,37473482241,87195907713,71428806289,158592519749,8994860757,58326890197,270264732117]))
      (.split 6
       (.leaf [2512960,56192,998400,666816,9605124,8777860,1483142,7768324,827910,8595844,8595972,2511490,474502,9036612,9605140,24188952,56498202,35082272,40558749313,48601091653,33099179669,40548027989,182213283541,168994732501,27144888797,18668200411,14447335771])
       (.leaf [22592,7168,5312,114692,112772,31110,57604,106884,98820,37508,115460,114708,524314,303136,76384,1905784321,897390225,1893322309,1158688405,750168533,1561792981,226995637,100016605,167776841,570430041,289411667,775219491,627179851])))
     (.leaf [1660992,190592,591040,9850884,9851012,172294,338310,7840004,2011460,6822276,3031492,9851396,8962692,9851652,9850900,9179160,57952282,37001248,157531239937,11094363781,172279164501,278520074581,29192877781]))
    (.leaf [2084928,103616,10911748,10911876,5314950,8415492,8132996,283076,2120196,6296132,4489860,8416004,10911764,64184346,31602720,243027932673,57194589829,194961960517,116988587541,181078004053,83684765397,44895841781,81824635355]))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok150 : Closed box150.1 box150.2 := closed (t := data150) (by decide +kernel)

private def box151 : ℕ × ℕ := (15526174039823932009504030282033976371809980803276301500676956133548200197291198316544,16231909223437354666673648494045145028631198559155251044277461006242037540031087149056)
private def data151 : Tree :=
  .leaf [1136704,1214592,543744,87168,87232,10768388,10768516,123142,1880454,5228804,10768772,10768900,3228292,10769156,10768404,63348762,37457952,77873018369,99812281985,99812281937,161343983173,161343983253,247177531861]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok151 : Closed box151.1 box151.2 := closed (t := data151) (by decide +kernel)

private def box152 : ℕ × ℕ := (15526174039823932009395632669295203637844387101240615178780060681111984799657396994048,16231909223437354666565250881306372294665604857119564722380565553805822142397277192192)
private def data152 : Tree :=
  .split 1
   (.split 2
    (.split 3
     (.split 4
      (.leaf [10304,12416,96260,92292,12550,16774,92420,6662,96644,13062,17286,105028,29314,29378,105284,104468,608282,335904,1637348865,1303606785,551144981,2421786325,2833328597,239167925,239167831])
      (.leaf [18496,2176,102404,34948,2438,102660,102788,23302,48006,68100,35396,37506,21186,103236,102420,606234,385056,1704457729,1497796113,81382933,1344450261,747484885,3104344533]))
     (.leaf [899136,1437824,9613316,8212612,7702790,8212740,1401350,9374084,7703302,7465476,1911364,240646,2896578,9614148,10127380,59576346,33435680,139547866625,252414726421,121878984405,242146118101,40022796765,22848104925]))
    (.narrow [⟨16,4,true,43171840⟩]
     (.leaf [18496,8320,4992,5120,94212,94340,16646,47494,94468,94596,17158,48006,94788,27266,27330,95044,94228,559130,358432,1773368833,1557777941,1208481493,680376021,2970126805])))
   (.split 2
    (.leaf [741440,1482880,35840,8722436,4755588,5067014,1268102,4755716,3967494,8722820,5067526,1268614,2007556,6715972,6716034,8723204,10739732,63172634,30341152,262491305473,166045618453,282604713685,93365766613,106997443037,89151662557])
    (.narrow [⟨16,4,true,43171840⟩]
     (.leaf [22592,2176,3072,86020,86148,129286,27014,86276,86404,129798,27526,33284,55876,27266,86788,86036,507930,323616,4246147349,536882901,479049429,1081749973,1695058389])))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok152 : Closed box152.1 box152.2 := closed (t := data152) (by decide +kernel)

private def box153 : ℕ × ℕ := (15526174039823932009395632669295203637844387101240615178780060681111984799657405628416,16231909223437354666565250881306372294665604857119564722380565553805822142397285826560)
private def data153 : Tree :=
  .narrow [⟨14,2,true,25903104⟩]
   (.split 1
    (.split 3
     (.split 4
      (.leaf [18496,2176,102404,102532,22790,47494,35076,102788,2950,102980,21122,37570,68356,35652,102420,606234,385056,1704457729,1497796101,81382933,1344450261,747484885,3104344533])
      (.leaf [18496,96260,96388,47494,96516,96644,48006,96772,19074,19138,97028,96276,36888,567322,393248,1570240001,1557777941,941797077,1153568469,2234520021]))
     (.leaf [1636416,516224,148352,9443332,9443460,7104774,4454790,9443588,9443716,5528326,1358726,9443844,7555844,9443348,6694936,55543834,35465248,4651912773,96859492037,218793185557,146718265749,46047391317,99254021845,113365160405]))
    (.leaf [16448,4224,98308,98436,61702,29062,98564,98692,49926,49668,49732,99076,98324,20504,577562,368672,899151361,957361669,1628901653,3105296725,671100629,480472789]))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok153 : Closed box153.1 box153.2 := closed (t := data153) (by decide +kernel)

private def box154 : ℕ × ℕ := (15526174039823932009504030282008738085871345696141580643295798406260596873155486613504,16231909223437354666673648494019906742692563452020530186896303278954434215895375446016)
private def data154 : Tree :=
  .leaf [12352,8320,5248,102404,102532,102660,102788,102916,103044,103172,102420,602138,356384,1704457729,1236497985,2288848533,2968375701]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok154 : Closed box154.1 box154.2 := closed (t := data154) (by decide +kernel)

private def box155 : ℕ × ℕ := (15526174039823932009395632669320441923783022208376704206383442335479705909575858192384,16231909223437354666673648494045145028631198559156619214499684933322155325813836644352)
private def data155 : Tree :=
  .narrow [⟨0,6,true,32505856⟩]
   (.leaf [12352,8320,5312,102404,102532,102660,102788,102916,103044,103172,102420,602138,356384,1704457729,1236498049,2288848469,2968375637])
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok155 : Closed box155.1 box155.2 := closed (t := data155) (by decide +kernel)

private def box156 : ℕ × ℕ := (15526174039823932009395632669295203637844387101239247008557518202078324390430766432256,16231909223437354666565250881306372294665604857118196552158023074772161733170646630400)
private def data156 : Tree :=
  .split 1
   (.split 2
    (.leaf [16448,7360,94276,6470,100676,100804,64068,25284,40262,17862,94980,7750,3782,137236,526360,319514,1301804545,163835561,1351464661,1091078613,1975775909,710990477,1285300717,2102587821,2785657425,577055305,1897978195,1219895643])
    (.split 3
     (.leaf [16448,9088,3200,7360,94212,30916,82244,82372,29638,82500,35524,50630,94980,46790,124948,567320,268314,1516296841,2831290069,221254101,1222771365,2700577197,772391497,2187668049,1703635283,1421222235])
     (.split 4
      (.leaf [14400,9088,7360,92164,67908,21062,92612,86596,33476,7494,19910,92932,133140,665624,276506,1150138069,889752021,2854355621,1016865269,211558893,1968370093,2852766289,369738313,283247171,908198179,2153419099])
      (.leaf [1560640,222080,1096896,9240580,6324420,6521156,2654790,9177540,5665284,3240578,9349892,10205204,39491608,58497050,23121952,24857015809,325557817045,2116158117,6817897101,115034825197,8898554449,83898883,117184012635,3561711967]))))
   (.split 2
    (.leaf [1529920,671872,840896,10278916,10279108,10279236,10279364,6697540,5143170,3583302,10799876,11282452,25745432,66367514,101897991681,267505219285,247447718357,13224688117,10076561901,22839226797,303950859563,32902273371,16990478679])
    (.split 3
     (.leaf [1765440,304000,1266880,10543108,7162052,4911428,2736710,8290756,4848196,3443330,1889606,10543876,11071508,45389848,65120282,362803236565,112814242285,15249934765,143648751907,201882392923])
     (.split 4
      (.leaf [1540160,362624,271232,1092800,9035780,7260356,7121220,1776198,8899012,6548036,5560962,2350406,9167620,9738260,34285592,57288730,24594464,245090838229,179265112533,76984099309,80813394267,5068946779])
      (.split 5
       (.leaf [1851456,385920,7626756,4446404,4446532,3181126,7627204,10168900,928450,10322692,11145236,26945560,65554458,25167904,156591715841,298309908181,42761064149,54510973397,83286342077,47864842669,47867550043,88387316063])
       (.leaf [167798848,41737088,41401536,823504900,672905348,640768260,32137540,150600198,32137604,791368132,823505412,150600322,985856772,985856020,3471226904,5799155738,3361247264,6861371209217,9609392860885,22695156780757,4934890215901,5319925918047])))))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok156 : Closed box156.1 box156.2 := closed (t := data156) (by decide +kernel)

private def box157 : ℕ × ℕ := (15526174039823932009395632669295203637844387101239247008557518202078324390430775066624,16231909223437354666565250881306372294665604857118196552158023074772161733170655264768)
private def data157 : Tree :=
  .narrow [⟨14,2,true,8634368⟩,⟨19,5,true,8634368⟩]
   (.leaf [18496,2944,15552,102404,69828,35140,33350,68036,37444,43650,30022,29444,74564,112660,460824,661530,3703705301,607689213,819501549,1316017195,238845035,1965087067])
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok157 : Closed box157.1 box157.2 := closed (t := data157) (by decide +kernel)

private def box158 : ℕ × ℕ := (15526174039823932009504030282008738085871345696140212473073255927226936463928856051712,16231909223437354666673648494019906742692563452019162016673760799920736722340554620928)
private def data158 : Tree :=
  .split 2
   (.split 3
    (.leaf [682048,683136,683200])
    (.split 4
     (.leaf [18496,10368,9344,11456,102468,100548,2374,104772,104900,98884,66242,7494,101124,5638,104468,610330,337952,2981328385,2354677461,3034655189,144450029,105978195,106600779])
     (.narrow [⟨18,6,true,25903104⟩]
      (.leaf [1757248,503936,771200,967872,9310276,9310404,9310532,9310660,9310724,4684482,9310980,9310228,27103256,54765594,34967584,3919050241,197040912085,261473470933]))))
   (.split 3
    (.split 4
     (.leaf [1505344,415872,412544,263296,816320,9351172,7389380,4155716,6164932,5743172,778948,423238,9351940,11831316,54548504,63264794,342935582421,19277580757,30817780389,6003784333,128731023789,59547775413,8422802009,73297690979,28468970067,233091793243])
     (.narrow [⟨18,6,true,25903104⟩]
      (.leaf [1843264,387968,580736,775360,9097284,9097412,9097540,9097668,9097732,9097988,9097236,37785624,53516314,37132320,66247456469,231873842901])))
    (.split 4
     (.split 5
      (.leaf [18496,6272,11136,9344,47108,43076,86212,2374,88388,4678,94660,94788,47810,88836,7750,94228,286744,550938,321568,2089662165,2500364757,284658093,162601307])
      (.leaf [1568832,88192,527232,220288,437440,10303492,4786372,9920836,10303940,10304068,365250,10304260,10303508,35350552,28155930,38701088,16720352,150468177,4047933009,335561656789,6474527445,113852416677,71174888077,7650422493]))
     (.narrow [⟨18,6,true,25903104⟩]
      (.split 5
       (.leaf [2623552,1033088,867456,4136964,4933700,8091844,8708420,979526,9687492,9687620,2224834,8188676,9687060,27400216,56983578,33030176,48205565569,48202165845,83559802581,121412652757,156515125717,52294027693,32115882331])
       (.leaf [2383936,652160,1016960,9644036,7561348,49348,7610692,8548740,1259972,9714180,41604,9644804,8439430,9807892,17127448,46327834,38854688,5857760,213159153281,63354351265,63372168837,166308482773,81753209301,63351289565,8750154205,4125730083])))))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok158 : Closed box158.1 box158.2 := closed (t := data158) (by decide +kernel)

private def box159 : ℕ × ℕ := (15526174039823932009504030282008738085871345696140212473073255927226973548257037680640,16231909223437354666673648494019906742692563452019162016673760799920773806668736249856)
private def data159 : Tree :=
  .split 2
   (.split 3
    (.split 4
     (.leaf [16448,10368,9344,9408,4100,94276,100548,6470,98628,104900,105028,64194,92932,13830,104468,618522,321568,3115546113,2421786325,2900437461,217549229,223539621,240195931])
     (.narrow [⟨18,6,true,25903104⟩]
      (.leaf [1462336,383104,324736,896192,9977860,8923332,8520004,9124292,6306308,5235394,3272006,9575172,10096660,30939160,59394074,19720224,19488306689,237239121621,226711079381,38457620973,34577119523,68752384331,51699738971])))
    (.split 4
     (.leaf [16448,10368,5248,7360,104452,104644,104772,104900,105028,62146,105220,104468,610330,360480,697824769,2310239745,2287568597,3101764053])
     (.narrow [⟨18,6,true,25903104⟩]
      (.leaf [1718336,145536,849024,101568,9926660,6465732,1548678,303558,6465860,684614,9927044,9927172,5370562,9927428,1598982,4988550,9926676,19587096,40235034,37287968,5614176,22709532161,102697963137,108994082517,278854666709,96303492829,17191840221,101216956931]))))
   (.split 3
    (.split 4
     (.leaf [1859648,217216,600960,404608,601280,9216004,9216132,9216324,9216452,9216580,4893378,9216772,9216020,28784664,54210586,34613280,41546151637,159929710293,111146891733,149804321237])
     (.narrow [⟨18,6,true,25903104⟩]
      (.leaf [1896512,195456,1059968,9717764,6852804,1718662,6852932,8188292,1528260,9718276,9659140,7618182,9717780,26900504,40308762,39032864,5208672,193294929537,24972013269,199594479317,93887573725,93902090755,5049219363])))
    (.split 4
     (.leaf [1658944,438400,547712,212096,410816,9310212,9310340,1026310,1724806,9246980,63812,9310660,9310788,4932290,9310980,9310228,22972440,54767642,34969632,56530638341,75298418389,116040513237,275365005781])
     (.narrow [⟨18,6,true,25903104⟩]
      (.leaf [2351168,662400,1150080,9467908,8503428,1315206,5296388,3205444,9468292,9468420,2327234,9468676,8183430,9467924,13686808,50016282,38647840,1755744,225037422209,24109919877,243282349781,111548223957,31675395805,31692173827]))))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok159 : Closed box159.1 box159.2 := closed (t := data159) (by decide +kernel)

private def box160 : ℕ × ℕ := (15526174039823932009504030282008738085871345696140212473073255927226936463928864686080,16231909223437354666673648494019906742692563452019162016673760799920773806668744884224)
private def data160 : Tree :=
  .narrow [⟨14,2,true,8634368⟩,⟨19,5,true,8634368⟩]
   (.split 1
    (.split 3
     (.leaf [682048,682880,683136])
     (.split 4
      (.leaf [18496,7040,7296,7360,102404,49348,43462,92484,2630,102852,94788,51906,11590,103172,44742,104468,311320,292890,348192,1821226709,2903017941,1448778381,341309149,1755322883,375036235])
      (.narrow [⟨18,6,true,25903104⟩]
       (.leaf [28736,9088,13440,129028,18628,18756,129476,129540,64194,129796,62982,79494,42694,129044,14360,477210,100384,3913715329,2697072341,275951325,3371377117,1360161313,947927555,3530783779]))))
    (.split 3
     (.leaf [1853504,222080,334976,1266880,10618884,9101508,3397956,1518150,4913604,4913732,2063042,10189572,10733588,44009496,63139866,18456608,351730274005,53488726525,14097803739,172838232411])
     (.split 4
      (.leaf [16448,2176,7040,3200,7360,96260,59524,59716,37446,96708,96836,51906,97028,96276,299032,495642,364576,2156771029,1493731797,213297629,1021389277,359518753,211819011])
      (.narrow [⟨18,6,true,25903104⟩]
       (.leaf [32832,4992,17536,112644,35270,2372,113092,90628,72322,115460,69126,173702,122900,423962,84000,107104,4517695105,155710993,174119621,2227310293,881702621,2227884509,218663389,441018845,81304045,236493277,1619016195,3126991107,158085471])))))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok160 : Closed box160.1 box160.2 := closed (t := data160) (by decide +kernel)

private def box161 : ℕ × ℕ := (15526174039823932009395632669295203637850263347599059827755312863843167233687592271872,16231909223437354666565250881306372294671481103478009371355817736537004576427472470016)
private def data161 : Tree :=
  .split 1
   (.split 2
    (.split 3
     (.leaf [682048,683136,683200])
     (.split 4
      (.leaf [1800256,924800,535744,8214596,4937924,6963524,10371460,10371588,1333890,6882052,11900948,41367576,70006810,64988116481,389982326485,228192350637,111776565537,43692116443,118194936155])
      (.narrow [⟨18,6,true,8634368⟩]
       (.leaf [18496,3072,13440,5312,88132,69828,78148,100740,96772,33474,60164,106516,383000,622618,182304,3505809109,144450029,1095954861,771510561,948480475]))))
    (.narrow [⟨16,4,true,60440576⟩]
     (.leaf [2181184,359296,175104,570496,570560,454660,8638532,9093316,9093444,455044,8638916,9093636,9093892,9093140,33740824,53487642,40638496,11032589825,297977865941])))
   (.split 2
    (.split 3
     (.split 4
      (.leaf [1800256,535680,924864,10371140,6963396,4938052,8214980,6881796,1333954,10371844,11900948,41367576,70006810,64988116481,389982326485,43692112365,118194932141,111776569603,228192354651])
      (.narrow [⟨18,6,true,8634368⟩]
       (.leaf [2136128,484352,871552,679104,9109572,9109700,9109828,9109956,9110020,9110276,9109524,33450008,53587994,40714272,68532659925,229998225109])))
     (.split 4
      (.leaf [1845312,248960,249024,10516484,3137732,3137860,1325766,10516868,10516996,3611266,3611330,10517252,12386324,16556056,68714522,12808224,226519152129,339382243029,175170068957,63994935773,17328077345,63994931677,17328081411,246733306915])
      (.narrow [⟨18,6,true,8634368⟩]
       (.leaf [1853504,468096,240832,10006596,8499396,8499524,1354438,10006916,9804292,426690,9804548,10076180,16029720,59269146,41672736,188803970561,285832799957,34100569821,10280373981,6654009837,17552962595,6657976795,604150239]))))
    (.narrow [⟨16,4,true,60440576⟩]
     (.leaf [1753152,138112,293888,248960,249024,7383044,2144324,9525380,9525508,7383428,2144708,9525764,9526020,9525268,24191000,56037402,42575904,101830882817,61751162581,250466428629])))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok161 : Closed box161.1 box161.2 := closed (t := data161) (by decide +kernel)

private def box162 : ℕ × ℕ := (15526174039823932009395632669295203637850263347599059827755312863843167233687600906240,16231909223437354666565250881306372294671481103478009371355817736537004576427481104384)
private def data162 : Tree :=
  .narrow [⟨14,2,true,8634368⟩,⟨19,5,true,8634368⟩]
   (.split 1
    (.split 3
     (.leaf [682048,683136,683200])
     (.split 4
      (.leaf [2136128,484224,679040,871616,9109508,9109700,9109828,9109956,9110020,9110276,9109524,33450008,53587994,40714272,68532659925,229998225109])
      (.narrow [⟨18,6,true,8634368⟩]
       (.leaf [22592,4992,3072,7296,7360,98372,78020,78148,98756,98820,99076,98324,319512,454682,446496,2569715413,685598429,609983009,609987075,302421027]))))
    (.split 3
     (.split 4
      (.leaf [18496,2944,5248,13504,100420,78020,69956,88516,59908,33410,97028,106516,383000,622618,182304,3505809109,948476397,771514627,144454107,1095958875])
      (.narrow [⟨18,6,true,8634368⟩]
       (.leaf [22592,2944,5120,7296,7360,98372,78020,78148,98756,98820,99076,98324,319512,454682,446496,2569715413,685598429,609983009,609987075,302421027])))
     (.split 4
      (.leaf [1853504,240768,468160,10006532,8499396,8499524,1354438,10006980,9804292,426626,9804548,10076180,16029720,59269146,41672736,188803970561,285832799957,34100569821,10280373981,604146173,6657972717,17552962595,6654013915])
      (.narrow [⟨18,6,true,8634368⟩]
       (.leaf [20544,7040,7168,3200,3264,96260,32964,33092,64198,96644,96772,97028,96276,348184,565274,366624,1093320405,749205213,1358325469,906400803])))))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok162 : Closed box162.1 box162.2 := closed (t := data162) (by decide +kernel)

private def box163 : ℕ × ℕ := (15526174039823932009395632669295203637844387101240615178779742129158442176213515927552,16231909223437354666565250881306372294665604857119564722380087725875508207231446958080)
private def data163 : Tree :=
  .split 3
   (.leaf [1497152,831616,1232064,4659204,4919364,7092420,9578820,9578948,3574340,7056002,6006086,9579268,11147284,32440344,65570842,74250941953,296630445781,166916999637,132891773421,81489090899,181007420715,51417325915])
   (.split 4
    (.leaf [12352,12416,11456,73796,73924,26950,100676,100804,62020,96898,40262,84740,17990,112660,663578,215072,3853743617,3025766101,1960913365,339786229,1297281517,417468763,283251031,274370903])
    (.leaf [1755200,112768,529600,9291780,1775812,8018244,1274438,6244740,3049924,9292292,6244994,6245124,3050308,10289172,21647384,60526618,34902048,131895653889,159322207957,86244177621,221812132309,34399640029,40098185693]))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok163 : Closed box163.1 box163.2 := closed (t := data163) (by decide +kernel)

private def box164 : ℕ × ℕ := (15526174039823932009395632669295203637844387101240615178779901405135176403607283466240,16231909223437354666565250881306372294665604857119564722380247001852242434625214496768)
private def data164 : Tree :=
  .split 3
   (.split 4
    (.leaf [1628224,344192,447360,1055936,9474052,7444676,5798212,2030150,7827908,7111236,4612738,718150,9474820,9687060,36814872,56977434,26705952,263143122645,131953281493,55469764077,18068507117,77449564507])
    (.split 5
     (.leaf [1914944,371584,7573508,4378820,5462340,3193414,8655236,10388036,868994,31426,4127492,5122884,11266068,27813912,66267162,21129248,157195695617,345755875029,52900360661,56778340797,113973064109,78529306971,54899992927])
     (.split 6
      (.leaf [1736768,142208,959680,8560644,5892292,7119172,2669126,9787780,5536260,4307586,8561476,10199060,37797912,59992090,22595616,46600287745,88525858517,245698268885,2315754989,138864462317,99124734299])
      (.split 8
       (.leaf [2068544,539840,8857604,6971524,7756100,8921476,8858116,4735618,10810116,11051028,14729240,65009690,28454944,210212312577,63894017749,236571463381,26388560341,113164980693,9897909741,43919933917,23636423149,61823315235,7532654935,56373920095])
       (.narrow [⟨14,0,true,57393152⟩,⟨14,2,true,14221312⟩,⟨19,5,true,14221312⟩]
        (.leaf [16448,3264,96260,39172,35140,96644,96772,47810,111364,157716,200728,514074,2576258561,2711633409,2627546837,350454229,1904519669,2415931053,234756573,431727069,1911542353,235110877,550454851,437208579,3186202915,881410519,685904223]))))))
   (.split 4
    (.leaf [1804352,387200,568192,554176,8230916,7121028,139526,7260484,1112582,8370628,8231492,4831874,140614,9534212,9558036,33722392,56221722,30916640,13448508929,183749834453,48663213781,195639675349,42049015277,1498608109,42717020503])
    (.split 5
     (.leaf [1931328,707456,6936580,3963012,991494,4954372,2972166,7926148,9435716,4524674,7926532,10418196,31449112,61288474,28309536,86328735233,122548301525,185904271061,72694833621,11428434389,45730758077,35974592957,32508893613,47278834141,50212245855])
     (.split 6
      (.leaf [2003008,355200,443584,8325124,7278724,8667396,1044998,9712004,8325636,4125314,9550596,10262548,20060184,60362778,33978400,112836736513,20627416705,20616695381,52887549653,196104818389,69405178325,89543152085,19500436973,44045627885,40166883671])
      (.leaf [2207808,236416,451776,10872836,10873092,10873220,10873348,2779778,185606,10873604,513542,10872852,63957018,44378144,198199211521,12570850945,69941710417,226443596241,57403053701,14587598405,14570139285,13424045781,140603780821,66852399573]))))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok164 : Closed box164.1 box164.2 := closed (t := data164) (by decide +kernel)

private def box165 : ℕ × ℕ := (15526174039823932009395632669295203637844387101240615178779742129158479260541697556480,16231909223437354666565250881306372294665604857119564722380247001852279518953396125696)
private def data165 : Tree :=
  .split 2
   (.split 3
    (.split 4
     (.leaf [14400,10368,9408,94212,94404,10566,106820,106948,82500,70274,25926,103172,5702,108564,634906,274464,764933633,2511566337,2556004053,2900437461,418875885,505548075,81430875,274370903])
     (.leaf [1785920,12416,406720,9672708,7651460,7651652,2021958,516806,7651716,2021828,5986820,3686980,5274242,10097412,10096660,13395992,59387930,36331552,175851959809,117043623637,110067824341,210336516565,53364838877,12924803549,13829368159]))
    (.split 4
     (.leaf [10304,14464,7360,69636,69828,8454,2438,76100,76228,2564,66116,111234,9542,51972,17220,9798,120852,706586,239648,429389313,4591941121,92083717,3965290197,1582370285,156430829,1980350933])
     (.leaf [1669184,82048,371904,8726532,4108420,4108612,1872454,2318982,461510,8726916,8727044,5505666,1143490,8727300,10164244,24924184,59791386,32776224,124043916801,164157568725,188324809173,91134359261,49566243293,57814925789])))
   (.split 3
    (.split 4
     (.leaf [1830976,280704,396160,545984,8544260,7354500,131334,221574,7354692,1188358,8544708,8544836,4881026,9769732,9768980,27840536,57468954,32090144,63914374657,7272732165,165294896853,73829037781,196109437397,44866288093,40233992535])
     (.leaf [1771584,177024,183488,9093124,7889028,1909126,7889156,1202694,9093508,4270596,4823620,2144898,9093892,10033172,20523032,59021338,37111840,147263583745,62570436101,97783379669,231068536533,32453482973,37883593181]))
    (.split 4
     (.leaf [1683520,340096,482176,113856,8212484,5793924,1825030,3064198,5794052,2419206,8212868,8213060,2646658,4106946,8213252,9773076,24905752,57487386,30844960,35728651777,100419835397,129656598229,126643713749,154904594901,54330563037,76062546397])
     (.leaf [1781824,334720,7413764,3944580,1026310,3559814,3944708,3467782,7414148,1835910,7414276,1581698,5288642,7414532,10127380,25509912,59568154,30257184,77470365185,56530638341,60143816213,96236383957,221673295573,17795819989,18676191701,93522549213,109086097885])))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok165 : Closed box165.1 box165.2 := closed (t := data165) (by decide +kernel)

private def box166 : ℕ × ℕ := (15526174039823932009395632669295203637844387101240615178779742129158442176213524561920,16231909223437354666565250881306372294665604857119564722380247001852279518953404760064)
private def data166 : Tree :=
  .narrow [⟨14,2,true,8634368⟩,⟨19,5,true,8634368⟩]
   (.split 1
    (.split 3
     (.leaf [1941568,476032,795840,8054788,4856004,3920196,3199558,7121348,5679684,4022914,1443142,8999684,11350036,49258520,66764826,371928331989,84627986941,47264078317,81025079725,107750675499,158858617179,30949122391])
     (.split 4
      (.leaf [1572928,143488,320384,1094848,8525828,5292228,3029316,3234374,6263236,6263300,4131458,9745156,10057748,44779544,59162650,23519264,44836237013,273008146133,30818902485,116236261885,57585340763,56535280987])
      (.leaf [2504768,465792,773312,8464388,829570,319750,3711686,9173444,8344068,8231554,320838,8786692,11896852,33853464,67248154,8243232,120621364737,12429649425,253013135061,93823956701,87860115933,89254955517,12418849517,14788631021,102711728605,219687854369,14101264899,16255160671])))
    (.split 3
     (.split 4
      (.leaf [14400,2176,2944,13504,88068,55492,22852,33350,57796,49732,37506,9542,101124,104468,475160,610330,182304,3431839445,1211668989,309384299,1020954971,505544027])
      (.leaf [2334784,767168,9822212,2777220,65798,110982,3375428,701062,598726,10232260,9654788,7770754,9822980,12343316,16220184,69683226,13043744,245175416321,13708209681,3648853509,345623367381,13730110157,129736047069,69256514045,5925018093,94994209245,224721019169,16315857411]))
     (.split 4
      (.leaf [22592,9088,7360,71684,6406,12678,41542,21190,72132,72260,78466,72452,18574,98324,415768,577562,268320,427628037,1955444437,1076014813,683059677,872581629,1237883357])
      (.leaf [2312256,379776,224448,9373700,882950,1485190,4029062,9609668,9609732,438914,7955138,9374468,12421140,16527384,73062426,10379296,241752864257,48678901253,275024842453,18725646045,84230911709,101749008861,7717531133,84359551485,110227921373,231633232161]))))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok166 : Closed box166.1 box166.2 := closed (t := data166) (by decide +kernel)

private def box167 : ℕ × ℕ := (15526174039823932009504030282008738085871345696141580643295479854307054249711605547008,16231909223437354666673648494019906742692563452020530186895825451024120280729536577536)
private def data167 : Tree :=
  .split 3
   (.split 4
    (.leaf [16448,10368,5248,9408,104452,104644,104772,104900,70148,35396,62146,105220,104468,608282,360480,429389313,2578675201,2287568597,3101764053])
    (.narrow [⟨18,6,true,25903104⟩]
     (.leaf [1736768,235648,390272,527552,9895940,8304836,8304964,109126,2488708,7821764,10310148,4967106,10310404,409094,292486,10309652,18864152,48848922,38723616,95791085057,26193858177,129126741717,305765321173,65701850845,56123984417,16677192277,24108872195])))
   (.split 4
    (.leaf [12352,10368,5312,94212,110916,98692,12740,78340,33348,66242,111364,110612,651290,385056,1301804545,1974695425,2488895189,3303090645])
    (.narrow [⟨18,6,true,25903104⟩]
     (.leaf [1857600,26752,140480,9428996,7283012,9857412,9857540,10058500,110086,241286,1876110,11360276,16674840,62789658,36974624,209473500673,19818516097,11091251601,4835421861,202083078549,174827878101,9345468885,83953200861,51847944669,17670605345,16744301141,52379107805,6979333471])))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok167 : Closed box167.1 box167.2 := closed (t := data167) (by decide +kernel)

private def box168 : ℕ × ℕ := (15526174039823932009504030282008738085871345696141580643295639130283788477105373085696,16231909223437354666673648494019906742692563452020530186895984727000854508123304116224)
private def data168 : Tree :=
  .split 3
   (.split 4
    (.split 5
     (.leaf [1798208,215168,672640,238720,9361412,5912708,2052356,6121796,1225286,9398724,10295876,3244738,429382,9362180,10295316,30214168,47476762,35156000,72905221697,3170367057,90600990421,70607812309,242347444693,21711946405,54397672077,29397924285,1230172589,40159304157,72880238099])
     (.leaf [166971456,63068288,43666304,19195008,70780096,1027432452,1027432580,1027432772,1027432900,1027432964,124237062,1027433220,1027432468,800225304,6043723802,3858903072,3140788680193,15956700894785,15956690194069,1820194240213,4659243497173,27187428755925]))
    (.narrow [⟨18,6,true,25903104⟩]
     (.split 5
      (.leaf [2564160,830336,765056,9738244,9738372,1536260,8200516,8200580,1536452,9738820,2593474,9739012,4101766,9738260,8275992,57282586,39745568,78275671553,107194257025,27204085313,27193364113,27200491141,6313998037,225699827413,172081740245])
      (.leaf [18496,4992,5248,116740,104708,6468,117124,115204,19076,117508,7686,36486,116756,38936,405530,387104,139616,1436022273,424054401,964499009,2836861393,1759104661,280406485,209334749,88082977,1564481091,703174947]))))
   (.split 4
    (.leaf [1935424,452736,797568,9185284,8208644,1174022,9382340,9382468,4690564,9382660,10137620,26945560,59633690,35233824,70960805377,114901085845,234094006677,90060107477,25242220245,26413275613,36938078685])
    (.narrow [⟨18,6,true,25903104⟩]
     (.leaf [18496,2944,108548,108804,108932,96772,84612,109316,108564,81944,536602,438304,10592,2174219777,1218670225,3239514517,403175125,442555085,437615121,229297667])))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok168 : Closed box168.1 box168.2 := closed (t := data168) (by decide +kernel)

private def box169 : ℕ × ℕ := (15526174039823932009504030282008738085871345696141580643295479854307091334039787175936,16231909223437354666673648494019906742692563452020530186895984727000891592451485745152)
private def data169 : Tree :=
  .split 2
   (.split 3
    (.split 4
     (.leaf [12352,10368,5312,102404,57476,45252,10502,16774,102724,76164,27076,102980,60098,103172,102420,604186,356384,1368913409,1169389057,561845765,2287568597,3034655189])
     (.narrow [⟨18,6,true,25903104⟩]
      (.leaf [1538112,57472,404608,9355268,5030020,278790,653702,5030212,1200710,9355652,9355780,1227458,9356036,1431046,2911878,10115092,24819736,39786522,35133472,10158560,10158688,42640864769,73975369345,21425565317,62295314837,204967807445,56639893213,53223196381,26279467485,30635835869])))
    (.leaf [12352,8320,96260,84100,10502,98564,8710,67972,39364,92676,84612,97028,11782,108564,610330,335904,1905784321,1303606785,84946565,2288848533,2834157973,174119629,105975277,357757421,228086289,302629341]))
   (.leaf [1736768,90240,9019396,7458948,153862,358790,10348804,6363524,3985860,10349060,8649348,10349316,155142,360070,10348564,2175000,60872730,38866976,238934291969,11761888901,152549158549,300196237717,55700369109])
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok169 : Closed box169.1 box169.2 := closed (t := data169) (by decide +kernel)

private def box170 : ℕ × ℕ := (15526174039823932009504030282008738085871345696141580643295479854307054249711614181376,16231909223437354666673648494019906742692563452020530186895984727000891592451494379520)
private def data170 : Tree :=
  .narrow [⟨14,2,true,8634368⟩,⟨19,5,true,8634368⟩]
   (.split 1
    (.split 3
     (.split 4
      (.leaf [22592,11136,3200,9408,86020,33092,51782,86468,86596,64194,86788,14478,96276,366616,563226,319520,2626533077,1555474909,148974045,335710717,499685853])
      (.narrow [⟨18,6,true,25903104⟩]
       (.leaf [3512384,1004416,1576064,10958852,346242,749892,3455686,11663812,10607108,6052546,11825924,5756422,13696646,11976724,58986522,8126496,419250474625,26981346977,22767906321,2564411025,215365062357,25339943629,65910191837,271200211421,2387175901,10622638573,304043696417,63828933123,28398985567])))
     (.split 4
      (.leaf [2803776,49280,1547136,447680,5478404,1341764,6631876,6632004,7992002,6632196,79366,5652622,9807892,48373784,57688090,24903712,5054566017,15583766033,10557492869,120536807125,99992219357,85234124509,127271313885,4227870205,145924594141])
      (.narrow [⟨18,6,true,25903104⟩]
       (.leaf [24640,5248,90116,20740,96644,76292,131844,28166,102022,147476,665626,98336,2174219777,2974191233,618489361,2359520913,1564905093,136490709,673525485,210613981,950174173,1412995581,420637217,1170815505,164182549,2389352737,762065247,884351327]))))
    (.leaf [1798208,153728,10082308,7784580,1231110,2894214,7784708,2159238,2470276,7612868,10082820,3488388,10083076,1232390,2895494,139406,10209300,60055578,37867552,209137956353,94842662533,131946737301,292210282901,75296157405,4164459005,4598569437]))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok170 : Closed box170.1 box170.2 := closed (t := data170) (by decide +kernel)

private def box171 : ℕ × ℕ := (15526174039823932009395632669295203637850263347600427997977536790923285019470341767168,16231909223437354666565250881306372294671481103479377541578041663617085277882040336384)
private def data171 : Tree :=
  .split 2
   (.split 3
    (.split 4
     (.leaf [1884224,76928,400576,8726532,1790020,3176644,3176772,975558,10813828,10813956,7307906,8178436,2337604,12550164,15845400,67414042,12965920,237323679233,343542992597,178257076701,59364424157,26790427169,69564967389,250289260833,26790431235])
     (.narrow [⟨18,6,true,8634368⟩]
      (.leaf [1646656,537600,701568,320704,9197636,1648900,1727174,12018052,4146054,7948804,4534914,3732162,6775556,12541972,46608408,44521498,10045472,17542149633,191410628309,219592920797,163014427169,133428644333,186797281569,135828352531,79398742491,58049337823])))
    (.split 4
     (.leaf [2023488,365760,10577924,2482372,2461956,665924,2118342,10881412,10881540,7195266,5978884,4600644,12437524,10283032,73160730,12763168,280072025601,338174283477,86986379741,101284612573,53324626397,63659387357,254114466081])
     (.narrow [⟨18,6,true,8634368⟩]
      (.leaf [2330688,3420228,7127234,7703174,11932036,2941702,20745094,4848132,9992834,3420996,11931668,6133784,62167066,2377348609,170605241873,547357732369,11827308245,38292466381,194695532253,7791624737,64099597021,82087998165,195309007341,195722760481,132137364959]))))
   (.narrow [⟨16,4,true,60440576⟩]
    (.leaf [1751104,424832,19456,203904,203968,9545732,9545860,9545988,9546116,9546244,9546500,9545748,23719960,56150042,42661920,108340442625,42286100181,270531978965]))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok171 : Closed box171.1 box171.2 := closed (t := data171) (by decide +kernel)

private def box172 : ℕ × ℕ := (15526174039823932009395632669295203637850263347600427997977536790923322103798523396096,16231909223437354666565250881306372294671481103479377541578041663617122362210221965312)
private def data172 : Tree :=
  .split 2
   (.split 3
    (.split 4
     (.leaf [1796160,3200,269504,11159556,3186820,3186948,465542,11483524,338822,11483652,7273090,58050,11160324,12970004,12556312,64591898,13004832,267187123713,344616734421,56317628893,151482042845,50908707293,53029992993,61981665757,271898315041,36454107651,11072974355])
     (.narrow [⟨18,6,true,8634368⟩]
      (.leaf [2074688,162944,7614532,4122884,3347078,12554628,7259014,8434180,5728898,7615236,12554260,4737048,63619098,17027104,5272032,5272160,234840651265,237855215121,187719640789,52216461021,114433330909,135106365933,130358726945,23726978083,109655895519])))
    (.split 4
     (.leaf [1679424,11237380,2812036,964998,2812164,2722438,11567492,1307526,11567620,3764866,2781890,11238148,12505108,6031384,71051290,12910624,283897230849,31622549013,306633117397,11677464285,23096099293,207450835421,32185334237,14039743009,11242142225,43392510429,275387975969])
     (.narrow [⟨18,6,true,8634368⟩]
      (.leaf [20544,30724,53316,28866,151940,109446,107012,29314,31492,54084,151572,485402,207456,2375546369,968062465,162756161,3373280785,477277845,1489112797,1630540253,1431499245,3455865121,100421929,2383772177,282183171,1409297887]))))
   (.narrow [⟨16,4,true,60440576⟩]
    (.leaf [1790016,433024,191488,9457668,9457796,1984902,9457924,9458052,1985414,9458180,9458436,9457684,19486744,55635994,42270752,110622144001,65046326805,55368836821,254560069333]))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok172 : Closed box172.1 box172.2 := closed (t := data172) (by decide +kernel)

private def box173 : ℕ × ℕ := (15526174039823932009395632669295203637850263347600427997977536790923285019470350401536,16231909223437354666565250881306372294671481103479377541578041663617122362210230599680)
private def data173 : Tree :=
  .narrow [⟨14,2,true,8634368⟩,⟨19,5,true,8634368⟩]
   (.split 1
    (.split 3
     (.split 4
      (.leaf [1998912,433024,228480,419008,9738244,6637764,6498628,3101382,9759172,9759236,172674,9599748,9771028,25444376,57479194,39565344,109682619905,218589718229,76848916189,24708779741,29696669985,4164995547,1573121499])
      (.narrow [⟨18,6,true,8634368⟩]
       (.leaf [20544,13184,3072,3200,3264,110596,4420,51910,111044,54214,111108,111364,110612,401432,333850,350240,85110289,153796309,480769757,2968938205,1750833697,1780785681,1577489443])))
     (.split 4
      (.leaf [1925184,574336,292032,7813124,2875652,4299398,11288964,2261894,8413700,4727426,7813892,11288596,40093720,53088282,22384672,56599508481,154903406293,86039328477,128928845533,74167288353,94245525997,74118150673,111569484065,60706822621])
      (.narrow [⟨18,6,true,8634368⟩]
       (.leaf [26688,11136,51204,45250,37510,129412,156550,66052,90754,51972,6286,129044,266264,483354,886924817,2702192145,1284335317,2633393885,1549507105,1501075949,360225501,2310263073,498323753,1573468689,1476406751]))))
    (.split 3
     (.split 4
      (.leaf [1802304,449408,212160,9940996,6848644,6848772,3093126,9941444,9941508,9941764,9941012,20783128,58474522,41066528,155383756289,224428189397,36580095709,64772771549,27552183331])
      (.narrow [⟨18,6,true,8634368⟩]
       (.leaf [16448,9088,5120,100356,41220,25222,100740,100868,101124,100372,436248,393242,383008,103008,160953857,277702357,1962305245,975479313,973509667,289412611])))
     (.leaf [2074688,437440,10086404,10207492,11248004,9062916,9786116,11546644,7424024,67926042,39157792,234437998081,7470065941,17386960533,2960305749,172759198037,13761341141,243753668309,23836938709,5792344533,81427732973,33499668755,9865014747])))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok173 : Closed box173.1 box173.2 := closed (t := data173) (by decide +kernel)

private def box174 : ℕ × ℕ := (15526174039823932009395632669295203637844387101239247008557518202078398559087129690112,16231909223437354666565250881306372294665604857118196552158023074772198817498828259328)
private def data174 : Tree :=
  .split 2
   (.split 3
    (.leaf [14400,4224,9408,96260,82116,74052,14918,82372,45636,27266,48454,97028,114708,370712,671770,630715905,3163403989,1493731797,284658101,1089964461,156430757,1844846923,1368090971])
    (.split 4
     (.leaf [14400,8320,9408,94212,82116,4358,4422,90436,14918,104900,86596,70274,19782,105220,108564,639002,299040,899151361,2578675201,2623112917,2632002005,614212077,291144027,373384539])
     (.leaf [1826880,30848,253120,9953284,8853636,8853828,1100358,8853892,1100228,9953860,5374594,10138372,428174,10137620,8880152,59631642,37384224,208198432257,132411553493,87183701717,238656457173,44305142237,5809727965,6044739935])))
   (.split 3
    (.split 4
     (.leaf [14400,2176,13504,100356,16516,57540,27014,47428,27206,72132,43588,45698,30022,101124,104468,344088,610330,161824,893816325,3096295125,889752021,943765997,1901756763])
     (.leaf [1810496,101248,212160,10489860,9904260,2138502,8450308,279046,9036228,9036356,586370,10490628,10489876,16644120,61702170,31553568,193837135361,70083055109,150333122261,193420463829,19233036765,42780432675,47673207131]))
    (.split 4
     (.leaf [18496,2176,5312,98308,98436,10502,18822,98564,98756,98884,51842,99076,98324,100376,577562,368672,1368913409,625380869,1616377557,411940565,2903017941])
     (.leaf [1830976,120000,9844740,9314436,2095494,9289988,530950,9820548,9820740,2792066,9820932,10244116,7301144,60264474,40083488,212963161601,68673768965,92414670549,188857061077,114641867221,14401198557,16140321245,817242587])))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok174 : Closed box174.1 box174.2 := closed (t := data174) (by decide +kernel)

private def box175 : ℕ × ℕ := (15526174039823932009395632669295203637844387101239247008557518202078435643415311319040,16231909223437354666565250881306372294665604857118196552158023074772235901827009888256)
private def data175 : Tree :=
  .split 2
   (.split 3
    (.split 4
     (.leaf [14400,8320,11456,104452,98500,6406,104772,6726,108996,74308,68226,36166,107268,3654,108564,632858,260128,563607041,2578675201,2488895189,3101764053,205568493,979016011,173081947])
     (.leaf [1867840,242880,10678276,9508996,203142,45380,1169990,1214852,9462212,10678852,5683842,10679044,10678292,8308760,60631066,40103968,219674048001,6643789349,130532505301,94565676757,272747760085,38332453341,826280481,11760841219]))
    (.split 4
     (.leaf [12352,10368,5312,104452,104580,104772,104900,105028,62082,105220,104468,612378,362528,1637348865,1437824513,2354677461,3101764053])
     (.leaf [18496,102404,59524,8582,10500,47428,23046,21126,106884,107076,29314,29378,107268,106516,73752,550938,397344,2375546369,268447269,1418573525,2500364757,805828317,685844957,419443203])))
   (.split 3
    (.split 4
     (.leaf [1697856,88192,437440,9895940,8927364,846086,2113926,8927492,967174,9896388,9896516,5309058,9896708,9895956,10467352,56555546,37165088,138002560513,4668229153,65180544517,137578936021,70943356629,257983810005,31687559645,9214892547])
     (.leaf [1638464,11769860,8327300,11565446,3443206,4770180,5962308,4240002,4819650,6157060,11769876,13371416,69240858,8267808,96193738241,378981592581,168851666645,216841457365,112849902045,135398562059,184031435227]))
    (.split 4
     (.leaf [18496,100356,73860,18694,41350,59652,25094,8838,100740,100932,4738,53954,101124,100372,38936,585754,374816,1704457729,1360014853,1143123669,1015920341,2164820437,817482205])
     (.leaf [2433088,11483140,9318532,11035014,2165254,273030,7016900,637830,6136388,4371074,4512450,6183684,11483156,67545114,21164064,204842989057,340729540101,44575098341,7798902293,26193438997,140461125333,226907786965,10771964373,25381906909,45673929181,32722000139,173696670171])))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok175 : Closed box175.1 box175.2 := closed (t := data175) (by decide +kernel)

private def box176 : ℕ × ℕ := (15526174039823932009395632669295203637844387101239247008557518202078398559087138324480,16231909223437354666565250881306372294665604857118196552158023074772235901827018522624)
private def data176 : Tree :=
  .narrow [⟨14,2,true,8634368⟩,⟨19,5,true,8634368⟩]
   (.split 1
    (.split 3
     (.leaf [16448,15552,102404,2180,63684,10630,35140,35398,65988,19012,29314,52550,103172,114708,440344,673818,356945413,3770814165,948476397,618174893,771105099,2643159387])
     (.split 4
      (.leaf [14400,2176,7040,9408,98308,43204,22918,31044,55878,17094,86468,78404,47746,9542,99076,98324,276504,577562,294944,759598597,2492315349,487098837,1625225693,205036029,307927371,425361755])
      (.leaf [2189376,203648,455872,12679172,2293892,452870,5847430,4913862,9861572,9660932,2194050,5692098,10150660,12714004,73887770,9457696,248061097473,5121766929,191617207813,250664324821,5133181645,100873909981,112690395613,50281875933,69860493821,2631440877,5041568259,256664279299,82891383259])))
    (.leaf [2048064,429248,10915844,3631300,1194310,17187206,2183426,4094662,5102020,5102148,8008322,1008322,5102340,4350094,10928148,64278554,19161120,96799520257,123025057285,440184876549,81415769813,185157379805,91545777885,104958429693,190473886171]))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok176 : Closed box176.1 box176.2 := closed (t := data176) (by decide +kernel)

private def box177 : ℕ × ℕ := (15526174039823932009504030282008738085871345696140212473073255927227010632585219309568,16231909223437354666673648494019906742692563452019162016673760799920810890996917878784)
private def data177 : Tree :=
  .split 2
   (.split 3
    (.split 4
     (.leaf [16448,8320,5248,7360,104452,104644,104772,104900,105028,62146,105220,104468,610330,360480,697824769,2310239745,2354677461,3101764053])
     (.narrow [⟨18,6,true,25903104⟩]
      (.leaf [20544,2176,13440,108548,53444,14726,53572,86404,22980,109060,60098,92932,38406,61062,108564,163864,481306,249888,563607041,1430687361,222301857,436216453,1955444437,1762167253,472035037,1354148317,889205251,1358231843])))
    (.split 4
     (.leaf [12352,10368,3200,5312,94212,104644,2310,6534,104772,104900,105028,62146,105220,104468,610330,360480,1100477953,1773368833,222727685,2354677461,3101764053])
     (.narrow [⟨18,6,true,25903104⟩]
      (.leaf [18496,4224,11392,100356,75908,4486,76100,2630,100740,100868,47810,101124,26118,63110,100372,133144,460826,376864,295171585,1632013953,84946577,423628449,152506773,1284355797,2768800213,671100637,76437981,754987523]))))
   (.split 3
    (.split 4
     (.leaf [1611840,151680,101504,310464,9840644,9840772,1501446,2943366,9840900,5679492,4161988,9841220,5202626,9841412,9840660,7444504,57884698,36958240,125318985217,96456838661,76506377941,125972625109,290464500181])
     (.narrow [⟨18,6,true,25903104⟩]
      (.leaf [2719808,260992,1270912,8878084,6842564,2912646,5745094,5017860,2036294,7053700,7053828,4065986,7054084,8611462,8878100,23791640,52228122,28788768,1561505285,282139938437,137442977493,150403682005,9744077269,66733128157,59805934043])))
    (.leaf [16448,106500,36996,2310,6534,106756,49540,55748,92676,12868,94852,107268,106516,620570,395296,2509764097,222727749,1822650005,3038187925,335556309]))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok177 : Closed box177.1 box177.2 := closed (t := data177) (by decide +kernel)

private def box178 : ℕ × ℕ := (15526174039823932009504030282008738085871345696140212473073255927227047716913400938496,16231909223437354666673648494019906742692563452019162016673760799920847975325099507712)
private def data178 : Tree :=
  .split 2
   (.split 3
    (.split 4
     (.leaf [10304,12416,3200,102404,102532,37126,8582,102852,19270,102980,72386,19782,103172,38406,9862,102420,598042,354336,630715905,1706259969,622268805,2086242005,3638634965])
     (.narrow [⟨18,6,true,25903104⟩]
      (.leaf [26688,15488,102404,55492,12678,39494,10628,92612,102916,56002,103172,38406,85638,102420,32792,501786,383008,966260225,2370211457,629156485,1888335573,1695058389,335556317,1217288669,620769795])))
    (.leaf [12352,8320,5248,104452,104580,104708,104900,104964,105092,70404,104468,612378,362528,1704457729,1236497985,2288848533,3035484565]))
   (.leaf [14400,100356,100484,16646,16774,100612,45444,53700,100868,94852,101124,11782,100372,585754,376864,1972893185,1688432261,3239514501,487599637,201338581,85127765])
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok178 : Closed box178.1 box178.2 := closed (t := data178) (by decide +kernel)

private def box179 : ℕ × ℕ := (15526174039823932009504030282008738085871345696140212473073255927227010632585227943936,16231909223437354666673648494019906742692563452019162016673760799920847975325108142080)
private def data179 : Tree :=
  .narrow [⟨14,2,true,8634368⟩,⟨19,5,true,8634368⟩]
   (.split 1
    (.split 3
     (.leaf [3223616,84864,420992,1223872,13901828,2123972,5384582,2124100,141894,2265540,2265668,570050,13902596,753158,6542982,13901844,4622360,65706010,18772000,81021800065,234771801617,411190283909,43033032213,8669761237,79617026773,89542154973,49430120925,247027740157,135304352003,156510753091])
     (.leaf [1699904,130176,10498052,7958660,616710,2072966,2791684,1600134,10498500,9556484,7959172,10498820,1203718,3221126,10498068,56213530,39426080,2851296,204104791553,37602365057,7880275521,59472727685,134295547541,309725696405,39358702285,43889209053]))
    (.leaf [26688,120836,123142,82310,8450,45698,19138,121604,124422,85638,37006,120852,540698,106528,95647233,828550673,277486201,2292412037,3910603141,805318357,210613981,419989981,1495325405,3019910653,3032781059]))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok179 : Closed box179.1 box179.2 := closed (t := data179) (by decide +kernel)

private def box180 : ℕ × ℕ := (15526174039823932009395632669295203637850263347599059827755312863843241402343955529728,16231909223437354666565250881306372294671481103478009371355817736537041660755654098944)
private def data180 : Tree :=
  .split 2
   (.split 3
    (.split 4
     (.leaf [1884224,400512,76992,10813444,3176644,3176772,975558,8726916,1790404,8178180,2337348,7307970,10814212,12550164,15845400,67414042,12965920,237323679233,343542992597,178257076701,69564971485,26790427169,59364420061,26790431235,250289264899])
     (.narrow [⟨18,6,true,8634368⟩]
      (.leaf [1998912,433152,418944,228544,9758788,6498500,6637892,3101382,9738628,9599492,172738,9759492,9771028,25444376,57479194,39565344,109682619905,218589718229,1573123565,76848916189,24708779741,4164991469,29696674051])))
    (.split 4
     (.leaf [1796160,269440,3264,11483140,3186820,338310,3186948,465542,11159940,11160068,57986,7273154,11483908,12970004,12556312,64591898,13004832,267187123713,11072974373,344616734421,56317628893,151482042845,61981669853,36454103585,50908703197,53029997059,271898319107])
     (.narrow [⟨18,6,true,8634368⟩]
      (.leaf [1802304,449536,212096,9941060,6848644,6848772,3093126,9941380,9941508,9941764,9941012,20783128,58474522,41066528,155383756289,224428189397,36580095709,64772771549,27552183331]))))
   (.narrow [⟨16,4,true,60440576⟩]
    (.leaf [1751104,19328,424960,203904,203968,9545732,9545860,9545988,9546116,9546244,9546500,9545748,23719960,56150042,42661920,108340442625,42286100181,270531978965]))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok180 : Closed box180.1 box180.2 := closed (t := data180) (by decide +kernel)

private def box181 : ℕ × ℕ := (15526174039823932009395632669295203637850263347599059827755312863843278486672137158656,16231909223437354666565250881306372294671481103478009371355817736537078745083835727872)
private def data181 : Tree :=
  .split 2
   (.split 3
    (.split 4
     (.leaf [2023488,365696,10881028,2461828,665796,2482500,2118342,10578308,5978628,4600388,7195330,10881796,12437524,10283032,73160730,12763168,280072025601,338174283477,86986379741,101284612573,63659391453,53324622301,254114470147])
     (.narrow [⟨18,6,true,8634368⟩]
      (.leaf [1925184,574464,291968,11288580,2875524,2261382,4299398,7813508,7813636,4727490,8413956,11288596,40093720,53088282,22384672,56599508481,74118154757,154903406293,86039328477,128928845533,60706826717,74167292419,111569488131,94245530075])))
    (.split 4
     (.leaf [1679424,11567108,2812036,1307014,2812164,2722438,11237764,965510,11237892,2781826,3764930,11567876,12505108,6031384,71051290,12910624,283897230849,11242146309,31622549013,306633117397,11677464285,23096099293,207450835421,43392514525,32185330141,14039747075,275387980035])
     (.narrow [⟨18,6,true,8634368⟩]
      (.leaf [20544,5120,104452,51332,47364,10886,90500,4870,90628,99076,122900,151576,720922,206880,2375546369,416927253,2094648917,205350613,819580629,550162901,758125021,979937757,1779386627,158902747,607693279]))))
   (.narrow [⟨16,4,true,60440576⟩]
    (.leaf [2037824,920576,9510916,9511044,4899206,9511300,9511428,9511684,9510932,27029528,55941146,42504224,55916193285,104640556549,78320068309,233286559445]))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok181 : Closed box181.1 box181.2 := closed (t := data181) (by decide +kernel)

private def box182 : ℕ × ℕ := (15526174039823932009395632669295203637850263347599059827755312863843241402343964164096,16231909223437354666565250881306372294671481103478009371355817736537078745083844362240)
private def data182 : Tree :=
  .narrow [⟨14,2,true,8634368⟩,⟨19,5,true,8634368⟩]
   (.split 1
    (.split 3
     (.split 4
      (.leaf [1646656,537472,320640,701632,12017668,1648772,4145542,1727174,9198020,6775300,3732098,4534978,7949060,12541972,46608408,44521498,10045472,17542149633,135828352549,191410628309,219592920797,58049333757,79398738413,163014431235,186797285635,133428648411])
      (.narrow [⟨18,6,true,8634368⟩]
       (.leaf [20544,2944,13312,3200,3264,110660,4292,53702,51910,110980,111108,111364,110612,401432,333850,350240,85110277,1780789765,153796309,480769757,2968938205,1750837763,1577489443])))
     (.split 4
      (.leaf [2074688,163008,12554244,4122756,7258502,3347078,7614916,7614980,5728962,8434436,12554260,4737048,63619098,17027104,5272032,5272160,234840651265,237855215109,187719640789,52216461021,114433330909,109655895549,130358731011,23726978083,135106370011])
      (.narrow [⟨18,6,true,8634368⟩]
       (.leaf [16448,4992,9216,100356,41092,25222,100740,100868,101124,100372,436248,393242,383008,102880,160953857,289410593,975483397,277702357,1962305245,973509667]))))
    (.leaf [206317632,1231280132,229668996,317137158,1987832198,468789506,622156422,405459332,405459460,801977026,462105348,1237461012,402941976,6773188634,14562906433029,59818845941253,10917883853525,20386816616157,10345435377149,2291100326397,20278251643139,2818643110619,20068460702171]))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok182 : Closed box182.1 box182.2 := closed (t := data182) (by decide +kernel)

private def box183 : ℕ × ℕ := (15526174039823932009395632669295203637844387101240615178779742129158516344869879185408,16231909223437354666565250881306372294665604857119564722380247001852316603281577754624)
private def data183 : Tree :=
  .split 2
   (.split 3
    (.split 4
     (.leaf [14400,10368,7360,102404,75908,22724,98628,4678,102852,102980,64130,76548,27460,104468,616474,356384,1570240001,1639151105,2421786325,2900437461,106600925,162421213])
     (.leaf [16448,102404,61572,4358,6534,61700,16902,31366,102788,92676,10820,4738,51906,103172,102420,75800,600090,383008,2040002049,222727685,1284355797,2567473621,872937181,484518365]))
    (.split 4
     (.leaf [8256,12416,3264,86020,43204,12550,24966,43332,43590,86404,31236,55876,45698,43714,86788,112660,667674,299040,966260225,2780001793,826707461,3361310421,954280405,979016157,1370380765])
     (.leaf [18496,104452,47236,2310,14726,41220,31238,35462,98692,98820,6786,56002,99076,104468,73752,610330,368672,2174219777,491163141,1418573525,1963493845,98838221,805318365,820062685,241228253,201338331])))
   (.split 3
    (.split 4
     (.leaf [1765440,235648,134016,46272,9881604,8163460,1911046,3746182,8163588,1716742,498310,9881988,9882180,832130,4692674,9882372,9881620,4687896,58122266,37109792,144847664641,122763513349,112879382229,95303874261,240401287637,56249403869])
     (.leaf [1740864,8366084,5890180,567558,3500422,5890308,2476550,8366468,1540998,5839364,2527812,1520258,4438722,8366852,10303508,14315544,60610586,34146336,152095421953,64244583941,50480139797,92679614165,199258934997,96321147349,66813221341,77947584989]))
    (.leaf [1755200,153728,79040,8550404,5800068,1652998,3242374,5800196,2748934,8550788,6101508,2447940,8551172,10700820,18262040,62943258,32110624,133237831169,106254732997,181942840853,142154862869,27449798229,79255580373,74128087517,86470410717]))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok183 : Closed box183.1 box183.2 := closed (t := data183) (by decide +kernel)

private def box184 : ℕ × ℕ := (15526174039823932009395632669295203637844387101240615178779742129158553429198060814336,16231909223437354666565250881306372294665604857119564722380247001852353687609759383552)
private def data184 : Tree :=
  .split 2
   (.split 3
    (.split 4
     (.leaf [8256,12416,90116,55428,10502,24966,53508,2372,35398,74116,14788,90692,19074,64194,90884,110612,655386,311328,1436022273,2243130881,823143941,3159983829,1356933589,777689565,1101945309])
     (.leaf [16448,102404,49284,2310,6534,49412,39430,61828,43460,61956,43588,31426,105220,104468,118808,436250,393248,92640,92768,1570240001,431191553,219164165,613267157,2030602709,536882909,1289824733]))
    (.leaf [8256,14464,86020,49284,20742,12678,61700,37382,100740,57860,29252,68356,122900,722970,299040,1368913409,162756097,229865089,2377348673,420490757,619565333,3496808085,820892053,844172781,424866285,1242153437]))
   (.leaf [1790016,11157508,8962180,8825222,5210372,2195974,7405956,4012548,3336772,6009604,11157524,9152536,65630234,27592736,140485588481,289189932549,193150021141,72227426709,119520898773,49276195285,1946168813,70034446813,124908526043])
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok184 : Closed box184.1 box184.2 := closed (t := data184) (by decide +kernel)

private def box185 : ℕ × ℕ := (15526174039823932009395632669295203637844387101240615178779742129158516344869887819776,16231909223437354666565250881306372294665604857119564722380247001852353687609768017920)
private def data185 : Tree :=
  .narrow [⟨14,2,true,8634368⟩,⟨19,5,true,8634368⟩]
   (.split 1
    (.split 3
     (.split 4
      (.leaf [1783872,133248,854912,431296,9461764,1495302,2931078,8262214,4035270,9462212,9462340,2261634,3166914,9462532,9461780,23130136,55656474,35536928,96054185477,177847776981,41609768669,56718961117,211810331101])
      (.leaf [2572352,148352,191680,11403268,1616004,313606,5400966,825602,4678278,8962500,8962564,8962754,8962820,12814356,75380762,10063904,319263602177,176987475461,266703343317,43220381405,85908633309,63631174109,14445742557,113481100797,217205406755,44907766235,81359805915]))
     (.split 4
      (.leaf [2359360,104576,60288,181440,11198468,4247684,10113414,909570,2415174,2441862,6042052,6042116,9667266,6042372,2168974,11198484,4077592,65875994,22689824,196253054465,331404971525,215898502869,142270803677,7387842269,4041288157,145156484605,169053163995])
      (.leaf [20544,124932,41222,41350,2694,129412,129540,125700,153620,604186,75808,3247961601,625380869,2101776005,1956867669,144867797,548841821,814593757,1896384989,134229501,674798077,1695705633,1372142097,1041799645,3664421153])))
    (.leaf [1833024,11735044,4849796,12763526,1552642,3371654,5333380,5333508,5778114,3873540,4225166,11937812,70227994,20029472,124178134529,109885748737,332810694149,85447421573,142281502293,143478763229,105437312733,46170910205,75635399165,209801239003]))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok185 : Closed box185.1 box185.2 := closed (t := data185) (by decide +kernel)

private def box186 : ℕ × ℕ := (15526174039823932009504030282008738085871345696141580643295479854307128418367968804864,16231909223437354666673648494019906742692563452020530186895984727000965761107857637376)
private def data186 : Tree :=
  .leaf [12352,8320,102404,102532,102660,102852,102916,103044,103172,102420,602138,356384,2509764097,431191553,2288848533,2968375701]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok186 : Closed box186.1 box186.2 := closed (t := data186) (by decide +kernel)

private def box187 : ℕ × ℕ := (15526174039823932009395632669295203637850263347600427997977536790923359188126705025024,16231909223437354666673648494019906742698439698380343006093779388765808604364683476992)
private def data187 : Tree :=
  .narrow [⟨0,6,true,32505856⟩,⟨18,6,true,17268736⟩]
   (.split 0
    (.split 1
     (.split 2
      (.split 3
       (.split 4
        (.leaf [16448,114692,22660,8582,22788,115076,9094,115204,21122,21186,115460,126996,174104,559130,88096,94688,94816,2308437505,282709525,2093092565,279085533,2366147037,442841565,442837469,3128130595])
        (.narrow [⟨18,6,true,8634368⟩]
         (.leaf [18496,112644,30980,143748,70534,100868,113412,143380,79896,503834,81952,174560,2576872961,960925201,491163281,490737185,1296043681,237285893,1088016021,685362773,72873629,818024157,2234520029,1022855661,3057447971,440202339,603991519])))
       (.leaf [18496,110596,8260,33028,119172,119300,119556,118804,26648,649242,411680,27232,2845308417,88510021,1755541077,3373732181,268447453,102070801,370506321,577993771]))
      (.narrow [⟨16,4,true,60440576⟩]
       (.leaf [14400,118788,118916,24966,119044,119172,25478,119300,119556,118804,450586,235552,53728,53856,2509764097,2765737493,2772445653,678085161,678089227,2453468203])))
     (.leaf [1812544,11929604,3397764,11929988,11930116,11930372,11929620,2879512,65226778,40861728,2552288,278998283777,10362734113,20704496133,186103590549,343481455061,27581755101,64197196835]))
    (.narrow [⟨14,2,true,8634368⟩,⟨19,5,true,8634368⟩]
     (.leaf [16448,114692,90244,24966,115076,115204,115460,114708,610330,428064,33376,2174219777,625380869,1960431125,2772445461,205350485,708637731,356521483])))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok187 : Closed box187.1 box187.2 := closed (t := data187) (by decide +kernel)

private def box188 : ℕ × ℕ := (15526174039823932009395632669295203637832634608522357710606376732708874275482596474880,16231909223437354666673648494045145028625322312799542735746338125717548054122509795328)
private def data188 : Tree :=
  .narrow [⟨2,2,false,15237120⟩,⟨2,4,false,15237120⟩]
   (.split 1
    (.split 3
     (.split 5
      (.split 6
       (.split 2
        (.narrow [⟨2,0,false,42156032⟩,⟨2,4,false,24887296⟩]
         (.leaf [10304,16512,11136,98308,78084,23046,43396,55748,98884,70338,111428,114708,671770,331808,3920852481,3092465365,1960606165,766579165,287361501,425769303]))
        (.narrow [⟨14,0,true,44187648⟩,⟨2,4,false,22855680⟩]
         (.leaf [964672,1816704,965504,11341828,5671172,11342212,11342404,6339266,11342660,11341844,66719770,38125600,314970437121,251731615445,334150097365])))
       (.leaf [1278016,2064512,1268608,10434564,10127492,10127620,307718,10435012,10435140,9206404,1227524,9206596,10547220,62048282,30689312,289670395457,237438307985,261270393237,30214574549,5531308509,8273316317]))
      (.narrow [⟨9,2,false,17268736⟩,⟨9,4,false,17268736⟩]
       (.leaf [2082880,2207872,989760,1977216,5097476,2590852,6758660,2509318,9265540,3584452,12849732,4168324,4168452,930628,12849172,75583514,15448096,482339943937,395278356049,69339042129,181414185437,136587757997,103086623191])))
     (.narrow [⟨9,2,false,17268736⟩,⟨9,4,false,17268736⟩,⟨9,5,true,17268736⟩]
      (.leaf [1298496,2531456,252480,1082240,5154820,7137540,5155334,12243332,47556,4758084,5155652,14202900,83548186,15618080,493077362177,404136726033,165103390993,92705722845,138934274525,233874402799])))
    (.narrow [⟨15,3,true,51806208⟩]
     (.leaf [12352,28800,15232,106500,53380,53508,53766,106948,72260,72452,126996,743450,210976,3853743617,766736001,3161263637,619565333,485347669,611126997,967905757,1428212189,1140862443])))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok188 : Closed box188.1 box188.2 := closed (t := data188) (by decide +kernel)

private def box189 : ℕ × ℕ := (15526174039823932009395632669295203637832634608522357710606376732708874275482613743616,16231909223437354666673648494045145028625322312799542735746338125717548054122527064064)
private def data189 : Tree :=
  .narrow [⟨14,2,true,17268736⟩,⟨19,5,true,17268736⟩,⟨2,4,false,15237120⟩,⟨9,3,true,51806208⟩,⟨9,4,false,17268736⟩]
   (.split 1
    (.split 6
     (.split 0
      (.narrow [⟨2,2,false,6602752⟩,⟨2,4,false,23871488⟩]
       (.leaf [20544,16512,6720,19328,79876,30852,41220,39430,80324,76356,10882,74434,23300,78660,120852,712730,231456,5061703169,3965290197,1507980781,1297281501,362328339,685900119]))
      (.narrow [⟨14,2,true,8634368⟩,⟨19,5,true,8634368⟩,⟨2,4,false,23871488⟩,⟨9,3,true,43171840⟩,⟨9,4,false,25903104⟩]
       (.leaf [18496,12416,12864,19328,106500,65732,65796,65988,76356,21122,117508,124948,729114,229408,5195920897,4099507925,1546465789,293116381,102275421,308844885,1352884499])))
     (.leaf [1445952,1826944,172608,1446784,9656324,5593412,4063750,9656772,9656900,5593732,9657092,12046356,70862874,29261856,155989538305,269537736257,123965657489,348704804501,78316056061,133168667101]))
    (.leaf [14400,18560,4672,15232,98308,61572,61700,35334,98756,98884,99076,118804,700442,296992,3383981569,699627201,544018069,418238869,2825719381,1089327573,671100413,1165531613]))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok189 : Closed box189.1 box189.2 := closed (t := data189) (by decide +kernel)

private def box190 : ℕ × ℕ := (15526174039823932009612427894722272533886551798324288639637852183006098422478775713792,16231909223437354666890443719472213924679239502601473664777813576014772201118706302976)
private def data190 : Tree :=
  .leaf [77952,143620,143748,144132,143380,841754,5263029761,3556781717,4707799445,4729699627]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok190 : Closed box190.1 box190.2 := closed (t := data190) (by decide +kernel)

private def box191 : ℕ × ℕ := (15526174039823932009395632669295203637844387101241983349001966056238559961996248154112,16231909223437354666565250881306372294665604857120932892602470928932397304736128352256)
private def data191 : Tree :=
  .narrow [⟨2,2,false,6602752⟩,⟨2,4,false,41140224⟩]
   (.leaf [10304,14464,102468,8454,102660,102788,13062,9094,111108,23170,37570,111428,112660,659482,342048,1771566593,1572042241,282709521,2623112917,3034655189,170000821,148535733,86038871,206268767])
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok191 : Closed box191.1 box191.2 := closed (t := data191) (by decide +kernel)

private def box192 : ℕ × ℕ := (15526174039823932009395632669295203637844387101241983349001966056238559961996256788480,16231909223437354666565250881306372294665604857120932892602470928932397304736136986624)
private def data192 : Tree :=
  .split 1
   (.split 2
    (.narrow [⟨2,4,false,41140224⟩]
     (.leaf [12352,8320,2624,3264,51204,59460,110852,110980,111108,39554,27330,111428,110612,647194,376864,2174219777,1102280193,2488895189,3303090645]))
    (.split 3
     (.split 4
      (.leaf [10304,16512,9088,3264,98308,82180,20998,102788,102980,25218,51906,103236,112660,661530,356384,362280449,3316872705,2891548373,2296457685,500857309,562780637])
      (.leaf [1675328,8372228,7010564,2337286,6971780,9347588,1268354,5941954,9347908,10856468,18284568,63856666,35108896,168805529089,39488550401,117577002709,160533690069,187922155989,63048131037,63048126941]))
     (.split 4
      (.leaf [12352,6272,6720,43012,67652,110852,110980,111108,43650,21186,111428,110612,645146,380960,2509764097,833844737,2488895189,3235981781])
      (.leaf [16448,67588,47364,37382,2694,84356,84484,23170,45762,78660,108564,294936,602138,313376,1436022273,212037153,622268689,738209493,2358097621,419989973,972431837,296250061,1039536605]))))
   (.split 2
    (.narrow [⟨2,4,false,41140224⟩]
     (.leaf [10304,10368,100420,88196,88324,12806,100740,100868,4738,66242,101188,108564,634906,342048,1905784321,1639151105,2690221781,2497784277,368452061,368447965]))
    (.split 3
     (.split 4
      (.leaf [899136,1351808,308096,9527300,7145604,1274118,2140550,7145732,2382342,9527684,5358084,4170308,7443138,9528132,10737684,63158298,33136672,97468806657,205918533121,70153737733,283406599893,194563353045,53516859869,64249092573])
      (.leaf [18496,86020,57476,14726,57604,29190,86404,15238,86532,43714,86852,102420,215064,600090,321568,1637348865,1159139605,219615573,1073753813,2156771029,84445653,79284701,703996381,703992285]))
     (.leaf [8256,12416,2624,67652,67846,67844,68102,86404,16900,52230,68356,126996,747546,237600,4390614529,3563916821,1626198293,1777737197,1911951853,569774557])))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok192 : Closed box192.1 box192.2 := closed (t := data192) (by decide +kernel)

private def box193 : ℕ × ℕ := (15526174039823932009504030282008738085871345696142948813517703781387172035494337773568,16231909223437354666673648494019906742692563452021898357118208654081009378234226606080)
private def data193 : Tree :=
  .split 0
   (.narrow [⟨2,2,false,6602752⟩,⟨2,4,false,41140224⟩,⟨18,6,true,27934720⟩]
    (.leaf [12352,12416,30724,79940,10436,112900,113028,11014,7046,113156,113476,9734,112660,659482,376864,1905784321,900953665,2297287057,296973829,215600661,2354677461,1356933589]))
   (.leaf [1204288,1030272,5150724,5150788,643332,7727428,1931782,10303876,10304004,7727748,5151492,5151556,11550740,67940378,33370144,228532418049,146191644225,224092082577,295286148757,52109386205,52109382109])
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok193 : Closed box193.1 box193.2 := closed (t := data193) (by decide +kernel)

private def box194 : ℕ × ℕ := (15526174039823932009395632669320441923783022208378072376605347710606281071914709352448,16231909223437354666673648494045145028631198559157987384721590308448730488152687804416)
private def data194 : Tree :=
  .split 6
   (.split 0
    (.narrow [⟨2,2,false,6602752⟩,⟨2,4,false,41140224⟩]
     (.leaf [12352,12416,3264,112708,6340,112900,84356,8966,4998,84484,29702,7430,113476,112660,663578,378912,1368913409,1303606785,2565722449,900953733,148491925,2757330645,979425749]))
    (.narrow [⟨19,5,true,25903104⟩]
     (.leaf [1536064,338048,657984,658624,10323972,10324164,10324228,10324356,10324484,10324612,10324740,10323988,60731418,33439776,166523827713,121025820161,227036434001,299656663381])))
   (.leaf [157824,6720,200964,201092,201476,54790,200724,5255892609,1080888913,5714432465,2511566341,4167896661,8421703723,6598872363])
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok194 : Closed box194.1 box194.2 := closed (t := data194) (by decide +kernel)

private def box195 : ℕ × ℕ := (15526174039823932009395632669295203637850263347601796168199760718003402805253073993728,16231909223437354666565250881306372294671481103480745711800265590697240147992962826240)
private def data195 : Tree :=
  .split 0
   (.split 1
    (.split 2
     (.leaf [1351744,571520,554112,10596420,5847236,5847300,4749894,5523844,250630,738182,5523972,5075974,7725762,10597188,10596372,62337050,36859936,5395445249,355034428929,24173465105,325017515733,53838645717,65936075221,155655383517])
     (.narrow [⟨16,4,true,60440576⟩]
      (.leaf [18496,55300,47172,65796,39430,10886,104836,15110,45958,104964,57986,2754,105284,104468,604186,391200,1704457729,632518145,1490669073,1418573525,1829276117,1287244253,873790165,88082977])))
    (.split 2
     (.leaf [1099840,1009792,684036,9799748,8112260,8112388,2372102,219782,9238916,590598,1733510,9239044,1248262,5585538,342722,10484548,10483732,61671450,36466720,168939746817,98812786177,56788373009,249318717141,210672060885,20482959837,57273788893])
     (.narrow [⟨16,4,true,60440576⟩]
      (.leaf [18496,102404,39044,59652,41478,12934,102788,15110,43910,102916,55938,4802,103236,102420,598042,380960,1637348865,632518145,1423560209,872427221,1418573525,1695058389,1354353117]))))
   (.split 1
    (.split 2
     (.split 3
      (.split 4
       (.leaf [18496,55300,51268,65796,16902,31366,106884,11142,107012,29314,29378,107332,106516,59416,618522,399392,2375546369,282709521,1418573525,2567473621,872937181,551627229,83894817])
       (.narrow [⟨18,6,true,8634368⟩]
        (.leaf [22592,86084,57538,147844,238470,90628,105090,86852,12430,147476,282650,2780001793,4711894545,308849357,2559424221,1896384989,2961189409,1149598421,2372815377,1636522477,905974289,2858551585,442632489,355558915,738209247])))
      (.leaf [1888320,372864,6662212,8734980,2021894,5053062,11430276,5052932,1610758,6662980,12023828,21770264,57450522,33501216,122231977473,166843346449,92494303633,226108051797,24863186413,27514646237,60809918173,73958906605,129687228909,77277745869]))
     (.narrow [⟨16,4,true,60440576⟩]
      (.leaf [1556544,11296772,6211844,5472774,1718918,11684228,4828038,11684356,4799106,7123716,4148036,11683860,2846744,68323354,15362080,221888640513,158189866513,264958512853,69477601749,166511847901,19261373141,7051369169,2231378465,12857690589,259549956393])))
    (.leaf [1953856,225408,10756164,7413892,7414020,1176070,2652806,10756484,10756612,10756932,10756116,2347032,63275034,40400928,260274910721,144831639189,277043679637,71001190109,38537824733]))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok195 : Closed box195.1 box195.2 := closed (t := data195) (by decide +kernel)

private def box196 : ℕ × ℕ := (15526174039823932009395632669320441923788898454737885195803142372371123915171535192064,16231909223437354666565250881331610580610116210616834739403647245064961257911424024576)
private def data196 : Tree :=
  .leaf [16448,10368,9408,102468,110852,110980,27398,53764,21510,78468,27910,103172,110612,606234,383008,2176022017,2087521873,1156436305,686674213,1894633813,1089327573,201338511]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok196 : Closed box196.1 box196.2 := closed (t := data196) (by decide +kernel)

private def box197 : ℕ × ℕ := (15526174039823932009395632669295203637844387101243351519224189983318677747778997649408,16231909223437354666673648494045145028637074805519168374141608897293691117192263139328)
private def data197 : Tree :=
  .narrow [⟨17,5,true,17268736⟩]
   (.leaf [1364032,1781888,3295808,15147268,15147396,10693382,15147028,89096218,236922828289,194220199441,813643452689,496337169903])
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok197 : Closed box197.1 box197.2 := closed (t := data197) (by decide +kernel)

private def box198 : ℕ × ℕ := (15526174039823932009395632669295203637844387101241983349002284608192028416783783231488,16231909223437354666565250881306372294665604857120932892602789480885865759523672064000)
private def data198 : Tree :=
  .split 0
   (.split 1
    (.split 2
     (.split 3
      (.split 4
       (.leaf [10304,18560,4992,94276,106756,106884,8966,27526,107076,31362,31426,107332,106516,632858,372768,899151361,1773368833,886689297,2421786325,3168872917])
       (.leaf [26688,114948,25094,115076,211846,8708,25606,62082,53954,29508,114708,589850,163872,1504933377,144928289,279442961,6725160465,759179537,502670029,3294368469,3109712365,671584727]))
      (.leaf [4160,36992,20548,129284,31238,129412,144262,2564,31750,33604,129044,753690,114720,1840477697,7996665361,2098663697,4191840749,100012501]))
     (.narrow [⟨16,4,true,43171840⟩]
      (.leaf [22592,4224,13184,100356,102660,102788,21254,62342,102916,4738,56002,103236,102420,598042,383008,1840477697,2027539985,1141372629,1083029205,815956437,2299038165])))
    (.leaf [1189952,985216,1966084,8259652,5300356,6799622,6332676,4923910,7182724,5767942,1038852,5112388,4074502,2443972,10224452,10223636,60143642,35563552,199945844289,182546820629,176246165781,173696029077,88542504429,72839031261]))
   (.narrow [⟨14,2,true,25903104⟩]
    (.split 1
     (.split 3
      (.split 4
       (.leaf [1949760,422016,846720,7964676,5030148,1597958,8927620,1031046,8927812,805506,5268162,8928068,9738260,35717144,57284634,33525792,33770032657,165626949333,68997199573,204498045397,35934337501,43109800413])
       (.leaf [36928,13184,116996,117124,189318,18948,57986,60098,17220,116756,253976,567322,6725160465,287011089,710990541,2622184149,562780885,2576046573,1309610453,1315047721]))
      (.leaf [2826304,202880,1268608,4343812,10084612,10084740,6728582,5429764,2716354,5430020,10565652,34730008,62148634,20391968,40208920081,45518098705,133087587985,28875100561,133087587921,33975374229,62832185685,185757347541,20165565933,81161529813,148209275373]))
     (.leaf [1769536,340096,654208,9705476,9705604,1265926,3809670,9705732,9705860,1684358,9705988,9706244,9705492,13486104,57096218,36456480,27340043777,39214820929,69683975813,164964298261,275969937813,87979732693])))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok198 : Closed box198.1 box198.2 := closed (t := data198) (by decide +kernel)

private def box199 : ℕ × ℕ := (15526174039823932009504030282008738085871345696142948813518022333340640490281872850944,16231909223437354666673648494019906742692563452021898357118527206034477833021761683456)
private def data199 : Tree :=
  .leaf [12352,8320,102404,102532,102660,102788,102916,103044,103236,102420,602138,356384,2509764097,431191553,2968375697,2288848533]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok199 : Closed box199.1 box199.2 := closed (t := data199) (by decide +kernel)

private def box200 : ℕ × ℕ := (15526174039823932009395632669320441923783022208378072376605666262559749526702244429824,16231909223437354666673648494045145028631198559157987384721908860402198942940222881792)
private def data200 : Tree :=
  .narrow [⟨0,6,true,32505856⟩]
   (.leaf [12352,12416,9088,5312,102404,102532,102660,102788,102916,103044,103172,102420,600090,354336,2780001793,2221739605,2968375637])
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok200 : Closed box200.1 box200.2 := closed (t := data200) (by decide +kernel)

private def box201 : ℕ × ℕ := (15526174039823932009395632669295203637844387101243351519224508535272146202566532726784,16231909223437354666673648494045145028631198559159355554944132787482316728722972377088)
private def data201 : Tree :=
  .narrow [⟨0,5,true,32505856⟩,⟨0,6,true,32505856⟩,⟨17,5,true,17268736⟩]
   (.leaf [1361984,1458304,455232,709504,10688516,10688644,5134596,10688900,5135110,10689028,10689348,10688532,62877722,37179424,205448771201,168383286801,139602022673,139736240405,210603200917])
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok201 : Closed box201.1 box201.2 := closed (t := data201) (by decide +kernel)

private def box202 : ℕ × ℕ := (15526174039823932009395632669295203637844387101241983349001966056238634130652611411968,16231909223437354666673648494045145028637074805519168374141927449247233740636161474560)
private def data202 : Tree :=
  .narrow [⟨15,3,true,51806208⟩]
   (.split 2
    (.split 4
     (.leaf [837696,1390720,2322436,7538756,6815876,784646,1538438,6816004,3045894,9861508,9861636,9861892,11827220,69570586,29882400,152766510593,215850644993,50420157957,325149593109,167989072341,82107048413,82107044317])
     (.narrow [⟨0,5,true,32505856⟩,⟨0,6,true,32505856⟩,⟨18,6,true,17268736⟩]
      (.leaf [12352,10368,57348,57412,114948,115076,96772,58116,58180,114708,675866,399392,2375546369,632518273,296973889,2557283861,3371028949])))
    (.narrow [⟨0,4,true,67043328⟩,⟨0,5,true,32505856⟩,⟨0,6,true,32505856⟩,⟨16,4,true,51806208⟩]
     (.leaf [8256,14464,4992,106500,106628,43270,22918,33028,106884,33542,107012,107268,106516,622618,368672,1840477697,759598597,1953304085,4176335125])))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok202 : Closed box202.1 box202.2 := closed (t := data202) (by decide +kernel)

private def box203 : ℕ × ℕ := (15526174039823932009395632669295203637844387101241983349001966056238559961996265422848,16231909223437354666565250881306372294665604857120932892602470928932360220407963992064)
private def data203 : Tree :=
  .split 2
   (.split 3
    (.split 4
     (.leaf [10304,10368,2624,5312,75780,57540,76100,76164,76356,105090,19204,58180,120852,714778,262176,1234695681,3920852481,3965290197,1506013685,497965533,1510588885])
     (.leaf [1779776,494784,7145476,2165060,3052102,2962118,8141188,8141316,7516802,8106756,37700,10420244,31684632,61298714,30576672,109615511041,193215706837,124034517461,97039939293,78557272541,14051754461,81034592733]))
    (.split 4
     (.narrow [⟨9,5,true,8634368⟩]
      (.leaf [14400,2176,10816,77828,61636,78084,78212,62020,111234,17156,62276,126996,651290,270368,2174219777,3316872705,3629745877,1640231413,539143917,423627281,497965533,1577697749,352333315]))
     (.leaf [1534016,717376,10471428,6330628,221830,7702916,8329732,6261378,10472196,12353556,10414104,70510618,23773216,253362697729,130018407937,10009931297,19270954513,380113893077,13170674133,2451366605,136472222173,16874310349,60969042397,50136747299,97582715155])))
   (.split 3
    (.split 4
     (.leaf [1775680,327808,113216,736128,218304,7462916,6111492,2234886,8345988,8346180,5108354,1528514,8346372,9787412,39028760,57571354,31342624,124287889109,128187217621,165172251093,50236922333,70291184093])
     (.leaf [1933376,674688,4679684,3045636,3965446,7008644,1737606,7008772,1499778,5821122,5374724,1635140,10110996,43059224,59473946,28608544,56922590737,122878602965,205097406165,11688913365,106877213149,124722463197]))
    (.split 4
     (.leaf [1658944,6272,815680,779136,6111236,8322,3207428,4581894,7786884,4573700,7694978,6871812,10743828,53395480,44288026,29247520,2080386773,86244177621,86050900437,105360928493,102917380573,77661178581,60083407377,45319457361,45319457301,144110934493])
     (.leaf [1714240,347008,9590788,1945860,1946118,11508100,11508228,9591556,11507732,15546392,64231450,40497184,164309235201,152549158545,52027658577,60677123793,3970073041,203022602705,34829512405,52024955309,16932407825,63787614685,10871647943])))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok203 : Closed box203.1 box203.2 := closed (t := data203) (by decide +kernel)

private def box204 : ℕ × ℕ := (15526174039823932009395632669295203637844387101241983349001966056238597046324447051776,16231909223437354666565250881306372294665604857120932892602470928932397304736145620992)
private def data204 : Tree :=
  .split 2
   (.split 3
    (.split 4
     (.leaf [8256,12416,5312,75780,49284,8454,14726,49476,29254,76164,76292,66178,39618,76548,118804,702490,266272,563607041,3987961345,494736901,3898181333,1438904821,1370380765,638173653])
     (.leaf [1511488,7352324,899334,1814918,303364,4565510,2790022,7352708,7352836,2456194,6269634,7082756,273220,10924052,25032728,64258074,27615264,124849223169,55057806849,49551316485,9942822421,253009704661,32900680149,52513134285,38923153117,123050449373,143580053981]))
    (.leaf [14400,6272,10816,86020,4358,12614,94468,4614,98692,4612,86788,155668,849946,51232,1972893185,4189287937,293410309,342691349,2087521941,2087521877,335556333,1986057709,490736209,2651439597,168411613,2350889235]))
   (.split 3
    (.split 4
     (.leaf [1579072,284800,430976,7172100,2218116,2498822,4249990,2760964,4413958,191110,7172484,6822404,88706,7963330,7172868,10020884,33038360,56877082,26939424,137598146053,1179513541,3776385301,98918477525,192276182741,44174969301,17808523981,99159284189,17274946065,138809334237])
     (.leaf [1747008,88960,11347972,858374,1442182,3625220,11348356,11348484,11154180,11347988,3911704,65036314,46315552,208399758849,47269615173,183150800405,323818557717,24027246165,23488114389,9543449129,7351313089]))
    (.leaf [18496,4224,6720,7040,116740,4228,4358,57604,117124,109060,117508,116756,639002,438304,1704457729,1437824513,95647361,293410437,216912149,3303920021,134229717,1886195413,268447469,557845009]))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok204 : Closed box204.1 box204.2 := closed (t := data204) (by decide +kernel)

private def box205 : ℕ × ℕ := (15526174039823932009395632669295203637844387101241983349001966056238559961996274057216,16231909223437354666565250881306372294665604857120932892602470928932397304736154255360)
private def data205 : Tree :=
  .narrow [⟨14,2,true,8634368⟩,⟨19,5,true,8634368⟩]
   (.split 1
    (.split 3
     (.split 4
      (.leaf [2050112,80000,346688,1137536,371904,6850564,3308102,2196102,6334916,6433348,7324290,7324420,1003662,10010644,49008664,58886170,23791648,223213369045,104826318557,117239351805,122839144925,16079427933,16919468307])
      (.leaf [2388032,723840,441536,6127620,2984066,2242818,4295302,7027076,6285828,6111874,2984642,6128388,444558,10993684,49350680,61210650,8818720,28346676737,19271251473,185702944469,110530571997,129989881341,19269196525,44775807709,5063088621,162975488477,154458038561]))
     (.leaf [1701952,1000000,62336,511168,6803460,2916546,8278276,8278404,2916930,2916994,6804228,13189140,52932632,56561690,118004119041,159058718225,42547541741,68661655277,23028990445,160930765309,273083951633,232567380461,230693708049]))
    (.split 3
     (.split 4
      (.leaf [2226240,225408,90688,1076096,6498308,973062,1634694,2611718,1385094,6498756,6498884,8762050,6499076,2502798,10145812,41373720,59676698,24404000,38815659521,53577848325,205093975765,127372635869,119520898557,167600757213])
      (.leaf [2156608,293760,261312,7233540,3018884,1583366,4374788,606726,115334,8712580,7354884,7234308,12034068,32432152,70793242,15231008,155450865153,22156932625,18278585861,3984397957,151542525589,159931133525,41540908757,61146825173,3760369245,108921395709,44523100653,138413644253,118756122913]))
     (.leaf [16448,10816,79876,8454,78084,80260,8708,80644,133140,352280,714778,75808,2241328641,162756225,561845829,74255893,3094154901,275582677,402665197,1815648765,957508177,1981323757,1785372945,308978001])))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok205 : Closed box205.1 box205.2 := closed (t := data205) (by decide +kernel)

private def box206 : ℕ × ℕ := (15526174039823932009504030282008738085871345696142948813517703781387172035494355042304,16231909223437354666673648494019906742692563452021898357118208654081009378234243874816)
private def data206 : Tree :=
  .leaf [1452096,372864,483904,11386884,11387140,11387268,11387396,11387652,11386900,66981914,39606304,275508622849,47474505281,207784628625,250390318801,122757698001]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok206 : Closed box206.1 box206.2 := closed (t := data206) (by decide +kernel)

private def box207 : ℕ × ℕ := (15526174039823932009395632669295203637850263347601796168199760718003402805253091262464,16231909223437354666673648494019906742698439698381711176316003315845852221491069714432)
private def data207 : Tree :=
  .narrow [⟨0,6,true,32505856⟩,⟨18,6,true,17268736⟩]
   (.split 0
    (.split 1
     (.split 2
      (.split 3
       (.split 4
        (.leaf [1402944,10995716,3082500,2591366,12865924,1946502,12444164,4344450,2325186,11772676,13058068,6303768,70101018,10854432,266046273025,40749354513,287641308885,296034535901,6616857053,37393627681,18007388885,23113417233,13852629485,24400701917,320686459169])
        (.narrow [⟨18,6,true,8634368⟩]
         (.leaf [18496,26692,57538,158084,203654,100868,88706,27460,18574,159764,393242,3249763841,6389616145,616697565,1496322525,3094004257,410059477,1221816981,2438132445,1907251693,3321647393,816002563,67120607,1345890783])))
       (.leaf [1574976,12357636,12169604,12169732,12358404,13189140,3473432,77580314,23906336,298996725249,281733721745,345226285397,33454408173,205997410593,8254401883,6850466075]))
      (.narrow [⟨16,4,true,60440576⟩]
       (.leaf [18496,2944,104452,108804,23046,131460,62342,131588,105220,131092,770074,2711090689,2027540177,2027539989,71132821,81383061,214618517,1296050581,1423560405,77740689,4328280361,778381789,134229463])))
     (.leaf [16448,120836,2116,20740,4742,123268,123396,123652,122900,8216,722970,346144,2979526145,2426629653,3373732117,134229725,1248266529,79454483]))
    (.narrow [⟨14,2,true,8634368⟩,⟨19,5,true,8634368⟩]
     (.leaf [2066496,35712,134336,13438980,2720004,13590916,13591044,13439748,13590548,11587608,79941658,359931573761,445348695633,6741813649,6741813525,445368973601,68585270619])))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok207 : Closed box207.1 box207.2 := closed (t := data207) (by decide +kernel)

private def box208 : ℕ × ℕ := (15526174039823932009395632669295203637844387101243351519224189983318677747779014918144,16231909223437354666673648494019906742698439698383079346538227242925970007273819209728)
private def data208 : Tree :=
  .narrow [⟨0,4,true,67043328⟩,⟨0,6,true,32505856⟩]
   (.leaf [2535488,2994752,3041284,15253764,15253892,3042052,15253524,13889560,71835674,10575904,282152400385,81364481537,16515927569,198120952081,99672248721,99672248657,99672248597,99656675053,298782652945,400170167791])
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok208 : Closed box208.1 box208.2 := closed (t := data208) (by decide +kernel)

private def box209 : ℕ × ℕ := (15526174039823932009395632669295203637844387101241983349001966056238634130652628680704,16231909223437354666673648494019906742698439698383079346538227242926044175930182467584)
private def data209 : Tree :=
  .narrow [⟨0,3,true,67043328⟩,⟨0,4,true,67043328⟩,⟨0,6,true,32505856⟩,⟨15,3,true,51806208⟩]
   (.leaf [1452096,372864,483904,11386884,11387140,11387268,11387396,11387652,11386900,66981914,39606304,275508622849,47474505217,250390318613,330526740757])
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok209 : Closed box209.1 box209.2 := closed (t := data209) (by decide +kernel)

private def box210 : ℕ × ℕ := (15526174039823932009395632669295203637832634608519621370161928878548787041229824000000,16231909223437354666673648494045145028625322312796806395301890271557460819869754589184)
private def data210 : Tree :=
  .split 0
   (.narrow [⟨2,2,false,15237120⟩,⟨2,4,false,15237120⟩]
    (.split 1
     (.split 3
      (.split 5
       (.split 6
        (.split 2
         (.narrow [⟨2,0,false,42156032⟩,⟨2,4,false,24887296⟩]
          (.leaf [8256,26752,9088,104452,75908,28868,18694,55686,104900,105028,62146,76548,29508,104468,610330,350240,2108913153,1826213381,2354267861,3101456853]))
         (.narrow [⟨14,0,true,44187648⟩,⟨2,4,false,22855680⟩]
          (.leaf [8256,26752,7040,104452,104580,22790,67974,88516,105028,31362,31426,105220,104468,612378,350240,1773368833,2228866565,2287967957,3102071253])))
        (.leaf [8256,34944,9088,114692,28804,86212,86406,86468,86596,86788,118804,696346,251936,699627073,1773368849,3161263749,888000901,2832846405,1089327557,229706229,287361525,967905755]))
       (.narrow [⟨11,4,false,17268736⟩]
        (.leaf [409664,3565696,344960,12947460,4065412,7106756,11868550,1776134,4045252,4829764,4829956,12947476,76159002,14415904,138876777985,106194761233,308312395269,161216473349,424269385285,86061943285,266047918555])))
      (.leaf [845888,2642048,187264,9957444,8974468,5374214,4245894,8974596,983558,9957828,3930886,9957956,9958148,10321940,60721178,29288480,22644225601,143842834113,19341627013,119803596485,193414893077,131414741269,118462730645,109671469397,30550118869,17678012893,26526927325]))
     (.narrow [⟨13,6,true,17268736⟩,⟨15,3,true,17268736⟩]
      (.leaf [12352,67712,65540,73796,65668,73924,233734,137236,811034,12162289925,4496305659]))))
   (.narrow [⟨14,2,true,17268736⟩,⟨19,5,true,17268736⟩,⟨2,4,false,15237120⟩]
    (.split 1
     (.leaf [759872,3137664,760704,11423748,8913092,9675142,2511366,375430,7651780,7651908,7652034,7652100,11423764,67203098,22839328,200885368321,307507088901,19079899397,321930507989,97258080725,42290760157,39996894717,123642909147])
     (.narrow [⟨13,6,true,17268736⟩,⟨15,3,true,17268736⟩]
      (.leaf [6208,63616,133124,133252,241926,139284,817178,12296507653,2483039739,2084085243]))))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok210 : Closed box210.1 box210.2 := closed (t := data210) (by decide +kernel)

private def box211 : ℕ × ℕ := (15526174039823932009395632669295203637844387101239247008557518202078472727743475679232,16231909223437354666565250881306372294665604857118196552158023074772310070483355877376)
private def data211 : Tree :=
  .narrow [⟨2,2,false,6602752⟩,⟨2,4,false,41140224⟩]
   (.leaf [796736,1681536,615424,7860228,6207620,1653254,7596420,9112132,8606338,926402,7861060,12531732,73713690,26423328,29219091969,492070729217,410645006037,40972190133,154778954205,17546504669,140061141463])
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok211 : Closed box211.1 box211.2 := closed (t := data211) (by decide +kernel)

private def box212 : ℕ × ℕ := (15526174039823932009395632669295203637844387101239247008557518202078472727743484313600,16231909223437354666565250881306372294665604857118196552158023074772310070483364511744)
private def data212 : Tree :=
  .split 1
   (.split 2
    (.narrow [⟨2,4,false,41140224⟩]
     (.leaf [12352,10368,3200,106500,63620,35012,8774,59780,47556,107076,33410,37570,107268,112660,657434,364576,1838675457,1706259969,2690221781,2900437461,234234333,234230237]))
    (.split 3
     (.split 4
      (.leaf [10304,14464,108548,108676,8454,27014,94660,109124,31362,31426,109316,108564,634906,374816,1771566593,968062465,886689285,2421786325,3235981781])
      (.leaf [1675328,6971396,7010436,2337286,8372612,9347652,5941890,1268418,9347844,10856468,18284568,63856666,35108896,168805529089,39488550401,117577002709,160533690069,187922155989,63048131037,63048126941]))
     (.split 4
      (.leaf [10304,14464,106500,106628,8454,27014,63876,45508,107076,31362,31426,107268,106516,630810,372768,1771566593,968062465,886689285,2421786325,3168872917])
      (.leaf [18496,86020,57476,14726,57604,29190,86404,15238,86596,43650,86788,102420,215064,600090,321568,1637348865,1360466197,1073753813,2156771029,84445653,79284701,703996381,703992285]))))
   (.split 2
    (.narrow [⟨2,4,false,41140224⟩]
     (.leaf [12352,8320,4736,110596,110724,29060,82372,111172,19074,47810,111364,110612,647194,376864,2576872961,766735873,2488895189,3303090645]))
    (.split 3
     (.split 4
      (.leaf [10304,20608,106500,106628,37126,16774,94660,107076,31362,31426,107268,106516,626714,370720,1167586817,1169389057,1226248453,2421786325,3168872917])
      (.leaf [16448,83972,47236,37382,2694,67972,78404,45698,23234,84740,108564,294936,602138,313376,1436022273,296254169,622268677,738209493,2358097621,419989973,1039540701,972427741,212037123]))
     (.leaf [6208,18560,90116,51332,14596,29190,43460,17158,88902,37444,43780,147476,827418,149536,4390614529,219425505,77819397,812453397,3236811029,2490175061,275582677,1039540701,74255891,141364747,3388350939])))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok212 : Closed box212.1 box212.2 := closed (t := data212) (by decide +kernel)

private def box213 : ℕ × ℕ := (15526174039823932009504030282008738085871345696140212473073255927227084801241565298688,16231909223437354666673648494019906742692563452019162016673760799920922143981454131200)
private def data213 : Tree :=
  .split 0
   (.narrow [⟨2,2,false,6602752⟩,⟨2,4,false,41140224⟩,⟨10,1,true,43171840⟩,⟨10,2,false,8634368⟩,⟨10,6,true,25903104⟩]
    (.leaf [14400,14464,13440,104452,104644,53572,92548,92740,10946,101124,7686,118804,655386,340000,2578675201,699627073,699627025,2498613637,2086242005,884351701,241228245,495675869,268447323,227240411,474704343]))
   (.leaf [1620032,1429632,498816,14989316,249990,6463620,1694020,233990,256646,3334596,3334660,5028484,10310404,14989332,68384794,21690400,143641507329,242291537473,118620353113,458964668037,86653129093,72760820213,253704413661,106989818115,164770550035])
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok213 : Closed box213.1 box213.2 := closed (t := data213) (by decide +kernel)

private def box214 : ℕ × ℕ := (15526174039823932009395632669320441923783022208375336036160899856446193837661936877568,16231909223437354666673648494045145028631198559155251044277142454288643253899915329536)
private def data214 : Tree :=
  .split 6
   (.split 0
    (.narrow [⟨2,2,false,6602752⟩,⟨2,4,false,41140224⟩]
     (.leaf [747584,1601664,400384,8202244,5853316,1198342,2351622,7012740,8202756,1199366,8203012,13182996,77541402,27572256,29957289473,458449188353,42038687377,398700908101,33224754901,233967413725,6272215517,158583187927]))
    (.narrow [⟨19,5,true,25903104⟩]
     (.leaf [1196096,1020032,11259908,10555524,705030,5630340,5630404,5630468,5630532,11260676,11712532,68902938,36466720,226988914177,51769472513,68211144337,216701668933,55908830917,9545044309,289992987093,19024716253,19024712157])))
   (.leaf [8256,149632,6784,200708,200836,201220,54534,200724,2511566337,5255892545,5714432453,5241638549,8421703723,1901253931,4697632059])
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok214 : Closed box214.1 box214.2 := closed (t := data214) (by decide +kernel)

private def box215 : ℕ × ℕ := (15526174039823932009395632669295203637850263347599059827755312863843315571000301518848,16231909223437354666565250881306372294671481103478009371355817736537152913740181716992)
private def data215 : Tree :=
  .split 1
   (.split 2
    (.split 3
     (.split 4
      (.leaf [10304,10368,2688,5248,75780,75972,57668,76164,18948,57924,105154,76612,120852,714778,262176,1234695681,3920852481,3965290197,1510592981,497969629,1506013655])
      (.narrow [⟨18,6,true,8634368⟩]
       (.leaf [2050112,80000,346752,1137664,371840,6334532,3308102,2196102,6850948,7324164,7324354,6433604,1003662,10010644,49008664,58886170,23791648,223213369045,104826318557,122839149021,16079432093,16919464229,117239355871])))
     (.split 4
      (.leaf [8256,12416,5248,75780,49348,49412,29254,76164,8966,15238,76292,39554,66242,76548,118804,702490,266272,563607041,3987961345,494736913,3898181333,638177749,1370384861,1438904791])
      (.narrow [⟨18,6,true,8634368⟩]
       (.leaf [2226240,225408,90752,1076224,6498372,2611718,1385094,6498692,973574,1635206,6498820,8761986,6499140,2502798,10145812,41373720,59676698,24404000,38815659521,53577848337,205093975765,127372635869,167600761309,119520898527]))))
    (.narrow [⟨16,4,true,60440576⟩]
     (.leaf [1759296,344192,113280,736256,218240,8345604,6111364,2236934,7465348,8346116,1528450,5104322,8346436,9789460,39004184,57585690,31348768,97912354517,154829436629,164836706773,70358297053,50236918237])))
   (.split 2
    (.narrow [⟨10,6,true,8634368⟩]
     (.split 3
      (.split 4
       (.leaf [14400,2176,10880,77828,77956,61764,78212,16900,62020,111298,62276,126996,651290,270368,2174219777,3316872705,352331297,423631365,3629745877,1577701845,497969629,539143899,1640231383])
       (.leaf [38976,27264,31744,116804,57476,49410,41606,78212,78340,51906,39310,116756,493592,477210,957512197,3463098629,1356376789,1619569373,432581085,78116355,354119939,69381851,3166087643,303606235]))
      (.leaf [1560640,1055360,10500100,9214084,8603908,1286662,47750,10805636,10805764,3795716,11882516,66588698,36519968,261415761409,32509228545,79955195585,16869299793,36863744517,260590865941,45582504341,201946157525,44120451549,10007251237,20037100249,43423148511])))
    (.narrow [⟨16,4,true,60440576⟩]
     (.leaf [1658944,6272,815744,779264,7786500,3207300,8514,4581894,6111620,6871556,7695042,4573956,10743828,53395480,44288026,29247520,105381894661,2080386773,86244177621,86050900437,77661182677,45319461525,144110938589,102917376477,105360928475])))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok215 : Closed box215.1 box215.2 := closed (t := data215) (by decide +kernel)

private def box216 : ℕ × ℕ := (15526174039823932009395632669295203637850263347599059827755312863843315571000310153216,16231909223437354666565250881306372294671481103478009371355817736537152913740190351360)
private def data216 : Tree :=
  .split 1
   (.split 2
    (.split 3
     (.split 4
      (.leaf [1779776,494720,8140804,2164932,3052102,2962118,7145860,8106500,37444,7516866,8141572,10420244,31684632,61298714,30576672,109615511041,193215706837,124034517461,97039939293,14051758557,81034596829,78557268445])
      (.narrow [⟨18,6,true,8634368⟩]
       (.leaf [2388032,723968,441472,7026692,2242754,2984258,4295302,6128004,6128132,2984578,6111938,6286084,444558,10993684,49350680,61210650,8818720,28346676737,19271251461,185702944469,110530571997,44775811805,162975492573,154458042627,19269200603,5063092699,129989881311])))
     (.split 4
      (.leaf [1511488,7352324,303236,4565510,2790022,7352708,899846,1815430,7082500,272964,6269570,2456258,7353092,10924052,25032728,64258074,27615264,124849223169,55057806849,49551316497,52513132249,9942822421,253009704661,32900680149,38923153117,143580058077,123050445277])
      (.narrow [⟨18,6,true,8634368⟩]
       (.leaf [2156608,293888,261248,8712196,4374660,3019012,606726,115334,7233924,1583878,7234052,7355140,12034068,32432152,70793242,15231008,155450865153,22170900049,22156932613,151542525461,159931133589,41540908757,61146825173,3760369309,138413648349,118756126979,44523104731,108921399775]))))
    (.narrow [⟨16,4,true,60440576⟩]
     (.leaf [1833024,666624,6858756,2943108,973190,2943236,3916294,6859140,6859268,5352066,1923778,6859524,9922580,42014744,58370074,27996192,11223430865,43165273605,46443357893,53956048597,210264788693,12962660821,123178963421,105602140637])))
   (.split 2
    (.split 3
     (.split 4
      (.leaf [1534016,717440,7702532,6330500,221830,10471812,10471940,6261442,8329988,12353556,10414104,70510618,23773216,253362697729,130018407937,16874314457,19270954501,380113893077,13170674133,60969046493,97582711077,2451362521,136472218077,10009931267,50136745251])
      (.narrow [⟨18,6,true,8634368⟩]
       (.leaf [16448,4736,5248,79876,41092,84356,84484,39684,133140,479256,616474,92192,1570240001,2165471749,1315614981,1822649877,402665181,907586013,845852931,413363731,107655435,546158299,840477147,1748543967])))
     (.leaf [16448,6784,81924,75908,6790,119172,119300,82692,118804,694298,442400,2912417281,565409473,409800213,284021141,2020413013,3169702357,201338589]))
    (.narrow [⟨16,4,true,60440576⟩]
     (.leaf [1714240,347136,11507716,1945732,1946118,9591172,9591300,11508484,11507732,15546392,64231450,40497184,164309235201,10871647985,179661139589,24915677509,33632251589,3970073029,230067474885,16932412037,34829512405,63787618781,52024955147])))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok216 : Closed box216.1 box216.2 := closed (t := data216) (by decide +kernel)

private def box217 : ℕ × ℕ := (15526174039823932009395632669320441923788898454735148855358694518211036680918762717184,16231909223437354666565250881331610580610116210614098398959199390904874023658651549696)
private def data217 : Tree :=
  .leaf [1452096,372864,483968,11386884,11387012,11387268,11387396,11387652,11386900,66981914,39606304,275508622849,47474505345,250390318789,122757697989,207784628565]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok217 : Closed box217.1 box217.2 := closed (t := data217) (by decide +kernel)

private def box218 : ℕ × ℕ := (15526174039823932009395632669295203637844387101240615178779742129158590513526225174528,16231909223437354666673648494045145028637074805516432033697161043133603882939490664448)
private def data218 : Tree :=
  .split 4
   (.leaf [837696,1390720,9861124,6815876,6816004,3045894,2322820,7539140,785158,1538950,9861636,9861892,11827220,69570586,29882400,152766510593,51635254785,164243928705,50420158161,152210050581,167989072149,172946689749,82107048413,82107044317])
   (.narrow [⟨0,5,true,32505856⟩,⟨0,6,true,32505856⟩,⟨18,6,true,17268736⟩]
    (.leaf [1452096,372864,483968,11386884,11387012,11387268,11387396,11387652,11386900,66981914,39606304,275508622849,47474505217,250390318613,330526740757]))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok218 : Closed box218.1 box218.2 := closed (t := data218) (by decide +kernel)

private def box219 : ℕ × ℕ := (15526174039823932009395632669295203637844387101239247008557836754031941182531010756608,16231909223437354666565250881306372294665604857118196552158341626725778525270890954752)
private def data219 : Tree :=
  .split 1
   (.split 2
    (.split 3
     (.split 4
      (.leaf [10304,18560,5120,106500,106628,8454,27014,94660,107076,31362,31426,107332,106516,632858,372768,899151361,1773368833,886689285,2421786325,3168872917])
      (.leaf [1949760,422016,846848,8927236,5030020,1030534,1597958,7965060,8927812,5268098,805570,8928068,9738260,35717144,57284634,33525792,33770032645,165626949333,68997199573,204498045397,43109804509,35934333405]))
     (.split 4
      (.leaf [8256,18560,96260,82052,47366,20870,33028,14854,96708,47878,21382,96836,57986,8898,97028,100372,595994,333856,429389313,1840477697,1561792789,2488895189,2363566549,358253021,358248925])
      (.leaf [16448,2176,7168,81924,26756,18822,55556,27142,82308,17158,50054,82436,41602,82692,96276,278552,565274,309280,964498961,1360466197,1207971541,1888335573,764111325,635070941])))
    (.narrow [⟨16,4,true,43171840⟩]
     (.leaf [3131456,495744,1168384,10944516,587844,11532420,15382918,2005380,4172356,6419074,4332226,4172548,11532308,66355226,16615456,227057825281,478634692101,70216853765,115906295509,252397816533,119357127125,5399800537,4323347155,232957575643])))
   (.split 2
    (.split 3
     (.split 4
      (.leaf [6208,28800,110596,108676,61702,37254,2566,63940,88644,60034,15042,88836,110612,645146,307232,1773368833,2769752325,2757330645,2363566549,211202549,769292763])
      (.leaf [2039872,163968,646144,7454724,3664004,2587014,3791366,4448644,104964,7350852,7404162,7455492,9662484,43546648,56836122,27998240,84769205765,150458085077,146038175445,48671263189,17542330837,98944379357,97607379421]))
     (.leaf [10304,16512,5120,126980,16390,59524,61700,16902,76228,66310,39428,27204,62212,126996,686106,264224,1706260097,1639151169,346403553,2825719317,2834157845,888000981,81382915,275582539,2180391387]))
    (.narrow [⟨16,4,true,43171840⟩]
     (.leaf [43072,2176,19456,137220,137348,205190,14916,45698,92866,41732,137236,426010,53280,3383981569,5245201925,488050949,2715818501,104675781,3087019733,2684366325,1448774361,67120675,2227474699,1775925723])))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok219 : Closed box219.1 box219.2 := closed (t := data219) (by decide +kernel)

private def box220 : ℕ × ℕ := (15526174039823932009395632669295203637844387101239247008557836754031941182531019390976,16231909223437354666565250881306372294665604857118196552158341626725778525270899589120)
private def data220 : Tree :=
  .narrow [⟨14,2,true,25903104⟩]
   (.split 1
    (.leaf [2777152,656384,11063300,2054,11063428,16353670,2136452,2855492,4295298,2898626,2865924,11063316,22032408,63871002,11491360,36316902917,610503609861,45118138629,228976679637,100260654581,6750784217,346254851,262287354331])
    (.leaf [22592,124932,125060,84230,137606,4356,14724,10756,4676,51906,35588,124948,712730,73760,1102280193,134229745,5110984197,4447473925,1543515861,1140862453,482644235,3052806619]))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok220 : Closed box220.1 box220.2 := closed (t := data220) (by decide +kernel)

private def box221 : ℕ × ℕ := (15526174039823932009504030282008738085871345696140212473073574479180553256029100376064,16231909223437354666673648494019906742692563452019162016674079351874390598768989208576)
private def data221 : Tree :=
  .leaf [12352,12416,5120,9344,102404,102532,102660,102788,102916,103044,103172,102420,600090,354336,2780001793,2221739653,2968375685]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok221 : Closed box221.1 box221.2 := closed (t := data221) (by decide +kernel)

private def box222 : ℕ × ℕ := (15526174039823932009395632669320441923783022208375336036161218408399662292449471954944,16231909223437354666673648494045145028631198559155251044277461006242111708687450406912)
private def data222 : Tree :=
  .narrow [⟨0,6,true,32505856⟩]
   (.leaf [12352,8320,102404,102532,102660,102788,102980,103044,103172,102420,602138,356384,2509764097,431191681,2288848469,2968375637])
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok222 : Closed box222.1 box222.2 := closed (t := data222) (by decide +kernel)

private def box223 : ℕ × ℕ := (15526174039823932009395632669295203637844387101240615178780060681112058968313760251904,16231909223437354666673648494045145028631198559156619214499684933322229494470199902208)
private def data223 : Tree :=
  .narrow [⟨0,5,true,32505856⟩,⟨0,6,true,32505856⟩]
   (.leaf [8256,14464,5120,106500,32900,33030,106756,106884,43782,23430,107012,107268,106516,622618,368672,1840477825,759598609,1953304085,4176335125])
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok223 : Closed box223.1 box223.2 := closed (t := data223) (by decide +kernel)

private def box224 : ℕ × ℕ := (15526174039823932009395632669295203637844387101239247008557518202078546896399838937088,16231909223437354666673648494045145028637074805516432033697479595087146506383388999680)
private def data224 : Tree :=
  .narrow [⟨13,6,true,17268736⟩,⟨15,3,true,17268736⟩]
   (.leaf [1364032,1781888,3295872,15147012,15147140,10692870,15147028,89096218,236922828289,194220199429,813643452677,496337169915])
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok224 : Closed box224.1 box224.2 := closed (t := data224) (by decide +kernel)

private def box225 : ℕ × ℕ := (15526174039823932009395632669295203637844387101239247008557518202078472727743492947968,16231909223437354666673648494019906742692563452019162016673760799920922143981471399936)
private def data225 : Tree :=
  .split 6
   (.split 0
    (.split 1
     (.split 2
      (.split 3
       (.split 4
        (.leaf [12352,12416,104452,108676,4358,12678,108996,109124,10882,56002,109316,108564,641050,378912,2107110913,968062465,416927237,2421786325,3235981781])
        (.leaf [18496,106500,65668,10630,16902,31366,55684,51652,107076,29314,29378,107268,106516,59416,618522,399392,2375546369,282709509,1418573525,2567473621,872937181,551627229,83898883]))
       (.split 4
        (.leaf [10304,12416,102404,92292,6406,18822,92420,10758,2694,102852,102980,4738,56002,103172,102420,604186,358432,1972893185,833844737,618253829,2354677461,2699110869,347720157])
        (.leaf [1564736,10502148,4776068,389382,905606,4536580,4700678,2916998,9875844,625092,8331780,2171460,772738,4938434,10502916,10502164,61771802,39440416,207997105665,61634475521,41440169689,37528129029,187108800213,148730579413,154029599197])))
      (.leaf [1626176,12394500,8841348,17463686,137474,3553798,3072388,3416644,2398850,2419394,3425028,12394516,72108058,13346848,182631757313,49000478213,768343657989,15523129605,153277881045,116540889565,4536478425,208473603,289734879707]))
     (.split 2
      (.leaf [1722432,813184,13514756,11495556,1712386,1210820,1210948,11342530,4991748,3807374,13514772,22827032,56645658,17721376,29286200833,125387896321,153512764121,71481650693,239865368837,190799787733,56175986397,56453310941,78355945949,104764083715,22551015131,256791421403])
      (.leaf [22592,133124,22660,78086,135558,2694,18820,20996,53954,31492,133140,774170,84000,1437824513,67120889,5178093061,4648800517,1677733589,1006644725,281317643,3388350939])))
    (.narrow [⟨14,2,true,8634368⟩,⟨19,5,true,8634368⟩]
     (.leaf [1689664,676736,253120,10821636,4616324,8417670,2968198,5939652,5939716,7791298,6204164,5224590,10821652,17592344,63287322,22542368,56735528449,241203531269,69277329669,84100124373,92677353181,127717455581,110344309213,4515224285,39258697213,6656659715,151296287195])))
   (.leaf [16448,10368,9344,110596,20486,110724,26886,102852,102916,78468,54020,28166,110612,606234,383008,2176022081,201338489,2087521925,485347717,2565722517,1089327573,686674179])
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok225 : Closed box225.1 box225.2 := closed (t := data225) (by decide +kernel)

private def box226 : ℕ × ℕ := (15526174039823932009395632669295203637850263347599059827755312863843315571000318787584,16231909223437354666673648494019906742698439698378974835871555461685764987238297239552)
private def data226 : Tree :=
  .narrow [⟨0,6,true,32505856⟩,⟨18,6,true,17268736⟩]
   (.split 0
    (.split 1
     (.split 2
      (.split 3
       (.split 4
        (.leaf [1402944,12865540,3082372,1945990,2591366,10996100,11772420,2325122,4344514,12444420,13058068,6303768,70101018,10854432,266046273025,40749354501,23113421317,287641308885,18007392981,296034535901,24400706013,6616852957,37393631747,320686463235,13852633563])
        (.narrow [⟨18,6,true,8634368⟩]
         (.leaf [2005056,1027072,5248,14764036,55428,12654980,12655108,299714,14828292,14827540,32428056,48738330,177596790273,267855454853,11690234325,37325246173,372876775901,73927272925,16178594085,214357709315,455972178179,27817625867])))
       (.leaf [16448,120836,20612,4742,121220,121348,123652,122900,14360,725018,346144,2979526145,2426629653,3373732181,134229725,107522525,1315379459]))
      (.narrow [⟨16,4,true,60440576⟩]
       (.leaf [16448,133124,98436,129414,35334,67972,68100,86788,133140,780314,1167586817,1102280193,7463357957,624961797,272459461,205350549,406677077,1181039069,2851889419,1571711451])))
     (.leaf [1550400,12161028,12161412,12161540,12161796,13180948,3844120,77531162,24285216,294231995905,25117004229,200599105173,33371394389,79803150037,289056166357,12858206685,4536604931,8294701443,199085201675,25133885915]))
    (.narrow [⟨14,2,true,8634368⟩,⟨19,5,true,8634368⟩]
     (.leaf [18496,143364,74118,2694,108932,109060,111364,145428,821274,2979526145,1490669061,1765812485,4309241477,272459349,293120733,402664957,607689213,208327299,972841219,3791413515])))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok226 : Closed box226.1 box226.2 := closed (t := data226) (by decide +kernel)

private def box227 : ℕ × ℕ := (15526174039823932009395632669295203637844387101240615178779742129158590513526242443264,16231909223437354666673648494019906742698439698380343006093779388765882773021046734848)
private def data227 : Tree :=
  .narrow [⟨0,4,true,67043328⟩,⟨0,6,true,32505856⟩]
   (.leaf [10304,8320,81924,61572,123268,123396,82692,122900,718874,426016,1972893185,1437824513,2691501589,3572355349])
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok227 : Closed box227.1 box227.2 := closed (t := data227) (by decide +kernel)

private def box228 : ℕ × ℕ := (15526174039823932009395632669295203637844387101239247008557518202078546896399856205824,16231909223437354666673648494019906742698439698380343006093779388765956941677409992704)
private def data228 : Tree :=
  .narrow [⟨0,3,true,32505856⟩,⟨0,4,true,67043328⟩,⟨0,6,true,32505856⟩,⟨13,6,true,17268736⟩,⟨15,3,true,17268736⟩]
   (.leaf [2412608,673920,139904,15200260,1099908,7238020,7238148,3728132,15200276,64475162,39925792,180348253697,215582209601,138982469369,382594780677,81552855429,229527900485,122003926525,104973848835,99999354387])
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok228 : Closed box228.1 box228.2 := closed (t := data228) (by decide +kernel)

private def top : Tree :=
  .narrow [⟨13,1,true,69074944⟩,⟨13,6,true,69074944⟩,⟨14,0,true,69074944⟩,⟨14,2,true,69074944⟩,⟨15,3,true,69074944⟩,⟨16,4,true,69074944⟩,⟨17,5,true,69074944⟩]
   (.split 0
    (.narrow [⟨8,6,true,34537472⟩]
     (.split 1
      (.split 2
       (.narrow [⟨2,4,false,32505856⟩]
        (.split 3
         (.split 5
          (.split 4
           (.narrow [⟨2,0,false,16252928⟩,⟨2,2,false,16252928⟩]
            (.split 1
             (.split 3
              (.split 5
               (.known 0)
               (.split 6
                (.known 1)
                (.narrow [⟨8,0,false,17268736⟩]
                 (.split 2
                  (.known 2)
                  (.narrow [⟨16,4,true,43679744⟩,⟨2,0,false,23363584⟩]
                   (.split 1
                    (.known 3)
                    (.known 4)))))))
              (.split 5
               (.known 5)
               (.known 6)))
             (.split 3
              (.split 5
               (.known 7)
               (.known 8))
              (.known 9))))
           (.narrow [⟨16,2,true,18284544⟩,⟨18,6,true,18284544⟩,⟨2,0,false,14221312⟩]
            (.split 1
             (.split 3
              (.known 10)
              (.known 11))
             (.split 3
              (.known 12)
              (.known 13)))))
          (.narrow [⟨11,4,false,34537472⟩]
           (.split 0
            (.known 14)
            (.narrow [⟨19,5,true,51806208⟩]
             (.split 1
              (.split 2
               (.known 15)
               (.known 16))
              (.known 17))))))
         (.narrow [⟨17,5,true,34537472⟩]
          (.split 4
           (.known 18)
           (.known 19)))))
       (.narrow [⟨16,4,true,34537472⟩,⟨11,5,true,34537472⟩]
        (.split 3
         (.split 0
          (.known 20)
          (.narrow [⟨14,2,true,51806208⟩,⟨2,4,false,15237120⟩]
           (.split 1
            (.split 3
             (.split 5
              (.known 21)
              (.narrow [⟨11,4,false,17268736⟩]
               (.split 6
                (.known 22)
                (.known 23))))
             (.known 24))
            (.split 3
             (.known 25)
             (.known 26)))))
         (.known 27))))
      (.narrow [⟨15,3,true,34537472⟩]
       (.split 2
        (.narrow [⟨2,4,false,32505856⟩]
         (.split 5
          (.split 4
           (.known 28)
           (.known 29))
          (.known 30)))
        (.known 31)))))
    (.narrow [⟨14,2,true,34537472⟩,⟨19,5,true,34537472⟩]
     (.split 1
      (.split 3
       (.split 4
        (.split 6
         (.split 0
          (.narrow [⟨2,2,false,15237120⟩,⟨2,4,false,15237120⟩]
           (.split 1
            (.split 3
             (.split 5
              (.known 32)
              (.narrow [⟨11,4,false,17268736⟩]
               (.split 6
                (.known 33)
                (.split 2
                 (.known 34)
                 (.known 35)))))
             (.split 5
              (.known 36)
              (.known 37)))
            (.split 3
             (.known 38)
             (.known 39))))
          (.narrow [⟨14,2,true,17268736⟩,⟨19,5,true,17268736⟩,⟨2,4,false,15237120⟩]
           (.split 1
            (.split 3
             (.known 40)
             (.known 41))
            (.split 3
             (.known 42)
             (.known 43)))))
         (.split 0
          (.narrow [⟨2,2,false,15237120⟩,⟨2,4,false,15237120⟩,⟨8,6,true,51806208⟩]
           (.split 1
            (.split 3
             (.known 44)
             (.known 45))
            (.known 46)))
          (.known 47)))
        (.narrow [⟨18,6,true,34537472⟩]
         (.split 0
          (.split 1
           (.split 2
            (.split 3
             (.split 4
              (.split 5
               (.split 6
                (.known 48)
                (.split 0
                 (.known 49)
                 (.known 50)))
               (.split 6
                (.known 51)
                (.split 0
                 (.known 52)
                 (.known 53))))
              (.narrow [⟨18,6,true,17268736⟩]
               (.split 5
                (.split 0
                 (.known 54)
                 (.split 1
                  (.known 55)
                  (.known 56)))
                (.split 0
                 (.known 57)
                 (.narrow [⟨19,5,true,25903104⟩]
                  (.split 1
                   (.known 58)
                   (.known 59)))))))
             (.split 4
              (.split 5
               (.split 6
                (.split 0
                 (.known 60)
                 (.split 1
                  (.known 61)
                  (.known 62)))
                (.split 0
                 (.known 63)
                 (.split 1
                  (.known 64)
                  (.known 65))))
               (.split 6
                (.split 0
                 (.known 66)
                 (.known 67))
                (.known 68)))
              (.narrow [⟨18,6,true,17268736⟩]
               (.split 5
                (.split 0
                 (.known 69)
                 (.split 1
                  (.known 70)
                  (.known 71)))
                (.split 0
                 (.known 72)
                 (.known 73))))))
            (.narrow [⟨16,4,true,51806208⟩]
             (.split 3
              (.split 5
               (.split 6
                (.split 0
                 (.known 74)
                 (.narrow [⟨14,2,true,25903104⟩]
                  (.split 1
                   (.known 75)
                   (.split 3
                    (.known 76)
                    (.known 77)))))
                (.split 0
                 (.split 1
                  (.split 2
                   (.known 78)
                   (.known 79))
                  (.split 2
                   (.known 80)
                   (.known 81)))
                 (.narrow [⟨14,2,true,25903104⟩]
                  (.split 1
                   (.split 3
                    (.known 82)
                    (.known 83))
                   (.split 3
                    (.known 84)
                    (.known 85))))))
               (.split 6
                (.split 0
                 (.split 1
                  (.split 2
                   (.known 86)
                   (.narrow [⟨16,4,true,43171840⟩]
                    (.split 3
                     (.known 87)
                     (.known 88))))
                  (.split 2
                   (.split 3
                    (.known 89)
                    (.known 90))
                   (.known 91)))
                 (.narrow [⟨14,2,true,25903104⟩,⟨19,5,true,25903104⟩]
                  (.split 1
                   (.split 3
                    (.known 92)
                    (.known 93))
                   (.known 94))))
                (.split 0
                 (.split 1
                  (.split 2
                   (.split 3
                    (.known 95)
                    (.known 96))
                   (.narrow [⟨16,4,true,43171840⟩]
                    (.split 3
                     (.known 97)
                     (.known 98))))
                  (.split 2
                   (.known 99)
                   (.known 100)))
                 (.narrow [⟨14,2,true,25903104⟩,⟨19,5,true,25903104⟩]
                  (.split 1
                   (.split 3
                    (.known 101)
                    (.known 102))
                   (.known 103))))))
              (.split 5
               (.split 6
                (.split 0
                 (.split 1
                  (.known 104)
                  (.known 105))
                 (.narrow [⟨14,2,true,25903104⟩]
                  (.split 1
                   (.known 106)
                   (.known 107))))
                (.split 0
                 (.split 1
                  (.known 108)
                  (.known 109))
                 (.known 110)))
               (.split 6
                (.split 0
                 (.split 1
                  (.split 2
                   (.known 111)
                   (.known 112))
                  (.known 113))
                 (.known 114))
                (.known 115))))))
           (.split 2
            (.split 3
             (.split 4
              (.split 5
               (.split 6
                (.split 0
                 (.known 116)
                 (.split 1
                  (.known 117)
                  (.known 118)))
                (.split 0
                 (.known 119)
                 (.known 120)))
               (.split 6
                (.split 0
                 (.known 121)
                 (.narrow [⟨19,5,true,25903104⟩]
                  (.split 1
                   (.known 122)
                   (.known 123))))
                (.known 124)))
              (.narrow [⟨18,6,true,17268736⟩]
               (.split 5
                (.split 0
                 (.known 125)
                 (.split 1
                  (.known 126)
                  (.known 127)))
                (.split 0
                 (.split 1
                  (.known 128)
                  (.known 129))
                 (.narrow [⟨19,5,true,25903104⟩]
                  (.split 1
                   (.known 130)
                   (.known 131)))))))
             (.split 4
              (.split 5
               (.split 6
                (.split 0
                 (.known 132)
                 (.known 133))
                (.known 134))
               (.known 135))
              (.narrow [⟨18,6,true,17268736⟩]
               (.split 5
                (.split 0
                 (.known 136)
                 (.known 137))
                (.known 138)))))
            (.narrow [⟨16,4,true,51806208⟩]
             (.split 3
              (.split 5
               (.split 6
                (.split 0
                 (.split 1
                  (.known 139)
                  (.known 140))
                 (.narrow [⟨14,2,true,25903104⟩]
                  (.split 1
                   (.known 141)
                   (.known 142))))
                (.split 0
                 (.split 1
                  (.split 2
                   (.known 143)
                   (.known 144))
                  (.known 145))
                 (.known 146)))
               (.split 6
                (.split 0
                 (.split 1
                  (.split 2
                   (.known 147)
                   (.known 148))
                  (.known 149))
                 (.known 150))
                (.known 151)))
              (.split 5
               (.split 6
                (.split 0
                 (.known 152)
                 (.known 153))
                (.known 154))
               (.known 155))))))
          (.narrow [⟨14,2,true,17268736⟩,⟨19,5,true,17268736⟩]
           (.split 1
            (.split 3
             (.split 4
              (.split 6
               (.split 0
                (.known 156)
                (.known 157))
               (.split 0
                (.split 1
                 (.known 158)
                 (.known 159))
                (.known 160)))
              (.narrow [⟨18,6,true,17268736⟩]
               (.split 0
                (.known 161)
                (.known 162))))
             (.split 4
              (.split 6
               (.split 0
                (.split 1
                 (.split 2
                  (.known 163)
                  (.known 164))
                 (.known 165))
                (.known 166))
               (.split 0
                (.split 1
                 (.split 2
                  (.known 167)
                  (.known 168))
                 (.known 169))
                (.known 170)))
              (.narrow [⟨18,6,true,17268736⟩]
               (.split 0
                (.split 1
                 (.known 171)
                 (.known 172))
                (.known 173)))))
            (.split 3
             (.split 4
              (.split 6
               (.split 0
                (.split 1
                 (.known 174)
                 (.known 175))
                (.known 176))
               (.split 0
                (.split 1
                 (.known 177)
                 (.known 178))
                (.known 179)))
              (.narrow [⟨18,6,true,17268736⟩]
               (.split 0
                (.split 1
                 (.known 180)
                 (.known 181))
                (.known 182))))
             (.split 4
              (.split 6
               (.split 0
                (.split 1
                 (.known 183)
                 (.known 184))
                (.known 185))
               (.known 186))
              (.known 187))))))))
       (.split 4
        (.split 6
         (.split 0
          (.known 188)
          (.known 189))
         (.known 190))
        (.narrow [⟨0,6,true,67043328⟩,⟨18,6,true,34537472⟩]
         (.split 0
          (.split 1
           (.split 2
            (.split 3
             (.split 4
              (.split 5
               (.split 6
                (.split 0
                 (.known 191)
                 (.known 192))
                (.known 193))
               (.known 194))
              (.narrow [⟨18,6,true,17268736⟩]
               (.split 5
                (.known 195)
                (.known 196))))
             (.known 197))
            (.narrow [⟨16,4,true,51806208⟩]
             (.split 3
              (.split 5
               (.split 6
                (.known 198)
                (.known 199))
               (.known 200))
              (.known 201))))
           (.known 202))
          (.narrow [⟨14,2,true,17268736⟩,⟨19,5,true,17268736⟩]
           (.split 1
            (.split 3
             (.split 4
              (.split 6
               (.split 0
                (.split 1
                 (.known 203)
                 (.known 204))
                (.known 205))
               (.known 206))
              (.known 207))
             (.known 208))
            (.known 209)))))))
      (.narrow [⟨13,6,true,34537472⟩,⟨15,3,true,34537472⟩]
       (.split 4
        (.known 210)
        (.split 0
         (.split 1
          (.split 2
           (.split 3
            (.split 4
             (.split 5
              (.split 6
               (.split 0
                (.known 211)
                (.known 212))
               (.known 213))
              (.known 214))
             (.narrow [⟨18,6,true,17268736⟩]
              (.split 5
               (.split 0
                (.known 215)
                (.known 216))
               (.known 217))))
            (.known 218))
           (.narrow [⟨16,4,true,51806208⟩]
            (.split 3
             (.split 5
              (.split 6
               (.split 0
                (.known 219)
                (.known 220))
               (.known 221))
              (.known 222))
             (.known 223))))
          (.known 224))
         (.narrow [⟨14,2,true,17268736⟩,⟨19,5,true,17268736⟩]
          (.split 1
           (.split 3
            (.split 4
             (.known 225)
             (.known 226))
            (.known 227))
           (.known 228)))))))))

private def boxes : List (ℕ × ℕ) :=
  [box0,box1,box2,box3,box4,box5,box6,box7,box8,box9,box10,box11,box12,box13,box14,box15,box16,box17,box18,box19,box20,box21,box22,box23,box24,box25,box26,box27,box28,box29,box30,box31,box32,box33,box34,box35,box36,box37,box38,box39,box40,box41,box42,box43,box44,box45,box46,box47,box48,box49,box50,box51,box52,box53,box54,box55,box56,box57,box58,box59,box60,box61,box62,box63,box64,box65,box66,box67,box68,box69,box70,box71,box72,box73,box74,box75,box76,box77,box78,box79,box80,box81,box82,box83,box84,box85,box86,box87,box88,box89,box90,box91,box92,box93,box94,box95,box96,box97,box98,box99,box100,box101,box102,box103,box104,box105,box106,box107,box108,box109,box110,box111,box112,box113,box114,box115,box116,box117,box118,box119,box120,box121,box122,box123,box124,box125,box126,box127,box128,box129,box130,box131,box132,box133,box134,box135,box136,box137,box138,box139,box140,box141,box142,box143,box144,box145,box146,box147,box148,box149,box150,box151,box152,box153,box154,box155,box156,box157,box158,box159,box160,box161,box162,box163,box164,box165,box166,box167,box168,box169,box170,box171,box172,box173,box174,box175,box176,box177,box178,box179,box180,box181,box182,box183,box184,box185,box186,box187,box188,box189,box190,box191,box192,box193,box194,box195,box196,box197,box198,box199,box200,box201,box202,box203,box204,box205,box206,box207,box208,box209,box210,box211,box212,box213,box214,box215,box216,box217,box218,box219,box220,box221,box222,box223,box224,box225,box226,box227,box228]

private lemma boxes_closed : AllClosed boxes :=
  ⟨ok0,ok1,ok2,ok3,ok4,ok5,ok6,ok7,ok8,ok9,ok10,ok11,ok12,ok13,ok14,ok15,ok16,ok17,ok18,ok19,ok20,ok21,ok22,ok23,ok24,ok25,ok26,ok27,ok28,ok29,ok30,ok31,ok32,ok33,ok34,ok35,ok36,ok37,ok38,ok39,ok40,ok41,ok42,ok43,ok44,ok45,ok46,ok47,ok48,ok49,ok50,ok51,ok52,ok53,ok54,ok55,ok56,ok57,ok58,ok59,ok60,ok61,ok62,ok63,ok64,ok65,ok66,ok67,ok68,ok69,ok70,ok71,ok72,ok73,ok74,ok75,ok76,ok77,ok78,ok79,ok80,ok81,ok82,ok83,ok84,ok85,ok86,ok87,ok88,ok89,ok90,ok91,ok92,ok93,ok94,ok95,ok96,ok97,ok98,ok99,ok100,ok101,ok102,ok103,ok104,ok105,ok106,ok107,ok108,ok109,ok110,ok111,ok112,ok113,ok114,ok115,ok116,ok117,ok118,ok119,ok120,ok121,ok122,ok123,ok124,ok125,ok126,ok127,ok128,ok129,ok130,ok131,ok132,ok133,ok134,ok135,ok136,ok137,ok138,ok139,ok140,ok141,ok142,ok143,ok144,ok145,ok146,ok147,ok148,ok149,ok150,ok151,ok152,ok153,ok154,ok155,ok156,ok157,ok158,ok159,ok160,ok161,ok162,ok163,ok164,ok165,ok166,ok167,ok168,ok169,ok170,ok171,ok172,ok173,ok174,ok175,ok176,ok177,ok178,ok179,ok180,ok181,ok182,ok183,ok184,ok185,ok186,ok187,ok188,ok189,ok190,ok191,ok192,ok193,ok194,ok195,ok196,ok197,ok198,ok199,ok200,ok201,ok202,ok203,ok204,ok205,ok206,ok207,ok208,ok209,ok210,ok211,ok212,ok213,ok214,ok215,ok216,ok217,ok218,ok219,ok220,ok221,ok222,ok223,ok224,ok225,ok226,ok227,ok228,trivial⟩

/-- Masses times `D` and edge counts times `D^2`. -/
private def scaled (v : Point) (i : ℕ) : ℚ :=
  if h : i<31 then (if i<9 then 406323200 else 406323200^2)*v ⟨i,h⟩ else 0

private lemma index (j : Fin 7) : (j.val+1)%7 = (j+1).val ∧ (j.val+6)%7 = (j-1).val ∧
    (j.val+2)%7 = (j+2).val ∧ (j.val+4)%7 = (j+4).val := by
  revert j; decide

section Scale

variable (v : Point)

private lemma sm (j : Fin 7) : scaled v j.val = 406323200*v (mi j) := by
  simp only [scaled,mi,show j.val<31 by omega,show j.val<9 by omega,dif_pos,if_pos]
private lemma sc (j : Fin 7) : scaled v (9+j.val) = 406323200^2*v (ci j) := by
  simp only [scaled,ci,show 9+j.val<31 by omega,show ¬9+j.val<9 by omega,dif_pos,if_neg,not_false_iff]
private lemma sl (j : Fin 7) : scaled v (16+2*j.val) = 406323200^2*v (li j) := by
  simp only [scaled,li,show 16+2*j.val<31 by omega,show ¬16+2*j.val<9 by omega,dif_pos,if_neg,not_false_iff]
private lemma sr (j : Fin 7) : scaled v (17+2*j.val) = 406323200^2*v (ri j) := by
  simp only [scaled,ri,show 17+2*j.val<31 by omega,show ¬17+2*j.val<9 by omega,dif_pos,if_neg,not_false_iff]
private lemma sl' (j : Fin 7) : scaled v (16+(2*j.val+0)) = 406323200^2*v (li j) := sl v j
private lemma sr' (j : Fin 7) : scaled v (16+(2*j.val+1)) = 406323200^2*v (ri j) := by
  rw [show 16+(2*j.val+1) = 17+2*j.val by omega]; exact sr v j
private lemma s7 : scaled v 7 = 406323200*v 7 := rfl
private lemma s8 : scaled v 8 = 406323200*v 8 := rfl
private lemma s30 : scaled v 30 = 406323200^2*v 30 := rfl
private lemma s0 : scaled v 0 = 406323200*v (mi 0) := rfl

private lemma sQ9 (w : ℕ → ℚ) : Q9 (fun i => w i*scaled v i) =
    406323200*((∑ j : Fin 7,w j.val*v (mi j))+w 7*v 7+w 8*v 8) := by
  unfold Q9
  rw [Q7_eq]
  simp only [sm,s7,s8]
  have : (∑ j : Fin 7,w j.val*(406323200*v (mi j))) = 406323200*∑ j : Fin 7,w j.val*v (mi j) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
  rw [this]
  ring

private lemma evT (j : Fin 7) : ev (T j) v = v (mi j)+v (mi (j+2))+v (mi (j+4)) := by
  simp only [T,ev_cat,S,ev_V]

private lemma evQN (j : Fin 7) : ev (QN j) v = v (mi (j+1))+v (mi (j-1)) := by
  simp only [QN,ev_cat,S,ev_V]

variable {v}

private lemma geo_scaled (hv : Model v) (r : ℕ) :
    Q9 (fun i => (bit (geoP r) i:ℚ)*scaled v i)+geoB r ≤
      Q9 (fun i => (bit (geoN r) i:ℚ)*scaled v i)+geoA r := by
  by_cases hr : r<20
  · have h := hv.geo r
    simp only [sQ9,Fin.sum_univ_seven]
    interval_cases r
    · rw [show geoP 0 = 511 by decide +kernel,show geoN 0 = 0 by decide +kernel,
        show geoA 0 = 406323200 by decide +kernel,show geoB 0 = 0 by decide +kernel]
      simp only [geom,Holds,ev_cat,SM,ev_flatFn,Fin.sum_univ_seven,S,A,B,ev_V] at h
      change v (mi 0)+v (mi 1)+v (mi 2)+v (mi 3)+v (mi 4)+v (mi 5)+v (mi 6)+v 7+v 8 ≤ 1 at h
      norm_num [bit,ndiv,nmod,npow]
      linarith only [h]
    · rw [show geoP 1 = 0 by decide +kernel,show geoN 1 = 511 by decide +kernel,
        show geoA 1 = 0 by decide +kernel,show geoB 1 = 406323200 by decide +kernel]
      simp only [geom,Holds,ev_cat,SM,ev_times,ev_flatFn,Fin.sum_univ_seven,S,A,B,ev_V] at h
      change -1*(v (mi 0)+v (mi 1)+v (mi 2)+v (mi 3)+v (mi 4)+v (mi 5)+v (mi 6)+v 7+v 8) ≤ -1 at h
      norm_num [bit,ndiv,nmod,npow]
      linarith only [h]
    · rw [show geoP 2 = 128 by decide +kernel,show geoN 2 = 21 by decide +kernel,
        show geoA 2 = 0 by decide +kernel,show geoB 2 = 0 by decide +kernel]
      simp only [geom,Holds,ev_cat,A,K,evT,ev_times,ev_V] at h
      change v 7+-1*(v (mi 0)+v (mi 2)+v (mi 4)) ≤ 0 at h
      norm_num [bit,ndiv,nmod,npow]
      linarith only [h]
    · rw [show geoP 3 = 21 by decide +kernel,show geoN 3 = 256 by decide +kernel,
        show geoA 3 = 0 by decide +kernel,show geoB 3 = 0 by decide +kernel]
      simp only [geom,Holds,ev_cat,B,K,evT,ev_times,ev_V] at h
      change (v (mi 0)+v (mi 2)+v (mi 4))+-1*v 8 ≤ 0 at h
      norm_num [bit,ndiv,nmod,npow]
      linarith only [h]
    · rw [show geoP 4 = 0 by decide +kernel,show geoN 4 = 149 by decide +kernel,
        show geoA 4 = 0 by decide +kernel,show geoB 4 = 196608000 by decide +kernel]
      simp only [geom,Holds,ev_cat,A,K,evT,ev_times,ev_V] at h
      change -1*(v 7+(v (mi 0)+v (mi 2)+v (mi 4))) ≤ -15/31 at h
      norm_num [bit,ndiv,nmod,npow]
      linarith only [h]
    · rw [show geoP 5 = 384 by decide +kernel,show geoN 5 = 0 by decide +kernel,
        show geoA 5 = 253952000 by decide +kernel,show geoB 5 = 0 by decide +kernel]
      simp only [geom,Holds,ev_cat,A,B,ev_V] at h
      change v 7+v 8 ≤ 5/8 at h
      norm_num [bit,ndiv,nmod,npow]
      linarith only [h]
    · rw [show geoP 6 = 0 by decide +kernel,show geoN 6 = 384 by decide +kernel,
        show geoA 6 = 0 by decide +kernel,show geoB 6 = 203161600 by decide +kernel]
      simp only [geom,Holds,ev_cat,A,B,ev_times,ev_V] at h
      change -1*(v 7+v 8) ≤ -1/2 at h
      norm_num [bit,ndiv,nmod,npow]
      linarith only [h]
    · rw [show geoP 7 = 42 by decide +kernel,show geoN 7 = 21 by decide +kernel,
        show geoA 7 = 0 by decide +kernel,show geoB 7 = 0 by decide +kernel]
      simp only [geom,Holds,ev_cat,if_pos (by decide : 7<13),K,evT,ev_times] at h
      change v (mi 1)+v (mi 3)+v (mi 5)+-1*(v (mi 0)+v (mi 2)+v (mi 4)) ≤ 0 at h
      norm_num [bit,ndiv,nmod,npow]
      linarith only [h]
    · rw [show geoP 8 = 64 by decide +kernel,show geoN 8 = 1 by decide +kernel,
        show geoA 8 = 0 by decide +kernel,show geoB 8 = 0 by decide +kernel]
      simp only [geom,Holds,ev_cat,if_pos (by decide : 8<13),K,evT,ev_times] at h
      change v (mi 2)+v (mi 4)+v (mi 6)+-1*(v (mi 0)+v (mi 2)+v (mi 4)) ≤ 0 at h
      norm_num [bit,ndiv,nmod,npow]
      linarith only [h]
    · rw [show geoP 9 = 40 by decide +kernel,show geoN 9 = 20 by decide +kernel,
        show geoA 9 = 0 by decide +kernel,show geoB 9 = 0 by decide +kernel]
      simp only [geom,Holds,ev_cat,if_pos (by decide : 9<13),K,evT,ev_times] at h
      change v (mi 3)+v (mi 5)+v (mi 0)+-1*(v (mi 0)+v (mi 2)+v (mi 4)) ≤ 0 at h
      norm_num [bit,ndiv,nmod,npow]
      linarith only [h]
    · rw [show geoP 10 = 66 by decide +kernel,show geoN 10 = 5 by decide +kernel,
        show geoA 10 = 0 by decide +kernel,show geoB 10 = 0 by decide +kernel]
      simp only [geom,Holds,ev_cat,if_pos (by decide : 10<13),K,evT,ev_times] at h
      change v (mi 4)+v (mi 6)+v (mi 1)+-1*(v (mi 0)+v (mi 2)+v (mi 4)) ≤ 0 at h
      norm_num [bit,ndiv,nmod,npow]
      linarith only [h]
    · rw [show geoP 11 = 32 by decide +kernel,show geoN 11 = 16 by decide +kernel,
        show geoA 11 = 0 by decide +kernel,show geoB 11 = 0 by decide +kernel]
      simp only [geom,Holds,ev_cat,if_pos (by decide : 11<13),K,evT,ev_times] at h
      change v (mi 5)+v (mi 0)+v (mi 2)+-1*(v (mi 0)+v (mi 2)+v (mi 4)) ≤ 0 at h
      norm_num [bit,ndiv,nmod,npow]
      linarith only [h]
    · rw [show geoP 12 = 74 by decide +kernel,show geoN 12 = 21 by decide +kernel,
        show geoA 12 = 0 by decide +kernel,show geoB 12 = 0 by decide +kernel]
      simp only [geom,Holds,ev_cat,if_pos (by decide : 12<13),K,evT,ev_times] at h
      change v (mi 6)+v (mi 1)+v (mi 3)+-1*(v (mi 0)+v (mi 2)+v (mi 4)) ≤ 0 at h
      norm_num [bit,ndiv,nmod,npow]
      linarith only [h]
    · rw [show geoP 13 = 322 by decide +kernel,show geoN 13 = 0 by decide +kernel,
        show geoA 13 = 203161600 by decide +kernel,show geoB 13 = 0 by decide +kernel]
      simp only [geom,Holds,ev_cat,if_neg (by decide : ¬13<13),evQN,B,ev_V] at h
      change v (mi 1)+v (mi 6)+v 8 ≤ 1/2 at h
      norm_num [bit,ndiv,nmod,npow]
      linarith only [h]
    · rw [show geoP 14 = 261 by decide +kernel,show geoN 14 = 0 by decide +kernel,
        show geoA 14 = 203161600 by decide +kernel,show geoB 14 = 0 by decide +kernel]
      simp only [geom,Holds,ev_cat,if_neg (by decide : ¬14<13),evQN,B,ev_V] at h
      change v (mi 2)+v (mi 0)+v 8 ≤ 1/2 at h
      norm_num [bit,ndiv,nmod,npow]
      linarith only [h]
    · rw [show geoP 15 = 266 by decide +kernel,show geoN 15 = 0 by decide +kernel,
        show geoA 15 = 203161600 by decide +kernel,show geoB 15 = 0 by decide +kernel]
      simp only [geom,Holds,ev_cat,if_neg (by decide : ¬15<13),evQN,B,ev_V] at h
      change v (mi 3)+v (mi 1)+v 8 ≤ 1/2 at h
      norm_num [bit,ndiv,nmod,npow]
      linarith only [h]
    · rw [show geoP 16 = 276 by decide +kernel,show geoN 16 = 0 by decide +kernel,
        show geoA 16 = 203161600 by decide +kernel,show geoB 16 = 0 by decide +kernel]
      simp only [geom,Holds,ev_cat,if_neg (by decide : ¬16<13),evQN,B,ev_V] at h
      change v (mi 4)+v (mi 2)+v 8 ≤ 1/2 at h
      norm_num [bit,ndiv,nmod,npow]
      linarith only [h]
    · rw [show geoP 17 = 296 by decide +kernel,show geoN 17 = 0 by decide +kernel,
        show geoA 17 = 203161600 by decide +kernel,show geoB 17 = 0 by decide +kernel]
      simp only [geom,Holds,ev_cat,if_neg (by decide : ¬17<13),evQN,B,ev_V] at h
      change v (mi 5)+v (mi 3)+v 8 ≤ 1/2 at h
      norm_num [bit,ndiv,nmod,npow]
      linarith only [h]
    · rw [show geoP 18 = 336 by decide +kernel,show geoN 18 = 0 by decide +kernel,
        show geoA 18 = 203161600 by decide +kernel,show geoB 18 = 0 by decide +kernel]
      simp only [geom,Holds,ev_cat,if_neg (by decide : ¬18<13),evQN,B,ev_V] at h
      change v (mi 6)+v (mi 4)+v 8 ≤ 1/2 at h
      norm_num [bit,ndiv,nmod,npow]
      linarith only [h]
    · rw [show geoP 19 = 289 by decide +kernel,show geoN 19 = 0 by decide +kernel,
        show geoA 19 = 203161600 by decide +kernel,show geoB 19 = 0 by decide +kernel]
      simp only [geom,Holds,ev_cat,if_neg (by decide : ¬19<13),evQN,B,ev_V] at h
      change v (mi 0)+v (mi 5)+v 8 ≤ 1/2 at h
      norm_num [bit,ndiv,nmod,npow]
      linarith only [h]
  · have : geoE r = 0 := by
      have h1 : geoTable<17179869184^20 := by decide +kernel
      have h2 : 17179869184^20 ≤ 17179869184^r := Nat.pow_le_pow_right (by decide) (by omega)
      rw [geoE,nmod,ndiv,npow,Nat.div_eq_of_lt (h1.trans_le h2)]
    simp only [geoP,geoN,geoA,geoB,this]
    exact le_rfl

private lemma facts (hv : Model v) : Facts (scaled v) := by
  have dd : (0:ℚ) ≤ 406323200^2 := by norm_num
  have ddd : (0:ℚ) ≤ 406323200^3 := by norm_num
  refine ⟨?_,geo_scaled hv,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i
    unfold scaled
    split_ifs
    · exact mul_nonneg (by norm_num) (hv.nonneg _)
    · exact mul_nonneg (by norm_num) (hv.nonneg _)
    · exact le_rfl
  · intro j hj
    change scaled v (9+(⟨j,hj⟩ : Fin 7).val) =
      scaled v (⟨j,hj⟩ : Fin 7).val*scaled v (((⟨j,hj⟩ : Fin 7).val+1)%7)
    rw [(index _).1,sc,sm,sm,hv.cyc]
    ring
  · intro j hj r hr
    change scaled v (16+(2*(⟨j,hj⟩ : Fin 7).val+r)) ≤ scaled v (⟨j,hj⟩ : Fin 7).val*
      (203161600-(scaled v (((⟨j,hj⟩ : Fin 7).val+1)%7)+(scaled v (((⟨j,hj⟩ : Fin 7).val+6)%7)+scaled v (8-r))))
    generalize (⟨j,hj⟩ : Fin 7) = j'
    rw [(index _).1,(index _).2.1]
    interval_cases r
    · have h := mul_le_mul_of_nonneg_left (hv.capL j') dd
      simp only [ev_times,ev_cat,evQN,S,B,L,ev_V] at h
      rw [sl',sm,sm,sm,show 8-0 = 8 from rfl,s8]
      linarith only [h]
    · have h := mul_le_mul_of_nonneg_left (hv.capR j') dd
      simp only [ev_times,ev_cat,evQN,S,A,R,ev_V] at h
      rw [sr',sm,sm,sm,show 8-1 = 7 from rfl,s7]
      linarith only [h]
  · intro j hj
    change scaled v (9+(⟨j,hj⟩ : Fin 7).val)+(scaled v (9+((⟨j,hj⟩ : Fin 7).val+6)%7)+
      (scaled v (16+2*(⟨j,hj⟩ : Fin 7).val)+scaled v (17+2*(⟨j,hj⟩ : Fin 7).val))) ≤
        140181504*scaled v (⟨j,hj⟩ : Fin 7).val
    generalize (⟨j,hj⟩ : Fin 7) = j'
    have h := mul_le_mul_of_nonneg_left (hv.deg j') dd
    simp only [ev_cat,C,L,R,S,ev_V] at h
    rw [(index _).2.1,sc,sc,sl,sr,sm]
    linarith only [h]
  · intro r hr
    interval_cases r
    · have h := mul_le_mul_of_nonneg_left (hv.rootDeg false) dd
      simp only [Bool.false_eq_true,if_false,ev_cat,EL,ev_flatFn,L,Z,A,ev_V] at h
      rw [Q7_eq]
      simp only [sl',s30,← Finset.mul_sum]
      rw [show 7+0 = 7 from rfl,s7]
      linarith only [h]
    · have h := mul_le_mul_of_nonneg_left (hv.rootDeg true) dd
      simp only [if_true,ev_cat,ER,ev_flatFn,R,Z,B,ev_V] at h
      rw [Q7_eq]
      simp only [sr',s30,← Finset.mul_sum]
      rw [show 7+1 = 8 from rfl,s8]
      linarith only [h]
  · have h := mul_le_mul_of_nonneg_left hv.totalHi dd
    simp only [TOT,ev_cat,EC,EL,ER,ev_flatFn,C,L,R,Z,ev_V] at h
    rw [Q7_eq,Q7_eq,Q7_eq]
    simp only [sc,sl,sr,s30,← Finset.mul_sum]
    linarith only [h]
  · intro r hr
    interval_cases r
    · have h := mul_le_mul_of_nonneg_left hv.rootA ddd
      simp only [A,B,Z,ev_V] at h
      rw [show 7+0 = 7 from rfl,show 8-0 = 8 from rfl,s7,s8,s30]
      linarith only [h]
    · have h := mul_le_mul_of_nonneg_left hv.rootB ddd
      simp only [A,B,Z,ev_V] at h
      rw [show 7+1 = 8 from rfl,show 8-1 = 7 from rfl,s7,s8,s30]
      linarith only [h]
  · have h := mul_le_mul_of_nonneg_left hv.peak ddd
    simp only [K,evT,ST,B,R,ev_cat,ev_V] at h
    rw [s8,show scaled v 0 = _ from sm v 0,show scaled v 2 = _ from sm v (0+2),
      show scaled v 4 = _ from sm v (0+4),show scaled v 17 = _ from sr v 0,
      show scaled v 21 = _ from sr v (0+2),show scaled v 25 = _ from sr v (0+4)]
    linarith only [h]
  · intro j hj r hr
    change ((⟨j,hj⟩ : Fin 7).val=0 ∨ 203161600 ≤ scaled v (7+r)+(scaled v (⟨j,hj⟩ : Fin 7).val+
        (scaled v (((⟨j,hj⟩ : Fin 7).val+2)%7)+scaled v (((⟨j,hj⟩ : Fin 7).val+4)%7)))) →
      3301970857164800*scaled v (7+r) ≤ (203161600-(scaled v (⟨j,hj⟩ : Fin 7).val+
        (scaled v (((⟨j,hj⟩ : Fin 7).val+2)%7)+scaled v (((⟨j,hj⟩ : Fin 7).val+4)%7))))*
      (scaled v (16+(2*(⟨j,hj⟩ : Fin 7).val+r))+(scaled v (16+(2*(((⟨j,hj⟩ : Fin 7).val+2)%7)+r))+
        scaled v (16+(2*(((⟨j,hj⟩ : Fin 7).val+4)%7)+r))))
    generalize (⟨j,hj⟩ : Fin 7) = j'
    rw [(index _).2.2.1,(index _).2.2.2,sm,sm,sm]
    intro hc
    interval_cases r
    · have h := mul_le_mul_of_nonneg_left (hv.triA j' (by
        refine hc.imp Fin.ext ?_
        intro hh
        rw [show 7+0 = 7 from rfl,s7] at hh
        simp only [ev_cat,evT,A,ev_V]
        linarith only [hh])) ddd
      simp only [evT,ST,ev_cat,L,A,ev_V] at h
      rw [show 7+0 = 7 from rfl,s7,sl',sl',sl']
      linarith only [h]
    · have h := mul_le_mul_of_nonneg_left (hv.triB j' (by
        refine hc.imp Fin.ext ?_
        intro hh
        rw [show 7+1 = 8 from rfl,s8] at hh
        simp only [ev_cat,evT,B,ev_V]
        linarith only [hh])) ddd
      simp only [evT,ST,ev_cat,R,B,ev_V] at h
      rw [show 7+1 = 8 from rfl,s8,sr',sr',sr']
      linarith only [h]
  · intro j hj r hr
    change scaled v (16+(2*(⟨j,hj⟩ : Fin 7).val+r)) ≤ scaled v (⟨j,hj⟩ : Fin 7).val*scaled v (7+r)
    generalize (⟨j,hj⟩ : Fin 7) = j'
    interval_cases r
    · rw [show 7+0 = 7 from rfl,s7,sl',sm]
      linarith only [mul_le_mul_of_nonneg_left (hv.capLA j') dd]
    · rw [show 7+1 = 8 from rfl,s8,sr',sm]
      linarith only [mul_le_mul_of_nonneg_left (hv.capRB j') dd]
  · rw [s7,s8,s30]
    linarith only [mul_le_mul_of_nonneg_left hv.capZ dd]
  · intro w hw
    have hw' (i : ℕ) (hi : i<9) : 0 ≤ (w i:ℚ)/4096 ∧ (w i:ℚ)/4096 ≤ 1 := by
      refine ⟨by positivity,(div_le_one₀ (by norm_num)).mpr ?_⟩
      exact_mod_cast hw i hi
    have h := hv.wcut ((w 7:ℚ)/4096) ((w 8:ℚ)/4096) (fun j => (w j.val:ℚ)/4096)
      (hw' 7 (by omega)).1 (hw' 7 (by omega)).2 (hw' 8 (by omega)).1 (hw' 8 (by omega)).2
      (fun j => hw' j.val (by omega))
    rw [sQ9 v (fun i => (w i:ℚ)),Q7_eq,Q7_eq,Q7_eq]
    simp only [(index _).1,sc,sl,sr,s30]
    set m : ℚ := (∑ j : Fin 7,(w j.val:ℚ)*v (mi j))+w 7*v 7+w 8*v 8 with hm
    have e₁ : (∑ j : Fin 7,(w j.val:ℚ)/4096*v (mi j))+(w 7:ℚ)/4096*v 7+(w 8:ℚ)/4096*v 8 = m/4096 := by
      rw [hm]
      simp only [Fin.sum_univ_seven]
      ring
    rw [e₁] at h
    have e₂ : max 0 (832149913600-406323200*m) = 406323200*4096*max 0 (1/2-m/4096) := by
      rw [mul_max_of_nonneg _ _ (by norm_num),mul_zero]
      congr 1
      ring
    rw [e₂]
    have h' := mul_le_mul_of_nonneg_left h (show (0:ℚ) ≤ 406323200^2*4096^2*200 by norm_num)
    generalize max 0 (1/2-m/4096) = q at h' ⊢
    simp only [Fin.sum_univ_seven] at h' ⊢
    linarith only [h']

end Scale

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma top_closed : Closed 15526174039823932009395632669295203637832634608519621370161928878548638703917062946816 16231909223437354666903196379844899053506082203522481532679562902812260229168846667776 :=
  check_sound boxes_closed top (by decide +kernel)

private lemma closeModel {v : Point} (hv : Model v) (hb : InMass initial v) : False := by
  have hd : (denom:ℚ) = 406323200 := by norm_num [denom]
  have pos : (0:ℚ)<406323200 := by norm_num
  have hs (i : MId) : scaled v i.val = 406323200*v (Fin.castLE (by decide : 9≤31) i) := by
    simp only [scaled,show i.val<31 by omega,i.isLt,dif_pos,if_pos]
    rfl
  have ends : ∀ i : MId,G 15526174039823932009395632669295203637832634608519621370161928878548638703917062946816 i.val = initial.l i ∧ G 16231909223437354666903196379844899053506082203522481532679562902812260229168846667776 i.val = initial.u i := by decide +kernel
  apply top_closed (scaled v) (facts hv)
  · intro i hi
    have h := (hb ⟨i,hi⟩).1
    rw [hd,div_le_iff₀ pos,mul_comm] at h
    rw [(ends ⟨i,hi⟩).1]
    exact h.trans_eq (hs ⟨i,hi⟩).symm
  · intro i hi
    have h := (hb ⟨i,hi⟩).2
    rw [hd,le_div_iff₀ pos,mul_comm] at h
    rw [(ends ⟨i,hi⟩).2]
    exact (hs ⟨i,hi⟩).trans_le h

set_option maxHeartbeats 1500000 in
private lemma fromMass (closeModel : ∀ {v : Point}, Model v → InMass initial v → False) :
  ∀ (a b z : ℚ) (s L R : Fin 7 → ℚ),
  let t j := s j+s (j+2)+s (j+4); let k := t 0
  let q j := s (j+1)+s (j-1)
  let r := ∑ j,s j*s (j+1)
  let J := r-s 5*s 6
  let S (U : Fin 7 → ℚ) j := U j+U (j+2)+U (j+4)
  let X := ∑ j,L j; let Y := ∑ j,R j
  1/4 < a → a ≤ 13/50 → 8/25 < b → b < 69/200 → 33/100 < b → b ≤ 69/200 →
  a+b+∑ j,s j=1 → a < k → k ≤ b → 15/31 ≤ a+k → (∀ j,t j ≤ k) →
  (∀ j,0<s j) → (∀ j,b+q j < 1/2) →
  3/500 < r → r < 11/250 → 197/2000 < z+X+Y+r → z+X+Y+r ≤ 1/9 →
  0 ≤ z → z+X ≤ a*b → z+Y ≤ a*b →
  (∀ j,0 ≤ L j ∧ 0 ≤ R j) →
  (∀ j,L j ≤ s j*(1/2-b-q j) ∧ R j ≤ s j*(1/2-a-q j)) →
  (∀ j,L j+R j+s j*q j ≤ (69/200)*s j) →
  z+X ≤ (69/200)*a → z+Y ≤ (69/200)*b →
  (∀ j,L (j+1)+R (j+1) ≤ s (j+1)*(1/2-t j) ∧ L (j+3)+R (j+3) ≤ s (j+3)*(1/2-t j)) →
  (∀ j,s (j+1)*L j+s j*L (j+1) ≤ a*s j*s (j+1) ∧ s (j+1)*R j+s j*R (j+1) ≤ b*s j*s (j+1)) →
  a < 50*(1/2-b)*z → b < 50*(1/2-a)*z →
  k < 50*(1/2-b)*S R 0 → S L 0 ≤ S R 0 →
  S L 0+J ≤ k*(1/2-b) → S R 0+J ≤ k*(1/2-a) →
  (∀ j, j=0 ∨ 1/2 ≤ a+t j → a < 50*(1/2-t j)*S L j) →
  (∀ j, j=0 ∨ 1/2 ≤ b+t j → b < 50*(1/2-t j)*S R j) →
  (∀ (u v : ℚ) (w : Fin 7 → ℚ), 0 ≤ u → u ≤ 1 → 0 ≤ v → v ≤ 1 →
    (∀ j,0 ≤ w j ∧ w j ≤ 1) →
    1/50 < z*u*v+(∑ j,L j*w j)*u+(∑ j,R j*w j)*v+∑ j,s j*s (j+1)*w j*w (j+1)
      + (69/200)*max 0 (1/2-(a*u+b*v+∑ j,s j*w j))) →
  False := by
  intro a b z s L R
  dsimp only
  intro aLo aHi bLo bHi bmin bbound hsum ak kb cover top sp qB rLo rHi totalLo totalHi zn za zb nn
    hcap hd hda hdb hp hadj haZ hbZ hpeak horder hpeakA hpeakB tA tB cut
  let v : Point := ![
    s 0,s 1,s 2,s 3,s 4,s 5,s 6,a,b,
    s 0*s 1,s 1*s 2,s 2*s 3,s 3*s 4,s 4*s 5,s 5*s 6,s 6*s 0,
    L 0,R 0,L 1,R 1,L 2,R 2,L 3,R 3,L 4,R 4,L 5,R 5,L 6,R 6,z]
  have va : v 7 = a := rfl
  have vb : v 8 = b := rfl
  have vz : v 30 = z := rfl
  have vs (j : Fin 7) : v (mi j) = s j := by fin_cases j <;> rfl
  have vl (j : Fin 7) : v (li j) = L j := by fin_cases j <;> rfl
  have vr (j : Fin 7) : v (ri j) = R j := by fin_cases j <;> rfl
  have vc (j : Fin 7) : v (ci j) = s j*s (j+1) := by fin_cases j <;> rfl
  have ea : ev A v = a := by simpa only [A,ev_V] using va
  have eb : ev B v = b := by simpa only [B,ev_V] using vb
  have ez : ev Z v = z := by simpa only [Z,ev_V] using vz
  have es (j : Fin 7) : ev (S j) v = s j := by simpa only [S,ev_V] using vs j
  have el (j : Fin 7) : ev (Erdos128H3Certificate.L j) v = L j := by simpa only [Erdos128H3Certificate.L,ev_V] using vl j
  have er (j : Fin 7) : ev (Erdos128H3Certificate.R j) v = R j := by simpa only [Erdos128H3Certificate.R,ev_V] using vr j
  have ec (j : Fin 7) : ev (C j) v = s j*s (j+1) := by simpa only [C,ev_V] using vc j
  have et (j : Fin 7) : ev (T j) v = s j+s (j+2)+s (j+4) := by simp only [T,ev_cat,es]
  have ek : ev K v = s 0+s (0+2)+s (0+4) := et 0
  have em : ev SM v = 1 := by
    simp only [SM,ev_cat,ev_flatFn,es,ea,eb]
    linarith only [hsum]
  have eL : ev EL v = ∑ j,L j := by simp only [EL,ev_flatFn,el]
  have eR : ev ER v = ∑ j,R j := by simp only [ER,ev_flatFn,er]
  have eC : ev EC v = ∑ j,s j*s (j+1) := by simp only [EC,ev_flatFn,ec]
  have eT : ev TOT v = z+(∑ j,L j)+(∑ j,R j)+(∑ j,s j*s (j+1)) := by
    simp only [TOT,ev_cat,eC,eL,eR,ez]
    ring
  have eJ : ev JJ v = (∑ j,s j*s (j+1))-s 5*s 6 := by
    simp only [JJ,ev_cat,ev_times,eC,ec,show (5:Fin 7)+1=6 by rfl,neg_one_mul,sub_eq_add_neg]
  have ePL (j : Fin 7) : ev (ST Erdos128H3Certificate.L j) v = L j+L (j+2)+L (j+4) := by
    simp only [ST,ev_cat,el]
  have ePR (j : Fin 7) : ev (ST Erdos128H3Certificate.R j) v = R j+R (j+2)+R (j+4) := by
    simp only [ST,ev_cat,er]
  have eqN (j : Fin 7) : ev (QN j) v = s (j+1)+s (j-1) := by simp only [QN,ev_cat,es]
  have hgeo (i : Nat) : Holds (geom i) v := by
    by_cases hi : i<13
    · interval_cases i
      · simp only [geom,Holds,ev_cat,ev_times,em,ea,eb,ek]; norm_num
      · simp only [geom,Holds,ev_cat,ev_times,em,ea,eb,ek]; norm_num
      · simp only [geom,Holds,ev_cat,ev_times,em,ea,eb,ek]; linarith only [ak]
      · simp only [geom,Holds,ev_cat,ev_times,em,ea,eb,ek]; linarith only [kb]
      · simp only [geom,Holds,ev_cat,ev_times,em,ea,eb,ek]; linarith only [cover]
      · simp only [geom,Holds,ev_cat,ev_times,em,ea,eb,ek]; linarith only [aHi,bHi]
      · simp only [geom,Holds,ev_cat,ev_times,em,ea,eb,ek]; linarith only [aLo,bLo]
      · have ht := top (Fin.ofNat 7 (7-6)); simp only [geom,Holds,ev_cat,ev_times,ek,et,if_pos (by decide : 7<13)]; linarith only [ht]
      · have ht := top (Fin.ofNat 7 (8-6)); simp only [geom,Holds,ev_cat,ev_times,ek,et,if_pos (by decide : 8<13)]; linarith only [ht]
      · have ht := top (Fin.ofNat 7 (9-6)); simp only [geom,Holds,ev_cat,ev_times,ek,et,if_pos (by decide : 9<13)]; linarith only [ht]
      · have ht := top (Fin.ofNat 7 (10-6)); simp only [geom,Holds,ev_cat,ev_times,ek,et,if_pos (by decide : 10<13)]; linarith only [ht]
      · have ht := top (Fin.ofNat 7 (11-6)); simp only [geom,Holds,ev_cat,ev_times,ek,et,if_pos (by decide : 11<13)]; linarith only [ht]
      · have ht := top (Fin.ofNat 7 (12-6)); simp only [geom,Holds,ev_cat,ev_times,ek,et,if_pos (by decide : 12<13)]; linarith only [ht]
    · obtain ⟨j,rfl⟩ : ∃ j : ℕ, i=j+13 := ⟨i-13,by omega⟩
      simp only [geom,show ¬j+13<13 by omega,if_false,Holds,ev_cat,eqN,eb]
      linarith only [qB (Fin.ofNat 7 (j+13-13))]
  have hall (i : Id) : 0 ≤ v i := by
    have sa : 0 ≤ a := by linarith only [aLo]
    have sb : 0 ≤ b := by linarith only [bLo]
    fin_cases i
    · exact (sp 0).le
    · exact (sp 1).le
    · exact (sp 2).le
    · exact (sp 3).le
    · exact (sp 4).le
    · exact (sp 5).le
    · exact (sp 6).le
    · exact sa
    · exact sb
    · exact mul_nonneg (sp 0).le (sp 1).le
    · exact mul_nonneg (sp 1).le (sp 2).le
    · exact mul_nonneg (sp 2).le (sp 3).le
    · exact mul_nonneg (sp 3).le (sp 4).le
    · exact mul_nonneg (sp 4).le (sp 5).le
    · exact mul_nonneg (sp 5).le (sp 6).le
    · exact mul_nonneg (sp 6).le (sp 0).le
    · exact (nn 0).1
    · exact (nn 0).2
    · exact (nn 1).1
    · exact (nn 1).2
    · exact (nn 2).1
    · exact (nn 2).2
    · exact (nn 3).1
    · exact (nn 3).2
    · exact (nn 4).1
    · exact (nn 4).2
    · exact (nn 5).1
    · exact (nn 5).2
    · exact (nn 6).1
    · exact (nn 6).2
    · exact zn
  have hv : Model v := by
    refine ⟨hgeo,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,hall,?_,?_,?_,?_,?_⟩
    · intro j; simp only [vc,vs]
    · intro j; simp only [el,es,ev_times,ev_cat,eqN,eb]; nlinarith only [(hcap j).1]
    · intro j; simp only [er,es,ev_times,ev_cat,eqN,ea]; nlinarith only [(hcap j).2]
    · intro j k h
      simp only [ev_cat,el,er,es,ev_times,et]
      rcases h with rfl|rfl <;> first | nlinarith only [(hp j).1] | nlinarith only [(hp j).2]
    · intro b
      cases b
      · simpa only [Bool.false_eq_true,if_false,ev_cat,eL,ez,ea,eb,zero_add] using za
      · simpa only [↓reduceIte,ev_cat,eR,ez,ea,eb,zero_add] using zb
    · intro j
      simp only [ev_cat,ec,el,er,es,sub_add_cancel]
      nlinarith only [hd j]
    · intro b
      cases b
      · simpa only [Bool.false_eq_true,if_false,ev_cat,eL,ez,ea] using hda
      · simpa only [↓reduceIte,ev_cat,eR,ez,eb] using hdb
    · simpa only [eC] using rLo.le
    · simpa only [eC] using rHi.le
    · simpa only [eT] using totalLo.le
    · simpa only [eT] using totalHi
    · simp only [ea,eb,ez]; nlinarith only [haZ]
    · simp only [ea,eb,ez]; nlinarith only [hbZ]
    · simp only [ek,eb,ePR]; nlinarith only [hpeak]
    · simpa only [ePR,ePL] using horder
    · simp only [ev_cat,ePL,eJ,ek,ev_times,eb]; nlinarith only [hpeakA]
    · simp only [ev_cat,ePR,eJ,ek,ev_times,ea]; nlinarith only [hpeakB]
    · intro j h
      simp only [ev_cat,ea,et] at h
      simp only [ea,et,ePL]
      nlinarith only [tA j h]
    · intro j h
      simp only [ev_cat,eb,et] at h
      simp only [eb,et,ePR]
      nlinarith only [tB j h]
    · rw [vz,va,vb]
      have h := Finset.sum_nonneg (s:=Finset.univ) (fun j _ => (nn j).1)
      linarith only [za,h]
    · intro j
      rw [vl,va,vs]
      have h := mul_nonneg (sp j).le (show 0 ≤ a-(1/2-b-(s (j+1)+s (j-1))) by linarith only [aLo,bLo,(sp (j+1)).le,(sp (j-1)).le])
      nlinarith only [(hcap j).1,h]
    · intro j
      rw [vr,vb,vs]
      have h := mul_nonneg (sp j).le (show 0 ≤ b-(1/2-a-(s (j+1)+s (j-1))) by linarith only [aLo,bLo,(sp (j+1)).le,(sp (j-1)).le])
      nlinarith only [(hcap j).2,h]
    · intro j root
      cases root
      · simpa only [Bool.false_eq_true, if_false, es, el, ea] using (hadj j).1
      · simpa only [if_true, es, er, eb] using (hadj j).2
    · intro u z' w hu0 hu1 hz0 hz1 hw
      simp only [vc,vl,vr,vs,vz,va,vb]
      have eLw : (∑ j,u*w j*L j) = (∑ j,L j*w j)*u := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl; intro j _; ring
      have eRw : (∑ j,z'*w j*R j) = (∑ j,R j*w j)*z' := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl; intro j _; ring
      have eCw : (∑ j,w j*w (j+1)*(s j*s (j+1))) = ∑ j,s j*s (j+1)*w j*w (j+1) := by
        apply Finset.sum_congr rfl; intro j _; ring
      have ew : (∑ j,w j*s j)+u*a+z'*b = a*u+b*z'+∑ j,s j*w j := by
        simp only [mul_comm (w _) (s _)]
        ring
      rw [eLw,eRw,eCw,ew]
      linarith only [cut u z' w hu0 hu1 hz0 hz1 hw]
  have slim (j : Fin 7) : s j ≤ 7/40 := by
    have h := qB (j+1)
    rw [add_sub_cancel_right] at h
    linarith only [h,bmin,(sp (j+1+1)).le]
  apply closeModel hv
  intro i
  fin_cases i
  · change (initial.l 0:ℚ)/denom ≤ s 0 ∧ s 0 ≤ (initial.u 0:ℚ)/denom
    have hL : (initial.l 0:ℚ)/denom = 0 := by decide +kernel
    have hU : (initial.u 0:ℚ)/denom = 7/40 := by decide +kernel
    rw [hL,hU]
    exact ⟨(sp 0).le,slim 0⟩
  · change (initial.l 1:ℚ)/denom ≤ s 1 ∧ s 1 ≤ (initial.u 1:ℚ)/denom
    have hL : (initial.l 1:ℚ)/denom = 0 := by decide +kernel
    have hU : (initial.u 1:ℚ)/denom = 7/40 := by decide +kernel
    rw [hL,hU]
    exact ⟨(sp 1).le,slim 1⟩
  · change (initial.l 2:ℚ)/denom ≤ s 2 ∧ s 2 ≤ (initial.u 2:ℚ)/denom
    have hL : (initial.l 2:ℚ)/denom = 0 := by decide +kernel
    have hU : (initial.u 2:ℚ)/denom = 7/40 := by decide +kernel
    rw [hL,hU]
    exact ⟨(sp 2).le,slim 2⟩
  · change (initial.l 3:ℚ)/denom ≤ s 3 ∧ s 3 ≤ (initial.u 3:ℚ)/denom
    have hL : (initial.l 3:ℚ)/denom = 0 := by decide +kernel
    have hU : (initial.u 3:ℚ)/denom = 7/40 := by decide +kernel
    rw [hL,hU]
    exact ⟨(sp 3).le,slim 3⟩
  · change (initial.l 4:ℚ)/denom ≤ s 4 ∧ s 4 ≤ (initial.u 4:ℚ)/denom
    have hL : (initial.l 4:ℚ)/denom = 0 := by decide +kernel
    have hU : (initial.u 4:ℚ)/denom = 7/40 := by decide +kernel
    rw [hL,hU]
    exact ⟨(sp 4).le,slim 4⟩
  · change (initial.l 5:ℚ)/denom ≤ s 5 ∧ s 5 ≤ (initial.u 5:ℚ)/denom
    have hL : (initial.l 5:ℚ)/denom = 0 := by decide +kernel
    have hU : (initial.u 5:ℚ)/denom = 7/40 := by decide +kernel
    rw [hL,hU]
    exact ⟨(sp 5).le,slim 5⟩
  · change (initial.l 6:ℚ)/denom ≤ s 6 ∧ s 6 ≤ (initial.u 6:ℚ)/denom
    have hL : (initial.l 6:ℚ)/denom = 0 := by decide +kernel
    have hU : (initial.u 6:ℚ)/denom = 7/40 := by decide +kernel
    rw [hL,hU]
    exact ⟨(sp 6).le,slim 6⟩
  · change (initial.l 7:ℚ)/denom ≤ a ∧ a ≤ (initial.u 7:ℚ)/denom
    have hL : (initial.l 7:ℚ)/denom = 1/4 := by decide +kernel
    have hU : (initial.u 7:ℚ)/denom = 13/50 := by decide +kernel
    rw [hL,hU]
    exact ⟨aLo.le,aHi⟩
  · change (initial.l 8:ℚ)/denom ≤ b ∧ b ≤ (initial.u 8:ℚ)/denom
    have hL : (initial.l 8:ℚ)/denom = 33/100 := by decide +kernel
    have hU : (initial.u 8:ℚ)/denom = 69/200 := by decide +kernel
    rw [hL,hU]
    exact ⟨bmin.le,bbound⟩

end Erdos128H3Certificate

set_option maxHeartbeats 6000000 in
theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.H3 := by
  intro n e m B
  dsimp only
  intro hn ha hband helo hehi hmass hpos ha4 _hroot _hrootHi hb hrlo hrhi hcover hk _hgap hmax
    _hhalf _htwo hsym hdiag hcycle hedge hdeg hrootCap hcap _hpair hadj _hcycleDeg _hcross _hbudget
    _hPeakL hPeakR hPlt hP0 hP1 _hJ hrootCuts htripleCuts hpad
  let N : ℚ := n
  let a₀ : ℕ := m (.inl 0)
  let b₀ : ℕ := m (.inl 1)
  let s₀ (j : Fin 7) : ℕ := m (.inr j)
  let Z : ℕ := B (.inl 0) (.inl 1)
  let U (j : Fin 7) : ℕ := B (.inl 0) (.inr j)
  let V (j : Fin 7) : ℕ := B (.inl 1) (.inr j)
  let a : ℚ := a₀/N
  let b : ℚ := b₀/N
  let s (j : Fin 7) : ℚ := s₀ j/N
  let z : ℚ := Z/N^2
  let L (j : Fin 7) : ℚ := U j/N^2
  let R (j : Fin 7) : ℚ := V j/N^2
  have Np : 0<N := by dsimp [N]; exact_mod_cast (show 0<n by have := hn.1; omega)
  have N₂ : 0<N^2 := pow_pos Np 2
  have a4 : (1/4 : ℚ)<a := by
    have h : N < 4*(a₀ : ℚ) := by dsimp only [N]; exact_mod_cast ha4
    exact (lt_div_iff₀ Np).2 (by linarith only [h])
  have mass : a+b+(∑ j,s j)=1 := by
    have h : a₀+b₀+(∑ j,s₀ j)=n := by
      simpa only [Fintype.sum_sum_type,Fin.sum_univ_two] using hmass
    have h' : (a₀ : ℚ)+(b₀ : ℚ)+(∑ j,(s₀ j : ℚ))=N := by dsimp only [N]; exact_mod_cast h
    simp only [a,b,s,←Finset.sum_div,←add_div,h',div_self Np.ne']
  have spos (j : Fin 7) : 0<s j := div_pos (by exact_mod_cast hpos j) Np
  have PosZ : 0 ≤ z := div_nonneg (Nat.cast_nonneg Z) N₂.le
  have Pos (j : Fin 7) : 0 ≤ L j ∧ 0 ≤ R j :=
    ⟨div_nonneg (Nat.cast_nonneg (U j)) N₂.le, div_nonneg (Nat.cast_nonneg (V j)) N₂.le⟩
  have tr (j : Fin 7) : s j+s (j+2)+s (j+4)=((s₀ j+s₀ (j+2)+s₀ (j+4) : ℕ) : ℚ)/N := by
    simp only [s,Nat.cast_add,add_div]
  have ktop (j : Fin 7) : s j+s (j+2)+s (j+4) ≤ s 0+s (0+2)+s (0+4) := by
    rw [tr,tr,div_le_div_iff_of_pos_right Np]
    exact_mod_cast hmax j
  have ecyc : (∑ j,s j*s (j+1)) = ((∑ j,s₀ j*s₀ (j+1) : ℕ) : ℚ)/N^2 := by
    simp only [Nat.cast_sum,Nat.cast_mul,s,div_mul_div_comm,pow_two,Finset.sum_div]
  have elo : (3/500 : ℚ)<∑ j,s j*s (j+1) := by
    have h : (3:ℚ)*N^2<500*((∑ j,s₀ j*s₀ (j+1) : ℕ) : ℚ) := by dsimp only [N]; exact_mod_cast hrlo
    rw [ecyc,lt_div_iff₀ N₂]
    linarith only [h]
  have ehi : (∑ j,s j*s (j+1))<(11/250 : ℚ) := by
    have h : (250:ℚ)*((∑ j,s₀ j*s₀ (j+1) : ℕ) : ℚ)<11*N^2 := by dsimp only [N]; exact_mod_cast hrhi
    rw [ecyc,div_lt_iff₀ N₂]
    linarith only [h]
  have sym (x y : Fin 2 ⊕ Fin 7) : B x y=B y x := (hsym x y).1
  have symZ : B (.inl 1) (.inl 0)=Z := sym _ _
  have symU (j : Fin 7) : B (.inr j) (.inl 0)=U j := sym _ _
  have symV (j : Fin 7) : B (.inr j) (.inl 1)=V j := sym _ _
  have capA : z+(∑ j,L j) ≤ a*b := by
    have h : Z+(∑ j,U j) ≤ a₀*b₀ := by
      simpa only [Fintype.sum_sum_type,Fin.sum_univ_two,hdiag,zero_add] using (hrootCap 0)
    simp only [a,b,z,div_mul_div_comm,←pow_two]
    simp only [L,←Finset.sum_div,←add_div,div_le_div_iff_of_pos_right N₂]
    exact_mod_cast h
  have capB : z+(∑ j,R j) ≤ a*b := by
    have h : Z+(∑ j,V j) ≤ a₀*b₀ := by
      simpa only [Fintype.sum_sum_type,Fin.sum_univ_two,hdiag,add_zero,symZ] using (hrootCap 1)
    simp only [a,b,z,div_mul_div_comm,←pow_two]
    simp only [R,←Finset.sum_div,←add_div,div_le_div_iff_of_pos_right N₂]
    exact_mod_cast h
  have degreeA : z+(∑ j,L j) ≤ (69/200 : ℚ)*a := by
    have h : 200*(Z+(∑ j,U j)) ≤ 69*n*a₀ := by
      simpa only [Fintype.sum_sum_type,Fin.sum_univ_two,hdiag,zero_add] using hdeg (.inl 0)
    have hr : (200:ℚ)*((Z:ℚ)+(∑ j,(U j:ℚ))) ≤ 69*N*(a₀:ℚ) := by
      dsimp only [N]
      exact_mod_cast h
    simp only [z,L,a,←Finset.sum_div,←add_div]
    field_simp
    nlinarith only [hr]
  have degreeB : z+(∑ j,R j) ≤ (69/200 : ℚ)*b := by
    have h : 200*(Z+(∑ j,V j)) ≤ 69*n*b₀ := by
      simpa only [Fintype.sum_sum_type,Fin.sum_univ_two,hdiag,add_zero,symZ] using hdeg (.inl 1)
    have hr : (200:ℚ)*((Z:ℚ)+(∑ j,(V j:ℚ))) ≤ 69*N*(b₀:ℚ) := by
      dsimp only [N]
      exact_mod_cast h
    simp only [z,R,b,←Finset.sum_div,←add_div]
    field_simp
    nlinarith only [hr]
  have adj (j k : Fin 7) : k+1=j ↔ k=j-1 := by
    rw [eq_sub_iff_add_eq]
  have distinct : ∀ j : Fin 7, j+1 ≠ j-1 := by decide
  have cycleSplit (j k : Fin 7) :
      B (.inr j) (.inr k) =
        (if k=j+1 then s₀ j*s₀ k else 0)+(if k=j-1 then s₀ j*s₀ k else 0) := by
    simp only [hcycle, adj j k]
    by_cases h : k=j+1
    · simp [h,distinct j,s₀]
    · simp [h,Ne.symm h,s₀]
  have cycrow (j : Fin 7) : (∑ k : Fin 7,B (.inr j) (.inr k)) =
      s₀ j*(s₀ (j-1)+s₀ (j+1)) := by
    simp only [cycleSplit,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,if_true]
    ring
  have cycleQuad (w : Fin 7 → ℚ) :
      (∑ j,∑ k,(B (.inr j) (.inr k) : ℚ)*w j*w k) =
        2*(∑ j,(s₀ j : ℚ)*(s₀ (j+1) : ℚ)*w j*w (j+1)) := by
    let f (j k : Fin 7) := (s₀ j : ℚ)*(s₀ k : ℚ)*w j*w k
    have entry (j k : Fin 7) : (B (.inr j) (.inr k) : ℚ)*w j*w k =
        (if k=j+1 then f j k else 0)+(if k=j-1 then f j k else 0) := by
      rw [cycleSplit]
      split_ifs <;> simp [f,add_mul]
    simp only [entry,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,if_true]
    have shift : (∑ j,f j (j-1))=∑ j,f j (j+1) := by
      rw [← Equiv.sum_comp (Equiv.addRight (1 : Fin 7)) (fun j => f j (j-1))]
      apply Finset.sum_congr rfl
      intro j _
      change f (j+1) ((j+1)-1) = f j (j+1)
      simp only [add_sub_cancel_right,f]
      ring
    rw [shift, two_mul]
  have qform (u v : ℚ) (w : Fin 7 → ℚ) :
      let W : Fin 2 ⊕ Fin 7 → ℚ := Sum.elim ![u,v] w
      (∑ x,∑ y,(B x y : ℚ)*W x*W y) =
        2*((Z : ℚ)*u*v+(∑ j,(U j : ℚ)*w j)*u+(∑ j,(V j : ℚ)*w j)*v+
          ∑ j,(s₀ j : ℚ)*(s₀ (j+1) : ℚ)*w j*w (j+1)) := by
    simp only [Fintype.sum_sum_type,Fin.sum_univ_two,Sum.elim_inl,Sum.elim_inr,
      Matrix.cons_val_zero,Matrix.cons_val_one,hdiag,symZ,symU,symV,
      Nat.cast_zero,zero_mul,zero_add,add_zero]
    simp only [Finset.sum_add_distrib,cycleQuad]
    have fA (j : Fin 7) : (B (.inl 0) (.inr j) : ℚ)*u*w j = (U j : ℚ)*w j*u := by
      dsimp only [U]
      ring
    have fB (j : Fin 7) : (B (.inl 1) (.inr j) : ℚ)*v*w j = (V j : ℚ)*w j*v := by
      dsimp only [V]
      ring
    simp only [fA,fB,←Finset.sum_mul]
    dsimp only [Z]
    ring
  have lifted (u v : ℚ) (w : Fin 7 → ℚ) :
      z*u*v+(∑ j,L j*w j)*u+(∑ j,R j*w j)*v+∑ j,s j*s (j+1)*w j*w (j+1) =
        ((Z : ℚ)*u*v+(∑ j,(U j : ℚ)*w j)*u+(∑ j,(V j : ℚ)*w j)*v+
          ∑ j,(s₀ j : ℚ)*(s₀ (j+1) : ℚ)*w j*w (j+1))/N^2 := by
    have cyc (j : Fin 7) :
        s j*s (j+1)*w j*w (j+1) =
          ((s₀ j : ℚ)*(s₀ (j+1) : ℚ)*w j*w (j+1))/N^2 := by
      dsimp only [s]
      field_simp
    simp only [cyc,z,L,R,div_mul_eq_mul_div,←Finset.sum_div,←add_div]
  have total : z+(∑ j,L j)+(∑ j,R j)+(∑ j,s j*s (j+1))=(e : ℚ)/N^2 := by
    have W : (Sum.elim ![(1:ℚ),1] (fun _ : Fin 7 => 1) : Fin 2 ⊕ Fin 7 → ℚ) = fun _ => 1 := by
      funext x
      cases x with
      | inl i => fin_cases i <;> rfl
      | inr j => rfl
    have hh := qform 1 1 (fun _ => 1)
    dsimp only at hh
    simp only [W,mul_one] at hh
    have h : (∑ x,∑ y,(B x y : ℚ))=2*(e : ℚ) := by exact_mod_cast hedge
    rw [h] at hh
    simpa only [mul_one] using (lifted 1 1 (fun _ => 1)).trans
      (congrArg (fun t : ℚ => t/N^2) (show _=(e : ℚ) by simp only [mul_one]; linarith only [hh]))
  have denlo : (197/2000 : ℚ)<z+(∑ j,L j)+(∑ j,R j)+(∑ j,s j*s (j+1)) := by
    have h : (197:ℚ)*N^2<2000*(e : ℚ) := by dsimp only [N]; exact_mod_cast helo
    rw [total,lt_div_iff₀ N₂]
    linarith only [h]
  have denhi : z+(∑ j,L j)+(∑ j,R j)+(∑ j,s j*s (j+1)) ≤ (1/9 : ℚ) := by
    have h : (9:ℚ)*(e : ℚ) ≤ N^2 := by dsimp only [N]; exact_mod_cast hehi
    rw [total,div_le_iff₀ N₂]
    linarith only [h]
  have hNhalf : (↑(n/2) : ℚ) ≤ N/2 := by
    have h : 2*(n/2) ≤ n := by omega
    have hr : 2*(↑(n/2):ℚ) ≤ N := by dsimp only [N]; exact_mod_cast h
    linarith
  have amin : a ≤ (13/50 : ℚ) := by
    have h : (50:ℚ)*(a₀:ℚ) ≤ 13*N := by dsimp only [N]; exact_mod_cast ha
    exact (div_le_iff₀ Np).2 (by linarith)
  have blo : (8/25:ℚ) < b := by
    have h : (8:ℚ)*N < 25*(b₀:ℚ) := by dsimp only [N]; exact_mod_cast hband
    exact (lt_div_iff₀ Np).2 (by linarith)
  have bmax : b < (69/200 : ℚ) := by
    have h : (200 : ℚ)*(b₀ : ℚ)<69*N := by dsimp only [N]; exact_mod_cast hb
    exact (div_lt_iff₀ Np).2 (by linarith)
  have kmin : a < s 0+s (0+2)+s (0+4) := by
    rw [tr]
    exact div_lt_div_of_pos_right (by exact_mod_cast hk.1) Np
  have kmax : s 0+s (0+2)+s (0+4) ≤ b := by
    rw [tr]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hk.2) Np.le
  have kc : (15/31:ℚ) ≤ a+(s 0+s (0+2)+s (0+4)) := by
    have h₁ : 15*n ≤ 31*(n/2) := by omega
    have h₂ : (15:ℚ)*N ≤ 31*(↑(n/2):ℚ) := by dsimp only [N]; exact_mod_cast h₁
    have h₃ : (↑(n/2):ℚ) ≤ (a₀ : ℚ)+(s₀ 0+s₀ (0+2)+s₀ (0+4) : ℕ) := by exact_mod_cast hcover
    rw [tr]
    simp only [a, ←add_div,le_div_iff₀ Np]
    linarith only [h₂,h₃]
  have bq (j : Fin 7) : b+(s (j+1)+s (j-1)) < (1/2 : ℚ) := by
    let q₀ := b₀+(s₀ (j+1)+s₀ (j-1))
    have h : 2*((s₀ j)*q₀) ≤ s₀ j*(n-1) := by
      have h' := (hcap j).1
      change 2*B (.inr j) (.inl 0)+2*s₀ j*q₀ ≤ s₀ j*(n-1) at h'
      rw [Nat.mul_assoc 2] at h'
      omega
    have h' : 2*q₀ ≤ n-1 := Nat.le_of_mul_le_mul_left
      (by simpa only [Nat.mul_assoc,Nat.mul_left_comm 2] using h) (hpos j)
    have ht : 2*q₀ < n := by omega
    have hq : (2:ℚ)*(q₀:ℚ) < N := by dsimp only [N]; exact_mod_cast ht
    simp only [b,s,←add_div,div_lt_iff₀ Np] at ⊢
    simp only [q₀,Nat.cast_add] at hq
    linarith
  have cap (j : Fin 7) :
      L j ≤ s j*(1/2-b-(s (j+1)+s (j-1))) ∧
      R j ≤ s j*(1/2-a-(s (j+1)+s (j-1))) := by
    have one (r p : ℕ)
        (h : 2*p+2*s₀ j*(r+(s₀ (j+1)+s₀ (j-1))) ≤ s₀ j*(n-1)) :
        (p : ℚ)/N^2 ≤ s j*(1/2-(r : ℚ)/N-(s (j+1)+s (j-1))) := by
      have h' : 2*p+2*s₀ j*(r+(s₀ (j+1)+s₀ (j-1))) ≤ s₀ j*n :=
        h.trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
      have hr : (2:ℚ)*p+2*(s₀ j:ℚ)*((r:ℚ)+((s₀ (j+1):ℚ)+s₀ (j-1))) ≤ (s₀ j:ℚ)*N := by
        dsimp only [N]; exact_mod_cast h'
      simp only [s]
      field_simp
      nlinarith only [hr]
    exact ⟨one b₀ (U j) (by simpa only [symU] using (hcap j).1),
      one a₀ (V j) (by simpa only [symV] using (hcap j).2)⟩
  have deg (j : Fin 7) : L j+R j+s j*(s (j+1)+s (j-1)) ≤ (69/200 : ℚ)*s j := by
    have H : 200*(U j+V j+s₀ j*(s₀ (j-1)+s₀ (j+1))) ≤ 69*n*s₀ j := by
      simpa only [Fintype.sum_sum_type,Fin.sum_univ_two,cycrow,symU,symV] using hdeg (.inr j)
    have Hr : (200:ℚ)*((U j : ℚ)+(V j : ℚ)+(s₀ j : ℚ)*((s₀ (j-1):ℚ)+(s₀ (j+1):ℚ))) ≤ 69*N*(s₀ j : ℚ) := by dsimp only [N]; exact_mod_cast H
    simp only [L,R,s,←add_div,div_mul_div_comm,←pow_two]
    field_simp
    nlinarith only [Hr]
  have pair (j k : Fin 7) (hk : k=j+1 ∨ k=j+3) :
      L k+R k ≤ s k*(1/2-(s j+s (j+2)+s (j+4))) := by
    let t := s₀ j+s₀ (j+2)+s₀ (j+4)
    have h := (_hpair j k hk).trans (Nat.mul_le_mul_left _ (Nat.sub_le n 1))
    have hr : (2:ℚ)*((U k:ℚ)+V k)+2*(s₀ k:ℚ)*(t:ℚ) ≤ (s₀ k:ℚ)*N := by
      have h' : 2*(U k+V k)+2*s₀ k*t ≤ s₀ k*n := by
        simpa only [t,Fintype.sum_sum_type,Fin.sum_univ_two,symU,symV] using h
      dsimp only [N]
      exact_mod_cast h'
    rw [tr]
    simp only [L,R,s]
    field_simp
    nlinarith only [hr]
  have link (j : Fin 7) :
      s (j+1)*L j+s j*L (j+1) ≤ a*s j*s (j+1) ∧
      s (j+1)*R j+s j*R (j+1) ≤ b*s j*s (j+1) := by
    have one (p : ℕ) (F : Fin 7 → ℕ)
        (h : s₀ (j+1)*F j+s₀ j*F (j+1) ≤ p*s₀ j*s₀ (j+1)) :
        s (j+1)*((F j : ℚ)/N^2)+s j*((F (j+1):ℚ)/N^2) ≤ ((p:ℚ)/N)*s j*s (j+1) := by
      have hr : (s₀ (j+1):ℚ)*F j+(s₀ j:ℚ)*F (j+1) ≤ (p:ℚ)*s₀ j*s₀ (j+1) := by exact_mod_cast h
      simp only [s]
      field_simp
      nlinarith only [hr]
    exact ⟨one a₀ U (hadj 0 j),one b₀ V (hadj 1 j)⟩
  have rootA : a < 50*(1/2-b)*z := by
    have h := hrootCuts 0
    have h' : N^2*(a₀:ℚ) < 50*((↑(n/2):ℚ)-(b₀:ℚ))*(Z:ℚ) := h
    have ht := mul_le_mul_of_nonneg_right hNhalf (Nat.cast_nonneg (α:=ℚ) Z)
    simp only [a,b,z]
    field_simp
    nlinarith only [h',ht]
  have rootB : b < 50*(1/2-a)*z := by
    have h := hrootCuts 1
    have h' : N^2*(b₀:ℚ) < 50*((↑(n/2):ℚ)-(a₀:ℚ))*(Z:ℚ) := by
      simpa only [show (1:Fin 2)-1=0 by decide,symZ] using h
    have ht := mul_le_mul_of_nonneg_right hNhalf (Nat.cast_nonneg (α:=ℚ) Z)
    simp only [a,b,z]
    field_simp
    nlinarith only [h',ht]
  let S (F : Fin 7 → ℚ) (j : Fin 7) := F j + F (j+2) + F (j+4)
  let S₀ (F : Fin 7 → ℕ) (j : Fin 7) := F j + F (j+2) + F (j+4)
  let K := s₀ 0+s₀ (0+2)+s₀ (0+4)
  let k := s 0+s (0+2)+s (0+4)
  have trU (j : Fin 7) : S L j = (S₀ U j : ℚ)/N^2 := by
    simp only [S,S₀,L,Nat.cast_add,add_div]
  have trV (j : Fin 7) : S R j = (S₀ V j : ℚ)/N^2 := by
    simp only [S,S₀,R,Nat.cast_add,add_div]
  have pcut : k < 50*(1/2-b)*S R 0 := by
    have hp : N^2*(K:ℚ) < 50*(S₀ V 0:ℚ)*((↑(n/2):ℚ)-(b₀:ℚ)) := by
      have le : b₀ ≤ n/2 := by dsimp only [b₀]; omega
      change n^2*K < 50*S₀ V 0*(n/2-b₀) at hPeakR
      have hh := Nat.cast_lt (α:=ℚ).mpr hPeakR
      push_cast [Nat.cast_sub le] at hh
      exact hh
    have ht := mul_le_mul_of_nonneg_right hNhalf (Nat.cast_nonneg (α:=ℚ) (S₀ V 0))
    rw [trV]
    change (s 0+s (0+2)+s (0+4)) < _
    rw [tr]
    simp only [b]
    field_simp
    nlinarith only [hp,ht]
  have pord : S L 0 ≤ S R 0 := by
    rw [trU,trV]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hPlt) N₂.le
  let J₀ := s₀ 0*(s₀ (0+1)+s₀ (0-1))+s₀ 2*(s₀ (2+1)+s₀ (2-1))+s₀ 4*(s₀ (4+1)+s₀ (4-1))
  have hJ : (∑ j : Fin 7,s₀ j*s₀ (j+1)) = J₀+s₀ 5*s₀ 6 := by
    simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
    change s₀ 0*s₀ 1+(s₀ 1*s₀ 2+(s₀ 2*s₀ 3+(s₀ 3*s₀ 4+
      (s₀ 4*s₀ 5+(s₀ 5*s₀ 6+s₀ 6*s₀ 0))))) =
      s₀ 0*(s₀ 1+s₀ 6)+s₀ 2*(s₀ 3+s₀ 1)+s₀ 4*(s₀ 5+s₀ 3)+s₀ 5*s₀ 6
    ring
  have jeq : (∑ j,s j*s (j+1))-s 5*s 6 = (J₀:ℚ)/N^2 := by
    rw [ecyc,hJ]
    simp only [Nat.cast_add,Nat.cast_mul,s]
    field_simp
    ring
  have pcap (r p : ℕ) (h : p+J₀ ≤ K*((n-1)/2-r)) :
      (p:ℚ)/N^2 + ((∑ j,s j*s (j+1))-s 5*s 6) ≤ k*(1/2-(r:ℚ)/N) := by
    have hn' : ((n-1)/2:ℕ) ≤ n/2 := by omega
    have hn'' : (↑((n-1)/2):ℚ) ≤ N/2 := (Nat.cast_le.mpr hn').trans hNhalf
    have hp : (p:ℚ)+(J₀:ℚ) ≤ (K:ℚ)*(N/2-(r:ℚ)) := by
      have hr : r ≤ (n-1)/2 := by
        by_contra! hh
        rw [Nat.sub_eq_zero_of_le hh.le,mul_zero] at h
        have hk0 : 0 < K := by dsimp only [K]; have h0 := hpos 0; change 0 < s₀ 0 at h0; omega
        have hJ0 : 2*K ≤ J₀ := _hJ
        have hj : 0 < J₀ := by omega
        exact (not_le_of_gt hj) (by omega)
      have hh := Nat.cast_le (α:=ℚ).mpr h
      push_cast [Nat.cast_sub hr] at hh
      exact hh.trans (mul_le_mul_of_nonneg_left (sub_le_sub_right hn'' _) (Nat.cast_nonneg _))
    rw [jeq]
    change _ ≤ (s 0+s (0+2)+s (0+4)) * _
    rw [tr]
    field_simp
    change _ ≤ _ at hp
    nlinarith only [hp]
  have pcA : S L 0+((∑ j,s j*s (j+1))-s 5*s 6) ≤ k*(1/2-b) := by
    rw [trU]; exact pcap b₀ (S₀ U 0) hP0
  have pcB : S R 0+((∑ j,s j*s (j+1))-s 5*s 6) ≤ k*(1/2-a) := by
    rw [trV]; exact pcap a₀ (S₀ V 0) hP1
  have tc (x : Fin 2) (j : Fin 7) (h : j=0 ∨ 1/2 ≤ (m (.inl x):ℚ)/N+(s j+s (j+2)+s (j+4))) :
      (m (.inl x):ℚ)/N < 50*(1/2-(s j+s (j+2)+s (j+4))) *
        ((B (.inl x) (.inr j)+B (.inl x) (.inr (j+2))+B (.inl x) (.inr (j+4)) : ℕ):ℚ)/N^2 := by
    let t := s₀ j+s₀ (j+2)+s₀ (j+4)
    let X := B (.inl x) (.inr j)+B (.inl x) (.inr (j+2))+B (.inl x) (.inr (j+4))
    have hh : n/2 ≤ m (.inl x)+t := by
      rcases h with rfl|h
      · have hab : a₀ ≤ b₀ := hk.1.le.trans hk.2
        fin_cases x
        · exact hcover
        · exact hcover.trans (Nat.add_le_add_right hab _)
      · rw [tr,←add_div,le_div_iff₀ Np] at h
        have h' : (↑(n/2):ℚ) ≤ (m (.inl x):ℚ)+(t:ℚ) := hNhalf.trans (by linarith only [h])
        exact_mod_cast h'
    have ht := mul_le_mul_of_nonneg_right hNhalf (Nat.cast_nonneg (α:=ℚ) X)
    have hh' := htripleCuts x j hh
    rw [tr]
    change _ < 50*(1/2-(t:ℚ)/N)*(X:ℚ)/N^2
    field_simp
    dsimp only [t,X,N] at ht hh' ⊢
    nlinarith only [ht,hh']
  have tcA (j : Fin 7) (h : j=0 ∨ 1/2 ≤ a+(s j+s (j+2)+s (j+4))) :
      a < 50*(1/2-(s j+s (j+2)+s (j+4)))*S L j := by
    rw [trU,←mul_div_assoc]
    exact tc 0 j h
  have tcB (j : Fin 7) (h : j=0 ∨ 1/2 ≤ b+(s j+s (j+2)+s (j+4))) :
      b < 50*(1/2-(s j+s (j+2)+s (j+4)))*S R j := by
    rw [trV,←mul_div_assoc]
    exact tc 1 j h
  have bad (u v : ℚ) (w : Fin 7 → ℚ) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hv0 : 0 ≤ v) (hv1 : v ≤ 1)
      (hw : ∀ j,0 ≤ w j ∧ w j ≤ 1) :
      (1/50:ℚ)< z*u*v+(∑ j,L j*w j)*u+(∑ j,R j*w j)*v+∑ j,s j*s (j+1)*w j*w (j+1)
        +(69/200)*max 0 (1/2-(a*u+b*v+∑ j,s j*w j)) := by
    let W : Fin 2 ⊕ Fin 7 → ℚ := Sum.elim ![u,v] w
    have hW : ∀ x, 0 ≤ W x ∧ W x ≤ 1 := by
      intro x
      cases x with
      | inl j => fin_cases j; exact ⟨hu0,hu1⟩; exact ⟨hv0,hv1⟩
      | inr j => exact hw j
    have weight : (∑ x,(m x:ℚ)*W x) = N*(a*u+b*v+∑ j,s j*w j) := by
      have entry (t : ℕ) (w : ℚ) : N*((t:ℚ)/N*w) = (t:ℚ)*w := by
        rw [← mul_assoc, ← mul_div_assoc, mul_div_cancel_left₀ _ Np.ne']
      simp only [Fintype.sum_sum_type,Fin.sum_univ_two,W,Sum.elim_inl,Sum.elim_inr,
        Matrix.cons_val_zero,Matrix.cons_val_one,a,b,s, mul_add,Finset.mul_sum,entry]
      rfl
    have h := hpad W hW
    change N^2 < 25*(∑ x,∑ y,(B x y:ℚ)*W x*W y)
      +(69/4)*N*max 0 ((↑(n/2):ℚ)-∑ x,(m x:ℚ)*W x) at h
    have hp : max 0 ((↑(n/2):ℚ)-∑ x,(m x:ℚ)*W x) ≤
        N*max 0 (1/2-(a*u+b*v+∑ j,s j*w j)) := by
      rw [mul_max_of_nonneg _ _ Np.le, mul_zero, weight]
      apply max_le_max_left
      linarith only [hNhalf]
    rw [lifted]
    rw [qform u v w, weight] at h
    have hpp := mul_le_mul_of_nonneg_left hp (show 0 ≤ (69/4)*N by positivity)
    rw [weight] at hpp
    let F : ℚ := (Z : ℚ)*u*v+(∑ j,(U j : ℚ)*w j)*u+(∑ j,(V j : ℚ)*w j)*v+
          ∑ j,(s₀ j : ℚ)*(s₀ (j+1) : ℚ)*w j*w (j+1)
    let G : ℚ := max 0 (1/2-(a*u+b*v+∑ j,s j*w j))
    change N^2 < 25*(2*F)+(69/4)*N*max 0
      ((↑(n/2):ℚ)-N*(a*u+b*v+∑ j,s j*w j)) at h
    change _ ≤ (69/4)*N*(N*G) at hpp
    have hCut : N^2 < 50*F+(69/4)*N^2*G := by nlinarith only [h,hpp]
    change (1/50:ℚ) < F/N^2+(69/200)*G
    calc
      (1/50:ℚ) = N^2/(50*N^2) := by field_simp
      _ < (50*F+(69/4)*N^2*G)/(50*N^2) :=
        div_lt_div_of_pos_right hCut (by positivity)
      _ = F/N^2+(69/200)*G := by field_simp; ring
  have bmin : (33/100 : ℚ) < b := by
    have h : (33:ℚ)*N < 100*(b₀:ℚ) := by dsimp only [N]; exact_mod_cast hn.2
    exact (lt_div_iff₀ Np).2 (by linarith only [h])
  exact Erdos128H3Certificate.fromMass Erdos128H3Certificate.closeModel a b z s L R a4 amin blo bmax bmin bmax.le
    mass kmin kmax kc ktop spos bq elo ehi denlo denhi PosZ capA capB Pos cap deg degreeA degreeB
    (fun j => ⟨pair j (j+1) (Or.inl rfl),pair j (j+3) (Or.inr rfl)⟩) link
    rootA rootB pcut pord pcA pcB tcA tcB bad
