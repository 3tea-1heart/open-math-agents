import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1

/-! Normalize the masses and edge counts. Cover the mass box with rational
intervals. Each leaf gives a nonnegative linear combination of cut and degree
bounds whose lower bound exceeds its right-hand side. -/

open scoped BigOperators

namespace Erdos128H2Certificate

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

private def initial : Box := ⟨![0,0,0,0,0,0,0,denom/4,13*denom/40],
  ![7*denom/40,7*denom/40,7*denom/40,7*denom/40,7*denom/40,7*denom/40,7*denom/40,13*denom/50,33*denom/100]⟩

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
      (cond (Nat.beq t 7) (rowDeg (Nat.mod a 7))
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
  · exact good_deg F (Nat.mod_lt _ (by decide))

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
private def box0 : ℕ × ℕ := (15290928978655972629713979079015793145241775501870468089771437403806660152513910046720,15526174039933476527635064053342037240829488351467392029409381987020027657755811545088)
private def data0 : Tree :=
  .split 6
   (.leaf [1509440,616576,8605764,8605892,717126,6549828,6549956,2773830,9323076,9323332,11470868,44609560,65552410,332668335829,109806639573,83351617965,90888782261,131202640171,150472343899,10912384347,27946242391])
   (.narrow [⟨8,0,false,17776640⟩]
    (.split 2
     (.narrow [⟨2,0,false,25395200⟩,⟨2,4,false,40632320⟩,⟨18,6,true,30474240⟩]
      (.leaf [10304,18560,3200,69700,69828,24902,49476,49604,45894,90692,33474,5446,95044,141332,811034,5800740353,4636174037,1478803885,1487784373,173658443,2172240219,433707351,817056215,687880543]))
     (.narrow [⟨16,4,true,45711360⟩,⟨2,0,false,20316160⟩]
      (.split 1
       (.split 3
        (.leaf [16448,4224,2944,9216,92228,92356,35142,16838,106820,49604,70212,66244,58694,119620,131092,464920,249882,498146817,93691409,286157449,558057045,209006293,1961107925,2114409109,1074053797,1577372069,761577909,2711865675,2624450123,422003035,753148247,69519735])
        (.split 5
         (.leaf [16448,6272,2560,3072,3200,86084,86212,22854,88388,53636,27076,17222,41540,15044,87366,109380,116756,256024,667674,1637195329,1621005973,1551183573,1826890197,369412517,952418741,2652907851,220676443,749396319])
         (.split 6
          (.leaf [1697856,434304,214016,6441028,6441156,2664774,5101892,3922372,4004678,7369284,1180742,2519748,589126,9329476,11542548,42659864,65959962,11973762561,85448967809,4116629057,4105836181,85445373525,259114122965,25777483477,10819477973,167170589101,112967598517,211068576091,94659160407])
          (.narrow [⟨8,0,false,26664960⟩,⟨18,4,true,44441600⟩]
           (.leaf [1646656,665728,379904,4100164,4100292,4360518,3801412,3340676,4660038,3951108,5077572,416774,5407428,554310,8561476,12068884,37261336,68970522,53705451137,1163839041,122365161025,123488900757,53702880853,218312312533,114959892909,194504868277,9632055627,124841191771,146173423967])))))
       (.split 3
        (.split 5
         (.leaf [16448,8320,2560,5120,3200,98372,98500,12614,92484,78276,21318,31300,2756,99654,111428,116756,251928,661530,1435868737,1420488341,1618292437,2162434517,482658741,482656693,3055561035,295946587,413851999])
         (.split 6
          (.leaf [16448,4224,5120,75844,75972,24902,6598,22852,39364,74566,82500,60100,17734,99140,122900,458776,471066,162602497,755789457,155403857,347739797,955313749,1349856981,686039509,1342489253,1308936613,1499775413,100373075,1282272843,2502377819,236988759,539908447])
          (.narrow [⟨8,0,false,26664960⟩,⟨18,4,true,44441600⟩]
           (.leaf [1695808,731264,279040,381952,9674820,9674948,643398,3080516,3291588,7473990,1921540,3373636,3259076,5879110,10191684,11937812,27443224,68210714,23916457537,23904743057,140614256209,164431410821,23912044117,159592056533,124837038549,70900828581,102699942325,43790467403,273294385499,16921751903]))))
        (.split 5
         (.leaf [1290304,1290368,287232,130048,216192,7309380,7309508,2210118,5974340,299396,5675460,3543878,8186436,3386050,1332550,9517892,14159892,80916506,541530801665,463998365397,134096406965,134096404917,66137598299,195761362283,160874342751])
         (.split 6
          (.leaf [1144896,1667200,238592,6105156,6105284,4739398,4565316,250244,4313540,6280006,10117700,853318,10859332,14215188,81229850,495024358913,19816498817,10092031553,10074920597,19815382613,419370970837,46454284757,149588066733,181955510709,200070873435,39629891927,116235589983])
          (.narrow [⟨8,0,false,26664960⟩,⟨18,4,true,44441600⟩]
           (.leaf [10304,14464,7168,69700,69764,18758,4356,63812,70020,19206,98820,62084,32006,86852,122900,698394,231456,767575553,4052233793,4037559957,1352495581,1030013365,614298071,203741559,412971359])))))))))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok0 : Closed box0.1 box0.2 := closed (t := data0) (by decide +kernel)

private def box1 : ℕ × ℕ := (15290928978655972629713979079041773733708017523922324441716094989185196589194678927360,15526174039933476527523478275574673544562096525827078050234897796510286959953252876288)
private def data1 : Tree :=
  .split 0
   (.narrow [⟨2,2,false,25395200⟩,⟨2,4,false,40632320⟩,⟨16,2,true,30474240⟩,⟨16,4,true,45711360⟩,⟨2,0,false,25395200⟩,⟨2,2,false,30474240⟩,⟨2,4,false,45711360⟩,⟨2,7,true,101580800⟩]
    (.leaf [3072]))
   (.split 2
    (.narrow [⟨2,4,false,40632320⟩]
     (.leaf [8256,16512,65604,65732,47430,43332,8580,35268,70470,104964,35458,9542,113476,126996,729114,141344,4525671937,3696649941,1623976405,1478803901,569231797,752468315,577619291,1027201367]))
    (.narrow [⟨16,4,true,45711360⟩]
     (.split 1
      (.split 3
       (.leaf [16448,2176,7040,5120,51268,10436,59718,59716,86468,17222,96836,88772,99140,3654,137236,616472,219162,772231817,496344581,289621653,282422869,477441749,954474965,2638529189,136626677,2831466925,286265929,3098716755,1680759131,1571014999,405067191])
       (.split 5
        (.leaf [16448,2176,49220,49348,55622,57668,61828,43846,31686,72196,19012,62148,97092,124948,372760,518170,1035017729,1105511073,1158442645,1085937237,1752510165,350495189,763977133,1757725101,158161481,570737077,1012228691,1613650267,1571014999])
        (.split 6
         (.leaf [18496,4224,4992,3264,63556,65732,8518,67908,67972,11078,78404,19140,82756,11846,116756,434200,671770,1100324481,1015223893,78310997,2758262485,828691885,807720381,90489261,1443152297,974887251,1764180311])
         (.leaf [1589312,565376,84864,2715716,2795716,7412038,9677124,9138564,531270,9138692,539654,4606660,6550340,4189766,12048404,28311576,68853786,90753220241,112287823441,112294315653,90745171525,163015110357,80881131989,303221227949,13925401001,77715102043,136929593687]))))
      (.split 3
       (.split 5
        (.leaf [14400,10368,5120,84036,78020,31046,4550,57668,55748,47942,45572,66116,35524,113476,151572,647194,1169235457,4592780801,353136277,146413141,3161796309,686039509,402765493,816104101,2217001389,225270345,570133065,1443152309,688921171,2762662235,967035223])
        (.split 6
         (.leaf [16448,8320,4992,59460,59588,31046,47428,47556,43846,90692,4804,84804,17990,126996,278552,725018,1908426241,831889025,813897301,3362242261,1556403629,136626677,673497533,1949194587,824656215,1344591287])
         (.leaf [1611840,598144,232448,5468228,5468356,2627910,3475780,3131780,4635462,7952900,5841604,9839428,12277780,38027288,67743770,123237576321,45520995985,9014623877,46856681029,121811179093,210796621525,82059733,13828071093,105698869693,12426846793,115238814125,10340360787,179191865691,143237826903,38455790007])))
       (.split 5
        (.leaf [1124416,1419392,6303812,6303940,4161862,6113604,5630340,4352838,9982532,484358,805506,10466116,14237716,81354778,527437940225,451918769877,40951357909,86394887597,167046857133,89557090741,203552383323,9558226267,129816054103])
        (.split 6
         (.leaf [890944,1542272,78528,91328,4948036,4948164,4938054,6308164,6308228,3578630,9886212,905858,10859332,14397460,82272282,550590498305,471782993621,53240714669,146970821053,103773684141,118181747035,49732474283,237718946135])
         (.leaf [10304,14464,3072,59460,59588,33094,69956,70020,23302,92676,51844,78660,58950,124948,712730,196640,767575553,4119342721,4104668757,740611517,1009041909,81498589,358924717,1222351319,639342935])))))))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok1 : Closed box1.1 box1.2 := closed (t := data1) (by decide +kernel)

private def box2 : ℕ × ℕ := (15290928978655972629825564856835118018441651371614494772835236765073473723678009016320,15526174039933476527635064053368017829295730373519248381353852188896523826914500968448)
private def data2 : Tree :=
  .narrow [⟨2,0,false,25395200⟩,⟨2,4,false,40632320⟩,⟨18,6,true,30474240⟩]
   (.split 1
    (.split 3
     (.leaf [1175616,1480832,3072,318592,8173636,8173764,2564422,5804356,5804484,4932422,10013188,726342,8948548,2025030,13977620,79876122,435700123137,74982637185,74978356821,348099339989,109937682901,190199415213,137941076405,267848890715,25398204759])
     (.leaf [761920,1716352,330752,5748804,5748932,5028166,5749060,5749124,4735750,293702,10752516,4166274,27910,10777412,12541972,71673882,19165216,429123454465,347226924757,200333322709,96102302141,67879422389,38283106647,126510291295]))
    (.split 3
     (.split 5
      (.leaf [8256,18560,5120,63556,63684,31046,43332,43460,52038,102916,15750,95044,145428,829466,4928325121,1095777857,620230293,4166411989,1411695021,2035141045,2105131355,232380759,78858711,1291860319])
      (.leaf [12352,16512,61508,61636,26950,53572,53636,123396,68228,83334,54084,52742,124948,712730,106528,3176152705,2702714433,3168810565,945186517,99474869,740611517,683983277,1575864757,980779355,712635739]))
     (.leaf [10304,12416,88068,39044,49348,14596,74052,88452,13062,31622,88580,41604,19718,11012,78660,116756,663578,290848,834684417,2840608321,1024992849,3839899285,907657685,685359581,951273943])))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok2 : Closed box2.1 box2.2 := closed (t := data2) (by decide +kernel)

private def box3 : ℕ × ℕ := (15290928978655972629825564856835118018441651371614494772835424148575513991200088473600,15526174039933476527635064053368017829295730373519248381354039572398564094436580425728)
private def data3 : Tree :=
  .narrow [⟨16,4,true,45711360⟩,⟨2,0,false,20316160⟩]
   (.split 1
    (.split 3
     (.split 5
      (.split 6
       (.leaf [16448,2176,2944,7168,77892,55492,26950,12742,18756,55748,49990,96772,68228,31428,97092,133140,598040,249882,294308489,753987221,686878293,276115157,887366101,2762261157,1814348205,771459657,1376043445,2303025747,2561335643,639641943])
       (.narrow [⟨8,0,false,26664960⟩,⟨18,4,true,44441600⟩]
        (.leaf [1603648,1228928,138112,629760,6101060,6101188,4960582,4677956,4678084,6384454,7354884,12235396,3656966,10376004,12804116,5146648,73170970,400926713473,25926057537,25928801813,58199174741,316842235477,18730550997,153279054253,87745151413,199936010587,78117128567,61949167967])))
      (.split 6
       (.leaf [1480768,1208448,238464,427008,6191172,6191300,4946246,5841220,5841284,5296966,10080772,11561604,7670596,3339846,12990484,3006488,74229786,64245218945,378847897153,64247963157,6525349525,308118584981,46849666773,24832688573,191407374765,202881294683,48555370839,114020370871])
       (.narrow [⟨8,0,false,26664960⟩,⟨18,4,true,44441600⟩]
        (.leaf [18496,10368,7168,47172,51396,16710,51524,51588,17222,78340,137860,34054,111364,139284,790554,4581762689,4581762625,964304405,606388669,1422180781,291815849,1427990875,337955255,1344588151,911567191]))))
     (.split 5
      (.split 6
       (.leaf [1620032,551040,222208,3203140,3203268,5175622,6928708,6717828,1512262,8073732,211974,5995204,140614,9005892,12228628,34627608,69877786,85317402241,29546260113,81622738513,81621970565,29545492037,85307561557,204287061717,227042181549,44459934133,104969462107,121435597143,68722514271])
       (.narrow [⟨8,0,false,26664960⟩,⟨18,4,true,44441600⟩]
        (.leaf [14400,10368,3072,57412,57540,72004,72068,27462,76292,123524,46342,97028,137236,778266,432031233,4518329921,4510987921,429235717,2294596013,235192757,102596939,1830644059,345862615,1009047927,335555935])))
      (.split 6
       (.leaf [1404992,1091712,105344,144384,5214276,5277892,670022,8622404,8622468,404230,9026052,13105796,8321860,3100166,13666324,78096410,447839485569,447832143441,88207629829,17584931317,271948497325,10637066665,162280431963,106336102743,14095275447,4057819479])
       (.narrow [⟨8,0,false,26664960⟩,⟨18,4,true,44441600⟩]
        (.leaf [1011776,2424960,433152,348228,348356,5742918,2539844,2539908,8608518,10828292,2958598,3147142,10050308,1097222,14436372,82497562,1175584,79150728705,576147957313,473065076369,178109333949,71762756013,93552167351,118248229239,199648882015])))))
    (.split 3
     (.split 5
      (.split 6
       (.leaf [1728576,630912,390144,8704068,8704196,1849668,1849796,6554438,7961092,330308,6740676,169286,8729412,12304404,31787032,70314010,38945177217,97191227025,84708978257,84709746309,97191994949,38935336533,182409572053,47882488245,78594080173,145190338997,285232021851,808343903])
       (.narrow [⟨8,0,false,26664960⟩,⟨18,4,true,44441600⟩]
        (.leaf [14400,12416,5120,69700,69828,24902,53572,51652,86532,133764,40198,15750,94980,135188,770074,163595777,4853874241,429235729,4443879045,1277477293,1510261173,505250123,100981083,1771921755,402664799,412971359])))
      (.split 6
       (.leaf [14400,12416,5120,79940,80068,12614,57668,39300,18884,90628,131716,82756,34310,137236,780314,163595777,4518329985,764780049,4510987845,136626677,1891942829,2636595547,169879895,1143264695])
       (.narrow [⟨8,0,false,26664960⟩,⟨18,4,true,44441600⟩]
        (.leaf [10304,22656,5120,69636,69828,26950,16708,16772,33542,117252,21766,66950,86788,11782,137236,778266,55328,6662137409,4510987909,1680130493,1210669403,563962203,1545914807,136628599,412971359]))))
     (.split 5
      (.leaf [1003584,1265792,189440,8278020,4132996,4145348,69894,201094,8278340,8278404,1147654,2661254,10236420,6120068,249222,8278852,11880468,67889178,26486816,74989979137,310333423169,80616105553,389313214101,6591362645,53890828789,104569999837,64257049013,30347598295])
      (.leaf [10304,12416,47108,36932,82052,2244,31046,69956,70020,49926,13190,115204,103044,84740,114708,651290,223264,230704641,3377479297,421013137,2762491477,2232758613,874824125,469773659,606390711,349936087]))))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok3 : Closed box3.1 box3.2 := closed (t := data3) (by decide +kernel)

private def box4 : ℕ × ℕ := (15290928978655972629713979079015793145241775501871876500294314975800899049643210997760,15526174039933476527635064053342037240829488351468800439932259559014266554885112496128)
private def data4 : Tree :=
  .split 6
   (.split 0
    (.narrow [⟨2,2,false,25395200⟩,⟨2,4,false,40632320⟩,⟨16,2,true,30474240⟩,⟨16,4,true,45711360⟩,⟨2,0,false,25395200⟩,⟨2,2,false,30474240⟩,⟨2,4,false,45711360⟩,⟨2,7,true,101580800⟩]
     (.leaf [3072]))
    (.split 2
     (.narrow [⟨2,4,false,40632320⟩]
      (.leaf [10304,14464,75844,75972,39238,76036,76164,11014,29510,102980,53890,13638,115524,114708,651290,249888,3787474433,3025561301,2160847317,492543413,687036853,289003863,1047750999]))
     (.narrow [⟨16,4,true,45711360⟩]
      (.leaf [1077312,1288320,6019140,6019268,4936006,8507652,8507780,2448134,10955332,3531394,10955588,12314644,70367258,20064288,396240111105,339511422677,179665379797,78138100149,3781479853,79950037421,67941681495,93853555031]))))
   (.narrow [⟨8,0,false,17776640⟩]
    (.split 2
     (.narrow [⟨2,0,false,25395200⟩,⟨2,4,false,40632320⟩,⟨18,6,true,30474240⟩]
      (.leaf [10304,14464,5248,77892,78020,31046,4356,74052,78212,33542,2950,6660,100932,49858,5446,111428,114708,655386,260128,3653256705,89144849,2958452437,2429282773,418601397,548260277,1016715615]))
     (.narrow [⟨16,4,true,45711360⟩,⟨2,0,false,20316160⟩]
      (.split 1
       (.split 3
        (.split 5
         (.leaf [821312,1718400,113792,4579396,4579524,4174150,3756292,5144900,8900996,1981190,4053894,7912004,3406530,843078,8753988,13848596,79134746,429995869697,132830477841,453797818069,97108935085,162147910069,194558195051,63432268247,140406139231])
         (.split 6
          (.leaf [1105984,1411200,4923460,4923588,5130566,7881028,7633284,2562822,697222,9654852,246790,175430,10054468,14333972,81907738,479656429057,22839049745,41625855569,41625087621,418364337877,27328258517,258247803309,66259829173,52498319707,108861776219,141970909527,50133358943])
          (.narrow [⟨8,0,false,26664960⟩,⟨18,4,true,44441600⟩]
           (.leaf [927808,1441920,4843588,4843716,7106820,2996548,10103172,361222,5358470,7700996,6132356,3847430,8121156,12470292,71260186,16316448,116731692545,233094786625,408636901009,175575148113,128136603053,44170527149,128993554903,31543576951,17515425119,58260812127]))))
        (.leaf [217152,2932864,2771012,2771076,3180806,7776516,3969348,11745668,27398,13300614,3969540,1985092,6947522,5954372,12396564,70832154,8869920,201758623233,435823322641,406217633493,79190868461,104243446189,79937855959,62224308695,110597822831]))
       (.split 3
        (.split 5
         (.leaf [655424,1747072,4583492,4583556,684294,2228550,10203396,10203524,664326,6419334,9726532,5008002,7498564,12539924,71661594,14352416,321883489793,210341215761,410915253973,31752095149,147239256493,8414385515,76573628791,143023380951,27529029983])
         (.leaf [8256,16512,8196,61508,71812,6406,18822,102660,4420,106884,66438,84484,45700,15622,72516,116756,665626,227360,1304446465,1703423553,1561863761,3836233365,618673749,1166632365,203735541,548069847,953915863]))
        (.leaf [6208,24704,63556,47236,8454,18822,110852,39300,74180,111494,64004,21124,66372,118804,679962,202784,2445297153,1561863697,1494754897,618673685,3899666069,1545912813,950723031,752589271,69523823]))))))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok4 : Closed box4.1 box4.2 := closed (t := data4) (by decide +kernel)

private def box5 : ℕ × ℕ := (15290928978655972629713979079041773733708017523923732852238972561179435486323979878400,15526174039933476527635064053368017829295730373520656791876917144392802991565881376768)
private def data5 : Tree :=
  .split 6
   (.split 0
    (.narrow [⟨2,2,false,25395200⟩,⟨2,4,false,40632320⟩,⟨16,2,true,30474240⟩,⟨16,4,true,45711360⟩,⟨2,0,false,25395200⟩,⟨2,2,false,30474240⟩,⟨2,4,false,45711360⟩,⟨2,7,true,101580800⟩]
     (.leaf [3072]))
    (.split 2
     (.narrow [⟨2,4,false,40632320⟩]
      (.leaf [8256,14464,67652,28804,39108,45382,30980,37188,67972,45830,107012,47746,9542,113476,118804,677914,225312,3988801025,3159779029,2227956181,1076150717,166578613,892983639,645097815]))
     (.narrow [⟨16,4,true,45711360⟩]
      (.split 1
       (.split 3
        (.split 5
         (.leaf [907328,1501312,4872260,5179588,5519686,3537156,3447108,5632388,3715846,5779972,3566148,1352710,666242,10699588,14276628,81578010,531867125249,455743975125,33904927189,163911011757,134173999533,52580106665,117175114075,233432140119])
         (.split 6
          (.leaf [626752,2064512,2089028,2089156,6814022,12550404,10486148,891654,9464710,6406660,2065414,2759298,6501188,2405958,13074452,74713114,226052032001,310132096529,43229136465,43242888837,385212559061,165591438765,156934390189,88794625451,183964746071,29083015511])
          (.leaf [8256,18560,51268,51396,115012,106884,2822,86918,70148,9222,45700,64324,44614,120852,690202,167968,1438664193,1166552705,2836932241,3634906705,346572373,1443157421,704954797,749396439,497273175,551262679])))
        (.leaf [131136,3225728,1241156,11049284,10817924,1716998,14422918,6224388,234502,8585858,922306,6458180,11634708,66486298,21522464,149682144769,472598980113,381253136085,150527590893,4563414487,100540277207,55983184343]))
       (.leaf [544832,1775744,9613380,9613444,2275590,524614,6291846,9613572,9613700,2638598,6032262,9613828,4037250,1374914,9614148,9613332,54931482,32043040,122234619393,8548527621,197653964309,216903528149,275362619861])))))
   (.narrow [⟨8,0,false,17776640⟩]
    (.split 2
     (.narrow [⟨2,0,false,25395200⟩,⟨2,4,false,40632320⟩,⟨18,6,true,30474240⟩]
      (.leaf [10304,14464,8196,96324,45188,12484,102724,102788,21254,43910,102916,29316,13574,109380,108564,616474,344096,432031233,1364213313,2766157457,499140101,1423980117,2429282773,169460181,144300383]))
     (.narrow [⟨16,4,true,45711360⟩,⟨2,0,false,20316160⟩]
      (.split 1
       (.split 3
        (.leaf [905280,1622144,7626820,2756740,11383108,10944900,8979334,7911940,439302,4878980,7910212,11792404,67389466,24408096,142434387457,4853874305,45186301505,381595694737,42300620357,299051791957,123111527853,104298373591,22965623255,9286197591])
        (.leaf [6208,26752,45124,115012,115076,129926,66052,15622,76612,5638,120852,696346,206880,2579514881,286795281,3970451089,3970451025,1613021677,1017831895,348481879,484153815]))
       (.leaf [6208,16512,100420,100484,2310,12614,63878,94468,4420,100740,15110,64390,100868,68356,33604,100372,571418,319520,1572881921,223362689,223362625,2292729493,2292729429,2562650581])))))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok5 : Closed box5.1 box5.2 := closed (t := data5) (by decide +kernel)

private def box6 : ℕ × ℕ := (15290928978655972629713979079015793145241775501870468089771437403806736502601342812160,15526174039933476527635064053342037240829488351467392029409381987020104007843244310528)
private def data6 : Tree :=
  .split 6
   (.split 0
    (.narrow [⟨2,2,false,25395200⟩,⟨2,4,false,40632320⟩,⟨16,2,true,30474240⟩,⟨16,4,true,45711360⟩,⟨2,0,false,25395200⟩,⟨2,2,false,30474240⟩,⟨2,4,false,45711360⟩,⟨2,7,true,101580800⟩]
     (.leaf [3072]))
    (.split 2
     (.narrow [⟨2,4,false,40632320⟩]
      (.leaf [888896,1816704,408576,7405636,7026820,1890630,3942724,379398,4321732,4975430,9296452,6265474,9296708,12990484,74235930,14403616,526028654081,425677186773,161151163829,77325359541,12023876021,98731409883,163048783195,19070667223]))
     (.narrow [⟨16,4,true,45711360⟩]
      (.leaf [1122368,1767552,488448,7360580,7360644,3770694,3770628,1425732,5196228,5935942,11131460,2955906,11131716,12513300,71510042,17322016,416104334849,356489965269,150405915093,113236036021,81292214709,51298683227,125461828955,17811360087]))))
   (.narrow [⟨8,0,false,17776640⟩]
    (.split 2
     (.narrow [⟨2,0,false,25395200⟩,⟨2,4,false,40632320⟩,⟨18,6,true,30474240⟩]
      (.leaf [1257536,1472640,74752,765056,8378436,8378564,7854404,7854468,525062,11975236,5487298,8379204,11974676,68423706,26181664,449591657985,363802814165,89805023701,134971873717,1496775133,33373486555,72287996375,28605167967]))
     (.narrow [⟨16,4,true,45711360⟩,⟨2,0,false,20316160⟩]
      (.split 1
       (.split 3
        (.split 5
         (.leaf [1368128,1368192,274944,371712,351360,8104004,2211972,5892292,1001798,6439236,6439364,2667334,7703108,3852994,1404230,9106244,14141460,80807962,540792604161,463394385621,126177561013,126177558965,210993476971,80670059995,132957055327])
         (.split 6
          (.leaf [1349696,1493120,549888,3213316,6432836,8714372,932036,2312516,2863556,6931270,9095748,1647300,742726,9603908,14430228,82456602,439055566337,76991458961,40353613393,40347121285,76992226885,355550441173,34181794229,93852060069,170077241781,63353805275,252759492955,61944519007])
          (.narrow [⟨8,0,false,26664960⟩,⟨18,4,true,44441600⟩]
           (.leaf [10304,16512,7168,92164,92292,8582,53572,53700,31236,45636,55940,29958,25926,88900,126996,727066,180256,834684417,3918016065,4171777669,286795333,1009043957,761579957,1345385947,472172919,614297951]))))
        (.split 5
         (.split 6
          (.leaf [10304,18560,5120,3200,77892,77956,22790,49412,49604,52038,88644,11590,101188,143380,817178,5532304897,4705300181,1422182837,1422180789,84300075,407461227,942561755,1144059243,1680759135])
          (.narrow [⟨8,0,false,26664960⟩,⟨18,4,true,44441600⟩]
           (.leaf [10304,14464,5120,3200,81924,82052,2310,78084,78212,6918,78404,23236,86852,126996,720922,264224,4190127617,700466753,4168101525,1419604445,740606453,137426395,1151168983,203737463])))
         (.leaf [862272,1691776,523264,6397956,2242628,8640644,1411462,8147204,8147332,815878,2022278,8235588,3199620,3632390,8147780,11841556,67661850,26066976,88948622849,321812704833,20020477521,388034479765,46252701269,116973158901,81350332893,2909061557,16176273883,68666759639])))
       (.split 3
        (.split 5
         (.split 6
          (.leaf [10304,18560,7168,3200,94212,86148,43268,6662,51652,43846,90692,5446,95044,145428,827418,5398087169,93691457,84700817,85468677,4705300181,1623509429,885309877,486953259,1485995371,304097627,1222350299,1009670495])
          (.narrow [⟨8,0,false,26664960⟩,⟨18,4,true,44441600⟩]
           (.leaf [10304,18560,7168,5248,98308,88196,12678,59652,59844,68164,31428,92932,131092,751642,198688,4458563073,432031297,421012997,4302319237,673499637,281332149,1352495581,144536027,268447099,539285883,1084060119])))
         (.leaf [1081408,1726592,762880,130176,6084612,3381316,9468036,799110,7870724,7870852,8098372,3381892,1500422,3585350,7871300,12009492,68628506,25182240,55662626305,198600830529,168804494929,393537406597,52365896005,128247450101,34978107869,7472464309,79739721179,39877056983]))
        (.leaf [919616,1740928,445440,205952,8165380,8165508,8165636,4301188,3867076,1579782,2577286,2517508,5651012,2157188,8166212,12320788,70406170,26132512,300878415361,100961109569,84448652817,403734277781,136166296053,92557513181,104435784151]))))))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok6 : Closed box6.1 box6.2 := closed (t := data6) (by decide +kernel)

private def box7 : ℕ × ℕ := (15290928978655972629713979079041773733708017523922324441716094989185272939282111692800,15526174039933476527635064053368017829295730373519248381354039572398640444524013191168)
private def data7 : Tree :=
  .split 6
   (.split 0
    (.narrow [⟨2,2,false,25395200⟩,⟨2,4,false,40632320⟩,⟨16,2,true,30474240⟩,⟨16,4,true,45711360⟩,⟨2,0,false,25395200⟩,⟨2,2,false,30474240⟩,⟨2,4,false,45711360⟩,⟨2,7,true,101580800⟩]
     (.leaf [3072]))
    (.split 2
     (.narrow [⟨2,4,false,40632320⟩]
      (.leaf [880704,1632384,336896,4696068,2191428,6887620,1788230,6887684,6887812,1788678,8675908,4678274,12395332,12394516,70821914,22956064,476636530177,385680303829,64236546517,139820129717,28322354621,25253501271,155263920471]))
     (.narrow [⟨16,4,true,45711360⟩]
      (.split 1
       (.split 3
        (.split 5
         (.leaf [1112128,1489024,66560,7309316,7309508,2953542,4725060,4725188,5538630,10263108,991874,10263364,14321684,81834010,526699742721,451314790101,50480816597,97720106413,79459303853,159148982709,225572241755,66538044763,44185143639])
         (.split 6
          (.leaf [1091648,1593472,8085572,8085700,3029318,2709894,3434820,3434948,6644550,9689668,51908,10079044,14141460,80812058,425432466945,38880812689,88807063045,38867060293,414606241493,27932238293,5371120117,9877902765,188309886397,133153586603,131745898843,198527369559])
          (.leaf [923712,1542272,330752,9353220,956484,10309764,3113350,4618564,4618692,8950276,7361156,7277380,4185606,12664852,72372250,15394848,76332156417,313021443713,102023833221,346695419461,50819576133,46316144213,74426139125,73218179517,99391265243,87126655323,68654778807])))
        (.split 5
         (.leaf [985152,1280128,91136,10254340,8923268,1333444,1177926,2693510,10254596,10254724,1534726,3273606,10254916,3869314,10255172,10254356,58601498,34183200,152366499329,48678706817,19017510417,88266515989,40880326229,18003341653,190328418005,272544047573])
         (.leaf [731200,1562752,9033732,9033860,1519878,2582918,3395844,2406724,5802372,3396358,8112644,1086020,3396228,5802820,12808212,73191450,19339296,413688415745,84646313477,404942237269,40414875989,105833087477,31812010429,91819315677,105900825051,84291147191])))
       (.split 3
        (.split 5
         (.leaf [1148992,1505408,361472,10928132,10928260,512262,1524102,6572292,6572484,10775108,1419906,8248132,12625940,72146970,21903392,271686059521,93104774785,49947354629,37726209605,127793443141,292736544469,78532321749,1210370549,68820453813,68954669493,87856701915,54989670747])
         (.leaf [12352,16512,3072,116740,116868,22918,49476,49604,8708,98884,82564,49988,129044,733210,161824,3586147841,756557317,3429903941,1357517125,820646229,740606453,215716317,1946168763,484152795,148609495]))
        (.leaf [921664,1499264,128000,9056260,9056388,1683846,8466692,8466820,729862,1913734,825860,7643716,4131460,8467268,11767828,67239962,28221472,388925244929,7541894673,55178180245,359106883157,72560021845,108181897717,61083455965,29408073179,51621108183]))))))
   (.narrow [⟨8,0,false,17776640⟩]
    (.split 2
     (.narrow [⟨2,0,false,25395200⟩,⟨2,4,false,40632320⟩,⟨18,6,true,30474240⟩]
      (.leaf [1032256,1499264,652288,6475780,2658372,7008388,2126020,3191044,9134468,9134596,4254340,2127110,1813252,7322436,12148756,69423130,30447648,70963447297,398111817281,398104475285,88820269525,71149666781,98795997655]))
     (.narrow [⟨16,4,true,45711360⟩,⟨2,0,false,20316160⟩]
      (.split 1
       (.split 3
        (.split 5
         (.leaf [1030208,1708160,809984,1134596,8968260,10104964,3219846,7004420,5204356,1800644,11147780,8272516,1277318,7004996,11788308,67366938,22411296,27476903425,322681454145,386293315205,66318251589,78404135237,13692619253,67411167669,68417798581,101605857755])
         (.leaf [10304,16512,7168,94276,96388,2310,26950,33158,71940,72068,113156,96900,72452,114708,655386,229408,2706390657,297813521,1088435845,2695382597,2434085189,539279805,235192761,607017435,606390711]))
        (.leaf [8256,16512,3072,102404,92292,4358,18822,102660,102788,19206,50054,102916,21124,13574,68356,35652,102420,587802,329760,1170228737,961560129,1024992849,2561164949,615007829,2696868309]))
       (.leaf [8256,18560,9216,114692,90244,18822,98692,113156,29316,17670,109316,114708,655386,348192,156253761,1103119889,2236628561,2963818117,615007813,85274949,1153364421,1488908757,145416669,134229427,78307803])))))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok7 : Closed box7.1 box7.2 := closed (t := data7) (by decide +kernel)

private def box8 : ℕ × ℕ := (15290928978655972629713979079015793145241775501871876500294314975800975399730643763200,15526174039933476527635064053368017829295730373520656791876917144392879341653314142208)
private def data8 : Tree :=
  .split 5
   (.split 6
    (.split 0
     (.narrow [⟨2,2,false,25395200⟩,⟨2,4,false,40632320⟩,⟨16,2,true,30474240⟩,⟨16,4,true,45711360⟩,⟨2,0,false,25395200⟩,⟨2,2,false,30474240⟩,⟨2,4,false,45711360⟩,⟨2,7,true,101580800⟩]
      (.leaf [3072]))
     (.split 2
      (.narrow [⟨2,4,false,40632320⟩]
       (.leaf [10304,14464,59396,34884,94340,10502,94468,94596,23302,23430,98884,64130,7494,107332,106516,604186,315424,2646623745,760233489,2622908117,2764827093,102351317,291216821,376662359]))
      (.narrow [⟨16,4,true,45711360⟩]
       (.leaf [901184,1423488,7378948,2885700,7659652,743686,2070918,10199300,64006,10262916,1737478,3963782,10263108,5806722,19782,10281796,10280980,58748954,34211872,191356749313,62030626321,67861755413,232808328917,292139835861,2158682589,639342935]))))
    (.narrow [⟨8,0,false,17776640⟩]
     (.split 2
      (.narrow [⟨2,0,false,25395200⟩,⟨2,4,false,40632320⟩,⟨18,6,true,30474240⟩]
       (.leaf [10304,14464,3072,3200,104452,104580,104708,104836,17158,31622,57860,47684,27330,105284,104468,598042,348192,2243970561,626015761,424689233,1215311509,1280730837,3033262549]))
      (.narrow [⟨16,4,true,45711360⟩,⟨2,0,false,20316160⟩]
       (.leaf [700480,1730688,8003588,8003716,8003844,203140,7801284,2753286,5241734,7801348,203332,2114180,8004420,12075028,68995098,25608224,337385637377,39817592337,131890953809,395681214101,133414830581,102355407325,90678467031])))))
   (.leaf [634944,1671296,6612996,1593412,8206468,100614,287110,8206596,8206724,848646,1713030,7819780,387652,2237060,3621636,4586308,12773396,72990746,23447584,348794144257,104652097153,46662696465,9409934869,418565336661,48790555125,146848465373,149667037655])
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok8 : Closed box8.1 box8.2 := closed (t := data8) (by decide +kernel)

private def box9 : ℕ × ℕ := (15290928978655972629713979079015793145248688732882012582945032401218120743297639710720,15526174039933476527539419100973722728102386020796055286948390619614311752792478220288)
private def data9 : Tree :=
  .split 3
   (.split 5
    (.split 0
     (.narrow [⟨2,2,false,7618560⟩,⟨2,4,false,58408960⟩,⟨16,2,true,12697600⟩,⟨16,4,true,63488000⟩,⟨18,6,true,12697600⟩]
      (.leaf [2112]))
     (.split 2
      (.narrow [⟨2,4,false,55869440⟩,⟨18,6,true,15237120⟩]
       (.leaf [28736,8320,15488,147524,141508,69956,147908,148036,144196,149524,434202,2377195009,1975535105,607588001,2381175429,550602325,410332885,4309918165,270844333,81498533,4603261219,2418550363,213027291]))
      (.narrow [⟨16,4,true,60948480⟩]
       (.leaf [14400,10368,7296,106564,106692,2374,78148,78212,31558,74244,37444,37570,111428,131092,753690,1102126593,3250603521,3698667221,1826890197,203735469,1012031925,2358260011,1161480539,89489751,92287327,545274207]))))
    (.split 0
     (.narrow [⟨2,2,false,7618560⟩,⟨2,4,false,58408960⟩,⟨16,2,true,12697600⟩,⟨16,4,true,63488000⟩,⟨18,6,true,12697600⟩,⟨1,1,false,1523712⟩,⟨1,3,false,1523712⟩,⟨1,5,false,19300352⟩]
      (.leaf [2176]))
     (.split 2
      (.narrow [⟨2,4,false,55869440⟩,⟨18,6,true,15237120⟩]
       (.leaf [12352,10368,5248,106564,106692,65860,65924,41798,100868,41602,7430,107332,120852,694298,200736,3787474433,3228905173,2095325653,270844349,819696053,206134699,1295749467,211521887]))
      (.narrow [⟨16,4,true,60948480⟩]
       (.split 6
        (.leaf [1185856,1130624,8831044,7786692,878918,4813124,1045062,4059524,1798596,3853126,9710084,1122946,9888580,14383124,82192410,524216714753,16803542657,16788930133,447288258261,20416045525,56663266733,154688345533,104627527083,146982058331,42686043563,177048570199])
        (.split 1
         (.leaf [1230912,1104000,50176,146560,8609860,9631940,96582,6482244,6482308,3244870,9728516,9628484,319046,14413844,82362394,481602586113,46125999745,46119528021,407224266453,53232280021,9083082157,118181123517,29484171693,173912932777,141748437339,173767229783])
         (.split 3
          (.leaf [1202240,1347712,271360,138368,8806468,9035972,590150,6306116,6306180,3320646,9626116,9812804,14436372,82491418,485763335681,39213786753,360724097,39542859349,411653451477,61419561429,167449510317,108809839029,39225442729,256913361243,55185867095,9537861983])
          (.leaf [1448000,776320,205952,10532932,10533060,559364,9974084,10533252,1733382,3378054,10533380,2110148,300294,10533700,675398,10532884,60190746,35858464,60226029057,22906332801,98068086337,110684030609,98063888021,133561333333,23629999829,252411388373]))))))))
   (.split 5
    (.split 0
     (.narrow [⟨2,2,false,7618560⟩,⟨2,4,false,58408960⟩,⟨16,2,true,12697600⟩,⟨16,4,true,63488000⟩,⟨18,6,true,12697600⟩,⟨1,1,false,1523712⟩,⟨1,3,false,19300352⟩,⟨1,5,false,1523712⟩]
      (.leaf [2176]))
     (.split 2
      (.narrow [⟨2,4,false,55869440⟩,⟨18,6,true,15237120⟩]
       (.leaf [1505344,1101952,769152,10895428,10895556,9474372,9587076,1309446,8208900,1987140,5634754,701766,10896196,10895380,62259226,30937120,297455863297,23657684389,254887145173,286838235605,46594232667]))
      (.narrow [⟨16,4,true,60948480⟩]
       (.leaf [1321024,911488,627840,9814084,9814212,844102,9814276,9814404,1444614,1141638,10549764,5526210,109894,10658628,10717204,61245466,33407008,264975173121,37401673233,251061939925,281201091029,8800706997,15373328821,27657255263]))))
    (.split 0
     (.narrow [⟨2,2,false,7618560⟩,⟨2,4,false,58408960⟩,⟨16,2,true,12697600⟩,⟨16,4,true,63488000⟩,⟨18,6,true,12697600⟩]
      (.leaf [2176]))
     (.split 2
      (.narrow [⟨2,4,false,55869440⟩,⟨18,6,true,15237120⟩]
       (.leaf [1155136,1624192,492672,10268740,10268868,10268996,10269060,1993478,3900294,10269188,5778050,111878,320902,10269508,10268692,58673178,33527840,177196779009,117395439121,10483676753,231734587093,294085992917]))
      (.narrow [⟨16,4,true,60948480⟩]
       (.leaf [991296,934016,343168,4481028,5679172,10160260,135430,10160388,10160516,2597638,4688774,10160644,5810818,136518,10160964,136774,10160148,58062874,34590752,150420342273,153634225681,227640946389,295763714517])))))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok9 : Closed box9.1 box9.2 := closed (t := data9) (by decide +kernel)

private def box10 : ℕ × ℕ := (15290928978655972629713979079015793145248688732882012582945032401218197093385072476160,15526174039933476527539419100973722728102386020794646876425513047620149205750610034688)
private def data10 : Tree :=
  .split 5
   (.split 0
    (.narrow [⟨2,2,false,7618560⟩,⟨2,4,false,58408960⟩,⟨16,2,true,12697600⟩,⟨16,4,true,63488000⟩,⟨18,6,true,12697600⟩,⟨1,1,false,19300352⟩,⟨1,3,false,1523712⟩,⟨1,5,false,1523712⟩]
     (.leaf [2176]))
    (.split 2
     (.narrow [⟨2,4,false,55869440⟩,⟨18,6,true,15237120⟩]
      (.leaf [1273920,706688,389760,597120,7870532,7637188,7422276,234054,7870852,9204228,8495810,7656260,218694,12115988,3348504,69234714,24995872,435968558593,22577348005,397023719125,124515119573,30640304533,7672596957,7135726043,139117890015]))
     (.narrow [⟨16,4,true,60948480⟩]
      (.leaf [1333312,1198208,57984,465920,466048,9285700,9285828,8947972,8948100,338694,4819460,6654532,5335682,9286468,11472916,65560602,30461984,367853061633,315150905045,170672792021,30074216885,52618748341,48350744027,27674030431]))))
   (.split 0
    (.narrow [⟨2,2,false,7618560⟩,⟨2,4,false,58408960⟩,⟨16,2,true,12697600⟩,⟨16,4,true,63488000⟩,⟨18,6,true,12697600⟩]
     (.leaf [2176]))
    (.split 2
     (.narrow [⟨2,4,false,55869440⟩,⟨18,6,true,15237120⟩]
      (.split 1
       (.leaf [1257536,1161344,642176,10344516,10344644,8085828,8085892,2261766,10344964,5892738,9614148,734790,11583508,66193434,26398752,347250640385,297568382677,230265463253,19732414909,54305460661,23907699163,50089136475,20979676635])
       (.split 3
        (.split 5
         (.leaf [1044544,1538176,271488,7292996,7293124,5470532,5470596,1823494,12661252,4897410,7128454,5555012,1740358,12660756,72345626,15503392,308998587905,233560882753,414874676949,39138111925,136771768757,30678351275,52770646331,163182903647])
         (.leaf [14400,14464,94276,88260,35140,4678,39364,127492,90756,77190,38406,137236,784410,3116385793,2501387841,227909137,4100992581,1156190533,539284925,1021022645,818206123,1680135611,549766571,835098075,335556063]))
        (.leaf [10304,14464,5120,81988,65732,65796,16966,82308,8966,19334,82436,21124,7430,17798,82756,122900,700442,270368,3317712385,1036011137,159919633,555230801,4033883733,1504571861,559057373,1276283359]))))
     (.narrow [⟨16,4,true,60948480⟩]
      (.split 6
       (.leaf [1257536,1208448,650240,9433156,7811268,6906116,1622534,8528260,905990,10756612,3521154,11776836,11776020,67291162,29030432,378724697601,324479037141,172283404757,77446043069,29687990619,24308795735,52480541023])
       (.split 1
        (.split 3
         (.split 5
          (.leaf [1165376,1503360,238592,8159300,8159428,4702532,4702596,3500870,11723268,3442054,708038,8354628,14374932,82141210,409393448449,8346678913,135917485633,31427366545,39743141445,431316348629,83712549301,146380317109,154109751595,97200388443,39753375195,124629563743])
          (.leaf [14400,14464,3072,73796,73924,45380,45444,115204,62084,89478,19204,49988,38406,122900,702490,153632,3045078657,2904041025,3030926917,1013462725,227702197,874824125,1301438901,616745435,276590043,775105883]))
         (.leaf [12352,12416,3072,92228,39044,51396,90372,2566,92548,11014,19334,92676,62084,9478,13702,92996,112660,639002,311328,2508207745,961560129,625493649,551042709,2628273749,1159016789,905282005,636340701,226501079]))
        (.leaf [10304,16512,7168,90180,45188,37060,8710,88452,90628,41604,27910,7558,90948,122900,702490,309280,700466689,4249894465,4040703637,1375044053,1307429341,92283351]))))))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok10 : Closed box10.1 box10.2 := closed (t := data10) (by decide +kernel)

private def box11 : ℕ × ℕ := (15290928978655972629713979079015793145248688732883420993467909973212435990514373427200,15526174039933476527539419100973722728102386020796055286948390619614388102879910985728)
private def data11 : Tree :=
  .split 5
   (.split 0
    (.narrow [⟨2,2,false,7618560⟩,⟨2,4,false,58408960⟩,⟨16,2,true,12697600⟩,⟨16,4,true,63488000⟩,⟨18,6,true,12697600⟩]
     (.leaf [2176]))
    (.split 2
     (.narrow [⟨2,4,false,55869440⟩,⟨18,6,true,15237120⟩]
      (.leaf [1038400,1411200,265216,322688,9236548,5382340,5382404,3854918,9236868,1301254,2476934,9236996,6156930,2075330,9237316,11333652,64765978,30156832,324366517761,81156652561,330049072853,116046176725,126321068509,68787800543]))
     (.narrow [⟨16,4,true,60948480⟩]
      (.leaf [10304,14464,3072,3200,10244,92228,102532,102660,102788,19206,37766,51716,51780,57986,103236,102420,585754,348192,1841317377,1229995537,2289381077,2967740885]))))
   (.leaf [1054784,1247360,10375236,7248004,2957508,10205444,168454,10375556,592646,1692550,10375684,10205828,593158,1693062,6378244,3998532,10465300,59807770,29640736,250144114305,55446615633,235827899989,293146857813,5525113309,3021113823])
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok11 : Closed box11.1 box11.2 := closed (t := data11) (by decide +kernel)

private def box12 : ℕ × ℕ := (15290928978655972629713979079067754322175987853727066916953940517476802872609026867200,15526174039933476527635064053419979006235127648635913988940108387814473207081688055808)
private def data12 : Tree :=
  .narrow [⟨2,2,false,12697600⟩,⟨2,4,false,48250880⟩,⟨8,6,true,17776640⟩,⟨16,2,true,22855680⟩,⟨16,4,true,58408960⟩]
   (.leaf [2176])
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok12 : Closed box12.1 box12.2 := closed (t := data12) (by decide +kernel)

private def box13 : ℕ × ℕ := (15290928978655972629713979079067754322175987853727066916953940517476802872609044643840,15526174039933476527635064053393998417768885626584057636995122881307289952149865136128)
private def data13 : Tree :=
  .narrow [⟨2,4,false,48250880⟩,⟨18,6,true,22855680⟩]
   (.split 3
    (.split 4
     (.narrow [⟨2,0,false,24125440⟩,⟨2,2,false,6348800⟩,⟨19,5,true,46981120⟩]
      (.leaf [989248,2222208,1203392,7532612,7536836,6375748,6375812,1161990,11559428,4752002,10052998,6376260,1162758,11558932,66052122,20817952,236722341377,319385777729,20019423553,336959770325,127520604629,98800132541,1110598073,70031401397,70014322139]))
     (.narrow [⟨16,2,true,11427840⟩,⟨18,6,true,11427840⟩,⟨2,0,false,19046400⟩,⟨19,5,true,52060160⟩]
      (.leaf [14400,14464,5120,9408,73796,73924,74052,74116,115204,41602,116102,74564,114708,649242,241696,1908426241,3772790337,3229406933,1290418645,827181501,505123253,510540253])))
    (.leaf [1810496,1507456,1053888,9353284,9353412,11141444,11141508,11141636,11141764,5778180,11141140,63660058,28528672,247437733457,321735233873,291550283269,58621519023]))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok13 : Closed box13.1 box13.2 := closed (t := data13) (by decide +kernel)

private def box14 : ℕ × ℕ := (15290928978655972629713979079067754322175987853727066916954268438605373340772683694080,15526174039933476527635064053393998417768885626584057636995450802435860420313504186368)
private def data14 : Tree :=
  .narrow [⟨16,4,true,53329920⟩]
   (.split 3
    (.split 6
     (.split 0
      (.narrow [⟨2,2,false,21585920⟩,⟨2,4,false,39362560⟩,⟨16,2,true,31744000⟩,⟨16,4,true,49520640⟩,⟨2,0,false,20316160⟩,⟨2,2,false,25395200⟩,⟨2,4,false,43171840⟩,⟨11,5,true,49520640⟩,⟨16,2,true,27934720⟩,⟨16,4,true,45711360⟩]
       (.leaf [2176]))
      (.narrow [⟨19,5,true,44441600⟩]
       (.split 1
        (.split 2
         (.narrow [⟨2,4,false,39362560⟩]
          (.split 3
           (.leaf [16448,8320,5312,65604,69828,45382,39236,39364,76614,104964,41604,49988,65094,120852,249880,688154,2229286465,2235778709,1349355221,1088293333,488467885,952418749,157598125,704954793,1619210587,1412495799])
           (.leaf [1753152,884864,220160,654528,10651716,10651844,10651972,10652036,793414,10652164,2327172,10652484,1553990,10651668,60866586,36259872,73043822081,86125452929,107590202945,146912331345,23041328773,107600330389,272812083669])))
         (.narrow [⟨16,4,true,44441600⟩]
          (.split 3
           (.leaf [1675328,682112,352960,615424,443584,6246468,6965444,1601862,6304068,6304132,2261830,7746052,4088516,8028996,540230,11978772,36696088,68450330,166511785537,153767593621,12775505557,226029831893,29009735085,79802758589,55522410925,122037780905,106168154459,156927615319])
           (.split 6
            (.leaf [16448,10368,4800,5120,7360,63556,61636,24902,92484,92548,80388,127812,129044,737306,186400,4123018753,950552145,964304517,3295512277,1302160813,614299069,369412435,1495099735,694470999])
            (.leaf [14400,8320,4800,5120,3264,79940,80068,80196,80260,80388,57988,107332,17926,118804,684058,284704,700466689,2240294529,3903342161,1703423621,337955317,1285386717,412971479,899506519])))))
        (.split 2
         (.narrow [⟨2,4,false,39362560⟩]
          (.split 3
           (.split 6
            (.leaf [16448,14464,3072,7360,92228,92356,51524,51652,47942,92676,4804,90948,9798,143380,817178,4659889665,417347137,561651345,547898949,422037141,3765274325,438142389,354250157,1352496573,1754430891,1283666267,1693313367])
            (.leaf [10304,12416,73796,73924,16710,57668,20868,37316,90628,57988,82756,54790,126996,729114,198688,700466689,4186451585,93691409,4171777605,506325461,1419605437,485353819,71914971,1417884119,340355423]))
           (.leaf [1562688,901248,121856,574656,10201156,10201284,9716036,9716100,486150,10201604,9335428,4791044,4926276,10737684,61356058,33075232,302153483777,256430321237,261001711957,13324118485,15176922557,17989981659,11014451671,4499503543])))
         (.narrow [⟨16,4,true,44441600⟩]
          (.split 3
           (.split 6
            (.leaf [16448,10368,4800,7168,7360,84036,84164,55620,55748,35654,84484,127812,131092,751642,163872,4324345345,283129409,561651345,547898949,287819413,3496838869,405064181,220032429,1285387709,143818155,1142782299,1562208599])
            (.leaf [14400,12416,2752,7168,5312,79940,80068,80196,80260,80388,57988,107332,17926,118804,682010,284704,700466689,3918016129,3903342165,337955317,1285386717,412971479,899506519]))
           (.leaf [18496,10368,2752,9216,9408,102468,102596,102724,102788,96772,103044,103236,102420,585754,364576,2713732609,2289053269,2968129877])))))))
     (.split 0
      (.narrow [⟨2,2,false,21585920⟩,⟨2,4,false,39362560⟩,⟨8,6,true,26664960⟩,⟨16,2,true,31744000⟩,⟨16,4,true,49520640⟩,⟨2,0,false,20316160⟩,⟨2,2,false,25395200⟩,⟨2,4,false,43171840⟩,⟨11,5,true,49520640⟩,⟨16,2,true,27934720⟩,⟨16,4,true,45711360⟩]
       (.leaf [2176]))
      (.narrow [⟨19,5,true,44441600⟩]
       (.leaf [1341504,2101376,947200,5201988,1316996,1317188,4542852,10134020,12911236,9761540,4597254,3384966,14239764,80500762,1943584,571319795329,461656569409,2504311477,3719164573,243282526653,4452565469,16655511875,134562267491,69537679799,149384342879]))))
    (.leaf [1822784,1646720,912384,912576,10418244,10418372,10418500,10418564,10418692,10418820,10419012,10418196,59535386,32057376,272692692609,231465823829,300931486037]))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok14 : Closed box14.1 box14.2 := closed (t := data14) (by decide +kernel)

private def box15 : ℕ × ℕ := (15290928978655972629713979079067754322175987853727066916953940517476879222696477409280,15526174039933476527635064053393998417768885626584057636995450802435936770400936951808)
private def data15 : Tree :=
  .split 2
   (.narrow [⟨2,4,false,48250880⟩,⟨18,6,true,22855680⟩]
    (.leaf [1386560,936064,48128,48320,11280452,2148484,9132228,1075524,11280772,11280900,11281028,9132804,11280404,64462874,33425440,295241270785,250591850069,325828874581]))
   (.narrow [⟨16,4,true,53329920⟩]
    (.split 3
     (.split 6
      (.split 0
       (.narrow [⟨2,2,false,21585920⟩,⟨2,4,false,39362560⟩,⟨16,2,true,31744000⟩,⟨16,4,true,49520640⟩,⟨2,0,false,20316160⟩,⟨2,2,false,25395200⟩,⟨2,4,false,43171840⟩,⟨11,5,true,49520640⟩,⟨16,2,true,27934720⟩,⟨16,4,true,45711360⟩]
        (.leaf [2176]))
       (.narrow [⟨19,5,true,44441600⟩]
        (.leaf [1587264,1183872,680960,681152,10358852,5179524,5179588,5179652,5179716,10359172,10359300,10359428,10359556,10358804,59195418,34175008,271149188609,230123646533,299186655557])))
      (.leaf [151680,9216,186372,186500,22918,186884,187140,186388,2109752833,4518329985,4637863493,1558843717,3700685253,738209445,6609897515,6115298603,879856155]))
     (.narrow [⟨0,6,true,30474240⟩]
      (.leaf [170112,217092,217220,109060,217108,7881115137,5502938709,7123237205,9025816619,7118442795]))))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok15 : Closed box15.1 box15.2 := closed (t := data15) (by decide +kernel)

private def box16 : ℕ × ℕ := (15290928978655972629713979079015793145241775501873284910816911472542077545489377525760,15526174039933476527635064053419979006235127648638730809985863531802951001340307734528)
private def data16 : Tree :=
  .narrow [⟨17,5,true,35553280⟩]
   (.split 4
    (.narrow [⟨2,0,false,15237120⟩,⟨2,2,false,15237120⟩]
     (.split 1
      (.split 3
       (.split 5
        (.split 6
         (.split 0
          (.narrow [⟨2,2,false,25395200⟩,⟨2,4,false,40632320⟩,⟨16,2,true,30474240⟩,⟨16,4,true,45711360⟩,⟨2,0,false,25395200⟩,⟨2,2,false,30474240⟩,⟨2,4,false,45711360⟩,⟨2,7,true,101580800⟩]
           (.leaf [3072]))
          (.split 2
           (.narrow [⟨2,4,false,40632320⟩]
            (.leaf [10304,20608,106564,45316,61764,106884,19206,54150,45572,62020,66178,107332,106516,604186,352288,2176861697,1759524369,2488690389,3167480277]))
           (.narrow [⟨16,4,true,45711360⟩]
            (.leaf [8256,20608,84036,108804,108932,21254,60294,109060,14978,45762,109380,108564,614426,358432,1908426241,1960850961,2423598805,3101958613]))))
         (.narrow [⟨8,0,false,17776640⟩]
          (.leaf [471104,2814080,4896836,1134724,12800260,12800388,7048070,4897284,2372228,5385028,13553684,77449242,14247968,316581889537,119474759953,444133813905,132621809233,15388911953,61828245781,222959026669,72558952919,50821792215,36060846447])))
        (.leaf [4160,34944,30788,28804,82180,49476,131460,99206,49668,25220,31556,137236,782362,86048,2847950337,1826633233,1900030225,4503645777,484456085,1902428653,618250711,423035351,1432671663]))
       (.narrow [⟨9,5,true,33013760⟩,⟨17,5,true,17776640⟩]
        (.leaf [65664,135428,2372,135556,2500,248582,139284,800794,12564697361,4564616687])))
      (.narrow [⟨15,3,true,53329920⟩]
       (.leaf [909376,2672768,7872580,2977924,1022214,5343558,7866628,4895238,12761476,2431750,2730886,4895236,4197188,12871700,73553946,13985824,345371592193,89470809617,331122486805,248183918869,10617471453,153431243229,160212238829,97576300011]))))
    (.narrow [⟨16,2,true,20316160⟩,⟨18,6,true,20316160⟩,⟨2,0,false,10158080⟩]
     (.split 1
      (.split 3
       (.split 5
        (.split 0
         (.narrow [⟨2,2,false,7618560⟩,⟨2,4,false,58408960⟩,⟨16,2,true,12697600⟩,⟨16,4,true,63488000⟩,⟨18,6,true,12697600⟩]
          (.leaf [2176]))
         (.split 2
          (.narrow [⟨2,4,false,55869440⟩,⟨18,6,true,15237120⟩]
           (.leaf [12352,14464,3200,100420,84164,84228,16966,2758,100740,8966,23430,100868,66178,101188,106516,614426,329760,2780841473,752891409,2692034261,2296652245,145994205,424839645,201338335]))
          (.narrow [⟨16,4,true,60948480⟩]
           (.leaf [10304,16512,104516,39044,104708,104836,19206,52102,104964,60034,105284,104468,598042,356384,1975535105,1692415505,2356489941,3034849749]))))
        (.leaf [24640,34944,96516,119172,152326,119300,33798,48262,152838,118804,677914,8224,947930657,1022781729,620128673,7934185809,946876113,82448725,3154128303,774702175]))
       (.narrow [⟨17,5,true,17776640⟩]
        (.leaf [4160,65664,139524,139652,240390,4998,139284,794650,141569553,12430479633,4563414511])))
      (.narrow [⟨15,3,true,53329920⟩]
       (.leaf [544832,3217536,5369924,2330756,55492,10653956,2984454,13638020,11549574,2089476,2984772,13637652,77926426,8523808,259472246273,294555498001,167793142033,446885277205,220878651885,21474848219,128268420587,76302790111])))))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok16 : Closed box16.1 box16.2 := closed (t := data16) (by decide +kernel)

private def box17 : ℕ × ℕ := (15290928978655972629713979079015793145231405655353151350010998061813959199457772830720,15526174039933476527635064053368017829290545450261998421997165932151629533930434019328)
private def data17 : Tree :=
  .narrow [⟨2,2,false,48250880⟩,⟨2,4,false,12697600⟩,⟨8,6,true,17776640⟩,⟨16,2,true,58408960⟩,⟨16,4,true,22855680⟩]
   (.leaf [2176])
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok17 : Closed box17.1 box17.2 := closed (t := data17) (by decide +kernel)

private def box18 : ℕ × ℕ := (15290928978655972629713979079015793145235726424735366658244670607229284819499574312960,15526174039933476527635064053342037240824303428208733659529302853650207381869310148608)
private def data18 : Tree :=
  .split 6
   (.leaf [22592,12416,15232,15360,102468,28868,28996,12806,62022,102852,100932,101188,106516,452632,608282,3500361429,2552545709,407464235,407463211,2552549723])
   (.split 4
    (.narrow [⟨2,0,false,24125440⟩,⟨2,2,false,41902080⟩,⟨14,0,true,29204480⟩,⟨14,2,true,46981120⟩]
     (.leaf [2176]))
    (.narrow [⟨16,2,true,46981120⟩,⟨2,0,false,19046400⟩]
     (.split 1
      (.split 3
       (.leaf [16448,4224,2560,4992,9216,92228,69764,18758,20934,59716,82372,82500,90820,21830,101188,133140,561176,231450,819293845,625165909,1424636373,3030338213,1512229285,769964617,1244815797,2375121491,101356099,2170868043,885313883,82458967,213352823])
       (.split 5
        (.leaf [16448,4224,6656,4992,3072,81988,82052,4422,86276,78276,70212,29380,34118,86852,118804,335896,673818,1502977601,1486788245,2155665109,552221141,1042467237,1301438901,1980027211,751098203,337959263])
        (.split 6
         (.leaf [18496,6272,4992,3072,53316,53444,31046,55556,55748,31558,7110,90692,39620,84804,116756,405528,667674,287819393,761185857,215314065,750392981,555640405,2556935893,1814348205,1177706933,1076154715,882013531,809396599])
         (.narrow [⟨8,0,false,26664960⟩,⟨14,2,true,44441600⟩]
          (.leaf [1511488,1429632,195072,557952,496640,6639684,6639748,2357574,6967556,6584772,2018118,10797636,5923524,8985412,13965332,79800346,336513222145,6331221569,185044840001,2833266321,2839758405,52487722645,138862472853,263543686869,163211166125,190623039925,65129468235,152484237659,76842062175])))))
      (.split 3
       (.split 5
        (.leaf [16448,4224,6656,2944,5120,81988,82052,2310,82180,82372,70212,27332,34118,84804,118804,342040,675866,1570086465,1553897109,2222773973,418003413,87071157,1101640101,1167221173,2047136075,761583963,472176991])
        (.split 6
         (.leaf [18496,6272,2944,7168,77892,77956,2374,72004,63940,4934,88644,53956,82756,118804,350232,684058,824690305,962512449,616175253,350781077,824075861,1550302933,612161237,1512229285,1446142389,1097126219,1422184795,159995227])
         (.narrow [⟨8,0,false,26664960⟩,⟨14,2,true,44441600⟩]
          (.leaf [1695808,643200,426496,250752,332800,8714308,8714372,3084612,3645892,5657414,7465540,4221636,2340166,8659780,12038164,33224728,68790298,43579354689,10415861393,125716088401,136111470213,33093260949,10423162453,198045435605,48467151317,119489264037,125191897525,17471691099,268123296091,7921258847]))))
       (.split 5
        (.leaf [1314880,614528,686592,183168,7551044,7551108,178438,7291140,7729604,7729732,2192066,7729988,12445716,34945048,71122970,178136303105,403735107285,11222530517,11629795765,98752973221,142968250805,110618794331,154556519787,52817090911])
        (.split 6
         (.leaf [1605696,1226880,250752,435200,9056324,9056388,153926,1632516,5390660,6599108,1987398,9994820,6402756,9057092,13877268,79300634,309602567681,63839913601,56193107521,55524732481,34306616977,34314665541,111683843733,63838889557,3761290965,241197438677,157976674733,169486737845,72175898955,224626266459])
         (.narrow [⟨8,0,false,26664960⟩,⟨14,2,true,44441600⟩]
          (.leaf [12352,16512,2560,7040,7168,2052,71748,73860,10502,73988,74180,11014,92740,51908,34118,84804,120852,688154,258080,700466689,3985124929,3970451093,882731509,631069109,270848477,1151166935,337959263]))))))))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok18 : Closed box18.1 box18.2 := closed (t := data18) (by decide +kernel)

private def box19 : ℕ × ℕ := (15290928978655972629713979079041773733703696754540109133482797210773951504197056675840,15526174039933476527523478275574673544556911602568419680354818663140466684066751479808)
private def data19 : Tree :=
  .split 0
   (.narrow [⟨2,2,false,39362560⟩,⟨2,4,false,21585920⟩,⟨16,2,true,49520640⟩,⟨16,4,true,31744000⟩,⟨2,0,false,20316160⟩,⟨2,2,false,43171840⟩,⟨2,4,false,25395200⟩,⟨11,5,true,31744000⟩,⟨16,2,true,45711360⟩,⟨16,4,true,27934720⟩]
    (.leaf [2176]))
   (.narrow [⟨14,2,true,44441600⟩,⟨2,4,false,21585920⟩]
    (.split 1
     (.split 3
      (.leaf [16448,4224,9088,5120,94276,57540,63812,84420,39750,3014,115268,86724,86852,38470,135188,514072,202778,566248961,625165973,1625164245,752748981,3045319333,816101961,683983277,2103755177,3095644755,1981643091,906285399,278751671])
      (.leaf [847936,1497216,174784,453504,156672,4151364,3510468,3758406,4290820,4291012,3619654,7909956,428674,9001796,11599892,53882904,66289690,372662699733,21489387989,118583771581,140616450477,136065153363,149820854615,9153894743]))
     (.split 3
      (.leaf [1052736,1857664,248512,353152,492544,5873732,5873796,1333510,1995078,1757444,3205444,4962756,4240198,9202244,12028740,14508052,82903066,562938529281,475406370517,114221695421,162617672109,192470634843,201696006487,24706378167])
      (.split 5
       (.leaf [10304,18560,7040,63492,43140,20676,43270,43268,43460,64326,107076,107332,143380,815130,5398087169,4503471829,417204693,1770610093,751092141,1814352219,340350299,1376047447,941453751])
       (.narrow [⟨11,4,false,26664960⟩]
        (.leaf [931904,1542272,469888,101376,9828356,9828484,2695430,5312902,9828612,9828740,2695942,5313414,9828932,252612,9829188,1381958,9828372,56160282,34945056,115389515265,8077844097,174101681813,182144484949,47721580245,266101197269]))))))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok19 : Closed box19.1 box19.2 := closed (t := data19) (by decide +kernel)

private def box20 : ℕ × ℕ := (15290928978655972629825564856835118018437330602232279464601938986662228638680384225280,15526174039933476527635064053368017829290545450260590011473960439028743818550079029248)
private def data20 : Tree :=
  .split 0
   (.narrow [⟨2,2,false,39362560⟩,⟨2,4,false,21585920⟩,⟨8,6,true,26664960⟩,⟨16,2,true,49520640⟩,⟨16,4,true,31744000⟩,⟨2,0,false,20316160⟩,⟨2,2,false,43171840⟩,⟨2,4,false,25395200⟩,⟨11,5,true,31744000⟩,⟨16,2,true,45711360⟩,⟨16,4,true,27934720⟩]
    (.leaf [2176]))
   (.narrow [⟨14,2,true,44441600⟩,⟨2,4,false,21585920⟩]
    (.split 1
     (.split 3
      (.split 5
       (.leaf [1677376,1298560,580480,736256,7702596,3125380,4575428,1096006,4081924,4716868,6908356,8518212,10089156,1471814,8311620,489030,12560404,15609880,71778330,330600300097,58130263701,272479743637,81007576789,148312998317,140012474699,112420245851,130797105591,19941648759])
       (.narrow [⟨11,4,false,26664960⟩]
        (.split 6
         (.leaf [1724480,1497216,754560,560128,6621252,8249540,2439494,1079556,6472004,7551428,3138374,9849412,9202308,3457732,7121732,3569222,12658708,4245528,72333338,414818248257,11155861141,403613996693,126982865325,120483791273,149856506203,83485356407,53223856567,22089132471])
         (.leaf [16448,18560,9088,9216,59460,71876,72004,59844,96772,133764,97028,133140,757786,79904,834684417,1897408129,1897408065,2501387921,2501387845,874824125,825287081,825291083,335556023,335555959,412969399,412969335,874828127]))))
      (.split 5
       (.split 6
        (.leaf [1466432,1577088,592768,424960,5709892,5710020,3862854,7770372,7770564,1821510,8862276,7500484,746822,10259268,13738004,78499866,266854221313,211414957697,34378098257,34377330245,5380904597,29075893909,5917775445,171145358933,204353668821,254623924653,187101925723,35770954167,149050716535])
        (.leaf [1368128,1720448,693120,476160,6287428,6287556,6711556,6711748,2347846,6744580,2411076,13437572,2258182,9061124,13436948,76779546,1439776,78479640065,319795772993,440315950737,120482446917,206104215981,192145576283,80060886455,7516204407,73158977911,10270069087]))
       (.narrow [⟨11,4,false,26664960⟩]
        (.leaf [1366080,1642624,811904,439296,1904644,5554244,7458948,9244932,5339588,570118,8249860,1565252,13365892,7459588,2356742,13502484,77156378,79016510977,442467100225,176380454545,266105005717,77982913981,25570886077,58542309805,244430467403,17649642935,146307639735]))))
     (.split 3
      (.split 5
       (.split 6
        (.leaf [1466432,1577088,420736,596992,7770180,7770244,1820998,5710148,5710276,3863366,9450052,7500484,746822,9669444,13738004,78499866,266854221313,30355242625,181081751105,4111232657,30350798417,34378098245,11286484629,200136388245,204353668821,187101921709,254623928667,122609824183,62211846519])
        (.leaf [1359936,1730688,467840,779264,7028804,7028868,1859846,5927236,5927364,10023428,13240964,1195270,8889092,13307924,76042266,4907040,73916237313,436095434305,4254440977,284690495109,151345182357,147037929901,3982809435,179204051291,134150630839,4429196663,58722668895]))
       (.narrow [⟨11,4,false,26664960⟩]
        (.leaf [1351744,1613952,725888,541696,8757252,8757380,645510,9257220,5355972,57860,8417860,12024452,8758020,1949190,13066260,74668058,4655136,78949402113,271477390977,135581941393,156713891397,21157652117,271470048853,24169507317,16320353709,87311046077,244094923083,12616478135,128658008503])))
      (.leaf [725056,1634432,324480,97280,4384772,3840068,8224900,1671430,6001030,8225028,8225220,1671942,6001542,5233156,2990660,4246148,8225540,10901524,62291994,27996192,112839378433,80284237441,80284237377,276905866901,276905866837,85171464693,45233787357,87721601495]))))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok20 : Closed box20.1 box20.2 := closed (t := data20) (by decide +kernel)

private def box21 : ℕ × ℕ := (15290928978655972629713979079015793145235726424736775068767548179223523716628875264000,15526174039933476527635064053368017829290545450261998421996838011022982715679379980288)
private def data21 : Tree :=
  .split 5
   (.split 6
    (.split 4
     (.narrow [⟨2,0,false,24125440⟩,⟨2,2,false,41902080⟩,⟨14,0,true,29204480⟩,⟨14,2,true,46981120⟩]
      (.leaf [2176]))
     (.narrow [⟨16,2,true,46981120⟩,⟨2,0,false,19046400⟩]
      (.leaf [950336,1876096,330624,58368,3592260,1310852,2281668,7743814,6244612,6244804,5094150,11338308,971394,971458,11338564,13152276,75155482,11733024,453416863233,394272757461,100410210773,184102997421,5392089517,64327147957,67749704023,186120778071])))
    (.split 4
     (.narrow [⟨2,0,false,24125440⟩,⟨2,2,false,41902080⟩,⟨14,0,true,29204480⟩,⟨14,2,true,46981120⟩]
      (.leaf [2176]))
     (.narrow [⟨16,2,true,46981120⟩,⟨2,0,false,19046400⟩]
      (.split 1
       (.split 3
        (.split 5
         (.leaf [815168,2033792,109056,484224,3729476,2656388,4886854,8814852,1073670,9888196,2968326,8072070,8540740,2155202,8616772,13375508,76433434,305710253569,264498069009,438296172245,165492867501,110152016309,158453626219,6670152087,63094358487,131401570655])
         (.split 6
          (.leaf [1595456,1230976,482176,2846788,2846852,6107462,8794372,8507844,1960710,4107142,10089028,5751492,8958788,13647892,77983770,356041901569,91886728849,134571632209,63573280325,106241922709,243479140053,15316171221,239390212525,91170693557,48754905419,57790330203,77246392695,109758826839])
          (.narrow [⟨8,0,false,26664960⟩,⟨14,2,true,44441600⟩]
           (.leaf [10304,22656,9088,45124,45188,106756,111044,13062,105350,62020,2692,47812,38150,3398,76612,118804,682010,155680,1572881921,495464001,3903342225,3440911953,1502176685,335555959,1419602391,706574695,69523807]))))
        (.leaf [1300544,2521216,1041280,3719236,3719300,1128710,12101892,12102084,1577734,15768454,5112388,6914884,12167188,69525530,12142624,116933019137,486758950417,257843283601,29942748753,140869686997,117912682989,45724516781,55903298007,77646117335,111067584879]))
       (.split 3
        (.leaf [585792,2084992,162688,9230404,9230468,3377414,7719302,9230596,9230788,3457798,740166,9280390,9230916,5075650,9231172,9230356,52740122,30138400,41167111681,51158990353,252951668245,206569264853,262209681877])
        (.leaf [8256,24704,9088,63556,55428,14598,43398,102660,8710,111044,6918,131974,31236,33348,19076,64324,110612,628762,206880,1774208513,1494754833,1427646033,1423980053,3631230613,1545912813,536882647,884441559]))))))
   (.narrow [⟨11,4,false,17776640⟩]
    (.split 6
     (.split 0
      (.narrow [⟨2,2,false,39362560⟩,⟨2,4,false,21585920⟩,⟨16,2,true,49520640⟩,⟨16,4,true,31744000⟩,⟨2,0,false,20316160⟩,⟨2,2,false,43171840⟩,⟨2,4,false,25395200⟩,⟨11,5,true,31744000⟩,⟨16,2,true,45711360⟩,⟨16,4,true,27934720⟩]
       (.leaf [2176]))
      (.narrow [⟨14,2,true,44441600⟩,⟨2,4,false,21585920⟩]
       (.split 1
        (.split 3
         (.split 5
          (.leaf [874560,2017408,621440,4485188,3795076,5574982,7954692,5482884,2470340,3025670,2061190,9992772,90818,10060612,14098452,80568346,472207345153,37133237777,30415009361,30418071189,413934651093,51017288149,89889934765,237521650093,147003898195,166732288343,15931890007])
          (.narrow [⟨11,4,false,26664960⟩]
           (.leaf [1175616,2123904,1012608,4677700,4677764,4262150,10670340,10670532,2355974,11258758,7238212,686788,7523140,1418822,11763732,67219482,16627744,155721942529,141017759249,227912730193,227922990741,157578790613,139418981805,57076400557,92948179415,37816160599,55459010903])))
         (.leaf [833600,3147904,803712,1767556,11145476,11145668,2132742,15747974,6388292,9241218,6388548,11145236,63682586,21747744,110020806145,516018415121,365213615829,155829191149,146901315031]))
        (.leaf [6208,20608,4992,92228,92292,49414,96646,92420,92548,25350,58246,92740,53890,92996,92180,528410,313376,230704641,1300770309,1897408021,2087552725,2698906069]))))
     (.split 0
      (.narrow [⟨2,2,false,39362560⟩,⟨2,4,false,21585920⟩,⟨8,6,true,26664960⟩,⟨16,2,true,49520640⟩,⟨16,4,true,31744000⟩,⟨2,0,false,20316160⟩,⟨2,2,false,43171840⟩,⟨2,4,false,25395200⟩,⟨11,5,true,31744000⟩,⟨16,2,true,45711360⟩,⟨16,4,true,27934720⟩]
       (.leaf [2176]))
      (.narrow [⟨14,2,true,44441600⟩,⟨2,4,false,21585920⟩]
       (.leaf [915520,1937536,877440,1933316,9009284,9009412,4555140,4454852,865030,4344710,2419204,6591044,4801156,3801860,5208900,11839508,67657754,30668832,104719205889,122831257217,265161815697,265161815633,122831257157,92821875189,47851028957,90070411735])))))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok21 : Closed box21.1 box21.2 := closed (t := data21) (by decide +kernel)

private def box22 : ℕ × ℕ := (15290928978655972629713979079015793145235726424735366658244670607229361169587007078400,15526174039933476527635064053368017829290545450260590011473960439028820168637511794688)
private def data22 : Tree :=
  .split 5
   (.split 6
    (.split 4
     (.narrow [⟨2,0,false,24125440⟩,⟨2,2,false,41902080⟩,⟨14,0,true,29204480⟩,⟨14,2,true,46981120⟩]
      (.leaf [2176]))
     (.narrow [⟨16,2,true,46981120⟩,⟨2,0,false,19046400⟩]
      (.leaf [1257536,1767552,273280,621568,7950404,7950468,3301638,6234372,6234564,5016390,11252292,11252548,12427284,71008282,20359200,394226845185,342800258773,176041900501,120555418037,43858944437,3445936475,119342941531,41711464791])))
    (.split 4
     (.narrow [⟨2,0,false,24125440⟩,⟨2,2,false,41902080⟩,⟨14,0,true,29204480⟩,⟨14,2,true,46981120⟩]
      (.leaf [2176]))
     (.narrow [⟨16,2,true,46981120⟩,⟨2,0,false,19046400⟩]
      (.split 1
       (.split 3
        (.split 5
         (.leaf [1609792,1171584,473600,959488,11341892,11341956,180486,8399238,5433604,5433796,1680198,6937156,4231874,177478,7113540,13221908,75550746,316246345217,275235487237,225289453269,207978550997,129405852085,97938203061,84022712683,121946406251,165792766299])
         (.split 6
          (.leaf [1525824,1394816,723968,10010692,10010756,1958278,3444996,4032964,4256582,8913476,6544068,1039686,9112388,13819924,78966810,290543650305,40962108993,75380846225,63371953745,168457942661,139537688133,208985183957,17945964981,132173187493,142039212469,39692507483,288390173019])
          (.narrow [⟨8,0,false,26664960⟩,⟨14,2,true,44441600⟩]
           (.leaf [1261632,2099328,936960,10801220,10801284,2302214,11714950,4149508,4149700,752390,4895300,3824260,5133638,6851332,1127236,11714580,66945050,14430240,164378985985,383873730181,383881061957,69793230325,57723939317,24454715829,12562252277,146935175515,71102157147,26105359735]))))
        (.split 5
         (.leaf [829504,1843328,289280,752640,10043460,10043524,925958,7704966,6441220,6441412,1749766,2409350,11383364,3807938,7136068,11382804,65044506,21030944,230011454977,173498449413,78938383893,356087813845,46320466389,92227541429,69819589045,118145472859])
         (.leaf [911424,2119808,848896,10438724,10182788,542982,8771974,7252228,7252420,1805062,4367238,7916100,5003908,7527236,10850324,61997082,23676960,128005981697,68141198913,144369526341,331730142869,55047434645,143090792021,76381913589,21821893045,19812999669,57749457363,46808750427])))
       (.split 3
        (.split 5
         (.leaf [530496,3262592,812032,10928196,10928260,901382,12341638,3098884,3099076,3330822,7731780,5204674,6429508,12216340,69806106,10119200,207664203265,404416374277,400312555221,88737880501,23157240309,63041593781,140796809691,115765205371])
         (.leaf [872512,2885760,893952,10989636,10989700,10142086,1579462,6836484,1077700,7912004,4104836,6888260,11720724,66977818,22321184,212428932609,6386370181,384078722629,377699714709,73764667893,4255756725,27257711029,43502428661,132341092827,3781482811]))
        (.leaf [6208,30848,5120,106564,106628,2310,115078,61700,61892,17158,48006,62020,62276,114708,655386,202784,2311079425,1964516869,286795333,3765448341,1558197845,951550453,754082293,1478808027]))))))
   (.narrow [⟨11,4,false,17776640⟩]
    (.split 6
     (.split 0
      (.narrow [⟨2,2,false,39362560⟩,⟨2,4,false,21585920⟩,⟨16,2,true,49520640⟩,⟨16,4,true,31744000⟩,⟨2,0,false,20316160⟩,⟨2,2,false,43171840⟩,⟨2,4,false,25395200⟩,⟨11,5,true,31744000⟩,⟨16,2,true,45711360⟩,⟨16,4,true,27934720⟩]
       (.leaf [2176]))
      (.narrow [⟨14,2,true,44441600⟩,⟨2,4,false,21585920⟩]
       (.split 1
        (.leaf [800832,2379904,656384,3024900,8173636,10748036,3352838,14958982,2685188,2685380,4012806,6697540,5810818,6697796,11845652,67692570,9136160,92102739457,490185178629,388164847317,35972759997,138384296437,95531399603,84650060123,98864255323])
        (.leaf [10304,24704,9216,86020,24644,110724,22790,160134,18692,64068,92802,64324,110612,636954,217120,1036011009,5252851205,3631056597,1476406773,1545916891]))))
     (.split 0
      (.narrow [⟨2,2,false,39362560⟩,⟨2,4,false,21585920⟩,⟨8,6,true,26664960⟩,⟨16,2,true,49520640⟩,⟨16,4,true,31744000⟩,⟨2,0,false,20316160⟩,⟨2,2,false,43171840⟩,⟨2,4,false,25395200⟩,⟨11,5,true,31744000⟩,⟨16,2,true,45711360⟩,⟨16,4,true,27934720⟩]
       (.leaf [2176]))
      (.narrow [⟨14,2,true,44441600⟩,⟨2,4,false,21585920⟩]
       (.leaf [886848,1687680,572416,8990724,8990852,1067270,4807046,8990980,1902980,3117572,5874244,4760196,4899588,4092740,11837460,67647514,30607392,58548307457,49958372881,115247955601,115247955537,272745117317,272745117253,93291637237,48119464413,90540173783])))))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok22 : Closed box22.1 box22.2 := closed (t := data22) (by decide +kernel)

private def box23 : ℕ × ℕ := (15290928978655972629713979079015793145235726424736775068767548179223600066716308029440,15526174039933476527635064053368017829290545450261998421996838011023059065766812745728)
private def data23 : Tree :=
  .split 5
   (.split 6
    (.split 4
     (.narrow [⟨2,0,false,24125440⟩,⟨2,2,false,41902080⟩,⟨14,0,true,29204480⟩,⟨14,2,true,46981120⟩]
      (.leaf [2176]))
     (.narrow [⟨16,2,true,46981120⟩,⟨2,0,false,19046400⟩]
      (.leaf [6208,20608,94276,94340,24838,72070,94468,12676,82372,29446,80774,94788,27266,27330,95044,94228,538650,307232,1103119873,290471441,2363504149,2088556245,2699704789])))
    (.leaf [847936,2158720,584704,2777092,6918212,8614020,1898758,5421446,8614148,1081862,9695684,1997574,5608326,6699524,2994756,8614532,9696068,9725972,55578650,28723232,177934976513,6128942673,177651856917,230324973205,241942794645,18256024029,18256019933]))
   (.narrow [⟨11,4,false,17776640⟩]
    (.leaf [8256,20608,7040,96324,96388,22790,61830,96516,29060,68036,19206,54150,96836,96900,97028,96276,544794,292896,1438664321,290471557,350238229,1423980181,2154835541,2766803285]))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok23 : Closed box23.1 box23.2 := closed (t := data23) (by decide +kernel)

private def box24 : ℕ × ℕ := (15290928978655972629713979079015793145231405655355968171056753205802436993716374732800,15526174039933476527635064053368017829290545450264815243042921076140107328189053698048)
private def data24 : Tree :=
  .split 0
   (.narrow [⟨2,2,false,48250880⟩,⟨2,4,false,12697600⟩,⟨8,6,true,17776640⟩,⟨16,2,true,58408960⟩,⟨16,4,true,22855680⟩]
    (.leaf [2176]))
   (.narrow [⟨14,2,true,53329920⟩,⟨2,4,false,12697600⟩]
    (.split 1
     (.split 3
      (.split 5
       (.split 6
        (.split 4
         (.narrow [⟨2,0,false,24125440⟩,⟨2,2,false,41902080⟩,⟨14,0,true,29204480⟩,⟨14,2,true,46981120⟩]
          (.leaf [2176]))
         (.narrow [⟨16,2,true,46981120⟩,⟨2,0,false,19046400⟩]
          (.leaf [8256,28800,9088,51332,114948,115076,119686,72260,41602,41666,72516,114708,655386,237600,1975535105,3907008017,3363624661,1089092053,1365557741,605594071])))
        (.leaf [4160,39040,9088,30852,116996,117188,138118,39428,6724,23172,56132,129044,741402,129056,1572881921,499140161,4242552337,557852945,4235210385,499140101,2439299565,402664823,1089331671]))
       (.narrow [⟨11,4,false,17776640⟩]
        (.leaf [6208,41088,13184,51268,110852,12806,123332,142214,53828,21124,54084,122900,700442,161824,2042643969,4242552337,826288401,4033883733,2305081837,1022222807])))
      (.narrow [⟨17,5,true,17776640⟩]
       (.leaf [4160,67712,2944,139524,104836,35268,242438,139284,794650,12497588497,4563414511])))
     (.narrow [⟨15,3,true,53329920⟩]
      (.leaf [18496,39040,2944,106564,102532,143622,112900,23046,55942,113092,135942,5126,2884,112660,639002,12320,1826633225,745549333,8001294613,291815917,3355454955]))))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok24 : Closed box24.1 box24.2 := closed (t := data24) (by decide +kernel)

private def box25 : ℕ × ℕ := (15290928978655972629713979079015793145241775501870468089771156328553752451405641154560,15526174039933476527635064053368017829295730373520656791876917144393032041828179673088)
private def data25 : Tree :=
  .narrow [⟨2,0,false,15237120⟩,⟨2,2,false,15237120⟩]
   (.split 1
    (.split 3
     (.split 5
      (.split 6
       (.split 0
        (.narrow [⟨2,2,false,25395200⟩,⟨2,4,false,40632320⟩,⟨16,2,true,30474240⟩,⟨16,4,true,45711360⟩,⟨2,0,false,25395200⟩,⟨2,2,false,30474240⟩,⟨2,4,false,45711360⟩,⟨2,7,true,101580800⟩]
         (.leaf [3072]))
        (.split 2
         (.narrow [⟨2,4,false,40632320⟩]
          (.leaf [10304,12416,2688,5120,73732,73860,6406,61700,74116,6918,105028,78466,80708,122900,702490,249888,4995433985,4032194261,693870005,619927989,752468445,1421035991,242444631]))
         (.narrow [⟨16,4,true,45711360⟩]
          (.leaf [1058880,1646720,918528,9125892,9126020,1630470,6975748,9126276,1630982,11319876,4897410,10756932,11319316,64684058,30421024,331815601665,284280827605,243217474005,41161116085,3906703837,30759240117,53454018903]))))
       (.narrow [⟨8,0,false,17776640⟩,⟨10,2,false,17776640⟩]
        (.split 4
         (.narrow [⟨2,0,false,25395200⟩,⟨2,2,false,25395200⟩]
          (.leaf [8256,22656,9216,88068,86148,8454,22918,86468,86596,88900,126996,729114,288800,2915059201,901793345,901793297,752891397,3497012869,676751061,1349525981,874824181,1215308247]))
         (.narrow [⟨16,2,true,30474240⟩,⟨18,6,true,30474240⟩,⟨2,0,false,20316160⟩,⟨10,0,false,22855680⟩,⟨10,1,true,48250880⟩]
          (.leaf [24640,8320,17024,9216,106500,106628,53508,53636,53764,53892,15108,92996,129044,735258,178208,4525671937,3832557189,1089081733,1381618133,416924125,1770938715,754985431])))))
      (.split 6
       (.split 0
        (.narrow [⟨2,2,false,25395200⟩,⟨2,4,false,40632320⟩,⟨16,2,true,30474240⟩,⟨16,4,true,45711360⟩,⟨2,0,false,25395200⟩,⟨2,2,false,30474240⟩,⟨2,4,false,45711360⟩,⟨2,7,true,101580800⟩]
         (.leaf [3072]))
        (.leaf [1075264,1128576,242688,10227716,426052,9375876,6109444,1278470,10654084,5114372,5540420,9376388,10654468,10975252,62709786,32784416,311347398289,264214949445,171746922821,89270128981,30817239517,21562325469]))
       (.narrow [⟨8,0,false,17776640⟩,⟨10,2,false,17776640⟩]
        (.leaf [73856,4736,7168,133124,133252,133636,38150,133892,133140,757786,1505773057,3511696961,3497012869,3767794117,4388449579]))))
     (.leaf [1579072,3145856,1027072,12628036,8366212,6922500,4264454,2982276,8204740,1442566,4264452,1065732,3197764,13365268,76378138,12181536,425231140353,360918822421,210938499349,139734925789,226827972075,34657128923,36803227099]))
    (.narrow [⟨10,0,false,17776640⟩,⟨10,2,false,17776640⟩,⟨10,6,true,17776640⟩,⟨15,3,true,17776640⟩]
     (.leaf [854080,2297984,823936,685056,14247940,10342532,3904006,3416452,487876,3904068,15222804,86990874,11567136,472006018561,400580161029,268853448965,94100898269,65854175709,338899774971])))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok25 : Closed box25.1 box25.2 := closed (t := data25) (by decide +kernel)

private def box26 : ℕ × ℕ := (15290928978655972629713979079015793145248688732882012582945032401218273443472495083520,15526174039933476527635064053368017829302643604532201285050793217057553033895033602048)
private def data26 : Tree :=
  .narrow [⟨16,2,true,20316160⟩,⟨18,6,true,20316160⟩,⟨2,0,false,10158080⟩,⟨10,0,false,15237120⟩,⟨10,1,true,55869440⟩]
   (.split 3
    (.split 5
     (.split 0
      (.narrow [⟨2,2,false,5079040⟩,⟨2,4,false,55869440⟩,⟨10,1,true,45711360⟩,⟨10,2,false,10158080⟩,⟨10,6,true,10158080⟩,⟨16,2,true,15237120⟩,⟨16,4,true,60948480⟩,⟨2,0,false,25395200⟩,⟨2,2,false,15237120⟩,⟨2,4,false,60948480⟩,⟨2,7,true,101580800⟩,⟨10,1,true,40632320⟩,⟨10,6,true,5079040⟩]
       (.leaf [3072]))
      (.split 1
       (.split 2
        (.narrow [⟨2,4,false,55869440⟩,⟨10,6,true,10158080⟩]
         (.leaf [1273920,106624,905856,1794052,5384260,7180420,7180612,7180676,4332036,3263044,8387266,7181124,10815508,29087768,61800474,23930912,175384839681,354409590485,155720741333,14802612629,119118578143]))
        (.narrow [⟨16,4,true,60948480⟩]
         (.leaf [1499200,264320,807552,467968,9332740,9332868,9036036,9036164,297734,6255108,3674692,5432002,9036612,298566,9928724,22781976,56733722,31426592,95592400385,241733807829,234761757141,10679755189,18661663157,26937394651])))
       (.narrow [⟨10,2,false,10158080⟩,⟨10,6,true,10158080⟩,⟨16,4,true,60948480⟩]
        (.leaf [26688,17024,3072,96324,92292,22788,2566,96644,72196,25156,111298,21252,4932,135188,757786,94240,3249610241,1975535105,2283329829,4369755861,435014109,67733211,1566765531,569737691,1176704475]))))
     (.split 0
      (.narrow [⟨2,2,false,5079040⟩,⟨2,4,false,55869440⟩,⟨10,1,true,45711360⟩,⟨10,2,false,10158080⟩,⟨10,6,true,10158080⟩,⟨16,2,true,15237120⟩,⟨16,4,true,60948480⟩,⟨2,0,false,25395200⟩,⟨2,2,false,15237120⟩,⟨2,4,false,60948480⟩,⟨2,7,true,101580800⟩,⟨10,1,true,40632320⟩,⟨10,6,true,5079040⟩]
       (.leaf [3072]))
      (.split 1
       (.leaf [1327168,909440,266880,465920,10618948,6447236,2654404,1518086,10619268,10619396,9101956,10619652,11444244,65396762,33978400,334835500689,284213390917,184698933573,63835869525,49749854685,27046087135])
       (.narrow [⟨10,2,false,10158080⟩,⟨10,6,true,10158080⟩,⟨16,4,true,60948480⟩]
        (.leaf [16448,22656,10880,137220,137348,137732,137236,788506,219168,1438664193,2982168081,3291498053,4307081541,1342188859,1073753531])))))
    (.narrow [⟨15,1,true,53329920⟩]
     (.split 5
      (.split 0
       (.narrow [⟨2,2,false,5079040⟩,⟨2,4,false,55869440⟩,⟨10,1,true,45711360⟩,⟨10,2,false,10158080⟩,⟨10,6,true,10158080⟩,⟨16,2,true,15237120⟩,⟨16,4,true,60948480⟩,⟨2,0,false,25395200⟩,⟨2,2,false,15237120⟩,⟨2,4,false,60948480⟩,⟨2,7,true,101580800⟩,⟨10,1,true,40632320⟩,⟨10,6,true,5079040⟩]
        (.leaf [3072]))
       (.leaf [1280064,444544,600704,8617988,1615940,8540292,8540420,1694214,10234244,10234372,8618756,1616708,11155476,9041944,63741978,32745504,257324762817,204555169301,67258421525,76712783509,63701651861,77123424597,22563918293,55521216989,30200203743]))
      (.leaf [6208,145536,188420,188548,188804,188932,188436,6807373313,4707318101,4697632469,1418983893,7684038699,6186608939]))))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok26 : Closed box26.1 box26.2 := closed (t := data26) (by decide +kernel)

private def box27 : ℕ × ℕ := (15290928978655972629713979079067754322174259545974180793660471499310825324767178915840,15526174039933476527635064053419979006235127648635913988940108387814625907256571363328)
private def data27 : Tree :=
  .narrow [⟨11,4,false,35553280⟩]
   (.leaf [80000,145412,145540,145924,145428,827418,2512406145,2713732625,1610624581,4774426949,2013277781,4789904683])
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok27 : Closed box27.1 box27.2 := closed (t := data27) (by decide +kernel)

private def box28 : ℕ × ℕ := (15290928978655972629713979079015793145231405655353151350010998061814111899632638361600,15526174039933476527635064053419979006235127648635913988940764230071766843583849463808)
private def data28 : Tree :=
  .narrow [⟨16,4,true,35553280⟩,⟨11,5,true,35553280⟩]
   (.split 0
    (.narrow [⟨2,2,false,48250880⟩,⟨2,4,false,12697600⟩,⟨8,6,true,17776640⟩,⟨16,2,true,58408960⟩,⟨16,4,true,22855680⟩]
     (.leaf [2176]))
    (.narrow [⟨14,2,true,53329920⟩,⟨2,4,false,12697600⟩]
     (.split 1
      (.split 3
       (.split 5
        (.split 6
         (.split 4
          (.narrow [⟨2,0,false,24125440⟩,⟨2,2,false,41902080⟩,⟨14,0,true,29204480⟩,⟨14,2,true,46981120⟩]
           (.leaf [2176]))
          (.narrow [⟨16,2,true,46981120⟩,⟨2,0,false,19046400⟩]
           (.leaf [8256,32896,9216,104516,104580,28934,80262,90564,105028,29314,29378,105284,104468,595994,340000,1438664193,2631939589,2356991701,2968140245])))
         (.leaf [6208,41088,13312,122948,110724,141702,41220,12806,10692,53828,23172,54084,122900,702490,155680,1036011009,1036011073,4242552325,826288389,4033883797,1022222837,2305085915]))
        (.narrow [⟨11,4,false,17776640⟩]
         (.leaf [6208,34944,7168,112708,112772,127366,53508,2566,70212,45700,62212,120852,690202,188448,1639990785,566248977,4175443461,3631230533,887755093,753787381,1701106139,268447159])))
       (.leaf [20544,36992,3072,34820,77892,112772,125190,112900,23046,66182,113092,125702,112660,645146,2162177545,946875925,7665750293,3690999275]))
      (.narrow [⟨13,6,true,17776640⟩,⟨15,3,true,17776640⟩]
       (.leaf [4160,67712,137220,137348,227590,27014,137236,782362,1081093637,11759390981,4496305659])))))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok28 : Closed box28.1 box28.2 := closed (t := data28) (by decide +kernel)

private def box29 : ℕ × ℕ := (15290928978655972629713979079015793145235726424735366658244248994349694217574913310720,15526174039933476527635064053342037240824303428208733659528974932521636913705688875008)
private def data29 : Tree :=
  .split 6
   (.leaf [1521728,608384,111488,5627972,651334,5628100,3027270,8022340,651846,8673732,633670,9306692,8655684,11511828,45594648,65783834,350922950357,63770757589,192886462893,31235187125,91339973931,114355917147,99210285399])
   (.split 2
    (.narrow [⟨2,0,false,41902080⟩,⟨2,4,false,24125440⟩]
     (.leaf [921664,1527936,948228,3258436,4208836,7067974,6953284,6953412,4324166,11276868,3394242,10328836,949830,12804116,73168922,13742112,445229581825,365346819797,165504221653,48051556797,89941465517,93637439925,56872077655,143682490719]))
    (.narrow [⟨14,0,true,46981120⟩,⟨2,4,false,19046400⟩]
     (.split 1
      (.split 3
       (.leaf [1329216,355200,23552,8265732,5572804,2466118,1599812,5030340,6609734,8569412,6363844,2000198,10588932,13430804,57896984,29098010,46935678481,9349008009,16254332565,9349318229,96510727893,135105493461,268583461541,164823458221,115924904373,63183686217,221681861203,270864273755,76036753783])
       (.split 5
        (.leaf [14400,8320,61444,61636,51526,69956,70084,43846,64068,12996,66886,82692,31556,133140,49176,761882,2847950337,1502977601,1486788245,2558318293,954874325,2084463021,235196747,1489295707,281334107,2015676791,136632671])
        (.split 6
         (.leaf [16448,4224,2944,51268,51396,35142,65860,68036,19270,5062,88644,51908,3398,74500,13124,118804,383000,661530,824690305,626968129,163140257,750392981,955313749,2222773973,2226616749,698984885,145015379,1680134491,1174720855])
         (.split 4
          (.narrow [⟨2,0,false,38727680⟩,⟨2,2,false,27299840⟩,⟨14,0,true,43806720⟩,⟨14,2,true,32378880⟩,⟨2,0,false,41902080⟩,⟨2,2,false,30474240⟩,⟨2,4,false,25395200⟩,⟨2,7,true,103485440⟩]
           (.leaf [2944]))
          (.split 0
           (.narrow [⟨2,2,false,24760320⟩]
            (.leaf [10304,16512,2944,47108,47300,59718,51524,51652,54086,107076,3398,105220,143380,819226,5196760577,361246273,348518037,4166657749,550429141,488045997,1417163181,1636563381,1556402523,673499511,1210372447]))
           (.narrow [⟨14,2,true,29839360⟩]
            (.leaf [1097792,1452160,238464,5242884,5243076,5218630,6541636,6541764,3920710,9939524,722246,10496772,14217236,81246234,499319326209,18473297537,27336296001,27326281365,18470727253,398229907157,67659293141,214357735853,111423510965,171811590491,92379404631,79727743327])))))))
      (.split 3
       (.split 5
        (.leaf [16448,4224,3200,79876,80068,26886,78148,70084,25414,51780,23236,75078,105220,118804,266264,675866,1704304193,1688114837,1685903061,1491745237,775055781,892375477,1912918347,694473051,270846327,606392671])
        (.split 6
         (.leaf [16448,2176,69636,69828,18694,47428,47556,39750,88644,45764,3398,88836,120852,348184,690202,363929089,958908033,559859265,549066389,955313749,2491209429,1547592109,1370073525,2160382299,294212955,570741079])
         (.leaf [1544256,514176,43904,8966148,8966340,911622,3098948,3099076,6898502,6603332,4029124,3808582,9464580,12095508,30310424,69117978,70746730129,112831186513,112824694405,70754778693,183148271317,81217075669,101539799469,114851162549,293825991003,16242755959,69521759])))
       (.split 5
        (.leaf [874560,1446016,6588420,6303876,284868,3598598,4845892,4846020,5344070,10474052,957122,10046212,144196,14403604,82300954,534954132993,465206826709,18537396693,118451233197,224767545781,45504617835,35255540059,135247745371,137575584095])
        (.split 6
         (.leaf [1390656,1112192,58240,7895044,7895236,2164998,6322500,6322628,3457862,10269252,1626820,1893124,7889732,14217236,81242138,424157398529,68541138497,32628895377,4782321233,32640609797,4783089285,13296146069,22630381205,380985202389,31623625173,207177087405,129346677173,258717569371,61841133911])
         (.leaf [1282112,1235072,232320,7364612,7364804,1222918,7283012,7283140,1305414,6777412,9990788,6501702,8588036,13406228,76605466,1001504,78278313473,439320325697,439305651861,5905591725,135591675309,2427943341,68143393205,211599056235,19686283611,97847136727,54092159327])))))))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok29 : Closed box29.1 box29.2 := closed (t := data29) (by decide +kernel)

private def box30 : ℕ × ℕ := (15290928978655972629713979079041773733703696754540109133482375597894360902272395673600,15526174039933476527523478275574673544556911602568419680354490742011896215903130206208)
private def data30 : Tree :=
  .split 2
   (.narrow [⟨2,0,false,41902080⟩,⟨2,4,false,24125440⟩,⟨19,5,true,29204480⟩]
    (.leaf [10304,16512,3264,4100,45124,49348,47430,72004,72132,23366,96836,35458,86852,9798,141332,808986,5666522625,4636675797,1145658861,547461565,1433864621,1237524917,1613025627,1217857879]))
   (.narrow [⟨14,0,true,46981120⟩,⟨2,4,false,19046400⟩]
    (.split 1
     (.split 3
      (.leaf [1525824,387200,807808,58560,6828100,2734276,5384518,8376644,8423876,3699526,1244102,11235908,6802116,8524548,3305030,12898324,46555160,31873050,98126352041,38144417285,57667700373,29206343253,82149430997,117657188821,92155820469,108080030373,50618456649,212687950253,63378663849,217701466707,181630454099,97733890391])
      (.split 5
       (.leaf [1699904,245888,422784,4692036,2758852,5523782,8542532,8581572,893766,787398,9159236,7330500,9139012,118342,13066260,43280408,44775450,72438849025,170134163113,92090953285,116652797589,24574039637,130400704213,26590460373,4240423349,37012145581,45772333501,201480769965,42709133737,171396350547,125393226067,174103777623])
       (.narrow [⟨11,4,false,26664960⟩,⟨19,0,true,44441600⟩]
        (.leaf [1613888,1165440,684928,165056,7049220,7497924,2873670,7622980,7623108,3177286,10408516,6961860,5462852,5340742,12210196,16848920,69769242,282009806401,77729656469,204300670613,89530402517,82491345365,91278369213,63176528301,186665234857,73115421011,105921171799]))))
     (.split 3
      (.split 5
       (.leaf [1552448,827520,121728,4487172,774214,5261508,5785926,1630662,8026436,8139204,2206534,10263108,3363524,9552708,42566,13400084,6938648,73955354,75391639041,292154263041,31157896769,3039282821,64774041157,92225171093,328908723925,12360595893,11343899305,266702649773,57346802101,14304985683,172405084507,166654693719])
       (.narrow [⟨11,4,false,26664960⟩,⟨19,0,true,44441600⟩]
        (.leaf [1097792,1695872,2752,461696,158912,4700164,4862148,5677382,5509444,5509572,5030726,10558020,6368004,3879748,296518,14364692,82081818,505963103745,31962179137,31961411221,421786388181,48936913365,165433663933,145980479917,34596549033,124757791067,211013652823])))
      (.split 5
       (.split 6
        (.leaf [18496,6272,4992,49220,12420,35012,51526,76036,76228,27462,100932,84804,26182,114708,407576,649242,630562433,612570709,2691153621,1290418645,876503485,1362137517,570739027,1083345195,1355075927])
        (.leaf [1714240,544896,179072,3149828,1151044,4458692,3645766,5171524,5171652,2933574,8104516,4076228,9102148,736838,12007444,39718936,68614170,73238759041,77469331073,150735099477,242740942549,20503365037,113216741821,113769484717,35267985833,110799147355,187391332695]))
       (.narrow [⟨11,4,false,26664960⟩,⟨19,0,true,44441600⟩]
        (.split 6
         (.leaf [1306688,1306752,211648,205696,349376,7342084,7022788,1841478,7414084,7414212,1768262,9183812,3267202,8479556,706118,14166036,80951322,549718083073,464199190229,77947262381,143692977597,54190721363,186366123435,183018770775,40680868183])
         (.leaf [12352,12416,4992,3264,75780,75972,8454,76100,12676,61892,9030,84548,56004,99076,28166,120852,690202,262176,767575553,3985124993,3970451029,815620597,1218273757,278749629,828690775,136628695])))))))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok30 : Closed box30.1 box30.2 := closed (t := data30) (by decide +kernel)

private def box31 : ℕ × ℕ := (15290928978655972629825564856835118018437330602232279464601517373782638036755723223040,15526174039933476527635064053368017829290545450260590011473421711460378049424118366208)
private def data31 : Tree :=
  .narrow [⟨2,0,false,41902080⟩,⟨2,4,false,24125440⟩,⟨19,5,true,29204480⟩]
   (.split 1
    (.split 3
     (.leaf [1192000,1386624,31616,271552,5797956,5798084,4229446,8378692,8378820,1649478,9284164,1188548,1017158,10029828,14178324,81014810,437914715649,87062232641,87057952405,354072530645,71618920917,274559947181,29624574389,189998092635,138610674007])
     (.split 6
      (.leaf [8256,18560,4992,41028,43204,51526,65860,65988,29510,94788,103172,18054,145428,827418,4794107393,1095777921,553623125,4234022613,541679085,1419876797,1433864621,299997609,1143263579,2234976599])
      (.leaf [14400,14464,51204,51396,65860,55748,19270,45636,86660,56582,123652,5638,99974,129044,739354,3239585409,3041934913,3034592913,1214123733,1279387069,68719085,360122797,1711591755,1507264855,807719263])))
    (.split 3
     (.split 6
      (.leaf [10304,16512,2944,55300,55492,49478,74052,74180,31558,105028,94980,15942,141332,808986,4794107393,558907009,553623125,3831369429,751960533,413243837,2433503661,700654005,1824837979,1228343639])
      (.leaf [1683520,1435776,4407300,4407492,7317830,6394180,5573060,7473732,9253508,4252934,8661764,5078534,4597382,12757012,72900634,549908391553,399383209541,18729537237,175223376317,69676585389,139888742731,4586789211,127202169175,79621982551,28725006687]))
     (.leaf [1032256,1132672,101248,3264,8777732,4565124,4212932,872710,1993094,360708,8417604,8778116,8778308,4113028,8778500,1883654,11747348,67123226,28663840,76801918465,319661555329,65315284613,384951137877,97255320053,63500573149,89423569365])))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok31 : Closed box31.1 box31.2 := closed (t := data31) (by decide +kernel)

private def box32 : ℕ × ℕ := (15290928978655972629825564856835118018437330602232279464601728180222433337718062612480,15526174039933476527635064053368017829290545450260590011473632517900173350386457755648)
private def data32 : Tree :=
  .narrow [⟨14,0,true,46981120⟩,⟨2,4,false,19046400⟩]
   (.split 1
    (.split 3
     (.split 5
      (.split 6
       (.leaf [1771584,432256,701312,434180,4626500,3561668,4610374,6281540,7469508,2204486,1840070,8981060,7912132,9100036,12529684,47013912,45244442,60084469377,34187334305,39621935753,60279549589,133830864469,110804915925,40549104085,90888077989,244758051245,49562173877,151139959379,165828415835,132305441111])
       (.split 4
        (.narrow [⟨2,0,false,38727680⟩,⟨2,2,false,27299840⟩,⟨14,0,true,43806720⟩,⟨14,2,true,32378880⟩,⟨2,0,false,41902080⟩,⟨2,2,false,30474240⟩,⟨2,4,false,25395200⟩,⟨2,7,true,103485440⟩]
         (.leaf [2944]))
        (.split 0
         (.narrow [⟨2,2,false,24760320⟩]
          (.leaf [14400,10368,4992,55300,55492,55622,59716,59844,52038,86596,111236,23814,99076,7686,131092,20504,749594,498146817,3642238593,693124673,695868949,2972819029,676996821,1954034093,907397557,1824837979,874826103,539283807]))
         (.narrow [⟨14,2,true,29839360⟩]
          (.leaf [14400,10368,4992,51204,51396,67910,67908,68036,54086,68164,92804,52486,107268,22022,30342,124948,716826,4380436097,491798081,494542357,217116245,2771492437,475670229,617538005,2226616749,1690620251,1581111639,270848351])))))
      (.narrow [⟨11,4,false,26664960⟩,⟨19,0,true,44441600⟩]
       (.split 6
        (.leaf [1591360,1206400,672640,4679684,4679876,6957382,5574980,5575108,6062918,10418756,12184196,214278,7793412,3689990,13060116,74629146,77599882881,399248991809,77602627093,10417663637,311339308693,28729771733,83088630205,182689028525,137911128411,19940930907,97475940695,75634100663])
        (.leaf [14400,22656,9088,10308,10436,53574,18756,18884,45894,121348,12932,7430,88836,58886,42630,145428,829466,6125266561,4783089217,1784811957,622680493,348442971,1613023671,539281783,1948569951]))))
     (.split 5
      (.split 6
       (.split 4
        (.narrow [⟨2,0,false,38727680⟩,⟨2,2,false,27299840⟩,⟨14,0,true,43806720⟩,⟨14,2,true,32378880⟩,⟨2,0,false,41902080⟩,⟨2,2,false,30474240⟩,⟨2,4,false,25395200⟩,⟨2,7,true,103485440⟩]
         (.leaf [2944]))
        (.split 0
         (.narrow [⟨2,2,false,24760320⟩]
          (.leaf [12352,14464,4992,12292,43076,55492,43334,63812,63940,35654,98884,39620,105220,141332,804890,4055909889,1431322241,146413141,1358673493,3092915925,214884821,777452973,2030184877,504744373,1814352219,1644482903]))
         (.narrow [⟨14,2,true,29839360⟩]
          (.leaf [12352,16512,4992,8196,38980,47300,55622,61764,61892,39750,102980,12996,107268,143380,815130,4861216257,693124737,414848597,284931669,3831113429,483320277,1077830077,2033226157,232059317,1545916763,1973279063]))))
       (.leaf [1519680,1159296,539520,5681156,5681348,8694084,8266180,95046,8831556,13617796,2350342,8788740,13668372,153624,78100506,447906594369,447899252369,86798343685,13040700845,205842846125,70567248309,72779878731,113426878811,29463206263,33087080823,40938819935]))
      (.narrow [⟨11,4,false,26664960⟩,⟨19,0,true,44441600⟩]
       (.leaf [12352,16512,9088,69636,47236,8388,57604,70084,31558,100868,72324,70404,56838,129044,735258,143392,163595777,4249894529,4242552401,633357829,469773757,1822253533,894497123,1478805943]))))
    (.split 3
     (.split 5
      (.split 6
       (.leaf [1671232,534656,185216,6584324,6584516,1870150,3289412,3289540,5100358,8438340,5812932,8805124,132614,12253204,34926616,70021146,73908895361,86923570833,29679709777,29680477829,86924338757,73899054677,211065558741,75701248445,2285789629,107788859821,90767016373,215767896411,72779878743])
       (.leaf [1527872,1054848,363392,7931908,7932100,1247494,5153092,4899268,918342,8983108,13798020,2612486,7258884,13797396,78837786,53280,452134452801,89080045073,452127110789,33654385077,124968729005,135260193205,43386196299,216046817627,40871711071]))
      (.narrow [⟨11,4,false,26664960⟩,⟨19,0,true,44441600⟩]
       (.leaf [1302592,1271936,301952,6602756,1622148,4980932,3612934,6603076,4919748,10215940,8530564,6603524,5916166,13150228,75139098,9304096,30429693441,430928051841,46401603089,430920709701,50667204029,22626001397,128792224221,25310355901,128738779467,171130014135])))
     (.leaf [964672,1517696,484224,8654852,2044036,6611140,1071366,4491654,8655108,330116,8325572,2044806,8655428,4723332,8655620,11446292,65402906,28260384,93646243329,133971328641,93974445633,80213452357,241069733525,200938632789,68668254709,60212539869,91471792599])))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok32 : Closed box32.1 box32.2 := closed (t := data32) (by decide +kernel)

private def box33 : ℕ × ℕ := (15290928978655972629713979079015793145235726424736775068767126566343933114704214261760,15526174039933476527635064053342037240824303428210142070051852504515875810834989826048)
private def data33 : Tree :=
  .split 6
   (.split 2
    (.narrow [⟨2,0,false,41902080⟩,⟨2,4,false,24125440⟩]
     (.leaf [921664,1773696,400256,4315204,3887300,4825414,7477508,428614,7905732,1235782,9140804,6343362,9141060,13088788,74795034,14090272,522673210881,428898914005,124165974517,45705946557,50884106717,117671403949,58538711383,127185873239]))
    (.narrow [⟨14,0,true,46981120⟩,⟨2,4,false,19046400⟩]
     (.split 1
      (.leaf [1208384,1790080,686976,5492804,4376772,4956486,7710980,436742,8147396,2302790,10449476,10449732,14241812,81383450,510392288769,443799099093,62627920341,130764926381,186926082477,115863767379,64181855531,152293396823,10156820823])
      (.leaf [1073216,1554560,582528,8486916,8487044,3029254,848262,8487172,8487364,2509574,10996292,4514498,10996548,11325460,64718874,27711520,304435185153,27808771589,285824833237,233218652629,66004871605,16268241333,19417846103,62904387927]))))
   (.split 2
    (.narrow [⟨2,0,false,41902080⟩,⟨2,4,false,24125440⟩]
     (.leaf [882752,1648768,375680,6981636,6981764,1351942,6981956,3942788,3037636,1352518,12497476,4809410,8332100,12496916,71415834,22794272,483280307713,396552441557,39607992789,5571645885,128260626909,175241818549,46978619743]))
    (.narrow [⟨14,0,true,46981120⟩,⟨2,4,false,19046400⟩]
     (.split 1
      (.split 3
       (.split 5
        (.leaf [1011776,1542272,115584,4849668,4849860,4938054,3440900,2795844,6234564,3552070,11604548,74434,4188932,5598020,14501908,82868250,546496857601,475206047445,152147818925,228122988981,118661370203,52153185643,41744128351,110463603039])
        (.split 6
         (.leaf [1599552,966784,213888,2728004,2728132,6809926,110852,9042244,9155012,9574980,4448964,9118532,13531156,12396568,77324314,254908843521,89135265425,66590352977,66589585029,89141757509,282066736853,15651715541,11443666349,298117534125,4255754677,115906606427,160625381719,22314010967])
         (.leaf [1511488,1282176,539520,6324292,6324420,10338564,192900,10148292,7324228,11250308,3059014,10339076,12582932,71907354,12206112,217055768129,342601778833,161213657489,195312496197,43373909421,63035183533,33381001653,109866808683,21343029719,36174088567,70265393503])))
       (.split 5
        (.split 6
         (.leaf [1359936,1208448,54144,3360836,3360964,6840646,9771268,7379332,2392516,10201668,254660,9771844,14458900,82622490,490662282753,42960701073,42974453317,53556068053,357429991125,54574856661,11434880429,6932173237,315968491949,142750152027,172906303831,4597270871])
         (.leaf [14400,16512,20548,18628,137476,2566,139652,11142,2628,133764,92932,41796,139284,800794,6176,2780841473,353904145,3228577425,3773436305,966106629,69558765,549771627,80007515,3758108015,136629615]))
        (.leaf [1153088,1560704,639872,8937476,6246532,9541892,9542084,1731462,9822788,6705796,965380,7971652,11687956,66791450,29181984,43180377601,326376107585,339045009041,101688095121,56721684049,27597629941,26255453677,29094997421,19276132829,90196724183])))
      (.split 3
       (.split 5
        (.split 6
         (.leaf [12352,12416,71684,71876,28934,71940,6468,78276,23366,100932,101188,143380,815130,5263869441,204521173,4303148757,485112277,1354201517,1966117301,151408987,549769563,1212765547,1502172507])
         (.leaf [12352,12416,73732,73860,26886,90372,90564,13062,59972,58052,103172,126996,722970,190496,3720365569,700466753,3698339477,1290408341,1006644717,418542045,560255323,807717335,740608375,136632671]))
        (.leaf [933952,1181824,113536,8964100,8964228,1685766,3248518,8964356,8964484,37638,109446,8964676,5563012,1107206,8819460,146244,11378708,65026074,29272096,37274797569,266515000897,102899924549,331730142869,95111426453,3571463765,59407231477,52092367325,79123761623]))
       (.leaf [856128,1456256,76672,8288260,8288388,1790214,3023238,8372484,8372612,238470,8288836,2974340,3664644,4627268,12103700,69167130,27066400,231554958849,139213162049,91293756933,7799322133,385681993365,29945893269,79137237493,4377964013,90679964125,125026226647])))))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok33 : Closed box33.1 box33.2 := closed (t := data33) (by decide +kernel)

private def box34 : ℕ × ℕ := (15290928978655972629713979079041773733703696754541517544005253169888599799401696624640,15526174039933476527523478275574673544556911602569828090877368314006135113032431157248)
private def data34 : Tree :=
  .split 2
   (.narrow [⟨2,0,false,41902080⟩,⟨2,4,false,24125440⟩,⟨19,5,true,29204480⟩]
    (.leaf [1136704,1517696,758976,7139332,7139524,594182,7733572,7733700,7733828,6808194,72452,10867524,12433428,71043098,23308320,496500753921,407424077525,117857741301,36191018429,19477158381,43569240541,54176635223,95913142615]))
   (.narrow [⟨14,0,true,46981120⟩,⟨2,4,false,19046400⟩]
    (.split 1
     (.split 3
      (.split 5
       (.split 6
        (.leaf [18496,6272,7040,3264,55364,63684,22854,86276,86468,86596,58180,30278,116756,436248,663578,766582273,3563568853,686438869,675176941,675176893,2116207017,952422743,952420695])
        (.leaf [1734720,811136,490368,2953284,2384068,5239110,4438276,4092228,8532420,8507972,6320836,7545668,2750022,12501012,27164696,71430170,134511865473,43169359505,144030316113,79343863429,43168591429,69801809493,152680847061,49865974253,49060667837,229741537709,96804850003,145314074967,5190764887]))
       (.narrow [⟨11,4,false,26664960⟩,⟨19,0,true,44441600⟩]
        (.split 6
         (.leaf [1564736,1554560,578432,666816,6477828,6478020,2867526,8941892,8942020,8942148,2732674,7590724,1754694,14069780,80394266,506634192385,40276346449,40290098821,420712646357,45808311725,51136966125,113561097661,212268547499,124365623639,124365621591])
         (.leaf [1167424,1466496,709504,234688,6674436,6674628,8358148,2722180,5636548,8358468,6120068,9544452,3141126,12367892,70672410,23216160,72238515713,321544269441,405281457745,83777564293,59730099693,71682580981,15982223837,55173800381,57380489687,94042900823]))))
      (.split 5
       (.split 6
        (.leaf [1441856,1376384,539520,244928,4257860,3952772,4823366,8679684,305670,8987012,8987204,3428994,9124676,14340116,81938458,551194478081,9473377873,9487130245,116235747029,344209544917,121818476013,95969763773,52582072749,49543531819,116711912875,108393714007,141008619863])
        (.leaf [10304,16512,7040,61508,61572,86276,45444,41412,86596,55940,64260,19268,48710,126996,725018,200736,767575553,4186451585,3030926929,1151878741,1089629677,675176893,170049965,1277481431,291819863,426035543]))
       (.narrow [⟨11,4,false,26664960⟩,⟨19,0,true,44441600⟩]
        (.leaf [10304,18560,7040,5312,63492,63620,96516,96644,15238,90628,37508,64324,129044,733210,221216,4525671937,4033883729,485101905,488121877,1084056053,211640813,1084056029,740608471,872426927]))))
     (.split 3
      (.split 5
       (.split 6
        (.leaf [1599552,1208448,592768,15552,7731268,7610500,1202438,8933636,8933828,8981060,1288898,9147204,171590,14286868,81643546,427714168321,64048438913,64041240129,64040216085,68588453589,335552501461,72484777453,121675576765,20703398227,168513570219,64240373035,134566170967,80275097943])
        (.leaf [1099840,1329280,480128,7636996,7637124,788742,8425732,3395972,5030340,8426052,4328132,8559364,193348,3956294,12232724,69898266,24938528,71433209345,400866946689,400852272725,69205125621,92961665501,25864808877,36530606423,96907610583]))
       (.narrow [⟨11,4,false,26664960⟩,⟨19,0,true,44441600⟩]
        (.leaf [10304,12416,4992,5312,90116,90244,10502,16774,90372,90500,25092,64068,51844,90884,114708,655386,309280,1170228737,2445297281,562572805,3362795093,1089081685,882729461,815620573,405064151])))
      (.leaf [938048,1763456,643968,212160,8308740,7440516,1437958,2345350,7440644,868870,6949252,1360324,8309316,2142852,4139780,4170564,12236820,69928986,27127840,304972056065,100290020993,76865351173,400982814293,72225024501,129871540701,128784323031]))))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok34 : Closed box34.1 box34.2 := closed (t := data34) (by decide +kernel)

private def box35 : ℕ × ℕ := (15290928978655972629825564856835118018437330602233687875124394945776876933885024174080,15526174039933476527635064053368017829290545450261998421996510089894412247515758706688)
private def data35 : Tree :=
  .split 2
   (.narrow [⟨2,0,false,41902080⟩,⟨2,4,false,24125440⟩,⟨19,5,true,29204480⟩]
    (.leaf [1060928,1644672,828288,9072644,4038788,6949124,2126148,2679172,6394308,391684,8684100,4252292,9073412,2127366,12140564,69380122,29628448,70896338433,397843381889,397836039765,100543654389,65648056797,92443468245]))
   (.narrow [⟨14,0,true,46981120⟩,⟨2,4,false,19046400⟩]
    (.split 1
     (.split 3
      (.split 5
       (.leaf [1167424,1443968,789376,7616516,7616644,8366340,1524100,6844868,9722436,7228036,9169668,12335124,70481946,24866848,72037189121,150345891457,131488300609,253887526545,122428603973,150338549333,81553158621,44430156221,7057922477,17610418605,82948968919,49730083191,4028944735])
       (.narrow [⟨11,4,false,26664960⟩,⟨19,0,true,44441600⟩]
        (.leaf [12352,14464,7040,86020,30852,86276,86404,86532,86660,86788,48646,30342,126996,710682,114720,566248961,5055200897,4104668757,67120813,136593837,335556029,337471981,1016947165,1310552493,476633427,1241921875])))
      (.leaf [10304,18560,9088,110596,94468,113028,55812,57924,25220,113412,24070,112660,649242,366624,901793281,1431322241,85275025,2896709201,1431322245,2898194901]))
     (.leaf [8256,14464,4992,102404,102532,20742,51590,102660,102788,2822,11142,33284,68164,21124,103172,15878,102420,583706,333856,1103119873,894451329,1360537221,346572437,2561164885,2696868309])))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok35 : Closed box35.1 box35.2 := closed (t := data35) (by decide +kernel)

private def box36 : ℕ × ℕ := (15290928978655972629713979079015793145235726424735366658244248994349770567662346076160,15526174039933476527635064053342037240824303428208733659528974932521713263793121640448)
private def data36 : Tree :=
  .split 6
   (.split 2
    (.narrow [⟨2,0,false,41902080⟩,⟨2,4,false,24125440⟩]
     (.leaf [10304,14464,77828,77956,10502,26950,78148,78276,37702,115268,58050,99140,15942,114708,649242,253984,3720365569,3026063061,2228355541,538481085,418240989,624554421,685664599]))
    (.narrow [⟨14,0,true,46981120⟩,⟨2,4,false,19046400⟩]
     (.leaf [1126464,1245312,8222724,8222852,2851078,6306116,6306244,4766534,11074116,3494594,11074372,12275732,70146074,20590624,386643543553,336223590101,180538194389,97009166773,59285023157,24987881819,85520074075,45791629655])))
   (.split 2
    (.narrow [⟨2,0,false,41902080⟩,⟨2,4,false,24125440⟩]
     (.leaf [872512,1511552,7084036,3692676,3391684,4301062,2433284,4651332,7084484,4301638,11385412,4739778,10427140,960070,11784212,67338266,23134240,378254935553,310384660181,231069581781,54494007741,86456791477,10030090583,99524858207]))
    (.narrow [⟨14,0,true,46981120⟩,⟨2,4,false,19046400⟩]
     (.split 1
      (.split 3
       (.split 5
        (.leaf [602176,2072704,11350020,11350148,1497350,9912710,3322180,3322308,4322118,6945348,3707586,697670,7643908,13232148,75608090,255043061249,324828937733,433598551765,98072422837,129540067765,141139541355,150491945307,80363180379])
        (.split 6
         (.leaf [1560640,1011840,10258436,577668,9681092,1005830,1847686,3068228,3068356,7768902,7838276,4305604,3034438,10259204,13555732,77463578,258465613313,64911863441,122159318609,60554231301,122152826501,64912631365,230661347029,72492923349,14651313581,93419626925,148808247733,336171684187])
         (.leaf [14400,10368,108548,86148,20676,74118,47428,47556,96836,84612,11590,76548,122900,700442,147488,1237337601,1636314689,160800273,4037559941,2434278981,202938869,959875509,766093749,76709227,1308940635,704958811])))
       (.split 5
        (.leaf [749632,1777792,10420228,10420356,1464582,10113414,5878020,5878212,1774342,2052998,8403524,6605506,6753028,11341844,64806938,19191840,187263108609,264162524677,67261441557,371657070293,96241969653,19353725365,63437836725,148881332571])
        (.leaf [12352,12416,108548,63620,45252,8454,80262,78084,78276,11014,15238,82500,57988,82692,110612,626714,251936,968902145,965226049,2165843525,3232253589,890581397,484456021,603991541,215431605,280459765,1040505179])))
      (.leaf [1441856,2107520,11972612,11972804,1874182,15397254,3045636,5198276,5198404,7265028,11972628,68419610,16973856,114517100033,447366047237,295826900613,34371933765,22835373589,96510727893,141532605941,150192050651,71876008315]))))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok36 : Closed box36.1 box36.2 := closed (t := data36) (by decide +kernel)

private def box37 : ℕ × ℕ := (15290928978655972629713979079041773733701968446787223010188906579728307004343114956800,15526174039933476527635064053368017829290545450260590011473632517900249700473890521088)
private def data37 : Tree :=
  .narrow [⟨11,4,false,17776640⟩]
   (.split 6
    (.split 2
     (.narrow [⟨2,0,false,41902080⟩,⟨2,4,false,24125440⟩,⟨19,5,true,29204480⟩]
      (.leaf [12352,14464,5312,81924,14468,67780,30982,2438,82244,82372,29510,111172,51842,19204,88900,5702,114708,651290,266272,3519038977,89144837,2891845333,2496790997,950114749,479660375,350120279]))
     (.narrow [⟨14,0,true,46981120⟩,⟨2,4,false,19046400⟩]
      (.split 1
       (.split 3
        (.split 5
         (.leaf [936000,1585280,7045124,866436,6179012,4354310,1460614,5189956,5190084,5442374,10633796,1477250,2226948,6810436,1596998,13907988,79472666,456101217793,47870656005,427827189461,76318128597,54764921277,170065885613,123583250869,230867390811,65253200215])
         (.narrow [⟨11,4,false,26664960⟩,⟨19,0,true,44441600⟩]
          (.leaf [888896,1374336,101568,10342404,5628036,4679876,2144518,6779270,7098628,7098820,3066630,9011780,10164996,11552788,66017306,24690720,201288861185,67734879749,154428524101,154438784661,170061039317,156109769173,52422337013,39805870525,5939448243,100474868059,16980953527])))
        (.split 5
         (.split 6
          (.leaf [1417280,1116288,10131460,9701508,1919238,5878150,5089540,430598,5519812,3443526,8964676,6968132,1998406,13584404,77621274,376040343041,192624475653,140462046933,291394868949,36254136789,113161431541,84359930301,5068997045,204284190123,127710581083,100609085783])
          (.leaf [10304,12416,106500,86148,20676,74118,63748,63940,8966,4934,76356,19076,29380,80644,24070,118804,673818,206880,1304446465,1502097025,2434279045,3903342165,404265461,888302069,146242037,438485429,1435068763]))
         (.narrow [⟨11,4,false,26664960⟩,⟨19,0,true,44441600⟩]
          (.leaf [8256,14464,3264,98308,94340,6406,53638,76036,76164,4870,9094,76356,27268,76548,118804,677914,266272,1975535105,1304446593,1498430981,286795285,3832557141,216666453,1352491509,815620573,704956883,136628695]))))
       (.leaf [958528,2183296,11982852,11982980,514310,14516614,3111172,3111364,3035910,6146628,6613634,6146820,11982868,68470810,10160160,154312656385,475685987845,392662144725,124889607669,85767541211,99478720859,105497548219]))))
    (.split 2
     (.narrow [⟨2,0,false,41902080⟩,⟨2,4,false,24125440⟩,⟨19,5,true,29204480⟩]
      (.leaf [1050688,1304704,8491012,8491204,1440006,2795910,7680260,811332,1169796,7322052,8952388,4102788,8491780,2022918,11716628,66947098,27725856,91297433089,292348247681,91618293381,383944504901,90611542517,9328143805,64909859293,5800927669,94054080981]))
     (.narrow [⟨14,0,true,46981120⟩,⟨2,4,false,19046400⟩]
      (.leaf [974912,1171584,8781828,3909764,4872388,798982,4157830,8782084,7735684,1046980,8782404,4737668,8782596,11653140,66594842,28676128,40697349633,122831257217,122831257153,61433988625,197650298501,61419304597,259054909013,70681520629,61957370333,94089038295]))))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok37 : Closed box37.1 box37.2 := closed (t := data37) (by decide +kernel)

private def box38 : ℕ × ℕ := (15290928978655972629713979079015793145235726424736775068767126566344009464791647027200,15526174039933476527635064053368017829290545450261998421996510089894488597603191472128)
private def data38 : Tree :=
  .split 5
   (.split 6
    (.split 2
     (.narrow [⟨2,0,false,41902080⟩,⟨2,4,false,24125440⟩]
      (.leaf [10304,12416,100356,100484,12550,24966,100612,63876,37316,100932,70338,101188,106516,608282,325664,2646623745,827342341,2623409877,2563899861,215902709,149805533,235889109]))
     (.narrow [⟨14,0,true,46981120⟩,⟨2,4,false,19046400⟩]
      (.leaf [897088,1462400,9973764,9312388,2392326,4854150,9312516,662022,5562756,4411844,873222,1962886,10160708,5810882,9974596,187974,10166292,58097690,32569376,168673953281,94846860805,64304985621,236432709333,264424274389,6143764917,619868637,22023731677])))
    (.leaf [972864,1304704,10463236,10463364,741638,1737094,10463492,868740,9593284,340742,973702,7117316,3347012,10463876,9151236,1313604,10463252,59787290,29894688,239138260481,25053642245,31891404309,232405347989,302206554517]))
   (.narrow [⟨11,4,false,17776640⟩]
    (.split 6
     (.split 2
      (.narrow [⟨2,0,false,41902080⟩,⟨2,4,false,24125440⟩,⟨19,5,true,29204480⟩]
       (.leaf [847936,1437824,367808,8382468,8382596,1071366,2040198,8382724,5271940,3109316,8382980,395906,8383236,12380180,70744090,27369504,350203430401,81029777025,66862464517,324008947285,81677651669,131011078645,85512280541,120494973397]))
      (.narrow [⟨14,0,true,46981120⟩,⟨2,4,false,19046400⟩]
       (.leaf [8256,16512,4992,83972,67716,18694,35206,67844,16902,84356,84548,21124,84740,120852,690202,274464,2847950337,1036011137,1162886661,3966774869,686975477,1425175005,1210370519])))
     (.leaf [63616,120836,120964,29062,110852,74116,37316,111108,90884,22022,120852,690202,1639990785,2370846337,954218117,3228577365,3096705493,1952953643,1952951595])))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok38 : Closed box38.1 box38.2 := closed (t := data38) (by decide +kernel)

private def box39 : ℕ × ℕ := (15290928978655972629713979079015793145235726424735366658244014764972143883172331765760,15526174039933476527635064053342037240824303428210142070051524583387305342671368552448)
private def data39 : Tree :=
  .split 3
   (.split 6
    (.leaf [1685568,905344,496512,963776,7895044,1738758,9633988,9634116,9634244,9634372,2747010,5493508,4211524,10965012,39061528,62662682,300658411221,142153910741,6588365301,31160695221,43642943917,272064144683,43623174491,59259539799])
    (.split 4
     (.narrow [⟨2,0,false,59678720⟩,⟨2,2,false,6348800⟩,⟨14,0,true,64757760⟩,⟨14,2,true,11427840⟩,⟨19,5,true,11427840⟩,⟨1,1,false,1523712⟩,⟨1,3,false,1523712⟩,⟨1,6,false,19300352⟩]
      (.leaf [2176]))
     (.split 0
      (.narrow [⟨2,2,false,3809280⟩]
       (.leaf [1204288,1122432,443584,6205444,6205636,4424006,9511236,9511364,1119046,10631748,4055746,10507012,124486,12228628,69877786,20688928,391005619713,330249897685,203354409429,36648804797,108333062573,88607084887,52347326815]))
      (.narrow [⟨14,2,true,8888320⟩,⟨19,5,true,8888320⟩]
       (.leaf [12352,8320,7360,65540,51396,53574,102724,14918,119236,92740,53954,27974,92932,28166,118804,677914,143392,498146817,3183494657,3094185685,2363361749,1694661037,90495323,877221227,482662743,472176991])))))
   (.split 6
    (.split 4
     (.narrow [⟨2,0,false,59678720⟩,⟨2,2,false,6348800⟩,⟨14,0,true,64757760⟩,⟨14,2,true,11427840⟩,⟨19,5,true,11427840⟩,⟨1,1,false,1523712⟩,⟨1,3,false,19300352⟩,⟨1,6,false,1523712⟩]
      (.leaf [2176]))
     (.split 0
      (.narrow [⟨2,2,false,3809280⟩]
       (.leaf [1316928,819328,299584,341184,7487492,7487684,278854,7766340,7766468,7766596,6841026,2484996,8432452,12386324,70776858,24956960,480595953153,405881587413,151423375861,45519165917,27277535701,9158142381,112345045335]))
      (.narrow [⟨14,2,true,8888320⟩,⟨19,5,true,8888320⟩]
       (.leaf [14400,10368,4672,4992,3264,75780,37060,16710,57668,35398,92612,92740,27330,92932,143380,821274,1169235457,4525671937,4704798421,873626109,140671421,682785205,2242017709,810112363,1816745307,428430675]))))
    (.split 4
     (.narrow [⟨2,0,false,59678720⟩,⟨2,2,false,6348800⟩,⟨14,0,true,64757760⟩,⟨14,2,true,11427840⟩,⟨19,5,true,11427840⟩]
      (.leaf [2176]))
     (.split 0
      (.narrow [⟨2,2,false,3809280⟩]
       (.split 1
        (.split 3
         (.leaf [1173568,1390720,252800,390336,6068228,6068420,4141382,9228612,9228740,981830,10869316,3812034,10210052,12406804,70897690,20228128,402950997505,340316227285,191140596181,53694456253,103574323629,85318750551,50401169759])
         (.split 5
          (.leaf [10304,14464,7040,61444,37060,22790,26884,33092,27206,84420,129604,41666,84740,129044,733210,206880,4995433985,4235036373,1477769661,153573853,763543981,1172187605,740612447])
          (.leaf [1230912,1409152,545664,177344,9062404,8431940,946758,9378244,9069124,4024964,310534,9069316,2477574,12380180,70742042,30230560,250942078593,405687776849,72305624581,154775076485,98340264437,10152794605,68940159453,96399665621])))
        (.leaf [753728,1357952,9904132,4763780,5140676,3518726,6359430,9904388,7346564,2558404,9904708,5702338,9904900,945670,2160262,9904148,56590362,33011744,102236177921,137733090821,70751102597,225358743253,286032529877])))
      (.narrow [⟨14,2,true,8888320⟩,⟨19,5,true,8888320⟩]
       (.leaf [16448,8320,2624,2944,7360,92164,8454,100676,102852,102980,72386,103172,118804,673818,323616,3787474433,3161294549,2027817429,576854493,362969557,295860653,415553879])))))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok39 : Closed box39.1 box39.2 := closed (t := data39) (by decide +kernel)

private def box40 : ℕ × ℕ := (15290928978655972629713979079015793145235726424735366658244014764972220233259764531200,15526174039933476527635064053342037240824303428210142070051524583387381692758801317888)
private def data40 : Tree :=
  .split 3
   (.split 6
    (.split 4
     (.narrow [⟨2,0,false,59678720⟩,⟨2,2,false,6348800⟩,⟨14,0,true,64757760⟩,⟨14,2,true,11427840⟩,⟨19,5,true,11427840⟩,⟨1,1,false,19300352⟩,⟨1,3,false,1523712⟩,⟨1,6,false,1523712⟩]
      (.leaf [2176]))
     (.split 0
      (.narrow [⟨2,2,false,3809280⟩]
       (.leaf [14400,8320,9408,100356,100484,6406,106820,106948,107076,60034,107268,108564,618522,333856,3049276929,2557314773,2833123797,74473965,74473917,153573805,136630615,71915863]))
      (.narrow [⟨14,2,true,8888320⟩,⟨19,5,true,8888320⟩]
       (.leaf [14400,6272,7360,88068,51396,20742,72004,37446,108996,109124,29378,101124,9798,124948,714778,161824,1504779777,2713732609,3496838869,1759381973,2030205357,1030017371,761578843]))))
    (.split 4
     (.narrow [⟨2,0,false,59678720⟩,⟨2,2,false,6348800⟩,⟨14,0,true,64757760⟩,⟨14,2,true,11427840⟩,⟨19,5,true,11427840⟩]
      (.leaf [2176]))
     (.split 0
      (.narrow [⟨2,2,false,3809280⟩]
       (.leaf [1134656,1056896,408768,9760772,9760900,1900806,1585542,7344452,9761220,1069894,10830404,5755586,10488580,343622,10870804,62122010,32536608,264438302209,51964296709,256161711829,288649775573,12556722621,22500825525,23826059615]))
      (.narrow [⟨14,2,true,8888320⟩,⟨19,5,true,8888320⟩]
       (.leaf [14400,4224,7360,102404,88196,10502,24966,88388,14918,102852,102980,62146,103172,3590,9862,6286,102420,587802,358432,2378188289,491798021,283129477,2423097045,2296252885,682865117])))))
   (.split 6
    (.split 4
     (.narrow [⟨2,0,false,59678720⟩,⟨2,2,false,6348800⟩,⟨14,0,true,64757760⟩,⟨14,2,true,11427840⟩,⟨19,5,true,11427840⟩]
      (.leaf [2176]))
     (.split 0
      (.narrow [⟨2,2,false,3809280⟩]
       (.leaf [10304,14464,7040,3264,98308,77956,16646,31110,69892,10564,20998,98756,98884,70338,99076,106516,610330,327712,2512406017,1028668933,2758641365,2094926293,369414621,623335901]))
      (.narrow [⟨14,2,true,8888320⟩,⟨19,5,true,8888320⟩]
       (.leaf [14400,10368,2624,4992,3264,83972,14468,6340,18694,33158,20804,64070,84420,84548,96962,84740,116756,665626,290848,3720365569,1095777797,3832383189,1180834269,2035448285]))))
    (.leaf [1245248,1323136,342912,10100740,8243332,213254,606598,8243524,1856006,10101188,637444,9464388,8243844,10101508,214534,607878,11110420,63490074,29925408,324098082369,19878917765,283475193493,220535067029,33152989693,60822813149]))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok40 : Closed box40.1 box40.2 := closed (t := data40) (by decide +kernel)

private def box41 : ℕ × ℕ := (15290928978655972629937150634602481714702994120119707320482532546126248486541568409600,15526174039933476527746649831161362114024179297952760342592774293788450484869785305088)
private def data41 : Tree :=
  .split 5
   (.split 2
    (.narrow [⟨2,0,false,41902080⟩,⟨2,4,false,24125440⟩,⟨18,6,true,46981120⟩]
     (.leaf [780352,1616000,5808132,5808324,4010246,5929284,5929412,3889990,11725380,3506882,10064644,708230,12732436,72755226,18962464,441068832257,23167252097,371386617557,139734417877,62412853693,3975010733,127527416245,73294909791,87257411935]))
    (.narrow [⟨14,0,true,46981120⟩,⟨2,4,false,19046400⟩,⟨8,6,true,46981120⟩]
     (.split 1
      (.split 3
       (.split 5
        (.leaf [22592,4224,4608,11136,11392,94276,94404,74052,70084,2886,70212,9542,74500,114708,448536,655386,685782657,694077013,3095189205,842164645,1496355253,1714581835,1362143579])
        (.split 4
         (.narrow [⟨2,0,false,38727680⟩,⟨2,2,false,27299840⟩,⟨14,0,true,43806720⟩,⟨14,2,true,32378880⟩,⟨2,0,false,41902080⟩,⟨2,2,false,30474240⟩,⟨2,4,false,25395200⟩,⟨2,7,true,103485440⟩,⟨8,6,true,43806720⟩]
          (.leaf [2944]))
         (.narrow [⟨18,6,true,43806720⟩]
          (.leaf [1652800,727168,379392,662400,439424,7096324,7096516,6900036,6175172,475974,8149572,4708996,843078,7947012,12267540,34385944,70103066,182617912961,86529027649,18140579409,77999883861,219454166741,113283850669,153774303669,112843112779,64711313755,55051895131,56249368927]))))
       (.split 5
        (.split 4
         (.narrow [⟨2,0,false,38727680⟩,⟨2,2,false,27299840⟩,⟨14,0,true,43806720⟩,⟨14,2,true,32378880⟩,⟨2,0,false,41902080⟩,⟨2,2,false,30474240⟩,⟨2,4,false,25395200⟩,⟨2,7,true,103485440⟩,⟨8,6,true,43806720⟩]
          (.leaf [2944]))
         (.narrow [⟨18,6,true,43806720⟩]
          (.leaf [1638464,874624,367104,449408,449664,4264004,4264132,4829510,8552772,8552900,7995972,2773700,1101126,8461060,13056020,21067800,74606618,207395767809,27126675073,133020796561,89279569477,27131364949,267772548821,114424701357,147592352181,165832600939,35033237975,145568985439])))
        (.leaf [1398848,1200256,174592,691072,363648,7995396,7995588,7995716,7995844,10748484,5935748,1490182,7996164,12120084,69255194,26109984,70762120705,226853662273,397161285265,170347998789,31221508597,90231171509,36321784285,135092554199])))
      (.split 3
       (.split 5
        (.leaf [1779776,645248,238080,498560,793728,10055684,94276,10150084,6617412,6681028,5575236,5528260,1107270,6886148,11716628,38477848,66955290,116794203729,288042272389,95906748117,57068906933,17686489509,107998122421,201263577451,131292840283])
        (.leaf [1615936,905344,311808,566144,461952,9238532,9238724,6854980,6855108,11221572,7592580,728326,7574276,12277780,70158362,22380576,402343341633,79282150929,290726626949,111613068949,30550419957,100230392245,42977569205,78142619995,71003591127]))
       (.leaf [18496,12416,2560,9088,9344,104452,104644,104772,104900,105028,105092,94980,104468,593946,340000,2780841473,2289053333,3035238805])))))
   (.narrow [⟨11,4,false,17776640⟩]
    (.split 2
     (.narrow [⟨2,0,false,41902080⟩,⟨2,4,false,24125440⟩,⟨18,6,true,46981120⟩,⟨19,5,true,29204480⟩]
      (.leaf [10304,26752,4992,45318,18758,64326,64004,45700,77062,131844,54918,143380,821274,6457144961,4719656513,73273045,2080386493,503327063,1681258871,2498916703]))
     (.narrow [⟨14,0,true,46981120⟩,⟨2,4,false,19046400⟩,⟨8,6,true,46981120⟩]
      (.split 1
       (.split 3
        (.leaf [1697856,2105472,1055616,2435076,2435268,1874182,1288518,2435396,2138564,3164998,5599812,12227204,7331078,7877380,4976262,13959188,79761434,620369032833,457436053057,183506696629,79829299531,56776511959,127321401719,193624961375])
        (.leaf [12352,22656,7040,22532,22660,10502,35076,28996,65988,64326,53764,129668,52486,9606,129796,129044,739354,69664,4518329921,3232253585,2366976401,1006644653,268447095,1223846263,439511399,1693610335]))
       (.leaf [8256,20608,2944,24580,24772,100614,24900,8580,19206,51716,127620,77062,23942,92932,137236,782362,26656,5256527425,67120569,3769124485,1762996613,1342188989,565346635,2297588087,1425174879])))))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok41 : Closed box41.1 box41.2 := closed (t := data41) (by decide +kernel)

private def box42 : ℕ × ℕ := (15290928978655972629937150634602481714702994120121115731005410118120487383670869360640,15526174039933476527746649831161362114024179297954168753115651865782689381999086256128)
private def data42 : Tree :=
  .split 5
   (.split 2
    (.narrow [⟨2,0,false,41902080⟩,⟨2,4,false,24125440⟩,⟨18,6,true,46981120⟩]
     (.leaf [10304,12416,83972,16516,6340,84292,84356,6918,84548,25220,90884,131092,743450,276512,4995433985,678440593,82448785,3564121749,1490971125,1022220765,302997973,973089111]))
    (.narrow [⟨14,0,true,46981120⟩,⟨2,4,false,19046400⟩,⟨8,6,true,46981120⟩]
     (.leaf [1370176,1308800,408064,961408,146560,9324548,9324676,9324804,9324996,9325124,6326916,9325316,11450388,65433626,30445600,80828450305,26403161665,214420172433,151345828241,269739902533,105502486165,52360800757,45918351837,69728520663])))
   (.narrow [⟨11,4,false,17776640⟩]
    (.leaf [75904,7040,137476,137604,4998,137732,137988,137236,759834,1036011009,3981459009,3497012881,1491734929,1955854801,490132905,144050733,479459667,4046902571]))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok42 : Closed box42.1 box42.2 := closed (t := data42) (by decide +kernel)

private def box43 : ℕ × ℕ := (15290928978655972629937150634602481714702994120119707320482532546126324836629001175040,15526174039933476527746649831161362114024179297954168753115651865782765732086519021568)
private def data43 : Tree :=
  .split 3
   (.split 5
    (.split 2
     (.narrow [⟨2,0,false,41902080⟩,⟨2,4,false,24125440⟩,⟨18,6,true,46981120⟩]
      (.leaf [14400,18560,13440,92164,92356,67908,67972,68164,25220,92932,129044,737306,221216,4995433985,4235210373,82448773,1625188853,686676445,1242522069,827441499]))
     (.narrow [⟨14,0,true,46981120⟩,⟨2,4,false,19046400⟩,⟨8,6,true,46981120⟩]
      (.leaf [1531968,532608,188928,72832,10496004,4049030,9078916,1241350,2365830,1986820,7090500,9079236,9079364,8440452,10496772,10496020,59971610,29642784,47475344961,47475344913,86398486097,259450220165,231138267525,77532773973,33704536565,33704538589,132688918099])))
    (.narrow [⟨11,4,false,17776640⟩]
     (.leaf [166016,223364,223748,111364,223252,1707099649,6397378113,5510278789,2431259013,3969120709,9026615339,7335238955])))
   (.leaf [6208,139392,188548,188676,188804,189188,188436,6807373313,4764741269,6183713173,7483910187,6190202155])
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok43 : Closed box43.1 box43.2 := closed (t := data43) (by decide +kernel)

private def box44 : ℕ × ℕ := (15290928978655972629937150634602481714698673350737492012248625771333372532097203159040,15526174039933476527858235608954706398757813145646339084234793641671042866569864347648)
private def data44 : Tree :=
  .narrow [⟨14,2,true,17776640⟩,⟨19,5,true,17776640⟩,⟨2,4,false,12697600⟩,⟨18,6,true,58408960⟩]
   (.split 1
    (.split 3
     (.split 4
      (.narrow [⟨2,0,false,59678720⟩,⟨2,2,false,6348800⟩,⟨14,0,true,64757760⟩,⟨14,2,true,11427840⟩,⟨19,5,true,11427840⟩]
       (.leaf [2176]))
      (.narrow [⟨18,6,true,46981120⟩]
       (.split 0
        (.narrow [⟨2,2,false,3809280⟩]
         (.leaf [12352,16512,7040,7296,55300,55492,16646,69956,68036,55876,43714,17670,123652,97926,122900,696346,182304,2579514881,2766157441,759179649,3765274325,752749013,968796637,976384343,573731151,754086239]))
        (.narrow [⟨14,2,true,8888320⟩,⟨19,5,true,8888320⟩]
         (.leaf [18496,2176,2944,9344,73732,22980,23044,66178,146180,204422,145428,471066,221216,2982168065,6658471553,954075605,2370095829,2083412701,1544622589,348057859,2028734979,1167225175,1156739423])))))
     (.leaf [1472576,901248,109440,11218948,11219268,11219396,8724996,2492996,11219588,11219716,11218964,64102426,33239072,293630658049,249182563985,324016935313]))
    (.narrow [⟨13,6,true,53329920⟩]
     (.leaf [14400,26752,9344,151556,32902,59524,73990,74118,2820,36358,151572,860186,4128,1438664193,2437955077,2020617861,2364150149,1819291333,275787413,2952801789,2968129795,372048955,1610624379])))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok44 : Closed box44.1 box44.2 := closed (t := data44) (by decide +kernel)

private def box45 : ℕ × ℕ := (15290928978655972629713979079015793145243503809623354213064625346719729999247524659200,15526174039933476527635064053342037240830352505343835091055788574974522313600547012608)
private def data45 : Tree :=
  .split 6
   (.leaf [1497152,622720,8550468,8550596,8550724,8550852,9622084,9622340,11577364,43733016,66150426,336561653461,103566313941,45448288693,99202488749,90534668587,90534667563,99202492763,45448292695])
   (.split 0
    (.narrow [⟨2,2,false,3809280⟩,⟨2,4,false,39362560⟩,⟨18,6,true,31744000⟩]
     (.leaf [1062976,1618048,244864,7157828,7157956,1958214,5984580,5984708,3132230,9116228,3052226,2026244,7091012,14338068,81934362,907296,556361860609,469836334805,102619767221,186975609261,225445253467,27272778071,99997014487,36922466655]))
    (.split 1
     (.split 2
      (.narrow [⟨2,4,false,39362560⟩,⟨18,6,true,31744000⟩]
       (.leaf [14400,10368,3200,108612,41156,4422,80196,102852,11078,102980,11590,101188,13894,3782,155668,675866,1437670913,4592780801,68320937,3563947733,1021184469,806519461,437813901,3371030957,1368756563,613579219,1233134163,1630198107,355129687]))
      (.split 3
       (.split 4
        (.leaf [18496,110660,69828,18758,123332,109124,56004,21830,129796,5830,174100,442394,3048283649,4190127617,168026761,879593173,1759381973,2886290085,293857933,1073854173,2088968621,1566085541,3175696979,698179915,426039643,2635950427,832397655])
        (.narrow [⟨18,6,true,26664960⟩]
         (.leaf [16448,100420,63684,16710,10564,92612,25414,92740,53956,25926,117508,145428,329752,426010,2712739329,96486913,1755530965,1292405205,1946765989,565047949,2088968621,894996901,1041789529,700658003,1497975379,2632837467,559456599])))
       (.split 4
        (.leaf [10304,12416,55364,55492,41286,80196,80260,19270,96836,17090,88836,11076,143380,819226,5398087169,4570580693,417204693,619567541,2632833453,1830644059,369416535,1100833111,281336159])
        (.narrow [⟨18,6,true,26664960⟩]
         (.leaf [1454144,297088,35968,6389764,5437636,1911110,5548356,797254,6343044,1956678,4946436,3355204,8325892,11782164,49344536,67321882,18944083585,18942291541,203348448981,159729796821,10820501973,64104552885,207851739565,5129843027,16472840539,187786193243,75654275415])))))
     (.split 2
      (.narrow [⟨2,4,false,39362560⟩,⟨18,6,true,31744000⟩]
       (.leaf [1298496,1198208,242816,8609860,8609988,1202502,8610116,8610244,1203014,11553348,4983490,588548,9227076,11552788,66011162,29313056,370805851649,313137137365,188590459349,16913043901,79465488821,79478049119]))
      (.split 3
       (.split 4
        (.leaf [10304,12416,61444,61636,35142,69956,63940,25414,96836,21186,97028,143380,823322,5532304897,4637689557,215878101,1015226797,2163071413,1310556491,100981083,698179931,1690622303])
        (.narrow [⟨18,6,true,26664960⟩]
         (.leaf [1552448,116864,8001540,8001732,104710,3428676,8106436,2241028,5866052,3033796,8233732,12245012,43567128,61673498,2455584,4471392,97931216513,97929424469,255762581205,139125268909,105651933605,47580196443,46172430811,195175162203,53776785751])))
       (.split 4
        (.leaf [991296,1093760,8032260,5200004,2830532,2830598,8032580,8032644,291590,2542406,10863172,4758210,9593604,1147716,124486,11528212,65875994,28555296,349398124033,295017744085,238586563029,25838522813,66923125173,88728236383])
        (.narrow [⟨18,6,true,26664960⟩]
         (.leaf [1769536,406656,9832452,4917380,4917444,4917508,4917572,9832836,9822724,12868,2448066,578886,9833220,9832468,19591192,56191002,37912608,78609260097,78599173781,144563193557,74571127253,183358753237])))))))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok45 : Closed box45.1 box45.2 := closed (t := data45) (by decide +kernel)

private def box46 : ℕ × ℕ := (15290928978655972629713979079041773733709745831675210565009282932098266435928293539840,15526174039933476527523478275574673544562960679703521111881304384464781615797988343808)
private def data46 : Tree :=
  .split 0
   (.narrow [⟨2,2,false,3809280⟩,⟨2,4,false,39362560⟩]
    (.split 1
     (.leaf [1015872,1454208,191680,6678596,7313604,2066758,5697860,5697988,3683142,9380356,1897090,10046276,14428180,82448410,558911997441,471983818453,2363361749,6073669037,181273941437,45862441389,134857191849,104832643419,224360524119])
     (.split 3
      (.leaf [10304,14464,71748,71876,18758,61764,61892,29510,23044,68164,14978,105284,145428,825370,5666522625,4771907285,895800749,345858493,1159551405,1100829109,2364402011,1089333591])
      (.split 5
       (.leaf [10304,14464,71748,71876,28998,65860,37252,29124,35654,64004,37444,14978,101188,141332,811034,5330978305,4503471829,484313557,232494509,204539325,1092442549,1964857773,2364402011,955115863])
       (.leaf [1212480,1118336,238784,9439236,9439428,1624390,8524100,8524164,2540358,11063812,3598978,10265412,1349190,11436052,65343514,27834400,281819497985,54785613441,54771861077,228311533269,264289257941,38396584381,44855808437,30013253979,27046486367])))))
   (.narrow [⟨19,5,true,26664960⟩]
    (.split 1
     (.split 2
      (.narrow [⟨2,4,false,39362560⟩]
       (.leaf [18496,5312,118852,127300,127428,121348,6724,64196,15814,103236,24134,172052,358426,2779848193,4324345345,1550681813,1490946517,568038837,3623990957,135827949,3243807149,767762857,3122164305,1028214339,1894639955,1552101723]))
      (.split 3
       (.leaf [18496,3264,106564,80196,106948,12804,94788,60100,5574,107332,147476,335896,436250,2981174785,2091075285,822643157,1833519781,639140493,3303922093,632152665,230891941,169374281,1968742739,1812548179,1552101723])
       (.leaf [1830976,125056,70848,6139972,4303044,1796422,7633220,7633284,305990,5222916,2781764,7568196,370246,11933716,48326680,68198426,50216814145,50215022229,340921620181,50199040493,62299607477,199939887533,60286345555,141004321115,46790469975])))
     (.split 2
      (.narrow [⟨2,4,false,39362560⟩]
       (.leaf [12352,14464,3264,94212,65732,78148,78276,17222,70148,25156,19074,97092,143380,819226,5398087169,4503471829,551422421,366712245,485349813,2572718509,1029218643,2163075419,75706711]))
      (.split 3
       (.leaf [1534016,350336,210112,6297604,6297796,1683782,5486916,5487044,2495302,7504388,504388,5706500,2657092,11782164,49993752,67332122,21896873537,21895081621,252203701973,112015394517,29491959213,150339443117,104578191797,206375348571,67661326679])
       (.split 4
        (.leaf [10304,14464,3264,67588,67780,26950,76100,41348,35268,19270,53764,41540,27266,23300,70468,3654,143380,815130,5532304897,4704798421,874025453,1498976693,1633194413,2224910683,815624535])
        (.leaf [1769536,406720,9832452,4917380,4917444,4917508,4917572,9832836,9832964,2448002,9822980,13124,579142,9832468,19591192,56191002,37912608,78609260161,78599173717,144563193557,74571127253,183358753237]))))))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok46 : Closed box46.1 box46.2 := closed (t := data46) (by decide +kernel)

private def box47 : ℕ × ℕ := (15290928978655972629825564856835118018443379679367380896128424707986543570411621089280,15526174039933476527635064053368017829296594527395691443000446160353058750281307004928)
private def data47 : Tree :=
  .narrow [⟨2,2,false,3809280⟩,⟨2,4,false,39362560⟩,⟨18,6,true,31744000⟩]
   (.split 1
    (.split 3
     (.split 5
      (.leaf [16448,8320,75844,75972,45382,41284,68036,54086,98820,4804,48454,32198,47940,75334,116756,182296,667674,2840608321,1759596181,84864661,1617790677,1155402197,1352491437,1025333685,899502501,1240858971,1294653787])
      (.leaf [18496,10368,9408,81988,71876,59716,68036,11078,123396,86660,11526,85382,27460,75270,131092,673818,424689281,6192375361,1088507541,1967445653,403262133,402665181,1562204589,832393641,1436373429,402665043,273242531,1375076699,556456283]))
     (.split 5
      (.leaf [1140800,1128576,7346244,8069316,880966,8087876,8087940,863046,9429508,6273668,378118,304518,6468356,2485060,14114836,80660506,291952936449,233627991617,223691599509,238914733781,43975006645,198124067245,66934624681,23118348635,174435522907,113910321495])
      (.leaf [14400,14464,51268,37060,39236,55684,45894,117252,121476,40326,58116,67078,133140,763930,2080,4384112257,1293428289,4376770129,1352491453,1235046837,563958189,706572713,536882531,569770331,1207971167])))
    (.split 3
     (.split 5
      (.split 2
       (.narrow [⟨2,0,false,37457920⟩,⟨2,4,false,46346240⟩,⟨18,6,true,24760320⟩]
        (.leaf [12352,10368,106564,106692,65862,98756,62278,105028,10884,97542,44422,84804,89606,147476,309274,4055909889,1833975361,3190782597,205729493,3502031317,432325269,1352491437,2033768869,2590526041,639517267,229400907,739811803,2504108379]))
       (.leaf [1316928,843904,8601668,8601796,7493956,7494084,1106758,10854916,7836292,1942212,29958,2084230,8518404,82756,12304404,70316058,19054624,449584315969,381330321045,19468748501,7128091093,65105912237,110077237685,51499077979,56309143003,49874477407]))
      (.leaf [10304,16512,61508,35012,53574,45380,14724,31172,133636,92804,42374,29444,110086,135188,735258,4115676801,1494754881,4108334661,134826677,216498845,1084055997,1696422317,1704808885,683602243,806920667,608785883,268447071]))
     (.leaf [10304,10368,86020,20612,65732,45316,43332,86404,88580,51844,9478,94980,5638,120852,690202,282656,767575553,1968193153,1968193089,1960851093,1960851029,1177414101,94196149,899502557,273242583,213918047])))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok47 : Closed box47.1 box47.2 := closed (t := data47) (by decide +kernel)

private def box48 : ℕ × ℕ := (15290928978655972629825564856835118018443379679367380896128424707986543570411629977600,15526174039933476527635064053368017829296594527395691443000446160353058750281315893248)
private def data48 : Tree :=
  .narrow [⟨19,5,true,26664960⟩]
   (.split 1
    (.split 2
     (.narrow [⟨2,4,false,39362560⟩,⟨18,6,true,31744000⟩]
      (.leaf [16448,12416,5248,11456,106564,104644,106820,106948,4934,107012,6788,29958,36230,86788,26118,106516,608282,294944,3176152641,2031021717,611157717,2497579477,89690541,633545129,202940883]))
     (.split 3
      (.split 4
       (.leaf [1202240,1202304,36032,6621252,6621380,8689990,6359364,9314756,5628742,8645124,4356804,7638278,6988548,8324614,11941908,68245530,23114827265,312413797953,312409517717,227782035925,174431525293,108947251621,33984176459,37403023707,145577830747,32843325783])
       (.narrow [⟨18,6,true,26664960⟩]
        (.leaf [1925184,5844996,5875908,2259270,5876036,5845380,2259782,9519620,7492228,382214,9519876,382470,13518868,17442840,72112154,147600776705,122764148353,122764148289,93297110677,93297110613,168923711189,29461400245,28589778653,221005076909,90955092405,221005080923,90955096407,29461400151])))
      (.split 4
       (.leaf [1345600,630912,230592,8742916,8743108,1515846,10256708,10256772,10525188,4942468,619782,10113796,144902,11079700,4638744,63309850,31084576,284026748481,284022468245,14368474837,186577193429,8746734005,49683141037,18213593431,751098207,26249883999])
       (.narrow [⟨18,6,true,26664960⟩]
        (.leaf [1826880,6545412,4409540,4411716,6547844,8966,11831812,11209348,9270662,8581892,3733126,12042260,30959642,17002528,20386144,20386272,456295202369,152489698961,25049966161,147325992581,24226311613,85438177725,27401011677,67198554549,89690541,64857133347,5197352227,97240755551,15779180895])))))
    (.split 2
     (.narrow [⟨2,4,false,39362560⟩,⟨18,6,true,31744000⟩]
      (.leaf [1374272,1044608,492672,308416,10463236,10463428,10463556,6658436,3805636,10463748,1172742,1236358,10464004,1787398,3401350,10463252,59785242,35616800,111422750337,208462167617,167991242389,85705197269,257108609493]))
     (.split 3
      (.split 4
       (.leaf [1372224,645248,40128,9537540,9537732,2017542,9537860,2478468,7061956,2018118,9804292,887364,3044036,1692998,10013444,1541638,10688532,2398232,61081626,33912864,265840246337,265835966101,243686836693,15242305981,22504051125,22494370143])
       (.narrow [⟨18,6,true,26664960⟩]
        (.leaf [1826880,6547460,4411588,8454,4409668,6545796,10981892,11209348,7525766,9431812,5478022,12042260,30959642,17002528,20386400,20386528,32167181953,424150056513,147325992593,177521305221,27401015773,50532986301,35509182909,67198554549,59018662179,10968714531,89694555,70934080863,65708175711])))
      (.leaf [14400,6272,96260,96388,96580,96644,111108,57988,107268,20102,110612,620570,340000,96486913,961560193,2639281729,67120809,2631939733,350238293,1693061589,77181405,67120573,344138173,89690549,409524567]))))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok48 : Closed box48.1 box48.2 := closed (t := data48) (by decide +kernel)

private def box49 : ℕ × ℕ := (15290928978655972629713979079015793145249552886758455644591766910301185867306021847040,15526174039933476527523478275548692956102767734786766191463788362667701047175716651008)
private def data49 : Tree :=
  .split 0
   (.split 1
    (.split 2
     (.leaf [30784,19584,137284,59588,137668,137796,107204,107332,32326,26310,196628,79898,2377195009,6203393537,842166921,6009549445,1091078613,4506608045,808951379,2505214291,5167494747,1885506011,84052315,889358679])
     (.narrow [⟨16,4,true,62218240⟩]
      (.leaf [16448,5120,120900,41156,51524,82308,14788,25414,64004,33348,43716,25926,119620,139284,366616,403482,1974541825,304568969,286191189,1352877781,1762167253,1477003941,835449485,2359124397,1501745491,2303281747,831084835,135596507,1623982427])))
    (.split 2
     (.leaf [1456192,665728,566400,9418820,9418948,8321348,8538500,881092,4377092,5042756,3164866,9419588,11356180,39587864,64886810,304684943061,163226094037,63428190637,35989051813,209250249003,7863437787,91558676827,31826544983])
     (.narrow [⟨16,4,true,62218240⟩]
      (.leaf [1581120,346240,730240,9486404,9486532,8958276,8958340,531270,9304644,4391618,185670,9487172,9598996,27715608,54855706,34099232,213282670293,245166016981,11351712181,3701301677,21091543387]))))
   (.split 1
    (.split 2
     (.leaf [162566208,36334720,840398916,301760708,521113924,480233860,419631556,583778820,316084804,364102340,840399684,1313812500,5901387800,4702142490,399990015569,26564051414741,13190852412069,3296155824781,29486778014125,13973966709075,16087033696851,13564261861723,4556094343639])
     (.narrow [⟨16,4,true,62218240⟩]
      (.leaf [1468480,470144,4139012,4993092,5044420,4823364,2034246,8909188,1053188,8680004,51908,9130756,12001300,45088792,68005914,90097285,391594454741,1646746253,26926242229,226373786029,1712878169,65633698083,233552216411])))
    (.split 2
     (.split 3
      (.split 4
       (.leaf [18496,3200,100420,100548,100804,2886,100932,45764,3398,101188,5830,147476,358424,423962,2914065921,163595777,134825641,2317834885,2426619605,419989973,1552097709,1760418213,352330273,2281882203,544240091,2770823515,550240599])
       (.narrow [⟨18,6,true,8888320⟩]
        (.leaf [16448,3072,3200,100420,98500,35204,65988,76292,25156,41668,101188,141332,352280,505882,2444303873,1647473285,2967023317,98726541,276834849,1350771117,1894635941,1677833819,3305277787,409110999])))
      (.split 4
       (.leaf [1431616,47232,138368,10760196,5763268,2621764,1845830,9808260,953094,10099204,660806,10760964,13719572,30441496,62115866,212360830465,316898449109,121148836309,74089398949,8558959245,9598177725,228856813997,6526345761,5456796163,92544352547,82678232667,11617202651,248255048027,11617202527])
       (.narrow [⟨18,6,true,8888320⟩]
        (.leaf [18496,5248,104516,61636,43332,104836,111108,10946,105220,137236,221208,702490,2242977281,356730501,347739861,3436785365,622760405,77502173,202936765,478161441,1894635949,1580656929,336761435,347245019,1694665051,342002015]))))
     (.narrow [⟨16,4,true,62218240⟩]
      (.split 3
       (.leaf [1339456,35968,8646660,5023940,2896196,2144838,7729540,914246,8538628,553540,1231556,10699524,12265492,49080344,62951450,361596546773,40333036197,169525584301,44710091189,151003681,557849091,83904065827,40332608091,199466903899,67250450783])
       (.leaf [1697856,302208,9093124,8071364,8071428,9093508,125702,203654,9492996,664132,3672770,1766148,7723844,10158100,28602392,58040346,30746656,6669479441,254356827861,106049382869,72162140629,34831110589,58671132963,33580214623])))))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok49 : Closed box49.1 box49.2 := closed (t := data49) (by decide +kernel)

private def box50 : ℕ × ℕ := (15290928978655972629713979079041773733715794908810311996536424495679722303986790727680,15526174039933476527523478275574673544569009756838622543408445948046237483856476643328)
private def data50 : Tree :=
  .split 1
   (.split 2
    (.split 3
     (.leaf [28736,15488,15552,90180,47300,22852,90564,90628,45764,90948,131092,602136,397338,1956857557,889752021,2014479013,2703055277,228413861,67120723,1364363603,1946168923,1627556187])
     (.split 4
      (.leaf [12352,10368,5248,100420,84164,84292,84356,23366,98820,37506,9542,74564,34374,135188,776218,967908865,3854583297,4033709781,1222511061,503633325,891115957,1235046829,1109225897,690448723,1758200155])
      (.narrow [⟨18,6,true,8888320⟩]
       (.leaf [14400,3200,122948,80068,6468,113028,15174,60358,127492,39554,28038,34246,101188,28230,151572,489498,2444303873,2176861697,4037232341,1762167253,208504541,751097277,2090863137,1436373421,1979961945,907899305,1410515235,1890748763]))))
    (.narrow [⟨16,4,true,62218240⟩]
     (.leaf [1597504,47232,298112,4333572,3784772,8118468,6736196,6736260,1385222,9683460,2802306,8901444,10262548,37335064,58638362,25966624,111073760981,168789493461,148259455445,44570599869,52103565749,45378961755,25642955103])))
   (.split 2
    (.split 3
     (.split 4
      (.leaf [12352,12416,3200,94276,94404,49476,37252,43460,17222,98820,14978,95044,143380,821274,5330978305,4503471829,685640149,90494381,756898229,1562204589,966611365,3106367835])
      (.narrow [⟨18,6,true,8888320⟩]
       (.leaf [16448,5120,114756,59588,16708,115076,27590,117252,6786,28102,107332,7750,143380,294936,479258,1907432961,558057093,3097708245,1359514069,543669981,77423037,1956645409,2166184365,303919529,1343406371,671200859,806523483,2164427099])))
     (.split 4
      (.leaf [14400,10368,5248,3264,20484,84036,106692,106820,84356,107012,62082,107332,106516,606234,376864,2915059201,2423097045,3101559253])
      (.narrow [⟨18,6,true,8888320⟩]
       (.leaf [22592,5248,124996,28868,8452,115076,21254,29574,115204,86658,11526,11654,125764,137236,59416,593946,71712,3048283649,562572817,3768796885,1152627165,1155402205,899844573,748685857,441803229,426631683,3155345699,335656539,352487771]))))
    (.narrow [⟨16,4,true,62218240⟩]
     (.split 3
      (.split 5
       (.leaf [1744960,200832,8099844,8100036,3864900,6480260,1620806,9226756,901762,546118,3194310,1309444,6792004,12865556,26380312,73517082,186054155777,2770847297,101893291585,353202542293,68394632917,126644740525,90011687349,85792215461,29535269339,235907017051,29535269215])
       (.leaf [2209856,632000,7415876,3832004,3825988,6216068,11756036,3623554,8725894,7410436,11757588,27670552,46706714,28569632,325093697089,815699525,21412724437,155367720661,9609746901,94439508437,39125076661,126538961621,45778559421,96663851445,96465269213,117468484099,208695771]))
      (.leaf [1753152,9803780,6424708,3156164,9580804,9812356,1997574,3275654,9818628,3773058,9818948,292422,9818132,13152280,54818842,37797920,41699384961,107332775441,41689298517,169527690965,79669998037,183291644373,12372806357,477340125,3711961633,5598007811,487748903]))))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok50 : Closed box50.1 box50.2 := closed (t := data50) (by decide +kernel)

private def box51 : ℕ × ℕ := (15290928978655972629713979079041773733715794908810311996536424495679722303986799616000,15526174039933476527523478275574673544569009756838622543408445948046237483856485531648)
private def data51 : Tree :=
  .narrow [⟨19,5,true,26664960⟩]
   (.split 1
    (.split 2
     (.split 3
      (.leaf [41024,7296,23744,81988,82116,31044,92612,92676,17092,17670,66886,171462,82756,124948,641050,5726289473,155403925,3568965333,403866277,1424873901,1633194405,402665051,2701298011])
      (.split 4
       (.leaf [1493056,10299460,2463940,5994820,10318212,12007940,1231556,105798,3421638,8170244,2130756,13959188,18434072,58728474,10863072,240680771073,112093838913,283948304085,3438526933,124839823829,4972855005,115695889069,55440515517,956310049,200610976173,137507291427,200601764187])
       (.narrow [⟨18,6,true,8888320⟩]
        (.leaf [22592,3072,5312,116804,39108,39236,127364,19334,127492,37506,25862,32134,36294,117572,137236,657434,2511412737,1632648769,3772329685,1962131933,746596897,1297650093,2922834209,603991635,1286768987]))))
     (.narrow [⟨16,4,true,62218240⟩]
      (.split 3
       (.leaf [1681472,9007172,6002884,6003012,9007492,9792004,2181828,666950,2966982,7922436,1499972,12421140,30255128,70977562,78066992705,90619002433,71492126357,335558553301,196711668141,46864568757,98390592803,196709450075,13563359583])
       (.leaf [1966144,8515588,5314756,5568772,8518020,299782,715654,11301380,3986050,3364294,8516420,11300884,30474264,62844954,14465056,868832,86793797185,22499829329,333411069653,70882935253,1613807325,8321706669,91276648893,1627398689,95058184669,166515077411]))))
    (.split 2
     (.split 3
      (.split 4
       (.leaf [16448,100356,14404,73924,33092,104836,11078,104964,15686,5574,86788,31556,141332,229400,614426,2645630465,153601601,2896381653,1156825557,554207701,1074954917,2163071405,1007862051,277433635,1073854043,2502388059])
       (.narrow [⟨18,6,true,8888320⟩]
        (.leaf [18496,108612,18628,2372,92548,17222,135684,35458,11526,36230,36294,109316,151572,32792,677914,2846957057,2303737409,3906547413,881006301,485736925,679488033,1350771133,820894125,957512195,2388673571,1359120731,806429151])))
      (.split 4
       (.leaf [20544,3264,59396,38980,32964,33028,98692,4998,109060,57986,30150,99140,6286,116756,280600,612378,122912,16864,699473409,760233537,3299034837,1823715805,612573629,285221409,573430237,1007862051,1149848867])
       (.narrow [⟨18,6,true,8888320⟩]
        (.leaf [2914368,232448,44224,10676292,127172,11911556,1080070,2415494,15550980,736518,8691078,10550020,15585300,62609434,293830991361,205643595329,110009787985,30825956869,151666044453,57258554965,119266684629,98258077405,129403226589,119261045181,159687829981,317126535457,73252923689,151666044499,4172450267]))))
     (.narrow [⟨16,4,true,62218240⟩]
      (.split 3
       (.split 6
        (.leaf [1998912,33984,9981956,7205060,5732676,8507780,1475398,10453508,47746,9982788,118342,13342740,19327000,76249114,248935161345,18213084801,18204257877,136644040405,268449689301,33638918613,13296148925,187853298093,69950017973,91008617763,236102353243])
        (.leaf [1919040,6754308,2091076,4149444,3254596,7950724,12853764,6988420,7636358,5937924,4312582,12859412,51124250,13701152,12040800,12040928,262689795713,89209716289,1704304145,161016200785,262682453573,26253799125,12094177749,160734323133,79753544157,153898615075,1081111003,73241548251]))
       (.leaf [20544,3264,43012,51268,57476,57604,96644,2822,11142,96772,45700,11654,97028,120852,227352,686106,114720,1571888641,353904209,3839899221,415832533,970865117,84299197,427057629,640539101,2299687203])))))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok51 : Closed box51.1 box51.2 := closed (t := data51) (by decide +kernel)

private def box52 : ℕ × ℕ := (15290928978655972629713979079015793145243503809624762623587502918713968896376825610240,15526174039933476527523478275548692956096718657653073170459524371080484076246520414208)
private def data52 : Tree :=
  .split 0
   (.narrow [⟨2,2,false,3809280⟩,⟨2,4,false,39362560⟩]
    (.leaf [1259584,1099904,8513604,6168772,2613574,6768964,2345542,9113988,434950,1577798,11127364,4588162,11516740,11515924,65804314,27799584,355236595201,299983800021,223151524309,4576300525,85664779693,13303146839,85095653727]))
   (.split 1
    (.split 2
     (.narrow [⟨2,4,false,39362560⟩]
      (.leaf [12352,12416,77892,55492,20806,76100,23110,96644,37380,62020,27330,97092,141332,808986,5196760577,4369254101,819857877,361326005,675898813,82696685,2042831277,1099523371,1484992859,612577623]))
     (.split 3
      (.leaf [1482816,520320,7995460,6797508,1345862,9173316,9070980,9071172,103430,9542468,11915284,45781016,61224986,10022209157,290725992149,122021251541,39393015469,36314489325,56051489205,92095943085,49425570385,172139046187,89867366747,50682784087])
      (.split 4
       (.leaf [12352,12416,3264,63556,59588,39238,98564,6726,102788,72196,33348,29378,97092,7750,135188,772122,43040,4659889665,3899492053,1490946517,739807677,1774395821,1300849963,471693659,1084059991])
       (.leaf [1542208,8761348,7866500,7952644,895494,8745348,9753092,3568322,9694020,9787412,30662680,55928858,33781792,6467231361,6467231297,6460810769,62082498261,171473848021,54305653205,149804321237,29596619197,2848137645,30469038431]))))
    (.split 2
     (.narrow [⟨2,4,false,39362560⟩]
      (.leaf [12352,10368,96324,82052,6406,88388,14918,90500,12740,8708,94788,14978,43714,111428,112660,636954,327712,3384821249,2825750229,2430470613,291818989,139027901,96674221,471376223]))
     (.split 3
      (.split 4
       (.leaf [12352,12416,69700,61636,31046,41220,53572,8774,100740,100932,21186,101188,139284,796698,4995433985,4235036373,1021184469,471372221,351132085,2102956461,1233741099,1084059995,1016951127])
       (.leaf [1734720,9558020,9558148,9558276,9558404,4893188,4778564,809602,3199682,113412,9558852,9691156,23431192,55373850,36847648,24251080321,24251080257,24244659733,35373170389,160669320917,108663833045,144234285525,2149093821,1559091637,1559095639,2149097823]))
      (.split 4
       (.leaf [10304,10368,3264,81924,18500,98436,10502,18822,98564,4614,102788,49668,51780,60098,105284,104468,600090,362528,2445297153,629681669,2490205909,2766014933,161309149,92887383])
       (.leaf [18496,98308,98564,98692,98820,2690,51906,99140,98324,294936,563226,378912,472956629,1688422101,615756245,2164820437])))))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok52 : Closed box52.1 box52.2 := closed (t := data52) (by decide +kernel)

private def box53 : ℕ × ℕ := (15290928978655972629825564856809137429977137657316932954706644694602246030860153159680,15526174039933476527635064053342037240830352505345243501578666146968761210729847963648)
private def data53 : Tree :=
  .split 0
   (.narrow [⟨2,2,false,3809280⟩,⟨2,4,false,39362560⟩,⟨18,6,true,31744000⟩]
    (.leaf [102930496,111900800,20585600,268847108,531376196,330102916,470120644,140738886,800581956,800582020,140378886,940962372,470178498,940962628,979245076,3490949144,5595688986,2612971552,24144836921045,22911920245205,1309655259573,3290357916085,11838247341,868745398623,4180961927519]))
   (.split 1
    (.split 2
     (.narrow [⟨2,4,false,39362560⟩,⟨18,6,true,31744000⟩]
      (.leaf [1243200,1022080,7483396,2957380,1517764,10441028,10441092,11272772,5477058,11291460,11503636,65730586,35543072,334969718273,282871039701,271335688661,4766339517,22490063285,1017178463,3846359391,25178415455]))
     (.split 3
      (.split 4
       (.leaf [1134656,1163392,7323652,7323844,2707782,9109828,9109892,924422,11328068,4125378,60164,9974596,11931668,68175898,26040352,380402419201,321190201045,201206925781,72694487477,58541511085,12092496223,80406737247])
       (.narrow [⟨18,6,true,26664960⟩]
        (.leaf [1658944,140416,9230340,5449860,3778756,9230596,9986436,9986564,2628290,427334,2814724,7189316,10000404,23216152,53176346,38262816,58006838849,22753590945,57996752529,113961551573,49942174165,225972881877,20439847637,3623890653,22750513751,2491625823])))
      (.split 4
       (.leaf [12352,8320,108548,112900,113028,113156,37570,58116,58180,112660,645146,401440,1774208513,695868993,615007889,286601617,633357829,1953334997,2967341525])
       (.narrow [⟨18,6,true,26664960⟩]
        (.leaf [1714240,9523204,9523332,9523460,9523588,9523716,4762244,9524036,9523220,25780248,54417434,36714528,213618542225,99943264657,13853804037,55844948437,100210870741])))))
    (.split 2
     (.narrow [⟨2,4,false,39362560⟩,⟨18,6,true,31744000⟩]
      (.leaf [1175616,1042560,72832,10614788,9965700,649412,3901700,6713668,10615172,10615364,5886658,70982,1657604,8958788,10614804,60657690,36136992,279537796609,7004102209,6990349973,234821093077,305896753621]))
     (.split 3
      (.split 4
       (.leaf [8256,10368,102404,102532,18694,31110,102660,102788,27140,76356,56002,3398,103172,102420,585754,364576,1774208513,158998081,1032334853,145245845,2221770453,2967341525])
       (.narrow [⟨18,6,true,26664960⟩]
        (.leaf [1712192,210048,9512964,9513092,9513220,9513348,9513476,4758148,9513732,9512980,25753624,54362138,36677664,13853804033,213417215637,99809046933,55777839573,100143761877])))
      (.leaf [12352,8320,112644,112900,113028,113156,55940,113412,112660,639002,397344,2982168129,2490379925,1625952661,1625952725]))))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok53 : Closed box53.1 box53.2 := closed (t := data53) (by decide +kernel)

private def box54 : ℕ × ℕ := (15290928978655972629713979079041773733709745831676618975532160504092505333057594490880,15526174039933476527635064053368017829296594527397099853523323732347297647410616844288)
private def data54 : Tree :=
  .split 6
   (.split 0
    (.narrow [⟨2,2,false,3809280⟩,⟨2,4,false,39362560⟩]
     (.split 1
      (.split 3
       (.leaf [1007680,1290368,199872,6955076,6955204,3397958,8212804,8212868,2140934,10353156,4432514,10988356,12183572,69625882,22712352,396105893377,334477756117,186845628885,23222877677,91546804669,19832598957,95310178647,36844380511])
       (.leaf [1505344,899200,574656,6463492,4286532,10750148,10750276,10750340,10750468,3392130,10750788,863814,10749972,61429786,35102752,176861234689,86192561793,86178809425,32375850501,161403995861,302071548373]))
      (.leaf [1099840,1108096,285888,10618884,8534148,2085060,6351108,4266308,10619268,510726,971654,10619396,5151362,10619716,298566,10618900,60674074,34670624,234574857729,29686898305,31831637521,29673145941,212943603413,303749269973])))
    (.narrow [⟨19,5,true,26664960⟩]
     (.split 1
      (.split 2
       (.narrow [⟨2,4,false,39362560⟩]
        (.leaf [1259584,1063040,513216,8357892,1065028,9423044,9423172,5319044,4104644,10029572,5124738,11309892,11309076,64620570,32077856,356511663617,301057541845,200535837141,23115018717,33705840061,56782696791,5034778975]))
       (.split 3
        (.split 4
         (.leaf [10304,14464,5312,65540,71876,18758,80196,80260,11078,86532,4676,35458,90948,141332,806938,24608,5532304897,4637689557,688276973,478355949,1216553405,1580063145,538802523,2157801815])
         (.leaf [1970240,523456,9762820,9763012,9763140,9763204,9763332,2697858,2697988,7066436,525894,9762836,20506648,55785498,37638176,71428611713,71418525265,152146495189,95441983957,160675957205]))
        (.split 4
         (.leaf [14400,10368,7360,104452,59588,106820,106884,107012,49794,109380,110612,622618,370720,2780841473,360324737,346572369,2221770453,2900232661,81660333,90492397,83884509,92281425,211644759])
         (.leaf [22592,3264,63492,24644,57476,61700,31238,94596,90628,19076,5382,21252,70468,102420,268312,581658,344096,767575681,2829600337,1292405205,432222685,149805549,956299741]))))
      (.split 2
       (.narrow [⟨2,4,false,39362560⟩]
        (.leaf [12352,10368,3264,106500,100484,4292,41220,65860,106884,76292,31300,60034,107332,106516,606234,360480,2847950337,91889281,78136917,2355988181,3101559253]))
       (.split 3
        (.split 4
         (.leaf [14400,8320,7360,106500,106628,106820,106884,107012,39554,92932,15172,7750,106516,604186,376864,2243970561,695869057,682116693,1752008405,3034450389])
         (.leaf [1964096,197824,9007108,5662852,5662980,3344902,9007492,9007620,3576452,7152388,1856324,10295316,24385560,58824730,34730016,107269342849,291531933269,40619028821,68401269205,59823567325,74306288093,17679196637]))
        (.leaf [16448,4224,2624,5312,102468,102532,102724,102788,102916,103044,103172,102420,587802,366624,967908865,1774208513,2289053269,2968129877]))))))
   (.split 0
    (.narrow [⟨2,2,false,3809280⟩,⟨2,4,false,39362560⟩,⟨18,6,true,31744000⟩]
     (.leaf [1083456,1085568,6760452,2089028,3573892,5275844,4659460,4192580,8849796,8849924,4194948,619782,1344260,7508804,1482246,11982868,68470810,28897312,69956814337,15322857089,115583499841,115576157841,277040084561,261746605701,117812619733,98140246493,39263492567]))
    (.narrow [⟨19,5,true,26664960⟩]
     (.leaf [1361984,848000,177344,11552772,8919364,9982340,9202180,5300868,906502,11756292,1283590,2504326,11892756,66580506,30220320,95920602753,326163773009,312212471429,7940881989,7926197925,130676298197,7918857885,79016702429,6404907485,32489686371,48392362323,4227870047])))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok54 : Closed box54.1 box54.2 := closed (t := data54) (by decide +kernel)

private def box55 : ℕ × ℕ := (15290928978655972629713979079015793145249552886759864055114644482295424764435322798080,15526174039933476527523478275548692956102767734788174601986665934661939944305008713728)
private def data55 : Tree :=
  .split 1
   (.split 2
    (.leaf [1507392,221312,545920,9607236,7293124,7293252,2314822,7688580,9437700,1917958,445058,2867906,9608004,77966,9607188,31303704,54894618,32671776,24838870741,214423520981,176714975701,71035047341,7396526557,13707151707])
    (.narrow [⟨16,4,true,62218240⟩]
     (.leaf [18496,7296,100420,100548,100612,100740,100932,51906,101188,100372,104472,575514,389152,1571888641,2225293013,1693696469,1091078613])))
   (.split 2
    (.split 3
     (.split 4
      (.leaf [14400,8320,5248,104516,92356,80196,12870,92548,13062,94724,8772,45762,3398,105284,118804,675866,233504,3720365569,3161294549,2162035157,337471925,756898221,160000299,74478043,1093101915,141586783])
      (.narrow [⟨18,6,true,8888320⟩]
       (.leaf [18496,3200,108612,59588,35140,115076,31622,11206,115204,17026,21958,109380,141332,188440,573466,2645630465,424689169,280630933,3500361429,1291043285,342343389,1285556769,2300402093,1343406371,143821099,940741211,2097318235])))
     (.split 4
      (.leaf [12352,8320,3200,106564,43140,57540,100612,6662,2694,98692,107012,25218,37570,107332,106516,604186,376864,2915059201,2423097045,2900232661,213103069])
      (.narrow [⟨18,6,true,8888320⟩]
       (.leaf [26688,69700,65730,135556,8966,230278,68100,117378,3334,70468,32910,135188,299034,133152,296820225,1774208513,5521286673,681789141,2419113693,1349355229,2157797869,2694842913,1783980509,1074970915,2013277715,106347627]))))
    (.narrow [⟨16,4,true,62218240⟩]
     (.leaf [18496,3200,43012,49220,86148,86276,6662,92548,15110,27526,94724,33410,17090,92996,94228,221208,544794,352288,894451217,340541141,1889748693,952703445,1359514069,171549085,164049373])))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok55 : Closed box55.1 box55.2 := closed (t := data55) (by decide +kernel)

private def box56 : ℕ × ℕ := (15290928978655972629713979079015793145249552886759864055114644482295424764435331686400,15526174039933476527523478275548692956102767734788174601986665934661939944305017602048)
private def data56 : Tree :=
  .split 1
   (.split 2
    (.split 3
     (.split 4
      (.leaf [1603648,184448,236672,10500164,3918020,6125892,10512772,11584004,156290,4604676,5899076,13840404,26687512,65032218,243163799041,325756819157,124235844053,43826898365,76437203629,3632472557,83894817,201214955949,2048422489,139587666211,74492052051,204896731483])
      (.narrow [⟨18,6,true,8888320⟩]
       (.leaf [18496,3200,120900,39108,37188,133508,6918,21382,15302,133636,37506,24006,123716,143380,34840,653338,3249610241,357580305,3839438549,2097711581,947923489,1297650093,102265433,3057051937,672301651,1286768987])))
     (.split 4
      (.leaf [20544,30724,84036,49412,12934,2758,115076,7046,125444,47746,15042,115524,124948,135192,663578,145440,2377195009,3164817109,419989973,2361989597,285221409,365109677,170060253,2489034019,201338387])
      (.narrow [⟨18,6,true,8888320⟩]
       (.leaf [24640,84036,75970,16642,153988,242566,94724,113282,84804,153620,210970,2579514881,4447544849,1015224021,215559893,3768796893,218663389,3833604641,1961744877,2315147793,2855725345,305588521,1717383645,1207971347]))))
    (.narrow [⟨16,4,true,62218240⟩]
     (.leaf [1628224,7897092,1370180,8591492,8591620,9267588,1784710,9921028,1614466,1403586,9849668,10022932,24305688,57272346,34043936,58473856529,3431143125,253215977173,70413173205,93905412565,21409337789,6407375325,38739800355,19133395295])))
   (.split 2
    (.split 3
     (.split 4
      (.leaf [2086976,12128260,4427972,4428036,2247366,11166084,963334,7977476,4151876,4803202,1770178,1913604,10216260,112782,12128276,3328024,68769818,17070112,285643709953,289048577749,67730180565,256033495517,105160818979,147178734883])
      (.narrow [⟨18,6,true,8888320⟩]
       (.leaf [24640,3200,96324,10436,28932,41670,125316,13062,62342,102916,78466,3334,97092,126996,718874,112672,2175868417,2035301905,2832805589,883115741,1356759517,746791405,2520181025,912077277,84052315])))
     (.split 4
      (.leaf [22592,110596,12356,24772,30980,23174,113028,8966,4998,121348,43650,31426,23300,99140,126996,73752,690202,96288,2981174785,3231925973,882788829,2094926301,216914413,218112545,229540317,3160122659,134229523])
      (.narrow [⟨18,6,true,8888320⟩]
       (.leaf [18496,100420,71874,166276,152454,96772,72322,101188,165908,323610,1370562049,2243970561,3977782801,1879060005,640840397,204521181,2091075293,1695058397,1216358945,1760418285,503208465,3728140577,1140862483,1879060051,1543515615]))))
    (.narrow [⟨16,4,true,62218240⟩]
     (.leaf [1730624,9539588,8839300,678278,8839428,700934,244358,9539972,1084166,2741126,8256004,1286724,2361986,1718978,9540420,9539604,17121304,54515738,40169504,67600662033,22231393813,15305817813,196643204821,51821222357,159672099285,22965783005])))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok56 : Closed box56.1 box56.2 := closed (t := data56) (by decide +kernel)

private def box57 : ℕ × ℕ := (15290928978655972629713979079041773733715794908811720407059302067673961201116091678720,15526174039933476527523478275574673544569009756840030953931323520040476380985786482688)
private def data57 : Tree :=
  .split 0
   (.split 1
    (.split 2
     (.split 3
      (.split 4
       (.leaf [12352,8320,98372,98500,28998,90372,6468,98692,29446,98820,76418,30022,99140,30278,98324,559130,348192,2243970561,1886226133,3839756757])
       (.narrow [⟨18,6,true,8888320⟩]
        (.leaf [16448,127044,2374,141700,23302,76678,141828,82562,15622,62854,127812,3654,141332,473114,57376,2310086145,499140097,558906897,1155544657,2158184149,4175301085,343800541,1822427681,151239389,562289365,4161978659,872427091])))
      (.leaf [24640,2176,88132,30916,53508,18950,39494,110980,2822,35718,88580,27268,9478,88900,6286,116756,667674,311328,3049276929,3567797841,219492689,1159210517,751095277,551422429,211640813,1501567453]))
     (.narrow [⟨16,4,true,62218240⟩]
      (.leaf [1724480,46272,4038660,5695556,9734276,9734404,9734532,1460998,2782086,9734660,3412610,9734980,370246,9734164,14727192,55625754,37531680,50087992961,57735659025,50077906513,33442250261,17114162901,151341188821,47791884757,214564374997])))
    (.leaf [1697856,170112,9207876,3580036,4604100,8184068,9208196,9208324,7332484,3519236,5792580,1024142,9562132,29593624,54638618,32739360,184694621781,219665477973,33554443997,17744169437,21826224605,5595208029]))
   (.narrow [⟨19,5,true,26664960⟩]
    (.split 1
     (.split 2
      (.split 3
       (.split 4
        (.leaf [24640,7360,59396,55364,28868,28932,117124,7046,123396,68226,9478,42374,117572,131092,69656,622618,106528,2511412737,1028668993,3567470293,2226368989,215878109,478355901,687874593,439212509,1746059555,1149848867,423630403])
        (.narrow [⟨18,6,true,8888320⟩]
         (.leaf [28736,7360,90180,16708,149892,82822,133636,34054,116102,80644,149524,528410,2310086145,1095777857,4309661265,630562309,2164820445,1887447585,545464813,480332509,490941149,566436269,1442845265,1243802077,439212457,3392596257])))
       (.leaf [24640,5312,94276,84228,31238,113028,94724,64132,19718,49924,45892,2190,114708,655386,362528,1706106369,968902273,78136913,957690193,496344581,2829600341,1024799061,157601261,210297309,619567597,829710813]))
      (.narrow [⟨16,4,true,62218240⟩]
       (.leaf [18496,3264,38916,61508,63620,63748,104836,15238,104964,49796,15750,103172,131092,98328,751642,10272,2981174785,4645205585,414429653,1172191709,1110301149,1043786025,2366796067,67120599])))
     (.leaf [1812544,5312,8781892,7755908,7756036,387718,8782212,8759812,7166596,23814,9036548,9699348,32069656,55423002,31393824,232274806357,168461414741,12683587293,30432987613,6392532413,37404041685,14251483485,20946963747])))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok57 : Closed box57.1 box57.2 := closed (t := data57) (by decide +kernel)

private def box58 : ℕ × ℕ := (15290928978655972629713979079015793145243503809623354213064953267848300467411163709440,15526174039933476527523478275548692956096718657651664759936974720214815647280858513408)
private def data58 : Tree :=
  .split 0
   (.split 1
    (.split 2
     (.leaf [16448,51268,37060,65862,65860,82372,15174,96836,7238,66244,111428,139284,383000,413722,1706106369,974684809,831888901,151973461,2091075285,352881109,1356569253,2895995309,488462773,2161875539,1686319451,1968742743])
     (.narrow [⟨16,4,true,44441600⟩]
      (.leaf [16448,4992,3072,57412,26820,61766,61764,88516,19270,107076,90820,103236,141332,518168,231450,565255681,1308877449,1033215493,84864661,286191189,681789141,889752021,2302984869,2560450989,354245033,631067061,100913737,3232023123,877226331,874346843,1771921751])))
    (.split 2
     (.leaf [1499200,632960,464900,8142916,8607940,651590,7356740,7356868,1903430,9259588,9493316,11571220,43327512,66121754,333474645717,110679853525,97116840365,62362835381,144020433195,138125633883,45455286615])
     (.narrow [⟨16,4,true,44441600⟩]
      (.leaf [1585216,436352,7872580,7872708,1284422,7872836,7872964,1284934,9155140,9155396,10672148,37834776,60981274,19552288,291196061397,141684148693,91748131245,42104345013,91748135259,42104349015]))))
   (.narrow [⟨14,2,true,26664960⟩]
    (.split 1
     (.split 3
      (.leaf [18496,4992,5120,69700,28868,37190,28996,70084,37702,107076,80580,107332,141332,501784,315418,1437670913,1289301717,691200469,2430311077,632156813,2290295213,1230541237,632152665,2430310995,2290299227,1230545239])
      (.split 4
       (.leaf [16448,2944,38980,4292,98630,88388,90564,21318,111172,72388,17156,82756,11846,137236,452632,303130,431037953,1611824809,1435868677,151809621,1218660053,956860885,565240485,772006541,270045629,2968377773,425234869,2751877715,1277000027,1897752919])
       (.split 5
        (.leaf [22592,81988,80068,26950,104772,6532,102852,9030,15302,107076,127812,137236,12312,741402,3719372289,425641489,169378441,84700821,153601621,3839438549,758309333,148609701,1887642029,282827347,1981862955,1015230811,1498980695])
        (.leaf [1749056,5687300,5687492,2617670,4184324,2617668,6799748,1504006,7784964,1569348,8112964,194118,11632660,47046680,66471962,3901472,367902987989,13301788373,2350420413,192483809709,81291415989,156036706651,79479480663]))))
     (.split 3
      (.split 4
       (.leaf [14400,75780,57540,41286,43332,61892,56134,109124,62148,43780,58180,11846,137236,403480,385050,1706106369,470369961,423839253,218918549,84700757,1688422101,755534293,1826331301,2021859757,1566085557,572027465,1826331219,2493346139,824011095])
       (.split 5
        (.leaf [18496,3072,106500,104644,102852,2886,102980,43716,107332,143380,245784,577562,3048283649,151809685,3101241045,221438421,1342591653,1209569709,2170065317,907571801,498131539,135431755,3505252699])
        (.leaf [1849408,6707204,915588,5791940,1945862,5167428,5167556,3486534,2955780,5753412,148164,1430276,7222084,11751444,45996056,67149850,2959392,13981632065,13976235669,371124213461,146238808493,116053807541,6913745371,189799459163,53843894615,19063728479])))
      (.split 4
       (.leaf [1503296,301184,8290308,7223492,1036550,8259908,1067590,9326980,9327172,9327428,10428436,35653656,59590682,23592992,271734183637,169467218389,3628686829,4232668605,97189222829,4702430507,66448093531,33975789911])
       (.split 5
        (.leaf [1837120,7587844,7587972,1544454,6992132,6992260,2140998,9132612,1612418,3552004,5636932,12177428,25083928,69582874,10117152,194040110593,363339585237,26253799125,21158072789,150399558061,70144350645,169935235419,41079222743,52434608471])
        (.split 6
         (.leaf [1818688,39808,7665668,7665796,1202438,7665924,7666052,1202950,10641924,744066,8868676,12181524,21936152,69609498,13269024,212830592513,161071666901,224828927701,32095414741,5578629621,147990632877,97531761077,147983642971,39408494935])
         (.leaf [1632320,10256388,10256516,526726,10256644,10256772,527238,10256900,864964,10257156,10256404,8857624,58609690,43186208,68474029697,68474029633,85716379285,85716379221,70545649365,16993124821,220204294613])))))))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok58 : Closed box58.1 box58.2 := closed (t := data58) (by decide +kernel)

private def box59 : ℕ × ℕ := (15290928978655972629825564856809137429977137657315524544184095043736577601894491258880,15526174039933476527635064053342037240830352505343835091056116496103054606720460791808)
private def data59 : Tree :=
  .split 2
   (.split 3
    (.split 4
     (.leaf [16448,5248,102468,90308,51652,45894,100932,68292,3398,6916,90948,145428,440344,339994,2377195009,495184521,490948181,1349355221,551422421,2349224613,419678861,1411213741,1964857781,2779832915,496853323,426039643,2501732699,471693783])
     (.narrow [⟨18,6,true,26664960⟩]
      (.leaf [14400,7168,88132,80068,16710,49604,74566,80388,12868,66244,15686,105284,137236,530456,282650,363929089,1033215505,1151551189,889752021,2751877797,289618573,1612540333,1360878005,704893529,242207305,1370546771,806520395,568039771,2364402011,969093463])))
    (.split 4
     (.leaf [942144,1468544,5228612,5228740,5294406,6000964,6001028,4522822,9091652,2089666,1432902,8262404,2261828,14170132,80975898,523210081793,441851938517,64908822997,196639285677,101285976501,171347634523,79089729879,26041448919,94432489823])
     (.narrow [⟨18,6,true,26664960⟩]
      (.leaf [1916992,56448,231428,5908548,6140100,2324806,5763396,5763460,2704198,2632196,5057092,1659588,779590,8581892,11902996,43431960,68022298,88737302145,88735510101,277235308245,24169891541,188854657453,63101032885,46269176155,155037067611,114315964759]))))
   (.narrow [⟨16,4,true,44441600⟩]
    (.split 3
     (.split 5
      (.leaf [22592,11136,7168,13440,106564,104644,8646,43332,14788,105028,105156,74564,135188,710680,112666,352569993,694077013,2248401557,1812251301,1241827749,2233293237,1508164179,1637704011,2282915403,1835325787])
      (.split 6
       (.leaf [18496,4992,7168,81988,59588,35142,10564,55748,62278,92740,94916,19782,109380,135188,548888,225306,565255681,629402249,418442901,623363669,144918229,1225296341,2829370021,1813866925,1302155701,436458057,2839855699,2694672731,907903319])
       (.split 0
        (.leaf [1640512,336000,224256,6008836,6009028,2840902,5491012,4866500,3134278,8415748,3799748,531782,8524548,11986964,39022616,68501530,124435623553,12169692737,12158899861,124439217749,256230581973,108688361893,167126510005,78678679883,21833767259,96521251163,94566707551])
        (.narrow [⟨14,2,true,31109120⟩]
         (.leaf [14400,2944,77828,69828,35142,39236,14788,101190,27140,57924,49860,30022,111364,135188,446488,368666,95493633,1435868689,222304905,220710485,1418225365,1425230293,977521301,1415629477,1276996013,1432185269,2316665411,2568841563,509438295,614297951])))))
     (.split 5
      (.split 6
       (.leaf [22592,69700,69828,37190,47428,47556,74566,35782,70212,68292,38214,103236,114708,233496,659482,1100324417,752184977,423839313,1287263893,555651477,757581397,1553897173,1545431469,756898229,2224910683,1176338775])
       (.split 0
        (.leaf [1611840,288896,269440,5978116,5978308,2310470,6101316,5652868,2030406,7293444,668228,2183876,1905990,8289028,11943956,40697880,68247578,120352775745,120334784149,11012652757,260055787221,76140562853,184699713973,129018724683,18880977243,48135760219,124499843423])
        (.narrow [⟨14,2,true,31109120⟩]
         (.leaf [22592,4992,7296,86020,86212,16710,94532,94596,6918,2886,94788,17090,21830,103172,104468,120856,591898,346144,833691137,1100324417,1086203541,141016789,1284007637,2497610197,270363053,308111703,345862495]))))
      (.split 6
       (.leaf [194658368,518545412,75087940,593633476,267649350,1368324,555573572,232034692,324907460,304341830,883319300,491018948,104316230,344105732,517178180,1208965140,3510355992,6908366874,16089708676673,16089697883797,23525626955477,18249863225773,10694764089781,19452185637211,6857017885015,1913342753119])
       (.split 0
        (.leaf [1658944,305280,238720,7772164,7772292,7424260,467268,7891332,1307398,10594820,3134148,511238,9198340,11231252,14293016,64176154,29962272,237926624833,133561333393,104368977557,92820498133,98129103317,3966224813,74363535837,88609139125,12417550711,34302947679])
        (.narrow [⟨14,2,true,31109120⟩]
         (.leaf [1876032,115584,201856,9592836,9517188,9945412,9945476,2857734,10039812,2509508,2682182,11582212,11671572,50102298,38307872,164377992705,75856004673,34184113729,186107573905,76123487825,95174361761,6118683093,261874731477,5058944429,32288227805,12089909677,19064436307,76136415811,43928873303,21283828063])))))))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok59 : Closed box59.1 box59.2 := closed (t := data59) (by decide +kernel)

private def box60 : ℕ × ℕ := (15290928978655972629825564856809137429977137657315524544184095043736615776938207641600,15526174039933476527635064053342037240830352505343835091056116496103092781764177174528)
private def data60 : Tree :=
  .split 2
   (.split 3
    (.split 4
     (.leaf [954432,1441920,101504,6100996,6101188,4194630,5574980,5173700,4721478,9308740,2044610,988486,10296068,14252052,81438746,531330254337,448697042645,52829227477,97108453805,207921961397,85599289675,114380595547,105776470367,64233501023])
     (.narrow [⟨18,6,true,26664960⟩]
      (.split 5
       (.leaf [24640,7168,5248,112708,112836,98628,90500,41540,31428,89414,113476,120852,274456,561178,1368759873,158998097,907575941,1354372757,949917397,1963493845,366709157,1016947125,3720556875,738209371])
       (.leaf [1988672,11264,187520,7856132,7856324,471302,5175620,5175748,3152710,7864836,2605764,1705286,8327940,11921428,34666520,68126746,5302304,158198580801,158187787925,232475805397,124488870317,88199748021,238240091,72611802587,139609022811,79486464343,8732750175]))))
    (.split 4
     (.leaf [1005632,1218688,167040,7507972,7508164,3289350,7508292,7508356,3289862,10949188,4381378,6851332,3949380,11757588,67180570,26695712,365974013441,309110605525,219728972245,42309749173,70483007925,107787153759])
     (.narrow [⟨18,6,true,26664960⟩]
      (.split 5
       (.leaf [1873984,400512,7194628,7194820,6394180,6394244,799494,8311300,2499140,3097282,799492,6394692,11048980,33144856,63141914,20267040,138004209153,199051689685,156508571349,18939281877,37314455981,144697024949,71677072859,42497102175,38394868063])
       (.leaf [1896512,144512,9738244,9738372,9738500,9738628,1010438,1971078,10408452,3740292,1082630,9739012,10543124,3158040,60252186,37546016,33640924801,178468171329,64580763217,243082999445,33639900757,62959890901,123967408597,8133143005,18336563677,21896190389,9739383255])))))
   (.narrow [⟨16,4,true,44441600⟩]
    (.split 3
     (.split 5
      (.split 6
       (.leaf [18496,5120,69636,24644,94340,18694,8646,26948,35268,99142,70212,72388,52550,109380,122900,372760,436250,93691457,1165631057,1488590485,287819349,547264213,1225296341,1543815845,1174718885,1159551413,98878035,1477609035,3105712475,505250135])
       (.split 0
        (.leaf [1615936,303232,19456,312448,6227972,6228164,2052422,6361412,6031748,1432390,1135108,6328900,1612484,2358598,8280836,11958292,40955928,68327450,117668421185,117650429589,274215757525,49343154613,50360273317,144904157621,174115881291,30031534427,132083145055])
        (.narrow [⟨14,2,true,31109120⟩]
         (.leaf [20544,4992,7296,94212,94404,8454,96580,76228,9030,102980,21186,23878,103172,104468,221208,432154,383008,229711361,1033215553,158998097,172214917,1216898773,1289650645,1626556885,1036243605,99819941,215839157,944773643,278753631]))))
      (.split 6
       (.split 0
        (.leaf [16448,2176,67588,67780,20742,59716,51652,27462,12804,72260,39620,5446,92932,122900,339992,698394,565255681,1361561217,1357966933,2626184917,83053013,1179961765,1703160245,899506507,1360882011,102596951,740129119])
        (.narrow [⟨14,2,true,31109120⟩]
         (.leaf [18496,59396,59588,41222,53572,41412,49990,27140,70212,5446,101124,124948,346136,608282,71712,1706106369,160800273,290621093,2087173845,1015572181,954106325,373541525,1209887149,1432185269,372830793,303399491,1360882011,366834007,941455711])))
       (.split 0
        (.leaf [1439808,343040,228480,7813124,7813252,1233158,7667972,7668100,211718,9923076,3424964,9048836,10434580,28870680,31473690,29562912,15159904,15160032,291423809,109144714817,109469251205,186981239253,4055157173,24031502813,18730287581,69952874933,4791820635,40409854303])
        (.narrow [⟨14,2,true,31109120⟩]
         (.leaf [12352,92164,92292,35078,35206,92420,65924,86532,21060,21124,6852,9542,105220,110612,251928,415770,301088,23136,222304905,1155544709,1364213317,2767407573,977521301,234037685,291334581,1242923587,645181707,412971359])))))
     (.split 5
      (.split 6
       (.leaf [2052160,363520,6555652,6555780,3074310,6555908,6556036,3074822,9630276,2669250,2669316,6964036,11091988,27901976,63387674,17565728,138541080065,188515598037,128457066197,133963874773,65500178861,100749105589,65516955995,17618010455,83149814111])
       (.leaf [1859648,64512,457856,8579076,7657604,921796,7657732,921924,8579460,8579588,5745348,8579844,9703444,31066136,55453722,33075232,15327403585,254756275861,121350992277,38263828949,36916404701,23498416629,31081722327]))
      (.leaf [1910848,58368,9463812,9463940,2095366,4790662,9464068,9464196,2095878,4791174,9464324,1815172,1000132,1273094,9464580,9959444,56907802,36485152,53313816065,106460360257,263349876373,156985992789,100136798677,92560460245,10100824533,7985966581,13037820381,10414770647]))))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok60 : Closed box60.1 box60.2 := closed (t := data60) (by decide +kernel)

private def box61 : ℕ × ℕ := (15290928978655972629825564856809137429977137657315524544184095043736577601894500147200,15526174039933476527635064053342037240830352505343835091055952535538769372638650155008)
private def data61 : Tree :=
  .split 3
   (.split 4
    (.split 5
     (.leaf [22592,11136,11392,104452,104644,78148,74180,64068,33476,40262,99076,122900,491544,423962,428075657,282422933,425641557,1487095509,1225296341,1342591653,605589933,1559091637,1370546771,2845663563,269649483,426039643,220031323])
     (.leaf [1859648,76672,7018500,7018692,1984838,7903556,6922692,1098566,6734340,3420868,3364166,9003780,12152852,32129048,69439514,167325386305,167316385429,220597536469,25048943061,168250515885,52434604469,90758275403,139202488667,40535685591,65063977303]))
    (.narrow [⟨18,6,true,26664960⟩]
     (.split 5
      (.leaf [22592,4992,5120,5248,98372,98500,22852,25028,97094,86596,72388,21830,99140,122900,397336,483354,1232739921,1223749269,1490382549,288547285,1275482789,806916525,2028853685,95478355,1209173579,3236817243])
      (.split 0
       (.leaf [18496,73732,73924,24902,51524,43396,22980,33606,80388,33476,25926,97028,124948,268312,712730,833691137,1298056769,1290858133,2831034069,1683284397,490582453,431092133,232495451,2163075419,969093463])
       (.narrow [⟨14,2,true,22220800⟩]
        (.leaf [18496,88068,57540,31046,72004,55684,31172,19270,117252,8898,7494,119556,135188,172056,682010,2511412737,358532673,3300796117,1426663893,575533717,1484988845,555950517,1831420195,557850123,1089333595,1015230815]))))))
   (.split 4
    (.split 5
     (.leaf [1851456,136320,5834756,5834948,2015558,7205188,7205252,643846,7948868,264900,957766,5311236,2538308,11816980,42631192,67526682,4716576,89549807169,89533617813,238245058261,59469154005,196033585581,24308996533,151147866459,80800942551,66070610263])
     (.split 6
      (.leaf [1921088,458756,5083204,5542084,2797894,7065924,3948932,3117508,1276742,5386756,3451460,4524740,8569604,12013588,35784728,68644890,2289696,87730669185,63373755969,63362963093,87727074901,242609243861,212012489133,58138857909,6795186523,155434447195,101965455703])
      (.leaf [1943616,7710724,7710852,8995076,8995204,9603588,5970564,2350342,9130756,11718676,2404376,66963482,29726752,368990236225,120273778321,248720144021,53497541077,51085693405,22486279613,13027713525,2563103197,42092845485,38421758295,65702787543,8130490719])))
    (.narrow [⟨18,6,true,26664960⟩]
     (.split 5
      (.leaf [1781824,74880,5351428,5351620,3334470,3197188,3334468,6533508,2153222,7088708,1452738,1598790,8686340,11630612,47362072,66459674,1064992,215362737877,165773127381,205764370861,18269198773,64053025115,103027698011,156862984535])
      (.split 0
       (.leaf [1665088,7897092,7897284,499974,7688452,1235268,8925572,1032966,10125828,9849604,10733588,21301272,61329434,33249312,55719741057,50086200897,50081572497,55722393169,171676935893,46185480661,130478350805,5943738805,33701841325,33441034677,3377021405,13585559895,50474463583])
       (.narrow [⟨14,2,true,22220800⟩]
        (.leaf [1925184,265088,9291780,7082116,960774,5839108,1909060,9957764,1456902,11819524,801474,12069636,12388372,70793242,22800416,245848153601,30356194881,56866909761,87125665425,239926650581,69606474197,122693722581,61003567549,21893077421,135176732963,91075326303]))))))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok61 : Closed box61.1 box61.2 := closed (t := data61) (by decide +kernel)

private def box62 : ℕ × ℕ := (15290928978655972629825564856809137429977137657315524544184095043736615776938216529920,15526174039933476527635064053342037240830352505343835091055952535538807547682366537728)
private def data62 : Tree :=
  .split 3
   (.split 4
    (.split 5
     (.leaf [1984576,150656,7768068,7768260,1515782,8163652,7178692,1121094,6347332,2527940,4824390,9284356,12316692,26953752,70379546,43380710913,160215440961,160199251605,221268625109,58132251093,57983668653,150071007669,209549361483,16676870491,28481249627,91079629151])
     (.split 6
      (.leaf [1972288,7614468,7614660,1315078,6691140,6011332,2218822,887300,6652484,4498116,1518918,9229060,12388372,28831768,70789146,50292923905,95582406273,37335516737,37330120337,37330888325,132891340373,235764139733,156439355821,90552439221,62840987979,30699919707,156046813531,75658781015])
      (.leaf [2132032,7837700,7837828,1237254,7837956,1237380,6599108,9648644,5819012,2432262,9075460,11708436,2443288,66908186,30214176,375097142849,375086134917,30613418453,27648863733,78130565597,3830015421,55991374261,56106219991,281336159,40342745439])))
    (.narrow [⟨18,6,true,26664960⟩]
     (.split 5
      (.leaf [1984576,7168,359552,8097796,8097988,545030,5200196,5200260,3728198,7483972,252610,1445190,8643332,11741204,39659544,67088410,6553632,60892520017,60886099589,164762654421,159196458709,119388279213,74909079989,69122141659,145246167387,87002657111])
      (.split 0
       (.leaf [1691712,275584,8976388,8976516,598278,7856452,7856516,606982,9804292,1065602,9550596,10524692,23638040,60143642,33075232,12568741505,68272703041,68268074629,12571393605,191138506453,37662654933,134303556053,16815374773,47064134069,16731685341,36731134299,18799079775])
       (.narrow [⟨14,2,true,22220800⟩]
        (.leaf [14400,104452,88196,24838,18822,88324,98692,2822,119300,119556,120852,604186,268320,35424,2242977281,358532673,957884037,626015813,1354639061,81691093,2501747157,172880533,538481085,440789577,1026113827,165679683,502731019,151408991,411251039]))))))
   (.split 4
    (.split 5
     (.leaf [1679424,83072,10014724,10014852,1204486,1755526,8714500,1300804,10015108,129798,10015300,2847426,505158,10015492,10014740,10733592,57227290,38610976,40148692609,67001228865,57537998341,40153136661,26924887701,159998232277,68598438357,192888211925])
     (.leaf [1947712,9728004,9728132,1026310,3203462,9728260,9728388,1010566,9728516,4246148,9728772,10645524,60831770,37503008,36804042241,165176950401,22840002113,10226249281,46726129285,25120751173,91215640213,245032822357,38262426069,87795730901,30569028053,18734561757,9417822685,25034815959]))
    (.narrow [⟨18,6,true,26664960⟩]
     (.leaf [1699904,322688,8951812,8951940,338182,643462,8952068,8952196,338694,643974,8952324,7359108,8952580,9547796,23324696,54562842,37695520,21094219285,222883231381,163162630549,27058051541,16592669149,10880229877,10074927575,7264944599])))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok62 : Closed box62.1 box62.2 := closed (t := data62) (by decide +kernel)

private def box63 : ℕ × ℕ := (15290928978655972629713979079041773733709745831675210565009610853226836904091932590080,15526174039933476527523478275574673544562960679703521111881468345029028674836082597888)
private def data63 : Tree :=
  .split 3
   (.split 4
    (.leaf [16448,5312,51268,45382,90436,102852,6660,90692,68292,101188,3654,145428,440344,339994,2377195009,490948245,1349355221,551422421,2779832997,426038701,471689717,419674713,2501728685,495180361,496849321,2349224531,1411217755,1964861783])
    (.split 5
     (.leaf [14400,5120,63556,30916,43334,53572,76228,31558,104964,64196,101188,3654,137236,428056,413722,1773215233,303596169,88295061,284225109,1822639829,688425429,1557895845,565047949,2493342125,1033720245,100913737,2094766675,2088972635,1230545239])
     (.leaf [2146368,238592,6871108,7815364,3977542,6531396,6531460,5262150,11129348,6200004,5151556,6643270,12185620,16400408,69627930,69674790465,189668009537,259329836693,100472669909,95714576853,16451985853,126720235949,87335719337,134253212085,168787390811])))
   (.split 4
    (.leaf [954432,1441920,101568,5173316,5574852,4720966,6101316,6101380,4195142,10295812,2044546,9308996,988742,14252052,81438746,531330254337,448697042645,52829227477,105776469437,64233497021,114380591533,85599285673,97108457819,207921965399])
    (.split 5
     (.leaf [1540160,354432,58368,5107780,5107908,3146054,5536068,5536132,2716422,8313348,105156,8254276,11833364,49506328,67620890,18071668289,11027889729,29075730069,275087824597,83695453909,34525124013,38992116157,146920004013,77604934069,167378104667,103101800791])
     (.split 6
      (.leaf [2170944,199872,4526148,4980932,7627078,9730372,9730436,1757958,11487748,1602244,4619076,7990854,12523540,14389272,71567386,116596481537,152687359569,152697446021,204424300245,153492554197,24773484989,222492971437,96403812777,32851718581,66774933851,84572760407])
      (.leaf [2132032,1236996,6598724,7837828,7837956,7838084,1237766,9075204,5819012,9648900,2432518,11708436,2443288,66908186,30214176,226920771201,375086134865,148202073733,30613418453,56106220021,281335229,40342741437,78130561501,27648863703,55991378263,3830016351]))))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok63 : Closed box63.1 box63.2 := closed (t := data63) (by decide +kernel)

private def box64 : ℕ × ℕ := (15290928978655972629713979079041773733709745831675210565009774813791122138173752115200,15526174039933476527523478275574673544562960679703521111881632305593313908917902123008)
private def data64 : Tree :=
  .narrow [⟨16,4,true,44441600⟩]
   (.split 3
    (.split 5
     (.leaf [16448,7040,5120,53316,16580,72006,57668,84420,25414,107076,94916,99140,9798,137236,569368,196634,1174659721,831888901,155403925,351333973,279135957,1158187477,2504311461,2761777581,159636041,773681589,3299131987,1746762075,1503486295])
     (.split 6
      (.leaf [26688,4992,9216,11456,69700,82116,18758,98628,98756,39878,78404,94916,84804,9798,122900,421912,360474,1880260265,561651333,1298056853,1824134741,211719893,98878117,1298453933,2040353193,1946468947,1040501075,1763535191])
      (.split 0
       (.leaf [1603648,282752,256896,753668,4159556,4806852,4491590,5056836,4700548,4244294,8692228,4217540,8270596,841286,12216340,43454488,61130778,91887824449,33658552993,125512959637,33633736277,225092069077,6984728245,9142846133,34366540277,70068455869,169197566381,49741660739,160996096347,109951410519,47381271991])
       (.narrow [⟨14,2,true,31109120⟩,⟨19,5,true,31109120⟩]
        (.leaf [14400,4992,57348,41156,78150,63812,22980,68422,113156,74372,74500,62982,28358,133140,473112,235546,362126865,908720801,1629996693,1693665749,607624885,1220293301,359869093,490485165,2027778477,1293718089,1444770229,2422917699,1880979803,559774039])))))
    (.split 5
     (.split 6
      (.leaf [18496,4992,34884,26820,98630,94468,70020,25028,19206,9158,109124,72388,70468,52806,122900,372760,436250,93691521,1477607081,1165631109,287819413,1488590421,547264213,1225296341,98878117,3105708461,505246133,1543815763,1174718803,1159555415])
      (.split 0
       (.leaf [16448,2176,53316,63684,22854,67908,67972,21254,90628,43716,13060,74564,3654,122900,342040,696346,498146817,157206145,1294452289,1290858133,146413141,2626184917,640245165,1291188653,830745001,236083637,1277000027,1570595159])
       (.narrow [⟨14,2,true,31109120⟩]
        (.leaf [18496,2944,41028,41156,49478,59652,59780,31494,90628,6850,90884,118804,411672,673818,30752,967908865,153601601,153745045,3563568853,551453141,807233981,1696422317,232612277,1075673435,1633515863]))))
     (.split 6
      (.split 0
       (.leaf [16448,2176,3264,61444,63684,14662,65860,65924,17158,82436,23236,27396,54084,20038,118804,405528,682010,1234542209,1216550485,2693293781,498390445,1014289853,428091821,1309825449,973392211,1696426327])
       (.narrow [⟨14,2,true,31109120⟩,⟨19,5,true,31109120⟩]
        (.leaf [1624128,514944,44224,9050180,2865348,1689926,8155460,8155524,4655878,12077572,5733060,6347588,6465094,13604884,45983768,27535386,106865696257,52028753557,25577416405,220669223381,287933332133,11750167029,102749786557,38740464201,267258782121,25805287861,274646757969,26596087363,97273454931,110744142167])))
      (.split 0
       (.leaf [1484864,230272,253120,8171524,5791940,88390,8171780,8171908,1280774,9454084,3287748,6839044,3429188,10737684,29659160,32888858,31506464,8010080,15331808,107265666689,111616734801,202751822293,36611343013,45739133581,39802358205,41413083613,65256907095,2217003447,3456420183])
       (.narrow [⟨14,2,true,31109120⟩,⟨19,5,true,31109120⟩]
        (.leaf [14400,7040,69636,65862,102660,51588,23302,121348,70276,70404,60934,135188,503832,260122,8224,95493633,227028609,152577601,335556265,563453445,418442901,88397461,280908245,1962101205,2653551269,1079857597,354193993,1096640941,1713205685,3191403089,2224337227]))))))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok64 : Closed box64.1 box64.2 := closed (t := data64) (by decide +kernel)

private def box65 : ℕ × ℕ := (15290928978655972629713979079041773733709745831675210565009610853226875079135648972800,15526174039933476527523478275574673544562960679703521111881632305593352083961618505728)
private def data65 : Tree :=
  .split 2
   (.split 3
    (.split 4
     (.leaf [942144,1468544,6000644,6000836,4522310,5228868,5228996,5294918,8262148,2261572,2089602,9091908,1433158,14170132,80975898,523210081793,441851938517,64908822997,26041448949,94432485821,171347630509,79089725877,196639289691,101285980503])
     (.split 5
      (.leaf [1554496,397440,33792,6950916,6951108,1476934,5009732,285060,4725188,3420998,8571396,2286276,8430404,11960340,42979352,68349978,56390829633,21362654785,77729656469,110738216661,202008381141,3975397845,956714413,163219071405,117132054965,227783076187,48408076631])
      (.split 6
       (.leaf [1902656,117952,7213060,7213252,1012038,5998916,5998980,2227014,8225284,1999556,7838532,2307654,11923476,35366936,68139034,4964384,146592341633,146574349909,240327542485,11020435925,73821678069,154369087917,72982819253,194154541403,20483795287])
       (.leaf [1943616,8994820,8994948,7710980,7711108,9130500,5970564,9603844,2350598,11718676,2404376,66963482,29726752,368990236289,368979228229,53497541077,65702787573,2563107293,8130486717,51085689309,38421754293,42092849499,13027717591,22486280543]))))
    (.split 4
     (.leaf [1005632,1218688,167104,7507972,7508164,3289350,7508292,7508356,3289862,6851076,3949124,4381314,10949444,11757588,67180570,26695712,365974013441,309110605525,219728972245,107787149757,70483011927,42309749079])
     (.split 5
      (.leaf [1857600,9857028,479364,9377988,9857284,9857412,58118,95110,10367492,1655426,10025796,54854,10375188,12775448,59281434,38006816,90084875905,82563286593,3112709649,82565938709,7597995605,164293199573,65578539477,157454731733,4565330365,6932715997,12173791669,5504541023])
      (.leaf [18496,3264,73732,14404,69764,20676,88324,88452,6918,11142,88580,70276,88836,96276,264216,546842,342048,361246353,2359838293,1695887701,211700181,203254261,212511197,235817429]))))
   (.narrow [⟨16,4,true,44441600⟩]
    (.split 3
     (.split 5
      (.split 6
       (.leaf [22592,47172,47300,74054,35270,69956,70084,37702,102980,68292,70468,38470,114708,233496,659482,1100324481,423839365,752184901,757581461,1287263829,555651413,1553897173,2224906669,1176334773,1545435483,756902231])
       (.leaf [194658368,232034308,324907076,1368196,555573444,304341318,593633604,518545796,75088324,267649862,344105476,517177924,491018948,883319556,104316486,1208965140,3510355992,6908366874,16089708676737,16089697883733,23525626955477,1913342749117,19452185633197,6857017881013,18249863229787,10694764093783]))
      (.split 6
       (.split 0
        (.leaf [1644608,284800,103616,4634628,4634820,3934534,4344132,4344196,4225862,8571396,690948,7537476,1015366,11950100,45467672,68290586,40897682945,51364863617,51346871893,240457858773,99866928853,48862054901,97381763517,142354020781,151869290843,117727652183,43623175607])
        (.narrow [⟨14,2,true,31109120⟩,⟨19,5,true,31109120⟩]
         (.leaf [18496,59460,59588,84294,72004,12740,74566,129540,58052,64324,83526,133140,327704,372762,1370562049,93691409,1093125781,277374677,2229871061,2151128757,91433637,2363322797,1964806729,1780314549,1349175875,805317979,1142782299,81625431])))
       (.split 0
        (.leaf [1617984,354432,7895044,7895172,1947910,557382,7674116,7674244,10400260,2837188,7936772,1262404,3225158,11294740,9840664,64536602,29587488,10894624385,244234858113,255095486021,58729195221,148259424725,38325963197,70135677405,7258075483,42708328791,50938038711])
        (.narrow [⟨14,2,true,31109120⟩,⟨19,5,true,31109120⟩]
         (.leaf [14400,2944,81924,82052,55558,137540,115204,82564,82692,56838,141332,301080,344090,1504779777,163595777,429235729,424689285,960812693,280908245,1425230293,2687999669,557594029,140333501,1289580973,2434568777,1847423413,1617611331,2694099275])))))
     (.split 5
      (.split 6
       (.leaf [2052160,363392,6555652,6555780,3074310,6555908,6556036,3074822,2669060,6963780,2669186,9630532,11091988,27901976,63387674,17565728,138541080065,188515598037,128457066197,133963874773,83149810109,65516951981,17618006453,65500182875,100749109591])
       (.leaf [1871936,95104,9476100,9476228,1325318,3836294,9476356,9476484,1325830,3836806,9476612,772740,2859716,9476868,9957396,5767192,56897562,36534304,2307403393,15051769409,127998639681,268722251413,127991297621,105574019541,62160144853,10146335221,12635171293,16950583765]))
      (.leaf [1849408,39808,326848,8550404,8550532,65798,125318,8550660,8550788,66310,125830,8550916,1600132,5059268,8551172,9596948,31547416,54839322,32962592,4115676693,248246715989,152959267157,34294495709,33094984181,23925246421,5043483095]))))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok65 : Closed box65.1 box65.2 := closed (t := data65) (by decide +kernel)

private def box66 : ℕ × ℕ := (15290928978655972629713979079041773733709745831675210565009610853226836904091941478400,15526174039933476527523478275574673544562960679703521111881632305593352083961627394048)
private def data66 : Tree :=
  .narrow [⟨14,2,true,26664960⟩,⟨19,5,true,26664960⟩]
   (.split 1
    (.split 3
     (.split 4
      (.leaf [14400,7040,49220,74054,80196,88516,17222,105028,66244,80644,13124,15942,137236,530456,282650,363929089,242211465,806518441,1033215493,1151551189,889752021,1370546853,704897677,568038829,2364397997,289614425,969089461,2751877715,1612544347,1360882007])
      (.split 6
       (.leaf [22592,4992,5120,5312,24644,22724,96582,98628,98756,98884,72388,86852,22086,122900,397336,483354,1209171625,1232739973,1223749205,1490382549,288547285,95478437,3236813229,1275482707,806920539,2028857687])
       (.split 0
        (.leaf [18496,22532,30788,53444,43334,72004,72068,27462,98820,39620,84740,20038,124948,268312,702490,900800001,1029621377,153601601,105771657,220710549,1089531477,2831034069,2362001837,900854197,92285443,88085059,1753428315,1029218647])
        (.narrow [⟨14,2,true,22220800⟩,⟨19,5,true,22220800⟩]
         (.leaf [14400,4992,84036,63684,28998,4550,51524,20932,92998,119300,72388,26054,84740,30214,5830,135188,378904,321562,693124673,1502977553,220710549,289724053,1086203605,1025352149,1007119029,1627882149,1689817517,2237174197,1574011465,1486885443,2760061275])))))
     (.split 4
      (.split 6
       (.leaf [24640,7040,5312,90180,98500,112964,113092,113220,31428,41732,89670,120852,274456,561178,1368759937,158998149,1354372693,949917397,1963493845,738209453,3720552873,907571793,366709075,1016951127])
       (.leaf [1988672,11136,187584,5175364,5175492,3152198,7856452,7856516,471814,8327684,2605764,7865092,1705542,11921428,34666520,68126746,5302304,158198580865,158187787861,232475805397,238239149,72611802605,8732746173,139609018797,79486460341,124488874331,88199752023]))
      (.split 6
       (.leaf [1984576,7040,359616,5199876,5200068,3727686,8098116,8098180,545542,8643076,252546,7484228,1445446,11741204,39659544,67088410,6553632,60886099537,60892520069,164762654421,159196458709,69122141677,145246163373,87002653109,119388283227,74909083991])
       (.split 0
        (.leaf [1599552,156864,8534020,4640964,1325382,7870724,8692100,1645318,10336772,963202,6107908,3894084,364102,11124756,34773016,46022682,23824416,9449952,30289086081,35787384401,135438149333,207854870997,35401734821,70838514317,53893980605,5188202925,52769145309,94250811683,48072532311])
        (.narrow [⟨14,2,true,22220800⟩,⟨19,5,true,22220800⟩]
         (.leaf [16448,4992,104452,32964,28998,80132,106884,27398,127492,12932,119556,13830,129044,217112,419866,190496,1840324097,85468753,356832917,750659285,350822869,2703073749,1913090725,676190653,488841645,366051913,1782966865,1630093603,410452315,541682015]))))))
    (.split 3
     (.split 4
      (.leaf [1916992,56512,5763076,5763268,2703686,6140228,231812,5908932,2325318,8581636,1659588,2632452,5057348,779846,11902996,43431960,68022298,88737302081,88735510165,277235308245,24169891541,46269175213,155037063597,114315960757,188854661467,63101036887])
      (.split 6
       (.leaf [1781824,74944,6533124,3197060,3334340,2152710,5351748,5351812,3334982,8686084,1452674,7088964,1599046,11630612,47362072,66459674,1064992,215362737877,165773127381,64053024173,103027693997,156862980533,205764374875,18269202775])
       (.split 0
        (.leaf [1656896,8968196,8120452,848068,983302,7893316,7893380,500486,9845252,10121988,10733588,21291032,61339674,33234976,50086200961,55719740993,55722393221,50081572421,171609827029,44910412245,131887636949,45908025789,3377021405,18147832245,35247745371,29214941527,8591548767])
        (.narrow [⟨14,2,true,22220800⟩,⟨19,5,true,22220800⟩]
         (.leaf [14400,96260,92292,20742,10630,129348,16836,51716,51780,70276,97028,15878,141332,272408,454682,1571888641,1033215505,760233605,353904197,1488856789,891134421,1745316533,285704869,340646333,1085837741,1968738741,1708229193,815796803,3170302283,71919967])))))
     (.split 4
      (.split 6
       (.leaf [1873984,400576,6393860,6394052,798982,7194948,7195012,799236,6394436,3097218,8311556,2499396,11048980,33144856,63141914,20267040,138004209153,199051689685,156508571349,18939281877,71677074925,42497101245,38394864061,37314459995,144697028951])
       (.leaf [1896512,144576,9738244,9738372,1009926,1970566,9738500,9738628,9738756,3740292,10408708,1082886,10543124,3158040,60252186,37546016,178468171393,33640924737,64580763269,33639900821,243082999381,62959890901,123967408597,18336567773,9739379189,8133138909,21896194391]))
      (.leaf [1699904,322752,8951812,8951940,338182,643462,8952068,8952196,338694,643974,8952324,7359108,8952580,9547796,23324696,54562842,37695520,21094219413,222883231317,163162630485,27058051541,2982359517,15443632629,16592665053,9739383255]))))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok66 : Closed box66.1 box66.2 := closed (t := data66) (by decide +kernel)

private def box67 : ℕ × ℕ := (15290928978655972629825564856835118018443379679367380896128752629115114038575260139520,15526174039933476527635064053368017829296594527395691443000610120917305809319410147328)
private def data67 : Tree :=
  .split 3
   (.split 4
    (.split 5
     (.leaf [1259584,733312,7153732,7153860,1376582,8028484,6668740,502598,8047108,6959812,1240326,8454916,76612,12496916,26316824,71411738,242687688257,242683408021,166906922709,137315049901,126393078197,125789102411,108667955547,8491204951,14632942039,36651757919])
     (.split 6
      (.leaf [1595456,954496,4988996,4989124,5470534,4989252,4989380,5471046,8796676,10195588,1328390,9143044,4302342,5693062,12705812,72601626,188463726209,334086284865,1970937365,95310376597,236915578517,82215536341,89328423357,163495893421,35468964277,163487510875,136123867479])
      (.leaf [28736,8320,61508,12484,12612,61892,104964,137860,29958,34182,92932,34310,13958,137236,768026,4783089281,5454177857,88085153,1677733309,345858493,438137269,1015628195,1015628131,88085059,2013277535])))
    (.narrow [⟨18,6,true,26664960⟩]
     (.split 5
      (.leaf [2048064,197632,5863492,5863620,3053894,5413188,5413252,3504966,8346116,2269828,3418820,1113350,8958724,12183572,32372760,69613594,9014623873,136921466433,40488681025,177317408405,9008377429,212880017109,177379041709,96126980533,192148269403,71701836119,29667459423])
      (.leaf [2938944,6883396,7430532,15006212,12362372,2295046,16459142,4461316,7099910,646790,15005716,44787738,277986950785,739155387969,91003305633,16460031569,143835271841,11367980549,10938756541,50474121821,205631873469,86653387229,31643759029,52652499293,235493999011,224969888323,97076326743]))))
   (.split 4
    (.split 5
     (.split 6
      (.leaf [1355840,743552,4317252,4317380,4649286,8847684,8847748,181062,9001476,4182724,9122564,13166612,18491416,75233306,197530764801,39549156993,1699757633,57530656401,52229056081,53838900869,55852166725,41222598229,273140254421,21288061397,289928993197,5060252085,141475803483,157464486231])
      (.leaf [16448,8320,57412,57540,69956,70020,21318,107012,92804,21766,30086,90884,122900,700442,202784,4988091969,4041225873,299603373,139814317,1006644669,85809581,362631605,807238103,438141271,671100255]))
     (.leaf [1216576,704640,8454148,6596804,6723908,8583556,447238,9265668,6978180,542086,8454916,2764294,12498964,71428122,21653536,61970859521,409587433089,409580090961,17735099973,28524476917,4565268957,99868303805,77193894365,4187836845,77519733091,70668843479]))
    (.narrow [⟨18,6,true,26664960⟩]
     (.leaf [1947712,8894468,8894596,8894724,8894852,496390,1897350,8894980,6134404,763270,9894660,11190292,1005592,63940634,34291744,322547236481,37196670609,24982857297,359721870933,28263205333,58924792309,41551571421,15596343773,21340630487,19155595607,13631697247])))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok67 : Closed box67.1 box67.2 := closed (t := data67) (by decide +kernel)

private def box68 : ℕ × ℕ := (15290928978655972629825564856835118018443379679367380896128916589679399272657079664640,15526174039933476527635064053368017829296594527395691443000774081481591043401229672448)
private def data68 : Tree :=
  .narrow [⟨16,4,true,44441600⟩]
   (.split 3
    (.split 5
     (.split 6
      (.split 0
       (.leaf [1962048,109440,203776,6518852,6144196,2158918,405958,5669188,3416452,2062788,3187526,8632836,6546116,8864516,12218388,37056536,63391770,95783732865,19349388929,32969836097,16325045841,62561250965,128395046485,185900492501,7253312181,29611049637,186703661485,96134650293,36870736451,213617832283,76808028503])
       (.narrow [⟨14,2,true,31109120⟩]
        (.leaf [14400,2944,67588,53444,31046,63812,27076,39750,96772,51844,23236,103172,139284,399384,452634,1102126593,626015873,563453457,217116309,86636181,619769429,1485334229,687032789,1415629493,555195045,2359124397,833274441,836592053,1430262339,2224910683,1172140375])))
      (.split 0
       (.leaf [1927232,229504,72704,5574660,5574852,5574980,5544324,25028,13738500,12843652,1154310,9723270,9024260,13811732,49606682,18094112,284492834433,603062287937,167920370337,19419242005,206881461,19903334837,106666556845,15642894813,169954400693,168135674435,28947306843,129117465951])
       (.narrow [⟨14,2,true,31109120⟩]
        (.leaf [14400,9088,79876,80068,80196,39300,115204,160388,27910,122246,111364,91782,159764,149530,968902145,3440912001,4853874241,898997777,3973415585,893393545,1612540349,2111660469,4383052355,2637476171,67120479,882733407]))))
     (.split 6
      (.split 0
       (.leaf [2400320,475264,5001220,172100,4962500,4962628,4155844,10461700,13210244,12221188,433670,2010758,13209620,71520282,17145888,475958099585,407100728897,4658481825,8212061717,18068325045,150592302525,16851126717,6194989641,19676889667,23838634315,96403816791,29664528823,134582634839])
       (.narrow [⟨14,2,true,31109120⟩,⟨19,5,true,31109120⟩]
        (.leaf [20544,7040,67588,4358,69956,35266,88580,156292,46470,137988,54790,228998,155668,139290,7471120001,1494754881,831888913,88397461,603991733,2696688309,829631141,950119069,939535805,207442365,1826451885,1562153545,3630877251,2224337227,2312991063])))
      (.leaf [26688,5120,40964,41348,72196,156292,48390,152966,144132,15878,249478,157716,7467443841,4447544897,4845830817,1073753757,939535965,67120605,939535805,412967357,1021616553,335556131,4845830723,1021620555,2082785655,1688039775])))
    (.split 5
     (.split 6
      (.split 0
       (.leaf [1476672,526464,2502660,4028484,6531268,8005892,8006020,1774342,9873924,7383684,10543876,11868180,7856152,67821594,25178144,285503143553,35455516225,243355100753,35451840149,42229835349,42019088085,68466985429,41509543341,36514136541,42697357741,25401907637,77277790551,54223973727])
       (.narrow [⟨14,2,true,31109120⟩]
        (.leaf [1800256,314240,8425476,8376452,8857924,8857988,3386118,11612676,6212228,11248388,12384276,51265562,33714208,186456808961,17333470785,121556188737,222954006161,74509198929,111831337633,9618603589,57993834965,144232892885,53085039037,15789283757,37209596341,37314381395,74511815235,30096060759,62413175135])))
      (.leaf [20544,61444,96388,96516,96644,39686,23430,113156,137860,23814,71046,94980,143380,397338,2377195009,2702714449,2362802849,222304905,1565539909,2162177685,353904213,201338333,3169100201,572354997,884928851,2175453763,941934967,1140862303,144535903]))
     (.leaf [24640,100356,36996,73988,78212,23302,100868,144004,107268,9734,151572,589850,3182501377,3109043841,3370137169,434117257,833276581,702552717,201338333,738209213,281335229,2441388457,1543515731,1713680723,140222819,484143447,1207971167])))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok68 : Closed box68.1 box68.2 := closed (t := data68) (by decide +kernel)

private def box69 : ℕ × ℕ := (15290928978655972629825564856835118018443379679367380896128752629115152213618976522240,15526174039933476527635064053368017829296594527395691443000774081481629218444946055168)
private def data69 : Tree :=
  .split 2
   (.split 3
    (.split 4
     (.split 5
      (.split 6
       (.leaf [1355840,743552,8847364,8847556,180550,4317508,4317636,4649798,9122308,4182724,9001732,13166612,18491416,75233306,197530764801,1699757697,39549156929,55852166801,53838900817,52229056133,57530656325,41222598293,273140254421,21288061397,141475799469,157464482229,289928997211,5060256087])
       (.leaf [16448,8320,73732,73924,10566,65860,65988,111108,88708,11526,30086,86788,120852,690202,231456,4920983105,1893742213,2095068821,207856093,1073753533,496849333,295526747,673020375,102596951,204536279,268447071]))
      (.leaf [1366080,839808,8210436,8210628,917766,39238,8042820,6453636,9167364,8714884,8235780,3169798,12785684,73062426,14217248,309326790273,16334036497,59890484753,109677919889,418975331909,38188153333,24696073661,114229600701,30435799477,132565479755,6313827675,95297796567]))
     (.narrow [⟨18,6,true,26664960⟩]
      (.split 5
       (.leaf [1562688,192640,7432196,5019780,2412740,5876036,5876100,11766276,9343620,6937990,7432964,11911188,3823640,45113370,22652960,12356192,12356320,891799105,366771977793,118402072145,258723030661,15380900317,66171267517,11155915229,126862840245,57584211419,29095047511,21944610143])
       (.leaf [24640,73732,59780,152068,154244,189830,64260,48646,38534,153620,323610,700466689,3041934977,4917306945,957883985,1222653509,3221237413,711667229,335556029,2157797821,1507854921,303919541,2223587747,2101350979,221710667,1879059807]))))
    (.leaf [14400,4224,100356,100484,10630,100612,100740,11142,100868,76420,101124,106516,610330,358432,626015873,2370846273,1960851093,1430268309,954218069,552210901,201338333,136145397,209924567]))
   (.narrow [⟨16,4,true,44441600⟩]
    (.split 3
     (.split 5
      (.split 6
       (.split 0
        (.leaf [1359936,669824,228352,8556548,8556676,1460486,7303492,7303556,10478084,8260228,10478340,11733012,2254872,67047450,28160032,173095796353,173095796289,30016022149,173092120133,143027349141,100947675605,56611883445,2086904285,10811441629,47480723893,41022220635,24530223447,38455310687])
        (.narrow [⟨14,2,true,31109120⟩]
         (.leaf [14400,106500,102532,28934,31110,102724,47556,88580,14916,105092,107268,9862,139284,69656,442394,120864,2444303873,227909137,1370147489,353904261,2165843525,2098734741,78885333,1022577109,677431989,1008560573,85809629,1373462965,2034242115,2503258443])))
       (.leaf [2166848,205824,9248772,7016580,7016708,9249156,11338244,14359172,836870,3816838,9249540,15370260,49305626,310272663041,19684933185,351336939089,282744338053,220922392229,10886017461,23689440733,151464717757,147268307529,38287536565,85532647845,85435589027,110489160259,217659519307,63954759007,30950087007]))
      (.leaf [20544,100356,100484,39174,29062,73988,80260,96772,137860,113412,24070,69254,143380,393242,2310086145,1364213377,2175453857,2162177605,1086255525,3172476565,201338333,1140862397,289409609,2362802755,3303321931,505721159,1009043895]))
     (.leaf [20544,2176,90116,90244,6406,37254,90372,90500,6918,37766,90628,49796,90884,108564,618522,317472,901793281,1095777921,1095777857,2296395413,2296395349,485102037,536882677,402664925,216310189,216314203,536882647])))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok69 : Closed box69.1 box69.2 := closed (t := data69) (by decide +kernel)

private def box70 : ℕ × ℕ := (15290928978655972629825564856835118018443379679367380896128752629115114038575269027840,15526174039933476527635064053368017829296594527395691443000774081481629218444954943488)
private def data70 : Tree :=
  .narrow [⟨14,2,true,26664960⟩,⟨19,5,true,26664960⟩]
   (.split 1
    (.split 3
     (.split 4
      (.split 6
       (.leaf [2048064,197504,5412868,5413060,3504454,5863748,5863876,3054406,8958468,2269828,3418820,8346372,1113606,12183572,32372760,69613594,136921466497,40488681089,9014623809,9008377493,177317408341,212880017109,29667455421,192148265389,71701832117,177379045723,96126984535])
       (.leaf [2938944,7430148,6883780,4461060,12362372,7099654,646534,15006468,2295302,16459398,15005716,44787738,755597059713,264296742465,11367980561,224969888417,13712244293,97076326837,50474125981,86653391325,52652503453,91003305539,235493998947,143835271747,31643763031,10938756447,205631877471]))
      (.narrow [⟨18,6,true,26664960⟩]
       (.split 0
        (.leaf [2256960,8265732,246084,4194692,15358468,12143236,898310,12938630,10038020,1101446,15384596,49035290,9087008,211079413377,515954982465,81496743441,81491137185,82968591941,15594036757,60410439381,141405774517,45768257245,224350495165,8066255277,200148603171,222956622403,196696091999,4303565151])
        (.narrow [⟨14,2,true,22220800⟩,⟨19,5,true,22220800⟩]
         (.leaf [18496,7040,75780,65860,41412,150020,98948,212358,103172,30214,194182,159764,3511697025,5524962881,960500385,1845502601,960812693,2684840629,1409298141,150516381,2092470701,1096323509,5177872963,1697202467,821492043,1560695135])))))
     (.split 4
      (.split 6
       (.leaf [1560640,192640,5867524,5867716,5042436,2384196,7426436,7426564,9341572,11762436,6901382,11909140,4003864,45021210,22622240,12398944,12399072,484279598721,116720674385,141416736341,28155523509,57651322349,10954592733,22951243197,15448005085,127064170839,66171271519])
       (.leaf [24640,59396,74116,64004,154244,48390,38278,152324,190086,153620,323610,96486913,5856831105,3041934913,1222653585,2101351073,1507859081,633357829,711668253,1879059901,221706665,3221237331,2223587683,303923543,335555935,2157801823]))
      (.narrow [⟨18,6,true,26664960⟩]
       (.leaf [22592,112644,2180,82180,98692,56198,121348,129668,97670,117508,85638,141332,337946,2773499521,1297104449,3776456273,1498431109,78885333,1027609253,2113938061,671100349,285211097,1362557353,100667977,2617257555,1035403603,1976123683,939535711]))))
    (.leaf [1996864,9486340,9486468,2011526,8915204,8321412,10217988,10334852,10177284,1117830,11134996,63629338,28540960,36596366977,293354880657,359319217733,65919264405,26248536533,47714414013,44589851061,49551814987,18723384667,22627436887]))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok70 : Closed box70.1 box70.2 := closed (t := data70) (by decide +kernel)

private def box71 : ℕ × ℕ := (15290928978655972629713979079015793145243503809624762623587830839842539364540464660480,15526174039933476527523478275548692956096718657653073170459852292209054544410150576128)
private def data71 : Tree :=
  .split 1
   (.split 2
    (.split 3
     (.leaf [1400896,567424,7442500,7442628,2578758,10021124,9019780,9019972,1002502,10021700,11468820,40675352,65536026,309986236117,159333779925,4566613485,28820868525,7803328949,98668730797,218175726891,25711292763,84512645463])
     (.split 4
      (.leaf [10304,14464,57412,57540,47430,86276,86404,19206,49668,55876,25282,105284,133140,757786,92192,4659889665,3899492053,1222511061,1040502189,1436373421,361325867,740129115,1562208599])
      (.leaf [16448,57412,30852,22790,78084,27142,104836,13062,82822,80388,25218,25282,80708,104468,210968,593946,219168,2702714385,2221391573,748898005,417235413,822643157,815620589,765284781,877226335])))
    (.narrow [⟨16,4,true,44441600⟩]
     (.leaf [1830976,157824,420736,7120900,7121028,2490630,7121156,7121284,2491142,9611844,352898,352962,9612100,10049556,35350552,57421850,27453472,254888056533,195504095701,59425212853,22240121269,22240125271,59425212759])))
   (.split 2
    (.split 3
     (.split 4
      (.leaf [10304,14464,63556,63684,39238,90372,90500,13062,102980,103236,141332,808986,5196760577,4369254101,752749013,299601325,555571637,2367510957,562652459,1486713179,1293773143])
      (.leaf [1749056,8370180,7164036,1476870,618886,7473412,1206790,8679812,2540294,3232646,9169412,408132,2187906,2106050,9624388,9623572,22310936,54992922,32268320,85652946449,20285236757,99193700053,132349380309,135775814101,88735254997,39558286765,41139347807]))
     (.split 4
      (.leaf [12352,10368,106564,106628,20742,33158,106756,88452,107076,107332,106516,608282,378912,1975535105,1099443717,2423097045,3101559253])
      (.leaf [28736,59460,6406,16774,110852,110980,4870,131974,59908,47746,47810,60228,110612,636954,227360,1236344321,700466689,3776456209,551564821,2217787093,1419986645,1755144685,1448436181])))
    (.narrow [⟨16,4,true,44441600⟩]
     (.leaf [2101312,344960,8945668,8945796,2060550,4708742,8945924,8946052,2061062,4709254,8946244,2509442,2509506,8946500,8945684,16898072,51120154,34490400,154301638165,106305437397,94969743061,140941793749,115377474005])))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok71 : Closed box71.1 box71.2 := closed (t := data71) (by decide +kernel)

private def box72 : ℕ × ℕ := (15290928978655972629713979079015793145243503809624762623587830839842539364540473548800,15526174039933476527523478275548692956096718657653073170459852292209054544410159464448)
private def data72 : Tree :=
  .narrow [⟨14,2,true,26664960⟩]
   (.split 1
    (.split 3
     (.split 4
      (.leaf [1525824,450688,5681220,5681348,3572038,9253124,9253252,9779780,225988,9175876,79430,11982868,38443032,68476954,66999426625,66988633749,286229698261,95580359125,30740669885,5236101565,170546205101,132679034155,53487696219,114506426711])
      (.split 5
       (.leaf [20544,59460,57540,37190,86276,2566,88452,13062,4998,14852,82500,97092,124948,206872,714778,84000,2242977281,156253713,3904509653,488542677,351132085,2230180269,1283666267,1230545239])
       (.leaf [2054208,316288,7397380,6942852,28934,9527556,455174,9980292,4090758,10455556,2271874,7916356,10518548,18984984,60100634,31146016,27136761473,16733095489,150815653393,10420233809,45843945173,233351753429,100813488597,15503757757,84713968045,39126000087,16980156767])))
     (.split 4
      (.leaf [2078784,77952,611200,7802884,6748292,878854,7903492,1053190,8956292,9755204,3277506,9220932,9994260,30730264,57106458,30081056,20627201665,20627201601,20620781073,85839036117,157112551125,184094196181,4251241965,31613085117,35999916461,46470498647])
      (.leaf [2938944,514944,5136388,11659524,11659652,236294,12577670,6394372,3144322,5810882,6216516,11659284,66621466,20408352,167129456129,412133893649,230592855765,151478939349,172552477165,50704345385,120835617237])))
    (.split 3
     (.split 4
      (.leaf [1929280,91008,9535492,9535620,2062598,3398022,9535748,9535876,31622,9558596,4803266,9567044,9566228,15706136,54665242,36763680,7675190913,7675190849,110419783173,8675403285,30205787861,184627185365,224292405717,31759829461,739807677,622684503,433817943])
      (.leaf [1761344,9342980,9343108,2310,3561862,9353476,9353604,3578758,6435332,2908740,3218114,9343812,9353236,18327576,53442586,39335968,558906897,116720674325,55103176405,166913978069,47192113621,142156685781,344138221,308097493]))
     (.split 4
      (.leaf [1972288,4992,8988676,8659076,2484486,4055430,8659204,330246,8989060,2464260,6525508,5726914,8989508,9590804,18528280,54806554,34656288,132901252613,36913069781,206034912981,93158879701,109404785109,30561624541,25868945877])
      (.leaf [32832,10244,57412,57476,16646,125188,125316,27398,136070,57860,23170,6850,51972,124948,712730,1504779777,4447544849,3101701653,942718677,2163071469,1105775061,1916201257,609574355,134229463]))))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok72 : Closed box72.1 box72.2 := closed (t := data72) (by decide +kernel)

private def box73 : ℕ × ℕ := (15290928978655972629825564856809137429977137657316932954706972615730816499023792209920,15526174039933476527635064053342037240830352505345243501578994068097331678893487013888)
private def data73 : Tree :=
  .split 0
   (.split 1
    (.split 2
     (.split 3
      (.split 4
       (.leaf [995392,1300608,7469060,7469252,3395846,7469380,7469444,3396358,10865220,4418242,10865476,11767828,67242010,26552352,365638469121,308775061205,221540911573,44926994869,66389367221,3793584471,107518718303])
       (.narrow [⟨18,6,true,26664960⟩]
        (.leaf [1810496,3200,8738820,8738948,289030,9763076,9763204,1673990,3343238,9763332,244354,3023554,9603908,10170388,13658136,58120218,33695776,40821573249,40826969665,150345891345,42015145685,164226090709,90073274837,140341971413,33573132717,15196172631,3694350807,13094826335])))
      (.split 4
       (.leaf [995392,1204352,10901508,958596,10901764,10901892,1106694,2528134,10902020,4494018,10902340,10901524,62300186,38764576,160419563009,45256154689,82830698001,37994645137,16728273297,38214321669,209856595669,294689573333])
       (.narrow [⟨18,6,true,26664960⟩]
        (.leaf [28736,67588,24708,116996,117124,113542,68100,6786,23300,45892,116756,669722,262176,632364545,1036011073,3709347345,2829600401,499140101,1008035541,1620926957,1510885845]))))
     (.narrow [⟨16,4,true,44441600⟩]
      (.split 3
       (.split 5
        (.leaf [2015296,157824,33664,56448,5711876,5712004,10526980,10527108,209670,9565062,10527236,2747010,5712708,10766356,16855064,61521946,22022176,36869348929,299059133969,36851357329,14383332885,145899667157,170064561877,157716144557,32088355287,84895113687,9877899735])
        (.leaf [2201664,152448,7278596,3618948,10612996,10613124,66310,7732102,7971332,2024132,7279364,10684436,18534424,61055002,28063776,12243191297,28337532545,253350655633,51826402897,229933327957,58922985173,38597970389,2417785309,86572362221,22701496749,87711296983,9741103575]))
       (.leaf [32832,14340,116996,117124,23302,166790,51716,29314,15042,6916,60228,116756,667674,194592,1169235457,297813505,5454177809,1957185169,1879060181,2224906733,1164626263,469773783]))))
    (.split 2
     (.split 3
      (.split 4
       (.leaf [761920,1382528,9875460,9875588,1698054,3881350,9875716,9875844,1698566,3881862,2148868,7727684,537218,5149378,4295428,5581636,9875476,56430618,35112992,186659128833,127189657109,224754763477,285227223509])
       (.narrow [⟨18,6,true,26664960⟩]
        (.leaf [22592,3200,79876,80004,106756,106884,4870,60294,80388,27332,70404,11076,108564,86040,616474,307232,1371555329,1968193041,3299362453,882788821,874342893,78293469,671100375,209924567])))
      (.leaf [14400,8320,3200,102404,102532,2310,104708,104836,100868,94852,37636,68420,104468,591898,362528,2780841537,2289053333,2766803349,216666581,67120621,76806487]))
     (.narrow [⟨16,4,true,44441600⟩]
      (.leaf [2097216,9027588,9027716,2435334,5566854,9027844,9027972,2435846,5567366,9028100,9028356,10205204,1255448,58320922,34803744,186255482369,182420252181,147717637781,65247981973,104018751189,131752036821,31943831029,14983981533,23641020893,28051516887]))))
   (.narrow [⟨14,2,true,26664960⟩]
    (.split 1
     (.split 3
      (.split 4
       (.split 5
        (.leaf [1818688,217984,8230916,8231044,444678,9527556,9527684,9906756,2597570,9184004,172868,10371092,22941720,59258906,31729696,53302029953,53311020609,53306474001,31411945173,180801980117,82691299797,117256522197,12430727605,42562607533,10303144279,12888111575,26652537183])
        (.leaf [1996864,232320,10592260,2074756,10592516,10592644,1186694,10592772,4151940,10593028,10932244,3387416,62472218,40837152,194100870785,26799425089,31701085761,97389655697,232953226837,81077881301,113229990357,5385896437,8952570333,7477297621,6174027223]))
       (.narrow [⟨18,6,true,26664960⟩]
        (.leaf [2015296,7616516,5496964,10109188,10961284,416518,5766022,7617028,3664580,8350468,11075604,21565464,63285274,19503136,188933488145,68599953041,274355730069,63632382421,109597368813,3573545437,4666354133,97874690339,57378090455,10016411999,18127991135])))
      (.leaf [1773632,9652228,2803844,9662724,9662852,9554436,7826052,4045572,5608260,9662484,27877400,55103514,36904992,756557329,201002075793,216242925969,766610117,11274301141,44099494357,611420877,2952801773,561275349,2626943251]))
     (.leaf [1736768,90240,162944,9584644,6750340,203014,465286,10348804,10348932,203526,465798,10349060,8884868,10349316,10348564,3031064,59138074,39899168,212897701377,15252071957,162884241045,296370909589,47982849749])))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok73 : Closed box73.1 box73.2 := closed (t := data73) (by decide +kernel)

private def box74 : ℕ × ℕ := (15290928978655972629713979079041773733709745831676618975532488425221075801221233541120,15526174039933476527523478275574673544562960679704929522404509877587590981090919456768)
private def data74 : Tree :=
  .split 1
   (.split 2
    (.split 3
     (.split 4
      (.leaf [1075264,1157248,380096,7704580,7704772,2402566,7704900,7704964,2403078,10105348,4311682,11549508,11796500,67409946,27392032,381744596481,322398160597,185167907285,66048021949,32960766397,78737402199,47275805015])
      (.leaf [1781824,214208,9838596,6318212,9838852,9838980,1790726,3406726,9839108,3795586,9839428,306758,9838612,14436376,56217626,37928992,41632276097,111624076817,41622189649,31208816341,147784419029,66382442965,201411037653]))
     (.split 4
      (.leaf [1132608,974976,404672,10686468,4503684,10686724,10686852,858886,1962886,10686980,5069442,10687300,335430,10686484,61069338,37998624,204107433473,33444994689,64308651537,33431242321,12578735621,210930337493,305359882709])
      (.leaf [28736,6148,63556,4228,119044,119172,109446,70148,70468,118804,679962,268320,699473409,1572881921,1763190289,1830299281,145245777,3030926933,805318357,1620926957,1036464597,469773783])))
    (.narrow [⟨16,4,true,44441600⟩]
     (.split 3
      (.split 5
       (.split 6
        (.leaf [2310208,596864,5005380,5005444,4088134,9369860,9369988,9093700,758402,9296708,357958,11407380,24893464,65185818,19298336,13517266433,85389057665,85384510993,85380066885,147243646677,104432092885,106046587349,38792134125,28994241981,107199943085,78133422423,62501734743])
        (.leaf [2265152,193408,8230916,8231044,2877700,7653700,10531204,5364614,8231428,3846852,1762052,6611780,941638,10582036,8456216,60469274,31737888,24047961729,62766171713,238523262609,29542594129,64181776005,234425955925,71549825493,75365181933,73926009301,2577228119,2114242903]))
       (.leaf [20544,4992,3264,79876,80004,98564,98692,4870,27526,88580,60100,80644,98324,245784,561178,311328,894451345,816334417,1755858517,1360343381,413026773,337471981,504252885,236810669]))
      (.leaf [3086400,424832,7919620,6484100,11159812,11159940,436998,11684742,6484484,1622722,6484804,11159572,63766554,24999968,109482941953,84452329089,135309829649,247508518481,234026968597,13507241621,118111612629,153219850733,75393085909,57211242961,14898179543]))))
   (.split 2
    (.split 3
     (.split 4
      (.leaf [8256,12416,3264,100356,98436,2244,14598,35206,100612,100740,15110,35718,100868,57986,101188,100372,567322,354336,1975535105,1159210517,2288879317,2900232661])
      (.leaf [2375744,7860228,7540868,733574,11155716,11155844,992006,8897414,7541252,1419908,2837252,4703044,11155476,63744026,29069344,50292923905,123241252353,128535510545,138937384593,24043333269,317771499093,36976996053,50541945301,118449072621,12152298963,100931743191]))
     (.leaf [14400,8320,5312,81924,20548,104580,82180,20804,92548,92676,11270,92804,62212,41796,104468,593946,368672,2915059329,2423270997,2632585557,137427445,203254261]))
    (.narrow [⟨16,4,true,44441600⟩]
     (.leaf [2019392,9088,5748740,1267780,7016580,2046214,4577670,7016708,7016836,1893126,4326278,7016964,7017220,9916436,31875096,56664090,27054112,3787474561,8280092293,141752280597,216772658773,35787190613,92677353173,61014854133,76254374365,94959054295])))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok74 : Closed box74.1 box74.2 := closed (t := data74) (by decide +kernel)

private def box75 : ℕ × ℕ := (15290928978655972629713979079041773733709745831676618975532488425221075801221242429440,15526174039933476527523478275574673544562960679704929522404509877587590981090928345088)
private def data75 : Tree :=
  .narrow [⟨14,2,true,26664960⟩,⟨19,5,true,26664960⟩]
   (.split 1
    (.split 3
     (.split 4
      (.split 6
       (.leaf [1927232,519360,6117380,6117572,1583430,7700804,7700868,7700996,3648130,9696068,10162196,41302040,58069018,23582752,121608060629,181137524437,87256105429,43833839085,45986762173,4370670013,20430660013,73293197655,43973493079])
       (.leaf [2070592,21376,468160,9148420,9148548,9148740,9148804,9148932,5218948,10894084,861702,11118612,2117656,63531034,35272736,325168148097,325157140049,73831526869,44711840213,17398383093,33581523421,23836613085,57195456855]))
      (.leaf [2347072,97152,74944,7272452,6443140,10193156,11022724,5929862,7909892,612996,3185348,5169924,2104132,11022356,22501400,62986266,18393120,194302197393,59674474065,295897675349,18132572629,102014067181,27195865565,20900422061,89491958229,95190335779]))
     (.leaf [2107456,392064,472256,8931332,6312068,9545988,9546116,8931844,5905028,8116996,815940,9545748,30343192,54550554,34431008,228852254289,138665079121,5504329429,74836756949,20215355885,18885804501]))
    (.leaf [1949760,144256,423104,9660420,9660548,1173766,1917318,9660676,9660804,9660932,4831876,9661188,9660436,16472088,55203866,37247008,42709622273,62839598597,129329808981,190741557589,90138232533,68191576533]))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok75 : Closed box75.1 box75.2 := closed (t := data75) (by decide +kernel)

private def box76 : ℕ × ℕ := (15290928978655972629825564856835118018443379679368789306651630201109352935704561090560,15526174039933476527635064053368017829296594527397099853523651653475868115574255894528)
private def data76 : Tree :=
  .leaf [1232960,508032,11008004,6158468,11008260,8583556,11008516,6158980,11008772,11008020,62898202,39137312,244492285585,158929129937,302615903813,116186425749]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok76 : Closed box76.1 box76.2 := closed (t := data76) (by decide +kernel)

private def box77 : ℕ × ℕ := (15290928978655972629713979079015793145243503809623354213064625346719806349334957424640,15526174039933476527523478275548692956096718657651664759936646799086321529204652228608)
private def data77 : Tree :=
  .split 0
   (.narrow [⟨2,2,false,3809280⟩,⟨2,4,false,39362560⟩]
    (.leaf [1261632,1046656,9607172,7475396,5001540,2134598,7135684,2472774,10926660,3957378,10926916,12324884,70422554,23298080,424358725121,358368511701,131212380629,116795201973,7526506933,33972677083,47072883035,87179225439]))
   (.split 1
    (.split 2
     (.narrow [⟨2,4,false,39362560⟩]
      (.leaf [12352,12416,96260,84164,2310,72004,12870,84420,15174,98884,10882,10946,99140,139284,800794,162602497,4928325121,4235036373,954075605,478355893,1827527085,965306667,2304287067,612577623]))
     (.split 3
      (.leaf [1392704,344192,8404996,7540932,5257540,864838,7807428,529222,8405572,690884,6429444,4168516,12113940,50272280,59283482,5057945217,1626402373,56976639653,3436539477,307167663829,67193309653,149862687149,17933654453,107647428907,56975537755,167660527963,84170107223])
      (.split 4
       (.leaf [12352,12416,86020,75972,16646,72004,10822,84420,19270,102980,21186,103236,135188,768026,65568,4794107393,4033709781,1088293333,619567541,1961744813,227109163,2031970651,614297943])
       (.leaf [1734720,9558020,9558148,9558276,9558404,113156,9558596,3199618,809666,4893444,4778820,9691156,23431192,55373850,36847648,24251080321,24251080257,24244659733,35373170389,160669320917,108663833045,144234285525,2149093821,1559091637,1559095639,2149097823]))))
    (.split 2
     (.narrow [⟨2,4,false,39362560⟩]
      (.leaf [12352,10368,102404,55428,28868,63812,21062,82372,21318,102980,27266,21186,60164,52036,116756,665626,282656,3653256705,3027076821,2229144021,672698813,149809627,566440283,407464287]))
     (.split 3
      (.split 4
       (.leaf [12352,10368,92164,75908,14598,63812,16966,80324,27462,107076,107268,131092,753690,116768,4592780801,3832383189,1423837653,1082335661,888002997,495544619,1302159707,973391195])
       (.leaf [1542208,8744964,7952516,7866628,895494,8761732,9693764,3568258,7492356,2261828,9787412,30662680,55928858,33781792,6467231361,6467231297,6460810757,62082498261,171473848021,54305653205,149804321237,30469034429,2848141659,29596623199]))
      (.split 4
       (.leaf [12352,8320,92164,98436,6406,96516,6662,47492,55748,6918,111172,23234,62212,47940,110612,626714,366624,3116385793,2624423637,2967341525,202936765,235193691])
       (.leaf [18496,98308,98436,98692,98884,51842,2754,99076,98324,294936,563226,378912,472956629,1688422101,615756245,2164820437])))))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok77 : Closed box77.1 box77.2 := closed (t := data77) (by decide +kernel)

private def box78 : ℕ × ℕ := (15290928978655972629825564856809137429977137657315524544183767122608083483818284974080,15526174039933476527635064053342037240830352505343835091055788574974598663687979778048)
private def data78 : Tree :=
  .split 0
   (.narrow [⟨2,2,false,3809280⟩,⟨2,4,false,39362560⟩,⟨18,6,true,31744000⟩]
    (.split 1
     (.leaf [1263680,1104000,525440,9562116,55364,9617604,8962372,8962436,656198,11416132,5368514,3533572,6085444,11509780,65765402,29259808,366108231169,309177714389,195972434389,22977010101,57455501749,36390190555,22771059039,10213138783])
     (.leaf [1269824,1099904,625792,10131460,1736836,8396996,4100356,5933380,10035588,11033156,5530306,10132228,11032596,63043610,32765984,312555357697,12171484737,12157732485,261798856405,252612315605,27741739445,5043478965,7204029915,17855764951,6463605087])))
   (.split 1
    (.split 2
     (.narrow [⟨2,4,false,39362560⟩,⟨18,6,true,31744000⟩]
      (.leaf [12352,10368,5248,98308,51332,41156,92484,6726,96644,4548,111172,60098,99076,110612,630810,337952,3384821249,2825750229,2296252885,135827901,277029301,499327453]))
     (.split 3
      (.split 4
       (.leaf [1079360,1101952,167040,7725060,7725252,2355462,7725380,2894212,4831684,2356038,11598404,4313794,10083076,11814932,67514394,27467808,383153882625,323539011285,183557294549,35367981501,91552078261,69806119263,28867129695])
       (.narrow [⟨18,6,true,26664960⟩]
        (.leaf [1970240,523392,9762820,9763012,9763140,9763204,2697732,7066180,2697922,525638,9763588,9762836,20506648,55785498,37638176,71428611649,71418525317,152146495189,95441983957,160675957205])))
      (.split 4
       (.leaf [8256,10368,61444,108676,108804,108932,109124,62146,109316,108564,616474,383008,2915059201,2490205909,3101559253])
       (.narrow [⟨18,6,true,26664960⟩]
        (.leaf [1964096,197760,9007108,5662852,5662980,3344902,9007492,7152132,1856068,3576452,9007876,10295316,24385560,58824730,34730016,107269342721,291531933333,40619028885,68401269205,74306292189,17679200733,59823563229])))))
    (.split 2
     (.narrow [⟨2,4,false,39362560⟩,⟨18,6,true,31744000⟩]
      (.leaf [1355840,1069184,447616,10698756,2259076,8442052,6480196,4966788,5579204,10971716,5358274,10543876,157190,10971156,62687258,35895328,279269361153,27069652545,19405489797,7661438613,230995887829,292542089685,2484638141,11551318453,11566106075]))
     (.split 3
      (.split 4
       (.leaf [10304,10368,3200,79876,112772,57732,55748,113220,58050,3398,113412,112660,647194,403488,2780841473,226106945,96486929,212354693,2355988181,3235776981])
       (.narrow [⟨18,6,true,26664960⟩]
        (.leaf [22592,3200,94212,61572,57604,31238,63876,25028,20996,70212,19076,90884,5638,102420,268312,581658,344096,767575553,2829600389,1292405205,956303837,432218589,149809627])))
      (.leaf [14400,6272,3200,108548,108676,108996,109060,109188,109316,108564,620570,387104,363929089,2512406081,2423271061,3169456533]))))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok78 : Closed box78.1 box78.2 := closed (t := data78) (by decide +kernel)

private def box79 : ℕ × ℕ := (15290928978655972629713979079041773733709745831675210565009282932098342786015726305280,15526174039933476527523478275574673544562960679703521111881304384464857965885421109248)
private def data79 : Tree :=
  .split 0
   (.narrow [⟨2,2,false,3809280⟩,⟨2,4,false,39362560⟩]
    (.split 1
     (.split 3
      (.split 5
       (.leaf [1153088,1280128,8744964,8896708,59654,6500676,6500804,2456390,8958532,543362,2022148,9112388,14415892,82376730,547100837377,693124673,685076117,461917488853,28267383253,180868702637,80616446389,32113521065,259398345051,105443617111])
       (.leaf [929856,1468544,8480772,8480964,2355462,5148996,5149124,5620550,10836484,3615362,119556,9950020,855622,12691476,72521754,16810016,404427392513,8547606145,8533853765,339980682965,194361821653,85976768957,100421947829,109208707419,52010983775]))
      (.leaf [880704,1241216,13504,10461188,10461316,3535108,6928708,10461572,1547014,2524038,6998532,3463748,6023810,10462020,10461204,59779098,34160672,209610360321,82703822353,238042318549,302138657237]))
     (.split 3
      (.split 5
       (.leaf [1048640,1329280,10391556,10391684,5620036,5620164,4662086,9374276,4291202,1019206,4455172,6077252,12501012,71438362,18348064,391206946305,13916315265,13902562885,327901087445,195703998933,37916519869,85112740277,145454477659,24719443419,17520224607])
       (.leaf [10304,14464,98308,6212,104580,47428,47556,104964,57988,31492,17220,137236,778266,153632,4794107393,4033883717,1156190533,1244522965,1033720285,1879059899,407460311]))
      (.leaf [8256,12416,77828,8260,75908,76036,10758,86404,82436,4676,23172,86788,124948,718874,278560,3854583297,1036011137,4100992597,1580067285,1637700061,273242583]))))
   (.narrow [⟨19,5,true,26664960⟩]
    (.split 1
     (.split 2
      (.narrow [⟨2,4,false,39362560⟩]
       (.leaf [1269824,1142912,165056,9795588,9795780,235782,8466756,8466884,1563462,10029636,4819586,11285316,11515924,65810458,28823584,357316969985,301728630485,218252577237,10097497525,19076107709,37321122237,43509129563,48796741975]))
      (.split 3
       (.split 4
        (.leaf [12352,12416,3264,79876,80068,16646,82244,74180,17222,10756,88644,12930,49924,52036,141332,811034,5263869441,4436362965,618531285,2028853677,1163432373,698179915,1964861787,681406807])
        (.leaf [1658944,140480,9986052,9230468,5449988,3778884,9230724,2814468,7189060,2628226,9986820,427590,10000404,23216152,53176346,38262816,58006838913,57996752453,113961551573,49942174165,225972881877,22750513845,20439847637,3623890653,2491621821,22753590851]))
       (.split 4
        (.leaf [14400,8320,5312,106500,106628,106820,106884,107076,39554,92932,15172,7750,106516,604186,376864,2243970561,695869057,682116693,1752008405,3034450389])
        (.leaf [1712192,210112,9512964,9513092,9513220,9513348,9513476,4758148,9513732,9512980,25753624,54362138,36677664,13853804161,213417215573,99809046869,55777839573,100143761877]))))
     (.split 2
      (.narrow [⟨2,4,false,39362560⟩]
       (.leaf [12352,10368,110596,110724,22852,86404,22980,111172,55938,82692,31556,3654,112660,641050,370720,2847950337,293215873,279463493,2355988181,3101559253,67120573,96678235,75706711]))
      (.split 3
       (.split 4
        (.leaf [14400,6272,3264,102404,102532,4358,53508,49476,53636,49604,107076,39554,105220,9798,106516,614426,364576,2378188289,628760193,615007813,1886226133,2967341525,75702717,89690549,100975963])
        (.leaf [1714240,9523204,9523332,9523460,9523588,9523780,4762244,9523972,9523220,25780248,54417434,36714528,13853804161,213618542165,99943264597,55844948437,100210870741]))
       (.leaf [14400,8320,3264,106500,106628,106756,53636,53700,53764,53828,53892,107268,106516,604186,376864,2780841601,2356162133,1558843733,1558843861])))))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok79 : Closed box79.1 box79.2 := closed (t := data79) (by decide +kernel)

private def box80 : ℕ × ℕ := (15290928978655972629825564856835118018443379679367380896128424707986619920499053854720,15526174039933476527635064053368017829296594527395691443000446160353135100368748658688)
private def data80 : Tree :=
  .split 0
   (.narrow [⟨2,2,false,3809280⟩,⟨2,4,false,39362560⟩,⟨18,6,true,31744000⟩]
    (.leaf [1089600,1052800,42112,8849412,2072708,6777028,6777092,2072900,6560132,2290116,5315076,3535428,4194948,2098438,8850180,11980820,68466714,28895264,69956814337,392608890433,392601548437,117812619733,98140246493,39263492567]))
   (.narrow [⟨19,5,true,26664960⟩]
    (.leaf [1720384,686208,10383364,6301828,6302020,2967940,4575684,11545092,8286852,11152132,1529350,2881158,12048404,63574042,23832608,2024032,182155492993,208797711937,28543303313,101953704389,204495402645,101281969749,17319492189,12980187805,74021088701,64902865341,19155591645,101481115987,2626239907,27204563271]))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok80 : Closed box80.1 box80.2 := closed (t := data80) (by decide +kernel)

private def box81 : ℕ × ℕ := (15290928978655972629713979079015793145249552886758455644591766910301262217393454612480,15526174039933476527523478275548692956102767734786766191463788362667777397263140528128)
private def data81 : Tree :=
  .split 1
   (.split 2
    (.split 3
     (.leaf [1560640,716928,652416,9031748,9031876,8597828,6754692,2277828,2456068,6576708,3775170,9032516,11284500,41074712,64479258,313073243861,137322072533,73821677997,14237393317,207908071723,88074258779,43090348503,23840590167])
     (.split 4
      (.leaf [14400,8320,7296,106564,106692,98628,98692,9030,29188,72260,60098,7494,107332,106516,608282,346144,2982168065,2490205909,2967341525,136145333,293785947])
      (.narrow [⟨18,6,true,8888320⟩]
       (.leaf [20544,7296,98372,86212,76100,12870,88452,11014,98820,47810,2820,97092,106516,129048,606234,321568,1974541825,1149441749,1554204373,2096349653,143817141,361323949,491948379,269650399]))))
    (.narrow [⟨16,4,true,62218240⟩]
     (.leaf [1654848,41088,582784,5863428,3010628,8874180,8141060,8141188,733958,9376260,4397762,5942020,2933572,9746452,32184344,55689242,31385632,54769424085,189257696981,197987123669,11568503221,28934234549,18547396955,21506000347,5510295903])))
   (.split 2
    (.split 3
     (.split 4
      (.leaf [14400,8320,2688,5248,102468,102596,86340,86468,17222,102980,12930,45762,13060,90948,112660,645146,301088,3451930113,2892859093,2296252885,538798517,153577947,433994075,361326943])
      (.narrow [⟨18,6,true,8888320⟩]
       (.leaf [1912896,4224,230400,449664,8196164,5798084,3985732,2400838,6386052,1811270,8196612,4067970,8196868,10504212,42825752,60022810,18389024,308776474325,93163078101,43630361013,68661968301,112300558683,75632904671])))
     (.split 4
      (.leaf [1542208,796800,172672,453760,284676,10203204,10488004,2894084,7594308,10488196,10488388,1448578,4592322,1305348,9184068,10487828,59932698,37292064,282624804353,238713407189,302876854741])
      (.narrow [⟨18,6,true,8888320⟩]
       (.leaf [1931328,13312,480384,8757316,2533572,2275588,4688454,1272518,8757636,1438470,2349958,8757764,5882498,772802,8758020,10201108,29802520,58292250,26849312,76999568913,292605347541,148456583645,63915067869,8410794459,58726260003,38924356063]))))
    (.narrow [⟨16,4,true,62218240⟩]
     (.split 3
      (.split 5
       (.leaf [1804352,478336,7280708,6344900,5044548,936518,4454788,1526212,1301318,4772356,4454980,4428418,7281412,10217492,43851800,58382362,23056416,316158449365,49005445589,106372356533,18547397085,37130562011,5534267739,96259893599])
       (.leaf [1816640,466048,4128772,3631172,7760068,7244036,7244164,516870,9763332,4190850,5696260,2065220,9955348,38334488,56883226,27928608,51611713237,234019309269,92623411669,27934624213,23580989877,58931896757,13709568475,16811083227,43914979679]))
      (.leaf [1728576,173184,8826884,7266436,7266564,1561094,8827268,2145030,3502982,5743108,3084868,5956226,7830276,996164,9674772,21772312,55289882,34029600,114781859345,37584158421,215295936213,77858058709,102559680981,46062031325,32918827485]))))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok81 : Closed box81.1 box81.2 := closed (t := data81) (by decide +kernel)

private def box82 : ℕ × ℕ := (15290928978655972629713979079015793145249552886758455644591766910301262217393463500800,15526174039933476527523478275548692956102767734786766191463788362667777397263149416448)
private def data82 : Tree :=
  .split 1
   (.split 2
    (.split 3
     (.split 4
      (.leaf [1235008,268416,210048,8982532,4391108,3064132,2595398,7655812,1327942,7655940,2591426,1328454,8983300,11730964,47075352,66705434,359177033429,56455891413,1886226141,186906780077,63955976483,217122525531,51772098011,13294924127])
      (.narrow [⟨18,6,true,8888320⟩]
       (.leaf [2123840,171008,470144,10276932,5769412,4645188,8821124,1073990,9624068,2691778,269638,10226436,12718100,27234328,72429594,164646428161,1160234501,282339186389,100543311573,72630571477,278828765,26375393725,1417685537,153553674669,147543812355,1141011163,553814491,188732311899,47581399519])))
     (.split 4
      (.leaf [1613888,230528,9904132,6910148,6910212,217606,9529732,375558,10222084,2450050,2736834,9925380,297796,1515662,10221588,25933848,58408986,27473952,46803262977,242072372949,104640055765,158188771805,52899771683,48528702755])
      (.narrow [⟨18,6,true,8888320⟩]
       (.leaf [22592,7296,110660,37060,37124,17094,104836,4870,7046,104964,14978,58050,111364,124948,59416,716826,155680,2846957057,227028497,3571003093,1222541789,285772253,905087453,173879773,2454448387,335556063]))))
    (.narrow [⟨16,4,true,62218240⟩]
     (.split 3
      (.split 5
       (.leaf [1876032,353408,8818692,6480068,4847940,7827844,324422,8151620,3320514,4666116,3486532,11712532,47099928,66932762,1052704,338106652373,45715369685,150661009837,10611794357,35648176603,161355059547,97585282339,28082669019,45171634647])
       (.split 6
        (.leaf [1904704,11264,9330692,7323780,3717444,715334,6078916,3253062,9069060,137796,126278,10148612,736068,12955668,27514904,74029082,208200080897,197377562325,227177737941,145232175533,102557931957,263354542427,53964520739,39327172959])
        (.leaf [178092096,709632,41899136,981233668,970057924,965847300,980072836,994865668,209652354,980073220,995078164,1805707288,5686163482,4066721824,999341082241,5391884666433,5391880038021,999336453701,15526119681749,4263105167829,19214294507989,484728934845,21957968347,466147163427,451204056539])))
      (.leaf [1761344,60544,9461764,9209988,242054,9210116,254470,9462148,1180422,2167686,2148868,7316036,4315778,4070148,5393220,9633812,17917976,55044122,39841824,63108034065,7937205781,219191783125,82491376085,141485597141,7480424925,6411901405]))))
   (.split 2
    (.split 3
     (.split 4
      (.leaf [1777728,195712,9906180,8349892,647750,19142,9712004,195334,9847364,5231234,60742,9906948,694414,10063892,30664728,57503770,33347616,236032575189,96450019797,89205017045,74504018397,4497904061,4985416155,6406682971,34768395555])
      (.narrow [⟨18,6,true,8888320⟩]
       (.leaf [2060352,720000,7710724,2861124,3043524,1866438,8593796,1381126,8593924,7879362,546054,838982,9192196,1381894,11405332,37128216,65177626,7807008,312674430677,8466417373,151680614877,86670215645,240422480131,45253560795,27314522591])))
     (.split 4
      (.leaf [18496,96260,26756,22788,16902,19078,84356,13062,59908,37444,68226,97028,108564,383000,618522,147488,2963490517,480135645,1356728797,627866077,957510947,86469083,1012636963,302302683])
      (.narrow [⟨18,6,true,8888320⟩]
       (.leaf [2347072,300032,255104,12275716,1515652,813378,3873414,9216388,2329350,9216516,3144322,9945860,13484052,13459480,77047834,4251680,278060408321,218051393045,20617115285,76317011669,80205792989,103359427037,42832792029,126264445405,292834502915,76324964827,39595444703]))))
    (.narrow [⟨16,4,true,62218240⟩]
     (.split 3
      (.split 5
       (.leaf [1761344,44032,398464,9758724,9482372,8087812,229894,8364420,9169476,2843266,1446594,8364804,9811988,29108248,56072218,34875424,252611997397,96786956757,67061866965,17675409845,8799855029,2635231523,45720496603])
       (.leaf [1900608,179200,101504,9232388,6502532,8778116,8778244,2820740,455364,455942,8778500,11321364,39579672,64694298,18026528,42628822597,306635093589,69269526997,18887928277,92171811293,128799895843,1898408411,18528050467,81504028123]))
      (.leaf [1734720,130048,191616,8710148,6533252,6533380,2177542,8710532,1059590,1729414,8710660,8710916,10176532,27158552,58148890,36675616,56665583121,190402541077,19263438549,73968201429,40746856917,80148095445,64321632733,55132936669]))))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok82 : Closed box82.1 box82.2 := closed (t := data82) (by decide +kernel)

private def box83 : ℕ × ℕ := (15290928978655972629713979079041773733715794908810311996536424495679798654074223493120,15526174039933476527523478275574673544569009756838622543408445948046313833943918297088)
private def data83 : Tree :=
  .split 0
   (.split 1
    (.split 2
     (.split 3
      (.split 4
       (.leaf [1169472,936064,314496,10688516,10752196,2412868,9075076,1678086,10752516,5505666,3541764,7211844,11585556,66205722,32264224,336244786689,283944781525,276167526869,13566304701,27667552693,13792801209,41230192987,13764686175])
       (.narrow [⟨18,6,true,8888320⟩]
        (.leaf [26688,9344,112708,30916,6854,100740,11014,113156,78466,33540,80708,133140,112664,710682,77856,3249610241,3903014613,1622389213,564300253,482661821,77597217,777347549,225305091,2685583651,357730651])))
      (.split 4
       (.leaf [10304,10368,3200,104452,14468,90308,104708,94596,4870,9094,104964,62082,105284,104468,600090,374816,2646623745,294137361,2355988181,3034450389])
       (.narrow [⟨18,6,true,8888320⟩]
        (.leaf [24640,137284,18628,123268,29446,29574,123396,29958,30086,19204,103236,147476,643098,36896,3853590017,1159210577,1243918853,2628273749,134229725,814277085,2027817437,1034062301,3692216611,876101203,201338587,419596763,335556063]))))
     (.narrow [⟨16,4,true,62218240⟩]
      (.split 3
       (.split 5
        (.leaf [2197568,206852,6080580,6287556,6260996,6261124,27398,10750468,3984002,7613894,2505476,3783492,10749972,25665560,61429786,24139808,9481733697,240003333697,127243402965,222073931477,9408420309,22214961597,124908296629,119416500701,3319498203,2240375135])
        (.leaf [1796160,85184,6197252,3070020,8218820,7375108,825862,8200580,9591300,7461508,740742,8200964,9791508,28739608,55949338,31612960,5588395585,18674624081,43169165637,237911950933,128263205205,35510962645,4844737981,23297089981,23441496541,19017587123,15985279451]))
       (.leaf [18496,10244,84036,92292,4292,96516,96644,13062,21382,96772,78468,3462,72452,23364,96276,163864,544794,366624,363929089,629681809,85468753,2158511701,2031432021,545841621]))))
    (.split 2
     (.split 3
      (.split 4
       (.leaf [12352,10368,5248,112644,110788,92548,94724,16964,64130,58116,54084,112660,639002,397344,3049276929,2557314773,3235776981])
       (.narrow [⟨18,6,true,8888320⟩]
        (.leaf [22592,5248,100420,43204,82308,84484,19718,84740,18574,129044,241688,735258,114720,2444303873,89144897,82898437,3567797829,402665181,814277085,1570933213,827492827,1750834467,672303583])))
      (.leaf [14400,8320,47108,59460,92356,12806,106884,107012,86660,101124,114708,653338,358432,3317712385,2825924181,2364150101,216666581,201338285,295864797,223513051,269650399]))
     (.narrow [⟨16,4,true,62218240⟩]
      (.leaf [1714240,9222148,8046724,786628,7194884,389638,8518020,9222660,6515332,8467204,9711636,30988312,55494682,32643104,204693063237,24438000069,186513699157,26776448725,24763182517,4913146317,7877087709,20957325787,19898090971]))))
   (.narrow [⟨19,5,true,26664960⟩]
    (.split 1
     (.split 2
      (.split 3
       (.split 4
        (.leaf [1869888,9177092,2779332,8200580,267014,10580484,4487810,318854,2090438,4326148,4854596,1081486,11808788,38598680,62756890,12113952,87531994689,299047798485,25470392981,22216228573,143490527709,96376922557,21578504669,16713793091,10355743235,187645381923,33854031323,22574360927])
        (.narrow [⟨18,6,true,8888320⟩]
         (.leaf [26688,5312,108548,26820,8450,35138,86404,147972,46342,142726,39684,155668,550938,22560,1706106369,5189418561,2095068741,2116334085,551104213,77809373,1019812317,1954750909,505604573,420641283,2858435619,1543616219,755141083,671100383])))
       (.leaf [18496,100420,84100,8452,14854,4742,100740,100868,49796,101124,100372,268312,567322,383008,163595777,2225620565,2232758613,478732765]))
      (.narrow [⟨16,4,true,62218240⟩]
       (.leaf [2160704,10985476,6811780,3774724,7946628,10910212,4817540,1043846,7947012,12732436,24121368,72757274,2707488,152902376961,34180447809,226104456773,173423998549,62959890901,31474068925,100009397693,6652371389,239328194851,21340630491,58867843547,75260200411])))
     (.leaf [1798208,9324548,7372932,991750,7770500,9325060,6064772,7770884,1024142,10381332,35538968,59326490,29958176,50953793861,233684092501,108331872597,18933670357,9538429277,31474069213,35165056445,16525970877,6048391613,50957814235,33421429215])))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok83 : Closed box83.1 box83.2 := closed (t := data83) (by decide +kernel)

private def box84 : ℕ × ℕ := (15290928978655972629713979079015793145243503809624762623587502918714045246464258375680,15526174039933476527635064053368017829296594527397099853523323732347373997498049609728)
private def data84 : Tree :=
  .split 5
   (.split 6
    (.split 0
     (.narrow [⟨2,2,false,3809280⟩,⟨2,4,false,39362560⟩]
      (.leaf [1120320,1036416,10506244,6862980,2865348,9728260,662022,117318,10506628,10506820,5913218,660162,10507076,10829844,61884442,34308128,307589301761,259718481621,274422696405,19685482973,16401650141]))
     (.split 1
      (.split 2
       (.narrow [⟨2,4,false,39362560⟩]
        (.leaf [12352,10368,98308,75908,18692,57668,23110,98692,98884,37506,37570,99140,112660,639002,335904,3586147841,2959967957,1960708565,633549277,633545181]))
       (.split 3
        (.split 4
         (.leaf [12352,10368,106500,106628,106756,106884,107076,53954,107332,106516,604186,376864,2847950337,2423097045,3034450389])
         (.leaf [1916992,9304068,9128068,889222,9128196,176646,49798,9304452,889734,9304644,2390658,2390722,9304900,9304084,27306008,53168154,35872800,29139940885,37382831829,177513645781,83629421013,157253405141,5783138781]))
        (.split 4
         (.leaf [10304,12416,100356,88196,10502,20870,88324,12806,100740,20996,80452,2690,64194,101188,106516,604186,358432,2646623745,693124613,2624423637,2430470613,295526877,358126045])
         (.leaf [1976384,10205188,6977668,829830,6947076,2777606,9724292,45830,9685508,9685764,11569172,66113562,37343264,245244173825,105121859073,27201125893,246032123541,10480010837,64625848021,13766287829,133228431829,1275080173,85794697693,63447441885,17051247059]))))
      (.split 2
       (.narrow [⟨2,4,false,39362560⟩]
        (.leaf [10304,10368,98308,71812,20740,53572,25094,98692,98884,51842,27330,49924,49988,112660,641050,333856,3586147841,3027076821,1893599701,700658141,700654045]))
       (.leaf [1460288,401536,9523204,7141508,7141636,2380294,9523588,4762116,4762180,9523972,10817556,19083288,61818906,33859616,78949402113,83848349313,223416436309,58653159125,175372798421,60293329373,60293325277]))))
    (.leaf [1163328,1028224,271488,10203140,4032644,4032708,8065284,2138694,6171012,4032964,10203652,6171268,10203908,11366420,64950298,31391776,347250640449,294749482645,191544037781,21154632149,54119313885,54119309789]))
   (.leaf [1163328,1028224,271552,6170628,4032580,8065156,4032772,4032836,2138694,10203524,10203652,6171268,10203908,11366420,64950298,31391776,347250640513,294749482581,212683329877,54119313885,54119309789])
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok84 : Closed box84.1 box84.2 := closed (t := data84) (by decide +kernel)

private def box85 : ℕ × ℕ := (15290928978655972629713979079015793145249552886759864055114644482295501114522755563520,15526174039933476527635064053368017829302643604532201285050465295928829865556546797568)
private def data85 : Tree :=
  .narrow [⟨18,6,true,17776640⟩]
   (.split 5
    (.split 0
     (.split 1
      (.split 2
       (.split 3
        (.split 4
         (.leaf [14400,10368,3200,104516,104644,104708,104836,16900,90692,45698,17090,105284,104468,600090,372768,2847950337,2423097045,3034450389])
         (.narrow [⟨18,6,true,8888320⟩]
          (.leaf [24640,3200,75844,12482,28932,25158,35526,117124,11014,97158,76292,92802,33540,43844,12430,116756,659482,204832,1974541825,3176152593,2225293013,1412480733,414429661,1344104941,1381327325,739426595])))
        (.leaf [2236480,16512,13440,7438340,1943682,309442,372996,5917254,4594310,10064260,6001542,6640132,3052162,6640452,10387476,30982168,59357210,23607328,196647331345,99801908757,90071123541,123681648349,77391071709,112216334829,79750502877,26256509403,21139303903]))
       (.narrow [⟨16,4,true,62218240⟩]
        (.leaf [1972288,42112,10098692,8571012,8571140,1526278,428678,10099076,2140934,4078470,8647172,1450564,5560962,1477380,8620868,10098708,57700378,38930464,165653061121,133635784209,56641283797,171004085973,48530082261,186915523029,50007880157])))
      (.split 2
       (.split 3
        (.split 4
         (.leaf [860224,1030272,48256,9242628,3395716,2351300,5746948,3496454,9243012,1307398,2491270,9243140,8067714,9007876,236356,11145236,63684634,32860192,316313454081,81626414609,318774281941,133829626325,103171674589,73721016797])
         (.narrow [⟨18,6,true,8888320⟩]
          (.leaf [24640,3200,77892,33028,45574,14982,10950,110980,13062,84870,66052,57986,66372,12430,118804,675866,253984,2377195009,2773499409,1621640725,1084442325,1006644957,141395677,478732765,1478322669,424839643,1207971295])))
        (.leaf [1022016,1400960,3883012,5206084,3602564,8050948,3195398,11248004,4774790,6928900,3883780,5206852,12535828,68626458,26042400,240748873217,92371175105,135779591825,25721054929,5135239685,362126781973,71956042005,17278595789,137451851245,33363419629,57860354387,104689839583]))
       (.narrow [⟨16,4,true,62218240⟩]
        (.leaf [18496,90116,51332,49412,37382,88452,25350,41862,88580,6786,88836,108564,122904,620570,335904,1504779777,293215873,1364213329,883443221,1286096533,144591253,872427221,144918229,956860885,1166201309,773681629,74856859]))))
     (.split 1
      (.split 2
       (.split 3
        (.split 4
         (.leaf [1900608,11859972,2670724,776388,3447044,2753158,10473860,1385222,12093956,6242946,197314,12094212,12093460,9949208,69103642,13291552,238935940609,293477762773,30484761045,80675228125,202683320797,247573595427,35778018595])
         (.narrow [⟨18,6,true,8888320⟩]
          (.leaf [2537536,10194948,1050692,434370,1706244,5421702,12704132,1958662,7807878,8047108,3938946,8733508,13594644,77678618,1411104,218400628225,255841025553,235432588821,32427814613,144496084701,114633716189,2366147037,152614150637,275184871683,72293190107,19548814811,36238798303])))
        (.leaf [1841216,5025796,3272772,3285124,4153604,2718214,1458822,8307076,7461380,5026564,3273540,10518548,41275416,59207706,29368352,756557393,69408731413,256635323989,23832617429,5875331789,10536103405,27269582317,47110434525,73583987165,22289840467,72746020319]))
       (.narrow [⟨16,4,true,62218240⟩]
        (.leaf [1814592,9517060,7137412,7137540,2380294,9517444,1010438,1921926,9517572,6587140,2931524,11118612,4370456,63533082,40071200,197462662657,27338088065,62970150545,207850845781,50198832853,36722781909,3634252245,143431754197,70294321629,60233210333])))
      (.leaf [1740864,7997444,1755268,2502916,3516934,1786502,8020356,7272964,7998212,10819604,42518552,60592154,28041248,19087302145,1431322257,8557791877,2829600277,197982176917,9472723349,45786411413,57523324629,24494747117,65565372125,114520394205,23769051411,3690999263,88786242015])))
    (.leaf [1355840,729216,10328132,10328196,10328324,10328452,10328580,10328708,10328836,10328084,59017242,36722720,270343882369,229452557909,298314240341]))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok85 : Closed box85.1 box85.2 := closed (t := data85) (by decide +kernel)

private def box86 : ℕ × ℕ := (15290928978655972629713979079015793145243503809623354213064953267848376817498596474880,15526174039933476527523478275548692956096718657651664759936974720214891997368282390528)
private def data86 : Tree :=
  .split 1
   (.split 2
    (.split 3
     (.leaf [1525824,450688,9252868,9252996,5681476,5681604,3572550,9175620,225988,79174,9780036,11982868,38443032,68476954,66999426689,66988633685,286229698261,95580359125,53487692205,114506422709,132679035179,170546209115,30740670815,5236105567])
     (.split 4
      (.leaf [10304,14464,90116,90244,12550,63812,63940,39750,102980,103236,141332,808986,5196760577,4369254101,752749013,1486709165,1293769141,562653483,2367514971,299599195,555575639])
      (.leaf [1929280,91136,9535492,9535620,31110,9535748,9535876,2063110,3398534,9566788,4803202,9558852,9566228,15706136,54665242,36763680,7675190913,7675190849,110419783185,8675403285,30205787861,184627185365,224292405717,31759829461,433818037,622680501,739811679])))
    (.narrow [⟨16,4,true,44441600⟩]
     (.leaf [1828928,231552,263168,8904708,8904836,2042118,3082630,6408452,1708420,4700612,2921222,9329220,9329476,10375188,27904024,59287578,24707104,101020876293,267840067285,189531406805,42580887989,53177307573,76992571739,18687427931])))
   (.split 2
    (.split 3
     (.split 4
      (.leaf [10304,14464,86020,86148,18694,57668,57796,47942,105028,25218,54020,54084,133140,757786,92192,4659889665,3899492053,1222511061,740125101,1562204597,361326891,1436377435,1040500059])
      (.leaf [2078784,77952,611328,8955908,7903364,6748420,1053190,7803268,879366,9220676,3277442,9755460,9994260,30730264,57106458,30081056,20627201665,20627201601,20620781061,85839036117,157112551125,184094196181,46470498741,35999920475,4251239899,31613086047]))
     (.split 4
      (.leaf [12352,10368,88068,106628,106756,106948,21254,33670,107076,107332,106516,608282,378912,1975535105,1099443729,2423097045,3101559253])
      (.leaf [1972288,5120,8988676,8659076,8659204,330246,8989060,2484998,4055942,8989252,5726850,2464516,6525764,9590804,18528280,54806554,34656288,132901252625,36913069781,206034912981,93158879701,109404785109,25868949973,30561620445])))
    (.narrow [⟨16,4,true,44441600⟩]
     (.leaf [2691136,607232,10868740,10868868,475398,13660550,4563332,121606,680838,5321284,5745282,3199682,5370628,10975252,13307928,58800154,20224032,69821603329,158998145,447768700421,337159929557,22280255157,60870140405,78317910517,22414613083,176305304027,3919405467,4053623131])))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok86 : Closed box86.1 box86.2 := closed (t := data86) (by decide +kernel)

private def box87 : ℕ × ℕ := (15290928978655972629713979079015793145243503809623354213064953267848376817498605363200,15526174039933476527523478275548692956096718657651664759936974720214891997368291278848)
private def data87 : Tree :=
  .narrow [⟨14,2,true,26664960⟩]
   (.split 1
    (.split 3
     (.split 4
      (.leaf [1560640,270464,8464388,8419460,7534916,45638,7272900,887622,8464964,5624580,4080452,11218964,36921368,64108570,15087648,53846089345,53835296341,275962042069,91688045013,91746410925,57467769269,28414140747,120747551067,40552458583])
      (.split 5
       (.leaf [1996864,263168,10639364,8837252,4168070,4937988,1802758,6740420,1712966,8452676,11205380,11937812,12701720,68216858,17700896,170619117057,136588574213,366426592981,55316484565,83082383789,56118598069,210945745243,18523660639])
       (.split 6
        (.leaf [2107456,9959428,9959556,61702,348550,6076740,6076868,3738438,9916996,215682,260868,9700164,12599316,11085848,71997466,14465056,219877023233,36668022401,36662625873,48139091461,114095462101,237311176405,60079811029,8528163317,86579028397,125851701685,213757323611])
        (.leaf [2189376,160768,10610692,10610820,8059270,7110916,7111044,6203908,909892,2431684,11590,7277316,10610708,15009816,60631066,29941792,23980852865,11422494341,252683232901,35111923269,253018777157,57116442325,7195230677,94528946645,109261828571,5458403675]))))
     (.split 4
      (.leaf [1749056,8679428,7473284,2539782,3232134,7164164,1206790,8370564,1477382,619398,9624132,2105986,2187970,9169668,408388,9623572,22310936,54992922,32268320,85652946437,20285236757,99193700053,132349380309,135775814101,88735254997,41139343805,39558284635])
      (.leaf [1761344,9353220,9353348,3578246,9343236,9343364,2822,3562374,9343556,3218050,6435588,2908996,9353236,18327576,53442586,39335968,558906885,116720674325,55103176405,166913978069,47192113621,142156685781,308101589,344142299])))
    (.split 3
     (.split 4
      (.leaf [16448,104452,77956,12550,82310,30980,27142,57796,23302,80452,25218,25282,80644,104468,210968,593946,219168,2702714373,2221391573,748898005,417235413,822643157,877225405,815624667,765288795])
      (.leaf [2938944,515072,11659268,11659396,235782,12577158,5136772,6216260,5810818,3144386,6394628,11659284,66621466,20408352,167129456129,412133893637,230592855765,151478939349,120835621333,50704349451,172552481243]))
     (.leaf [2820160,11171844,11171972,1577222,11950470,4944132,4944260,2632454,129926,4944452,2984578,512706,4944644,11171860,10131480,63834138,19064864,61232662017,387370722821,246371333653,123953266389,152640799189,204026538459])))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok87 : Closed box87.1 box87.2 := closed (t := data87) (by decide +kernel)

private def box88 : ℕ × ℕ := (15290928978655972629825564856809137429977137657315524544184095043736653951981924024320,15526174039933476527635064053342037240830352505343835091056116496103169131851618828288)
private def data88 : Tree :=
  .split 0
   (.split 1
    (.split 2
     (.split 3
      (.split 4
       (.leaf [1075264,1157248,380032,7704580,7704772,2402566,7704900,7704964,2403078,11549252,4311746,10105604,11796500,67409946,27392032,381744596481,322398160597,185167907285,47275805109,78737398197,66048022879,32960770399])
       (.narrow [⟨18,6,true,26664960⟩]
        (.split 5
         (.leaf [1927232,519296,7700484,7700676,6117700,6117764,1583942,9695812,3648194,7701252,10162196,41302040,58069018,23582752,121608060629,181137524437,87256105429,43973493173,73293193653,20430664027,43833837019,45986763103,4370674015])
         (.leaf [2070592,21504,468096,9148420,9148612,9148676,9148804,10893828,5218948,861446,9149188,11118612,2117656,63531034,35272736,325168148033,325157140117,73831526869,44711840213,23836617181,57195452853,33581519325,17398383063]))))
      (.split 4
       (.leaf [8256,12416,3200,100356,100484,14598,35206,98564,2372,100740,15110,35718,100932,58050,101124,100372,567322,354336,1975535105,1159210517,2288879317,2900232661])
       (.narrow [⟨18,6,true,26664960⟩]
        (.leaf [18496,3072,5248,96260,96388,96516,96644,13062,19334,96772,49796,97028,96276,172056,550938,370720,431037953,629681745,2225620629,1024799125,815679957,755534293]))))
     (.narrow [⟨16,4,true,44441600⟩]
      (.split 3
       (.split 5
        (.leaf [1857600,260224,232448,488576,9299972,7639172,1663172,6109574,6117636,6117764,10154564,3977922,6118148,10301460,27600920,58859546,23584800,12904285701,187322875397,146704973525,178922931925,37862578645,58810747317,73502906805,104289106395])
        (.leaf [2482240,349184,10848260,10848388,909574,8726918,1546500,7936388,7936516,1542852,765190,7936772,10848276,10254360,61988890,30599200,76265047553,3305926273,285965563525,289257563717,52748969685,54771206613,62445738453,39728459253,95363627483]))
       (.leaf [2428992,17408,10229764,10229892,1278214,9812358,6717700,6717828,1813254,4141958,6717956,6718212,10520596,10405912,60112922,25899040,79083619841,49816813061,136051703365,135712482837,272003253909,71470952149,6048768469,62441079253,80195104245,124557260251]))))
    (.split 2
     (.split 3
      (.split 4
       (.leaf [1132608,974976,404608,10686468,10686596,858374,1962374,4503812,10686852,10687044,5069506,335174,10687236,10686484,61069338,37998624,204107433473,33444994625,12578735633,64308651525,33431242373,210930337493,305359882709])
       (.narrow [⟨18,6,true,26664960⟩]
        (.leaf [2107456,392192,472192,9545732,9545860,6306052,8933764,7991812,942660,5835396,8934148,9545748,30398488,54548506,34441248,229053580933,136450486661,5638547157,77185567189,18818699733,20081142235])))
      (.leaf [14400,6272,5248,102404,102532,102660,84356,20932,2950,98820,4676,100996,103172,104468,593946,360480,2713732673,92810833,90884453,2356162197,2901021077,90490331]))
     (.narrow [⟨16,4,true,44441600⟩]
      (.leaf [3004480,523264,11137028,11137156,469254,13040006,5902596,7491972,5902916,1475202,1929922,5903108,11137044,63645722,22753312,178537963009,6538937857,106117473797,200733640325,120545879621,63385262533,200740972053,164282511061,77309423093,171607683547]))))
   (.narrow [⟨14,2,true,26664960⟩]
    (.split 1
     (.split 3
      (.split 4
       (.leaf [1781824,214144,9838596,9838724,1790214,3406214,6318340,9838980,9839172,3795650,306502,9839364,9838612,14436376,56217626,37928992,41632276033,83908115973,41622189701,27737996821,31208816341,147784419029,66382442965,201411037653])
       (.narrow [⟨18,6,true,26664960⟩]
        (.leaf [2347072,97280,74880,11022340,10193028,5929350,6443268,7272836,5169668,2103876,612996,3185348,7910148,11022356,22501400,62986266,18393120,351061161605,4443879061,194302197333,18132572629,89491962325,27195869661,95190335779,102014071259,20900426075])))
      (.leaf [1478720,156800,9420804,9420932,1214726,2281862,9314564,9421188,4870,9290244,8524420,9421572,9420820,19357720,53694490,35911712,1039233729,75586616901,3489672677,202746906261,228255412629,219686485,1073753813,23765508565,3499358491]))
     (.leaf [2248768,11145220,11145348,9945478,6793476,5634436,5532228,385668,6793988,11145236,19060760,61536282,21329952,32644285969,325899003397,261467162245,21895655813,4527337925,16473135749,77913403093,127573962229,41351573771,142621927899])))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok88 : Closed box88.1 box88.2 := closed (t := data88) (by decide +kernel)

private def box89 : ℕ × ℕ := (15290928978655972629713979079041773733709745831675210565009610853226913254179365355520,15526174039933476527523478275574673544562960679703521111881632305593428434049051271168)
private def data89 : Tree :=
  .split 1
   (.split 2
    (.split 3
     (.split 4
      (.leaf [995392,1300608,7469060,7469252,3395846,7469380,7469444,3396358,10865220,4418178,10865476,11767828,67242010,26552352,365638469121,308775061205,221540911573,107518714301,3793580469,66389371223,44926994775])
      (.split 5
       (.split 6
        (.leaf [20544,92164,92292,57668,57732,35654,33284,59972,17026,92996,122900,221208,700442,102432,2041650689,227909249,218918481,223362565,1550302933,2023966421,819888597,554061229,480076205,1369264565,2163075419])
        (.leaf [1427520,203776,9562116,9562244,8196356,8196484,9769476,3562116,9837316,10522644,22106136,39653402,31598624,11022944,11023072,45388580481,20621805121,71492976193,66053482117,45380286021,26123708053,23835423189,201478146517,1757800925,19731933629,31836688821,44784197979,8930290015,1075355999]))
       (.leaf [16448,3264,94212,92292,78084,82308,94724,66180,10948,82692,98324,299032,561178,313376,1830105413,2359838293,345917909,136145397,212511197,102592949,366709171,75706843])))
     (.split 4
      (.leaf [761920,1382528,9875460,9875588,1698054,3881350,9875716,9875844,1698566,3881862,4295172,5581380,5149314,537282,2149124,7727940,9875476,56430618,35112992,186659128833,127189657109,224754763477,285227223509])
      (.leaf [18496,96260,88196,8582,86276,6662,92548,21254,37766,92676,33412,68356,25412,96276,192536,550938,354336,965226129,286795413,2158511701,756363605,201338581,478732757,956860885,291021277,87245267,87244243])))
    (.narrow [⟨16,4,true,44441600⟩]
     (.split 3
      (.split 5
       (.split 6
        (.leaf [22592,94212,94340,18694,45446,6404,35140,39364,49990,88644,29314,95044,118804,129048,675866,151584,1840324097,160800385,151809617,1632648709,2489827029,1017333461,819888597,545262069,673016253,907899317,1822257499])
        (.leaf [2179136,175104,10379268,10379396,426246,6904198,7637252,7637380,7213572,574020,4971204,9310980,10506260,9949208,60037146,29444128,5458806401,91562192529,226242340485,49066972741,274154403397,75240813013,66946691541,4167279069,4934431157,35099867611,54779537755]))
       (.leaf [1923136,107712,10106884,9810052,868614,3948934,7358724,7358852,8903172,5518020,7359236,10186772,23001112,58206234,28366880,129407925765,258715698757,122022080837,9463752405,52019743189,29259476469,12349901277,10479297013,50701060531,39461943771]))
      (.leaf [24640,28676,75844,104580,22790,113030,69892,70020,19206,43910,70148,70404,104468,57368,593946,270368,700466689,2303737349,1427645973,2628273749,671100629,545841621,1073753589,1142782427]))))
   (.split 2
    (.split 3
     (.split 4
      (.leaf [995392,1204352,10901508,10901636,1106182,2527622,958724,10901892,10902084,4493954,10902276,10901524,62300186,38764576,191356749313,45256154753,7277135377,82830697989,16728273221,37994645077,209856595669,294689573333])
      (.leaf [16448,96260,96388,47364,96644,47620,47684,47748,25284,97028,96276,274456,548890,368672,2091402837,1830105429,478732757,352881109]))
     (.leaf [14400,8320,3264,102404,102532,102660,102788,51716,51780,103044,103172,102420,589850,366624,2713732737,2289053269,2968129877]))
    (.narrow [⟨16,4,true,44441600⟩]
     (.leaf [28736,112644,112772,10502,135558,57604,74116,64068,27266,58116,112660,641050,221216,1102126593,633357825,1293428229,957884037,2225620549,705583557,2232952341,1409298133,285216181,536882677,1822257627])))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok89 : Closed box89.1 box89.2 := closed (t := data89) (by decide +kernel)

private def box90 : ℕ × ℕ := (15290928978655972629713979079041773733709745831675210565009610853226913254179374243840,15526174039933476527523478275574673544562960679703521111881632305593428434049060159488)
private def data90 : Tree :=
  .narrow [⟨14,2,true,26664960⟩,⟨19,5,true,26664960⟩]
   (.split 1
    (.split 3
     (.split 4
      (.leaf [1810496,3264,9762820,9762948,1673478,3342726,8739076,8739204,289542,9603652,3023490,244418,9763588,10170388,13658136,58120218,33695776,40826969729,40821573185,150345891333,42015145685,164226090709,90073274837,140341971413,3694350837,13094822333,15196168629,33573136731])
      (.leaf [2015296,10960900,10109060,416006,5765510,5497092,7616900,8350212,3664580,7617284,11075604,21565464,63285274,19503136,6061833733,182893690501,68599952965,274355730005,63632382421,4666358229,57378090485,3573549533,10016411069,18127987133,97874690339,109597372891]))
     (.leaf [18496,5312,98308,98436,4358,6534,53508,45380,88452,8644,39428,57924,80516,99076,98324,139288,557082,374816,1035017729,223362693,2158511701,2098540885,547244501]))
    (.leaf [20544,110596,110724,65926,82180,82308,82500,41604,82692,110612,8216,630810,313376,2042643969,2165843461,3299362373,487928133,747168213,603991541,955115995]))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok90 : Closed box90.1 box90.2 := closed (t := data90) (by decide +kernel)

private def box91 : ℕ × ℕ := (15290928978655972629825564856835118018443379679367380896128752629115190388662692904960,15526174039933476527635064053368017829296594527395691443000774081481705568532387708928)
private def data91 : Tree :=
  .leaf [1232960,508032,8583172,11008132,6158596,11008388,11008516,6158980,11008772,11008020,62898202,39137312,129139490433,173498449489,115441940037,158929129925,129132148373,88806009237,27401398613]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok91 : Closed box91.1 box91.2 := closed (t := data91) (by decide +kernel)

private def box92 : ℕ × ℕ := (15290928978655972629713979079015793145243503809624762623587830839842615714627897425920,15526174039933476527635064053368017829296594527397099853523651653475944465661688659968)
private def data92 : Tree :=
  .split 5
   (.split 6
    (.split 0
     (.split 1
      (.split 2
       (.split 3
        (.split 4
         (.leaf [12352,10368,102404,98436,10502,10630,98564,4614,102788,11014,11142,109124,109380,108564,618522,362528,2915059201,350238229,2557314773,2900232661,232491445,232491351])
         (.leaf [2086976,10342404,3031172,10342660,10342788,2646790,5041030,7686660,2656836,3467906,2140866,10343236,10342420,59097114,39872544,143507136001,165176950289,81137811157,146039588565,78059385301,217450056149]))
        (.leaf [1607744,635008,10676228,10215556,39174,1952134,10215684,463366,10428804,39686,1952646,5089796,5339716,250886,10677060,10676244,61011994,37961760,160755107329,88009098881,239455454741,61605949141,273150413269,15189189085]))
       (.narrow [⟨16,4,true,44441600⟩]
        (.leaf [18496,92164,92292,24838,70022,92420,92548,25350,70534,92676,27266,27330,92932,92180,530458,358432,1102126593,230704641,2296395285,1276470997,614680277,144591317,2701691349])))
      (.leaf [1564736,149632,8908804,6680708,6680836,2226694,8909188,5046788,3863108,5046980,8909572,9893908,31713304,56537114,31672352,32102817409,206102349333,160072806741,48855264981,4787386837,55253180893,50023191005]))
     (.narrow [⟨14,2,true,26664960⟩]
      (.split 1
       (.split 3
        (.split 4
         (.leaf [2086976,10342404,10342532,2646278,5040518,3031300,10342788,10342980,2140802,3467970,7686916,2657092,10342420,59097114,39872544,143507136001,165176950277,81137811157,146039588565,78059385301,217450056149])
         (.leaf [22592,110596,82052,92550,82180,29190,110980,93062,74244,74500,118804,36888,679962,2108759553,1088435733,2430613141,2430613077,875609813,548647381,1216553453,2590000171,1216557531]))
        (.leaf [1935424,10520580,10520708,1923334,4317574,7033092,10520964,654214,10521092,10521348,10520596,60114970,40558624,120758224385,43712650817,88672845317,31361875525,21418755605,173360361877,3087019733,238650148565,75707769301,27331473877]))
       (.leaf [24640,114692,114820,106886,67844,67972,6918,11142,33284,33348,68356,114708,657434,256032,1638997505,499140097,3172476421,689254677,2561164885,1207971541,1006644725,1626204635]))))
    (.leaf [1351744,727168,451712,10305540,10305668,10305796,10305924,10306052,10306180,10306308,10305556,58888218,36640800,269739902465,228915687061,297643151765]))
   (.narrow [⟨0,6,true,30474240⟩]
    (.leaf [1351744,727168,451776,10305540,10305668,10305796,10305924,10306052,10306180,10306308,10305556,58888218,36640800,269739902465,228915686997,297643151701]))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok92 : Closed box92.1 box92.2 := closed (t := data92) (by decide +kernel)

private def box93 : ℕ × ℕ := (15290928978655972629713979079015793145243503809623354213064625346719729999247542435840,15526174039933476527523478275548692956096718657651664759936646799086245179117237239808)
private def data93 : Tree :=
  .split 0
   (.split 1
    (.split 2
     (.leaf [18496,3264,98372,2374,102724,102852,102980,49860,9670,99140,3654,145428,360472,417818,2846957057,96486913,2225293013,487098837,2348987053,471136757,3374799277,2116504145,625561155,1760422227,1484992859])
     (.split 3
      (.leaf [16448,4992,10244,92228,10436,72004,98756,4934,105028,58052,105220,141332,383000,464922,2108759553,2363043541,489873877,1296648869,840467085,2831937965,153573813,427999653,499901017,1633198419,1611221587,1820537179])
      (.split 4
       (.leaf [16448,4992,88132,24902,106820,106948,107076,64196,70404,19268,26182,139284,421912,352282,1706106369,425641605,1151551189,1225296341,2550313645,141582837,3509017005,2988919377,1897752915,1075673435])
       (.leaf [1339456,36032,7729156,2896068,913734,5024068,2144838,8647044,10699268,1231556,8538884,553796,12265492,49080344,62951450,361596546773,40332604077,67250446781,199466899885,557845025,151007747,40333036115,83904065827,169525588315,44710095191]))))
    (.split 2
     (.leaf [1448000,671872,345280,9232388,251972,9038020,9455940,9456068,9456196,3140226,3826436,6177604,11315220,38770712,64659482,298376709845,175305689557,26924020149,74644412845,14652318035,235288487211,60950440283,16987140439])
     (.split 3
      (.leaf [1931328,107392,412864,10090500,6281412,7338308,8257988,8258116,2362052,10285828,12156948,37185560,69462042,77401300609,77394112085,320928575189,192481587629,94720176467,78073387299,157855639899,6390933847])
      (.split 4
       (.leaf [1521728,315520,625856,8456196,7868612,1057030,8925508,590406,9515460,2816516,6697540,3920514,8944388,572998,9865236,30550040,56371226,28985376,232811042517,218926451157,65450498477,30813286747,15982227799])
       (.leaf [1697856,302272,9093124,8071300,125190,203142,8071492,9093508,1765892,7723588,3672706,9493252,664388,10158100,28602392,58040346,30746656,6669479429,254356827861,106049382869,72162140629,33580213693,58671132963,34831114591])))))
   (.narrow [⟨14,2,true,8888320⟩,⟨19,5,true,8888320⟩]
    (.leaf [1937472,1008832,11069444,9234628,6039876,1835590,7875012,7875140,2390658,11070212,12429332,26978328,71018522,169209830913,407297928917,59800451573,18528500157,18533743085,67662674349,183783308331,190873200987]))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok93 : Closed box93.1 box93.2 := closed (t := data93) (by decide +kernel)

private def box94 : ℕ × ℕ := (15290928978655972629825564856809137429977137657315524544183767122608007133730869985280,15526174039933476527635064053342037240830352505343835091055788574974484138556839518208)
private def data94 : Tree :=
  .split 2
   (.split 3
    (.leaf [2752576,1365120,1307840,9699396,9529540,8714692,7959108,3582660,1072454,9030404,12912660,58648600,40149018,192546031317,91352500693,192872088229,105307173293,155510593957,5570047571,35127505227,187300851291,27212962139,255573139803])
    (.split 4
     (.leaf [12352,12416,3264,36868,43076,49348,16710,94532,94660,94788,15042,99076,143380,821274,5330978305,4503471829,685640149,3106363821,100981075,899506515,1629317467,756902231])
     (.narrow [⟨18,6,true,26664960⟩]
      (.leaf [16448,104452,32964,10566,74052,100740,14788,86532,31300,105220,15942,5830,141332,229400,614426,2645630465,153601665,2896381653,1156825557,554207701,1073854125,2502384045,1007862051,277434659,1074954835,2163075419]))))
   (.split 3
    (.split 4
     (.leaf [1505344,112768,523456,8198148,7413956,29126,6558020,6711748,3953156,3646020,1495748,10171140,30406,13025300,38410264,65552410,167062347265,377833297621,49950575269,158188958125,81959279029,8883716517,1900026371,49011051091,81967014219,186715564379,64652927319])
     (.narrow [⟨18,6,true,26664960⟩]
      (.leaf [1681472,9007108,6002884,6003012,9007556,7922180,1499716,2181828,9792260,667206,2967238,12421140,30255128,70977562,78066992769,90619002497,71492126293,335558553301,13563355581,196709446061,98390593827,196711672155,46864572759])))
    (.split 4
     (.split 5
      (.leaf [18496,69636,61636,26950,88388,8774,82308,14788,96836,2756,13638,97028,118804,167960,682010,180256,1437670913,1033215553,1017026197,2426619605,1223934421,1623978413,756902235,302307671,563962199,278753631])
      (.split 6
       (.leaf [1916992,7438340,4356292,889158,8327492,3860868,4467140,9103876,4369092,8428292,720390,1361542,12580884,26996760,71895066,389152,67808337409,49948378753,38810959489,98941453889,98930661013,44240531029,269184354005,25453615541,269595662765,101025931603,139395428699,32432286039])
       (.leaf [28736,5248,77828,80324,10756,55940,91398,13702,137988,11782,155270,137236,509978,43360,147936,5319960193,1166552641,1077427873,291423761,1558197905,1166552645,1073753821,1568680413,307589533,2568122723,429744471,1553822047])))
     (.narrow [⟨18,6,true,26664960⟩]
      (.split 5
       (.leaf [1998912,33920,8507396,5732548,1474886,7205188,9982340,9982532,47810,118086,10453764,13342740,19327000,76249114,248935161345,18213084737,18204257941,136644040405,268449689301,33638918613,236102349229,91008618787,187853302107,69950021975,13296152927])
       (.leaf [1919040,7950340,3254468,4149572,6754692,2091460,5937668,6988420,4312326,12854020,7636614,12859412,51124250,13701152,12040544,12040672,89209716353,262689795649,262682453649,1704304133,161016200837,26253799125,12094177749,73241550317,79753548253,1081106925,153898614051,160734327135])))))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok94 : Closed box94.1 box94.2 := closed (t := data94) (by decide +kernel)

private def box95 : ℕ × ℕ := (15290928978655972629825564856809137429977137657315524544183767122608045308774586368000,15526174039933476527635064053342037240830352505343835091055788574974522313600555900928)
private def data95 : Tree :=
  .split 2
   (.split 3
    (.split 4
     (.leaf [12352,10368,5312,83972,84164,22854,84292,100804,74308,37570,34118,99076,9798,135188,776218,967908865,3854583297,4033709781,1222511061,1758196141,690444709,1109229899,503634267,1235050843,891119959])
     (.narrow [⟨18,6,true,26664960⟩]
      (.leaf [1493056,10317828,5994692,2464068,10299844,8169988,2130500,1231556,12008196,106054,3421894,13959188,18434072,58728474,10863200,240680771073,112093838977,283948304085,3438526933,124839823829,4972855005,200601760173,956314115,137507291427,115695893083,200610980187,55440519519])))
    (.split 4
     (.leaf [14400,10368,3200,5312,83972,106692,106820,20868,84420,107076,62146,107268,106516,606234,376864,2915059201,2423097045,3101559253])
     (.narrow [⟨18,6,true,26664960⟩]
      (.leaf [20544,3200,98308,32900,4486,33092,59780,39364,98884,58050,109316,30406,6286,116756,280600,612378,122912,16992,699473409,760233601,3299034837,1823715805,573434333,285225475,1007862051,1149849891,612577631]))))
   (.split 3
    (.split 4
     (.leaf [1577024,269504,8245252,8245380,1777926,1350022,8245572,7018884,1225156,951110,9196100,4119234,9700100,9865236,27121688,56377370,31784992,44250443269,39869464277,200263550677,105308389845,112894446037,31145877949,25729786199,22022025567])
     (.narrow [⟨18,6,true,26664960⟩]
      (.leaf [1966144,8517636,5568644,299270,715142,5314884,8515972,8516164,3986114,11301636,3364550,11300884,30474264,62844954,14465056,868960,86793797249,22499829381,333411069653,70882935253,1613807325,95058188765,1627402755,166515077411,8321710683,91276652895])))
    (.split 4
     (.leaf [1753152,9811972,9580676,1997062,3275142,6424836,3156292,9804164,9818692,3773122,292166,9818884,9818132,13152280,54818842,37797920,41699384897,107332775429,41689298581,169527690965,79669998037,183291644373,12372806357,477340125,5598003745,3711965699,487746867])
     (.narrow [⟨18,6,true,26664960⟩]
      (.leaf [20544,3200,96260,57476,2310,10630,57604,43396,51652,96772,45700,97028,11910,120852,227352,686106,114720,1571888641,353904261,3839899285,415832533,427061725,640543197,970861021,2299687203,84300127]))))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok95 : Closed box95.1 box95.2 := closed (t := data95) (by decide +kernel)

private def box96 : ℕ × ℕ := (15290928978655972629825564856809137429977137657315524544183767122608007133730878873600,15526174039933476527635064053342037240830352505343835091055788574974522313600564789248)
private def data96 : Tree :=
  .narrow [⟨14,2,true,8888320⟩,⟨19,5,true,8888320⟩]
   (.split 1
    (.split 3
     (.leaf [20544,7040,7296,9408,104516,61636,29126,41284,80324,80452,105220,30406,122900,452632,561178,4040765141,135430821,840467085,1219656109,755136933,808992259,680687907,2706940251])
     (.split 4
      (.leaf [16448,4992,114692,16580,27078,59716,115140,107076,6850,7494,117508,28358,143380,294936,479258,1907432961,558057041,3097708245,1359514069,671200941,806522541,543669981,2164423085,1956649475,1343406371,303923531,2166188379,77427039])
      (.narrow [⟨18,6,true,26664960⟩]
       (.leaf [18496,92164,2244,16710,18756,108996,109060,35522,135940,11782,36486,36550,151572,32792,677914,2846957057,2303737473,3906547413,881006301,485736925,806425085,1359116717,957508129,679492099,2388673571,820898139,1350775135]))))
    (.split 3
     (.split 4
      (.leaf [14400,3264,112644,6340,14662,59846,80196,123332,100932,39618,27974,127748,28294,34502,151572,489498,2444303873,2176861697,4037232341,1762167253,1979966093,208504541,1890744749,2090867203,1410515235,907903307,1436377435,751098207])
      (.narrow [⟨18,6,true,26664960⟩]
       (.leaf [22592,2944,5248,126980,39108,18822,39236,117188,117316,37570,127748,26118,32390,36550,137236,657434,2511412737,1632648833,603991717,3772329685,1962131933,1286764973,746600963,2922838275,1297654107])))
     (.split 4
      (.leaf [22592,5312,114692,8324,20742,29062,28996,125380,125508,86722,115460,11782,11910,137236,59416,593946,71712,3048283649,562572805,3768796885,335656621,1152627165,1155402205,441807325,352483757,426627617,899840477,748689923,3155345699])
      (.narrow [⟨18,6,true,26664960⟩]
       (.leaf [2914368,232320,44160,11911172,1079558,2414982,127300,10676676,10549764,15551236,736774,8691334,15585300,62609434,293830991361,205643595393,30825956881,110009788037,151666044581,57258555029,119266684629,98258077405,129403226589,159687834077,4172446189,317126539523,151666044435,73252927755,119261049183])))))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok96 : Closed box96.1 box96.2 := closed (t := data96) (by decide +kernel)

private def box97 : ℕ × ℕ := (15290928978655972629713979079015793145249552886758455644591766910301185867306039623680,15526174039933476527523478275548692956102767734786766191463788362667701047175725539328)
private def data97 : Tree :=
  .split 1
   (.split 2
    (.split 3
     (.leaf [3594304,1832064,1709248,10956868,10932420,10195268,10957252,2738692,8217156,785092,10957636,10956820,38238232,58126362,333347319509,25703908005,738209363,421882025003,24964509275])
     (.split 4
      (.leaf [1660992,31872,8169476,2453572,5130436,5130564,614982,11030916,12009988,62082,5913348,5004100,14221332,17979416,69406746,291012419073,398841966293,69209350613,34024370861,32085402045,23770528289,222216804781,34060323417,139288844577,30682745347,222210818395,9671045471])
      (.narrow [⟨18,6,true,8888320⟩]
       (.leaf [20544,5248,3264,102468,67780,67908,115076,115204,72452,31556,135188,157720,765978,2444303873,351334101,4111396565,2233948589,1641580833,2226293083]))))
    (.narrow [⟨16,4,true,62218240⟩]
     (.split 3
      (.leaf [1646656,265344,265408,10170372,6047940,6048068,10170756,10170884,10171140,12097556,40095768,69124122,319455784661,76991622869,198185841069,142176437283,198185845083])
      (.split 5
       (.leaf [1884224,113536,66688,10119172,6019268,6019396,10119556,10119748,1092356,9028420,12036116,41011224,68784154,162620567253,231811772117,197246316973,141438239779,197246320987])
       (.split 6
        (.leaf [1853504,105344,76992,5806084,3590212,5382340,5513540,9951620,11219460,9397060,12163092,41484312,69500954,88664796885,309926489813,41547751869,180676417965,145395751201,176369463643])
        (.leaf [1495104,179072,31936,9562116,9416836,9416964,9564548,2950,9564676,1960644,9562884,9564180,24504344,53827610,44261408,295392,22907111041,24319110785,17068639809,17134796433,44112559697,244428238549,4702617309,4711610913,97442269,709040417]))))))
   (.split 2
    (.split 3
     (.split 4
      (.leaf [1660992,31936,11030532,5130436,5130564,614982,8169860,2453956,5913092,5003844,62146,12010244,14221332,17979416,69406746,291012419073,398841966293,69209350613,34060327565,9671041469,222210814381,30682741281,23770532355,139288848643,34024374875,222216808795,32085406047])
      (.narrow [⟨18,6,true,8888320⟩]
       (.leaf [1953856,439424,103616,7237636,4055108,6985924,6080836,10387844,10584580,1127106,10167044,13264916,18237464,75794458,224977296897,128327937749,306369720021,6449815997,199259582893,163647597603,36921575899,192015403355])))
     (.split 4
      (.leaf [1517632,9154564,3375236,3375364,1389254,9154948,9703940,498244,2693762,2015938,9478916,498500,11341844,37584920,64808986,14209056,326096203477,119671079389,60826412477,10879001021,199353189411,69819001183])
      (.narrow [⟨18,6,true,8888320⟩]
       (.leaf [1456192,162944,4640772,4868164,4120708,4640964,8761604,561798,9507204,9507332,187074,7002884,2507588,9506836,30965784,54327322,41826336,293216382677,12764917469,11697054173,18625342499]))))
    (.narrow [⟨16,4,true,62218240⟩]
     (.split 3
      (.split 5
       (.leaf [1642560,3200,10371076,5988484,5316932,7391620,1890756,9284164,10803972,467780,12204052,40910872,69736474,83163672277,316771593941,174221975981,143650924803,196245678427,29468160351])
       (.split 6
        (.leaf [2066496,355328,244928,10235908,1939588,4149444,5179716,3991940,5337540,10078724,10236740,12019732,41885720,68679706,144499371733,249394294485,24636318141,169731682733,143115961379,199528022363])
        (.leaf [1495104,179200,31872,9564164,9416836,2438,9416964,9562500,9562628,1960644,9564932,9564180,24504344,53827610,44261408,295520,17068639873,22907110977,24319110801,19819150981,41428205125,244428238549,4702617309,97446365,4711614979,709044483])))
      (.leaf [1521728,9369604,9369732,950662,9369860,9369988,951174,4209156,5159492,4209412,5159748,9369620,28356632,53536794,43450400,4253560337,4253560325,26932690453,27390809813,279660392149]))))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok97 : Closed box97.1 box97.2 := closed (t := data97) (by decide +kernel)

private def box98 : ℕ × ℕ := (15290928978655972629713979079015793145249552886758455644591766910301185867306048512000,15526174039933476527523478275548692956102767734786766191463788362667701047175734427648)
private def data98 : Tree :=
  .narrow [⟨14,2,true,8888320⟩,⟨19,5,true,8888320⟩]
   (.split 1
    (.split 3
     (.leaf [28736,11136,11392,3264,112708,112836,112964,113092,113220,74500,112660,344088,639002,3710371541,3857378347,1300186283])
     (.split 4
      (.leaf [1953856,103552,439488,10387460,6080708,6986052,7238020,4055492,10166788,1127042,10584836,13264916,18237464,75794458,224977296897,128327937749,306369720021,36921571821,192015399341,163647597603,199259586907,6449819999])
      (.narrow [⟨18,6,true,8888320⟩]
       (.leaf [18496,5248,7360,98372,98500,98628,98692,17350,94724,4738,94980,98324,106520,563226,493600,1035017729,559859217,3242514133,159335659]))))
    (.split 3
     (.split 4
      (.leaf [20544,3200,5312,114692,67780,67908,102852,72196,31300,115460,135188,157720,765978,2444303873,351334101,4111396565,2226289069,1641584899,2233952603])
      (.narrow [⟨18,6,true,8888320⟩]
       (.leaf [18496,7296,5312,98308,98500,16838,98628,98756,94724,4802,94980,98324,106520,563226,493600,1035017729,559859205,3242514133,159335659])))
     (.split 4
      (.leaf [1456192,163008,9506820,8761476,4120836,4641092,561798,4641156,4868548,7002628,2507332,187010,9507588,9506836,30965784,54327322,41826336,293216382677,12764917469,11697054173,18625342499])
      (.narrow [⟨18,6,true,8888320⟩]
       (.leaf [1493056,204992,9451524,8446084,8446212,1006214,9451908,9452036,9452292,9451540,27240472,54013978,46719008,276778243797,6320428765,26727083741,16943954979])))))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok98 : Closed box98.1 box98.2 := closed (t := data98) (by decide +kernel)

private def box99 : ℕ × ℕ := (15290928978655972629713979079015793145243503809624762623587502918713968896376843386880,15526174039933476527523478275548692956096718657653073170459524371080445901202812919808)
private def data99 : Tree :=
  .split 2
   (.split 3
    (.leaf [1556544,708736,449728,4104196,4800580,8904900,8905028,8905156,8905284,3418754,9591620,11294740,41293848,64540698,314683856597,134167955925,33287371253,477127101,24038338997,77871628717,213947868459,77854880091,22490067287])
    (.split 4
     (.leaf [14400,8320,2624,5312,86084,86212,16710,102724,102852,12804,90692,45698,12994,103236,112660,645146,301088,3451930113,2892859093,2296252885,361326013,153573869,433990061,538802519])
     (.leaf [1777728,195776,9711620,194822,8350020,647750,19142,9906564,9906692,5231298,9847620,60998,694414,10063892,30664728,57503770,33347616,236032575189,96450019797,89205017045,74504018397,4985412077,6406678957,34768397603,4497908063])))
   (.split 3
    (.split 4
     (.leaf [1392704,469120,689344,7221252,6131908,1251654,7383364,1090118,8473028,8473092,3023490,8409860,1266500,11431956,44994584,65320986,342936688341,76722768341,54053801453,34367103421,85320712621,178514388267,58185316699,80406737239])
     (.split 5
      (.leaf [2086976,1042436,6502468,4774084,1665350,7412036,553542,9707908,4286980,7172676,9210692,13168660,22513688,75249690,256854007297,363608020693,67928403669,14094236093,27796435381,261005728173,72620786979,174558753115,54575098199])
      (.split 6
       (.leaf [1923136,384192,8032260,5679300,1317190,7059780,9410948,9349636,3259010,9173828,177734,11429908,40503320,65308698,5156896,86782154453,252679106261,84775872981,57140809197,12690940349,118673818029,134973911331,88115552603,37388235095])
       (.leaf [178092096,709504,41899200,980072452,965847172,970058052,981234052,980072964,209652418,994865924,995078164,1805707288,5686163482,4066721824,5391884666497,999341082177,999336453777,5391880037969,15526119681749,4263105167829,19214294507989,451204058605,21957964269,466147165475,484728938847]))))
    (.split 4
     (.split 5
      (.leaf [2089024,32896,211840,5892164,3422404,3705158,7127364,2470470,9597316,9597508,4170434,8796996,802374,11227156,22349848,64151578,20344864,182967148033,316762429141,134367920597,53428258237,41224198637,100420207021,26182055259,89146349911])
      (.leaf [1898560,593088,7829508,7829636,1118470,8948036,8948100,8948228,4588162,4625156,4361028,9754644,32819224,55740442,30185504,19466567381,229590124245,125842299349,75380591061,19822896573,7669766637,29022366125,27055190359,10830305623]))
     (.split 5
      (.leaf [1843264,314240,8128516,6967428,1161478,8128772,1161734,9290116,4766212,5063236,4055746,8518468,775750,9826324,28452888,56154138,34228256,8598525653,236505870037,116651180501,67800064469,17583897021,38076072365,23720765917,14366107999])
      (.leaf [2007104,293760,318656,8212484,6279300,7811332,9548164,8212996,3400324,5333764,2880324,10512404,36061208,60071962,24694816,318177818193,83765041621,31172382189,44244097517,10633533909,63382104541,45304489251,31626260771]))))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok99 : Closed box99.1 box99.2 := closed (t := data99) (by decide +kernel)

private def box100 : ℕ × ℕ := (15290928978655972629713979079015793145243503809624762623587502918714007071420559769600,15526174039933476527523478275548692956096718657653073170459524371080484076246529302528)
private def data100 : Tree :=
  .split 2
   (.split 3
    (.split 4
     (.leaf [14400,8320,7360,98308,98500,8518,106820,106948,107076,60034,29444,72516,7750,106516,608282,346144,2982168065,2490205909,2967341525,293781933,136149335])
     (.leaf [1613888,230592,9529348,6910084,375046,6910276,217606,9904516,9925124,297540,2736770,2450114,10222340,1515662,10221588,25933848,58408986,27473952,46803262977,242072372949,104640055765,158188771805,48528704803,52899769635]))
    (.split 4
     (.leaf [1542208,796800,172608,453824,10487812,2893956,7594180,10488132,285060,10203588,1305092,9183812,4592258,1448642,10488644,10487828,59932698,37292064,282624804353,238713407189,302876854741])
     (.leaf [18496,83972,22660,12550,26884,16902,19078,96644,96772,68290,60164,37700,108564,383000,618522,147488,2963490517,302304749,480135645,1356728797,86465005,627861981,1012639011,957508899])))
   (.split 3
    (.split 4
     (.leaf [1945664,185536,9519108,9519236,1290502,2105734,2242820,7276868,8368516,1151428,9519684,5018306,576260,8944452,9519124,19382296,54396954,36702240,16268729857,69013614085,220664645333,218252607957,37531191765])
     (.leaf [1761344,60608,9461764,9209988,1179910,2167174,9210116,254470,9462148,242566,4069892,5392964,4315842,2149124,7316292,9633812,17917976,55044122,39841824,63108034053,7937205781,219191783125,82491376085,141485597141,6411905501,7480420829]))
    (.split 4
     (.leaf [1728576,173248,8826884,7266436,2144518,3502470,7266564,1561094,8827268,7830020,995908,5956290,5743364,3085124,9674772,21772312,55289882,34029600,114781859333,37584158421,215295936213,77858058709,102559680981,32918831581,46062027229])
     (.leaf [1734720,129920,191680,8710148,6533252,1059078,1728902,6533380,2177542,8710532,8710660,8710916,10176532,27158552,58148890,36675616,56665583173,190402541205,19263438549,73968201429,40746856917,80148095445,55132940765,64321628637])))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok100 : Closed box100.1 box100.2 := closed (t := data100) (by decide +kernel)

private def box101 : ℕ × ℕ := (15290928978655972629713979079015793145243503809624762623587502918713968896376852275200,15526174039933476527523478275548692956096718657653073170459524371080484076246538190848)
private def data101 : Tree :=
  .narrow [⟨14,2,true,8888320⟩,⟨19,5,true,8888320⟩]
   (.split 1
    (.split 3
     (.leaf [2029632,164736,423104,8232964,2773188,7983428,381510,8364484,7502404,1786498,167238,5243652,2990916,12060692,49082392,65681434,9280407057,376627140309,18589267693,48856463869,9680615917,227252795821,18610132483,147856419155,39700577323,84767093083])
     (.split 4
      (.leaf [1912896,4224,230272,449728,6385668,3985604,1810758,5798212,2400838,8196548,8196612,4068034,8196868,10504212,42825752,60022810,18389024,308776474325,93163078101,75632900605,112300554669,68661966171,43630360919])
      (.leaf [2060352,720064,8593412,1380614,3043652,1866438,7711108,2861508,9191940,7879298,1381638,8594180,546310,839238,11405332,37128216,65177626,7807008,312674430677,8466417373,151680614877,27314518525,45253556717,86670211549,240422476065])))
    (.split 3
     (.split 4
      (.leaf [20544,7360,88068,75972,10502,86340,12870,98756,2564,96836,47746,99076,106516,129048,606234,321568,1974541825,1149441749,1554204373,2096349653,269646333,491944365,361321819,143817047])
      (.leaf [22592,7360,104452,36996,4358,6534,37188,17094,111044,111108,57986,15042,105220,124948,59416,716826,155680,2846957057,227028485,3571003093,1222541789,285772253,173883869,335556093,905083357,2454444321]))
     (.split 4
      (.leaf [1931328,13184,480448,8757252,2275460,1437958,2349446,2533700,4688454,1272518,8757700,8757764,772738,5882562,8758020,10201108,29802520,58292250,26849312,76999568901,292605347541,148456583645,38924351997,8410790381,63915063773,58726262051])
      (.leaf [2347072,299904,255168,9216004,813186,2328838,1515780,3873414,12276100,9945604,3144386,9216772,13484052,13459480,77047834,4251680,278060408321,197448971797,20617115285,20617115221,76317011669,80205792989,103359427037,42832792029,39595440637,76324960749,126264441309,292834498849]))))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok101 : Closed box101.1 box101.2 := closed (t := data101) (by decide +kernel)

private def box102 : ℕ × ℕ := (15290928978655972629825564856809137429977137657316932954706644694602246030860170936320,15526174039933476527635064053342037240830352505345243501578666146968761210729865740288)
private def data102 : Tree :=
  .split 0
   (.split 1
    (.split 2
     (.split 3
      (.split 4
       (.leaf [1169472,936064,314560,9074692,2412740,1677574,10752324,10688900,3541508,7211588,5505730,10752772,11585556,66205722,32264224,336244786689,283944781525,276167526869,13764682173,41230188973,27667556695,13792805199,13566308703])
       (.narrow [⟨18,6,true,26664960⟩]
        (.leaf [1869888,8200196,266502,2779460,9177476,4325892,4854340,4487874,10580740,319110,2090694,1081486,11808788,38598680,62756890,12113952,87531994753,16713793185,299047798485,33854033389,22216228573,143490527709,21578508765,22574359997,10355739169,25470388821,187645382947,96376926559])))
      (.split 4
       (.leaf [12352,10368,5312,92164,110916,113028,57860,53828,64194,94980,17220,112660,639002,397344,3049276929,2557314773,3235776981])
       (.narrow [⟨18,6,true,26664960⟩]
        (.leaf [22592,110596,35076,131460,117252,27268,135940,5638,9862,4238,149524,55320,686106,40992,3786481153,491798145,876101281,2426947217,146731429,212354709,134229725,478732765,2430470621,958880237,1175812625,3227231523,402664799,478359903]))))
     (.split 3
      (.split 4
       (.split 5
        (.leaf [1669184,177024,8736772,6316164,1124614,9083204,778758,9861508,10091076,3023554,816454,8432388,1430340,10385428,28428312,49942554,33685536,53982109249,32888340181,153555781333,45647206869,207383726549,53955638957,7450458557,36727904685,53955538451,1637704023,35242471775])
        (.leaf [1964096,210112,10895364,2852996,10879300,16902,10895748,10902020,3478148,97542,10896132,706054,10901524,2142232,62291994,42002464,241748164225,16934422081,11959365201,7605337733,16926127765,237382411861,56046275029,186714196437,208691645,551066077]))
       (.narrow [⟨18,6,true,26664960⟩]
        (.leaf [2056256,8910852,4571268,6056196,10398084,8911364,5165700,11240196,1576582,12976148,14958616,73832474,5531680,86496,222494268929,217850066577,52568276613,186845771413,56787278293,97406127597,8531796445,20291285469,23635685869,1832913441,248991871267,3154128223,120611819871,1954754911])))
      (.leaf [1790016,8257540,9718020,9718148,8802820,7166596,9718532,10092564,31440920,57618458,33972256,97855751825,110606435989,207049011605,26642230997,26919625173,335656685,15334690285,26728684013,3962792211,25702706519])))
    (.split 2
     (.split 3
      (.split 4
       (.leaf [10304,10368,3264,94212,104580,4358,8582,14596,90436,104836,105028,62146,105220,104468,600090,374816,2646623745,294137349,2355988181,3034450389])
       (.narrow [⟨18,6,true,26664960⟩]
        (.leaf [20544,122884,30852,2310,31044,55684,72132,133636,31364,123652,3590,143380,661530,116768,21088,3853590017,633357825,671100581,2896709269,344515037,2430470621,225735133,304998877,501098973,1552503075,1082737955,872427027,756182307])))
      (.leaf [14400,6272,110596,61700,43332,2566,53636,57796,104964,105092,111364,110612,618522,378912,2982168065,85468805,2423271061,3102347669,67221229,100978157,86465005,162523665,67120475]))
     (.leaf [1818688,45184,9261060,7444612,305542,10418436,6379908,4039108,10418692,8944260,10552068,306822,10551316,60297242,40169504,251351080449,10017580677,171004413589,292143051157,48318394069,4362087925,4362087771])))
   (.narrow [⟨14,2,true,8888320⟩,⟨19,5,true,8888320⟩]
    (.split 1
     (.split 3
      (.split 4
       (.leaf [26688,9408,100356,10502,31044,6854,113092,33284,80452,78530,113412,133140,112664,710682,77856,3249610241,3903014613,1622389213,777351645,357726637,225301025,564296157,77601283,2685583651,482662751])
       (.narrow [⟨18,6,true,26664960⟩]
        (.leaf [26688,5248,86020,34946,8386,26948,108932,39428,148228,46598,142982,155668,550938,22560,1706106369,5189418625,2095068817,551104213,1543616237,77809373,1019812317,505608669,671100413,755137005,420637217,2116330001,2858435619,1954754911])))
      (.leaf [1951808,234688,8765444,7258372,1587718,8845764,8376836,6390404,10152708,2193030,399502,10455060,26060824,58847258,32843808,106255367809,34442636817,249857328785,92695507345,5171027693,61145145821,52815886845,10222729709,3924982237,8057108819,45436746071]))
     (.leaf [1927232,9377796,5386372,5200262,5386500,193158,7102916,7102980,3838596,9378564,5201542,1167502,10110996,27709464,55621658,27254816,170407765637,12351717029,243280660117,32968618389,20879827413,8464687517,55163498205,98582932989,30902745565,75638561043])))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok102 : Closed box102.1 box102.2 := closed (t := data102) (by decide +kernel)

private def box103 : ℕ × ℕ := (15290928978655972629713979079015793145249552886759864055114644482295424764435340574720,15526174039933476527635064053342037240836401582480344933105807710550217078788362928128)
private def data103 : Tree :=
  .narrow [⟨18,6,true,17776640⟩]
   (.split 0
    (.split 1
     (.split 2
      (.split 3
       (.split 4
        (.leaf [1853504,10446852,1200324,3270916,381252,926406,11161988,639878,11162116,1084034,5618370,10863428,12652564,16130072,66816026,15374368,207998754305,352872640213,162218099165,52248027613,31488047649,66944322013,246126156065,20937977363,13630468447])
        (.narrow [⟨18,6,true,8888320⟩]
         (.leaf [22592,79940,35076,35526,131460,82822,96772,80514,80708,131092,32792,653338,157728,1907432961,2236628497,2635001557,547264221,1087975133,151595485,543867425,1154216429,2044234017,1449296349,469773843])))
       (.split 4
        (.leaf [2220096,10870788,3770628,1401478,11923844,1164166,11719172,2542210,4405954,2556676,8387396,12781588,10911768,68079642,15009824,234104102401,15386289681,344484032213,34863369709,15582435805,168259258845,28468148769,83379542493,22784866833,267198339361])
        (.narrow [⟨18,6,true,8888320⟩]
         (.leaf [18496,59460,82114,19078,158084,207750,76292,105090,60228,157716,344090,498146817,2378188289,4850198033,3235458781,604156653,2624242209,753590997,2166839789,1034938897,3050866977,2182445585,1946168799]))))
      (.narrow [⟨16,4,true,62218240⟩]
       (.leaf [1534016,146624,9504772,6774916,9502980,9525636,643974,9525764,23234,2685700,6822724,9525268,30117912,54435866,43745312,21094219281,16987133653,295229648597,2312669481,775524829,776149281])))
     (.split 2
      (.split 3
       (.split 4
        (.leaf [1859648,10891268,3612804,174470,3612932,983686,11657604,1020806,11657732,2771586,4045506,3746564,7146308,12681236,11616280,65210394,15212576,231755292161,5722613269,341799677653,61820443101,131684927965,37752512989,41621486113,66005340637,263641569569,27715972627])
        (.narrow [⟨18,6,true,8888320⟩]
         (.leaf [14400,67652,39106,14596,127364,95110,74244,39554,68420,126996,288792,362522,195040,195168,162602497,3109043729,1960390365,148799965,221438429,1758196205,702056737,1982344227,1409297887])))
       (.leaf [1826880,6098948,1833028,5017732,5017860,12806,8237444,8237572,6099716,1833796,11249684,42063896,64278554,21180448,241203951189,20672724693,100543772373,22023483861,109224036829,21233508821,105130432801,94959054303]))
      (.narrow [⟨16,4,true,62218240⟩]
       (.leaf [1587264,5255172,4194372,9447556,2134406,9447684,9447812,2134918,9447940,7598852,1585988,9449492,27080728,53999642,39131168,78804166165,24164187861,276640493269,171549149,33115638057,8724164051]))))
    (.narrow [⟨14,2,true,8888320⟩,⟨19,5,true,8888320⟩]
     (.split 1
      (.split 3
       (.split 4
        (.leaf [1716288,429248,8919044,6885636,625350,10406276,8919556,5010050,8295172,625476,254094,11032596,33476632,63045658,25036832,332743503573,69475051997,20536523261,48737974765,54261873117,133784153123])
        (.narrow [⟨18,6,true,8888320⟩]
         (.leaf [1916992,805760,10356740,5288196,4434566,10357124,8055686,10357252,10357508,10356756,12029976,55558170,43354144,147994428945,95182405137,173296375509,46384420573,119739969245,20809751073,20839703057,82777750563])))
       (.split 4
        (.leaf [2295872,881536,74944,8144900,1740930,6488710,11743620,2798470,10002948,4074114,1741506,8145668,11743252,30025752,67100698,7991328,130410882577,133497286357,171745816285,111683731933,4315079133,57064716781,271286563105,97144437213])
        (.narrow [⟨18,6,true,8888320⟩]
         (.leaf [24640,67652,162180,131974,100868,68420,161812,682010,2914065921,1024992785,2635605649,2635605589,1359933149,1281071649,73112161,687229653,1632795117,2241136929,697633065,362088809,1305033233,373014933,636501035,1610624479]))))
      (.split 3
       (.split 4
        (.leaf [1611840,91008,146624,9084932,5838980,543110,6951172,1954438,10199428,9085444,2407106,9085700,10199060,31533080,58275866,32153632,17809550853,270198042325,54305304285,28066087389,36524161517,24129993181,81774783523])
        (.narrow [⟨18,6,true,8888320⟩]
         (.leaf [20544,77828,43076,69892,125316,13190,117252,117508,124948,710682,317472,3115392513,424689297,421013013,3642238613,285374957,233847843,2112896043,134229467])))
       (.leaf [2385984,13774852,2713860,12245380,12245508,11301636,13985812,79155226,14669856,369596898817,4387778245,382132565653,125715884437,14642911701,12563939677,46574762493,4374069793,10491165165,4392041041,127136723233,160020066601,81067519451,43966306587])))))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok103 : Closed box103.1 box103.2 := closed (t := data103) (by decide +kernel)

private def box104 : ℕ × ℕ := (15290928978655972629713979079015793145243503809623354213064625346719806349334975201280,15526174039933476527523478275548692956096718657651664759936646799086321529204661116928)
private def data104 : Tree :=
  .split 1
   (.split 2
    (.split 3
     (.leaf [1402944,385152,220352,8579076,7854276,4718916,725574,8579524,8292932,288070,9913092,12085268,49750040,61274138,44694615717,319918347989,76118788565,138660278701,58001414565,2420730155,82011841835,44694515291,196785774939,44032012631])
     (.split 4
      (.leaf [14400,8320,5312,92164,80068,12550,92484,12870,104900,105028,45698,94980,9028,3654,118804,675866,233504,3720365569,3161294549,2162035157,74473965,141582781,1093097901,159999275,756902235,337475927])
      (.leaf [2086976,11165700,4427908,962822,4428100,2247366,12128644,1913348,10216004,1770114,4803266,7977732,4152132,112782,12128276,3328024,68769818,17070112,285643709953,289048577749,67730180565,256033495517,105160818979,147178732835])))
    (.split 3
     (.split 4
      (.leaf [14400,2176,7360,98308,51396,6406,43398,33092,47686,80324,68100,12868,99076,122900,282648,698394,22560,967908865,1431322117,4036925141,2362175917,153573813,161309003,2904385883])
      (.leaf [1740864,10211332,9384068,3283334,7588100,1929604,6488516,21254,9423428,207490,2579138,10212100,10389524,21950488,59363354,29329440,107597544965,275965882069,155709942229,32957817277,47531061539,58877059419]))
     (.split 4
      (.leaf [18496,90116,82052,14598,33158,80132,8710,57732,33220,90692,49858,97028,96276,223256,548890,344096,1095777797,812105429,1554204373,1356759509,822643157,302930397,232490331])
      (.leaf [1722432,9631748,8605828,999686,3586438,8167684,1026566,217734,9193860,852870,9194052,2204290,2204354,9194244,9631764,16988184,55040026,38713376,89612369413,27935647253,33561231061,194562830037,59137491413,124909707733,20549863901,13122791901,14369894875]))))
   (.split 2
    (.split 3
     (.split 4
      (.leaf [12352,8320,3264,96260,80004,6406,82244,14918,96708,4934,102980,41666,109316,118804,682010,241696,3854583297,3228403413,2027817429,141582781,952889773,899506523,100975963,412252503])
      (.leaf [20544,114692,49284,6534,12934,2758,31108,84420,115268,14978,47810,125700,124948,135192,663578,145440,2377195009,201338405,3164817109,419989973,2361989597,170064349,285225475,365113691,2489031971]))
     (.split 4
      (.leaf [12352,8320,3264,98308,100484,43268,57668,6662,2694,106948,107076,37506,25282,107268,106516,604186,376864,2915059201,2423097045,2900232661,213103069])
      (.leaf [22592,112644,30852,8454,4486,24900,23174,110980,12740,23044,98884,31362,43714,121604,126996,73752,690202,96288,2981174785,134229541,3231925973,882788829,2094926301,229544413,218116611,216918491,3160120611])))
    (.split 3
     (.split 4
      (.leaf [1781824,11440132,6340740,96518,10174854,1143044,5100038,498310,6242756,842502,7086660,6972098,8229636,11440148,65372186,24068128,121226993153,93847569921,333415196165,283071987413,75508172501,58060943837,37481241053,71630939581,105237017051,65122689371])
      (.leaf [26688,124932,125060,2310,121222,67972,68164,35458,58050,76548,124948,716826,43040,1840324097,3977782789,1416085205,2698587861,1381843413,2184640779,1626204635]))
     (.leaf [2594880,10899460,10666116,9666950,5656836,233990,2699652,3189188,781062,5800516,658050,658114,5800708,10899476,20199448,62277658,22358048,11035231745,183829538309,132961019461,247646402069,109524860629,115932250581,7676190189,167116663259])))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok104 : Closed box104.1 box104.2 := closed (t := data104) (by decide +kernel)

private def box105 : ℕ × ℕ := (15290928978655972629713979079015793145243503809623354213064625346719806349334984089600,15526174039933476527523478275548692956096718657651664759936646799086321529204670005248)
private def data105 : Tree :=
  .narrow [⟨14,2,true,8888320⟩,⟨19,5,true,8888320⟩]
   (.split 1
    (.split 3
     (.leaf [18496,7360,112644,69828,39302,43332,43590,82372,82500,113412,129044,186392,737306,1638997505,287819269,1028668933,616175317,3638111957,1957853613,908978443,2841157979])
     (.split 4
      (.leaf [18496,3264,114692,35012,31110,10694,59716,108996,109124,17090,115460,22214,141332,188440,573466,2645630465,424689157,280630869,3500361429,1291043285,940740269,342343389,2097314221,1285560835,1343406371,143820075,2300406107])
      (.leaf [24640,3264,124932,28804,12550,61830,10564,41670,96708,96836,78530,103172,3590,126996,718874,112672,2175868417,2035301893,2832805589,883115741,1356759517,912081373,84048301,2520185091,746795483])))
    (.leaf [2175040,38080,11458564,4894916,12796294,690434,1688262,5018052,5018180,9319106,5874436,4458638,11458580,11034648,58953754,22642720,84385220097,6928002565,412402329093,136714989269,83354205917,54234662621,101211796189,122378889693,37390129667,183021464027]))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok105 : Closed box105.1 box105.2 := closed (t := data105) (by decide +kernel)

private def box106 : ℕ × ℕ := (15290928978655972629825564856809137429977137657315524544183767122608083483818302750720,15526174039933476527635064053342037240830352505343835091055788574974598663687997554688)
private def data106 : Tree :=
  .split 0
   (.split 1
    (.split 2
     (.split 3
      (.split 4
       (.leaf [12352,8320,98308,90244,6340,28934,98628,98756,29510,98884,76482,30022,99076,30278,98324,559130,348192,2243970561,1886226133,3839756757])
       (.narrow [⟨18,6,true,26664960⟩]
        (.leaf [24640,7296,116740,28804,6534,28996,59780,55748,117316,68290,123652,9734,42630,131092,69656,622618,106528,2511412737,1028669057,423628449,3567470293,2226368989,215878109,439216605,687878659,1746059555,1149849891,478359903])))
      (.leaf [1884224,10368,8841220,6385796,6385988,1700358,3193220,5648836,5450244,3392068,5450372,8841988,936078,9805844,33712152,56033306,31432736,228650927765,143228481941,24763182813,17127311837,58608695773,42377030109]))
     (.split 3
      (.split 4
       (.leaf [1724480,46208,9734148,9734276,1460486,2781574,9734404,4039044,5697988,9734724,3412674,369990,9734916,9734164,14725144,55627802,37531680,50087992897,91155873285,50077906581,22082010837,146173806293,58799141333,203759847893])
       (.narrow [⟨18,6,true,26664960⟩]
        (.leaf [28736,3200,126980,108676,70022,71940,84420,80388,4676,49796,101124,5638,24198,126996,727066,2377195009,3571463813,1289762453,1498431061,348723669,841152981,628388317,1091727651,1916205323,881013211,365113691])))
      (.leaf [1568832,10717188,1738884,246022,508294,10717444,5736836,4981188,10717700,10173060,10717956,44550,124550,10717204,61237274,41316384,150822002177,84116784705,12638502405,4041225861,229120689813,273151242645,17859928533])))
    (.leaf [1443904,182400,9940996,9257092,309894,9941444,8679940,1264196,8680068,9941764,577678,9941012,27697176,56809498,35348512,184963057285,258320183685,22481481437,18939251165]))
   (.narrow [⟨14,2,true,8888320⟩,⟨19,5,true,8888320⟩]
    (.leaf [1765440,12308484,866436,4819206,10553734,866628,3834308,3834372,4389570,12309252,4355590,9668230,3393678,12308500,58951706,16175136,48347760129,37610341953,44585066001,29080174085,482661643909,61030134485,63954759389,163158985181,45118339805,213943070205,213955571971,51943489827]))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok106 : Closed box106.1 box106.2 := closed (t := data106) (by decide +kernel)

private def box107 : ℕ × ℕ := (15290928978655972629713979079015793145249552886758455644591766910301262217393472389120,15526174039933476527635064053342037240836401582478936522582930138556054531746494742528)
private def data107 : Tree :=
  .narrow [⟨18,6,true,17776640⟩]
   (.split 0
    (.split 1
     (.split 2
      (.split 3
       (.split 4
        (.leaf [1853504,11161604,3270788,381124,639366,1200452,926406,10447236,10863172,5618306,1084098,11162372,12652564,16130072,66816026,15374368,207998754305,20937977381,352872640213,162218099165,66944326109,13630464445,52248023517,31488051715,246126160131])
        (.narrow [⟨18,6,true,8888320⟩]
         (.leaf [1716288,429184,10405892,6885508,625350,8919428,8294916,625220,5010114,8919812,254094,11032596,33476632,63045658,25036832,332743503573,69475051997,54261877213,133784153123,48737978843,20536527327])))
       (.split 4
        (.leaf [1859648,11657220,3612804,1020294,3612932,983686,10891652,174982,3746308,7146052,4045442,2771650,11657988,12681236,11616280,65210394,15212576,231755292161,27715972645,5722613269,341799677653,61820443101,131684927965,66005344733,37752508893,41621490179,263641573635])
        (.narrow [⟨18,6,true,8888320⟩]
         (.leaf [1611840,91136,146560,10199044,6951044,5839108,1954438,9085316,543622,9085444,2407042,9085700,10199060,31533080,58275866,32153632,17809550865,270198042325,54305304285,28066087389,24129997277,81774783523,36524165595]))))
      (.narrow [⟨16,4,true,62218240⟩]
       (.leaf [1534016,146560,9525252,9502852,643462,6775044,9505156,2685444,6822468,23170,9526020,9525268,30117912,54435866,43745312,21094219269,16987133653,295229648597,775528925,776153347,2312673547])))
     (.split 2
      (.split 3
       (.split 4
        (.leaf [2220096,11923460,3770500,1163654,1401478,10871172,2556420,8387140,4405890,2542274,11719428,12781588,10911768,68079642,15009824,234104102401,15386289669,22784870917,344484032213,15582435805,168259258845,83379546589,28468152835,267198343427,34863367643])
        (.narrow [⟨18,6,true,8888320⟩]
         (.leaf [2295872,881664,74880,11743236,2797958,1741122,6488710,8145284,8145412,1741442,4074178,10003204,11743252,30025752,67100698,7991328,130410882565,133497286357,171745816285,111683731933,4315079133,97144441309,271286567171,57064720859])))
       (.leaf [1556544,9056260,4714628,4714756,348678,723590,7534980,1141188,7535108,1141316,9057028,11300884,38119448,64581658,21311520,336364320405,36720325077,49412235741,92916582877,130967349507,73552529887]))
      (.narrow [⟨16,4,true,62218240⟩]
       (.leaf [2394176,12496900,12292228,9472390,7350532,6558084,6476356,7555844,12496916,70244378,17479712,177531330049,142826022405,220336760389,1914014213,3123796421,7064790549,220336760469,65838792405,54979915477,116970761717,6729048797,6724880899,124048152843,161953049051]))))
    (.narrow [⟨14,2,true,8888320⟩,⟨19,5,true,8888320⟩]
     (.split 1
      (.split 3
       (.split 4
        (.leaf [22592,131076,34948,82310,35526,80324,80452,80578,97028,131092,32792,653338,157728,1907432961,2236628485,469773861,2635001557,547264221,1087975133,151595485,1449300445,543871491,2044238083,1154220507])
        (.narrow [⟨18,6,true,8888320⟩]
         (.leaf [1916992,805888,10356740,5288068,8055174,4434566,10357124,10357252,10357508,10356756,12029976,55558170,43354144,147994428933,95182405125,20839707141,173296375509,46384420573,119739969245,20809755139,82777750563])))
       (.leaf [1493056,9437188,8853636,27014,8835332,567942,4682116,4733380,4682244,4733508,9421572,327822,9437204,30560280,53927962,43560992,894451269,279929431701,5107072733,24311164637,536882685,970496259,553814491]))
      (.leaf [1720384,12761092,1478788,1710342,12646790,2226822,5267844,5267972,3627714,6306564,1822862,12761108,13541400,72917018,10831904,594938439173,16594249349,29269857877,59129708245,132691979997,133680868861,130155059459,211482216923]))))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok107 : Closed box107.1 box107.2 := closed (t := data107) (by decide +kernel)

private def box108 : ℕ × ℕ := (15290928978655972629713979079015793145243503809624762623587502918714045246464276152320,15526174039933476527635064053342037240830352505345243501578666146968837560817298505728)
private def data108 : Tree :=
  .split 6
   (.split 0
    (.split 1
     (.split 2
      (.split 3
       (.split 4
        (.leaf [14400,10368,3264,104452,104580,104772,104900,105028,17026,45762,17156,90948,104468,600090,372768,2847950337,2423097045,3034450389])
        (.leaf [1900608,10473476,3446916,1384710,2670852,776516,2753158,11860356,12093956,197250,6243010,12094212,12093460,9949208,69103642,13291552,238935940609,293477762773,30484761045,80675228125,202683320797,35778020643,247573593379]))
       (.split 4
        (.leaf [860224,1030272,48320,9242628,5746820,1306886,2490758,3395844,2351428,3496454,9243012,9007620,236100,8067778,9243396,11145236,63684634,32860192,316313454081,81626414597,318774281941,133829626325,73721020893,103171670493])
        (.leaf [18496,88068,6276,23046,21126,86404,84484,4676,15042,78596,126996,305176,677914,174112,2242977281,89144837,137903653,280949029,2561164949,78136917,346244821,906284525,939536093,506325469,1709058525,303397393,1079747875,335556059])))
      (.split 3
       (.split 4
        (.leaf [1984576,10342404,8251524,1999110,6019462,7088388,2091526,219782,9181572,9181764,973442,5565122,9181956,10342420,59097114,35395616,163572686337,197254987269,98586115797,165232723669,57054310869,125645130197,25647362525,42985161181,38052657627])
        (.leaf [1933376,10461188,8220804,686342,5699974,5912836,2241030,8153476,7883332,7883524,10461204,19462168,59779098,33194016,57936985733,128871054917,112220714517,106382243477,30135074517,60277993173,57456964053,37064204757,3355454957,21371784685,48757598685,84498657755]))
       (.leaf [20544,102404,73860,14598,70022,51460,29190,80260,66116,66308,106516,231448,612378,256032,1431322117,894451333,1017660949,152383765,1822967381,469774037,747168213,839175661,287791597,1216557531])))
     (.split 2
      (.split 3
       (.split 4
        (.leaf [10304,10368,104452,75908,8454,18822,76100,29190,8838,92548,12740,16900,88644,62146,105220,104468,595994,370720,2512406017,622339589,2423097045,2094926293,951300573])
        (.leaf [24640,135172,22660,6468,35204,100804,111108,16964,31426,127748,151572,96280,614426,30752,4122025473,1409297957,615007765,413681301,1017333461,268447213,335556317,3168668125,162435421,372107741,1409297939,335556059,485353947,3898318115]))
       (.leaf [12352,10368,100356,63620,63748,39430,72068,31172,33284,55876,78596,122900,704538,313376,2713732609,1505773249,1013984789,1290408213,2490379861,216666581,906284525,287791597,836643293,402664923]))
      (.leaf [24640,116740,114820,129414,57604,4614,61828,47620,10820,12994,58116,116756,671770,221216,900800001,968902145,4246218245,480790165,2225620565,1140862677,165261653,1006644725,134229485,1961748955])))
    (.narrow [⟨14,2,true,8888320⟩,⟨19,5,true,8888320⟩]
     (.split 1
      (.split 3
       (.split 4
        (.leaf [24640,3264,116740,28804,10502,96646,12546,25158,35526,76228,33284,43588,92866,76548,12430,116756,659482,204832,1974541825,3176152581,2225293013,1412480733,414429661,1381331421,739426595,1344109019])
        (.leaf [2537536,12703748,1706116,1958150,7807366,434434,5421702,10195332,1051076,8733252,3939010,8047364,13594644,77678618,1411104,218400628225,255841025541,235432588821,32427814613,19548816877,144496084701,114633716189,2366147037,36238798333,72293186029,275184867617,152614154715]))
       (.leaf [2234432,216256,10569732,409862,6035846,1165572,5358086,1829510,7811524,1571332,5122628,6695684,11159572,28561432,63774746,25808928,31026331141,83371245189,83371245125,305826121237,35433492189,9070397149,72285217245,83751874045,36596513261,127045677531]))
      (.leaf [20544,120836,133510,59780,2500,59908,2628,17090,62212,43150,120852,106520,684058,237600,968902145,4380435973,2292729493,201338581,872427229,547571421,366588253,939535869,1894640091]))))
   (.leaf [1355840,729216,10328068,10328196,10328324,10328516,10328580,10328708,10328836,10328084,59017242,36722720,270343882241,229452557973,298314240405])
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok108 : Closed box108.1 box108.2 := closed (t := data108) (by decide +kernel)

private def box109 : ℕ × ℕ := (15290928978655972629713979079015793145249552886759864055114644482295501114522773340160,15526174039933476527635064053342037240836401582480344933105807710550293428875795693568)
private def data109 : Tree :=
  .narrow [⟨0,6,true,30474240⟩,⟨18,6,true,17776640⟩]
   (.leaf [1630272,10319876,10320004,10320260,10320388,10320644,10319892,24262680,58970138,43452448,236982380949,214091970261,26248536533])
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok109 : Closed box109.1 box109.2 := closed (t := data109) (by decide +kernel)

private def box110 : ℕ × ℕ := (15290928978655972629713979079015793145231405655355968171056097363545296057389132185600,15526174039933476527858235608954706398757813145649155905280548785659520660828466249728)
private def data110 : Tree :=
  .split 6
   (.split 0
    (.narrow [⟨2,2,false,12697600⟩,⟨2,4,false,12697600⟩]
     (.split 1
      (.split 3
       (.split 5
        (.split 6
         (.split 2
          (.narrow [⟨2,0,false,41902080⟩,⟨2,4,false,24125440⟩]
           (.leaf [956480,1247360,258624,351104,7841796,4925572,143622,7842052,7842180,144134,7985732,8334018,10068804,12376084,70719514,25608224,494219052545,405545029333,143292000757,5306410429,85310953949,93166885207,23704004951]))
          (.narrow [⟨14,0,true,46981120⟩,⟨2,4,false,19046400⟩]
           (.split 1
            (.split 3
             (.leaf [911424,1869952,779136,5896260,3991684,4301062,8339716,1903110,10242436,136070,10195524,4897474,9769796,427590,12474388,71284762,19249184,408252597761,4443878929,356893120213,141816379861,70552516077,37149085101,103853244845,7539577175,119410051415])
             (.leaf [1433664,1691776,637504,1155968,6932484,7268612,4686342,11956612,1862534,7653956,9628290,7654212,11956244,68321306,24991776,363356767745,141013889297,391789729493,152282036701,105784093165,35260049901,22148336087]))
            (.leaf [8256,16512,4992,100356,73860,30982,49542,73988,25094,100740,100932,2690,66242,101188,104468,595994,325664,1707099649,1636314629,2759644885,1961507285,418542045,548895197]))))
         (.split 2
          (.narrow [⟨2,0,false,41902080⟩,⟨2,4,false,24125440⟩]
           (.leaf [940096,1622144,115264,684928,8628228,7493892,1628678,9122180,9122372,651908,9122564,12943380,73961498,29786144,501802354177,372729982609,51411554005,125239716341,135105731037,91101290965]))
          (.narrow [⟨14,0,true,46981120⟩,⟨2,4,false,19046400⟩]
           (.leaf [10304,16512,7040,92164,20612,84228,8710,92548,92740,39556,31492,62276,124948,712730,299040,901793281,1841317441,3899666065,619319697,1841317381,619866613,1156739549,1076154839]))))
        (.narrow [⟨9,2,false,17776640⟩,⟨9,4,false,17776640⟩]
         (.leaf [1278016,260224,852544,426880,9730052,9730180,9730308,9730436,9730564,9730692,9730820,9730068,20883480,55599130,29937696,83647022721,216165002837,281000153429])))
       (.narrow [⟨9,2,false,17776640⟩,⟨9,4,false,17776640⟩,⟨9,5,true,17776640⟩]
        (.leaf [6208,18560,23104,166148,166276,165908,948250,4391454209,3698339345,4780069137,5435829743])))
      (.narrow [⟨15,3,true,53329920⟩]
       (.leaf [1402944,2986112,1215360,10061828,1398852,5906564,350470,6254852,5556742,11811268,2798084,2759236,3758852,13324308,76144666,15874080,455363020289,386487299605,137320075541,38885600749,39953158621,164365195741,193541975531]))))
    (.narrow [⟨14,2,true,17776640⟩,⟨19,5,true,17776640⟩,⟨2,4,false,12697600⟩,⟨9,3,true,53329920⟩,⟨9,4,false,17776640⟩]
     (.split 1
      (.split 6
       (.split 0
        (.narrow [⟨2,2,false,3809280⟩,⟨2,4,false,21585920⟩]
         (.leaf [1189952,41088,887360,6803460,6803652,6803716,6803844,6804036,6650498,8893188,154436,10725396,35221528,61288474,22214688,127737546241,351456298709,128539253237,41157089757,48282610133,73489013079]))
        (.narrow [⟨14,2,true,8888320⟩,⟨19,5,true,8888320⟩,⟨2,4,false,21585920⟩,⟨9,3,true,44441600⟩,⟨9,4,false,26664960⟩]
         (.leaf [14400,10816,3264,81924,73924,82180,82308,76356,82562,4802,94980,122900,682010,260128,2578521601,2176861697,3899492053,348723693,1276187133,89291229,91083281,1369602517,440564053,77600259,341551379])))
       (.split 0
        (.narrow [⟨2,2,false,3809280⟩,⟨2,4,false,21585920⟩]
         (.leaf [1148992,1546368,301632,826240,8726532,8290564,469510,8759748,508420,8251972,2275972,8760068,13000724,74293274,28600352,395434804737,106531145281,426014420629,139008236021,69007268317,143510088149]))
        (.narrow [⟨14,2,true,8888320⟩,⟨19,5,true,8888320⟩,⟨2,4,false,21585920⟩,⟨9,3,true,44441600⟩,⟨9,4,false,26664960⟩]
         (.leaf [22592,12864,2944,100356,100612,100804,35396,101124,3590,145428,6168,817178,86048,3652263425,1908426241,89144961,74460817,3765448341,812484309,544449005,1140862461,357726685,225301009,1973582317,2489035027]))))
      (.leaf [1400896,1347712,449088,953216,10264580,7391364,7391492,2873862,10265028,10265156,10265348,11784212,67340314,31584288,42173744641,166258034305,166258034241,132144705045,93296660885,93296660821,185831796437,49794788861,94175918557]))))
   (.leaf [80000,145668,145796,146180,145428,827418,5263869441,3623890577,4774427025,4764740971])
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok110 : Closed box110.1 box110.2 := closed (t := data110) (by decide +kernel)

private def box111 : ℕ × ℕ := (15290928978655972629713979079015793145243503809626171034110380490708207793506126561280,15526174039933476527635064053368017829296594527398508264046201304341536544539917795328)
private def data111 : Tree :=
  .split 5
   (.split 6
    (.split 0
     (.narrow [⟨2,2,false,3809280⟩,⟨2,4,false,39362560⟩]
      (.leaf [1044544,1267840,10235972,950534,10453252,10453380,951046,11403780,1356418,4612802,11404100,11509780,65769498,34134048,323762537985,273408689877,299320084949,16937212341,14237393333,6927804759,24227914079]))
     (.split 1
      (.split 2
       (.narrow [⟨2,4,false,39362560⟩]
        (.leaf [14400,6272,4672,98372,35012,67844,31044,98692,49668,47684,23170,39618,117572,116756,663578,333856,3720365569,3094185685,2027817429,103672277,633549277,612577623]))
       (.split 3
        (.split 4
         (.leaf [12352,4224,4672,90116,20548,16516,110852,110980,111108,27266,37570,111428,110612,628762,391200,2982168065,2490205909,3168668117])
         (.leaf [18496,83972,82180,6662,76164,88580,10882,53954,88900,100372,362520,573466,340000,808500949,1822639829,1695058389,566440413,568904149]))
        (.split 4
         (.leaf [14400,2176,6720,106500,98436,106756,106884,107012,57986,4802,107332,106516,604186,374816,900800001,2042643969,2423097045,3034450389])
         (.leaf [28736,59396,22660,104708,14854,2694,121220,68100,8898,60228,135188,739354,253984,1571888641,2780841473,212354593,4104668689,689254673,277406165,700658141,1433690581,1774395885,365109725,298072781]))))
      (.split 2
       (.narrow [⟨2,4,false,39362560⟩]
        (.leaf [1040448,1052800,49728,2285572,7936068,8943748,8943876,1278470,10219908,10220036,6888130,10220356,10915860,62375962,34793504,322353251841,272200730325,246505408981,32376041949,32376037853]))
       (.split 3
        (.split 4
         (.leaf [10304,10368,2624,96260,4164,82052,12550,20870,82180,16902,100740,100868,68290,101188,106516,608282,354336,2646623745,696790533,2691532501,2296252885,362635741,425234909])
         (.leaf [1990720,9955332,6414468,7313668,2773510,7170436,9187844,9188100,12175380,69570586,35424288,214038552065,185249842689,112082830869,191875270229,50398768853,107995498965,83174972909,20967535069,22371656149,84720951773,29496633809]))
        (.leaf [12352,10368,4672,8196,88132,43140,22790,108804,8710,117124,96772,97092,116756,671770,340000,1371555393,1908426433,2289053205,2565476629,477114069,485102037,767762925,298000861])))))
    (.leaf [1044544,956544,4773892,4773956,3580164,4774212,1194502,9546116,9546244,4774532,4774660,4774724,10194964,35973144,58261530,29372448,250054979217,112624013717,117321634261,30228558301,30228554205]))
   (.leaf [1445952,256128,623168,4624388,4720708,9345220,9345284,67908,9412996,9413124,9413252,4692740,4653892,9412628,30081048,53790746,28753952,209118572113,271873347921,2214604207])
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok111 : Closed box111.1 box111.2 := closed (t := data111) (by decide +kernel)

private def box112 : ℕ × ℕ := (15290928978655972629713979079015793145249552886761272465637522054289663661564623749120,15526174039933476527635064053368017829302643604533609695573342867922992412598414983168)
private def data112 : Tree :=
  .narrow [⟨18,6,true,17776640⟩]
   (.split 5
    (.split 0
     (.split 1
      (.split 2
       (.leaf [1902656,88192,8818756,4116740,2005510,2761350,8882564,469766,1524614,9327108,5933698,8819524,9992212,33753112,57102362,31352864,49943688721,161810171605,182016575957,16679560621,90462760669,33447643613,54186684893])
       (.narrow [⟨16,4,true,62218240⟩]
        (.leaf [18496,94276,67844,37382,6790,106884,17158,50054,107012,62082,103236,106516,581658,407584,1773215233,364922369,1625306641,1487095509,1829276117,1286844893,943121109,155191841])))
      (.leaf [2076736,8599620,2236548,2267396,3748358,2734726,8599940,473862,1321862,8600068,8600388,10207252,37783576,58333210,30574624,44373653009,198653265429,106788368725,3182528205,82543914717,34297401821,80692283869,19688069533,40936418783]))
     (.split 1
      (.split 2
       (.split 3
        (.leaf [2543680,538628,6611012,3326212,5526022,1985158,10475908,3775366,7150084,270978,271042,7150404,538766,11350036,23689240,64851994,27564064,37811668481,50830788161,209729893905,101617514129,101617514005,44386049517,55030671069,66924874205,93303902701,129950974429])
        (.leaf [28736,63556,129284,129412,64004,64324,137236,778266,241696,967908865,3183494657,3903342097,1159016721,411623893,365112813,1635017173,2109940205]))
       (.narrow [⟨16,4,true,62218240⟩]
        (.leaf [20544,118788,43140,80132,55814,135556,58246,133636,21252,99140,135188,661530,2846957057,1423980113,1692415509,281614741,2027499221,87220693,1826490845,620765729,96674285,503321105,4399229225,536882647])))
      (.leaf [2152512,741380,8896580,5243012,5243140,2202118,2194054,9638276,138118,9638404,742148,8897348,11354132,8515608,64876570,37160992,277322210817,4510987921,4507321877,220799190677,1956530581,165374407061,15643943381,71873605341,72174701021,56170130911])))
    (.leaf [14400,2176,4672,112708,112900,76164,76292,113284,113412,112660,643098,401440,1102126593,2490379857,954863953,1975535109,2364150101]))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok112 : Closed box112.1 box112.2 := closed (t := data112) (by decide +kernel)

private def box113 : ℕ × ℕ := (15290928978655972629713979079015793145243503809627579444633258062702446690635427512320,15526174039933476527635064053368017829302643604535018106096220439917231309727715934208)
private def data113 : Tree :=
  .narrow [⟨17,5,true,17776640⟩]
   (.leaf [6208,18560,23104,166148,166276,165908,948250,4391454209,3698339345,4780069137,5435829743])
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok113 : Closed box113.1 box113.2 := closed (t := data113) (by decide +kernel)

private def box114 : ℕ × ℕ := (15290928978655972629713979079015793145243503809626171034110708411836778261669765611520,15526174039933476527635064053368017829302643604535018106096548361045801777891354984448)
private def data114 : Tree :=
  .narrow [⟨16,4,true,53329920⟩]
   (.split 3
    (.split 5
     (.split 6
      (.split 0
       (.split 1
        (.split 2
         (.split 3
          (.split 4
           (.leaf [12352,12416,108612,116996,78212,39428,78404,19138,117572,116756,663578,413728,3183494657,2624423637,3369994709])
           (.leaf [32832,2116,121092,121220,191366,29188,66178,56002,25412,120852,581658,174112,632364545,1572881921,145245729,6859798033,155199761,706249421,3363699413,2501728749,1515545045]))
          (.leaf [6208,20608,2624,30788,141572,47622,141700,2564,48134,49988,141332,802842,176160,3183494657,3030926865,3776262417,4523381229,96940501]))
         (.narrow [⟨16,4,true,44441600⟩]
          (.leaf [30784,7040,75780,102660,102788,25350,86918,96772,39554,39618,76612,108564,598042,311328,1840324097,364922369,2833266193,482275625,1218660053,1695058389,492346861,1681318613,1175341525])))
        (.leaf [1556544,182400,9617412,7213188,7213316,2404870,8415620,8415748,1203206,4809412,9618244,9689108,28313624,55367706,34197536,39954554433,158723491477,184835977621,41271963349,37591992021,77533323741,3650965981]))
       (.narrow [⟨14,2,true,26664960⟩]
        (.split 1
         (.split 3
          (.split 4
           (.leaf [2105408,170880,6840324,8190212,375302,8565124,1211270,5751300,2390596,6945474,8141636,10020884,37265432,57266202,31385632,39676032529,118181904085,158857381589,124302952917,39218666989,34789482973,80763996629])
           (.leaf [41024,9088,38916,129284,129412,6918,170886,43524,35458,37570,37700,129044,684058,2242977281,7866430993,335751917,2020027093,2572718573,1441319381,170060241,1781983529,134229463]))
          (.leaf [26688,2944,43012,104708,119172,43524,21186,43844,120852,391192,688154,163872,432031233,2426947089,1897214225,671100629,96677357,1433690581,2512593389]))
         (.leaf [1910848,10164228,159812,8364164,1083782,6002948,8364420,8364548,8364804,10321940,31307800,58988570,32245792,34720063041,25929723525,9612357317,30545561109,202679797397,121418101141,11493781845,47580196565,26659406325,53314007517,64223194579]))))
      (.leaf [1355840,729216,10328068,10328196,10328324,10328452,10328580,10328708,10328900,10328084,59017242,36722720,212965803521,229452557969,57407456773,298314240405]))
     (.narrow [⟨0,6,true,30474240⟩]
      (.leaf [14400,6720,77828,28740,106628,106756,53636,107012,107140,78596,29508,106516,604186,376864,2041650689,230704641,2356162129,633357829,3102347605])))
    (.narrow [⟨0,5,true,30474240⟩,⟨0,6,true,30474240⟩,⟨17,5,true,17776640⟩]
     (.leaf [14400,6272,4672,108548,108676,98564,98692,109060,109380,110612,632858,387104,2915059201,82448721,2490379925,3169456533,67120623])))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok114 : Closed box114.1 box114.2 := closed (t := data114) (by decide +kernel)

private def box115 : ℕ × ℕ := (15290928978655972629713979079015793145243503809626171034110380490708284143593559326720,15526174039933476527635064053368017829302643604535018106096548361045878127978787749888)
private def data115 : Tree :=
  .narrow [⟨15,3,true,53329920⟩]
   (.split 2
    (.split 4
     (.leaf [979008,1261696,4913156,5625924,6981764,1161606,6371588,3557894,9929092,9929220,9929476,12005396,68599834,30552096,370604525057,38072761925,338772897429,149466780053,96532115933,68145062365,19998453211])
     (.narrow [⟨0,5,true,30474240⟩,⟨0,6,true,30474240⟩,⟨18,6,true,17776640⟩]
      (.leaf [12352,10368,57348,57412,116996,117124,96772,58116,58180,116756,663578,411680,2445297153,700466817,2557488661,3370783125])))
    (.narrow [⟨0,4,true,66027520⟩,⟨0,5,true,30474240⟩,⟨0,6,true,30474240⟩,⟨16,4,true,53329920⟩]
     (.leaf [10304,8320,120836,59652,90500,121348,121604,120852,686106,428064,3183494657,2691706389,3505000725])))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok115 : Closed box115.1 box115.2 := closed (t := data115) (by decide +kernel)

private def box116 : ℕ × ℕ := (15290928978655972629713979079015793145243503809626171034110380490708207793506144337920,15526174039933476527635064053342037240830352505346651912101543718963000107859166691328)
private def data116 : Tree :=
  .split 6
   (.split 0
    (.split 1
     (.split 2
      (.split 3
       (.split 4
        (.leaf [1484864,47232,729664,9697284,9697476,5484804,4213060,9697668,2742788,6955588,5585538,9698116,9697300,21092376,55416858,34482208,91699092993,220728231637,280059840981])
        (.leaf [1984576,92736,8452100,3068164,1231366,1364614,9306500,9306628,7211714,9306948,11042836,41209880,63103002,14260256,317167191765,44100897245,97523730909,42784909789,70286862813,19688243693,6742223325,183748570403]))
       (.leaf [20544,12864,67652,16514,2242,90372,88452,10818,19074,17156,49988,126996,583704,608282,2829600273,201338605,476940013,1177413101,825952749,1363151441,1910385133,232663517,2219094291]))
      (.split 3
       (.split 4
        (.split 5
         (.leaf [2041920,269184,6461444,2519172,1777926,2035972,2259268,3942918,8239492,8239684,6570690,7109444,1132102,9990164,41238552,57081882,24911904,84562165461,217376310997,23702608341,43503880661,57387681213,116186089949,44250087917,14057089453,21232179543])
         (.leaf [1345600,574016,154496,46272,9082884,7037060,7063812,7063940,7064068,2001540,2519748,9083652,10039316,40077336,57366554,27230240,311731701329,41759050197,90488527349,41968386525,6748213717,66240950611]))
        (.leaf [2302016,562048,169152,7104516,4102276,7829764,3209734,11039108,7311876,3478276,3337028,11683860,39536664,66764826,8833056,348846568977,121210384853,24329972189,122163479021,13250779601,102036810205,170830010665]))
       (.leaf [1271872,1069632,7211012,806980,8415492,8415620,7211780,807748,12759060,58687512,60964890,4923424,49738696209,231402391185,23286787821,45238552301,141636265453,137057274385,208068815341,176702140691,44175618387])))
     (.split 2
      (.split 3
       (.split 4
        (.leaf [14400,4224,4672,104452,100484,100612,4614,104836,68100,37444,19074,45762,15108,88900,106516,606234,370720,498146817,2512406017,2490205909,2900232661,102597085,159564253])
        (.leaf [14400,71684,4228,10502,6404,35334,14982,80260,80388,10946,72452,112660,469016,618522,221216,162602497,92810757,350884133,2359838357,480462549,603991773,1177414109,92455405,229294673,1776167389,474262819]))
       (.leaf [14400,6272,12864,94212,14598,104708,104836,88836,155668,847898,28704,2242977281,3586147841,230704769,227028613,4704972309,268447469,1982719469,356518417,2715691501,2618474771,201338347]))
      (.leaf [1714240,174656,9832452,6754436,1548678,6754564,1186310,7940484,7940612,7940868,10442772,32116760,59678746,30613536,32975232577,50760003205,12231979285,27726988949,194828060245,37849411285,44437096149,4906525141,72093086165,94123190749,26807773661,62008602067])))
    (.narrow [⟨14,2,true,8888320⟩,⟨19,5,true,8888320⟩]
     (.split 1
      (.split 3
       (.split 4
        (.leaf [1800256,569920,543936,8523780,2101508,3957060,7424388,5765636,7099010,8524548,11003924,46848024,62873626,15052832,360586626773,108352860637,70558841325,53781625309,50134822179,101204668691])
        (.leaf [2168896,646016,271552,7774212,2087042,2589318,10467716,8378884,963202,2087618,7774980,962702,12402708,47829016,62621722,4057120,195368597009,134161319645,105372692957,63486196221,47329733153,47335723537,68411357677,135055702493,243039721761]))
       (.leaf [14400,14912,90116,125188,125316,90884,147476,233496,722970,2712739329,297813505,3165144593,1627949549,806517245,1695705681,2448587245,3259750673]))
      (.leaf [1517632,617024,9816068,5793924,2644358,5794052,1092102,6254980,629188,7199236,8395524,10889236,32921624,62218266,26540064,30362584577,86663245509,86648571413,270191314517,3654922589,118245830141,45129824733,49530843411,46578053523]))))
   (.leaf [14400,4224,4672,114692,114948,115076,115204,115460,114708,655386,407584,1102126593,1550855889,1089081809,1975535109,1013984917,2229932437])
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok116 : Closed box116.1 box116.2 := closed (t := data116) (by decide +kernel)

private def box117 : ℕ × ℕ := (15290928978655972629713979079015793145249552886761272465637522054289663661564641525760,15526174039933476527635064053342037240836401582481753343628685282544455975917663879168)
private def data117 : Tree :=
  .narrow [⟨0,6,true,30474240⟩,⟨18,6,true,17776640⟩]
   (.split 0
    (.split 1
     (.split 2
      (.split 3
       (.leaf [2717760,2224132,3811396,9894148,803462,11278724,3298182,6672900,2224900,3812164,12619796,38475800,72110106,403741619729,53299131985,53299132053,6646972117,21626646221,51977747949,9750897117,142967226861,145049362901,54463240481,164253341993,35634818527])
       (.leaf [1546304,8681476,9978244,6875652,8682244,19687444,26941464,45113370,216857124353,171291198977,292210159889,225302622613,386426829345,421129095697,419864390125,127679011105,97681348905,127641070939,46976216783]))
      (.narrow [⟨16,4,true,62218240⟩]
       (.leaf [20544,104452,141572,141700,82822,104964,105220,141332,682010,1840324097,968902273,2766157329,2967484049,1430268305,678085225,900383249,4124608809,567839081,1207971287])))
     (.leaf [20544,141316,24836,141700,133636,133892,141332,768026,98336,3450936833,157206021,2762491541,3507827093,201338605,363512337,3796048161,105060705,268447195,144218395]))
    (.narrow [⟨14,2,true,8888320⟩,⟨19,5,true,8888320⟩]
     (.leaf [22592,143364,35076,119172,119300,144132,145428,12312,827418,4256243201,4510987797,557853013,873626109,434532689,3924848929,1342188891])))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok117 : Closed box117.1 box117.2 := closed (t := data117) (by decide +kernel)

private def box118 : ℕ × ℕ := (15290928978655972629713979079015793145243503809627579444633258062702446690635445288960,15526174039933476527635064053342037240836401582483161754151562854538694873046964830208)
private def data118 : Tree :=
  .narrow [⟨0,4,true,66027520⟩,⟨0,6,true,30474240⟩]
   (.leaf [20544,43584,34820,170244,170372,35588,170004,745498,1236344321,767575553,1707099777,4310307089,1153425705,1707099653,74460757,939536045,3973413457,1313020177,4429196783])
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok118 : Closed box118.1 box118.2 := closed (t := data118) (by decide +kernel)

private def box119 : ℕ × ℕ := (15290928978655972629713979079015793145243503809626171034110380490708284143593577103360,15526174039933476527635064053342037240836401582483161754151562854538771223134397595648)
private def data119 : Tree :=
  .narrow [⟨0,3,true,66027520⟩,⟨0,4,true,66027520⟩,⟨0,6,true,30474240⟩,⟨15,3,true,53329920⟩]
   (.leaf [14400,4224,4672,114692,114948,115076,115204,115460,114708,655386,407584,1102126593,1975535169,1550855701,1089081621,1013984853,2229932501])
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok119 : Closed box119.1 box119.2 := closed (t := data119) (by decide +kernel)

private def box120 : ℕ × ℕ := (15290928978655972629713979079015793145231405655353151350010342219556970963305395814400,15526174039933476527635064053368017829290545450261998421996510089894641297778074779648)
private def data120 : Tree :=
  .split 0
   (.narrow [⟨2,2,false,12697600⟩,⟨2,4,false,12697600⟩]
    (.split 1
     (.split 3
      (.split 5
       (.split 6
        (.split 2
         (.narrow [⟨2,0,false,41902080⟩,⟨2,4,false,24125440⟩]
          (.leaf [10304,20608,106500,65668,41156,16646,47494,106948,107076,64194,66308,41796,106516,612378,350240,2243970561,1558197765,2489192149,3167879637]))
         (.narrow [⟨14,0,true,46981120⟩,⟨2,4,false,19046400⟩]
          (.leaf [8256,20608,106500,106628,24838,67974,92612,107076,29314,29378,107268,106516,610330,348192,1639990785,2229286405,2424100565,3035249109])))
        (.leaf [837696,2046080,11259908,987142,1863814,11593860,5792134,7045380,7045572,7045700,5032580,6712068,11913236,68079642,20131872,243634554369,139802457605,352664432261,103161663877,100147407173,18813864437,57662102005,61083760131,149072171483]))
       (.narrow [⟨11,4,false,17776640⟩]
        (.leaf [483392,2846848,12630020,12630148,7747974,5517764,5517892,5518084,13533204,77328410,16347168,203570562561,110893221505,155445111045,443462725189,166511785493,19348334869,53106493941,79673809397,233092469211])))
      (.leaf [657472,2361472,11855876,8046724,2281734,4743558,3698948,3809798,7508420,2208518,2761542,7508548,7508740,11958292,68331546,21450784,172364940801,112503834241,34240214533,121213302469,307768602133,151412936981,78801146197,119208727005,9075284445,142495502811]))
     (.narrow [⟨13,6,true,17776640⟩,⟨15,3,true,17776640⟩]
      (.leaf [2112,65664,137220,137348,243974,139284,798746,12564697349,2415930875,2148695547]))))
   (.narrow [⟨14,2,true,17776640⟩,⟨19,5,true,17776640⟩,⟨2,4,false,12697600⟩]
    (.split 1
     (.split 3
      (.split 6
       (.split 4
        (.narrow [⟨2,0,false,59678720⟩,⟨2,2,false,6348800⟩,⟨14,0,true,64757760⟩,⟨14,2,true,11427840⟩,⟨19,5,true,11427840⟩]
         (.leaf [2176]))
        (.split 0
         (.narrow [⟨2,2,false,3809280⟩]
          (.leaf [12352,16512,3264,106500,106628,10502,31110,45380,106948,107076,62146,107268,106516,608282,354336,2378188289,1021326853,2423097045,3101559253]))
         (.narrow [⟨14,2,true,8888320⟩,⟨19,5,true,8888320⟩]
          (.leaf [14400,4224,5312,104452,14532,16646,47494,14660,90694,25286,104900,105028,66242,99076,104468,591898,360480,2311079425,1558197765,2557314773,2964566493]))))
       (.leaf [24640,32896,116740,28806,34948,190726,39492,117508,192006,116756,669722,28704,155069945,1148202629,5988028805,1424626117,1311573181,73906557,1275080189,2565476611,1110246523]))
      (.leaf [6208,28800,131076,96388,104838,22852,33286,57796,53828,35588,131092,743450,157728,2445297153,230704833,1497377029,1356871301,1356871237,4302319125,134229485,1006644733,2573521371]))
     (.narrow [⟨13,6,true,17776640⟩,⟨15,3,true,17776640⟩]
      (.leaf [4160,67712,137220,137348,227590,27014,137236,782362,1081093637,11759390981,4496305659]))))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok120 : Closed box120.1 box120.2 := closed (t := data120) (by decide +kernel)

private def box121 : ℕ × ℕ := (15290928978655972629713979079015793145243503809623354213064625346719882699422390190080,15526174039933476527635064053368017829296594527395691443000446160353211450456181424128)
private def data121 : Tree :=
  .split 5
   (.split 6
    (.split 0
     (.narrow [⟨2,2,false,3809280⟩,⟨2,4,false,39362560⟩]
      (.leaf [1028160,940160,270976,7819268,7819396,4468996,3350852,5415300,2404804,10388036,7651970,4469508,3351364,12324884,70428698,25534496,478247142913,403868321493,103306323381,44384737717,111763345885,75502279127]))
     (.split 1
      (.split 2
       (.narrow [⟨2,4,false,39362560⟩]
        (.leaf [12352,8320,2688,104452,108676,2566,45444,65988,113220,43650,19138,113412,112660,647194,376864,3183494657,2624423637,3101559253,68719037,71919967]))
       (.split 3
        (.split 4
         (.leaf [1110080,1038464,9023492,9836676,684294,813574,10488260,846598,11334212,2978434,2978498,11334404,11366420,64950298,37287968,318393828865,268912395989,298783214037,27717571005,1310556507,26543486299])
         (.leaf [18496,75780,82052,6662,84356,88644,53890,10946,88836,100372,362520,573466,340000,808500949,1822639829,1695058389,568908245,566436317]))
        (.leaf [1749056,223360,9256964,8099972,8100100,1157638,4628868,4628932,9257540,9257732,10166292,29446168,58091546,32913440,38478159489,12511626817,86380135957,113894770325,52613361365,194297498069,18548892117,25463828957,42308149725])))
      (.split 2
       (.narrow [⟨2,4,false,39362560⟩]
        (.leaf [14400,8320,4736,112644,112772,24964,86468,113220,21122,45762,113412,112660,639002,380960,3049276929,2557314773,3235776981]))
       (.leaf [1986624,555136,10438660,7471236,4057606,670342,2363780,2363844,4729412,2079426,6505220,13660180,14931992,70017050,21815328,301348177409,68143909593,418703230469,66791485701,68138154453,145118933469,46114817539,152635126235,81902380507]))))
    (.leaf [2842688,82048,1864320,11192324,4622468,6572228,4622660,4622788,4622852,9245316,11193092,11251732,24449048,64290842,14772256,124516320769,275623456389,161277940101,93430878613,16513587701,49259516405,177395573083,38019097723]))
   (.leaf [1044544,956544,9545732,3580036,4774084,1194502,4774276,4774340,4774404,4774468,4774532,9546500,10194964,35973144,58261530,29372448,132748684869,229930307925,117313646293,30228558301,30228554205])
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok121 : Closed box121.1 box121.2 := closed (t := data121) (by decide +kernel)

private def box122 : ℕ × ℕ := (15290928978655972629713979079015793145249552886758455644591766910301338567480887377920,15526174039933476527523478275548692956102767734786766191463788362667853747350582181888)
private def data122 : Tree :=
  .split 0
   (.split 1
    (.split 2
     (.split 3
      (.split 4
       (.leaf [1484864,47232,729728,9697284,5484676,4212932,9697604,9697668,9697860,5585602,2743044,6955844,9697300,21092376,55416858,34482208,91699092993,220728231637,280059840981])
       (.narrow [⟨18,6,true,8888320⟩]
        (.leaf [1800256,569984,543872,7424004,2101380,3956932,8524164,8524292,7099074,5765892,11003924,46848024,62873626,15052832,360586626773,53781629405,101204664613,108352856541,70558845403,50134820131])))
      (.split 4
       (.leaf [14400,4224,4736,104452,100484,100612,4614,104836,14852,88644,45698,19138,68356,37700,106516,606234,370720,498146817,2512406017,2490205909,2900232661,159568349,102592989])
       (.narrow [⟨18,6,true,8888320⟩]
        (.leaf [1673280,520832,193664,8200196,5458052,2816260,870918,107078,174726,8094084,107270,8094212,6019844,11382804,47345688,65042458,14624800,261668488853,13365691989,92285388501,26785407453,78209255901,76173058341,86664972763,64764552483,89120583135]))))
     (.narrow [⟨16,4,true,62218240⟩]
      (.split 3
       (.split 5
        (.leaf [1511488,373376,193664,8534020,8534148,8534276,8534404,9701956,4086402,422594,8334084,201540,9701396,32434200,55433242,32899104,249655674581,35245332949,138530032085,38256859573,6539391453,13994127837,21836159447])
        (.leaf [1876032,131712,322560,8953860,5073028,3883526,7815556,8335876,619846,7815940,10702868,37163032,61163546,30130208,50960408193,263480428101,50601486037,88735254997,17071430069,34508155357,71831835101,67815436765,37337879003]))
       (.leaf [1951808,4736,508928,8613892,4335748,3156228,4278790,7434628,2099974,1502086,7434756,658050,7435012,10522644,33409048,60133402,28665888,55389593217,49216499217,147113657877,124430861909,54223974101,50743271893,20015778261,128874369501,73989452253,38680056283]))))
    (.split 2
     (.narrow [⟨10,6,true,8888320⟩]
      (.split 3
       (.split 4
        (.leaf [22592,14976,92164,73860,18628,90500,2500,90628,2628,115394,13060,19268,137236,786458,84000,2981174785,2512406017,4503471829,92459485,2286199077,1109225949,2241704411,439213531])
        (.leaf [2633792,1507968,1561600,10307652,5652612,3860738,2300550,8737156,8737284,3861186,12945428,49760280,53669914,57809116673,15330199041,271674669573,311759202565,152612734685,75375449603,4179529987,133491306971,4312304091,173978847707,86437431775]))
       (.leaf [32832,25216,131076,118916,26884,12806,74116,58118,47620,97028,135188,772122,43040,1504779777,2915059329,3631230485,2162823445,564300253,1145348389,872426987,2639421787,435325403])))
     (.narrow [⟨16,4,true,62218240⟩]
      (.leaf [1695808,918144,422912,8355844,5947524,2408966,8475012,6068740,2409028,2822916,12509204,43626520,58460186,17795104,131561758209,149338200709,74703193621,185902581397,92501365213,126437597477,61069078235,13630277339,102238140891,140629630427]))))
   (.split 1
    (.split 2
     (.split 3
      (.split 4
       (.leaf [1984576,92800,9306116,3068036,1231366,1364614,8452484,9306692,7211650,9306884,11042836,41209880,63103002,14260256,317167191765,44100897245,97523730909,70286866909,6742227421,42784905693,19688247771,183748568355])
       (.narrow [⟨18,6,true,8888320⟩]
        (.leaf [2168896,646144,271488,10467332,2087234,2589318,7774596,7774724,2087554,963266,8379140,962702,12402708,47829016,62621722,4057120,195368596997,47335727621,134161319645,105372692957,135055706589,47329737219,243039725827,68411361755,63486200287])))
      (.leaf [1454144,40064,7987204,1017988,1114372,4125190,1512070,7108996,989958,6656516,7633668,11048980,46233624,61102106,25663520,5864173073,17543385605,273412539925,22768070933,14763961837,61270404829,152436902365,32026267987,11637262811,100328966623]))
     (.narrow [⟨16,4,true,62218240⟩]
      (.leaf [1579072,146560,9490436,6529156,4368644,2961926,7750020,7213572,7330564,11091988,35248152,63383578,25767968,30350798545,161075967493,77458323013,24323746245,77458323093,9799296725,78671700437,89353239005,60300319197,39632185611,70825202139])))
    (.leaf [124319808,38861440,697321476,444094596,222788102,30440070,877183364,877183492,697322244,1087791124,4628746264,6215954458,2623268896,20649341371989,13997980534485,997439057629,7854454114781,6447823259941,554150562267,12240859335135]))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok122 : Closed box122.1 box122.2 := closed (t := data122) (by decide +kernel)

private def box123 : ℕ × ℕ := (15290928978655972629713979079041773733715794908810311996536424495679875004161656258560,15526174039933476527523478275574673544569009756838622543408445948046390184031351062528)
private def data123 : Tree :=
  .leaf [14400,4224,4736,114692,114820,115076,115204,115460,114708,655386,407584,1102126593,1975535249,745549381,3303674181,1819291221]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok123 : Closed box123.1 box123.2 := closed (t := data123) (by decide +kernel)

private def box124 : ℕ × ℕ := (15290928978655972629713979079015793145243503809624762623587502918714121596551691141120,15526174039933476527635064053368017829302643604532201285050465295928906215643979563008)
private def data124 : Tree :=
  .split 4
   (.leaf [979008,1261696,9928708,6371460,6981892,3557894,4913540,5626308,1162118,9929220,9929476,12005396,68599834,30552096,100961109505,269672793665,38072761937,338772897301,149466779925,19998453229,68145066461,96532111837])
   (.narrow [⟨0,5,true,30474240⟩,⟨0,6,true,30474240⟩,⟨18,6,true,17776640⟩]
    (.leaf [14400,4224,4736,114692,114820,115076,115204,115460,114708,655386,407584,1102126593,1975535233,1550855701,1089081621,1013984917,2229932437]))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok124 : Closed box124.1 box124.2 := closed (t := data124) (by decide +kernel)

private def box125 : ℕ × ℕ := (15290928978655972629713979079015793145243503809623354213064953267848453167586029240320,15526174039933476527635064053368017829302643604532201285050793217057476683807618613248)
private def data125 : Tree :=
  .narrow [⟨16,4,true,53329920⟩]
   (.split 3
    (.split 5
     (.split 6
      (.split 0
       (.split 1
        (.split 2
         (.split 3
          (.split 4
           (.leaf [12352,12416,77828,116868,108996,117316,19074,39684,78660,116756,663578,413728,3183494657,2624423637,3369994709])
           (.leaf [2105408,171008,8564740,8190084,1210758,375302,6840708,8141380,6945410,5751556,2390852,10020884,37265432,57266202,31385632,39676032517,118181904085,158857381589,124302952917,80764000725,34789478877,39218664923]))
          (.leaf [1880128,102528,9259012,8102020,7940356,1157638,8933764,162244,162566,9097796,9097988,10252308,28639256,58581018,32344096,75522252417,24103110293,190063330901,50935639765,171480484309,37809136085,20088136157,50358735325,5324186075]))
         (.narrow [⟨16,4,true,44441600⟩]
          (.leaf [36928,11264,118788,118916,184710,6532,31300,68226,51906,31492,118804,571418,184352,900800001,1438664193,6658471429,2755064533,562293461,1577998805,570675929,67120675,98878163,2367515099])))
        (.leaf [2510912,235648,223872,13387780,13387908,5345540,5147012,5147204,172738,5346052,13387796,6369304,75376666,19003424,322420360705,1635393089,6684764881,362130458117,168461414661,3702015621,174170159573,23097225691,240547738075]))
       (.narrow [⟨14,2,true,26664960⟩]
        (.split 1
         (.leaf [28736,122884,123012,8454,141702,24836,45444,45636,21122,4802,47876,122900,690202,182304,1841317377,7799322117,808549077,1574547925,70794763,2505613787])
         (.leaf [22592,126980,127108,82182,153990,14596,27012,25092,43714,37636,126996,710682,1036011009,73871073,6117934597,4111806725,1342189269,1207971317,348057867,873644331,3049468379]))))
      (.leaf [1542208,604800,13312,13440,5431300,10573956,10574084,7049604,3525060,7049732,3525188,10574468,10574596,10573844,60422170,37597216,222292942337,62037968385,234888375957,305360671125]))
     (.narrow [⟨0,6,true,30474240⟩]
      (.leaf [1355840,729216,10328068,10328196,10328324,10328452,10328644,10328708,10328836,10328084,59017242,36722720,270343882257,214889934405,151681372485,14569975381,146648207701])))
    (.narrow [⟨0,5,true,30474240⟩,⟨0,6,true,30474240⟩]
     (.leaf [10304,8320,90116,59524,121220,121348,121604,120852,686106,428064,3183494657,2691706389,3505000725])))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok125 : Closed box125.1 box125.2 := closed (t := data125) (by decide +kernel)

private def box126 : ℕ × ℕ := (15290928978655972629713979079015793145243503809623354213064625346719959049509822955520,15526174039933476527635064053368017829302643604532201285050793217057553033895051378688)
private def data126 : Tree :=
  .narrow [⟨13,6,true,17776640⟩,⟨15,3,true,17776640⟩]
   (.leaf [6208,18560,23168,165892,166020,165908,948250,4391454209,3698339333,4780069125,5435829755])
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok126 : Closed box126.1 box126.2 := closed (t := data126) (by decide +kernel)

private def box127 : ℕ × ℕ := (15290928978655972629713979079015793145243503809623354213064625346719882699422407966720,15526174039933476527635064053368017829302643604532201285050793217057553033895069155328)
private def data127 : Tree :=
  .narrow [⟨14,2,true,17776640⟩,⟨19,5,true,17776640⟩]
   (.split 1
    (.split 3
     (.split 4
      (.split 6
       (.split 0
        (.split 1
         (.split 2
          (.split 3
           (.leaf [1620032,213120,8968196,7133316,494086,2079366,1866116,7723460,9589316,1866370,3703490,10201860,10201108,30885912,57358362,34678816,151408297685,264828914133,11020405213,69662243549,19895267805,14712180995])
           (.leaf [2289728,9869316,2062468,2709894,600388,5941830,3050118,3271044,5138884,8409668,8409860,10403860,32331800,59455514,29900832,13988021889,78599173765,20354967941,232878786133,19680233941,61203295965,111750810077,82969213405,38274638299,27139069403]))
          (.leaf [2496576,12351492,12351620,15038854,4116740,3506564,285124,3793476,1448578,2423490,4117252,12351508,68868122,15773728,191490967041,770625779205,126838995669,36538266069,98381606389,9801580043,269800219099]))
         (.leaf [1323072,944256,6426628,10293380,223490,2247174,4393412,4393540,3306178,5495556,3082382,15071252,80769050,18952224,408521033217,30735871737,289988429317,237717762309,77577858781,67593177565,112511019485,30743211523,313897726427]))
        (.narrow [⟨14,2,true,8888320⟩,⟨19,5,true,8888320⟩]
         (.leaf [1765440,11982852,3305604,14109062,4452610,5728902,3566020,3566148,8170178,4223748,3717262,11982868,3252248,67608602,14329888,153507350017,501116581381,78806788357,121198620381,183419225821,9819077341,91670719997,16588402947,254305055195])))
       (.leaf [14400,2176,4736,75780,112772,113092,113156,113284,76548,112660,643098,401440,1102126593,1975535105,2490379909,3236565397]))
      (.narrow [⟨0,6,true,30474240⟩,⟨18,6,true,17776640⟩]
       (.split 0
        (.split 1
         (.split 2
          (.split 3
           (.split 4
            (.leaf [16448,157700,18564,35206,10562,43396,72132,43524,72260,4738,6850,127748,157716,108568,591898,3182501377,2766157317,1772802565,480462557,3238562269,909746653,1758824963,4198705411,964874715])
            (.narrow [⟨18,6,true,8888320⟩]
             (.leaf [14400,108548,94596,94724,109316,159764,227352,716826,2779848193,2766157317,1366155781,2301813213,1715636701,750195203,414651011,3991961859,966953435,269650399])))
           (.leaf [18496,133124,32900,2438,133508,133636,148228,147476,815130,3652263425,92810769,162189829,3299362325,213102933,2970956117,92888557,286601629,440568285,148212227,843262211,4064487691]))
          (.narrow [⟨16,4,true,62218240⟩]
           (.leaf [20544,194564,196998,51588,51716,51972,194580,329754,4659889665,6188709381,2034247941,5665116677,2214604277,3899314699,610980491,2245564683,4186100187])))
         (.leaf [12352,88068,88452,88580,88836,192532,184344,571418,2175868417,2243970561,3172282629,1900026373,2031432013,2168461837,1178765789,3101002243,2923636995,306391427,3186788827]))
        (.narrow [⟨14,2,true,8888320⟩,⟨19,5,true,8888320⟩]
         (.leaf [16448,153604,88454,113028,113156,97028,153620,741402,2041650689,1103120065,2631939589,417347205,2564830917,88091077,967496325,618673749,1430268237,81802957,1342189053,745198083,970496259,1842911619,2245564683])))))
     (.narrow [⟨0,4,true,66027520⟩,⟨0,6,true,30474240⟩]
      (.leaf [10304,8320,81924,61572,123268,123396,82692,122900,704538,438304,1572881921,1707099777,1349529173,954863957,1416638165,2632585685])))
    (.narrow [⟨0,3,true,30474240⟩,⟨0,4,true,66027520⟩,⟨0,6,true,30474240⟩,⟨13,6,true,17776640⟩,⟨15,3,true,17776640⟩]
     (.leaf [1134656,348288,567936,4325380,4325508,12974468,12974596,4326148,12974100,74135578,46129184,339533121233,288172813829,374684127493])))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma ok127 : Closed box127.1 box127.2 := closed (t := data127) (by decide +kernel)

private def top : Tree :=
  .split 0
   (.narrow [⟨8,6,true,35553280⟩]
    (.split 1
     (.split 2
      (.narrow [⟨2,4,false,30474240⟩]
       (.split 3
        (.split 5
         (.split 4
          (.narrow [⟨2,0,false,15237120⟩,⟨2,2,false,15237120⟩]
           (.split 1
            (.split 3
             (.split 5
              (.known 0)
              (.split 6
               (.known 1)
               (.narrow [⟨8,0,false,17776640⟩]
                (.split 2
                 (.known 2)
                 (.known 3)))))
             (.split 5
              (.known 4)
              (.known 5)))
            (.split 3
             (.split 5
              (.known 6)
              (.known 7))
             (.known 8))))
          (.narrow [⟨16,2,true,20316160⟩,⟨18,6,true,20316160⟩,⟨2,0,false,10158080⟩]
           (.split 1
            (.known 9)
            (.split 3
             (.known 10)
             (.known 11)))))
         (.narrow [⟨11,4,false,35553280⟩]
          (.split 0
           (.known 12)
           (.narrow [⟨19,5,true,53329920⟩]
            (.split 1
             (.split 2
              (.known 13)
              (.known 14))
             (.known 15))))))
        (.known 16)))
      (.narrow [⟨16,4,true,35553280⟩,⟨11,5,true,35553280⟩]
       (.split 3
        (.split 0
         (.known 17)
         (.narrow [⟨14,2,true,53329920⟩,⟨2,4,false,12697600⟩]
          (.split 1
           (.split 3
            (.split 5
             (.known 18)
             (.narrow [⟨11,4,false,17776640⟩]
              (.split 6
               (.known 19)
               (.known 20))))
            (.known 21))
           (.split 3
            (.known 22)
            (.known 23)))))
        (.known 24))))
     (.narrow [⟨15,3,true,35553280⟩]
      (.split 2
       (.narrow [⟨2,4,false,30474240⟩]
        (.split 5
         (.split 4
          (.known 25)
          (.known 26))
         (.known 27)))
       (.known 28)))))
   (.narrow [⟨14,2,true,35553280⟩,⟨19,5,true,35553280⟩]
    (.split 1
     (.split 3
      (.split 4
       (.split 6
        (.split 0
         (.narrow [⟨2,2,false,12697600⟩,⟨2,4,false,12697600⟩]
          (.split 1
           (.split 3
            (.split 5
             (.known 29)
             (.narrow [⟨11,4,false,17776640⟩]
              (.split 6
               (.known 30)
               (.split 2
                (.known 31)
                (.known 32)))))
            (.split 5
             (.known 33)
             (.narrow [⟨11,4,false,17776640⟩]
              (.split 6
               (.known 34)
               (.known 35)))))
           (.split 3
            (.split 5
             (.known 36)
             (.known 37))
            (.known 38))))
         (.narrow [⟨14,2,true,17776640⟩,⟨19,5,true,17776640⟩,⟨2,4,false,12697600⟩]
          (.split 1
           (.known 39)
           (.known 40))))
        (.split 0
         (.narrow [⟨2,2,false,12697600⟩,⟨2,4,false,12697600⟩,⟨8,6,true,53329920⟩]
          (.split 1
           (.split 3
            (.known 41)
            (.known 42))
           (.known 43)))
         (.known 44)))
       (.narrow [⟨18,6,true,35553280⟩]
        (.split 0
         (.split 1
          (.split 2
           (.split 3
            (.split 4
             (.split 5
              (.known 45)
              (.split 6
               (.known 46)
               (.split 0
                (.known 47)
                (.known 48))))
             (.narrow [⟨18,6,true,17776640⟩]
              (.split 5
               (.known 49)
               (.split 0
                (.known 50)
                (.known 51)))))
            (.split 4
             (.split 5
              (.split 6
               (.known 52)
               (.known 53))
              (.known 54))
             (.narrow [⟨18,6,true,17776640⟩]
              (.split 5
               (.split 0
                (.known 55)
                (.known 56))
               (.known 57)))))
           (.narrow [⟨16,4,true,53329920⟩]
            (.split 3
             (.split 5
              (.split 6
               (.known 58)
               (.split 0
                (.split 1
                 (.known 59)
                 (.known 60))
                (.narrow [⟨14,2,true,26664960⟩]
                 (.split 1
                  (.known 61)
                  (.known 62)))))
              (.split 6
               (.split 0
                (.split 1
                 (.split 2
                  (.known 63)
                  (.known 64))
                 (.known 65))
                (.known 66))
               (.split 0
                (.split 1
                 (.split 2
                  (.known 67)
                  (.known 68))
                 (.known 69))
                (.known 70))))
             (.split 5
              (.split 6
               (.split 0
                (.known 71)
                (.known 72))
               (.known 73))
              (.split 6
               (.split 0
                (.known 74)
                (.known 75))
               (.known 76))))))
          (.split 2
           (.split 3
            (.split 4
             (.split 5
              (.split 6
               (.known 77)
               (.known 78))
              (.split 6
               (.known 79)
               (.known 80)))
             (.narrow [⟨18,6,true,17776640⟩]
              (.split 5
               (.split 0
                (.known 81)
                (.known 82))
               (.known 83))))
            (.split 4
             (.known 84)
             (.known 85)))
           (.narrow [⟨16,4,true,53329920⟩]
            (.split 3
             (.split 5
              (.split 6
               (.split 0
                (.known 86)
                (.known 87))
               (.known 88))
              (.split 6
               (.split 0
                (.known 89)
                (.known 90))
               (.known 91)))
             (.known 92)))))
         (.narrow [⟨14,2,true,17776640⟩,⟨19,5,true,17776640⟩]
          (.split 1
           (.split 3
            (.split 4
             (.split 6
              (.known 93)
              (.split 0
               (.split 1
                (.known 94)
                (.known 95))
               (.known 96)))
             (.narrow [⟨18,6,true,17776640⟩]
              (.split 0
               (.known 97)
               (.known 98))))
            (.split 4
             (.split 6
              (.split 0
               (.split 1
                (.known 99)
                (.known 100))
               (.known 101))
              (.known 102))
             (.known 103)))
           (.split 3
            (.split 4
             (.split 6
              (.split 0
               (.known 104)
               (.known 105))
              (.known 106))
             (.known 107))
            (.split 4
             (.known 108)
             (.known 109))))))))
      (.split 4
       (.known 110)
       (.narrow [⟨0,6,true,66027520⟩,⟨18,6,true,35553280⟩]
        (.split 0
         (.split 1
          (.split 2
           (.split 3
            (.split 4
             (.known 111)
             (.known 112))
            (.known 113))
           (.known 114))
          (.known 115))
         (.narrow [⟨14,2,true,17776640⟩,⟨19,5,true,17776640⟩]
          (.split 1
           (.split 3
            (.split 4
             (.known 116)
             (.known 117))
            (.known 118))
           (.known 119)))))))
     (.narrow [⟨13,6,true,35553280⟩,⟨15,3,true,35553280⟩]
      (.split 4
       (.known 120)
       (.split 0
        (.split 1
         (.split 2
          (.split 3
           (.split 4
            (.known 121)
            (.narrow [⟨18,6,true,17776640⟩]
             (.split 5
              (.known 122)
              (.known 123))))
           (.known 124))
          (.known 125))
         (.known 126))
        (.known 127))))))

private def boxes : List (ℕ × ℕ) :=
  [box0,box1,box2,box3,box4,box5,box6,box7,box8,box9,box10,box11,box12,box13,box14,box15,box16,box17,box18,box19,box20,box21,box22,box23,box24,box25,box26,box27,box28,box29,box30,box31,box32,box33,box34,box35,box36,box37,box38,box39,box40,box41,box42,box43,box44,box45,box46,box47,box48,box49,box50,box51,box52,box53,box54,box55,box56,box57,box58,box59,box60,box61,box62,box63,box64,box65,box66,box67,box68,box69,box70,box71,box72,box73,box74,box75,box76,box77,box78,box79,box80,box81,box82,box83,box84,box85,box86,box87,box88,box89,box90,box91,box92,box93,box94,box95,box96,box97,box98,box99,box100,box101,box102,box103,box104,box105,box106,box107,box108,box109,box110,box111,box112,box113,box114,box115,box116,box117,box118,box119,box120,box121,box122,box123,box124,box125,box126,box127]

private lemma boxes_closed : AllClosed boxes :=
  ⟨ok0,ok1,ok2,ok3,ok4,ok5,ok6,ok7,ok8,ok9,ok10,ok11,ok12,ok13,ok14,ok15,ok16,ok17,ok18,ok19,ok20,ok21,ok22,ok23,ok24,ok25,ok26,ok27,ok28,ok29,ok30,ok31,ok32,ok33,ok34,ok35,ok36,ok37,ok38,ok39,ok40,ok41,ok42,ok43,ok44,ok45,ok46,ok47,ok48,ok49,ok50,ok51,ok52,ok53,ok54,ok55,ok56,ok57,ok58,ok59,ok60,ok61,ok62,ok63,ok64,ok65,ok66,ok67,ok68,ok69,ok70,ok71,ok72,ok73,ok74,ok75,ok76,ok77,ok78,ok79,ok80,ok81,ok82,ok83,ok84,ok85,ok86,ok87,ok88,ok89,ok90,ok91,ok92,ok93,ok94,ok95,ok96,ok97,ok98,ok99,ok100,ok101,ok102,ok103,ok104,ok105,ok106,ok107,ok108,ok109,ok110,ok111,ok112,ok113,ok114,ok115,ok116,ok117,ok118,ok119,ok120,ok121,ok122,ok123,ok124,ok125,ok126,ok127,trivial⟩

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
  refine ⟨?_,geo_scaled hv,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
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
private lemma top_closed : Closed 15290928978655972629713979079015793145231405655353151350010342219556818263130494730240 15526174039933476527858235609006667575702395344023071472224802925836798906809142018048 :=
  check_sound boxes_closed top (by decide +kernel)

private lemma closeModel {v : Point} (hv : Model v) (hb : InMass initial v) : False := by
  have hd : (denom:ℚ) = 406323200 := by norm_num [denom]
  have pos : (0:ℚ)<406323200 := by norm_num
  have hs (i : MId) : scaled v i.val = 406323200*v (Fin.castLE (by decide : 9≤31) i) := by
    simp only [scaled,show i.val<31 by omega,i.isLt,dif_pos,if_pos]
    rfl
  have ends : ∀ i : MId,G 15290928978655972629713979079015793145231405655353151350010342219556818263130494730240 i.val = initial.l i ∧ G 15526174039933476527858235609006667575702395344023071472224802925836798906809142018048 i.val = initial.u i := by decide +kernel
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
  1/4 < a → a ≤ 13/50 → 8/25 < b → b < 69/200 → 13/40 < b → b ≤ 33/100 →
  a+b+∑ j,s j=1 → a < k → k ≤ b → 15/31 ≤ a+k → (∀ j,t j ≤ k) →
  (∀ j,0<s j) → (∀ j,b+q j < 1/2) →
  3/500 < r → r < 11/250 → 197/2000 < z+X+Y+r → z+X+Y+r ≤ 1/9 →
  0 ≤ z → z+X ≤ a*b → z+Y ≤ a*b →
  (∀ j,0 ≤ L j ∧ 0 ≤ R j) →
  (∀ j,L j ≤ s j*(1/2-b-q j) ∧ R j ≤ s j*(1/2-a-q j)) →
  (∀ j,L j+R j+s j*q j ≤ (69/200)*s j) →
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
    hcap hd hp hadj haZ hbZ hpeak horder hpeakA hpeakB tA tB cut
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
  have el (j : Fin 7) : ev (Erdos128H2Certificate.L j) v = L j := by simpa only [Erdos128H2Certificate.L,ev_V] using vl j
  have er (j : Fin 7) : ev (Erdos128H2Certificate.R j) v = R j := by simpa only [Erdos128H2Certificate.R,ev_V] using vr j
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
  have ePL (j : Fin 7) : ev (ST Erdos128H2Certificate.L j) v = L j+L (j+2)+L (j+4) := by
    simp only [ST,ev_cat,el]
  have ePR (j : Fin 7) : ev (ST Erdos128H2Certificate.R j) v = R j+R (j+2)+R (j+4) := by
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
    refine ⟨hgeo,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,hall,?_,?_,?_,?_,?_⟩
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
    have hL : (initial.l 8:ℚ)/denom = 13/40 := by decide +kernel
    have hU : (initial.u 8:ℚ)/denom = 33/100 := by decide +kernel
    rw [hL,hU]
    exact ⟨bmin.le,bbound⟩

end Erdos128H2Certificate

set_option maxHeartbeats 6000000 in
theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have bmin : (13/40 : ℚ) < b := by
    have h : (13:ℚ)*N < 40*(b₀:ℚ) := by dsimp only [N]; exact_mod_cast hn.2.1
    exact (lt_div_iff₀ Np).2 (by linarith only [h])
  have bbound : b ≤ (33/100 : ℚ) := by
    have h : (100:ℚ)*(b₀:ℚ) ≤ 33*N := by dsimp only [N]; exact_mod_cast hn.2.2
    exact (div_le_iff₀ Np).2 (by linarith only [h])
  exact Erdos128H2Certificate.fromMass Erdos128H2Certificate.closeModel a b z s L R a4 amin blo bmax bmin bbound
    mass kmin kmax kc ktop spos bq elo ehi denlo denhi PosZ capA capB Pos cap deg
    (fun j => ⟨pair j (j+1) (Or.inl rfl),pair j (j+3) (Or.inr rfl)⟩) link
    rootA rootB pcut pord pcA pcB tcA tcB bad
