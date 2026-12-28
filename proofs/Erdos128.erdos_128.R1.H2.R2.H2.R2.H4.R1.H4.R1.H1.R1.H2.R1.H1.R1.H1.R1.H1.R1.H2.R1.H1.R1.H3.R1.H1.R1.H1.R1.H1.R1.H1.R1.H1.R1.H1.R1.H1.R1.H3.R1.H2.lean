import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1

/-!
The masses lie in a box. A decision tree cuts the box into small boxes. For each small box, a
nonnegative combination of the model inequalities contradicts the bounds of the box. The kernel
checks all combinations with natural-number arithmetic.
-/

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

private structure Row where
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
  | 2 => ⟨A ++ times (-1) B,0⟩
  | 3 => ⟨B ++ times (-1) K,0⟩
  | 4 => ⟨times (-1) (A++K),-1/2⟩
  | 5 => ⟨K,9/25⟩
  | 6 => ⟨times (-1) (A++B),-1/2⟩
  | 13 => ⟨S 4 ++ times (-1) (S 0),0⟩
  | 14 => ⟨QN 0 ++ B,1/2⟩
  | 15 => ⟨QN 2 ++ B,1/2⟩
  | 16 => ⟨QN 4 ++ B,1/2⟩
  | 17 => ⟨S 1 ++ K ++ A ++ B,1⟩
  | 18 => ⟨S 3 ++ K ++ A ++ B,1⟩
  | 19 => ⟨S 5 ++ K ++ A ++ B,1⟩
  | 20 => ⟨S 6 ++ K ++ A ++ B,1⟩
  | 21 => ⟨S 5 ++ times (-1) (S 4),0⟩
  | 22 => ⟨S 6 ++ times (-1) (S 0),0⟩
  | j => if j<13 then ⟨T (Fin.ofNat 7 (j-6))++times (-1) K,0⟩ else ⟨[],0⟩

-- The normalized constraints needed by the certificate.
private def omitMass (j : Option (Fin 7)) : Lin := j.elim [] S

private def omitEdges (j : Option (Fin 7)) : Lin :=
  EC ++ times (-1) (j.elim [] (fun k => C k ++ C (k-1)))

private structure Model (v : Point) : Prop where
  geo : ∀ i : Nat, Holds (geom i) v
  cyc : ∀ j, v (ci j) = v (mi j)*v (mi (j+1))
  capL : ∀ j, ev (L j) v ≤ ev (S j) v*max 0 (1/2-ev (QN j++B) v)
  capR : ∀ j, ev (R j) v ≤ ev (S j) v*max 0 (1/2-ev (QN j++A) v)
  capPair : ∀ j k, k=j+1 ∨ k=j+3 →
    ev (L k++R k) v ≤ ev (S k) v*(1/2+ev (times (-1) (T j)) v)
  rootCap : ∀ s : Bool, ev (Z++if s then ER else EL) v ≤ ev A v*(0+ev B v)
  deg : ∀ j, ev (C j++C (j-1)++L j++R j) v ≤ (69/200)*ev (S j) v
  cycleLo : 11/100 ≤ ev EC v+(9/50)*ev (A++B) v
  cycleHi : ev EC v ≤ 11/250
  totalLo : 197/2000 ≤ ev TOT v
  totalHi : ev TOT v ≤ 1/9
  rootA : (1/50)*ev A v ≤ (1/2-ev B v)*ev Z v
  rootB : (1/50)*ev B v ≤ (1/2-ev A v)*ev Z v
  zLo : (2/25)*ev (A++B) v-ev Z v ≤ 1/50
  triple : ev (A++B) v/50 ≤ (1/2-ev K v)*(1/9-ev (Z++EC) v)
  removed : ∀ j : Option (Fin 7), ev B v / 50 ≤
    ev B v * ev (omitEdges j) v +
      (ev A v*ev B v-ev Z v)*(ev (A++B++omitMass j) v-1/2)
  linCap : ∀ j, j=0 ∨ j=2 ∨ j=4 → ∀ root : Bool,
    ev ((if root then R j else L j)++C j++C (j-1)) v ≤
      ev (S j) v*(1/2+ev (times (-1) (if root then A else B)) v)
  triA : ∀ j, j=0 ∨ 1/2 ≤ ev (A++T j) v →
    (1/50)*ev A v ≤ (1/2-ev (T j) v)*ev (ST L j) v
  triB : ∀ j, j=0 ∨ 1/2 ≤ ev (B++T j) v →
    (1/50)*ev B v ≤ (1/2-ev (T j) v)*ev (ST R j) v
  nonneg : ∀ i, 0 ≤ v i
  capZ : v 30 ≤ v 7*v 8
  capLA : ∀ j, v (li j) ≤ v 7*v (mi j)
  capRB : ∀ j, v (ri j) ≤ v 8*v (mi j)
  wcut : ∀ (a b : ℚ) (w : Fin 7 → ℚ), 0 ≤ a → a ≤ 1 → 0 ≤ b → b ≤ 1 →
    (∀ j,0 ≤ w j ∧ w j ≤ 1) →
    1/50 ≤ (∑ j,w j*w (j+1)*v (ci j))+(∑ j,a*w j*v (li j))+
      (∑ j,b*w j*v (ri j))+a*b*v 30
      +(69/200)*max 0 (1/2-((∑ j,w j*v (mi j))+a*v 7+b*v 8))

private abbrev MId := Fin 9

private abbrev Ends := MId → Nat

private def denom : Nat := 31 * 200 * 2^16

private structure Box where
  l : Ends
  u : Ends

private def InMass (b : Box) (v : Point) : Prop :=
  ∀ i : MId, (b.l i : ℚ)/denom ≤ v (Fin.castLE (by decide : 9≤31) i) ∧
    v (Fin.castLE (by decide : 9≤31) i) ≤ (b.u i : ℚ)/denom

private def initial : Box := ⟨![10158080,0,71106560,0,0,0,0,97517568,101580800],![50790400,101580800,81264640,101580800,50790400,101580800,101580800,101580800,105644032]⟩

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
private structure NRow where
  s : ℕ
  P : ℕ
  N : ℕ
  a : ℕ
  b : ℕ

private def zeroRow : NRow := ⟨0,0,0,0,0⟩

-- For each geometric row: 9 bits of positive terms, 9 bits of negative terms, and both constants
-- in units of `D/1600`.
private def geoTable : ℕ := 0x240000000202000190001d500190001b5001900019d0019000197000c800128000c80010a000c80014200000002100000002a4a00000020200000000a42000000282800000002400000002a2a640003000000090000156400012a000000002b000000020080c80003fe0000190001ff
private def geoE (r : ℕ) : ℕ := Nat.mod (Nat.div geoTable (Nat.pow 1099511627776 r)) 1099511627776
private def geoP (r : ℕ) : ℕ := Nat.mod (geoE r) 512
private def geoN (r : ℕ) : ℕ := Nat.mod (Nat.div (geoE r) 512) 512
private def geoA (r : ℕ) : ℕ := Nat.mul 253952 (Nat.mod (Nat.div (geoE r) 262144) 2048)
private def geoB (r : ℕ) : ℕ := Nat.mul 253952 (Nat.div (geoE r) 536870912)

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

private def near (B j r : ℕ) : ℕ :=
  Nat.add (G B (Nat.mod (Nat.add j 1) 7)) (Nat.add (G B (Nat.mod (Nat.add j 6) 7)) (G B (Nat.sub 8 r)))

private def edge (r j : ℕ) : ℕ := U (Nat.add 16 (Nat.add (Nat.mul 2 j) r))

private def rowCap (L H : ℕ) (j r t : ℕ) : NRow :=
  let B := cond (Nat.beq t 0) L H
  let p := G B j
  let q := near B j r
  cond (Nat.ble (near H j r) 203161600)
    ⟨Nat.mul 2304 D,
      Nat.add (edge r j) (Nat.add (Nat.mul p (Nat.add (U (Nat.mod (Nat.add j 1) 7))
        (Nat.add (U (Nat.mod (Nat.add j 6) 7)) (U (Nat.sub 8 r))))) (Nat.mul q (U j))),
      Nat.mul 203161600 (U j),Nat.mul p q,0⟩ zeroRow

private def rowFlat (L : ℕ) (j r : ℕ) : NRow :=
  ⟨Nat.mul 2304 D,edge r j,Nat.mul (Nat.sub 203161600 (near L j r)) (U j),0,0⟩

private def rowTot : NRow :=
  ⟨Nat.mul 256 D,
    Nat.mul 9 (Nat.add (S7 fun i => U (Nat.add 9 i)) (Nat.add (S7 fun i => U (Nat.add 16 (Nat.mul 2 i)))
      (Nat.add (S7 fun i => U (Nat.add 17 (Nat.mul 2 i))) (U 30)))),0,Nat.mul D D,0⟩

private def rowElo : NRow :=
  ⟨Nat.mul 2304 D,0,Nat.add (S7 fun i => U (Nat.add 9 i)) (Nat.mul 73138176 (Nat.add (U 7) (U 8))),
    0,18160839714406400⟩

private def rowZ : NRow :=
  ⟨Nat.mul 2304 D,Nat.mul 32505856 (Nat.add (U 7) (U 8)),U 30,3301970857164800,0⟩

-- `m/50 ≤ (1/2-t)*e`, with `t` replaced by a lower bound.
private def rowTri (L : ℕ) (j r : ℕ) : NRow :=
  let k := Nat.mod (Nat.add j 2) 7
  let l := Nat.mod (Nat.add j 4) 7
  let t := Nat.add (G L j) (Nat.add (G L k) (G L l))
  let e := Nat.add (edge r j) (Nat.add (edge r k) (edge r l))
  cond (cond (Nat.beq j 0) true (Nat.ble 203161600 (Nat.add (G L (Nat.add 7 r)) t)))
    ⟨2304,Nat.add (Nat.mul 3301970857164800 (U (Nat.add 7 r))) (Nat.mul t e),Nat.mul 203161600 e,0,0⟩
    zeroRow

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

private def rowCut (L H n f : ℕ) : NRow :=
  let w := cutW n (Nat.mod (Nat.div n 512) 10) f
  let q := cutLow L H w
  cond (Nat.ble f 4096) (cutRow q (slope 832149913600 q (cutHigh L H w)) w) zeroRow

private def cdiv (a b : ℕ) : ℕ := Nat.div (Nat.sub (Nat.add a (Nat.max 1 b)) 1) (Nat.max 1 b)

-- The fractional weight of vertex `j` that puts half of the mass in the cut. No proof uses this choice.
private def frac (L H m j : ℕ) (up : Bool) : ℕ :=
  let lo := mask m (G L)
  let d := Nat.mul 2 (Nat.add (G L j) (G H j))
  Nat.min 4096 (cond up
    (Nat.min (cdiv (Nat.mul 4096 (Nat.sub 203161600 lo)) (G L j))
      (cdiv (Nat.mul 4096 (Nat.sub (Nat.sub (S9 (G H)) (mask m (G H))) 203161600)) (G H j)))
    (Nat.div (Nat.add (Nat.mul 8192 (Nat.sub (Nat.sub D lo) (mask m (G H)))) (Nat.div d 2)) d))

private def rowRel (L H n : ℕ) : NRow :=
  let i := Nat.div n 512
  let j := Nat.mod i 9
  let m := Nat.mod n 512
  rowCut L H (Nat.add m (Nat.mul 512 j)) (frac L H m j (Nat.ble 9 i))

-- Tags below 1024 are model rows. Larger tags are cuts.
private def rowOf (L H n : ℕ) : NRow :=
  cond (Nat.ble 1024 n)
    (cond (Nat.ble 16384 n) (rowCut L H (Nat.sub n 16384) (Nat.div (Nat.sub n 16384) 5120))
      (rowRel L H (Nat.sub n 1024)))
    (let t := Nat.mod n 32
     let a := Nat.div n 32
     let r := Nat.mod a 2
     let j := Nat.mod (Nat.div a 2) 7
     cond (Nat.beq t 2) (rowCycLo L H j r)
      (cond (Nat.beq t 4) (rowFlat L j r)
      (cond (Nat.beq t 16) (rowTri L j r)
      (cond (Nat.beq t 0) (rowGeo a)
      (cond (Nat.beq t 10) rowTot
      (cond (Nat.beq t 3) (rowCap L H (Nat.mod (Nat.div a 4) 7) (Nat.mod (Nat.div a 2) 2) r)
      (cond (Nat.beq t 1) (rowCyc L H j r)
      (cond (Nat.beq t 13) rowZ
      (cond (Nat.beq t 9) rowElo zeroRow)))))))))

private def dig (P i : ℕ) : ℕ := Nat.mod (Nat.div P (Nat.pow X i)) X

private def topEnd (H i : ℕ) : ℕ :=
  cond (Nat.beq i 14) (Nat.mul (G H 7) (G H 8)) (Nat.mul (G H (Nat.div i 2)) (G H (Nat.add 7 (Nat.mod i 2))))

private def sumTo (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => Nat.add (sumTo f k) (f k)

private def massProd (B i : ℕ) : ℕ :=
  cond (Nat.ble 9 i) (Nat.mul (G B (Nat.sub i 9)) (G B (Nat.mod (Nat.sub i 8) 7))) (G B i)

private def finish (L H P N a b : ℕ) : Bool :=
  cond (Nat.blt (Nat.div P (Nat.pow X 31)) X) (cond (Nat.blt (Nat.div N (Nat.pow X 31)) X)
    (Nat.blt
      (Nat.add a (Nat.add (sumTo (fun i => Nat.mul (Nat.sub (dig N i) (dig P i)) (massProd H i)) 16)
        (sumTo (fun i => Nat.mul (Nat.sub (dig N (Nat.add 16 i)) (dig P (Nat.add 16 i))) (topEnd H i)) 15)))
      (Nat.add b (sumTo (fun i => Nat.mul (Nat.sub (dig P i) (dig N i)) (massProd L i)) 16)))
    false) false

private def leafOK (L H : ℕ) : List (ℕ × ℕ) → ℕ → ℕ → ℕ → ℕ → Bool
  | [],P,N,a,b => finish L H P N a b
  | e::es,P,N,a,b =>
    let r := rowOf L H e.2
    let n := Nat.mul e.1 r.s
    leafOK L H es (Nat.add P (Nat.mul n r.P)) (Nat.add N (Nat.mul n r.N))
      (Nat.add a (Nat.mul n r.a)) (Nat.add b (Nat.mul n r.b))

-- The best endpoint for mass `k` from the geometric row `r`, and its check.
private def endpoint (L H r k : ℕ) (up : Bool) : ℕ :=
  cond up (Nat.sub (Nat.add (Nat.add (mask (geoN r) (G H)) (geoA r)) (G L k))
      (Nat.add (geoB r) (mask (geoP r) (G L))))
    (Nat.sub (Nat.add (Nat.add (mask (geoP r) (G L)) (geoB r)) (G H k))
      (Nat.add (geoA r) (mask (geoN r) (G H))))

private def stepOK (L H r k : ℕ) (up : Bool) (e : ℕ) : Bool :=
  cond (Nat.ble k 8) (cond (Nat.blt e M)
    (cond up
      (cond (Nat.beq (bit (geoP r) k) 1)
        (Nat.ble (Nat.add (Nat.add (mask (geoN r) (G H)) (geoA r)) (G L k))
          (Nat.add (Nat.add e (geoB r)) (mask (geoP r) (G L)))) false)
      (cond (Nat.beq (bit (geoN r) k) 1)
        (Nat.ble (Nat.add (Nat.add e (geoA r)) (mask (geoN r) (G H)))
          (Nat.add (Nat.add (mask (geoP r) (G L)) (geoB r)) (G H k))) false)) false) false

private inductive Tree
  | leaf (c : List (ℕ × ℕ))
  | narrow (r k : ℕ) (up : Bool) (sub : Tree)
  | split (i : ℕ) (left right : Tree)
  | known (n : ℕ)

private def mid (L H i : ℕ) : ℕ := Nat.div (Nat.add (G L i) (G H i)) 2

private def isKnown (L H : ℕ) : List (ℕ × ℕ) → ℕ → Bool
  | [],_ => false
  | p::ps,n => cond (Nat.beq n 0) (cond (Nat.beq L p.1) (Nat.beq H p.2) false)
      (isKnown L H ps (Nat.pred n))

-- Evaluate `n` before the call of `k`.
private noncomputable def force {α : Type} (n : ℕ) (k : ℕ → α) : α :=
  Nat.rec (k 0) (fun m _ => k (Nat.succ m)) n

private noncomputable def check (ks : List (ℕ × ℕ)) : Tree → ℕ → ℕ → Bool
  | .leaf c,L,H => leafOK L H c 0 0 0 0
  | .narrow r k up t,L,H => force (endpoint L H r k up) fun e => cond (stepOK L H r k up e)
      (cond up (force (setf H k e) fun H => check ks t L H) (force (setf L k e) fun L => check ks t L H)) false
  | .split i l r,L,H => cond (Nat.ble i 8) (force (mid L H i) fun m =>
      cond (force (setf H i m) fun H => check ks l L H) (force (setf L i m) fun L => check ks r L H) false) false
  | .known n,L,H => isKnown L H ks n

/-! The certificates are entropy coded: one number holds the symbols of a tree. A symbol with
frequency `f` and offset `c` out of 4096 maps the state `x` to `f*(x/4096)+x%4096-c`. No proof
depends on the decoder. -/

private inductive Code
  | s (a f c : ℕ)
  | f (t : ℕ) (l r : Code)

private noncomputable def sym {α : Type} (c : Code) (x : ℕ) (k : ℕ → ℕ → α) : α :=
  force (Nat.mod x 4096) fun q => @Code.rec (fun _ => α)
    (fun a f c => force (Nat.sub (Nat.add (Nat.mul f (Nat.div x 4096)) q) c) (k a))
    (fun t _ _ a b => cond (Nat.blt q t) a b) c

private noncomputable def raw {α : Type} (n x : ℕ) (k : ℕ → ℕ → α) : α :=
  force (Nat.mod x (Nat.pow 2 n)) fun v => force (Nat.div x (Nat.pow 2 n)) (k v)

private def nodeCode : Code := .f 1785 (.f 800 (.f 372 (.f 178 (.s 6 178 0) (.f 274 (.s 33 96 178) (.s 8 98 274))) (.f 577 (.f 472 (.f 422 (.s 24 50 372) (.f 446 (.f 434 (.s 531 12 422) (.s 541 12 434)) (.s 21 26 446))) (.s 26 105 472)) (.f 684 (.f 628 (.s 35 51 577) (.f 655 (.f 641 (.s 15 13 628) (.f 648 (.s 38 7 641) (.s 539 7 648))) (.s 17 29 655))) (.f 742 (.s 16 58 684) (.f 771 (.s 20 29 742) (.s 604 29 771)))))) (.f 1283 (.f 1041 (.f 920 (.s 670 120 800) (.s 32 121 920)) (.s 4 242 1041)) (.f 1531 (.s 1 248 1283) (.s 3 254 1531)))) (.f 2859 (.f 2302 (.f 2039 (.f 1912 (.s 7 127 1785) (.s 637 127 1912)) (.f 2169 (.f 2102 (.f 2070 (.f 2054 (.f 2046 (.f 2042 (.s 790 3 2039) (.s 535 4 2042)) (.f 2050 (.f 2048 (.s 10 2 2046) (.s 545 2 2048)) (.f 2052 (.s 547 2 2050) (.s 719 2 2052)))) (.s 520 16 2054)) (.f 2086 (.s 533 16 2070) (.s 543 16 2086))) (.f 2135 (.s 36 33 2102) (.f 2152 (.s 19 17 2135) (.s 522 17 2152)))) (.s 27 133 2169))) (.f 2572 (.f 2436 (.s 31 134 2302) (.s 28 136 2436)) (.f 2712 (.f 2641 (.f 2606 (.f 2589 (.s 537 17 2572) (.s 747 17 2589)) (.s 22 35 2606)) (.f 2676 (.s 512 35 2641) (.s 612 36 2676))) (.s 30 147 2712)))) (.f 3446 (.f 3147 (.s 0 288 2859) (.f 3294 (.f 3220 (.s 25 73 3147) (.s 34 74 3220)) (.s 29 152 3294))) (.f 3753 (.f 3598 (.s 722 152 3446) (.f 3672 (.f 3634 (.f 3616 (.s 18 18 3598) (.s 524 18 3616)) (.f 3652 (.f 3643 (.s 514 9 3634) (.f 3647 (.f 3645 (.f 3644 (.s 2 1 3643) (.s 13 1 3644)) (.f 3646 (.s 39 1 3645) (.s 575 1 3646))) (.f 3649 (.f 3648 (.s 778 1 3647) (.s 812 1 3648)) (.s 14 3 3649)))) (.s 37 20 3652))) (.s 756 81 3672))) (.f 3922 (.s 5 169 3753) (.f 4005 (.f 3963 (.s 23 41 3922) (.s 902 42 3963)) (.f 4048 (.f 4026 (.s 608 21 4005) (.f 4036 (.s 516 10 4026) (.s 526 12 4036))) (.s 657 48 4048)))))))

private def tagCode : Code := .f 1730 (.f 828 (.s 9216 828 0) (.f 1256 (.f 1041 (.f 932 (.f 877 (.s 13 49 828) (.f 904 (.f 890 (.f 883 (.f 880 (.s 8704 3 877) (.f 881 (.s 18944 1 880) (.s 1 2 881))) (.s 7680 7 883)) (.s 193 14 890)) (.s 144 28 904))) (.s 196 109 932)) (.s 10 215 1041)) (.f 1488 (.f 1371 (.f 1313 (.f 1284 (.f 1270 (.s 256 14 1256) (.s 385 14 1270)) (.s 176 29 1284)) (.s 289 58 1313)) (.s 66 117 1371)) (.f 1608 (.s 5120 120 1488) (.s 68 122 1608))))) (.f 2783 (.f 2246 (.f 1977 (.f 1853 (.s 130 123 1730) (.f 1915 (.s 16 62 1853) (.f 1945 (.f 1930 (.s 257 15 1915) (.s 20992 15 1930)) (.f 1961 (.s 483 16 1945) (.s 5632 16 1961))))) (.f 2108 (.f 2042 (.f 2009 (.f 1993 (.f 1985 (.s 419 8 1977) (.f 1989 (.s 0 4 1985) (.s 129 4 1989))) (.f 2001 (.f 1997 (.s 192 4 1993) (.s 20480 4 1997)) (.f 2005 (.f 2003 (.s 321 2 2001) (.s 1024 2 2003)) (.f 2007 (.s 2048 2 2005) (.f 2008 (.s 96 1 2007) (.s 128 1 2008)))))) (.f 2025 (.f 2017 (.f 2013 (.f 2011 (.f 2010 (.s 195 1 2009) (.s 225 1 2010)) (.f 2012 (.s 227 1 2011) (.s 260 1 2012))) (.f 2015 (.f 2014 (.s 288 1 2013) (.s 324 1 2014)) (.f 2016 (.s 388 1 2015) (.s 643 1 2016)))) (.f 2021 (.f 2019 (.f 2018 (.s 835 1 2017) (.s 867 1 2018)) (.f 2020 (.s 1536 1 2019) (.s 2560 1 2020))) (.f 2023 (.f 2022 (.s 3072 1 2021) (.s 3584 1 2022)) (.f 2024 (.s 4096 1 2023) (.s 6144 1 2024))))) (.s 258 17 2025))) (.s 322 66 2042)) (.f 2177 (.s 48 69 2108) (.s 418 69 2177)))) (.s 9728 537 2246)) (.f 3378 (.f 3069 (.f 2923 (.s 100 140 2783) (.f 2995 (.s 194 72 2923) (.s 2 74 2995))) (.f 3220 (.f 3143 (.f 3105 (.s 451 36 3069) (.s 368 38 3105)) (.f 3181 (.f 3162 (.s 6656 19 3143) (.f 3171 (.f 3166 (.f 3164 (.f 3163 (.s 7168 1 3162) (.s 16384 1 3163)) (.f 3165 (.s 17408 1 3164) (.s 18432 1 3165))) (.s 353 5 3166)) (.s 9 10 3171))) (.s 336 39 3181))) (.f 3298 (.s 386 78 3220) (.f 3338 (.s 98 40 3298) (.s 162 40 3338))))) (.f 3727 (.f 3551 (.s 32 173 3378) (.f 3637 (.f 3594 (.s 226 43 3551) (.f 3615 (.f 3604 (.s 416 10 3594) (.s 387 11 3604)) (.s 34 22 3615))) (.s 228 90 3637))) (.f 3904 (.s 4608 177 3727) (.f 3997 (.f 3950 (.s 290 46 3904) (.f 3973 (.f 3961 (.f 3955 (.s 19968 5 3950) (.s 160 6 3955)) (.s 33 12 3961)) (.f 3985 (.s 352 12 3973) (.f 3991 (.s 417 6 3985) (.f 3994 (.s 97 3 3991) (.s 8192 3 3994)))))) (.s 354 99 3997))))))

private def maskCode : Code := .f 1667 (.f 812 (.f 383 (.f 190 (.f 92 (.s 218 92 0) (.s 61 98 92)) (.s 298 193 190)) (.f 587 (.f 483 (.f 432 (.f 407 (.f 395 (.f 389 (.s 45 6 383) (.s 148 6 389)) (.f 401 (.s 168 6 395) (.s 212 6 401))) (.s 95 25 407)) (.s 264 51 432)) (.f 534 (.f 508 (.f 495 (.f 489 (.s 235 6 483) (.s 288 6 489)) (.s 169 13 495)) (.f 521 (.s 210 13 508) (.f 527 (.f 524 (.s 208 3 521) (.s 363 3 524)) (.s 133 7 527)))) (.s 93 53 534))) (.f 697 (.f 641 (.f 614 (.s 127 27 587) (.s 194 27 614)) (.s 37 56 641)) (.f 753 (.s 258 56 697) (.f 781 (.s 63 28 753) (.f 796 (.s 338 15 781) (.f 804 (.f 800 (.s 162 4 796) (.s 165 4 800)) (.f 808 (.s 192 4 804) (.s 260 4 808))))))))) (.s 53 855 812)) (.f 2737 (.f 2163 (.f 1895 (.s 85 228 1667) (.f 2024 (.f 1959 (.f 1927 (.f 1911 (.f 1903 (.f 1899 (.s 336 4 1895) (.f 1901 (.s 68 2 1899) (.s 136 2 1901))) (.f 1907 (.f 1905 (.s 149 2 1903) (.s 160 2 1905)) (.f 1909 (.s 161 2 1907) (.s 196 2 1909)))) (.f 1919 (.f 1915 (.f 1913 (.s 214 2 1911) (.s 246 2 1913)) (.f 1917 (.s 277 2 1915) (.s 293 2 1917))) (.f 1923 (.f 1921 (.s 324 2 1919) (.s 374 2 1921)) (.f 1925 (.f 1924 (.s 7 1 1923) (.s 13 1 1924)) (.f 1926 (.s 23 1 1925) (.s 29 1 1926)))))) (.f 1943 (.f 1935 (.f 1931 (.f 1929 (.f 1928 (.s 39 1 1927) (.s 70 1 1928)) (.f 1930 (.s 75 1 1929) (.s 102 1 1930))) (.f 1933 (.f 1932 (.s 105 1 1931) (.s 116 1 1932)) (.f 1934 (.s 118 1 1933) (.s 123 1 1934)))) (.f 1939 (.f 1937 (.f 1936 (.s 124 1 1935) (.s 129 1 1936)) (.f 1938 (.s 130 1 1937) (.s 134 1 1938))) (.f 1941 (.f 1940 (.s 137 1 1939) (.s 139 1 1940)) (.f 1942 (.s 145 1 1941) (.s 146 1 1942))))) (.f 1951 (.f 1947 (.f 1945 (.f 1944 (.s 150 1 1943) (.s 163 1 1944)) (.f 1946 (.s 164 1 1945) (.s 173 1 1946))) (.f 1949 (.f 1948 (.s 180 1 1947) (.s 181 1 1948)) (.f 1950 (.s 182 1 1949) (.s 185 1 1950)))) (.f 1955 (.f 1953 (.f 1952 (.s 197 1 1951) (.s 203 1 1952)) (.f 1954 (.s 213 1 1953) (.s 215 1 1954))) (.f 1957 (.f 1956 (.s 216 1 1955) (.s 219 1 1956)) (.f 1958 (.s 226 1 1957) (.s 232 1 1958))))))) (.f 1991 (.f 1975 (.f 1967 (.f 1963 (.f 1961 (.f 1960 (.s 233 1 1959) (.s 242 1 1960)) (.f 1962 (.s 244 1 1961) (.s 245 1 1962))) (.f 1965 (.f 1964 (.s 247 1 1963) (.s 253 1 1964)) (.f 1966 (.s 256 1 1965) (.s 257 1 1966)))) (.f 1971 (.f 1969 (.f 1968 (.s 263 1 1967) (.s 265 1 1968)) (.f 1970 (.s 267 1 1969) (.s 269 1 1970))) (.f 1973 (.f 1972 (.s 272 1 1971) (.s 273 1 1972)) (.f 1974 (.s 274 1 1973) (.s 278 1 1974))))) (.f 1983 (.f 1979 (.f 1977 (.f 1976 (.s 291 1 1975) (.s 292 1 1976)) (.f 1978 (.s 294 1 1977) (.s 305 1 1978))) (.f 1981 (.f 1980 (.s 306 1 1979) (.s 308 1 1980)) (.f 1982 (.s 313 1 1981) (.s 314 1 1982)))) (.f 1987 (.f 1985 (.f 1984 (.s 325 1 1983) (.s 342 1 1984)) (.f 1986 (.s 343 1 1985) (.s 344 1 1986))) (.f 1989 (.f 1988 (.s 347 1 1987) (.s 354 1 1988)) (.f 1990 (.s 360 1 1989) (.s 371 1 1990)))))) (.s 125 33 1991))) (.f 2092 (.f 2058 (.s 119 34 2024) (.s 322 34 2058)) (.f 2127 (.f 2109 (.s 297 17 2092) (.f 2118 (.s 276 9 2109) (.f 2122 (.f 2120 (.f 2119 (.s 372 1 2118) (.s 373 1 2119)) (.f 2121 (.s 381 1 2120) (.s 384 1 2121))) (.s 138 5 2122)))) (.s 87 36 2127))))) (.f 2438 (.s 202 275 2163) (.f 2586 (.s 266 148 2438) (.f 2661 (.f 2623 (.s 200 37 2586) (.f 2642 (.s 86 19 2623) (.s 378 19 2642))) (.s 362 76 2661))))) (.f 3390 (.f 3051 (.f 2889 (.s 55 152 2737) (.f 2969 (.f 2929 (.s 117 40 2889) (.f 2949 (.s 250 20 2929) (.s 290 20 2949))) (.s 234 82 2969))) (.f 3217 (.f 3133 (.f 3091 (.f 3071 (.s 296 20 3051) (.f 3081 (.s 5 10 3071) (.s 261 10 3081))) (.s 328 42 3091)) (.s 84 84 3133)) (.f 3301 (.s 171 84 3217) (.s 346 89 3301)))) (.f 3731 (.s 330 341 3390) (.f 3912 (.f 3821 (.f 3775 (.f 3751 (.f 3741 (.f 3736 (.s 289 5 3731) (.s 320 5 3736)) (.f 3746 (.s 340 5 3741) (.f 3748 (.f 3747 (.s 392 1 3746) (.s 394 1 3747)) (.s 132 3 3748)))) (.f 3763 (.s 187 12 3751) (.s 315 12 3763))) (.s 170 46 3775)) (.s 299 91 3821)) (.s 21 184 3912)))))

private def highCode : Code := .f 1653 (.f 702 (.f 313 (.f 138 (.f 68 (.s 44 68 0) (.f 100 (.f 84 (.f 76 (.s 50 8 68) (.s 52 8 76)) (.f 92 (.s 56 8 84) (.s 63 8 92))) (.s 26 38 100))) (.f 222 (.f 176 (.s 46 38 138) (.s 16 46 176)) (.s 38 91 222))) (.f 497 (.f 405 (.f 359 (.s 25 46 313) (.f 382 (.s 5 23 359) (.s 8 23 382))) (.f 451 (.f 428 (.s 23 23 405) (.s 30 23 428)) (.f 474 (.s 33 23 451) (.s 35 23 474)))) (.f 596 (.s 42 99 497) (.f 649 (.s 27 53 596) (.s 36 53 649))))) (.f 1149 (.f 916 (.f 809 (.s 40 107 702) (.s 43 107 809)) (.f 1029 (.f 969 (.s 45 53 916) (.f 999 (.s 24 30 969) (.f 1014 (.s 4 15 999) (.s 6 15 1014)))) (.f 1089 (.f 1059 (.f 1044 (.s 12 15 1029) (.s 14 15 1044)) (.f 1074 (.s 19 15 1059) (.s 20 15 1074))) (.f 1119 (.f 1104 (.s 21 15 1089) (.s 22 15 1104)) (.f 1134 (.s 28 15 1119) (.s 29 15 1134)))))) (.f 1392 (.f 1270 (.f 1209 (.f 1179 (.f 1164 (.s 31 15 1149) (.s 32 15 1164)) (.f 1194 (.s 47 15 1179) (.s 48 15 1194))) (.s 9 61 1209)) (.s 41 122 1270)) (.f 1517 (.f 1453 (.f 1422 (.f 1407 (.s 51 15 1392) (.s 61 15 1407)) (.f 1437 (.s 62 15 1422) (.f 1445 (.s 2 8 1437) (.s 3 8 1445)))) (.f 1485 (.f 1469 (.f 1461 (.s 7 8 1453) (.s 10 8 1461)) (.f 1477 (.s 13 8 1469) (.s 15 8 1477))) (.f 1501 (.f 1493 (.s 17 8 1485) (.s 18 8 1493)) (.f 1509 (.s 34 8 1501) (.s 49 8 1509))))) (.f 1585 (.s 37 68 1517) (.s 39 68 1585)))))) (.s 0 2443 1653)

private def lowCode : Code := .f 1607 (.f 664 (.f 304 (.f 152 (.f 76 (.f 38 (.s 10 38 0) (.s 13 38 38)) (.f 114 (.s 16 38 76) (.s 28 38 114))) (.f 228 (.f 190 (.s 45 38 152) (.s 51 38 190)) (.f 266 (.s 58 38 228) (.s 59 38 266)))) (.f 480 (.f 388 (.f 343 (.f 320 (.f 312 (.s 54 8 304) (.s 55 8 312)) (.s 1 23 320)) (.s 49 45 343)) (.f 434 (.s 20 46 388) (.s 29 46 434))) (.f 572 (.f 526 (.s 34 46 480) (.s 35 46 526)) (.f 618 (.s 36 46 572) (.f 641 (.s 7 23 618) (.s 17 23 641)))))) (.f 1088 (.f 855 (.f 756 (.f 710 (.f 687 (.s 22 23 664) (.s 27 23 687)) (.f 733 (.s 31 23 710) (.s 38 23 733))) (.f 802 (.f 779 (.s 44 23 756) (.s 47 23 779)) (.s 41 53 802))) (.f 968 (.f 908 (.f 878 (.s 50 23 855) (.s 19 30 878)) (.f 938 (.s 23 30 908) (.s 37 30 938))) (.f 1028 (.f 998 (.s 40 30 968) (.s 56 30 998)) (.f 1058 (.s 61 30 1028) (.f 1073 (.s 2 15 1058) (.s 3 15 1073)))))) (.f 1330 (.f 1208 (.f 1148 (.f 1118 (.f 1103 (.s 4 15 1088) (.s 5 15 1103)) (.f 1133 (.s 11 15 1118) (.s 14 15 1133))) (.f 1178 (.f 1163 (.s 15 15 1148) (.s 24 15 1163)) (.f 1193 (.s 46 15 1178) (.s 53 15 1193)))) (.f 1269 (.s 18 61 1208) (.s 43 61 1269))) (.f 1461 (.f 1393 (.f 1361 (.f 1345 (.s 62 15 1330) (.f 1353 (.s 9 8 1345) (.s 12 8 1353))) (.f 1377 (.f 1369 (.s 21 8 1361) (.s 26 8 1369)) (.f 1385 (.s 30 8 1377) (.s 32 8 1385)))) (.s 25 68 1393)) (.f 1531 (.f 1493 (.f 1477 (.f 1469 (.s 33 8 1461) (.s 42 8 1469)) (.f 1485 (.s 48 8 1477) (.s 52 8 1485))) (.s 6 38 1493)) (.s 57 76 1531)))))) (.s 0 2489 1607)

private def weightCode : Code := .f 1764 (.f 757 (.f 352 (.f 174 (.f 85 (.s 28 85 0) (.s 21 89 85)) (.s 4 178 174)) (.f 541 (.f 443 (.f 396 (.f 374 (.s 38 22 352) (.s 39 22 374)) (.s 36 47 396)) (.s 14 98 443)) (.f 648 (.s 7 107 541) (.f 700 (.f 673 (.f 660 (.f 654 (.s 55 6 648) (.f 657 (.s 68 3 654) (.s 69 3 657))) (.s 46 13 660)) (.s 44 27 673)) (.s 23 57 700))))) (.f 1222 (.f 988 (.f 867 (.s 6 110 757) (.f 926 (.s 29 59 867) (.f 955 (.f 940 (.s 52 14 926) (.f 947 (.s 60 7 940) (.s 54 8 947))) (.f 971 (.f 963 (.f 959 (.s 62 4 955) (.f 961 (.s 70 2 959) (.s 71 2 961))) (.f 967 (.f 965 (.s 76 2 963) (.s 77 2 965)) (.f 969 (.f 968 (.s 78 1 967) (.s 79 1 968)) (.f 970 (.s 84 1 969) (.s 85 1 970))))) (.f 979 (.f 975 (.f 973 (.f 972 (.s 86 1 971) (.s 87 1 972)) (.f 974 (.s 92 1 973) (.s 93 1 974))) (.f 977 (.f 976 (.s 94 1 975) (.s 95 1 976)) (.f 978 (.s 100 1 977) (.s 101 1 978)))) (.s 47 9 979)))))) (.s 3 234 988)) (.f 1476 (.f 1349 (.s 13 127 1222) (.s 20 127 1349)) (.f 1619 (.s 5 143 1476) (.f 1690 (.f 1654 (.s 31 35 1619) (.s 37 36 1654)) (.s 22 74 1690)))))) (.f 2841 (.s 0 1077 1764) (.f 3423 (.s 1 582 2841) (.f 3747 (.f 3584 (.f 3502 (.f 3462 (.s 30 39 3423) (.f 3482 (.s 45 20 3462) (.f 3492 (.s 53 10 3482) (.f 3497 (.s 61 5 3492) (.f 3499 (.f 3498 (.s 102 1 3497) (.s 103 1 3498)) (.s 63 3 3499)))))) (.s 15 82 3502)) (.s 12 163 3584)) (.s 2 349 3747))))

private def shiftCode : Code := .f 1476 (.f 731 (.s 2 731 0) (.s 0 745 731)) (.f 2678 (.f 1995 (.s 4 519 1476) (.s 3 683 1995)) (.f 3378 (.s 1 700 2678) (.f 3722 (.s 5 344 3378) (.f 3890 (.f 3799 (.f 3754 (.f 3734 (.f 3727 (.s 10 5 3722) (.f 3730 (.f 3728 (.s 16 1 3727) (.s 11 2 3728)) (.f 3732 (.f 3731 (.s 12 1 3730) (.s 13 1 3731)) (.f 3733 (.s 14 1 3732) (.s 15 1 3733))))) (.s 9 20 3734)) (.s 8 45 3754)) (.s 7 91 3799)) (.s 6 206 3890)))))

private noncomputable def rows {α : Type} : ℕ → ℕ → List (ℕ × ℕ) → (Tree → ℕ → α) → α
  | 0,x,acc,k => k (.leaf acc) x
  | n+1,x,acc,k => sym tagCode x fun t x =>
      let done (t x : ℕ) : α := sym weightCode x fun w x => raw (Nat.div w 8) x fun v x =>
        sym shiftCode x fun e x => force (Nat.mul (Nat.add (Nat.mul 2 (Nat.add (Nat.mul (Nat.mod w 8)
          (Nat.pow 2 (Nat.div w 8))) v)) 1) (Nat.pow 2 e)) fun w => rows n x ((w,t)::acc) k
      cond (Nat.blt t 1024) (done t x) (sym maskCode x fun m x =>
        cond (Nat.blt t 16384) (force (Nat.add t m) fun t => done t x) (sym highCode x fun h x => sym lowCode x fun l x =>
          force (Nat.add (Nat.add t m) (Nat.mul 5120 (Nat.add (Nat.mul 64 h) l))) fun t => done t x))

private noncomputable def tree {α : Type} : ℕ → ℕ → (Tree → ℕ → α) → α
  | 0,x,k => k (.leaf []) x
  | n+1,x,k => sym nodeCode x fun s x =>
      cond (Nat.blt s 9) (tree n x fun l x => tree n x fun r x => k (.split s l r) x)
      (cond (Nat.blt s 512) (rows (Nat.sub s 9) x [] k)
      (cond (Nat.beq s 512) (raw 9 x fun v x => k (.known v) x)
        (force (Nat.div (Nat.sub s 513) 18) fun r => force (Nat.div (Nat.mod (Nat.sub s 513) 18) 2) fun c =>
          tree n x fun t x => k (.narrow r c (Nat.beq (Nat.mod (Nat.sub s 513) 2) 1) t) x)))

private noncomputable def decode (x : ℕ) : Tree := tree 99 x fun t _ => t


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
private structure Facts (y : ℕ → ℚ) : Prop where
  nonneg : ∀ i,0 ≤ y i
  geo : ∀ r,Q9 (fun i => (bit (geoP r) i:ℚ)*y i)+geoB r ≤ Q9 (fun i => (bit (geoN r) i:ℚ)*y i)+geoA r
  cyc : ∀ j<7,y (9+j) = y j*y ((j+1)%7)
  cap : ∀ j<7,∀ r<2,y (16+(2*j+r)) ≤ y j*max 0 (203161600-(y ((j+1)%7)+(y ((j+6)%7)+y (8-r))))
  tot : 9*(Q7 (fun i => y (9+i))+(Q7 (fun i => y (16+2*i))+(Q7 (fun i => y (17+2*i))+y 30))) ≤ 406323200^2
  elo : 18160839714406400 ≤ Q7 (fun i => y (9+i))+73138176*(y 7+y 8)
  zLo : 32505856*(y 7+y 8) ≤ y 30+3301970857164800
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

include hL in
private lemma near_le {j r : ℕ} (hj : j<7) :
    (near L j r:ℚ) ≤ y ((j+1)%7)+(y ((j+6)%7)+y (8-r)) := by
  simp only [near,nadd,nmod,nsub,Nat.cast_add]
  exact add_le_add (hL _ (by omega)) (add_le_add (hL _ (by omega)) (hL _ (by omega)))

include hH in
private lemma le_near {j r : ℕ} (hj : j<7) :
    y ((j+1)%7)+(y ((j+6)%7)+y (8-r)) ≤ (near H j r:ℚ) := by
  simp only [near,nadd,nmod,nsub,Nat.cast_add]
  exact add_le_add (hH _ (by omega)) (add_le_add (hH _ (by omega)) (hH _ (by omega)))

include F hL hH in
private lemma good_cap {j r : ℕ} (hj : j<7) (hr : r<2) (t : ℕ) : GoodRow y (rowCap L H j r t) := by
  have hk : (j+1)%7<7 := Nat.mod_lt _ (by decide)
  have hl : (j+6)%7<7 := Nat.mod_lt _ (by decide)
  refine good_cond (fun hc => ?_) (good_zero y)
  refine good_mk (rep_add (rep_U y (show 16+(2*j+r)<31 by omega)) (rep_add (rep_mul _
      (rep_add (rep_U y (show (j+1)%7<31 by omega)) (rep_add (rep_U y (show (j+6)%7<31 by omega))
        (rep_U y (show 8-r<31 by omega))))) (rep_mul _ (rep_U y (show j<31 by omega))))) (rep_mul _ (rep_U y (show j<31 by omega))) ?_
  have hn : (near H j r:ℚ) ≤ 203161600 := by exact_mod_cast Nat.le_of_ble_eq_true hc
  have hc := F.cap j hj r hr
  rw [max_eq_right (sub_nonneg.mpr ((le_near hH hj).trans hn))] at hc
  simp only [nadd,nsub,nmod,nmul,Nat.cast_mul,Nat.cast_zero,add_zero]
  cases Nat.beq t 0
  · have := mul_nonneg (sub_nonneg.mpr (hH j (by omega))) (sub_nonneg.mpr (le_near (r:=r) hH hj))
    simp only [cond_false]
    push_cast
    linarith only [this,hc]
  · have := mul_nonneg (sub_nonneg.mpr (hL j (by omega))) (sub_nonneg.mpr (near_le (r:=r) hL hj))
    simp only [cond_true]
    push_cast
    linarith only [this,hc]

include F hL in
private lemma good_flat {j r : ℕ} (hj : j<7) (hr : r<2) : GoodRow y (rowFlat L j r) := by
  refine good_mk (rep_U y (show 16+(2*j+r)<31 by omega)) (rep_mul _ (rep_U y (show j<31 by omega))) ?_
  have h₁ : max 0 (203161600-(y ((j+1)%7)+(y ((j+6)%7)+y (8-r)))) ≤ ((203161600-near L j r : ℕ):ℚ) := by
    refine max_le (Nat.cast_nonneg _) ?_
    have h := near_le (r:=r) hL hj
    have h' : (203161600:ℚ) ≤ ((203161600-near L j r : ℕ):ℚ)+near L j r := by
      have : 203161600 ≤ 203161600-near L j r+near L j r := by omega
      exact_mod_cast this
    linarith only [h,h']
  have h₂ := (F.cap j hj r hr).trans (mul_le_mul_of_nonneg_left h₁ (F.nonneg j))
  simp only [nadd,nmul,nsub,Nat.cast_zero,add_zero]
  linarith only [h₂]

include F in
private lemma good_tot : GoodRow y rowTot := by
  refine good_mk (rep_mul 9 (rep_add (rep_S7 fun i hi => rep_U y (show 9+i<31 by omega))
    (rep_add (rep_S7 fun i hi => rep_U y (show 16+2*i<31 by omega))
      (rep_add (rep_S7 fun i hi => rep_U y (show 17+2*i<31 by omega)) (rep_U y (show 30<31 by omega)))))) (rep_zero y) ?_
  have := F.tot
  simp only [nadd,nmul,D,Nat.cast_zero,add_zero,zero_add]
  push_cast
  linarith only [this]

include F in
private lemma good_elo : GoodRow y rowElo := by
  refine good_mk (rep_zero y) (rep_add (rep_S7 fun i hi => rep_U y (show 9+i<31 by omega))
    (rep_mul _ (rep_add (rep_U y (show 7<31 by omega)) (rep_U y (show 8<31 by omega))))) ?_
  have := F.elo
  simp only [nadd]
  push_cast
  linarith only [this]

include F in
private lemma good_z : GoodRow y rowZ := by
  refine good_mk (rep_mul _ (rep_add (rep_U y (show 7<31 by omega)) (rep_U y (show 8<31 by omega))))
    (rep_U y (show 30<31 by omega)) ?_
  have := F.zLo
  push_cast
  linarith only [this]

private lemma good_root {m e t : ℕ} {a b c : ℚ} (hm : Rep y m a) (he : Rep y e b) (ht : (t:ℚ) ≤ c)
    (hb : 0 ≤ b) (h : 3301970857164800*a ≤ (203161600-c)*b) : GoodRow y
      ⟨2304,Nat.add (Nat.mul 3301970857164800 m) (Nat.mul t e),Nat.mul 203161600 e,0,0⟩ := by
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
private lemma good_cut (n f : ℕ) : GoodRow y (rowCut L H n f) := by
  apply good_cond _ (good_zero y)
  intro hf
  have hf' := Nat.le_of_ble_eq_true hf
  set w := cutW n (Nat.mod (Nat.div n 512) 10) f with hw'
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
  refine good_cond (fun _ => good_cond (fun _ => good_cut F hL hH _ _) (good_cut F hL hH _ _)) ?_
  exact good_cond (fun _ => good_cycLo F hL hH hj _) (good_cond (fun _ => good_flat F hL hj hr)
    (good_cond (fun _ => good_tri F hL hj hr) (good_cond (fun _ => good_geo F _)
    (good_cond (fun _ => good_tot F) (good_cond (fun _ => good_cap F hL hH (Nat.mod_lt _ (by decide))
      (Nat.mod_lt _ (by decide)) _) (good_cond (fun _ => good_cyc F hL hH hj _)
    (good_cond (fun _ => good_z F) (good_cond (fun _ => good_elo F) (good_zero y)))))))))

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
private lemma topHi {i : ℕ} (hi : i<15) : y (16+i) ≤ (topEnd H i : ℚ) := by
  unfold topEnd
  cases h : Nat.beq i 14
  · have h' : i ≠ 14 := Nat.ne_of_beq_eq_false h
    have := F.top (i/2) (by omega) (i%2) (by omega)
    rw [show 2*(i/2)+i%2=i by omega] at this
    rw [cond_false,nmul,Nat.cast_mul]
    exact this.trans (mul_le_mul (hH _ (by omega)) (hH _ (show 7+i%2<9 by omega)) (F.nonneg _) (Nat.cast_nonneg _))
  · rw [Nat.eq_of_beq_eq_true h,cond_true,nmul,Nat.cast_mul]
    exact F.topZ.trans (mul_le_mul (hH 7 (by omega)) (hH 8 (by omega)) (F.nonneg _) (Nat.cast_nonneg _))

private lemma sumTo_eq (f : ℕ → ℕ) (k : ℕ) : (sumTo f k : ℚ) = ∑ i ∈ Finset.range k,(f i:ℚ) := by
  induction k with
  | zero => simp [sumTo]
  | succ k ih => rw [Finset.sum_range_succ,← ih,sumTo,nadd,Nat.cast_add]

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
  have hc' := Nat.cast_lt (α:=ℚ).mpr (Nat.lt_of_lt_of_eq (Nat.le_of_ble_eq_true hc) rfl)
  simp only [nadd,Nat.cast_add,sumTo_eq,nmul,nsub,Nat.cast_mul] at hc'
  have split (f : ℕ → ℚ) : ∑ i ∈ Finset.range 31,f i =
      (∑ i ∈ Finset.range 16,f i)+∑ i ∈ Finset.range 15,f (16+i) := Finset.sum_range_add f 16 15
  have lo : ∑ i ∈ Finset.range 16,((dig P i-dig N i : ℕ):ℚ)*massProd L i ≤
      ∑ i ∈ Finset.range 31,((dig P i-dig N i : ℕ):ℚ)*y i := by
    rw [split]
    refine le_add_of_le_of_nonneg (Finset.sum_le_sum fun i hi =>
      mul_le_mul_of_nonneg_left (massLo F hL (Finset.mem_range.mp hi)) (Nat.cast_nonneg _)) ?_
    exact Finset.sum_nonneg fun i _ => mul_nonneg (Nat.cast_nonneg _) (F.nonneg _)
  have hi : ∑ i ∈ Finset.range 31,((dig N i-dig P i : ℕ):ℚ)*y i ≤
      (∑ i ∈ Finset.range 16,((dig N i-dig P i : ℕ):ℚ)*massProd H i)+
        ∑ i ∈ Finset.range 15,((dig N (16+i)-dig P (16+i) : ℕ):ℚ)*topEnd H i := by
    rw [split]
    exact add_le_add (Finset.sum_le_sum fun i hi =>
      mul_le_mul_of_nonneg_left (massHi F hH (Finset.mem_range.mp hi)) (Nat.cast_nonneg _))
      (Finset.sum_le_sum fun i hi =>
        mul_le_mul_of_nonneg_left (topHi F hH (Finset.mem_range.mp hi)) (Nat.cast_nonneg _))
  have he : x-z = (∑ i ∈ Finset.range 31,((dig P i-dig N i : ℕ):ℚ)*y i)-
      ∑ i ∈ Finset.range 31,((dig N i-dig P i : ℕ):ℚ)*y i := by
    rw [hx',hz',← Finset.sum_sub_distrib,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rcases le_total (dig P i) (dig N i) with h | h
    · rw [Nat.sub_eq_zero_of_le h,Nat.cast_sub h,Nat.cast_zero]; ring
    · rw [Nat.sub_eq_zero_of_le h,Nat.cast_sub h,Nat.cast_zero]; ring
  linarith only [hh,hc',lo,hi,he]

include F hL hH in
private lemma leaf_sound (es : List (ℕ × ℕ)) {P N a b : ℕ} (hg : Good y P N a b)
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

private lemma step_sound {y : ℕ → ℚ} (F : Facts y) {L H : ℕ} (hL : Lo y L) (hH : Hi y H) {r k e : ℕ}
    {up : Bool} (h : stepOK L H r k up e = true) :
    e<M ∧ (cond up (y k ≤ e) ((e:ℚ) ≤ y k)) := by
  unfold stepOK at h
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
  · refine ⟨he',?_⟩
    rw [cond_false] at h ⊢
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
  · refine ⟨he',?_⟩
    rw [cond_true] at h ⊢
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

private lemma force_eq {α : Type} (n : ℕ) (k : ℕ → α) : force n k = k n := by cases n <;> rfl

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
  | narrow r k up t ih =>
    simp only [check,force_eq] at h
    cases hs : stepOK L H r k up (endpoint L H r k up)
    · rw [hs] at h; cases h
    rw [hs,cond_true] at h
    obtain ⟨he,hy⟩ := step_sound F hL hH hs
    cases up
    · exact ih h (hL.set he hy) hH
    · exact ih h hL (hH.set he hy)
  | split i l r ihl ihr =>
    simp only [check,force_eq] at h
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

private def box0 : ℕ × ℕ := (0x60e000005d0000000000000000000000000000000000000043d000000000000009b0000,0x64c0000060e000001d1000001d1000000e8800001838000048a80000183800001d10000)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma ok0 : Closed box0.1 box0.2 :=
  closed (t := decode 0x18a6c49707a64715224459b59ffc317f6885b4767928b58dc41c8541f589db6abd96fa6e73f16bfdb5) (by decide +kernel)

private def box1 : ℕ × ℕ := (0x60e000005d00000000000000000000000e8800000000000043d00000000000000e88000,0x64c0000060e000001d1000000e8800001d1000001838000048a80000183800001d10000)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma ok1 : Closed box1.1 box1.2 :=
  closed (t := decode 0x120120f45a357cfb4bbbadf3f38254595f461bd54f0fda78ae889bfd2aeae2cfa664065de746f9fe693a22f9580d69a3a7ec5851917b6d4ba26b942ba59acdc48f3588eb05a40512bf63e56184215783c1821f9bec50baecf5b43745c5e2f95a63e642fa827b4a5005ea8f93c7008576ca85fe953c2a3833cbb6b8c12a95bc927c999543bb1bf74948633045429089cbc3a8ceb9b122dc82adaa5f1367f20f767e02eac5aa50968078de9b66f4a52fbc976e4a6ded82430db23e8771c65626b23ce49f1acc626d2b9a348b91b64bcb809fd881cb535ad8250b586576ff6e84af8f5e242ae7f4c02bc71f254fd6971bf5192ae6b6c22e9a38d9d1dc7081dbe382ea7e69239abfebe40ea15fe5c74d1dc948ea892f38ed717cc7c414c6a0fec111897976f77c7ca130847430a1dc4a242ef10d6e55881a2b23e91783ea8222bea67fcc22ce04784ad9bc2024194a39f85cefec381fbe42659087d951d36b2539187c02c4432e845ee3559a6d33f43fdd9311a785a3495201fdce4121a45e790452175103d01d69207690079b9e1e609ed31dce48f385469a667e2d5144675e9e1827dc152bf05dd9198b67146d71e94912dabfc8d6ea1dee4863fb0cf64ee0b3eb2d9604a8991983c08bc64a6f82fcf3f22f3d1e390def845d68b657655dbbd45d68f1b698e2773cf0af82152c02334aa2d24b48e631e82f9d9bea2441c0caf30be8bd8574499cc677fa6d7b997238dfb8451ad18d75f20c67f12a7e07001dae1ed0043e2433b01dd0678f3a2aed21241ba95e0dbf3303fb4d1af5c764c4983997875db048b3df89bb843c3df0573514c27ca934329da051b78d74a38e11be876dfcba5a73148502eb1795e148578d4c5149a3829a1e4b4ef47b9ba98148f25c4e7f4e947e8280f781c3e3f34f2a49506825d40e8ffba6c2e394811a44b933029c5e4238ceb777c32b4873b31a52119b740996249e4543380e48b0ea2af2f67d3ab68774d6032882f6f7ad34340a4db0dd38b58401e735eb85d6439b60dfe2be6172e6bfcb7ebb2898571d7781bf9495254e2957fd7f539d0dc4192b1b0c617e93d42fa619f8604e737d954abbaf90593d25d639fde107c576cf658dacfca0c8b7390d61a12b6d8ebe390e5164f969febceab8094c69b194f471d4b192b3442aad5dc8615c9340b292cfd9e9fdb3b7113b1a6569afa5b5693c027c301b7fa22159258e17af627367f982770142ae6dc3a7d0d1b63238a38496ffe675bba99d9d6353d5405bf1b5f1c5055943f22ffc63c0cf09548f994a0edf1e368783b77340757af9b7c3980f2c81661f5ea4d2ba1634787874bd871b3b60a8f62d15c9d930f50034bc010093d9c66afeb2aca6fa4046b8e14a88cc11aa6a80e782b3e9b5860b6a3fa2d4c1b3b54bf9ed7b30603774f4aa621ded7d3748c3ce7a0cfe9a90dd223aae95706523a7f667431cd082b37168ad44712d9f3a7bbb01f) (by decide +kernel)

private def box2 : ℕ × ℕ := (0x60e000005d000000000000000e8800000e8800000000000043d00000000000000e88000,0x64c0000060e000000e8800001d1000001d1000001838000048a80000183800001d10000)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma ok2 : Closed box2.1 box2.2 :=
  closed (t := decode 0x123ca7853f78bfc332e84d80cd101890355dce366748a76026b5cef0493867be6020d5028e5167ad6ca3e3bc6ddb3fb8275cc8fe101601dbc5188c62d827bae15932897ff8284c5bbe3edd8f585b5745e1feab4b93031f33448599395e49c564a92d457e69dfd55181a1aaba11acafaac0c80e9b891eed6f42890744e14ddd4c2f8ad1f861989913472680b3ac3e3b5a034d460cc8d6a24898b77ead13cc1f6d69936425c2c5af295d43543892d4c24f313152916f8c4f6bb9fe4f0eb4ba5ef81388b074fe9b0966a50e07e12fdcc91f09dc8d74b263e4f509375b98cdd426b793aae965aa9ba634e061469a36de64c7a332ff64b84412f531ecd59a86ea2714c4fe916fdbe79461abc0c62985d8361dbc06d9aa1586081c10cd277c697127b7247eb031028b2923c9a454d33962c858019349431fd9270c21374d3448d1606d5395be6a504ed2ad02953edc0b279a0f11e09993fa20fd99140dcb1df901dbc7f2df0b5bc47d747e47d2f78d7a42cf4d0e41292396ecf602a8f925cd8278382151df2f75fbb1e455fae859af47f69c36ed8d9d2e0e9bce19c9f51c5075757e9bad6774222cd322dcbf84f6c9fcea4904c0b0392d4fec5e01e2608f0a43a2571e75b6ba65c551c7e97b3795df7d8ba61a9dd06986d378a61ec40e001600557350e2f885318425eaec382e93ced00b3e73c53ddd2524e08949917ee85e995828b9e360f6aa6c483d2bacb4647c63d76dcfbc1915433ef0e9bfc8d1d7c10f8d4ec605bd105d720464d73bad67959caf63c6877f5a777e30f8d85468305ede3fc57a54efdda29d20019339bbace276e404d1aa530505ccdc185b7984d823b22da58245467eb6642523a5c6828ec3888941a799624451ec05e355d59a5de0bedecdefacffb453e1d9da3481b7661ed212d8b8c5b495222e38292bdc1429b9cc8632af8c33494158523517a724a9074f6b2bd53ea46eb26b3c13ec1e4fc0a11e45f4874ce34f8748d5b47692a632477ffdb07d1136f71b567e17f40ac927780e5bbe77e4b1bc22d91598fa2087d153fd4e74cc7466fc6d9bae412e0d07ccada49891b95330f24ae4f84ac4ce330159fc45667bc3fc5a45887aa3bf55748cb1243c592135b2b2d88865a76231f5af9c3c2de3c62635db07cb86f2e668063e9d87354171e13e10f317e8f58b6e695df72b66052184c5c67c9be4bd603428f9e0076fd4c373c216c6883dcff7ed7bd1c3814ec6ee0eb20c3ed73ffb4dced4178bbf5f6d5e6f4db0b23d68c71d4b2d705c2a1d6a2bb96997859aec359a01246a56ac9d773984fc3a123e0bfc763c3741e218de55beb17486c6f2dbe739634720fe29984f0dc4e207757d4530ed7eb030072c2afc0319ce9d89e5c5ef) (by decide +kernel)

private def box3 : ℕ × ℕ := (0x60e000005d0000000e8800000e8800000e8800000000000043d00000000000000e88000,0x64c0000060e000001d1000001d1000001d1000000c1c000048a800000c1c00001d10000)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma ok3 : Closed box3.1 box3.2 :=
  closed (t := decode 0x380bf55aea15c8bbc747de3911cc9a64d371cd93bdf07f1ff3a07a7e2565de320cd62954be02454602806e5b73b60cb74ad23fb177fc1d2cab1fe9fe6214bb218f7a6b96d7b5ab7831c7129bcdb812975b61cfeda19089ebc44c833b04bb34c1de11d55dbe60e5865bca7158c6893fb9c7ccfe28d48e3b5d1e23ecb0cdddf33411e78b1628c27e13426c769a4126fd0d095dbfc6dca9076eb6a7d8a550a72f426c84ac82dfc7e7787dbb97259ede1c1ba2df193351b18e836e78d74dd25ff2a2a86876cba90c8ef27a0bfc73586388e4dca9b5c60d33920623a06cd5c1803ca77ca7c1317bfb206f0d942cb339897ad36db4954f2ca52638da931e94264c415677b59204d247a28c938cc7d4a3859ec9ab78e6167a25460b927825110cbb5f43ced519d0a2a34a1f50abb6c129f50a541990104e969ef22a5973e8e4cad86248ef1888931ca1971ec4f40c627d839854af982caeabeb17069fdfe4170ba6d6bbd7a1b48dd1b211d60b84299618e9b8f7476d8bb03ccae7cfd37d3a464dcf7d1a5e90f89be7c9c45c7ae4865c8aa871fa8ae51ba4c8f86c26a13d54ffb9d240af42ccc439a10bfa14300a38c704387a6f166086422b22b5ba4d7740e56cafacbd1fe01a0cede3e4d9db5b196ff44e7753782a67d838959a521b1b474bdec96aefa5a0b0906f040a1816f8f7cc4aaca258d26c3300aa2fdd9b2dc2260f3f168ee5159e8528e21fddb53646873dddd2a8e8ca19f250e0a2ed9bdeaccc6e6f3e0484484f9b6d976f66ac651264d3ce53c8a244304db6a9b4ea3c49865a083492ce27cc05210d8b4f3c315ddd9a34d49b89f2fd405b2f9a9553bf05e4961d3cc67907154a98041b64c621c2230a027f095e695f835f343bcd5e63c0be97970bbf4c1146bd70a6ac35259ce09cf246b1e5a57e665a63582dadde74738ee5e148eff3f5255fc5d78818501d85566b52f798b9fca2b3a87b3527311d6e2185491cb480615c7cd478aa9d10ba41e69c9acda2ca166276b9a8e45c45c0a689456c209447472fc9f599a6d4aef2407a1db1c7aa25a2834940ebbf260dd5160c857bcc6c66468d8a76fe00a2690a4a62e0d2f199497dde59089eb177b991b75511ab26b1eadb68a116f6f080729ce58ff04900ffa6f3db0c15dc1e9360676bc3f41e59349b588da2f0271e956af80da1509f151027d4c3e10dad408379ed0254eb98cb59f7629f34f99e1c042659c84f779643e64547994a0e7ca0e5c90310501617ea7382873e00c6aefd59dd211280c2dd470e387a957229fecf9f3814e934dd5be7eda2ee122be71a90847d7b1227cd340d62858b5e2172cc66aad5788fc76634a54a1bb61a90cd462a572e34fe013e24b37cf9bfb7849a9f27c5b56e0b3f8eec18814e397bdecdea8e5f6bb9fec34ec9983a0ea6d8e139f121ef65dd85f7c9f7dd9da4f6101014d496fc57445ab3ebc41af7d930552c23b60c1a0a24a86cf43e9eb57501d682530bad2fc49817f5d200d83cdabba990ba57f91e8e07334a1b5d0964eac1c5fe66b0001c9e3ddb22b730b5199deb66cef2e1c2ac9900980d5bd2a03a0a1e13466fd9fc30a2b38ed0a432bcc7e640bcd6e30d486ade9019e8b65824d4645f7b4bb5b844d2dcb3250e97523911c0f08f14560f747918ab10d32a8f53c4272aa3d328acd522b07bb64f7a14c37a3e5a662b4a251b5aa1d4078081a514b978b15b5c2b8309a74d1f55c63c5ec7093c7187dc0d1627e7144015ea39c00c3902bad0c7671748c649ee11d8a36aa6be1b98fc3096e8a5d172cd472e5ea73facba56d246c6eb2537c59e1bdb3caf019c4549d4c205e72a096330c4527845d93c5736b1f809a8d9ae9ba886519756a9950f18036e6ab6061514799b0a1364c18869e70d89345a2ce6b648fd321e45bbb557f66b0ddcd2af335e836bf30c8eb91e8f63989b7e705481667e8416bfb433317c3cbbf784f5d98196fe8fd2e1debcf0d3ed4139c3ed63f43ec691554540f528b8751ed884c1820b913535d0ab531bd4e922072dc57d5c51ace46cf6100bd7281a76edc9b5ccd219fc15631b22a3b4652dc624b5f32133fb261fbc055c9b323461ad59ae1dd2b97f97a0a204fb1db94407af303f38cf7df97282029077d1bd92b6ce981866d792f6354641a4011b545a7a64bc7e6764afb1901093db0096d57e897ad1178c964a1a180d53a55e5e9fdd05927b286dc035a52e0899d623db9e93e2d3dc7c7a35dac34292643204b5b672ba64db855cf937cbb69110e7024d119a1cfe532af01e07e854fc2e153d6a66133943f946277b1622044c7a350445c78041a6a9c3889cb49f7e73c50ab5f5ed373a6f13b61180946a9595afe2d42a463c0f62ca72c4a78af8584b12224ee1e6f5a439039d19053c12b26e4a926bf50224760cf001c4d9421c8c118de947094dfda2f17bf0fc2fa2d8c68857d0bc7ecc39b18af4c6359b69e2f9e43d1b1192bdcf8fde7663ae1831ccf7c7cba46921e386afb14543d7cdaed14a4ce46d605688eddefacf1d1184c585b0b14a0657788f4592ebe6e38fa46c287a6f1ec79922ac09e45e07f456c19230991b6eb95859ec105a132d3cb80a8b51638fcb18e3a15325fac8bea56fecebd28260363ea7ec5ee909dffd70f9e6cc62b99472fa967e1089cdc95527d1c11491d42daa5185078cf77009fad0150b11ea04568c77601faef80a0977bf0b402b147eec879a11ea6637eba4ededa1883d12fa4ee4ce64c58d4c5128beab0ab57236db8c3a2aacf4dc466014830c8dc3622635b0a1bd0f171529eefba018fa4cad89de28103aef1ca3f8c006c168c96c3a08ccf969c9ea41fee72f4caef65272992281332b4f3ebdc5b922cd16eccdbcea60858c230a51193cc60fca96d4356e22a1a2a2f5b6a08b5bc081fe02d9451271946b6528e997c7c2a7193975c091c740a5f4282fc0f29cddbe83cd729ff7c7bbf2df9807eeeeec268fb6722059ddd02ed98c6d61cf0414b245a0a2878d51878f63695adfdee5ff346972ec815e8be5c7e06b3dbac52edba4122eb7722cb56fe04b3f033c9e4414e5a75ed70f760b4cb41bdc99452e3532612aae55bf3b4620a584f510174853a1788e1f8ade0f9f06912b4df429a36c387490f2240b424e683dde6f58c717ffd1c6da0a6903c2e3f92d3da0a5ea9bae91677f39949616be48187500c36c7e4732a9420d8fd0160bd0d831fcfb1d01bbc30ff1f79f8d81c7afffd846ab36fe77b7e7e0bb0adb9005844029c4e3dcd3d08218cc3039ec0b4a032424675a8d615c0cf3f5e9f61531858f06a54f44dc7bdf9c923765aad52ef6368fc409bc06b6c828f2ba0498296ecccfd1815bd9b0174dbc38b2833fa0eedeb09e996d14f8850c07444084e460f89f0991ce94145893464bbecec02f710e7ad5ea96079f7e6c9d5cd456adfa48e67707b3359714f8323c2e8a1ae4e0439d91be1b4b814f7c7302c86211cc678240793c881cae015189849d665b4e1e9b7ee7db7da62e0434cc2b456106fc78f4790608b5f1f3f5d015ff9ea7f42ba6179df6664a22528b592483304b08a0fbc1785208ed0cb0142ab27cf9ec3c3a77d53938bb87a891b8c) (by decide +kernel)

private def box4 : ℕ × ℕ := (0x60e000005d0000000e8800000e8800000e8800000c1c000043d00000000000000e88000,0x64c0000060e000001d1000001d1000001d1000001838000048a800000c1c00001d10000)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma ok4 : Closed box4.1 box4.2 :=
  closed (t := decode 0xf71af0c15686684bda31ce13b2917787b39fb84057ebdced8c086044c3cc48f6b38ba14fd0dc7e2d2bce63353cf384b0a5c242fe7ec2cca11b853c6960c384412dca1adf7b3218bc25bbb709c088c4f733a77bfb92cd61110ed64926cdd81035408870c8e9199d1bb2660c2c41a48b63cbf088189fccd77151a1e3ede7cc2b21e0272132f05a74b4e089b374e3ae333771b50e361fcaf24327f86aad292fe99819d62977b9c5bcdd949c3c06845d64b7dd7385f175bf93c4a4a97859928219925fbeea0ff68d277c204d95272b6e9e2d0b0ba6127f12fa13ad33c1cb7dae197aec6dae01e85c2d0627614345b8fbd2dd7a0a34fc0e22e1600a6f34ac4a4b443c4919b419a50cf6cd6a2982470bfcc1e956ada1f414600e911338cda3d6c01e62da4a2e8a6cdbcf7408bae20ba05632d4ba49848a60c41110c0e637f0f7ee5334f45804329af0e2d8562aa64158d68f8a3cd4f0fa44de9aef702bf9dabd0f616d224482d00dff422100d591e9623016c8fbcf6592bb8a998540de764381803b3e8bc82595b5f057f5c0c42fc713b3249b77ace518c2e4635e34e1c25e589073c5dbafdfadbac00ee2beeee75e60fd8c745a59fff7213f47b46f4826cea2381455c0ae6f9b41f127d41dd1f133959067d03f63423219a8985dc4e5e6a932d063f3f29b9d29249569fa9271c15cbcf6cd2af3bbcf3ca2e4e58d003be67e9fb621a2e4df492331dffdbed53c118b3b897467618ca30d286317899f53808cebde7d46c676ac75c78ef5a84f29c988d62850150d8e7af161ccc5a08e2cd154c1701ac0ff73dfac2775fb7d21eb17d2f931c48c271163400e51232f971fdfd2d2840f51ed3afac61733e562d843a579fceac3c704f949a0a55c579da3bd53d0ef44f1b1b3ddeeb54cda41ce049008f7fd2b7acbba6607a628feea318e7514f61662b3cf589316d012f7094e4974e254b7f9a95456cb0b2ed242f378835d61e4139d9765cebdfc55ab677517faa7e28b2ca0f4d3c4ca5805747d330e812a9e81d2f933d0f4678c282f24d9e322c7632cbb45888d655bb2267aa07ac7d9df34bcf708f38798f27096f0c93540d93999fbd2406f54a63ec77e62ce28c7d650765c6e4c7c5471b1075f729e3040492d24a7b44ead974cb1cb1ab8951a19e32d89a86417101c8d5fde51c8e00d168519d45b9cce7b76979b211bb1dfd1246b9fb3969386be245b53dcad85b2f6ad5a5bb41264a8dbfcf11cd04efd7cdf3a64047382752a617c6469a3953b67ae6a9693e8caf384204f9dd9b67c23a37b6972b5211dcaff27254ed6fed8a34e9ef2f15d7368e5faedcd3aabb3446c7cc8d5fe7773c3d50f64e4ab16d8108bc8614b9f97cb75768d0e2d6465110769d99f872ce58e7c87d2bccf785d045c4dca6b22f7df3981b9105204f492a0a9a7f8e2647d962e8d9d894d41cb33083be2f0bacb293832665b4d18a960823eb744aaccc81cdeac58602d6498f724cf1cd105a025e9b7819406786ca463682e008ef31421e5de1194500398ecd88a400c717e45f84c017215d27073e9b3714dfa31705520b83ecb9907f256a90e6d86e26b2faba3b05646e4d2dcc9b07078491d0aee4d177910aeea6b6246200f2a0e57e9d46c900ea94ebe62aca5143057d41ee651067986513245b976c765cba46559f3114e8d28b29c8180b9a2abc72e9e2b189616375e03f9f8ab578c39df9d35df10d9036d3cf32a64b4b5d198efd4a9ddfae5372b8a24a19be39780487338455929033c264d2b54a47382c68ffa22624b9a250135d29cff9ac0d85959416b9877e8a4e337144b43adb12bcc3fbc80e39864fe5126521950be09bc2cc08969b988710a0a20b2dc82f81d7e23dba9055f7d6cc14063854647a48805ae24b91bdbf33c99f8ae0670f04f852b8f3e1ba977e485d869c6a5c68ac9d2dec414b927a140895b8930ff036c90af258c197c1465ceb546b5004269e374b3ec4a6337e05e9acbc6d9933b302f614ee9e5f97c0f81ce350f6ca7502ed498b8d68bd9ce3eff64c3958fcc6962aaf78d60d908d7089f17ed743887c0ae48cf20e333b4312c93b684c814851a1e98d9e7cbcd0abae92dfc1e4a122830dde7642d9dfea38942db4654a30473491aeb3ae3ad511cc06681f5c3f7c4339c3eb9ec9ee70b3251ab850d8ddb60b48e934283eb9e4ac6997fab1056a81eb475e64773cadccf549d5ee50afbbbd936fcfaf784b771879a11a4aa27f73a7c136e47cbbdabcd4ae881313fefd10408eef3f9cc95631b569d6ec13d34c146fa9f9c845b721561cbbad4666c261ee78debf8277fe216faf227320cddf4c4928c75fb9b8e5afe1125c3f126eef5c6d430a40c87fda532f6975d0e337539efa99f1c2f1eb0c0ca1c952d11482b25d152803b4a8ec973599ffe740b0ecf81ac8e2a80a53d2124c223e65cbf6af0d924bee27d0e295663a5577884885cfb14a6cdbd9ffa4d4210afd2e9bfedde77b34a1bbe016230f74281edd70c49d04a2b0c4cae887f1283594f93d0ffff246f383df746e5690e6776e093407992fae595536e2ddf052444e0993733aa51d93a79685b67c9fb0c9485e27fea7a5e4ad74105b327a9c4759e5c2e7828d81a6149558effe94f88254815b64c19939adc8317afddbb3d9e9bc1247764135eb14cbe927d065f86feda383d05748e9d03c1e45e014708aee4317e7646021a06f4c8d86263ea3e4ae1f128dfa3d39a9807f50841965e7b89f774014da1c67bcb409734ea72ce1fe64d7ba6cfb30ecca1b40a6715efb0d3a535780866d3213ae93b6fa43ca9d2b00c4c917a94acdff4f9c21bbfb535cc8ce43c3eb75b9eb98935495230092f8061bec927d6a465e437cf9bb4cad2886bd60f8d56a80d78cf3ce19642bcd1b7f5ac98dad8cace7773e220e9d38cfa117ae5a1dece4df8fbf865b1d400ea97d4d69bffcbda62fde9a44bde2d31ecdd1e1c15b16a9a35b5e0bf2a93dad351e944cefd9bc0efef71c93c737c92101313d691ac18761af41bfecfb19b8dc09efaaab1eb83318f5474244e2039801f933c8500599d578d6fe034142ce88a67473371d4e84d0906692432c68519ed84cd61e7d005e4d0f8c87952ce6c3661cf6392604ca86585936a6cc9c4132e77be49e39b3f1e5c0e51dfc7fae93428466d37225f588c7113a8ef2fbf4eb6c3a9a002558fe5839b72e8aa178136006ca46724d488287aa1de7c9396033a3a8e8184501658f58e6bf0ab0a4a17f09c0e70044e04ca16ec57d78e4d010c86842aef2bbe836ff8460684ff30e4a367fbcd8b9b5aa2f86d45df6692f699a6aa5e30724dabc087011ba43953555aab13fd0cbb8245f1ee9e1ab232c6fdb1ca448fa1f02187ef345fbae6410c8df09dcee3064574c6fd8503b15cf7a0edde83b53e853965a997783bdf6e06246d47a905ed0193f9c04c7dd3dd6b83e1a380d71a661f98db4104e18e17ec8875de988fa4bdf9a23baea4cd70d39d5460d389b6f6d4ea68840370a49e4c0ab48fac202edf6aa00a21fba70072cb8a03fc8f025ba238876e0b6126b42dd8a3cb60aebbd6624bb0d851f4fa51e8cb5438ddcb6b874bdd8e2b057d4e1473e747c56f95871f9879b51d73491020b86d0889f1edc1e44c3c6c1f9e90af5a9e55d6b18c7667ae85ae7efd84a9d5b455d2ef32784c0f01009b4b1bb15146b4f2f21bf9e4bd0999a473130fb55197534f474b07177065ce82f4a7e5ea578dc468abba80bed088271269d5d5a8b225ea5c707fae2c5329089125acc371d770be9aeddaf019396a244cb0666b505d2b384e259aae5b10c3a7cd2e6eacb96d6cf9bc82a0b8d3272afb88f1af681de9861dab78104a63ffd3f25031db31acf9c737db689b647fabcdee113c2e3a8a72d1c5d840842a6416c7cc2b8abed245e4e4ce53a3919df9d1a2466c12657aa7fe5618880a0d019148cbdfe59b3e14f44f43851c461fc84e801548676663f0e29cfb46819f08a38b4a79a6f337272edc8cb58cf1444682a094b81fc21d076c2f964a9ef006f9461aa5c430d565f393ccde8502133d68a582a8b4957886a1f6991cc71be1477a59731928576ae3b25fb3c4fff5d3034473394a7a1b48c14d979d0890ca540a60acd6d7e47036191c89ce6f52a06c0cd8840831bc49062fa4f06096270b5a6928438a973a73bd63744c8f43106afd70fcad3d5d7fbaf267503cf5af84347b2e4999276f424ecf7550286bc130344e5c6a5159e415d8cbeab83a7da17a1ff51237ae7b9aa58c1e4a08ab29f43b1a792960698562be31cd3e965f3a7b441eb50d981fca1898ee48aed3d63695ccf6d2544a4f4d0b1ecf041688ab1a0ffce4153469e850fc485e6770205e71de4cbf882d914020157c739f9b11e4b7b2c111f56be4bd0138c95699384d445ccf9d2d0fd96ff9783b3c) (by decide +kernel)

private def box5 : ℕ × ℕ := (0x60e000005d0000000e8800000e8800000e8800000000000043d000000c1c00000e88000,0x64c0000060e000001d1000001d1000001d1000001838000048a80000183800001d10000)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma ok5 : Closed box5.1 box5.2 :=
  closed (t := decode 0x2de746bbec55d93078bf18d31bbfd32750e69f5b29a3129b3d896d16901e406b7227d18eb6da93dac71a9250daccdcf3f7e5e21a073efe5af3a1bf48256df4e4f5f51e43d6509d73afa2ef6528766b24925245c9836e7e3734df7ba5372a0c02aec7a2ae7e21b6abe7e05d26b49e679811f7924f53f6e0474f23873bbd95173dfd5095164405ef17c95b017dbccf74468316b5d29938d106427cb23ccf1650e0661817a7ecb8dae8657c1835393629fcb818a1117f319141730e1b32abf6ed7b692ff0f25d6ad3a4a15b2267dd710c035deeb4efbd61036af441aa0571f6a977e64ee9800cedeb2620cde2109010f8e29064b029d19d71738285e8bd1cc38f87dd99b4831dd4a6020e0b46199568b9221429756331fdf8b4e49fb87572a9e371a84c5ab18819ea38ba45a21334eb230f957c5a45fe96e965819a128e35b83ccfb0c41230f9853aee370673f4a50829641eb17c0fae446f3cbd3d9922fae42311f4ef8a5d748647e861dfa8ff1dd5438cf2aeda138b54fccc798bcc6b295b9944cadde63570ccc0e5da1bb57d87c2beea760f363cdab457fdbdbb3e0e7a9472dd31eb0fc3d5221b91fcd91bb589e28736a3c3759066cc3f4dd07a0e52f4d034c7620bf30b3da50597c6bcc6d99db28cbe69100a91ca5d6fcb257d5636d970a60e90ea04280c82ab85fa6aeceb65a95cd573f2cadcd1472858d6e22f92801a7246f7c3658e8476af779ec1f6c30f91e866598e3d681335c8a92952ec2f7bd707b28db431d370792223c64a39ab5a418d1162df48bf5493be61aa0b67a36e0cb439fd96956ece4f737183cf1f29cc21a20c982833b25d2293711fb394bdf62d0869c43090649d329a3f28a18991c4ea324e7d419edf5f951c3d3708c4f2cc7f5fed6c93b700b6440c7c02ec6eb34bb258317e1cbdfa4ad26f81232cfe10106a3e3fb3b8857d55b0a7b40dfff689d365e9775d86a5b640582e1f679efdfe49e8f2c2e026950d1af0ef5bf14e31b9d551562cea57683aee05a733b266aaa82a725c3dafbb236f18ee6cb50d9bde86ec5bdec38882be5fea42d4e5ee872c607d8085dea375517c6b9758ebe46eedd372d6242563212098c34fad9be9f59e828e226ee225e807188468218f734d2d497269d42e6c8932afcb31a9e98abae031d1b8455901663dc61b8fd6b47874fd1231ecd7f35ad29b535626d41c650f8b18ec44cc4941f48f53dc4bb973e91a4c97ae2125692d72e9ad87886b67586a234260d35e7b2f7ddb11b36bd17e07a59b4e29a6186fe81acb517a12a0629c17c65a96aaed1fd9bb8dd2fed6192e66652f1ccb4365356f088bcd015c9138e37d27eacf2da402b8a5b731862d5de82bbb66aa7aa04816aeac20cb71c7545f68aec623999a899029a20f79e780c3a6cc3d899768313cf57933ef26adb363598ee6a02a2f0e3996360f8d419d073a857f893fb585cfca71ca65da740f97da653825fe8080eaa61634f319f65c83da69c7a52fd02496547c68f12fcea4d903628317d3085c4af482ee18661e9e707087c2019317cac19688246b21d9ec078045e1f882e4b68d669c0e3bac4f52ba402551ad1334b7bc51437ca0edd76ba97ddaa64f299eab3ff311c6a37786959b1b3925a652be7d26fe573bca892cbad3e3557216fe4a286e5d740e52beb0dab083711015cc27242af752da8a235ebbdd822baed04df38e68533dbb7603d1c5fc5c7f85cf054e73fa1e2737003a18e5cac3cb17b52d8f5a4a65f59a37445f0b6d5af3a51999d0bcb1255a37b26e2ab614736d5c10c0dbecb4e6fd9b729740661ad1c1f0041c621b1ccd3ffadde48f49c02e4c549f50ef7cabdb509d6cea63a2bd8321e213a9e51d7cd857967acee897705979471148f3f26212b9e27d0dd69999852113fbd1ef86f02aa59753cbe6a6ef9ac1d757980a700da89373490027d3013433c3190e6c16ef021ca933ce2407d8359647f1a28cab7e57b20e4a4fd9cb206be35e170f039fbb72f352ba605c2c2ce3d10a574a785dcb5f955821e5750f83e9fcd8fa06212edb586334060944a339a7656846b1e75dcb387cccbb9f90e2d4356f7810e77d617bc3613079fbef41cc95e7f7e56c5cd340e7b1cc7f64709e3a3c00725559ffff1d7664c1590c51a51cf9a182d37fa06f343f4528a28ac62a95cbc1a1fc0e269f09d137773a2957f5eb901bb8c9bec6010895d9f93141c61a74f3b6a2d20c16c60ec24689328e3aed2fbdb5661c925d420621987b2b27d98882af41ced5ee08c9f7fc1abbe9fa84e1f660c0c6d60da4c08a77598dc7e43cde82b6f9275b9917d9d547b530430bb51d2088bf8f494417b2558c4dca21a0aed8220f84d6df141fe51673fb501e00d983f59ce7bfbd82c35ac1e615beea19d6d1a9e6323235698daf9b496693a2bc5bec4ac8e75b114aed06f5ec931de80f66222ab370efbf24e2b4a0360a47a8990165259e10293a8b36c7a67526a9a8cf860edfcaad04b8abafdb930037d0b7d38688018b88f3b39efc416f77dba761d11e2c3163606cc13c8110989ce06a1a17f649c3acf820e84912a90790804fdcbb5eb13873d277e272826a7e8fc82aa8119cfa6919b58cf97f65d583eb50d9be2c8d48d708294a7bb0300913c245896b8196ca4e66d80fa69a8dccc2a61256a09722c0b830bba7654958a64633118e8dcf44bc9d7e9c1695dfe3df765946bb4b598d0f2d27108b84908daebf18df2f9d485847b51f7ac26c46c629ce11dbc45a1a337f3faf34aadcdc73034b16674376487fde8cf40e3a933ef1a8707bc9ee4a5e11b1cf044a8c67ce2d149646863cc236dbeb2aeec6d562574e2f5faef0417b5bde9fc4192826328310e51cb8ed4a5cabab1a0e7795900f22596082eac23e72472a51b974126abe7fe567a54f68296252926e731537d121403491a0ced5491722cd95ed3f21cf25b9866f39ac7093890d69b97ef6eb0fa347896ad74eb8b135ba075748dc1c404c7a284cdd6d7ea30b2eb4778dae0fa4eadbccef9eb60901bce5cbfd9b8cc7496eb25b5ae6c33d8b1b1dc39abdac283633d45783277de9ead8e7579232af91d0cadd05d60c2b4bfef037cd21dfd70efbe72f2b58d91f7c99e858ce57a3d713a332a56444521f20758535649ae507ce3ab383d832e14ae458644b3d55269a30ae0ebf8a87673575a5da51a4726b593aeb0c0f7d694e7408e6e8bd5272c116820c4355929e545ab48654a0c902e355e5f4b50b2622c45c52651588447510ce6a41e7aea12a820ee6cf95e2399a504233f52892b01f7e28d58cff827bc93e733b60ed025300a0a6e4f7d4cbfd41b3c42429da86242294a8595c3ed2928b329b041c58a1c2242bdc577979f50661474206aa72c3563dcb7e244685c7d4153ae271d712fb8c60ba10c8a00a5ffb52ee6c7e083eb6426cbbc7e47263071cc11286dceb38fe128ac700f2240dbcc688cfb3b1763c71d4280b5dc36219e91d6125ca0e0b4489fb8f729d64d96de236d767fcb7fce7ab512ec8de5ad4bab1624e57f61db92bed71a5c11406325070a9b0e994efaf26015e9c496b68c8e3818111e92c7c1ea234f37112d910e7c1ddca9313549946344fe94e125b45be8ffe6d823ada4d1488c7824ad681abccbda4981828d69e32fca85599d6d99e2f9bb7fbcf2a964bd0cffa6998a41ada3e8f59a90f56480e21bed72e7d6ce1bf311cbed887345c51d74c221e3aa8757e6e7aaac6905b4af2701c2c6d3ae44b540c7841412c501fe136c787b62218373aeb25bcf0bc5d2904853cb69f401ab711cb5fa15791f42134df6d4c3a71570f0594fe3bae802b57696dfab0ec83f5f23199f632d708aec6021687d9b4cf847d6d19cf4deeec6178f8b019605aee35ad9f846b512c658aec2c2dc206eb323c80bf47fa594aa729d009d62ae737078758e561e60fa86ad6611865a5ed2de1185cef2280b29ff4c88e80597d558b0bada24a5f5d0516932dae768b81b1bcbe81bf1621a29c18b500b4af2a78ce1b73bf484fa5316cb2d63028a0acc449c54e382147bdb1f322b44aa529aad45a460d789628e7fdc036110ef8e33d385d82198c62614bc482001c72fe1486c3931cd2f4dd87a360e84b2a38a9072c20fde93223b3bddba5c649ba6699dd60e0881a0bfd6196692f6f0c07fa85e8e889806e80daa886506db1b5e4ec49081ee8e71150002cc80123d939b5bfb3e943899115609480900594936a80495f9d537e6127af07e32a7b3aee07f6cca908804575eacc10893570c3eee199a96d3fd9cb0d7086680f644e2642401478851268d5cc353c1ee47c0b2f99c18ee7fad8617d7223c3f4d21c650e0f9a686e08f48514defb37930c2b08b2d0d10e0fa5234e3afe0bbd4e49d7316899720b11147cc54d24311b4255b97fef222364ed2027194e8673e11a1b0feb981ce3c11b26ba457b36b2731473ebc02ca89277075973c93358df668b0af406084a5948163d2802dbe6707e054b431d4400bbb7d5762e580cf0aad3d7375be79e52e464f5ff5fa35171aa88d864a4d3e294873bc69a2825637040b697c0a5d118b4ffc5a61c4086b23c90bf74cdd07a7b430f41c6f8eaa1242543118ee4deb72cd0119d41056e2340aeb84226b696b57080b2626b2af814867bc5eee66d0ae16ed1294f71eb5a4f366fe8a638a5ec93c63868cd480e17350286f3aacebadb1c154da5a5c417e1172026861388a194c9e1003699ab3b3f70a0daacc2b6a933d31c2aa232c1c0e5fbfca1a427f1e4bbc55a9d46bda070b227e27bb91e0be21fcb6b2f724a45cefea3212361bab3d14e42e2a302a852ca525f732c05f3915f4b4aafcf3f2626935cf9a5f80545676eb9ca58ea2a70cde74f57a7fe76a8e1d46893892b23066217296960a2385d1777af0fa86b3f2ed1d7cc35fa4ca1838939df1cafd00754c61640e5ab7eea2b79345f9895fe34a3bcc2cdb2c6acb797404b1608db1938aab124cca41f2591a152c806d967bd74d8b85495b2128d314bd76d08b9ed52fe0a4a573d4c96410205e9fed0c8cc9d067182bec1525c5f008c549b439705daefe6bb451787a81c4ea590806b8e8b0f56f554b325adf448b27ad3259e6bc068d44d592038fef069b9454922f9ab6a5954bed9be9bbabb05318eacd43de2bc33930532a0699) (by decide +kernel)

private def box6 : ℕ × ℕ := (0x60e000005d0000000000000000000000000000001838000043d000000000000009b0000,0x64c0000060e000001d1000001d1000001d1000003070000048a80000183800001d10000)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma ok6 : Closed box6.1 box6.2 :=
  closed (t := decode 0x2a3833de73263aab99c495d61c1738997fc3e08c4070be220a692db433fa461f45949f07f9d10b8060f1d81a1ee1650900a3d9f9dd059a3728966c91a49b53f7f249f828f401be2721b588e006b43fa3ef5e77e8a123c270dda8a754b2d1d6ebdd6d38e1c4cf5983b608f2e9ffe61686f787ec7f221dc9802d5d24e2ae17e9faf3f2fcb200afc6be79f229b05f486d03783dc4b95a96a71693a1734e8c7eb7a1c4370b8b03bef37dd88a27338c2e53767f335ae3d0f4a6439c13a7694a96e76cd28f49825a8e2473fbcd515d1eeae7ca600e197d414541129e76238104b7da7259a0e6ed7d0fe555d94c24e78cbe36b841f6c2478668bcde89926552c26a9bb18135c26e1d402564f4544d424ec9d2eb7e9d1efc9308eb4655674e3c06651c9d7222f96ce8c5634d2d815d849c26fb7dfab9d9133e6d010a8e4f8982a1e8c8c11ad4a52277bc95b7d2eecacc4cbcd4047244e64ec9ba9c2e6699399591933957efdc24f53fb47ff1680c5ce3034d37848d38968e33148b473bda157ed9df976349cfffc4d0eb2a8af7213bccd92854fb3f7944bf0b29bc8e8b5311b4ab8aedbddf5350f3c6ef747ff0b732f06b39a6756bb5692d76f5da8194ab022a4c985402f2850dc49e4116ecdb528d6c3738b10bcf3be490b75885d1d957462795677aeee1281e18e3a68a8b2976867a95328b695fb3e48e522dbba53fea45b70e97fe41ab25e23a3e940720c349dca900bc4249020e6dde70fe341b059e90d9837f919618a6a3dd87e61bea984cce9da2cc728169a66193e5180a5fa54939dd7f2f45b7ba6d45b032949757e2a5bf33a44b37fd3d33711eca5095321bead8095fed4f143dde60f1f8a1be8f1ae3a0d0d07322a97859b1bf007ef911c035ab8006e832c53697f3ceefb72f5471457cab8c6af9b6864888dd5560a24829fb0a2e1743cda114932a63f6f33b8ca0a2ea115fdc520224f50d4289614ce5dd202beccc50b65e4c022f573b3071d1dc656c0e370dc31d89130a52373224da154c6c4bf2486ff9ecb3f0e8d76195c68d85c0a0ffba6aed0a8b2cfe620a43318801b360217d9082577ba8d4e00e1d1de84c9918dba3ad28a9a563a7cc2ee4f6e5f1666e9115dc142976443452827248ebf24d89493b6641d0fe44d6be2561b1f9aa5cb8b040a91a07ee9a114b27375d458f4eabdc40424566f0c88144945362bd405508f3ef316ec6fba6c3826d19773c5a261ef4d6e9527f31c4b09e22e23b430c48649dee6c5063c74fdccd124d791fc11b62b8cab87cb2ec58d59ea0c91c248a4fc25b89af752d6ffd8c312405edd4f0d0b35cd1aff689265fac748ceab85fbce053847248e5f88add66fda867db792422112430bd86e6dd5bae9dedae939f48b33b3a4f0204f8a7affaa4b6aeb267d0616b60c059856d3109a7ff3df424cc49952a0cfc990d866fcd4d3e348f7490152a81f8df4da7dbc4936081b29d6275d0da10203838d3e18784baf5b79f3fb73903c24b0b59b1fca575d032284acd621faf625500dbc6d1a833729371cdb2d0175e48ec2a0ccc9d36b92299215ab057295fb26ec3916bce4d7115cc92b6453e90ff50e5952040ab079c5b0753f376ec011c29f15adb8e2b837f6c3827970756acdf3b36eb02eb3413fd2530ea454815fb7faff10d87ede1983924ffeafc60d04e7b787e822d993b1e33475304f470566665c501aac0dd3cb9c9384d3cec962adbec844cb45e933e14f5397e17691335fad15b8f4f30b4e949eb41c81a69e33e79da30dc83f4b8ab6bc17414cb5916e6769993305ada7be82685e1c240f87eda72dffef7d57690dd33060829ff19bab92ba5ee17d0510caf9afe7b385183520727f3dfbd164f0055bf66eed3528a7a47a920b7f25454d6de445bb766c37f6368b4ff1f3badf957cce0ab3177123a914cd697f3f983f0d48aa24834608bf3b710b9e283598ca2a31e7c8a539ee37ba947cdf77d026466bf66b7171771e43300adb0c95b8049859853d01ec2a7edd8594212fb741ef85780554a556a6cd5c5aa1269207652ff77746de282bb26f7685559013dd2292c2beaa5ef5b98868da29b336dbe43552b3be1ed17d0a3104a011f6c16a6107a09cd1764774d708a1e34d2425de47223d88fab0745919f415ae2c1542e895884900a72891f71f84bc47c4635427a7d91694445bfbcaf0ca08bc6b0dd5dba315f0c95726b7c323d16ae01ade5d381d2f25540ebeb230db350119a0dfb50117455cc0b5efbe76bc65bdeea31360349b66a5f8a0b47f8a93b6f40478d07e0bd8267706f9a5a3b20a7940e5dac99ef17859e54305c130f7e17242e370d51cbf73512ff5c17e94021f68210d5d98ba0e61f3b5a75f6e3a29e0af89e475e971d429657b670351d497117c51fd2d13710a8e6c4ca3823217becc39fe406f7f9bc502a3e3965c43807ce3f8326f02dd26e184f1e0dc2dc529feb2fe333095ff49eb2fadfc6300308d5facca3e4ea51bb4636591e0678e795a2376ae321fbd38e85fbcb8624e64eec118daad567f1540f5f1c78faa56078dd640308842878d61898d51e590e8c1725deee5dd02ea20559277c789976c3cdab3da92b5d09dce1f5c9196f4f8dabbb146b4b7) (by decide +kernel)

private def box7 : ℕ × ℕ := (0x60e000005d0000000000000000000000000000000000000043d000001838000009b0000,0x64c0000060e000001d1000001d1000001d1000003070000048a80000307000001d10000)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma ok7 : Closed box7.1 box7.2 :=
  closed (t := decode 0x315a360740e31f08704e7d56732f1b5fcd575b1b62ef79a5cfa711d2dfa4382d2864d618580da791d1c5b30ea669db2fe6cfc80a7e7952f1716f9b6a6c1788f73c0f2a513fd861cfc65dcb1fed84c53c9bfdda663bc0ab7107b618b7a865440a948f9ef20990aee16780e62d22dd75341c04975459363f5501d698556cb12b5e248746be299106bf6fa46ace61924c80992696b1ceec4519bf1ec9e291b316e2e988469d6eecd2783080e7715b7fbb49bd08ea2579c1a0074a983f867fd3b5bf91a9253a69adada2f1d01184255500d67248e20816db2677a4ef2b9c30ff2957209c83a38f20ffdfa15cd4bc3d7caca19209e6300348cd8aae42e609cf75a8012627b8bed9cbdbdf2edb9085dc22e090269b7113896a285ee5499f4028595bebe2e0cfcac4fdaab0c2f58df23f3137e4aa5f73cc27b53c20ad7ec0242cdc695829f1fe9e378f28bdc9e6b53660c693ee9228aec54fb121d83f3f1be04afc15044e35899aaa422f8561b947c63269e41d918af31c0262f308a6e636e61441398f22a87158fa04819b9ba2f5e49758a06f1bf0b98b6286c788f91611d0266dfe986b34038e748491d994552c625b63f092ab12d3a49ea71b0b76175593a0f9817c68d74b462b25c4a8d2fdd95dbf077c72d21d4d217bf5977ca5bae20dc11b596aabf2e97c4d9e21f108b2312a453f19dd702d54647152247457c357931c6617a38d6b1bad6009629547860e2a54aa15fd365769045d734a7c2d864fd8acabeb3963605daea3328db4056452c73618e37170073d878fe056566cf570efd88cfe81d2c92053c1ad77bd9dfcff5414ef3c8fd2abe93eddcf50439191fd2e0f83055c08584694c709530911bd8ba9f8f378a1b28f666a5e6bb157f7429eeafc3fb2ee8cd56a39965b3d8a0b1e35635a4cbfce1a1483fb8f5e3af28d428866c7d3bacf7cc5b3422bae8a4f5ac56a12d524552f74244d368de2b42453f7e83aaff9c111721b9735e52f783a84ec0a42557d1e0c79355ff9f306eabac9f6be31df7744c93f74037d9246237b3e54e00ae6677eaea93b694221eb300db8781a1994bb5ac3fc4025ae76a26400fa8d0a3629af89433db5ba22279541813a2da93c1ca9f953ce292f9dec1f2291651535f49d72f8114dbab1745454b628c0e6e199de396c4be88a32983d11ed770f10c6364044c06972f181891a50882f1cf9bc0c03053ca0af4a9f92b6eea2e1e13ea666de8cf2ad958bd4fd48258c673ccf6797e6471b5b01d222c4af69cefec5541f42dba07dcdbca07d42a70259733c23bce4aa307b2c402c257f79a73642a173b617b694ec69005ea176903802cebce178616b9416c1b540307c8929cae34e47d3bf5000cb8f6006391621a3ddf311f92b4cb54b0f8003ac2722e2335b5aab50cdb2904f4716ba3a4556acaf9468654d7a2d37112e863f325d6715e4f909cb5f5f315b079201aaffe5fd15c1290df99d1b082d42d8e1396ef309081287f87e17adea694ee2e8e0ecdf17773db11ffd2c79f7e25736971c9e6b999a9d337a7772a685ccbeebc0841b6c812f24f7f5523fef4627dfba97afc7a2aa8bc496ed7f0e2a217832d53b4f481b6806ad6df03d35446212be5869ea48035f51ef19048542d6408c400b5b19d696604b17278c13d4a87c1cb4a24e93bc22aee6346138a81e65049d8610e712788c481deb06137d138361b0a72631bbe8748eacd638459eb5e583039318cc40b7b4f2dcb8faa3684e091881f3e3edffffe0e759b6cc6f338b840294889d2ae5bc87694566a3ff381238f184debb704d45df985eb76535ff19c81e85efa5e120e5cb6901dc7f850e90459ad18a49a8520b2b4c2d74d213cc08906955f1c811d084a0f2f45dbf45bd2cd387a59fbecbb5a4af3b5404b8a3a134b86c3225e7e93efc8a56610a832be2bd567e962a32bb196470c3129c4ceebc9313f514d551298bf074744a14a647e919f21dd53c00a3c96b0c514d18573ec0d55c6b44bbf4aa36ef2150cf43e06e6ba1b6f752e45c7e8e18b8ed12bf1e84ea626b5da7f8fcc4cb19940ea282e3b0b77e6bcd52e35fc756d42e0ea353f579c3ace6634c71bac2e9fcc96eb5c65d40c49595bb5cd7d2e6f6) (by decide +kernel)

private def box8 : ℕ × ℕ := (0x60e000005d0000000000000000000000000000003070000043d000000000000009b0000,0x64c0000060e000001d1000001d1000001d10000060e0000048a80000307000001d10000)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma ok8 : Closed box8.1 box8.2 :=
  closed (t := decode 0xc1eea05f8a4d1ac353f437ea60a08d016a1813148dbf4860eb2d6d670a72a72416882f86248cc6f8cb2732714d74fd2e4cdbded730419f9aa1a32355ae6cd969cbed6765f7d3114842ff21ef6c4887145a98418c901a91fe41c1b5d928c268c2cbf960147df81a8bb22ab661adfb26b40f33886e40fd2ddd722a79bc7721805ac4ce998e3d9f4ee99512bc71c41a4b7aa7f5ac017fcd4118f9ac2ff53d97a8cbe4486524f8d49cb8b4666fd7846d4bbabc4a7b4c986b867b3438951154c541eaaa2637c4087da79628ae705eecb5fe09ce96aa087d7f6ea29d60918530260f5319a553f362c9dd14bf9d08dd91241b5465cc99f8443eed4cbe3e9751231f133bf6157c64090590c2e3377a5ec311dd56ea12bb1b32ad31dab9969620190161cd3084f6b18a6ef5ab146b877c520139c6658bc11e5c88ffb8e7c38373cac75dfc4316379d1edc7fea9be7d06a4634fb0180ce7341805fec2bfc22c1b704c35af90ac2cabc25c622894bf121b79db9c18c368f44da7ea2e5637076df6334972bfaee3e98678dc05570dd6b257dddc0655f) (by decide +kernel)

private def box9 : ℕ × ℕ := (0x60e000005d0000000000000000000000000000000000000043d000003070000009b0000,0x64c0000060e000001d1000001d1000001d10000060e0000048a8000060e000001d10000)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma ok9 : Closed box9.1 box9.2 :=
  closed (t := decode 0x290c96a490974a4883f949051a04b4d6a374817e54c3b67cc404462862ef250a8769c08d328320f6e0a3b0a26d05dbf71067d1406a9864d01dbc9f629f3719115f129a8f950a054eb8ad886b3a528f538171895dacd8b96e81d48a513cee754bda4c6b8f22add0cc7d862402813d54a301b2e777f2777bc5cf98775ad88f85048fa5f917d6a45cce05cc070bf00950b8006ac0c4342b879438d7866ae11a536453b9f3510fc8f7f80f) (by decide +kernel)

private def box10 : ℕ × ℕ := (0x60e000005d0000000000000000000000000000000000000043d00000000000001d10000,0x64c0000060e00000183800002aa00000155000001838000048a80000183800003070000)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma ok10 : Closed box10.1 box10.2 :=
  closed (t := decode 0x2568a0a02015ce61c08d7af2a4c16e1c4a994939b8b5d5dff495f4d5bc72865b433c091c8bfcfaec8678f04579825b2913f8d6a8ad1e8cddac55ccfeb9037ec965623a7450d96d7cd03419c23e1f4e8d987d455ac36c8e2982183763e349aa1159a706a2083f279230c0c60965b5d1ad514b9733c4d69b2457e11e94c7796c7f06be25518f59a28026fba28537729c89a2b1625db630a2bcd1e5d804bb4c94167c1fa48b3684beb2ba55bd62f569d9b6a751fa5d097308ad09159fd375420bda34b4df94d514dc530673bac5e7e23593ed2c9342fee79b1aef98bf9f2d403dabf60f0be3b7777417a495ce28905307157bb91d1b61972094639af851b149867217a7ba2aafbf374b16f458bdc20b2e7cd47a230535eb50e69637af7d81dd2748c7737c2b5de882445e0976a07f913d3dd7229e29c8ab01263a45bb57e38771a09d743c75e37f1ceb3199f007165c63a848ba44b95095c0b8f7467a4fa87920584dddb1fbacd77ecad49ba41b883d7886351b7e2bcdc86e804d725c97c10a6d5b2ba03f1089e51d04561a768a6ee00b1a29076267c10cf057b414823c754fde04ce3b0e478a1daeb9f0dbf2fe0c6a1cc7505d0370008bf373fc33dd5bf270919a5f667429b097d9125eb4b281bd2785afb3f7aa293f99a16746788bae574cf909b2853d44710c2e60903b979f021f6890bc96f1cc33d96d5ac75584b5621a5c1a97cf1fce482ab300343e91ff9d9ff67b580d2bf36a5a266fda4596c3017580a4b67163be1008a75232d147a3825b87103ece5434611eb3a04bd0b4cb42e5bbbfcf8159baf37bc4551c52a3269e5ddeff1b3c1f3b40577e54dc1fc74028d69410329467117806307cd7b569890a3c91c84245e28ee14505bce07f2a04234b540a16e5327952a6dd3b3dfabce9fb337d79aa3457a10b53397aa2efb7da3be1dcc428dab0b5f9b459788b7529bedd0826b243eab60ab7e9cec3d0fb0c40a15032fc4df2813122e814d632d67cc87611dd9e2f0d5e57d899b4dcab8fbddc7ff8ae60babf9bf422d75ab6044dec61370f8cc9648831939f8b0948afe2a4370ed08f306bfbfb16024f4a9086333fd755ee0a5383e76a13beaaf5dd61b4695c666e17d23e291983abb2d17e3b178bd87768db7c8d9e0943778d511459f4c426bfd0def9f61eea3c8d8aac3cfadd7cdebc08f0ba51f562f5164685952bf87ab772223d5c53aa97da3bbc76e479d1e3ddca663024eba1b0b184f8675ce4f0fc4983df724a65c8f5e745faaae9878a522aa46b4e5d2e08126ac19087df92c4954b075dfd3bfec5f629c09955a6eab569655ac76c192f4c265744868bea9b870acc0f96a9d95766c188f607e314439e7aba76e6afd6382f6d9cba8a1414352bf33ebdb228eb80cb23b8e8282e12075d97936ec796197924bc269ce661d7f92e18bb83a3e3fd3e32e451c8941cd15d029564cb6af6f6c3ded169180033b0d8c9927bee09f57b4b59ea07aadbcc113814479a414773e0b3c0b3ff78bb1f17ef0eafc9721ef5f4a931b8805684967f5e42915c1b6f8b0c0f4de52efa5801e70e60249a55f075b3642035375d8a09facdae3a59faf36ff373e3efc9c30d0edb0c4ef1e2edda0afbecce362922d400e379937e0b2daa09e99aed10dd118e04a1912c0b47686b022d99936b966d2d5fa7b3dcf89dc445412c872c5b54c2ae127a3e5c7d7a799ea5e6f2e601c9a752a14d154055c2e997f676e5f6d112bb308aa57eacc3da7879a8822045461fe11996a4a8cda870fb17ef9e4ecf64d990cfa04822860fc0149e33d80b7a276b58135872b51f3829dc14a2ac4e0ce4196db897e8ab6b5252bbc6b06f10722805d26b9b97eb2f21c5591e37def32f9b5aae5efa4b133d994ef55ea70ae7293fdb34ea77123b606a208ed2e50ffe3c63430486541ffc3874a39d63b47a583d66295dd607e8a2393d1b2cb993dcbba13b1271f7ca5545867778375fea4d10a4f4e677d702c953577f4b5f6ee5d81c2bbabc3c29788ead1d59f85ad1be4937fbf17362c22b7a1f1595218a2d8a3367157c0c8f16e2dc8edf84313fa15e0e7a3e7d592bfb20075da98c9ff14bb4bc2576ab172295cbbf73e761c3b532ccb5f1f90a7ac405cd166f058764e1c2dd4d9482e345bf537337ab780dd82dac7be2a08774828df1a2295a2778fbab68b55df5d64acee4c817eeba5e2adaa0506651c1e805f2341acc1dcabc6a4404317ea776428ee686bf82ab3ea0833534cd1f1f9afd28e3f2dbe7e931fd0cf1f9340f93e0c124396ead42610f0fb51fcddcdbc57139e80819ab702d9c240310612b2479c3215d552ad05bf1b917daa107657e22a6de4e9408034b855f4aa937a7896c372846901b612432eafdda30a2b6b0285d99de6d57b8349b0f6ea3854a8994bbe3982253b3344796da686287e9960438e9a247d9f4462271c4203d0d5b948829103862b49bfff2d6940f9939f871e12fee9ad863a703338647466eb6df91951c3c1299a87bab3cfe61a92c338ecf88e7102e510d52471f4ce9a64017d03ad1b984ab1d63cdc703022f2d2e4a3ac4a9e907cef7634db67ebe7154217f050d62e2c04c2f5892df09ec83115d315b35b9bc1b6c6cce9242b4959b38c35ebb67fd2b76e1dee44443a2f477e7940aa0ff4dcb484370dbced30bb3c5dd09f334dba0ae6e9ef384b1877b72109aa67433631f4afef276b293cf0b6a8bfc58f68baadb1df6e01fe31eb917070ecbe53a0103b2f0450db274492bbd4d4904485880b6607e1c47c3b4f7a495941b277429b6cdbd9be063e2126ee29ed10b02a187cb0dc7d2e28d7b4267cb8c3a19679087e5bcce740d6184fb37230488966e21b97dd08ec1db34771b368415175ea4f28bf1ee71267fafa0903512488ffc2941a67f26c1cbf2e1d64fb846677d6b1aa118351304874785e3cfa8cebc135f6f6042826115f7015ae1576f78c0b82aa906c7cb21dd29b5615e9837b2253904b78dc119e97ce403afb5c15b09c7e10b56c853ce1fc866466c4f307127fc867d2349e413435272999e99f3fa8a1d2ffc8b2305b9fbe2b4ce9404c88fd2992a55bbf57036c2b7e5d3ceb8bc98c15f8363efbb4b3ce4425856b37c4e4085e9327653cef8861d8c9b0cf53489231f44a842567ed2d666439eaf88c177256d3caa0485ad140c9bbbd92bdde771daa21a57c888c7ecbe66f40e00b7576379a6a7117a1245d1d0dde2b24331eee7a879c6b2c493d1313f6febe680f471a7d0a09df4333f9dce6c8780179fc1effcd7e370d40be944cda0e3677fe0d53c7877faf8b36ab9b491021979b1b751709d592f240d184140034f4df873de1637ab2dd32d77352fd7c1581f5ce736bcbf287019d38c1f5d69e0974590cdc9ffa890c107e7553aedfaaa2a37b0f9019950b529c555532b836bd424514ed11731cd12664d4268088165493154a6d26d1c8968fe8f97f2e04ad8645366131d77) (by decide +kernel)

private def box11 : ℕ × ℕ := (0x60e000005d0000000000000000000000155000000000000043d00000000000001d10000,0x64c0000060e0000018380000155000002aa000000c1c000048a800000c1c00003070000)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma ok11 : Closed box11.1 box11.2 :=
  closed (t := decode 0x3f8b6906d21a084325f595f8836522aaf4045e8ccc343275b7e334742601990b4a36338374aa55f88a11820304ae4ddc20ed0320cd75a2d61bedce4efc7c0f3a2c98ef71014f342262343643c3251eabb61e65c192101969406ef25273321fab2e82197fad15ae3c7b658d51087443fc8192331236608ef274c15abfcb3529a9626b9097380d0a977cb1f26b74c8ba8b7688f1758feb61ff2f34460c3e460e3e575ecf5579cb780c594f21f7bca434f0874e6924e230815f6d96d8f53cf2d071fb24ce9346c37f16f7b067e3a5a72545ef0ddf4984d3ff0df4dc4db0e02ffbe06dec571b6ded0cfc8cadee1cf90e15274026e081c02ea14733953f20204bfc3dd99df6582a9489e9be91ffd62ec009fb6d05d5067c3d5aab591bc0e4461f4e57a42d280ad8f3c505cdf0b7af6e210d417cba3c624856a0d8b5e4f59788fdfac18f0ada627a30594ae56d63a7839d949e34a6ab754799434814063577eb318ccdcd8ce12cecf007226cc099dc3f0c7962530098c7d2c56ed1d260198fdd8620abfc42273d73f687f6f086be8cc64f94cec0bb8c17acb9456aba9e98d0760b732e21874057f790edbe73040b1143115281994a9f140ea252ed39a2bbbff8bf31358354a5ac792ca36db841693a8f3db0581b73a2470880b0694a3a14c6a2c12840a688d80f7501c379537e7d3234a3d78108587f2a68f8721e7bf5da06b8917fd59d8f68ff6f7a3452cd3a3d3ebc9ad7d9a970bf80197a1bb5002fc19bd7bc341eefb7b6fddf238120556630a5924e26b60ba416920ef0c13afc5a34c7aba41358ea5b86a8ca6a5b455425bc03e9f11af24d401ab8a967c0cf4bbed52018f7cb56a6f993e42af5d506e08ce5b636dc8c292cb435656a73b96a203b20ffcc7f0339d1f9530df59c4ad46af993b71508444bd3b47bd661606a42a041cc9d25407fb51615738b238e908887c1696a634a1a7b2ba5596d0e9f211bb889f157458fc273fcf1609c0f3ae4785968cb6165f11c6d25a0c25e57602b3de6afcbf0779711cdeaffd0df2198893446e767d4d0ae439906116089c08527caa36c2e943fb326cbd600c34573b5123b03d9cb69fdcd705ad0a3daad3326246dc9dbe7be38b32d9de6ebbefbe4f06d0789faef6b92034633989d51b73dea12558a0e99718993fae337ed114d788d6c9bdcdbd6591261fd7330bb98b31166cce53de4cbfce9301a2c9308bf6fe702f7a6de5b6b6be352a4a11e0dbed4508a89536a67b0834579fc4b3ed03e6fe7dd22e1cb58a7fab017c92fd00809dcbccf8aa2fe412f64a4edbbfea426a0d6f7315bfbd75e441ceadf58eca48d7e7ff1a7fcd6bb288ee850422cbbee8864d68c64a094a32075b28dcfc6c307492eaec9629d5992cc9ac59797f3cea4a33881410acfa2632e5c3a3abb7f2b738955e9eb40d910eeac8c1bfdee3d716847050f5fa133d2f7aa640a87daf3a9d08f4599cb950848c7618805eb448d9b6bc045a787237f765b305f8b5e43eb52839d1e56f5800aa054cb23ca00b461358eb499651b80fd4fed83dd1b734374104f487ba912a3f8626e5f3389d93e1d61095582470301e1677305bb26896de3a270e9256587f1e03c16b97d120020831d89588e9ded1ce9f431c798d4dfaaaca3f339cbcf9a167dbdfd7def47ab36988eecfedfd4e1c33679477f44beb5490711e75f1abd6f355617e49bf88e324c835bf94dc785bf82080421965925b8d9d340a251f807163c650733e90e40b35145b55516eb34900f) (by decide +kernel)

private def box12 : ℕ × ℕ := (0x60e000005d0000000000000000000000155000000c1c000043d00000000000001d10000,0x64c0000060e0000018380000155000002aa000001838000048a800000c1c00003070000)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma ok12 : Closed box12.1 box12.2 :=
  closed (t := decode 0x17a6b31502aa827e03ae487f1ce5a6db0ee01a847a89ec53f5672a286ca1884c973b19d993efa6f0475e5cb4b6f936e2e781878845380dbc7fe8b5a8184a30b7bb15961516343c4ab04a4bbc4c3626eef24f321da010048fae719ff8712181e03fad5e6a55cda38bbe31ce6a0d80ea731236ba6e800dd09fba46d89052f0bba3dc4d2b007c190c92d8981d07845460997307458aaff269940429a65d0f1c8bbc1ac6da20092a4a5ac24d2f50e63931915dac47fba7b6de89ebf510965192c2e91b8512ba4da17fa7692f2fb680d8b87fbb47b0c24240f0d40892f69c3304f38cd2596e61a6706d7b858ec03dc4aede18b4f900db1b9104a7d23e1da1257d4dd2037f5c9cfba4f7a5f16498278a382fc1dd267216a0998865b39f35ec6ce7466f72c89de209bd113a7d4e459f093c790d4d39b914f32d822d4336d6916fbda268f77d1373b51b42342f3090769a8dff178e35573fe83416848b8815814e83f6a1a6233a6a170156e9b60369c3ea4eeeedf54067b835273092bed0335442fe32de67daf6cd54e16dc27db1fb217aea404440d63ff52d49a13ff4c48aef678b81081329d0446a02b8b2545df09ceceebe0b3b39cce6d8d43ea1e939c8c25c73d123e9d32187735094a3ac600180fbfc1f9ad4b693156b209d2dce5bcda122b6e3cf0d9e87ef7fc72747bdc7802aae2ccf367db8dc404c1dc239aa2dabf2ce6c3dd8a05bebf4679c746e171755e2bf8b8fa062ef4fbe3c2000dbe00c5295fd16017b41229b2fda91c06dabdc8b2672d7f29bbda131529e4e96fd30233e70267054ded21d8a24201a62f61543a26b0945c36b04347f391387f5acc9508186eeb4a5b774ec269aa66b4e78d155e9aa33a917923b267d191011d5e67d79f0f67a1eb191a93db328e0f7a63c5dc6aef3a5ae2229fceb6dabdfe90db585f3a8f25ab53c45eb0f4814ad4d1d8cab8d70d64539efac3e042e3ae8d28c92805b8e25fec82adc2190cf37cdc70d8dbf70847210a9245510cd28f9ac5f02ed2b42ba25882976efe52d5263dccc5af0c2027d31cbba475258196f5b2c43f3966b5586077da2ab6601bdd27c9844acd688c28d2ae13a77bda327d2b8c99003fc1841158d44b9bc77023a175cebae1f618c14bff014c077392dc7524bc7e389265336d5d857459d8283297e4e823088f357b194e732cc2d48a3dde7b9a96bebac646cec2c43ec1e41a212ffd7f8870a37d9b9361b1ce5ba78821abc69e8a1ce2d9b3f78e35f19d9f1d2b1b9dbeb40a8e5289f4bbe2e1d756bfe2c1a03bf4959f7951c6f17af1e22423999dab95335f77b3b68343d99f371f16aa45c9b8e66ddf15ef96cddb50263e1a609cdc725fd4681bf536a7c297c4e4617b99b3a0d3febc94a18393a9a177bb618e47af9b1ed2ef674ded07cc8f0f29981ad4dc6d3416306e72a0d2820a4f2f125879835488f9ea4c5ef461b17929925463bb0ecb1d61fd5c9d5f1b02c636ff8799f0b323a267ae355befad9257a79ce7755f1ebb01804d70df7fdf21ef0287797294d10c4f46f3d57fce920e76c17fac2fa65130b8d06d6202416554270f959a4cb85a0e39ab38dfb19d5fbff3f0d82decf856a71c9c79cc1d1278f419dd56a4d0beaa6c4c359e42c4922a12a70197c60299af87a29d78b326145f1b20e138a6520640f6dff19ec7034f5fefdeabf826a9619cdf4f4d50bc51d20a5b258be50ec4c9d2801ca9a0b23c543f1f2480985e91b16fcdf6b962bdf28dd9c31bcb6a5f76bd6f81f8d6a0ceb733959561b3a885286c586989830ee060c786782ace5b127478160df53f31f26c789906897029e0837899ca3558ca72bc0ef21c52e641847c1159f7d0bfc66ef74d851dd17bf44bcc89a979ab9706e1301546a90e72ee167976fe6a5ba904b745db7fcab6d0d871a96aa95723b8e2b28500e90900b5d0ddc383cf365a4a6203a23c9dbbd3fb0235308b145cf92b5cb9b02fc285c42d5d33571e610c199020332f3a3f8f59406e77571b90511c313be22f993c209542eb098d48768d05ee3704f6d086547d8e67e28207152170469dfb4ff2138c1a694d5e2f694254368f3783cf602196e77d8320dc0f3c879a68a08b6ebafea6c9ce4deadd9aaf2b952f04a1152a5f61a030e150e3912e9fae3e357f93413e8b19f302928824bcbba81d48b721421670c8dd4f26215de4b860a53dcbd09c78750c2ddd3541b4df86621b4b6b92194e42c99d8af8a6b1dfd598bcc21195e9918d2dd8821b845869f6a4d1c9073ddb3fe7f1445eee77b633a3dea1f93bc68e247e4db1a9ac4f9978c496fbc1e9f588621017178de151ac7b2f6f4ca237175b1a994c30cc1d698947fd9e56091b9676238e006d35112c64aa030704feadb78210c266e08b63e82c37a871272e16b14d7ef33cb0a04f04cf2ee37fb485fc297ff5d1caab276299b01f0b59a20904369fe2139655e080e14d07ba240e0cfd27456352ca9ba368f17132a8015a744d6f603a27ad2fd6cf9e49cccee27bddcf121b44b5732f245c45d11ba4a77cfe554c498b2d0b8c58fad08efd9a42e61770102a057acf492423afa9dc88a2678557aaf235f73a04c37882e2ab1c5438c7c606d3b519c7ac2f3835e357623e9ed3d74923de1c44df37348166d35acd57fb704c031ecbe6e408c3aeccaf1693e02177b37d45401d997e8760b8a6ab2b6a283acbe7f34fc95d2a2ea6c04b8a719565a1fb5d00b579201e3690a7e0516fbe0e6d9e56501d89be3efac05fd5c83a58b6f75cc1b914e3e0b9b918462ab583d4bb18fbfed5382a5c32b6674959749420fad01d0aa944607c059c152d44ad44cedd6db5d783373b743114a350ccf244ec522dffc8b7fa081d2dd6575ecc56e83e369bdbd391518dbe6f830f6fbcee11c526042b000891d841744d1a96b051feee8d25b3181522620ebdb6562f6b34603ed1888a0d0b45adab3bc8b69a9c2b867fc017925ff2f7c3b6464fd6e6a61f190c71b7b98e08807058c93ddd4c47095dc30c3e370aa02b9ff24d8dac4a3657bf8980683500910ebd91ada1765d0dc1a40bdeafdd31728af42ccde35882836917ff4dcca714e83fba4bef97f2175bd91ef69ac6f87f704fe5313d37d32990306272d5d1a9c4a1be1f37176e9803d6dd62d41ebbba1d36885010c6f7bace4cf855030f77cfa00c19d3b7e10c07a65ab044362b944d440c0868259087cca02e18664d276e9c136f93f25bf8ac91b5b0bd0cf5f1abdaeaeb4a9ad9febf937c8a975145d3426d6de579252c5572610c1a481491afb73d8df9f6ddf427dba2b5a322b2f16475f62e8b4d46c05c49e119fb9f7cfebfbff1ed84dc1232ff3a1e63b057b1d4fd1082162e4ac930f1a33dcc6cd500bcff56a78bec5aac0eec817bbe88e538b5cc78a69e4ebb9409621d660dacd728de2ec996878f24f053ce8ec5b8e155f020dff5dcf3628c863fb2fcfcd9b6c1af65b70f1aeba246e481e599a9ef8aafe9bb038b150ffd16fbd372e30af22ca88bf4e2c2b4d80e1cdcd686f31394e39b422f47d01de03ff4039265d09d48d1ab3b63a0b4b0b286c227969f44d957902535258633ff9b4a9b835d0957f4df62aaba279736471cd304a1fd974e6f73f93140f18fd2dfd80a9) (by decide +kernel)

private def box13 : ℕ × ℕ := (0x60e000005d0000000000000000000000155000000000000043d000000c1c00001d10000,0x64c0000060e0000018380000155000002aa000001838000048a80000183800003070000)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma ok13 : Closed box13.1 box13.2 :=
  closed (t := decode 0x13b0515b65885cd8ced41c5a3d7ca37c27d27f694e6ef83651f0ce173fbc2664c413f4964b2a587d5d595cfc7b8164c9dfe125d303a8be6f9c5765f2019af6f8d51eb1681838b8db053ab0cb956978cd5af551d4003cdb464efa147d782ce8775fe9947e09b25d4cc3f6cfc176b1f22f1547a31868e78b94eab7eda6acf726e16273a8d377f9c12f04ebf90627f3e0644e651fc7be5f8e2d0951d9659d50d6c280ad73669eafb4fe0f21237cddbdd077a604e454e569d60ad4beb6781aadda3a1ff1c6668f77d41d7698c28dc969b504384bfe3bc1970242b2ad8c920d4e63d4f8547ba784e98bbbcba107121f2d70b62c75766b5beb318275c8ee0b9f333fd4adfb9e75a299225032b83107f19bcd6aeb4246ef159f75e90a29947926dddd41155d9b58e4ff67b043e0bffd91f78d3ac76edb644ce50edd4ec9e6b71afc56d468e6d62af7ffaa5e4fe9f8e0eacad338c222610ef5b8b1fc0a560b7c66f30517781498273264de76a9b4d92d7bae1d7d1d38cee93f43e0f3c38a73c33e96f2118960c3fa8c18f8ae70a6d482259edb097aa4187c803acad985de93344ddb16df67fbfc8e895cf8c29957bb9b8471fc73f2a7b79dcd3c66bd771fbe1611efec05a22f35f62aa737e6935100fc06316cabbc94af92e52f78e586a81ef953fea11795aeac94e185e16f2a5649cbe1531f7851030300c161caea89f278187f24a6444ea13f0f0ecdf3b78dfc9ae960903d4e3cece9d7bd235cf114bc65dae208d276536e980735eea5de988e26c672b7b431c577217fc9466de7563d9cc9bc41733efe38b314ab953d2ecb1260f0aba54c3887d80f6dc69747d29424fdbe9b1164e3a8e3006b56d3faa472520c62d50d49da856e3704f1cf90e00a6dd837e34d63faf416137a6f00920cce7a9ea4161afa96d24ff78b6398dc6d25e1d559a6715f87c069e88365dd6a260c37e698da146c14e949deb1451afbfbd87a5bb63078b9ba084acebb4dc20b939fcca0af8d1382a1af230f3ea3373c66f8eec656df8e54274773db88619cb3756f050b5388b716bf71b9575a025ef1f668e8e801c84e4450f516882c3686387ac96edc1381ad08c26cdeb39b41fe786ca5bb9f318ce477886d968249c9b913b2e0a8713a18a6c026f9b4568e04854a6073e76fc3b5441703cf051155ee594964ad944a60ec50cca60a500daeb65443fd4f8624b4eef7faf498995c113e6e4d0db413f6d1b0bb2f48b13b4991b126db1f18dba5b4d0e056d04d718fcc27be89e00915a93b2a6767ea6a6c65bbab362ff9a50b6359c55f4809b7dfe7eb44ef92711f7d127710aa9429f1add06e9d634a5aff30f1171db41341ac51adadc5a447ccedcaf81cb6053ac24958dc78ca185e4b761dc1ab9f3de50337afad46185d9df9eea5fb505c2093ea43ab9c0d9d6562040d935f9eeaae3096cd621374c740edaf5ac3120a057daa9db6498981373b025c6e24b1f273a7fbf68c97f78c43839a388f7a692e86b90b46138b83f5764886fea459c155a0e3352a704bf7d49dfdc4a019778f2ef9ab294a226fd57b4f8957543b30d277a0d29cb14e74fe6bc906a7544fc99dc85e7f016e6f68eed0c3f1b5748fa553ef5b68c9a16c3f3a9c05039e544e460047607d911034baaa68d95d61ceec9ca5f511e1e53467e0af25ee99ae5b8951479de3d48f41c7d85e1a59a697a0b8199a27397803b23bb80c305f7c3939bd42f9599cdb1bedef49950b9038e0f351861c0db9edf4f050c4dcafee0f4a7a0e709ca57393f973f7b5bea18c49b5fb3a42a1b549b5cc662271299d52dc1981fe0dd9b73959e1345c30140c00fa5268c70a813beaac22bc9f7e8f6c152eb014e10760a218abdf7f9bf49c0a71b98a275d864b2b7d4e3753c988954f02da1b8bb2148057bcb13e38d41642d0d5b69af047deee331913590f2197151cec2bfa076e4f023824c751b28005ee3fb361e995e989bd2439877da35e24985dd1709343ebeb4fb2891f330833b992b50cb0abb017304ad2e0d2539a7f3f393d596dcac6f897be648c0af65447b8160f138123394184b68f5ede228d7c79c0c7ad4c66063552a718775f0b07667a69dd6f53b445c55a20e4263e5a1cab066ec17285b930b5896dbc9dc466824b8c3e7b51aa667738a930d5078cc6655c3dbc646895e2f2dd7ebb7d2e2c66bc587661945ed314dcaefdfdfa9557000c6790155ea80d711334c8873fa38d7fa51403a940db8c8cfaa36631974ce014aebe1b17f8d9c118275e8a1173759f469f629d0f2bdeadb5e80f1712216f0ba89f667c8ec1de7126209f6234a0b758b48a8ca58777da711529e2cc67d5e21d8dd89294e65be196ac42f55ca510a925700ec467dd3114595749e622e4d09fed5950295303f39cfee888f2b499cc9e5306bee22791b0199cbda871cbcb53952a62b18f98f2cd5b2e8d088514c4489b6a03c836d86acbf054ffcfa21d3f7f1dd294bb0fe0bdc5de05f848fd5c9db7bdb7c277ca45a854feaba6da8edfe9727050be230ab2870166ee30d8d4584c481e96528af3231cba5fd8ae3d03d270e4d9f6a7546a008db5c2857d1e5cec69a846e89253b93a0153cfad0a7b69591b2e8c369c9768019908612e0093d96d8dad34a97af23287bc28169f6a984cd5f79072e4612d347da4dbc40799a40ea4ea74f3d2157ccb14bd9c40bf698e0b486ef87c4459b44a25e33e3df115b3f298da8d5881388cf76a15a0ee1bf373da814aae8f2e82e38364f3d4dddf5c35166874c780c0cde94934c8054da3ea8df693645c5fb24a02799ca5e11fe05ddd91f9d4b070dfeeac01b147b8607ac8eb3b87ba3bd91687c7b53f2c994f0f9014ead569fd3acbccad8314d3b4b7ab1adb4a68339a96327a9bd4cbcfe58941dd91e16ec02fbd3d71b4881c213845d8b2f48531f0c48a804740c1cafd874cb50972e775d1b6327609b58e353bb23413471f6f253a7aa89df2cff6b0766267c35c2b57a5b29bd2ae80f33883f6056270701ff8732488c2e0684016f928c975dd99b196afb2a87a9ab52ee622e3df2285e95a4a1b7e356ff309731ae0e87d8129a106ea8de529e7cecf55fadffcb101b0ffb79dd308ec3d20c15d7fb54d3eda182c76f23382449ebd893653a18b9db3273284adef8db5e63f59896465197659e1cda8225579924ce4127f7c3b187b3a8aec1e5b8f2ea7588b499ae4bb7f14864b261784c7963f3b4641f69309919059fdb9a6584e78934076df0ff6913f7ae7a337d00bc6151988c291cee94e5cea21ce2833ccdfc60b85696623c9375ef03a528e7888ebe9abc292546481adf3c04c457a9e5c2728e2fd51519825e6d6e32086ce74ec2ddb4202ae860a83c34deb66b9d5af834b7694fe26db5fd7b28765a530ef8578f5643ce23ffffa21d716b76b6b2d505086000904439a55af0819c9a97796f2751a687) (by decide +kernel)

private def box14 : ℕ × ℕ := (0x60e000005d0000000000000015500000155000000000000043d00000000000001d10000,0x64c0000060e000000c1c00002aa000002aa000000c1c000048a800000c1c00003070000)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma ok14 : Closed box14.1 box14.2 :=
  closed (t := decode 0x2add242ff76accccf6fb45796b00fa97e0281e53fb07d47d24fbfdac079c7bd2751853ab4c03d83dda32c2ea4f284dc847e575edc50e9efc301b6bf7f8698857382fa763b706e37b645da9bd609060553f925f6f9b1f56f4b3dde14b6ccbfb39a0a5d5dc1c507a23a4efb6a81d86a821180aec35f8297acd7e96c19a46afab5433b388eae4d9bd6678213de1b6bfd890464249b7ed833345f68b13853d6658278d050c078e5a7207ee3082f120b37e6c57b1a13fcf89f6b16b78619ceeaa092516dd52af25aea0597270c5315f56bcf641e6f1a343135691faa71209978d4857163f2485551e2953e6754a594bafc3cc97e18bc8f20f6201c81225c7b4e588293ed43f3976574e7552b6560a5f137687e0806425081f0ebb665eb4760f1665f7e42654506657d03e174bec779f01ef69d3f261c5862648cae2ef92aa5ab90bfdd290c0a0d75fec093de22a4a506b144922ad18e0e6f3b9da29f46c4d43fef80241ef749612b7f6f70c41af802d52668abc5a4600c742abe46fbb1f2ca724315e7efb8e84999ab6eaf75a2e7b0a6536fecd9f88a10fe1d49dd2e7e63af4ae7822c36c4987d72b9d8579be80655931569005c764c964e220dc60d55d849bd460c01fc6b0d17d15ec0aad9aa3cf1571d42658bd05e960907f7567bd7ba0a5d87bcbfc564b5fd52efcd0466168b447324d0) (by decide +kernel)

private def box15 : ℕ × ℕ := (0x60e000005d0000000c1c000015500000155000000000000043d00000000000001d10000,0x64c0000060e00000183800001ff800001ff800000c1c000048a80000060e000026c0000)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma ok15 : Closed box15.1 box15.2 :=
  closed (t := decode 0x3638e58e2eedb30311ce8eac5b1c15d35286b8ac5fe46d077750e671ee19cabf141d663f4dfa0e928183103baea4140fdd698f29acb032abd59c2c9dbc71c285cb47d8f60ff69da5720aa4b284935191c00a4436c595b3eb2b9623ae1e05fd469ef59691064158299aa459b3373db8ffc8d7675d68329aa911aa95fbc968bcd32b2eef231da765948911e1b310a7ed7b4226931bd4dafc8d895fdba6041d0a8a744dbc330a70aa65115c822e5970c66acd4c8e5202ef2452efe640c6e7f14b6612600283f4532b984b8bed36aa7d5213402578ce1638085eb7175d576e19bb4e37d948a3b3d8ba1bd414b6c8a9f47c0bed4bf4059cbe8071373287bbe175ed0c5c2f72e1180f8d9b2cb3136bced9cd8aeaa25e9c24743b3aedc468b2200307cb04a7eca59f3a8a52a29c6d2dbff418f15d5bc975810d0e18aad8dcb928f4026871298a948e4fa854d4df81241b1d049a40e7acb1d166941f4a386cbc36c865d0f439c27ab47ef4bcbfe09ce6bb759e3920d0a971982bb19ca5b707bc3c7c0ca49e856965e05de2b55c0cb3c472936b1523ddea81897bb98f703b4fc790ebcbe0cfecbd58e83f4a49dc277edb4448345245e47564ab3f0ccfd2b7936f64d2ae94b6e2d89a625d24d0857f92b67a6aae8071a72b1e64f7460cf08e2864ea399ae57e6a992b88b0468de58d28c92740fbc70fd8898d4adce295f8534b604e0325ab8ce1f6dce55d697592b8d577ecc030e76164208f5148ca0e1c7ee0f14e9d44745418b51a40366c8270f6f6e264598b5a18d66ea1b07accc2ff097f7ac6e6ae2e2126e8e63a46e563b427e367e5691945752c631ff33da75b3b234683d14ffdb4f54950fc95f1d7b20ea5097b343ada2dcad52ce12fc8b591514c2d748590476e11fc478125930043042dd72619a0c89494f504caba77a1fe9aaddd824b43dba445b5acd87f94e3867c4aee2cad8ecfb4a2dec1a773a9cad0035883a033191797bc47ed6402496782b19ac7d2ac0aa0a607ca80b35b4c04dd4d6a9d1c05527f07646cf04ef6db73ea0cfcc7046dc1f39ea31ef3bd1a9e7c09a6c541409ff9f3135aa584f552330aae644f76488231f703866de65e139e01706444c80a495e483128325a6fe2ba852c9e27635553fbc6b2f579f026aff42d38f27bcf6e908978320cf1bdac50e3a313a64953f8d6a22853af3a3f81f4abe5afded851591450cae8b46fc7f7d5c9ff21d73ad875d02ae11e4a08e9f61ae079ba02ad8dc7a33b61b4ad6032e1e464c1270712bd6fb9d99a9113b29d6bc86cc2d4cb2779c9cbe7b3ab72f92c54b869b83e6b891d5e42552f158529a2cd7670b9b980778fdc302a07f2356741382358c415c97821321bbc4db8ffa0349c1cb9ac031d324c4d4d95d69f048413ee4b4514ae9f751d27a5a910cd53bfa1749cf2914e4822461794084c151f001b70d41460352d9de1b8a5b21cb97112b55467af55219236c5d878a142da1e8055af3cb69f5e7846d74a86bb53a0154f692159234606f025b6154b0dbba3216b658c2418071db49497751a10db2dd0cf234cfc17c2c80833f719c57a18e916c3822576341536df3f9f5b95914ad985edb715a74aef2b5432244433201b1b6fce74a08240ed337bc6f0c204d9d8fc64dddc0b607bb1de0bca0de8236d2190b4c79f6027b193fabdea49633976484416e1429e4ae8fe08d1e83599c10e36ac072423e0d2083d6599eac0006732f3fab6e438e5fc331ebc675126125d40bc42c2b4ce2166dc87b365f6d8ebb7def3a3781294b62106bd3159af9c9281a4bcd7c2679b9bcc822e807d8f85f6fd0cbc7f23728eaefd32365746707dcfc81ef46d81d99f13c8fb8c8d1fa4416c35539c448447dba4d0d53a013d7d5e82f11fc53af6df411c45b910b46115a20b4bf4cac5c63788e66f242c180a5fca59726a4ea1ff9855162491f92decf1afeabd17f8e50546ad7b00153e9c89ebaf54e92216db4f15036035bf53d3792407924feb63e3ea1684ef3454c47b80e2ceedc3f135fba750f20683ebf9aaf5f8f8069c6baaf660f) (by decide +kernel)

private def box16 : ℕ × ℕ := (0x60e000005d0000000c1c000015500000155000000000000043d00000060e00001d10000,0x64c0000060e00000183800001ff800001ff800000c1c000048a800000c1c000026c0000)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma ok16 : Closed box16.1 box16.2 :=
  closed (t := decode 0x19507a64a3638e154f3e682d1b93329a9e06e13cd01f30a957608ddebdf8eca221a7ba9ee4c380efa85e927c435a44e5517ac29c3de5448b38e1c075e6bb8582de75aafe6b2a86b143edf26833e8fe32c9198b5277877f035dd1bf6a111c68884d64d6f0a62ade6bb8f8f6cc724f5b5e54097fda1969eb351f665b367c35beaa36da317bc9a8c2a92ce4c0319ff42c38c83536d83c6d074e90eda61647925bea631d9662d20b1b22bd9adf93ed2d797215efec2a59905402e348651dcd5f9ffaad4e9a8a8f77e98b2009832f94b4c2471e5bbb4fbf6c85873344e6531407b068fb4c2e24a59a223db505cd7ed713967a5bf9eafc0a73868ad8a9cd477e3ef91e7d62edfc3afdca33786984d3647c493871f630b08c6068ad7678224704a4057cd543930fe7d8c23b1507b011099b440c86d90158fb34eb4e148d8713d8f2a4d55e0842ab6a4cd70f774c6efa07099117410c8fb58c5d642cde8b987d14b188506bc4fe377c25faf135c6df2c9bdb2f9612acddbf9aeda6b67d6c26ed6267ca9f1e84fc90829aa254b1d50c7a03112baa182f977d32cd5a9ddeb381add21554e74b681c342b226235a88bd11adec90008a3b7d7305b17dd5369a8c9d57a23dc720b4a94ff9ce3d41ddf0f5d1834e62914551c32818018e31d15566b8845b7c520f927b2f2881c7771ce0d506c783216ea1624fdf5709dd7f9b4e5f2def1dd89156db63203e5d0f0d181e237cf43acf31f26557c8925a18ac8e2ccdc7d36374a5abf902568e3f52171ab46b7d5b4b679df9d3080911056a243c6fc3f42ce956cc3e8d81179350760e7803bf987f0ab628732419e7c5ca84418c8d96e0dab90c5927d072f6995558fc7d0e67cfb3102d8e09608e474bd7ba1b8860cf2e26963b01e60dfed20732710446d48f25b4d12b76fd5039f88942400efda3d9c76470f57dc093995893b0f56287b8d99e6c30af34c0cb763009f5f6c9cf88ac7731e83d0375b1d0c48153f3abbb4f2203d6ed1cd4ba080075b621e2f2509202790b050e71f236af0b4e0436fbb248712bbd7c6da2fbabf02decc4bb87993dde17c7b4dabb0192edfe9676139de808db9c703a3c74c19d94134a37f7591487ee87c6d2f55305044a4002d72005094ee05c148c6b1ee57dfaf6c21cb0de57ab378c16ea4bae175058018e5879b948d54eba0faf34be59c14dc26683345a353473375bbfc288c4b97b680d4d1e47462e874f1bd11af86dc014420f0f54a5748026d5e8d8c6777808de919f509b7d75ba099c94e2a1328df65f7422092a1d2cd0d4a43efa78d6e91f0888a368afc8064e75cb90d4e31f0348a292fd33ec6eb027cab2df22e3c12b2cd0495e8a5902b771d879b19268d26662b8910599949d6ae088da9c6220828314de8f83708d21cb69cd768b433cd1562ab2953fb67dda80c3fc80cabb2e38fe93bf84fa4160c2eea7390e0e92df70c5b6a10ab8a3b341c67f0208c2e3813d1648a7f241208dd627ff011413ac01a16ff47af0143ea7ee130861f1e89982f216f0f78d1d8b076ebb9b53ba18eacb1e53546f76650e7693e6d5ddca2bf00feba5189d20005bb7cb27b1e69a87f16ddf877fef347063e0157eaa35e8270a50984e0ebd0e92f6c482c982ac69df879096af780776e7f4e86a06af9e50a9a92fa5ab701a201f603312a7200d02bb543d3d1919297913ee48280e6e0984152eadb028da95e800821adddf813a368cf5a8d1f39fa890a6be9a359bda9e631389b9dd955e90dfb7a3d9e228fdc0cce89706665fbaeca436c7375ec58342721a0af6def250d3b9832381fee1cfdafb130fa512c31f61bd7d2490a5d438fcf4644258413571a1b4c44f43c39d7103810abf85240cab659e44f1be02ea6a2db964cafb39ab5b7761f3d5c4fafcad5ec196c80e60626727f557878d13222db3563182296f2c936bdb364a4c7ee4c8096be75aba5f45c5133b99a35d38b096a0d4be2ee4a1c2140c6f2c3dab21da48139ceaa355de47debdb7f3e9da6557eccbc6d5063d42b2a9ede04b2d4dca0fd39b76bdbb41b3a62d59bb5772539e1f9a96e9df8b75daf20c783ea423a948aca7b9cbce220dd26f5bb707029bc12e36c4734648da50ab6ed9a1ef7ff0af5e0a0e7fd6a223163cfe6d4241e715725cd06e3afc5a25e109d6a6e6c7a796623218b5d87e5af21dc067389f152a9301f540d5ca4530b8b7fd3cdb61443dfe9b91362767d7aabe56bc03872904d8ed90e012d6e734182c0a907bc63997646971c771ac4773b26b08315c187ec908c3f60ed7c72e76dde4f5b2071698fa77c58aae197822706726c4ccb3c7ca43b25f7243144fa9c8e9794edc2dd2f37d750fddf64bd3f7115761b2b1f55af5e8cb788283a4b6f23d2acd28a59211e87812bdb358ed00c2b4ce4918e983e6f9762a0cf3b8dd8e1354dabfb1aa5ae562dd1912c884263bc34b9fa2c8f6abfe4d9bd385706c04821780b1997244f64d2e4a7bafe9dd52d88e302ad91688d1fc58ff2cc8bddef983e050e6e6d91b2b687a7c902637155b46c600575431e346ff3912f3382bd91856a417934d40533d46ff5c6fa45935a70f4407ffdaef6d055799a9264864b309dde27e2336417d0487bd9b16614eb921cfcf00860e6bcd80df875528c2555a3a27280fbcf75e8cd14eb38e49395656190b422678bc102a133b497854dd8242ebf4dd15bf81fe206ebb2e29ee4cc4024ddf9196f5a36350b6389c28a5612026d5ca9f706d884ac757cec45a309e976f10fcec7dd0f25e401b92dcf3c7bf845f5e4614daa76429b60bf5d17ca7774f4fd1c93eb75f6b020ea87f34f1054776fdc441a8e00f183d70dc432a957f73d46476cb03b6a4f8a10387db9b48e3d1b889af3fa967fa54178c9e32a2510adf356915b18e2f8dc6ddc1d2d6243e7c317cdd36a52b113d9c0c5f7d168be6700ffc043b20f2cdbbdf32107e542f15b395cdb0946ff912271334a2ec376e3091016d8c9f77ff567fbe8502ebd5c84456081e32a30e268ec99c303d9c9005cd5c62183118e35d491f139f77397633) (by decide +kernel)

private def box17 : ℕ × ℕ := (0x60e000005d0000000c1c000015500000155000000000000043d000000000000026c0000,0x64c0000060e00000183800001ff800001ff800000c1c000048a800000c1c00003070000)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma ok17 : Closed box17.1 box17.2 :=
  closed (t := decode 0x3739cdb62e091ef6cbb4377f8f1c18608cdf0f7fe75a8b4a24faa705158798acecb88dc889c6b2c882a5259420a6d7d2713d63d454eaf6b6daa7d264d3cb7eb1356fefe6ec628294ae7b8c4bf77a8e864ac1f00614c674060dff12b8880a26922d9e0dfc6e2c2b8538116e89f4e70af14b12d600c0bd5712b20aee23ddff1d20de4a2ca875e6ed5ddb6a5122726910f3e282d08ebdd62abc4f9ce78a46314b137e936016e45c6e66d06060f83dbaa4990823e130a3e73cb6cd4940d780d09c3fa99ca6d82e3c92fabd4331a6e9bb01c1d8e0d19871d40baddfbda800f4c484d63e49e919fc1082a2780474ac8b32befefc3bb30b7068e0ac238b48e2e5c3c79b678a0d1d72faaf570fab9166cf89954046ea7b020d87aa54c9acb5ddbb73c735ec0e6db73d9ecf03ffceca6471cd3caccd6c1caf982c9f5b7970b0731b544afd395034ddd0cb47684a0f676fa236c3b6294b57d777efc776df216c16f8cd19f5e70ff530731230060f371ed6efe8878a3caafdbafe44fb95eae4576097fa5915e174b67ad830d512a19f0c0097feeadaa8ea10a279565c8d7bb7dccf4badad858752b1c7266c7c5e984a8a53916b984b7caf1ea0f8a86a934e6584cabdca7263c4570) (by decide +kernel)

private def box18 : ℕ × ℕ := (0x60e000005d0000000c1c0000155000001ff800000000000043d00000000000001d10000,0x64c0000060e00000183800002aa000002aa000000c1c000048a800000c1c00003070000)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma ok18 : Closed box18.1 box18.2 :=
  closed (t := decode 0x164055881a83eff74abf981880e693bbf188ee13d317f11ce5bea648423abbb0d3d9fba14cc7524fbb911007669b53dc55445b9c5c19379ba93d4868fb3f37f4c33d8ab3cf23806c22b56840e1ff6e261247510c6c8c7881918bcec5068bf42be4f4490548b45a20459b735ac05ad30d9e4d60bbf592b1c5bdfd5bc06c63e09c1b301cea7f27c2037fa225faf0fd935f4fd2d6fcb99f4b6eba498223dab3bfdfdab346bd0a3369db1965028ca0c57db7d28352e3166258981d3d2ce3b010ce593fe0aa415daf6b882f485a59bdb684983f772ec7471ce405c87ba1d0edf11311b9a5f34dcc916ef93fe3f03aeeec79dc77f4e8a143aa5464d5a2fe8105fc26bb0b96fc5e3425079d5d826d049117989c772396e072938887c407395b2cb9ad75dbb4d5aa2c4099af3cb5194167cf9c1b858a5cd54ee2d0c1cb1f940b5bf4229061e4d56665e7f3aac8bc28206775fda7ee6b325b0fbe0dd6459b239104fd64d0222e44b974badc98e38f0d703190d9edec39f1b4a40f9f76910e76121243d02fd5627a06d0c433cafe3dc4fa11e632f215acec7a605927b71ff0fa22974086313d1453f2df3df2066d5b683d7600bb7f31a17c397902df996fed54b8ef3506b0d5d6f1c975f6f0720fc3c950cf4ceb81b1761e8f5e6ae74023d9dbc91ba3672fcdd1cc5778ebb71fbf5f2af7d41aa91f09f575351ded3f376f3b250dac96b08681c266c7e04098a2651a1810341f7fd6f5936bc50c686ed684d12d64466109cbfb5bfeb57f158ef4576877cde336c541134caa584016e308273324c6254a53a7bc33bf494e735d02c22605a2ca2caf92687342f4c5cb6230f) (by decide +kernel)

private def box19 : ℕ × ℕ := (0x60e000005d0000000000000015500000155000000c1c000043d00000000000001d10000,0x64c0000060e00000183800002aa000002aa000001838000048a800000c1c00003070000)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma ok19 : Closed box19.1 box19.2 :=
  closed (t := decode 0x21a25fc9675c947870592a68c9ee6ace4c5ae7de7fd0bba47d63868bd189a6eb43ed72dc3d8115408d4b30e7a84ac4263a50c7f91cdb60b294a4bc818e62d13803a02def485f503b10c18aba8bb033025b59ba1f2d092611398832d63b5694a22b4c7b92b50b7383ecb6946f56e7638ec8f995399882e56e232644d266db4052476fad9afd5c9ad17789465a491f40934d06274f08ba092449e06498e79c7e2e7ec668d59f972b46ad96917725fb767c0f73ddba9f2b49335096524c5bfa846f039cdd0beec3c407434d05d519fb8745a9f76b7856d9b1d68effecf18533fc0c309ce86eb8eb1cf3b78f7c121251017200196947742e6885d48d608f029fa2bffb437b2fa2232317e34020120d6d4795313292b33755458ad04a9cdb7994b1edfec10a195515507e71aa9a1efcd8092f155817ca8d05c8450b98301a65537cf2f678326389986458f7f838555ef312430c2a9b91b15e4ada009828df142004c76291a8e017bfeb1fb84f704e9b345aecc225c72110cccbdb1d4347239735bfafa1f65407cbfa2a84cad045cbaa4fd22cda1b15ff9ee63b615e0407f2533ca9581c9f08230cec2daf277cd3e0b4d2341415af87deceb160124bff1fef67d28ce4b881097193a73c11591614e2488ec1ce0c38b4ad1340c8db741c2a0f1626f6df77efd715d96d0b9c767c0b82e4f244551c75a70d82f74fe291d02fab73f516e628c2a79024bbc562b3684ba67a4cd0f134af35d5a8aae1428349039ba21cb4951ef8bdc6081976892776834496b2bc4fe669cc1ed8d9590d0304d0d57c7866df53114e4f86cc4bef9f8eb4c735979ff557e1f421fdfaae5c3abebd4a7f04d17277b7ed8f5c2996d08468c741db85ae6b231f12de46a2a4aa6e768c352163b50c04ab78665403ba1361fb9a620ea607385aac05a61cdbe5d464f2b4da29d3742a26d6cfd5ce3d1cab5bc6e032dd68fde6ec84df23aea79208b6775766bb3992b38a4e293d04e8e15a36d7ac4b1a470f6525ac33340a145cd4f80f3049dacb47221118d8e37593c34444ebc4dbc0ec62dfa28a1208db0b6d27b588133eaf124f274fd6d2e6c2bdbfae3d33f22e35d101a384125a427e086f5a48a4a4fec175a1f52fe6c66b82436325b98c0040ae899cd98732815d936731760cfeb1f5d9f453e89cc6ac3e72ac97c9d3bffedfaaaff657cf76dd92fd93c7f8f755a3e121cf090b0087679aa8b961173114ef49c179eab4557cd149700290a61a388db8525f73388ba83ca5fc6302ff1e775bb277b595750dcb36bf207c44819154dc5fc3f902226fed78dbbf1fbce5d4e3e271c819032350346cd39650d084dbe14e210f83e6a9d1c0bc93c5935a2a0b47ad60277d32ac5f31f95dffea0351356f352f087e4a1137019d5ce5e7eabb43ca724370352281d3c9e5e4727b01b97c224143118d0fb82c5999490aec87b53fc83769e128a45952b3c041d6ee2875a32d91104c6c5fbc6d3477cc6e48809dd75a0b39137dd2f36301a0c702d6d9b69d16a538aeca1b6564f9b3c1187841b58e83d1e11b2600e3f050a10c29adb1e1093e454f5eea427bc877d3435bd722c8704c8f0aa1c50206bed717aba345ca114078af867f4b86bfe2def2d58d2bee29f122b2f691f430683cb301d070c515bd0bb1c8b4023c01aa4217159a59a06dee2f93d1af724375d7c06553de3745db18fc2a3f580cf6af086c9b52702f58df92e94482aca02d141d2ea15243c06c4560079f82391a97bc26432ca758cf1b310d153b6476d7fa9aea6435f696454352c7e843c436d47c0af6fc167879335ed892eaccc94970eeaf78f6e7f4cd4ca6fbdaab7a41eb487e6ba681977cf5ac51ca5b3a4478e415ff8da87ee45dd314021342ae89dce07f853ca70f071c77f6450bd490fd662c180c57dc7671d46b430e7ad78f40d36340a3118194add5bfd9c21bde63f9e8b9d644cebd6a601bfb43000c8707149b8badaf36c6c4b63d982f7bc3c37e0697b0e115e96d50322dfa822635b1348253a0b1e0f0545346296201e623d3493f925fb9bb1bc7da9fe502b1e2a8e24133bb221958cc8e2a3ee6cd927b23025b0ab4669752389bb9d9373dede6e3c582d34893d97695deef8268b476678c7100bca98d16b57c32e7361cb404cc4c18cf42eece0dc544ff8bc78ef44d3d9d80bdc12b5efa38bca2614e6a6ad1304c0a01a3541492683ac536e26b768dc63dab04ba85fb99ba6d65a9889e33c04f7c66643cca6a568af9389c9ab78731820d3274254aa3cc009a98c93ad22469d72bf872074b460cac104bb026a804752f715ba90ac4253f5019a7a97d50b10670b5d11fad2437f3549d42cc4b76beac59f0c7cd65dfb33314b70386c5c8a2b8af4fe7873a51784d8a0165f0f695ee0fb057d952e49ed0bcce4c83526cebcc2b54c11d06661156cac71731487411f12e3a24e989c00a36ec307d911c76c7ace5b6454a510293699d8ee1583afbc7ea6253d2627996902667470e8fc29572280b2906ea01b9685a5d93719186d4cccf59855057f6b1160e45babe572b07c1b7ddd983235ec594067a0e1a36cd663ffd60ba5e8d20815163282f587ddd4c80144bdf87567006b7a1594840133cef447b0e6cfcd064698e450c392fe3ed322a0936bd8b052a35801e9bba98d85e978b37c7ba8954dbddc1592662b9531fa13528e6ffb8d469aaa2ad59d5ec73d75f4eda336207ce0eb4a1f8e8f5caab6384431238bc96874c21ba128eb9b3572ebd9585d9487348e99c02746602af2f1b4a4cbb644a309285c7138096f40d479efbc7b2f74cb5a51d5c3cd02fddc9f3ad27b2e4c0c1ebdd989a1609d4fec7e225c656a1604e8b24d88f2aee9c72d06839ba730c4ee8641a2a46a4637fb87c1ef333141ebaf7636d210fe22ca8143a2512fc9bbf633d8ff6b446585985b304e22f547f501a30684dd9aabd6b02bd0c8979d01c71e5e2bb4e0c012727f38a21c5f0033bdf8d7bfbef76886dfad544fa17a9dc80ae1d54bee83f7e6c6d750322e32350f2b875e9dc5f787f0d63c39c80c955de657ea8cf1677d40ff7da2736e6379b7d81efb1150ce91ac9abd8de31bfb9d96fb9a89668e2ca52f6abe9abe8d73f6ed56ab6b5c819b0c2de61d54a4282b4a95f97310643511fb67e3489c3cecd606f92eaac6dedb5e9f55b1b6bd12c48fa128f34930d14cbd06b3f7f69c71e3db6b95d1d81db7ebaacdbd53921b6f6b16da8447f4b6f1967020421a5ade02b44a61c6aef7ddd023457ae1580b9b0eac2c3e9771ede03141fef7018645537ad48e1e9c393bdc28968b4e105131602246dd17a544c165959c75cb42b68cd60fe00abd548b040a7dc83aef1757d7e4603c9a9a3864b3acf0b332198b6367e18540df7ecc2a915d1155d6ed5b678262ea2b0eec777e3926f096775a2aeb86de24e51194c521e0dd4053489acf4ff00f6f17835323988c24841e18c27fecb7479fc81765ebf51ab341711de08e7b33a883114e189be779f054eaa520c925fa2232fd9a503fa53151bd377af6a1fcfed97277c454ec0aee09c191091896cb2b4573cfdba10f89b2dccbab273e03e2735c67515dd2317238dd92d513169ca78b544745600f1a998cd8e96fcd991034861175d1a47a21d7af058ea7ee6d1f5d4febbcabc36559fc89f2d8909b08081646f3d3b116d3d50e7e030d62738c1f1ab55521927d33d6465afef021d71bea71189681ba0fa247802664f30a941e31f7fdd8802765cc538fcf82a465585f892e48fed8506944bc3c87bcfb98339811ee0da9d5572f2b28189cc22185389c2f0351d5aee4159698699ce2beb57f09e50a616d6b4f8d31f259c52c24d8f9232e4e5d26109ecf0ba21529a3e3d691446c8c0abc614f5a43ab592626d6159a8056d86c4c759da29606178ad98a312ca7636fd8917ccca0a37358611be06015beca79c1ef94cb43574d4860de181d2fd9dd334219d4241e38512cffc4cdfbc873647782e2ad47faff4814599eabf28f967487d2f3b39a565c07ad6b63a3000d6d666514fa39b6ecef5e45bc6ea3026a286d9a772f6de237468c0e28d5fdb041487a1c0c9580a364fad71becd5362391a67c4bcc97ef86f8a320e75cdab69d65631c6604f853f3b4a18b828d2f6cac0935f8a3b9e380bee1947222c4f260cfb3eb32bf1a05d4fda9691d4dc37d20124770be6191377acd73e9e54fe0cc444263d5430c6aa8e9c8e7655fd3b7c5f7a2a827e894dce6259a6f73024a03e6601414704d3f5d384832f4eb8835ac8f50cb593ceb07b7f34fab3166917015231228d22213e4042a1a12154ecfb7f11bbe6af64a24b885e6633fab553803174860f5c785b217306ad4caa2de15739023143e5402aebdbc846de8632f09756746501e3e68de651d463f5321cff5c7ca894b986496e02f25af11f457bb73b83d00086cd09248930fe1f4aa73b237d89a7348555b935cb013eb082dc36e6afefcd020cb7e15c4892467978adf36e8c7fb96a0ac5715d573316fbc28f498bc0f399ec704084b2c6f6cd178c4ceafc8afc55b3fade1c7bd2c934abea03cea26a050a637bc6b2af7e1db7cabe5b5d7f200bb7cfeab1e651038b98867c832f69a366554004bfa1f3d99d53e5d4862e590a2aa41e8b42f7f46ced99da770251aaf6c8e32029c42dd653f8a2750481704746b56c7a278dd4452ef87996e4bc4dba646a8dacf2d3130128914732f5d78d7595c74df85f1456eb78ab0006ebac00c56b6558a7440720b5c47bb87bf10a2b4f9c4061876b5b089e347cfb39a599dff7eff852db518809ad53b2c21adc9cb864c14d2a95e312388e4c8fb0fa215f4d6cbdbde4ce859aebc7d5aa52fbc22fedf8a81bb5952859789ff21e92b7215871dce6aaf0cd683dcac087c87df05e28e7f4a9b9f754f3059cca0684f7b0bab96e666eab2e3aa7c2cc2561d08ad1f9a59fe1ee341f3870bae3fbf1026f3ba37b27d6157dc2915df8dadf87fbe470a04063e0a75ac36de79dbd70e9580f47553b02478303c351b4745c3f080a1) (by decide +kernel)

private def box20 : ℕ × ℕ := (0x60e000005d0000000000000015500000155000000000000043d000000c1c00001d10000,0x64c0000060e00000183800002aa000002aa000001838000048a80000183800003070000)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma ok20 : Closed box20.1 box20.2 :=
  closed (t := decode 0x846fc27fe7e5d647610a931f8c3ce0b3b558ff93898b4774cbef1e54f6dc9e6e3af7cd48154ec49658bbdb094041fef178a27d90bf21855196e7abfadd5aacf9fd31f4ad9edc0d1c7b4d1fe341469632b5d004ceb95d23d52b0b23394bbabcb1d8fd785cb0c389d45f8f18b2b7fdf81064334e5f6a15e6a21faf23383445701eb2a5a32abe5d0a3bf3bfcc17b77c84d5d3e7527e16629954ce57f03150694c5c795c5dd02fe51ab26be9cfe1817fe2a5ea01a5a2ed80994c06f61aab1be3efc6ba5e02266848c62945995dd00a3df418bfbf620c9545b54f6da0b4e5d91e3807f6abb4b31b169c77d32fe784177236938dd3fb80740a35b3b6b87e363a5f1a17d7f1a111b8e08679feb68ef82235c06c9c40c6456d7b32dfc3282492014420f11971d595d8ab996bc991b77b309aa7ab5735c87c76b5d6081e791aed8fd1063d503b2905ad5755d55e917f32443e7a15eeb18271fdc4e66f51e496ec4e6de1cb3480c936d92643963c18cb9caa80070433249f340680a84f5352af50b5e25a957ae8a867ecc9b0a5994431cfa6aff0f949aa1ba33aa714b79999ce408076655a9c228887f335874dbe8ada8fcccee0c61274de56b9b991003a8328b1660bf4202e7f49d2ef99edb9888bf06b0dda5a63c1fd6857ef8e6140866b7b8e4dce30717665a5f6396146178f342e8d159a7967d4b5b25a1aab54a7667e0d3112c5d11038c18eb254d84d98d4f7cf6da7fd35dd8468538a9fdcef4236c50dbffbc030953482e1cc0628fa6043ace4ebab86c689484c149e40476bafa4da8b06b7c73e09d74a16951e11d2cc7610a486761d9b9299334cfe63501e0fb7eef7092cf292e50118e7ef348bb7ed84e8667f4b8da7b4ee798d1a653a2136769e7db88e33df2d8a927b1369834f9b80567807b4905245ad82a38c08934af3c100437f61bd441649080aa55be845bc306f52904ec6b659c050c670986834fe7d6d66d7f1b9dfc34491e825f8f46a7250b8352745265dc2ddd02dc5f8bd2af34b371a604ba52ada952420e0cf1bbca59d363058a1f3607f388d52436e4b0bfc2de77b8fde04fcb47b1dd98d0a0a57f06d8c40048a7a244856bba9564f327e1f5f0d990aaea3bc4c85185ba086618222487278c0c504627b7b6d18a3f1bd9b7c04b2dd502d73be1b04f8a59a755ffe846500460fe3c0f9a0b0b64bbd5bb99f874ce2c717467f5fcc2847e4ea3be01e90c9d0f56fe047ccfcaf75fe5f9aa85fcace38ecaaab170ff973cf7c77d016eb9c5d7c7ad124e4d5d07506c39186cb227fe4b59e8fa7e0c81a5510b4bbd50bee5c703d07397d6f76c6ba00ccd367d08478c1b721286782630e691ac934dbfac959a54531c4ec033da7d702392816e1618d73a449c013a6a6b8652c4118a909653531a8a568255f9c3dc51209e47c4ebe6f63b3c8b4f3284ee33cb77a0001702973e809f1b237535b8a62a7c6dc85de674a9e519c70709db8e06dbc785df42f56138834d7b96be4e3a1638f73d973fd3118eee26a9db9e1e2eafd9ba89023b9ef53c76753f6fe24d96e9ced4c6ae77f5650c38f19d836ae45e97d947b1f47283665b00aacee228b3430b5b0f23bd1b5fb28f3849a2aaf59d83d083800cccbc63760b72c5e2c4ea9ac95de8b84bdf4b33cfb10e36af0f761e1e62863f25ca7abb2c6674eb5978d6eae8b9515eb72caccaec8a520069746a803efaf6de66f6d23950268d6c7ecc15875fe7abf43b5912debe4c8202c2ca37b4e8bb7fe964c7e1bee1f61b6265b3ab06a922c14cdf4c93b57ec1992efc32197b49bcb7c2c225061c96b3dc5c7071f74838728549a458bf16a09374d0bf67ab9734c57cff9e2959ba7a9e0856bba0ccdb3342144ca5894ca27486ba9c9ab1156d5eadff711c0d30d1d915cc9735824d21f3f7723585f5eb5eeabaf4fab45996cff69d1e772594111423e001689ff23f5d9045e1d3cea45b81c10a06b25f26f2ec7266b35f8070c0662d005765dc75067af55ecbe93b95f9c64c27ab04e1ce516dcc33de749ad9bd9f1068a6e5dd385fb1f156e5b754066cdd71445c67c7a872ad7cd37ea2cf3be78c09e5256abfeb180768806b13948472d54742a3967bf8af053fec881d392b560fcd57a636639e6704b4a0be548560a9dc703fca922dc7a36af472028481557bd2417f1b247b753d4c189c20a53dfc232a2269399f8d790ef7ed9ab9dea0e31f5d74a063d8b89a4d284405318672ad994c5c738639c579339f92862da7d79ed8138725dbec7cbaec66018197a7fbf0741484737481e97cda2f72d51ae03f899956113b97f653992bdf4dcc256fdcf6aa9b57c608e67d9194a117762611a3a540c5617b714f2cf0006b413c8f6c6f7a91e73f9edd22bfc54e856d134e9e8ccf54005f97b72b68e5f058a88025fbd469c0190c60e54e292a23372919c45e0cd0e9f326d3ead2ad3688471895baff68ea89287f8d692a9c327bc776e571293a12ecc4ec7d2d64b0899ba5197082e89752f69e08c113030950823727a9c8ff082ff311a6b62b126616596ad0dfdaa992fce706eac3663ecafc1b4503a8cb73d234f5fc66729197c062b28a901f59143fc6d798bf3e55898c1765e3115d83fab92f182b6a7b54718e4b19d3780e27bfa8bf87acece09adc109a61d4e769b91a149b899ab38ca40776055a437055d7fb8cfb2b910c71d352960bfd4e1d2d27818e69d5958983d6489bfe386ff966b143a0e5aa20eeee907e89e447e927e64fc370d0d512d02586087ab57d25ceac95900ecfdab219241724dd92e9e67933ffcb89376542503e17336fb74b337a3644f75958140903964d78b88585f3ff2234c4f8b7d1407c07e973d1b74558e73561ffbb14aa12b17cdbce8df022e1515a50389e473eca45b19f35ddad9973616) (by decide +kernel)

private def box21 : ℕ × ℕ := (0x60e000005d0000001838000000000000000000000000000043d00000000000001d10000,0x64c0000060e000002454000015500000155000000c1c000048a800000c1c00003070000)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma ok21 : Closed box21.1 box21.2 :=
  closed (t := decode 0x65ea8746f85232810eb59a9377d2851e2e59a6aeca6cef5ff1e5dd81c3bc731a08cfade6d8e56739a2d20339195a4d044a4c6621409e9c00030003bd3248eaa30986c67673b1771842273f0b99449ddb2549c100ad42395db72e5cb936461ffce49da76e639cbf0788a89244447c776a614b99cb5d77eacbdb196979576daa78e02f4af6012512fe0724d64218ccb24612e4c412188b108a53274cd35adf0999912fc538fc7a43d93e76ae8301a0ab50b4abfdb1164037c308bf2095e8585bd7fcaa73776e26d106ba35331511cd48f83456d86291ddc822c2d536d7c05e24416acbcce20187c7ea9867e293e564ac0eb62685f287889b67c39596de5eff60b8c31e758b969d75d45bc9714d23f8ecc6dad579d261823e811f264952186df5c1559e3e6a5de3b1be6e8315e7b0ffda67b4002812ecd3898f7b41471c3c1ba4f42a43a0c201ce4ff600e921eac9edd5e9b6c3644e1e8cd8779a4177d9001b8f780a0caf1de372605ecdddf763e6ccf955038eff5af5345beef672ea83b2dcb9bd6e9c2143ee24334c40308e64a293833d97a0c5cbcf65a6f9642f3fe2a6d05ae67bf2215fc153e10be206145913f0c0133c8b7f9a780e8a45e8bdc17b96ab5dbf706a19278b71e882937e274dd892c1bd9c80cfbb617c77ab0924989a08253821195bae34babd9462c806542f010de2f9cbfeadbe07a7cc17fa9a534df0e989bf8a8543f4571bf9a651e65e85018a3c84e465c9306b3f4453300effaa3f09f2b1e8c4caedb7e050021b542aca51fdb2546033860e82b69e3b959d77601a711df2e426c585b0afb5619205b8c972f58bb905afcd4dd54942d9b492a35b41dfafd0fa43464ea091a1cb2df31a62bbc745bc5ea5008d5f04c9ca0aca4d5bfbc95d06b79d609073e2fff9196072c24b62fb24e349c516a23065fbe09648e8a1351373d030fd4ec7d458883e3949e5f18252ee34ecc7391733316030b04a55b58d7d4840ec21a51d464058ae2fb621a6145a5e38f46584ab06c4f9cb36fa655261c48d0295ef54d9f9ea02291e884f3284fd1a756b3ff03f51c4efb20f2512ebf0372d64d5fbe59e9e2a9632cc9a24c7993974d09b6e601d3f243177ed9874f85701348ae8fe464fe63752a301e51e28ca6fb84bb029bfe3857d931ba3db6f861dedd7f683492fde4df70a986b8a0ea86aec85960b42f2652cefc7d388ec976fb77f9a2d0aa2ae2c5b091cd8b2fb08512c59c7b306edf824d1b103c2e94d492c911936fc9395d751e0b1d6976fedee84fb6480d15b613e71bf296669f7b23eec112fbccc00cdef7be15cb14da1862e585af387802bd7e858a1eeb7a4cf52623ded9fe9d0ab6a9f3e18032f55b23fa109f7602faa5cd373681bb20e60fa5f6a6b58d1d2d608763c5f79f0a4a02bed491e009916d549c7a4b2f9e3b4ea76cc942e7c2336e4a5081d4309a08bb768d88a23b6124fec090df832e886b9d8fea3ef18fce706c213c5231eaaca2460cc9693122f2b3ba0934cc1a6672bfa049de2de810f20069ec16880a364b12685a6a866de71d2e779df93b13776b8ce54483efa0e0a0d1b898ef4c10240873bf8b1a238c4fe4c890ccf03dc805d66d071b91bd5e4c7234c0ccf40c75e2036f1c3a12214deb9e77d3968c4dd550fbe6c6199ca496b8cc79b1d7f0969eae583d8e34c7799a86e8aa52e5993ef268fc44fbccc83c587fe14165dd876509bfc46af6d16c90f4b84723d33c4b88dddd35ff2f1453034c8e0a891c00a80ce9bdc2405bdf980474bfb302e945e91bc3987765e4da62855ef101da5896ae0ecb3ff456478efa7fee5f1e4799787d27c65810c395a79343279bd234d5771bc6a92128da59b091422dbf6d3eb795ea285daa3d74019ce7f2972e99291c5425b5432007e0a617f9a3cd92def7a47a24b9e853f0ea3198551e899f7d78eebc08ec8c81a0448f77b960a55b50e2b07b148654a9c2df4568780bc4880da5683d3cca86bc222420402f80faac66e679a4f468b3b81a153cbc7a16ea80d4f93987a1417b839360b9f78c509e03751df0ae1fc87107bc5c3a2c0497be4f00fc6cfddde45f126087186c60bb0231fc29bf5283f689d52585bc8cd065744c871f62b2e03bb80a648a03ae48c6f7dd5aa4d0d2a9b7266d9abf3aac66f2f5b6df2651e3972f9ff097df513c5ff17919d1f4b9bee25ced5e81a3c317e0d258b3c6c6c54ba11cff75c875cbd446f712addb6af492f596306425753075493eff21aa421ea2e2d4294a7fd9239a84a74fd22eb6d02d8e7d1bfaac33d07e219ca20893c0b873fbb1f5ca95d271a1b69a05603982e60fe6b668fedfac3efc9fd054f3b5afd3b7715ad36fe1d121293b8c24626efb8a6374ff986d52c6e7735295b616d31a267a4498ff5c19f801cd893be34d3f3bec121f8c5464134567630a4da139f6322d83a0f2b76feaa08749edb55c51548ca9add2823764df0de86870f8d276d1242b3b84fcf5fcb1326ff5fdcd8154e85dbe46998a194ae614c13f69d9bc8bb083f7efded0e0db52515914f756f193cb74f9da94118400897cc5b366c6193bfeac104d286571d67efafed74b1a7a377dcef247646bbb39c304aa8795e4c3a050fa014012a464475b144beb6f3328c8a31534e401d4fdddd1305a9e56ba61a6f538cfd1b8a58ab57e4ac1c384a23e2664025893ca62eaf4584605eda1641b705d0730f133bff9572b5f1f04ea1dbc56a4ce030c83d796c72bfd82ef0e77668611b01c8c43fc55bb51527a3cc0b766205a3503dc3dd9f0ef5dbcf3f2faffe089c5d538a15aa54fb48e27d6e8d4b8a0c4605087aa90812e4308a7eebaa065644b56be1062748e2f49cc439f1aed2a08b4bc527617973686bf7348d834861c463b43d8f274d5d33d62ff641fba7b572c8b84f4227623f8b3e631ff71734424da4970e8216fc6d38ba06847c6d6ad3882881bb4b55af92231d422bf37b66d4be7cbc9f5f4977b57749018ea54494b0162c69dfcfe92be1eff8b27c73dea570fb6ed0702768416b335c45bad82a4cfbb151f0d14764b855891980a029fc90c1e240d84ddec5af67b165ecde1b2357127b5e52a7e934e79597b0e445d808e85f87553a0c12e870b9b659f273546ef742a8c215bd15496d1301c0ecacf27e0bdf3ee9801ede2832dea0615d980ba16e3c4c02852026cabc7264a7e8847484184810c517c2813050757e9accd9b6d89815ac85ee3d26d8df9a1278780728259d31c6534510593f97f7649d4b3ed8db7457ace927288c7952fdb16e2ffdb7ab895565f8ee8cfb31684e5e6e9bda606fedf059eb353ce948f62be9faca80a5c9d9225945cbf069503827864001984071d43a5ebd2c2739bb00f5be8b709c4353ce0485b7a51adee9b2ce6f9e541d2f2e2f50a46c7444a60ed1bc307234e8a055f625ce2a39f9f731a7434eef97a402c3887c72ca23b70b27d5d80a28736edd30140ee382a3b5a5aacbd08dbd558e8657f9fe4a2be9777be6594c1f25841694d85a8b5a3251cf8165f0a73dc6ed475a9cadd7a645c2f4a48849de7c704fa216d2688e7ea88f66a1510f09fd31a55464a9beab7131893a268eab3cc1300561cb7215371fb44b9eabb4102f2e3c5f881f5d5ab8e821773d4299601c1e6c7f6d3ea90174eb886b0f339dbd4adbe490e41f8e48c8d6704df9df3cbe34cd45d39dc9a4a214d6e99f9915910693aee6c3e0063d2cd7266ef5fa2326192cae17613c868b89a4ba36176ea178dbeb2940b7f13bad63cd9a7dadc447de11a71d6303dc6eff1c1bb282522945d4642f16d09fb8907d33fbfb3a2d3d84bc65c644a3626fa65d2692d0ce72d45a122b20cdacb0766253d9e32ec0db90cd1c267e0deb4a9383c8db558ae93546e9a8e9343135283dffb203643faffc333d27b33fe5b5f1925e7ddb76364350e9ce696b2c32f8c138d31cb3f4e94d332e4ae7ffcb216f89576818e4e8e1314e33f1e1485b656da83d0f11981e741f311c26c930e04fd8505c1497eccc0944c29249306045f6e980bb2c3976a92a5cba95cab5fe30d59c6a8d5f30ae39607bbe645e7fda456fe89253fac521b4e8b6446b669f6d7132e950b882d38b3362566d1069a31613bf1a7245f4329e358287f76b96bcbf7bba9523a398e9ce63932d1530c145cf202556fee4f8bcee5c417cedb657b2dd08f4a19accd6418555ac1f3141a01a9cdf99ab81e883a3cf34c87508ef7e49ec58327371b50f2725e640eab38411ca7440d3c26f1d0b370e2025466d50e9dfdd5a804102c46378fce687d9c6cb1b6269aa5316ec446b335a5fbe1cd95d62af133cb8119b96022fcd7bfc581e71364d381648357f17a87d3bf148115a2ebe2b61c7c7ab038a7fd41ee1028b6f8fba8b5d5555ee1ff3a3d0e6cf19152f301d003e2ac29d3d9a03c604685e3d8552d4a38140f45b7aeb2a6de97e1e19e47ef20f00094fa544e14954242426a047d3888ebe335e806bfa851e8d3f482d72861f6af7ba7823fb6e47f77395c636ced4ce0ccb5310c6c5be5997cb023d0430f12efcfeff1eadf503362cd7be09530af1f45c114aeb49e6a1b88eaef9bc5b01caf4a8) (by decide +kernel)

private def box22 : ℕ × ℕ := (0x60e000005d0000002454000000000000000000000000000043d00000000000002454000,0x64c0000060e0000030700000155000000aa800000c1c000048a800000c1c00003070000)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma ok22 : Closed box22.1 box22.2 :=
  closed (t := decode 0x60c9f2814088754d59c969a29c6aaf63a67f1ed4ad19b96e6e719446f9d244a30d86f62493cc7b3b41d234277f8608829f61f67d77ea58cfdfe621e109e20fb2b5c7d079e839452cf3da4b4b76d87627079d9d5f955d92ed7a346190d27efc13413804e1e5ff2222ec1f115926e7e49b126372d00f0d88ae0db507868720d27834e148e97bef5d0f43fb7a2d2b9577053215b98a0d19f95582e7e7ba3b588a4cb2d9a16af285bf0e8f346a86a1600cfaea32ea99ecb5aaf4d8b1095082c144aee21a9b585df2dbbbb377e9477a3b0e383557ba91743cce4facccfbdbc8f812edde00fe1dc03891f117293f4a45bef24f23b4e4b71a548e66c549f3b2cd7e545089b4df00b31e34bfdcc75cad9a3684514109a8086b09ee71f7e3c1457902fe7c972bc9f5d650fa9b04d273e1b02d989dbac9cc1eec9acce476f2e294dbeebb6ad63dcc4bc70698adf485d0e200f384af5e837f04a49666b3f0e10724db3756a0b79b390fdbb40d965242f0291a3265b41440b33ad536a6826ca92e51fcbf71cddc67525f9cb2a051ee5554b5c95fdd527bcefc8ed048f480900256606fabc46bce1e241598f5a56a2f367318baf65f4bd4d9fa6837313a05d5d72aaf8d8f2e7c6963f5d25804c80a060a23b4aa081671dbb6a169b2ab8a9b4282eeb79741bfe0064091705a8e6eadfe) (by decide +kernel)

private def box23 : ℕ × ℕ := (0x60e000005d00000024540000000000000aa800000000000043d00000000000002454000,0x64c0000060e00000307000000aa80000155000000c1c000048a800000c1c00002a62000)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma ok23 : Closed box23.1 box23.2 :=
  closed (t := decode 0x69b3fc886c0b4c102988c48ff1d7f26e4ac08a67b3de7df6865381370073088b4a47989c1ee692bfeb3314c7739b269644bedb59545098b6d06dc2f32136c440c625c6c760c4fdd8424ac3e7ddbf5c0d6f6c94f3f1632c1ec7c65237595ba958beaad8c728c2bfc0fd1935ac1dffa80372fb0c44fac303699e538a6d7342008998aa88ff48008541cb241c5449b71b5c247d5bedc10edcd4817d6b40e6e6210b52586a92403d77096398ede51702f04719619eb0fa4ce3ab36dcb8ce88c94c2a74faf1b79858b8af8061d92b364b5894c02ea6dec23c9d0c980ce61f6628dcab219a8ce41f3e991c6444295b6f2723422be49e33f9d9b34ad68feaba5eb3f1ef8bfbee8500d0d2505d9b248f7dbf90e03f0bb28aac9d302d21bd43a3d9825d55e5733e68a07c51878ad71cedba9308117ed35a8467707cbce01aeb0282191fc03f2afd5905093f202ee49738c3c87ad244046b16d19988794af873a8ae1160bd33acc2320e6c8b818035cc7d43d8594631fdd1150e3e72ce70bef74d485593670b74cdfea2ba362d985951eceb3afbf4b39e8bdec633e684087571202c6964f1235276019324cfc5bb4cf8306b9a5b971d262639f8826ccbb657328d305d5e55792ea207a4c3150e223cc53e3e0afbf940d61b7078b715f7de2707808c89a4ad7466d0273684ffeaf102ff627ff05315689b7ab6f36af5101f8c21a26ccc4ac7c255128bd84772b90e6005e0b7fa3adff30bc83c5788f19e49c1cd91c3cc90853294b624abe0c4493ac4daa25cfa5dd048e1fd17a2df53845fe6d5e937c0fdc32d24bf58981f99b888b069f5c43bf41b44edca668f38d52cd18c1dc7e8316f10bd72ef9f1b35a0e17f710e2116cfa12a762c0e65fc564699153cd239c1fc41de11eed3feeea0071e9b35523b625a24a872466ced14abf6ecdc17fc710066b49e4bee5f1d0140a86a9a1e65bfad306a8190b9fdeca39ad79f959f6a4ae9b893998e7b18f16fe89ec89debca69da86db41cd338830f994f6e89754680a1c80f1a7163376dd910520f6e574ef50d8dd4e404a2abe4a6a9f9d9fa4654b13660c70d39ab68603706321d652b777ef053ce00ee1c2c1c213c2a50a1f92be7fa5379cb065bf3d5c67ce6ff82affa2e65f5dce39d1aaf1d490de735ddbff1373cb48fd0134121268056d28f11a223ced59589a75a88e6eb9226b5a79b27ce098c554229100a3d0d559c6047095678701397a950a3bd5702ecf47d789a54ec3cf5b2c7d1beef94cd25986b8506bf1ce6278f676f0adc972ee557e76d0696bfe396c49695b72e03e978867608e738e49ee913078bdbe76c58cdfc8a75fb1804e8de8cacf493863319940427be0b302b39026f853443d768677e156150f9e93d68fff6984d19e3ae9015cecccdafbf49bc751371555faa4e6c78ae3b008cd7c10877a0f5fcb64ebb0136d2266c87bbd5b4f5398338e) (by decide +kernel)

private def box24 : ℕ × ℕ := (0x60e000005d00000024540000000000000aa800000000000043d00000000000002a62000,0x64c0000060e00000307000000aa80000155000000c1c000048a800000c1c00003070000)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma ok24 : Closed box24.1 box24.2 :=
  closed (t := decode 0x216400800e18e5e42d9e3477075e18b8fe5981034e90da3fc17f2a5520332b5f9eecebc3b6439cc6cacef6c9cad04929eba78a2de17028086098bb11f408d8572b160a91c623de0c703630c56d197349121ba57c3d7100c7d40756b8eff2e6fdf7f5a9692ec37b72a253d0c7962b311d1dd8fea8a9cb5bbe2183924bab676b5c9554e9be6c83251eaa7a810a4aa0fd007e06873947701f46f05539102ae47d38eb0226d67c8ef03299b2ea1dbc7e2fd76f89490cb1f74c92ef79f9f85ee907cd19081f4946640640ff31b3599add5a2cfdeee32e155cd5b484538064ca2a928b22749de34dd0f920ca88c31f5e797581bc8426f658e1ace110e3bd193c8be9058ee1c8eebaa31aacab5c62d94c0f537accd9047bf9ef898f28d61ef447fae3cf5a048133c182be406fe3e75344a76c6b239625c5795d43c1aee45221ad7fac265faa42614a4c2cf44f1d90179bb31429d07a89c20c1b0966662eddd130fdc6969e8ba65b997f0b57849859eddb2bd4d02786e611c678519143d27d09537755d7debc89dcedc0cbc8e6011a799e3d2c213a05c1b5104eb2b896a382deb334ecee71769b0b661c68053af170574547f40275494030c25213c053a21b9529df633b762d8ba9ecce06270545293bd952d32dbdb5034946367a984794c54b0894613134cf10cc53e7de5442c479d4e83c316aac74bfec6f9f75dd549aec7b33b1d468b650d8a87e4661632c6f7eef3b2861aa34d71249a4fe5237164c262c5d8573f70713dcbf860bb80c8b29ef6f589543a891f79f748e492b883c020b672a4a39f647e6fd9c103fe9073c83daa8cfb84b204dac6718017502e82c548a58783a7c157f3a7a5952d81ac1219d777308d4d399237bde8ef5a5cfced84eecdad63cc9b421da151db399bf4ce54674ca19f47ed18951ec38747711709d26449fb0759f3c2bd86b0d39f1b6843b4a9d4dc3a5e2bb191164a506b2ecafbb4e95ae1e1d8689a7259978173c74fa883302bb6ea131dcad02ae710f9c9ce6d7099cc854b28f8c70f7c1411e0956b640023e726e85b1c36b74f38c7f40f00f0f45b60d2cd5ed41eaaf9e7429629c844bc4fe815741f1a6fd73f684af327c58831b022e08d5350f949b473e855840d5493641a20117cca6f482a3c1adf5e766867994fd0e5aff4c9fed65932e3fab4947bc784276b57aadeb02080414da357afe7e5d80f045b73c1cb9a8b12a41cfbf59713ce6a705ce078256832d10b87b9d1d6c3d5de02761d53e0253ee16c0698fed4d8e6f66d1494ea68a86478f8965598ce20e6d7e69402a7a967d69f774d14bad6a81c7a85ef119ffaa87f5c94c0c616e6dace8163626b82baa557145d7f9b7a701bd37f2dd8c5ae60bb909a966d1fbc0b1437954a5aa5c9edb374c4d519fa610c328d8bc23eb2d04b31fc8fae0d0eb37c491c38952c538bb9341d5d7f65c9eb020dc44b82c891189d855cc0b22469fba60e3cadd3ae960e1a95ba4f805f4002f104bb173d7c4d2bbd06be48b78651187fa0c2d30559e047172871e98786774d0f6476ce4e63fccb6f8c76817484ec65251c2e64cba3f91f6e5443a06408c1954b2b7b532c40aca6b7fe66fb4f76fd021e5008ffd2694405a7e7754aca91b0dc72b994d239c58d398997a42710b098e489e9577ed68a33c439ed7887655f9d6e318edb3ae8ba78e62cdf545e3f819688cbbc9d95caff25b9ad739c9c61a31496f83930b4e7ed651b194f7aee401e99c91b68128df3f4895c6424698f0fd93d59cde9f87a2a61153a57eef1d903d3fec12cdd0ce20174e7afa7663ff8dfbedf987b241b959f0d8c5b1f05005fe74316db0f2bf125db2dd566f78be697a6c2aeb9d70c4cd1bad1afd132532b3d4541cb9277e28d12a16930252b8c0937384d905db4cb5cee939e438e781c31217308875aed208a2ccffd016bd1d6b9049cfff2743014c32845453f0f23b5f179c3f589bbb2b51100b8a249a823c8fb4be8888edc3df17f76759c04727f44b5f4486b543f7514f0b4a1a7910084545ae782c461f0c0c12a8b0de92b37074f85ca6ed02ad9245e7345c052ee960f2462713913fe8ee94abc91a487dacd40bf6080079dbef66fd211475e8ceb0f7fe567b25c454e242337d2956c17b0c9a7f480f295c3a3f43f46fde6b30e8df498d7d74adcae69e520d6e70547398c21572ab0f5cbab368f8751d431ae41ab52c1e4623b826a41c11fea6806070856501ebbe63f6e6ce0f0c1d6f67487938389ab60a173f761eaf41c7eb239ad15d44415f148da7d0b3a0a81c30d4cdc6ff8a7b844226581136c9815389c49f541199bafef68209b416d3fc8dad3ebc4f0bf4e1791e3500918d7af8b666d66d4f9286fd18177747641ff444e15406b1ad21377dbfb31dd7d9f8e3b3eea813ca469bfaf398a930f3b0866ddd058334596413435ba9e9214768ca6f754d2472b8f34687b7a61199b74c7f053586e717b674e179ea7b0a04738f4e22ae31d13a6fc61c1c118087e5e520480c05e81d0ab7c2292b1907c52344a32865944fd6d02ea4b0d475a357ef6bf75f3f3585bc7cc620cb4ca3f7a9b8b8309c59a6440ce063adfbe8dc64e4a429e7246046d77c40110fde7269b25d2bdd2bd1758428d44f1f23c794c9eceb2f9cbd1746ca4d0b8aed3e1e1d739ae3a948bbf22d053fb99f9576b66e517543b0caedbf39fe586217c2a95516da17965b4834b85aa6823cb6ab9c4f1a71342ef647f60205da952b35a1e76baa490aa1c2e3de8c4b99adcb0ddf533e4b3a049c774e193e72bb2c1ecf22827c6e8e2cedc808df6c43b5d3458e5fcf534789a81e8609edc44a7052acea7ceca2a8c53185d84aa134c4ad5b6ec629e792644d6e5661eb91c6e0eb3310292f259afd4adb1bd5f1a8b34bbf9a370f009d38ef142617decf731eb2d7a9a47e71ce968c8fca17585bda033f1a14debdd05aa1364e2f737a125d0b2f02bdda9263ec623e30328c77a4a11644d61d2ddf8977d4955169d8eb02bc6e57e6cdf769d543b6b2a842a904e123a231a364af6f9e4a4d0c6b594147a7d0b25afed61e00b4b9696e9f710d5803b55095f8456a94f7c181fb53525fa4a8f889f71ef8803a830b79ffb448a100b80183c38e24100d524fbbebf96bdee4af79fe9237bf3a0d9645b05b4b39ecb143176056e3bfa408ab8ca3eb0f392a421abbddaf879630d90ae63d4f7f90041c2184b3fac151ccd7ea564dd7e5446e8579c1d3bc7b42bd994125b19f0e75386b3467c5c8a185dda997e98b364228cf4d34850e2cd92398bfc32ae09750994ca697d49c03324a7cb7e3551c8e81481ffc4e2ef214321a7bde0a12095ba9268039fd0bf3e677e11b4ab7489f13b98d60e5c7d990a907a7c2a41a3d0cdd135a8d4e779ab088f93eab3049416c3d78e69072af866aea32cc1b7479d95ec269fa2d523e52b891d0a6ef07043016fc60d524f0ff9448fd384de2929b1b67f0d8d1bf72f3027a1e894129f97a66c643ca18a21825a0d46b85805fd4803952ffd7f8b5ce762942e4cba9e8a1a71b544228971b430da05305012505eb55d52fc256b4c29032624361f0096a0afb4437b916ea6a8793f062201c8d00f4239ec8e86758a166c3c79691453b26f0ef96be65ea487d0a98f81f274a18cc34e2e1e751fc46850d101c0375e7744fab492407de942b901e6d9d2be01eb3387e8882299566fb6f49f18ba363a73f55d2b6ec351e4b1ee4a9999bebf32aaa36636dc4346c16aba04e9be0ac58629a1997a68e250d010088436116237002895e0d4d7e1580c85d175dcfb62895080f360bbc7e2d8b30a7ceb63d7f2efa08247e642a1883c665c28ac5baf6595014a462756c6a9eb8efdb72d814f392c52e1e9da306d15d8939d039224b61ac48746ccd3980913a5c2a5bcbe89cf742c7dcf7a3139422bec169aeaac0198927f3fc2983ae6d5483ff5ff0d07ca9e887bba5837ec0e37e3f645d50ce7314e9fcd4560fe48434454d52384a72df1c1186a30e7b0475492711cc1a89e8ba0653c274cad3546a580c531336961890f58f0b0ca4dc9a14ad594857b4e24e8b15b54878eca40a637d9722749a96f9705d6f3824a4b974cc2039ec77aca6e619749b203eb7f8d9841cf8f9fd659201ed7cae87214ae119a60e560a52046cab4328570132b1cf4491c50acc4f017e7099e7a86b89f8f5974737cd3479b340970b14c36042709ae79344e85795d05f529237c0baf17aa68e8bfbc1973aef751dd942dc132b807b955e3c4aa5e9e75b53c7db438bf2da922c586787a99208ab8d30ba930a76ebc714c54fda4acff6de8a5d951645b21d2853574576dd550d) (by decide +kernel)

private def box25 : ℕ × ℕ := (0x60e000005d000000245400000aa800000aa800000000000043d00000000000002454000,0x64c0000060e000003070000015500000155000000c1c000048a800000c1c00003070000)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma ok25 : Closed box25.1 box25.2 :=
  closed (t := decode 0x15214fafca055fc27f754f1126d4759f8ce54c1bec8b1991fb741ccbb8effa6815d50c90f4323189c77704095256be9f3484b6eb57d6350d04db661263297eecc9e56b73bc2db8c6dc655903bb94f7b7580a8e5f546677b5d55dfc00391ca795358f10e2219dcf8316371cd1c4ba438657f000e5896421ef6fbde6b193e13fb416137f4ba2ee17623e651b5f3a0516ee0761280d9a701cc95398fd6ef6b88a9570297d77e0adb70fcd2a219a3a072ec8e1cfe68c63540d7f1d400b897f7cf830c967e16dcd04aef695c7a72fa5fc3a613f22d6d747c8cc0d7362d720b5287a08cf279d0205ebb38482d77d94d57d4565250741dc8375a6f051ea24d81436c54ca0f5406c33502ed2e606725773f325f8a1ff8cdcd1efe88bd3e54f074ddd3cb624d5247c3e3a0587e74ec801d701caf5b25dd0f2720e025cfdedd208e993863d1550833d354b813480721e15832d404762d49412205fa886c157e8654b29c8f54af67792bb702413112b292916f06cfae48ec1d7aed3444bb5e7cc34bbc1e4a62a0f8538d8853d953e7f74908b243e097595580b216440cabb2c39ad4f2e8b7e3bc24fa359abebef7fec845827309717d0f77ec75c290402c5a31605677676d89a7d2a0048680f3c52271ba8859568e26c5ef2195b2685a51d11ab3b011ffcbbcee9579c11bda534dbf944225aa3945ae55deec21d1431ccdc8bb2891d80aed8dd36099b5722818180616bccc92df2a9f7d5d7a97f74d131e61530a045660c0357e513fe3892a746ae8f5581c2f622b6fd9b83727457c6ed824d1cf59482d4842593db00d249f119db4e9d0864602f42262664f7df07df81ad56d1d158eea4c6f34fd09784403369a56b4c6feae270283ec151b460a971d85e2dc93ed03a63cdb8d02bd8c0287b5da918d2495967555b0e3d9f506d855a8ee9ef07ae9d1126402b0ecaee54af5025d7636d2164663d836a31ad0bd42f7efa7c02097608bd0ff33c2b7467a7db31a3d0fdaa654db7ef4f1aa2d0cf41d5942afc63c38a1b24187f3d0920646f361d0e83428cbb239ee674ec66228648a1a6f21bc0a1844141a665f88633b9036e111d2f3f38959e56679d27cf85348bf152b9e16ede6b180ac52b73228e3716bd5ae5db805b6a43d5a6aa369ed79188376864e9673cdde2009c344318b4fe12137d6a98e4c1e6e653b754b6373d94d4865c79f9fe6230015f1d4a85aa552cded582dcffe3d5d60aa256f55d91039c8e6b465682aca65f2f6b622a7ebf1d3b8a0c1a51423ebf7188afc3e592cdb0584ecc627dbbe5e8aed11a0799152bd08b175f3eca46e4d9e8947b5a41c92d9a7cbc4ca8b0635940b612b0e8224a65bf37dab57322956e8c91f44028828a73413483e423725f2aab0b1c75991c80a9c14c7657cfdf323d81ed16c1aa38f460ff6809ae1c80dcf1484280387037bbdddcf52b5b24492dc0b206de57676490f240bc069a602dd9e3e363c42d72e4af24e9d4e58ee1fcbe48943e7e7604b6c47798587ed2e8fb866bf1b4227f35c5bd93c9242de28523c0569e50913c3e61e0809f7a8613e30ee6cb3a4d9d769464aae8d8ef90743d8ac4d4bee547faf6ceb4874514e14c98dc762bee50b158c64e60d54f683cb4dd69c7af304dffe12e727e784fa3e5af313799fce5e9653452b0d17b74c9964584bf93ab42d16e7500328d0806c8ddd96ee864c2cd717162039fcd9546198896ebc3e96dca061b9bbd0b9c358f052812d904daa05fd464dd39c8b27aea0f8c6bd66a56abaf2f84a9fd4d128ccc4f15fa1f557905f6c704f37caada45cadd5caf68788b3d8f90abcee2650dd43373272369d8b33ed237d0a8f546e5002ddbcb79ac921309629ba5bd269dbe7e37c4a9547444e6dc4cb54e7095d2d496688e810207a94134b142355fdaef0ce99b40805748912b8916d70b99273e4b9d5c74750f276d7f12e0a1f2856d3aae8282c7b1c50a7a45696faed3b9a2d7a351ab4e4c32b35f2919efd708b863852a1ed34ad06b9d025d711f2baef79b637e8b03b9d82c3c632cd6cb1dcf86912c0e853183e676f150b9b16f3b9a0f2f8bd4ee0d68e0197a0bc81998f3527f66e6b8c744716da4d0c2dacbb498e58a1f446fcc3d6e7a47390fdbfaf74363b45fe20ec882cba0d4e8f671a8b79ac8cc25298cedcde321d1945b1f6a681da03b2ee679c67dad66f9c5589cb656cb9e5fba58ef7d83d41a9fcd962806ab7230c9865069f2945cf7f8b3f024d3e8007692056b0aa84646ae20618da3cf664692fba77b7086521fcbbd4f0cc46de2c2908bb858ab8c55b267069eae0adc04e25389618932e211773f95bb14e9b5fef3985ad9fa6b09241dff38e6e4bf594c9476498b4af043cc0dfd4b5d3536776dc7bb20b462f7ad8ae00199b27192ad2196574f4e6ec709964d4ad4a4b27531a2e041959b4e6d2477736d1337861eb6fa222b1fefcee7b6011b97777fa65d51ff64371af14908a2d240a16b168f2e9fd1c46ea3a90d8411a23ae451f0189dd1fe91b7de348c63391ef3fb1343ac01a9c486526590f81f9621b9645f8ecb3c3bd7e276d031874ea49805c956b2f5a937195f58ff861e1cd82189f6595c3530538c1da8a9738c2b4bbfd5dc3f156f8f1bc95c6aec37814387c8abd003914b370925c5e0568c06aaee18d42e5c81e95797715f3ac58386593c255ff9aef770bc66bc1c80b0b1f94adb4fa7b4712f581fb525b270105b494ada576a6a67b5f201af00d9436ea48318f6bcd13527663a2ecc1d81c1339a6f4ffac5cf9ead5704f0a1bd2648e1edf1e6bfd4f149f6f698c890703f1fb52b7f7ad60a79538ece6b9413e93e6fe7785b7f867993405339ebabd4b004439b290ebd9d135e837e0baa95eb6fae4b1212a76bfdceb011345a69cf56f6a47cfc24d6858ae7172681e2ab25ec9f9cb17a987cb62b273923bc06482da1cbd8d23016845750644080f7b692b0d0a61c46d1bfa86e52807aa9c429b6c557ae1afe4456e2a6353f56d2611b416f6d8661cfd0ff7f826849dc74ad343f88557823342d3ea6c0ffd0882f2dd576053f4d04db1e9728eb0b418e0d6aea2a3fc9d078aec1d4e4afe03d688ad2798cea01cf59e7d7bc75e753b8140c891c02ce1b5f18dcd8ecb055436291e03622d7a74670d02c8fe8aceaf48c272cf423a114b088a5d7cfc02668658df73aecf67179e1b773c9713a05705d8e2db4b99154c964b72e716fbcfe190d1941e1e374a6c0fe4574ac7eb70f15fe62a4e96e38aaf95564d36e33eea79767fbc09f0ea4b12ea12f0a9005c4c558d4f4208ccd14e366a43334231576378e6e60b5149f48e2ee3de46616899e73e4ba4e26d69feb62e7e051590a06016cb911818d310b98534a31c054552a450e1c6c13f1bc312bb2ae09da5790d86be2813103cae07bfe902efc388306da7e7e6f6f7dea5cc76e2783740e6928dba61de20c3497e41b84f843eb6d124c9f5f647e6b957e07afa05100ff6668f546abd22d6775552f05c9fcad5877c9764421000ef0d5d58be4f627dd2c678b7cabf0ad307dbb62185a4ddedff14e2505b991138512aee7fab16fdac4edf08c04e72d198d5fd71aebabf11933197c137643d10cce57fa7f9d30985c29038b85a40e77de04608914b5d572df5fdb884610594e1e301e162aa02811baaf5a27db7927e2eb7564f0a38034e3d4db28fe4307b09aca633f49b87c6d6b46982bdae733052d03d8071c3b65fa7ca086829b2453853d0db99bf3cf784019f4dd9ca88c0e5481eb1f53eff7853f5c13c0dcee7c3ffd40858b229c064740b8f12d30b6a86281fac41765b32c8d39e1614c1837fffaa3b64e517c97debeddce5d6ff358cccb3b5ce5c6e022dc23cb0d812176126ed6ee3401075a3df0580ceeaf27e882c03dd72cc38ab834b93e05d70c8d4c4e083ced9803410090db80117b538eb1cf179a502cf183ffc7b259ab87bc7561ae234e6cebeb188e4a86045ffd1b4a19feedf67cfc5a398e5d3456d251fbec6b3ec3e6142e384728385659f02d34eea42b5e508086908b2ab364fe8a835c48fa9d4d4b6c9d1d88c59fa0c036b2edb0c503822c246c129d88633917d5877b693e61851bf048d4cc25f3d68d6de3e5284c681fe7d99f0d2d8a7324c9d71edf86d64f5aaccb22391c6aecff96bbf79ca6fdc193870a1ea8a8a80bdf24640b149eb83395e1e2b80f468978fbade3cba100973bd10e42f468ec4246efcbbf99033333b071bad74d7bafae85d60d3082ae304fed49e5d9549036557056ec909179f0a5a8bca34720a342492464520b6869fbceda4f97d6b0cbe99acd61989221fbadec0559b7f91d9da08039bc940d3cf11c0160a6831adaa4a70dd1755ec9d6282c8d5b062c7d8a2e58a451d68a166a4f19071958e72bd2429fcd54df12e902ac50d039f576785191e4ac28558a366160a0f7153ad4054879f59528d904d1a8a67ff8351afce85c8afe96087e24f19495688d6dabd3e702aed0bbf9ccba980d9ae78a67bb4aedd80cf58ba1) (by decide +kernel)

private def box26 : ℕ × ℕ := (0x60e000005d0000001838000000000000000000000c1c000043d00000000000001d10000,0x64c0000060e0000024540000155000000aa800001838000048a800000c1c00003070000)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma ok26 : Closed box26.1 box26.2 :=
  closed (t := decode 0x22d3965424d1086bb2b4b3515107615b7f8f32a3db4adf2718cbe4a60f7160acfd4f021475a4f3c2df2f8137dd7f702eefed0b62e9da5865855ce91e3edb46ca7d83c25461083371e1e4227f9835a91b8e8bc26f6e35b8fcbd9010bb5778174c1cbb29473dfea85d28f495ac8a6473e9b76aa5170083f209bc52e20b33f12ffbaad501199b663fbc67e8c63225ce05fee8acfce15f6efbe7b276638aefd6f9318ced938b8f36b1a5210e4525a50ef908e06c176e23ffdeffda2ff031107785fff0ea4f50ae8233a1c92ae8bb8b3438cc557db7) (by decide +kernel)

private def box27 : ℕ × ℕ := (0x60e000005d00000018380000000000000aa800000c1c000043d00000000000001d10000,0x64c0000060e00000245400000aa80000155000001838000048a800000c1c00003070000)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma ok27 : Closed box27.1 box27.2 :=
  closed (t := decode 0x31cbfc06c27143883ff68e82e6d91dad9bb400ba9259396141c687dcdca4aefced321ee256e3a73713a45db23f71fa7d722cb48df5bb19777222d8da370462076722284f8ad8e5e029a3084e7b86b3ea7c635b0257fcfc7bf61c8fff8088b6d92ab02c3635ad99d5c4d8686163dea79c40b74239aba3f79e9d0d555626e980cb3d78c172af4723f9a9a9db3b857c0d792878a32265357740aca82a531063e2bc7455e6cc6722a219823268db8b165ac2453524c17e80650015bf31f9e2faad698927a109672269c0d73d1f90724267f48dcadace406b13f756ddb170bec15bed0ba0bf8521d148798bf4843462ea0dafececdb2e3ebcdc80954de16e0bb10f9ef480dfbcefe820c3716a0a195d39a8d80b49d48af76a568b115de5d83c3febe1d11ca3a055321f903e623132f62e15f0607fe77bc0d78317e3067c5393910015943ec7b7bed6c480935f665cc594cbc5e3dd468442f2416a4c7a3d0aaa44db93e5d8ef2c634ea9faa1d855a31649cdd7b9f1522054e101f3ce9638c49cf5346f9b29a98abc43727e7473ffe90d812837bd89e23ea81efc81f261414cf9037a3d5be0d8fbb876175c5c6bc7e1d41ea7d83dd714c65f6cf9d848621f3152de5b810e55983f4549f6da19f2401c0925d8b3324fdf38741a369da1c405fdcf8a1aa16cc857b4bf61af5babf53912df0282fd2cfcac69e8735b2df1e442ef803e0adee388a355d324f361b1a09622985a4f2aa0a1a3b624d0d1424b787b804c531b9e0fd5f7d49bd7b5e1253b0d869e77d587f20e8737283b3cc3e4c14bcef8f365ab6166242db784d9b1edddbc08f8fe9db61b26582d063b0cbcb0adfb1e002a9853ab19ea945f408be0d435129b84a740c138b107a80c1463146da6fea4c1eb22c809b748a70e7d49e21b4e5dea6ff8f9b18d31fbb58ac23a4733b9375e76eb94ede7356e46da462e890e307eb55a96594da73f5c33c53fb6a5ef9e71c9eb997e0ca3e5649fbc0ba809c9bcf3989671568e5904675e6fd7ba5feca33ffc2f3bcb9fc490d6901496a7bfc349ba4fd35f8038ff6bd226a53ffdcf877417ae79414fef631f80e7789f8aeba46b646f60eb6bf3cc1f9b941454246895c1e8b99fd335670acccd555b6daea1f850923c836b646911bfbb76f285c886cb476e5b53de965994bc83c8308b1c1ab2586c916208b422def51a2f2fbde20ac36e12e7a901e171603a52c4def9a20072ade3a9ecf7701491dc68ab770e73f5e21906a4236cb45bbe01dd345c4576a5570d21df6a0da6d52e10eccd18467d4ea2ea491ffc4cb23155d5bd61752cbb198aa9fca689e27497ad69eb8daffe7f3025f7fc83c64a8ccd3ad1c2459757e0a301286c676f03be62c89f4040a504b30d3db94c5c8bb7e46f65366305eb660698eb257fe79bb192ac19c043a43ba06495edc270e529022914c52e805a520378d760493f132e448af55e57321d73d9f0b7505b351a197ffec7692c5bb6ef139ddb9dd4a6aab6eff6a21f9a0fb32187e370ce64d961f0a971f7cdeda8f8f051dda190bf74d39b0452a0428ef45354c5b7454f760c74134c6a6b507cfd55cfc2d742f0f4fc101888ec4289ab35a5f9ae6e15784afe8e10fbd01b4ea34b83a8e0bfd4e17303a57551f642635545fe0eeadc6778cc138a8813ae429df788aef58079054f242e6986637e71b35d8ec8c6e252bea7b28428ed5ce08f19b393dec1ed231608035b571d1ad0226410d824006c5618639ba697b2469d0dc0cd1fecc6bdb186bd25f6bfd5c5a4b320e300340960ea683320b880be44aca3180805c8793d42410e749f958c1fc5a53e12681b30047fb7aa213a2c215c3b2fdd063b15fbc8a90cc7ce7807c5816baf7c180344c7dd6bc190ded505c86a63f5669a077873a002fa7f6a7685e50b2494d7276f678b0d1d4e4fac89aeb0fdc4ce78b2a446663f55d2068925da1f5f5d332fcc7c9c169ad4423331dbe64681e2dae8c3afc4e078bcc3c4ca2b98a1cd64a0ec3cf69e0807307f4ffd32efabd7f46e87a2ad3415b1ddefd2085886976ae54b36bf49a05cd989bc4aa0dad728d5edab42) (by decide +kernel)

private def box28 : ℕ × ℕ := (0x60e000005d000000183800000aa800000aa800000c1c000043d00000000000001d10000,0x64c0000060e000002454000015500000155000001838000048a800000c1c00003070000)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma ok28 : Closed box28.1 box28.2 :=
  closed (t := decode 0x2eb055db3cb07865c47a22835d698367676c8d22ec037fa098385c65aa23429db1626296a88cf935306f7ecf277388342cfcc0ced7fd3f86d12cb3d55a2bfad7f75106c9cae307b3902fd993bcb265e9f9914c691c797cd73e28f8f588a7fcea77463e6f80164fd1a6485d0ac99fce79ac04f296a001f0b81e2042f63314734a010b158e54d4b76238db261f07b0d5a9a6974c91cc0c7bdc7e30894602e07ec0b011473dd4e368baaf18cdab7176b8df8e8dc91ff6862af5a2fbcb4551a184260cb4ec671e10c946016b23384a48aaae2ef31e5adb9850279cadd7074939fd7fcca6fa30d3533c3bbb6f26273f54016df6dc317bb994c3b708dcf7856f5c6838d111bbdd3de9230672c59e65ad6b2037fc93406abf4eed488fb7fbdf4bf331415a64fd28414909a2d9ffafb2befb7ffeb23c8169b3074529bb0bbe053499f0c6f60ea3a8829e51ad3a02da419bc2eb22a0fa008cc80172bce98930d943e821bcd11583072c3757f4bffae17fdbe3fdb3d7507be0cbbfb1488af75297b221f8431ccb3e5b7f4aac3e3491f2a5553c67364a98817e05e8a42dd04fc55e0719691c5bc2e2e3d5d13b56f5532bb1b66554cf98b0759735be5ecc0f795176abdd32cb1d8e5cb5488c3a96cd4e49c49ad56b052b9ef7e07dbf710d39d22a1037b48a542dcd09620232aee38549e93dfc0d09860ee05850cdf55bd99e9d5d4bff299363027bd1d850ebf8760fdd18e9b00d1ca01a45596a25e65965e13ae4dcfbcf29aebb83f479bdd45b3e14454bd6aef8b925fbfe21e3123b609f40f9590add56001d2d99bb004533f71d6130ba8ec315c966fb2389590819b96a5aeb0198b5e1f1859d0cb08183ea528fdf3905fb94901541d6e056832392bd13915eeb4586bc0f182847e19daf7a4ac5f0a0bc1a9a0dd04e5fe30e2c01414410a157a3a9b3e7b85d34955abb4c7b538df711df4c2d91d060ace542f973b0640ddbe91bd220e195cead9e5fc161cce4868b3b97309c05b7e30b778438adfd0ded4ae6f03d6b41b8813656d6532301eeed11ae94ce804b72942f941c72f339caf9dbf7f7f734c68f23ee22803571b549bc631a1700c9bf6973c02a18b3fdb4242e47b2b2ee48c8596ccef7e9a67554e5eb4127f0f29354ca988070d3710316f95c2f0bf3b88554dd6e61e3bedb66c90615a2d0e830a18515793c2092356a74823fdc06047f3cd4e95919b654864784963c3a10ac4f9c929f766aa4f31a4c34ce857180e84fa540fad3c576403fcaf911c2de2c5f5cc6cbed74acd58e846b351eb3acb6a816782486a67d8777c9005e94a473f91bb5d390f2f82d0a41fe21669fe59441fabf9cd2a068d501b76295f2e4c0d1841a65c8640f52bd6510eafda4b28f372f330fb4238ecf197ddec8edb8937df3cab5d9c49117bbd9ca527c59deeb150c1ab159abe51f36dce73b351e58792096fca6b3ace2f1fbb677969bc0c2878e2465651e41e13efef497b9538951d958d6c1ac87819757c0af4f044a73e4b89e8e769c099609ea8deb990c7f668430fa2559eea42000960ee370d711f38dfaf52c03c6cc534ff01f58f88f57bf2b86501289cc8b52123a46f7cbcef616b3a234b53a5a2d30a100fb4143c5c166de7c632820acb54a7500d9638626cba1e0e1e8aff970ad86d0da81d1c1d6ed14f91c4cc810382fe1a1935bf780737d7f89214213ef1db19eb25c664ef710a3cdd7e28585cc5986747732a56a4eac528075f0c781fe6fcac0f93e4b507c46dcdbbb3df7b7cc7f299d6a0d999ae941d3e385af77a5750103a5327f6212c471e02764d6b5c4c021d3ce253bbc12e976125672d5e6c3ae5dfbb88dc7b83747e98257f78f6355380d628eaec3daac936bf8ecb299dec81f1116da9a67224b0971b497652c50c0ebb5c3ca5731119b4612dab70b7ca84be4d3189ac710451055a8f3ab440c3c3cc07ce0522a59906d63cb649a48a26a05544d66e9cff1424c2896b01155381442b762757ea942d64c821ea02f5bd958c0077337ff396a8ddad1874b3a52009e3df7ee5283c1294b61f6bd3053312bbfcf47f9a6a4e03d406b1275232f3a89cf2d3429236ee74254728f104c34168bd883c6fc78ad95f6a835065aa3ad1d59832c789fa32b9f2332ac10da3729d2528de3661121f053fcebb879ddb764efe015d4ab9a662ce6df2a906d2404ee6d02f677bc8085eff6ef68041b2e9f67d5b0bc4c40edad5ca9475a4a6640c438e24ced3dc16d05b2221e04fe50d7df1de1c264bb86a23218097259c2bc04b86a8fed69ff2b905f95fc8757769fd192d52de2a4ac87754ec66acdd0b0f680c52a0a414c07acbbb849bf6a74979db68a76b83bd501882d3f3263e0fae8941269d6ff83452916d97aac994663278c80fffe6eb66d32a5f5839945861641b0dd355652ae1d41b6ba0e9a13ea742c509565636963de801538be6a4af7ef89e413d07ad6b8ab7241fb76a74ef0345295df4c2a36022d1364bdf737d08f6a30bbcacd4fa8dfc1e18cf0c4b7b8dadbdb1fdde2c6d22a17b45026b3fbaf8a6d4c42876c05fce6cd0190b20b3989c4633d85e546999316c98ac5282c68ec8ffadeae59fd5dc178015fecd688cf964ccbffd136959ce24539b7abe30336df94bafec8e9960051d40019c590c147af0f084ab95b6e15b98407ed64c08dccb1a225464dd0e6650ae54aee4dd74eba5fc354d5ed674b349e9586c97daf292cf56eae7faec82910c693451d8a54f2b7c11e83bc83600eab32f0124f394e0442980ae8d8285abf309e99314ff67a7a6e942b28ff9e9d6fde452ccc703d04419eed2102449b2ec5ac0627fdbc33881a4ea813a7ad20a873848d2053da464cd3dfe39059d8bafd1b72142eb613e2dddb4d0da940dd330b6c7df8be9c62dd6f2f02d12b14dcce4c116d6807775af7b81a1d0f192a934ada0215e587b0fa7f369e002ea5f654b922c878bd77adc58e84241d87a163d34f99fe8d688c3e6ae399653a7a38b70a486a1a986d6aebf6357e78b861e26fcda7f19d561f714642b9c9c6382a634482c760c418937ab905b4e70268f42e11e5e5cfeceb403d02c173ba6d6573159ac4cf42ec89cf7e9960790b0dfe4161a4c5970b811cd3997ed67e5bbb7d4f11a279198b1d3a66473e490d82e64ee00a5eba5951c21c4603908b25970cc099f233f024463bc7f125ce216138ef781c58b10e0c98d66ebe0b60b31198ea54509fe8edfb16387c5a214e52e6ce7e28987098e37775253fdc4e310ab22849fc0c9f3675190b284ec0bdd1cc3e6faccf5194ed78caf661c4477b8bae2403d4e815371dfc949e9d956354f3c61f366bdd58b3ab3a0e6ceac8cc5225584aa90efb9bee8ce53b6592c5a9f82486b1a5ce278c77843339ca659ba72ec3b6697a59a57498e5ff8a7024f2e9914268865a26a61ec2ba1bddacb458775e9649b23297079a6931256bca67e7808493eee7eabeb5a1d51867d17b8001d36dbd44e2e8bc6a37c670c2a0ee078696534352ea5f0f184454d0f2728e91c6dc4622649ec56dde0053b508383776e0419f4b9375c8001d0881776970a9d9ee6df3c4fec72142b2fbf68a968ed6b5199cb668ff5d7b3d6c6156ac4017dd62ffc739a8cad9319eb5e0ef002eb417240b4d2ea686c823406312fee923b7ff8acf60d540062e0ff4c8ed28e783d558b36bf8ddb6e219fd78da8dc2cfad57c8774ece682e5a60a1100fffe9af5c3282fc5635cdae8c4a63afb0b22895ded139ef1e59a1cd0ace35965dff78fface4242a0ef56a113161037d1acf47c8bf14e170bfcea06186fad6ca9979d48a6d858f65c01561d342b9bc4d33bc9d9a31b0412825a7f7d9d1d241cfe1d4ef1e97427cb8f51019bb47d558c322fde6746c8f34b6151637e0703c80f53ea7873058d3ac6ff875a7ecc3c061877a36798e437067d4619612b41d22ba5986569cc48cf63a44eb524c1f0f4f3f6d07185330af3b5217dd49737055991a297f9a4a649c34217277b951cb86ace6b181b1686f3fc86de923ec8d37d1338b6f79996723c26df42c3544882834d1daee81d2b7870172598848f3a496d47b1fbc722870cedf1145660c52994a6da01b63997c3fd723a8d8f977738cae9b6ae659fc9ab9d4ea828ebb20bf8444d2641d958a30023a69da905e7b0deb928be8333687897eed7c06f3a0ab10b439c9c2bb583bcbb1c0053970e29604e1ee699c2016e4e625fda580278a1d5a69f9b35e7211588dab6ad3566db1547d6d116543cd24df739c8120d007b6876ae6ef56d163c44d9b6424833ae04bb099f9c9b158480e174ccb314f47a7eaae23f021f0864f3ae4c807567c000b13fa635b9aaccb6ab0438887bce4fe89452ecc13182e248e9d912a0947ffbae0101d3f593801beb7e6909eb4d8ce95b243d0c0ea609f1d2865a4bf3296f965c9fe9a395b3e752945395f677e1a009fb3fc1133dc16c045e9df849ebb0351cf3d754d3148a5ab127b2c404c9968508bdc16a74f2981a9f759988981bdbdf) (by decide +kernel)

private def box29 : ℕ × ℕ := (0x60e000005d0000002454000000000000000000000c1c000043d00000000000001d10000,0x64c0000060e000003070000015500000155000001838000048a800000c1c00003070000)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma ok29 : Closed box29.1 box29.2 :=
  closed (t := decode 0x5e070b31a1949647df0631ae143ab400cf7d0fb0630007b541c7e9f9577d57b5b17afeae15922cf0133582b68612c5593d929f4764d659b3819865af736a5ee9126d10793f84d3bdf242a36b1208dc67d46c9cc515def5fc0d43177ed3625845b9fc08f80cdfab722e4068e5ed16bb9b3665aa1ad2dc4078e96b4e069c56bbf1414b17ba194fb4f73c6c2fd9a6aa32e3677c49b249c0a4f50278f0a510bcfc1743c20cf3ebfb1f4f65985e59b4ac97d00f71b00cb748490ccba3348ea464b7bb72bc4c312bfd9e22c031ccbf349218bff732714c5f0b1d673aa51d489163eadd27caad2c7809baf94a3e6555ff8f0118509516193acc06e6e0127400747e61442f2aa8eb6ada1199d12dc6561182285c53c6f3718a1175661ffe10c0c2dd372c6a5604996b6c3a8ba5aaddc0f8703c81404eaa6c1321850474d0ad76d8482b80eba87a2cc5a6771e9d3642e21fdecb6d85e177e22681ba70d62b831bb9f9166f52c6f5246e7e4266f559bcc0aef5a5dc2921e496221ae304467073f0acd23795a5b03acce71dfa05afa657b8521cbe636bc71404d8321d705220225039f04fd3bb9d6c3a75034a679c799c7b842452c53c9914adcd46a089c6d08c5b1d3cff7ed3b658ac0990e5b02fc9478e7de9de13a660475c9caea1573d9df567fc7adfca690593db32fc203fa03270a33a8fd033a95bb16a2737aa91e70ead2fd6abc0a0388dd0447688a1e072abd0031bed38a4c0bae96843e6efd1473c068ffda47b8b58971923663d32a2ddba9e85599965b1bde5a216ca1ca10ba518a2f7d7b1a064bcc1beea8cb9b0212abdc12560af8863d59445ede6ebafd883a0e4dffc57e2ca0aab1c3f9d21bcecfea7ab3624332af20a27158d5d55169bc15ee74764bfdb0fb9b9e19b8c90dc6983a1d8567d38ef8634dcb034be35298a7cb6c999812c2f0f7501bce2ff3d2fd43dd26f68f5b4bba89e2cd2e7bdcb87cab1dc0bf9b35ad3bd4184eaf825d6d04a0c9fc813ad0927b4332d0efeac54d8b00c511db4c63f9791f952c7b4299251ddbd1adc94303befd96c93bb3cec1382fe03424877b7b6755cf361b7d4cf187d9c4525fa94f6bae732b89bfea5f28238f39d4c7f8403fdfc955d1be7f16e3528c8d992856308ac68c1f4940fee6840a006a4b72a78f7def193768e185f32fa1ca9a42875bf5261830552f38e1f7f0df9f71cdf22e6219ed6ad426ddd3263b75964eaf1b476c7be9f86250d09923590df1157111da93d9a165370dc0164978c46fe38737b4a6bd4fbc521fbde017ea5e6623562b86e07dc3a67ca756fd4d77df8f69a39a11105a800700cb8d9115d7f833d73f77e1596fbf3350017d1bfae88b6588b926002f64e0658fd9672aacd28da9031712996a9359ca3fd345af22f6194b6d6090711261d269780f5e6bbe8f6f561fee7ead804416ba3d0370b5148c69632ea6d392aa45112e771625ecd7c06993bef18861175520511d6518308ae2bb5220228fb8afaa3e76501c57c2167b3a211ae0ce37f9b13fdbac50b705e3f045a9f05463f109c34acaac673cfb870048cd604a0d825a59ac58b31f212185b6eec823b1baa8a58c2720687663b63ebf442a9f601614bd2333852d36c6fd8eb3ecd42d580ffaf09f79bbe66722aa1599803c1fa5a22f2fd90563e29f368f75ab7517d598d309d0ec5a4983aed1b8a81a6a63e93d3e3ef14843c08de113a7d9d5875fc9b9a079fe312f2aa160976b38fc2e9c8c3d2e6466e35325489c0191f4698927ff6fd72334a7f15ed8fc0f6d8df7f51beffb1ff39e3ab55b2ace6ca8c209760009d2bbd963c93ffbea289aff1f9676477fd2cd87bccf25ba8f84097f66b7b5d5db668d9a21fc3fe7967a44085304e6191254df16a731ba679fed3c880a1693252a59c8fab1dc63b6cd2aef16ec34cc4641624a318e338b2a28bd9ee88c08a73b08f1374542fb7d2d075f66f6639555e8fbd0bf5a4bba8e48b42c6f2b12391cd64714c371cb9762ec0b70c15615111fd7d7b7509215e3cb7d5481815c26fab1631afb9d1cad12927ba56d665dcf495f97c75177f8c72cf4c77fab5ccd82eb409caf0b8ad7de4838d8669ee4951174e6a437ae6eaa8f7b788bc2ccc7c2ac206f14a425a35aa9eb563cf87691f0a21110979c7b874a76874dbe2c9efc350cefa2e11b3dd3a9cd5afe2cf76cb9c52f0d152dfa58cbd21b1121236cf3046f45e55cccc1690d743e7a56cd4cb8a3a4a2923e43bad388950792fc06232a768cfcbdd8428e8d997d0e46340e934c698571da806662ce917451775eaf33391b90c8f6df75a1515428c1bb308a8df3a830d13e1af0d718a4a5b74abc33e67772f5848d3b1642e5523a7184a65a56d1a1b04d3ed2d9ea64b673e17f7a81e8ded2191f545c79fa9b3196d5c631f99285f4be27aaf3d23e64771112e28b53e1c74ca6a9a4562059a04f0faee86acc0f5d36e66cbf827a4b61eea9b51437485919bb6e15e6fce3facc2154e6c1436bf15f1d4b6bfbbc423df2213ca5a07809bdb40fcfd744735664c56a940acfd1ed8e052f2ad49cf38fbff3b8fe62e26083c96cc342c0c7572d1f605607de0186d46129a815f63c46a5a9bdf971f031f5c488375158c7f1af375eb2c4f9132c36e38f5fa724c83c3c137166c272eb0f6f0e1ebadb970777a914d4f8ce9da2cb9ba7be825bff542ffdbcc303d3979c456a3911358fc668be0f518c100f9860313c5604990d9e7dbc4673c135d411ae671db6764be955daf810e7136da531f49d45791ee5edba1d14b8052f80d761d638630bcfbb6c4b789ad5e996a95d59637457c491871f7f5b7d112c8976ad02a18a59ec87a05941c51f1f6e991cee85bd8267cb6716a4efe758bcf9aa3407af9dba12bd5ea5a7bc3f37494169240cc4389b84192d07bed37a281f6b33a3c921230a3c8af173c1ffd94e7a2c5051e33e7ed1008729fb66702114920a12f4044105a897c4a4a6fd9cc4b6ebff0a2bc5ce892a097ea5334187344c0a926dc9ef652bf280d28d2de343e9d55dc235d2b10e83ef70c660bc6e65cbd114051b425407d6434f47a077fdee98c6aac19a7c5a9b556d6a3c3218578fc9b425ec699d371dc6d1357bbd8945790908e5b69c9666f7af7b31c893c76e1ea506c2ae03cc6eb793ba4c8c3b2368d2616bf4cbfb485801b37214f01c2f71f9af8a25b5f6f727f9561bb4ca6da9929fde5cc55fcc63b1a3ea8405b1a9066fcd0b958d14189c10a268473017a3e9a0b36c256e2c2c0e56446784c6d54b44d1e9f33fb710af48c2e5190048a06c7dafb335e29d4080e4600cfeb097ecfe01ff0d6f53bc5cc92fe173510a2dc6ecdf3da5805e2485081d47220e3dacebaa5ffd665cadbee85e8d2900533a99d344f58fbd34ba5703410fe91219cc1a4669a6dfa2b72f9ef2ebc1fdcd1a851c97f3cac2fac209e08c14b5ac73a1f31711b5640e5b06cc15c3e49e66e242d0220405e781ca1d2532ec3743ab0b7e8c9731f8f55823a637293bacac1d3aee1c618982d61498e4da5124625d5e0fd8c4d771d46022134475e93a41ce0c450de48c908b72b128dbb03a12baec53ebaf46dfda12c3162a130d6ffac169b57ff29e421cf9920e0780e5bed60659fa1e7216141fb1b7c48c211b1256ac6e147a14c47b77ed0df738a2b2f9ed7d6d1f15d520c54054ce59275df2c103193673082437f38e86c63b1938022254d65d982ffea718f25898a4cb2591a4067d43befed25988c89ba9b9e0367559816ee281a5d44b3633950bf054c5d41000f288a968eca640b039f035336b82eb09cf83c49869a509584797aa662d710a1c9c95f1a09b31b84c559351f132c8516a54a8540e3b691badd62f9fc2bdcafbb05e2dac12e81d2ca2a418320b7bc7a57b538bce32a03eb67ec973579bc717c56eedaa76aa9ce0f85af9f9de59196197dcbe64133d345397710fcfa7dbc031d5efb294521527cb84094a4f592772a8ee98c0045cf026c510075ae269c617b5a1f65bd6bca06aaf3722d6cc635e66befca201667fae3fa790d8085b0b0eb335f534cd9f4f8087d04d34b909f48791165022fa6d4b40c031d5b7bdf046857c4af4c77dc9ef1877405ce02b2ca0791b134118de0c611d98704bfaa019030db4b80bececf353e22c58508076f850aa1c5df0303d8849c5dd5ee5d1c81170b701a5d13370d5a9c8ecce83e9fa1068bad4a2fb9373cdf5131ff8d6f3f77330e0c60b1692b209937cec34652363baf7b0838463c241f79f9829d14c23e29cff32eaf0f6e1e6f69528bd5e49f06a496f82c8bd55698f8775cd2351aa1d7abf1b4de49a6bff9) (by decide +kernel)

private def box30 : ℕ × ℕ := (0x60e000005d0000001838000000000000000000000000000043d000000c1c00001d10000,0x64c0000060e000003070000015500000155000000c1c000048a80000183800003070000)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma ok30 : Closed box30.1 box30.2 :=
  closed (t := decode 0x3164eadc66b3b493d0ba6de7eebf8132e583457fa91efb211d1c3e1bf76742c87e9b936904b1a91a29828b720d16dca9ad8fa9c262ff8d32c016c5efefa99936e1ff0a0402235c24f47a7b79361962b7a475ac5590257b3f38236a5d7094373d689c4011d0090fafb6d6b537af9877a370f21006bb5eb13666fdabc1dcd7ef38a33f918f0e4d6c1d8ac5f86eb2c3b6bb13f3a3576e0f4b01d6e7724bbd284224b80dfe8db0b68254b0386aa4f38037b8a5663d647a5cd38a8ba98e04e7ee2c6bc3c9bb5b8df3432c3ff0f6ede49dfee479680a3f3163ec7e454aacafad682ad92ca69dca78c48b4f05e76aee7658e19f84d69057d3e9cf3dc2f851cb0677b3ea0c3b5a19de3d9bc2cc3d3ea6a579306efb7cda2b422a2a3f20d4eeb33643cc5ee96edba2ec6dae38e2d32e9fc41ef09fc0f311b31debc56d26617038d11e919445e08bf3498e09fcf3e32e5e1e1461cad08094caa68f8d0db75a02e0edef3575abd14a9a413355737525107db68d6c07c86536849c1c78d6acfd492dc472e6a54c09c216fdcbd2719f1d30a79502c64425c302efb3fe0e06171762a0f8e66444500d30cff7457547201289d6e403df294b1c054f7a80879d94511aa9d06489c4d246c34b859e5a6df9d1b9c2db3d5f24678a9cfbb8d0acf1e115133e577b20f90085087ebdae1313e1cca757b701d68d50c5c866f8b1a582accba1a8cdfcb87480befe337df730de2f627ec38106d61c26116841b406111e44eb6870fddb2f5bc4c82e30d7ff4adb88b4dd208695aadb0cc05d8ea6d0000b471effb309e6fab6edea484f959e8f8820785d326c6d8c951c844e168be1c9823683d4b5280d3d382d50d9fbcd79aa69a12a6632b7c1768eed89c32a5d45ac0c315f18f83d1ab914b7822f6a386b0548f1ecdb78ae1a83dba78b4c7c1e978b6dd263801bbbcd56b502a90cc9d98468e4a215766a4ccf847805116472ea55f1185e88cb59ad07fe7a88032d752402e5317dae318c92838f833f668f1ad7c2bcd4a99c0cbbff6a11bf1cfe7158959cc90beef82658a995429af9c0faa44eca5f5a5ee318ff6e39419c7ad40b527ced1def41a2346e4d425ae2ac0bf6881b37714598e21d5e734980521d8e6b04a2233917afdaee4c475132d18fa383b6ea93e4ad018bb281b6b7d8c0afdeba786949e568b46ba8b06751610684fb8aa0220192f7753048fee9052177fe239d5d356ccbc7783e9c74e9c1ed2b3fc4ffa032c727eaf552960fb25b8f87779096a62dc229a72af34f157b496d841201ebf215cdf0da89ed809e6c0f2a694750af4f77411317084346f61ce9aa60e86011f6adcff9bbacf2743ccced03c17c50bff2b15d76e6ccbaf5ef1165a86b685ce4492a9d98be43d4123f6e417a7e6649c0d2b2325df7e18c0d498cd76cd369a414ec6c2380a139a94afd43e6edacc8c70b53f545e2456b0802f37872ef250eb718986bde1bd6460bb3197b3dc3e719b08164c70458d1fbff665624d035457762cea18e55eb369f95381de711bec4c2ec13a5c951e606af1edbd80514d476cd98d25f42f4094c4630cc3a74d73c7aa496055185785667181f89bd9a84d56bcc0eff1690ba2714210d9b4aa9ab56933b3552c4bca56677e23a714c4875427b3afd2ad0127873085577f8644b7504495213c61489818e6ef57b1fc09b777f707dc877ea0f17fd79e4bb14a3f610c7575224fcc0af90f86893c91d4a45ab655e1132eb0115684e41ac80117b4dd612fbf07ce57f37a19e4d05e74dee099a5e1510226044ce06167569db04dbf0de37116868f747f8d6103b93d0f90318d7754a557fc9200fdbef7195f3292acf5dbaa2587444c678a8bbc78b209911959e51baf2a6c9e6c3f64d0a8c5f254d599505050e6b4a5f5227de498554bc91a9f3cfd03915486a87c04db5b4b349a532fe515fb0676c00e0bc10b5ae1a433527bcece28b2454105bc8771ff33876f3f547f3ebed9284a715a8f9cf1d6934b25700f6df8432d70e8f130c41ec3597256f60e06ce4eca92092280f326eee788bf9026bf1e8914011e2c720b47ab44ee89c6aef9297cca4c5bb0dbc245b7e988731b152c0ae843a281f99d7e8c0cfc4a6ec40a596c5084aa5bd8bc53d4e5786f50438b979df85c58f7d0ce7aa5059799456329e9f80f5183e134e5263537e0cb689ce7e4da67658364c290aad24369e440e5546dcea190f6edf89bf81be681c213e25d0cb85b9e2d548938158bd965fe73c7c3bd95ae4abbecc220e5ee96aba32d6350cf70263c13bf0d051a1bfe772d22c71b979a26d34b230ff1d3bf1df735786593ff74e2a1402d4f36d1c1999d6383f66270448e2cd3c445b33898eb2b1f1e5c4d699a69d68ba47372cdc07ae5cec2c1ed7f348ed992f30179f331b3d8dedc6c71558884d6a3738b98795278c903b3b981d8f276bacb3de8c1dd1609409611347c2d6eea5de5b191f91482aa33faf62f4e001fe80171dd5f8c2a1e175a7ecd63b7291f0d7f1e53795a665c2e9e1c7fa5509d2f20ae4aaa874adb1c0d4e47ef1ee347002bb6d6c641b9c09a26999fd92d52e0871094423bd90e10dba28464524bf73d25a81c0dae1514702ad5b49152e570c4c57d4cefeff77737413bf15f874ef7c650e18c355d4af1faeda9340c88679424b16903719c64a7bac164f72cf53a5a5a56f2cd24ffd227cebba11f1ec44eb91ddb301b16b8807c3579dbac7e719cc8cb67bc68d28dac1fdd3291bf980a754a01ad6824e420c350ef55bf9986b54fe1704694cfe227b8bb81869d4f0a5896d2e1528f1f5a4c0689025ee9e29e4d0c6a917c5dd88a9e703ca7acdb594392c32d27055069592d13a0561b14538191556a617fdb4403c56e6a05efc3a79485fc243110966ed8677104e3a6db1ad4df551b6d528afaef20a45714d3b88196cff6fdb70d3857546ce9907659a91f4b23a0023e410c6b3e4d20093d4160e0b03874e119779a9ffaf7a1742ffe36b2fc3d442a094db6a0eee48eb5397d5619917e265843712c43154ca762c7098af4442f34230ed8038778ae64427c53baefa841cddf29d4e6003e8c1876eb850c3874c685fbbf70b7bfdcd3e9c8ab6a0e578417c66db7144d359105fb022dfa305f3edb146b982a126992e6a0adb9be96ad6edc832842327a2516c45f8d9ee5ef5a18a3202dd6783a7c1e46b9dab5d27587cebdcc89b828da98bb5559b57f8ee0d26c12b44126684252d78fddaa981ecee2e636c9822e689de0b3485b56049ce6645a75ff8f88dc43f6396a1fec98493b854a2f4e02a17351295771a7ac4e3f330dd40bd467d04f58e2019b9e8757d2149ddd09a97a74fe35cd463fcd2f1add21036670e87a060f858c44163281e2c022c4f389819238603103e471cf9016a65187d04b97b95eb4dc9860eaed2813277d0015264a7529ad91ab6dfadb4308e4cb9ede830d11b5c417e82fc6f33a338918c0a1d3d90aad693f64b8000a4c09c9b5440eed6c8462f618f94843cf59ecdc0b58f5c98be8a37bd34937968163ad5d2ad2a7bf937e29ff3642ce6f3030e25382615c440e68da955d6dada7524bd2d367c2e823b65795dc7941e57d5225f3db3844d4b92b7bd3ac2f3c64d7931d0c499ccb6aaf711c3d1a84ede376a31e7e850e56114b65ed04c6b008956dbc8e2a7ca3a32e5c77af49ba8ee35adb6afd5eecd8c02e78e8fd1b138fa67b9950a79ac7b4b44dd13505ebec31e953548c395bbb40602f4fb37e29ea7bdc2a7bd0d78e1ad9abc1bb48e7497908a86384d210351f39b64bd7cdb42c8fd2bd18cb03e60136c724812d91d7c5ed5e68f7e30f817ec7669f53aca6b5a3fd7340ce1b908a221f9706439207fdc835e35db596b87b940e44f6338fe00191c4d16058ca2f9d1ab0613f03393b8d383be4ef0f9f10eec89e68e20e8da32e6eafc6d78e84deeccb140e7216166bd5c8175891f2b1e74ecb0cb404b9c283dffbfc6342fe3c641f7ed3b01558eed0861bb32120130b08c5d9c37fa47176c078e799ccbbe6305ae2285260450104de6ee4413497c7b8360862079) (by decide +kernel)

private def box31 : ℕ × ℕ := (0x60e000005d0000001838000000000000000000000c1c000043d000000c1c00001d10000,0x64c0000060e000003070000015500000155000001838000048a80000183800003070000)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma ok31 : Closed box31.1 box31.2 :=
  closed (t := decode 0x21ca00e59d02282c3132d25930fb515a2793593b182f6f46359aeb0e9ddf8c0521ba7b4b96f72c13ca80e11d17d7d26403a9f18418a1385a505a74a518290c1c43b0e730a3f16d1d0af2b4900ed1a1de24405997d9f6554068c146166704e26e1bf94c5b2ed741e7877058573e17e74377cf95c5825a24d838333feab2a442151d3aac6baecfe041eb354748e7b2136418d118f5646e20c129bfb1efe66b7eff0cd96c22438ad3d8ef4921383488648f7e487bdadfac8666d2cfcb44113175a3a8dceeda762e0aedc5c59652c709011829ab4a6db442df682f920d001ad1d3a7b488f687e26535027f83b3661171ee489cfcc3c9d3d44d422b17d4ebd8cb158eb4913e0254f44e6befd67caf68e7f2d65622eefe78d8c723830d17cc684dc65f42cabd7cc133dcd57d731cc7aa7f5bc72f6860c0184b9759cad78a0e67ba65c88f87c925efd103bf301b6fe68c47b57621cfa6311220b2b94775645b404a9a1e3c3c7884b7cecc4ec1be01d9387f7e1908ace46f501f241600051c29e062d932a4c6dcef4095f76ed9b0495397b9f53b876de6c2278b907d56f205331f35828022bb744a3e95fb1740a19852cbec1eca2813e9c9f01bfcb7b68e3fba6fe55dccaa4b5bdcd3294545f9c96a5b655a9cf2cc91c948c7cfed3ef50b8d4ea559b1d1b3f100f30037dd6d50b10e8a6cbae71e4a3b5d61675e696029fa92df7ced009c25d61069e648514c6d529dc8c2df00ac9cba71dc0115b13c9df97a11691c92b10d2b9679b351f5a56ab441df1de1f7b3f255e29854491fa0d13d062a54de0f949a92352004a3803c0ab07e5d91106f727049aab1f0f80b3e73b4d37ecdb232c121191e4e83f66c8628d6ba631c99f04597ff4cff752c01b4fb3038b6255fe324176c84e593ab0ac859a55d543da9515554a436b906fd40174bc073e051dd3007ba32c0430a9ae18e8751a652f913f30be7ae61858a34d8bd9aeac5ce564febb8cf8bbdf6db0c73b29b34e3c7790951438b1151c2d0be1520ef4941531ee4dfe06af9dc04b0f46fde0d28459f138b03e94c51645b399b9beb856a9662e2c475127738eb6df86fd41f0cdeb13c5f30630eadfeb78d515021968eb96294448018a594e40944154cdc6813ee5f5b29ff30f88a5de93d37a4a92115bfd7597847b479710e86ef8e4442166d078780c6fa94aa1bff240f92983cffe23c7e6edbc0e5c46755f6b37cb429164671a346245f11a0a2843bcb319f6deb9d7201e9b366a4be45473f909bea9ad292fc9c049) (by decide +kernel)

private def box32 : ℕ × ℕ := (0x60e000005d0000001838000000000000155000000000000043d00000000000001d10000,0x64c0000060e00000245400000aa800001ff800000c1c000048a800000c1c00003070000)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma ok32 : Closed box32.1 box32.2 :=
  closed (t := decode 0x58000a064871f9fa38268765f8f7a8dab73b4cf71a06fadc21de9e85b6b5115a986334ffd16463d0391b502974564432b604335c2d7b439b9453f7db37ee8b56b333f4420fc0b39b9bddec2b78242cf3f0503d914606c17025c3b7147a1f5542cd1392938b0002f174cc15e7731e6ac71978058aa0ecbb970c299eb24216ab8e017ece88e263e7536c40498b1f60014552a6265ed80a441990236ba173884fa3741452f18efd1f4f3f1bad666e50ede4e612f697f9bc16283a2539f1795048ef41615425e80828bda1cafb84c20be4e1079c498c43f6967ddfd294c8f7acc05d7acd313d9d6805aa8c0460e586f9b356dccd15c50ee82081ece034d13708c5f5b0790490db0b671981a07c8116bf3c093ca9aea2c435990aeb4b357cde198a60821b50a3ea6700669e5563acbe006824f83b9725517bd1f857067a242287b04006aac9068539fc0c901cdf8d10f81cf27196b3c6ec26640e9adac2b981ed8c2218800768438a208d9d1cfaf1db328b16442ef09798fed6a22f5908115728bc24a3144749793a56f214be4ec4400eb1ecfb167027a9f550d9f5e259a273ba2cb7080e49655587908da32fd945d3adca52f12bcf2ad71945b2dc66a832dac6c5fc996a302e6c596e5899c51b1d045f1550bd4cd88994a82285910e0dd6c2b8e695e38adb07389ff55733c7f7920f96d0882edcace133f98910d4fb430478b95c976459319e1f2376b1056a7e084cad3b201949848b32be21d6fc7bb6fb3add960753a22176f7d02d8b9fcfd293d615625ad33df0b1ce9012e0991b3b4bee28a90c8aea3f42a618e0900dc1ea9b2290f0917ab07635c923b419f8375e7bc1809155b460589f37701c81e72af8d980ef2f44b458ab6a614849c094afa8d49acba5ae0a5670309bbe5189d1909df224a47119886dab66ef8e81234c78b4c9df4842fce7182334b6e97070ff807b77cbe810dde3e5b6da75fab0e6c79a93b69df35c734eaf0197885f4ec90cc229101a45561300c6a5f0a75eba89519b709b4629cf34061929e0802ec1279f0740028620cc3c7318ed3f0ca0a855876e07f86d2da4a757728ee523ddcde1ddf08c62ed9c3cd7a5128b050c5ce12fb00d32e56a6313bcc703760507a53dffeda40da649bef2f9bc15107d133aa1528d7268eadd1f225e54b77d24fc7fba8a97f022e404a225bc5a16d9a27bf4908e326328042762e44205e794dba5845e8d5776a33849b4b6b63f9c17404735c55aa5af34e2040c0204c0afe6bad1829695b0826ce24fbf9482cbc894f4ed048964637dcc988a200af45b7ba580517bf4ca8ba428c7a2f6dd13a5b9c6cb2d21b6b5922260cee2e651f3c973fe4a34e5027550a583436391444198d5a10eb23aa6bbdb7d6faf5b1e0a79d55a36b48956651eb378ce53815b8f4db5e4865c424666b7aebdd5c56177a9a937f3c1ec0842c50db87310d2cd75246e8fc23e67b876ff89a08686d7d1bdbde344f17c9202b9a45ac1829a834b1e3cc4fefa5c9ca588438d831f33455c4fa5fdabc8b15634d8cf16ee63026632c80704777d132e30b50d22e8473ae07deb4f7e99e106b8fd654c1875eae5fcc3bb9ef4f53ffa22c57ad0f976e1833b798c9f445c86fd2fe651f8a6ab686dba88d626dbf7a890fb82f2cc2e2fd797fd6b45bd99bfb2462ab092febc659001f02a8d80f9f377f9c352f900bdc9bd94a6b404ae31ec4118e2dcd06e213b17e918caecf6e333036002cab04cfcc090529c40bb3beef7fdacf2292e9cadbc530be451ce248f57221307c3a7b94181a803933ca4c8d708f63f3c79214d08a73aa6cba06e16c3e0f94aae157818887b2080c164816f64093d9a1864fe4f5de37bc34d9bcd442e0e09386a9122d51a0ce64e22bd6648205404d1ca47b76497bb59087e823b5766d1477f2feab8a40ce5501bffb7d7d6c9366ef81d53eab0a1739f1e9b59b8a985997228a4ba1da1473aa743be259f714cdd6e73a375d6303600c1cde67c2892ee08ae5caee242e67540eba708672f56589c3223086419424b35f0ce19965600d3ae926d92c29) (by decide +kernel)

private def box33 : ℕ × ℕ := (0x60e000005d000000183800000aa80000155000000000000043d00000000000001d10000,0x64c0000060e0000024540000155000001ff800000c1c000048a80000060e000026c0000)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma ok33 : Closed box33.1 box33.2 :=
  closed (t := decode 0x3086effa08a88c576d443ea06e7668b5517ee9c91a7750a8fc54a5c485a2d25ce401ff6e7a2d8b4bfe434debcfc5fd4b9e0aeecadc51ad37ea1ec9583ef74ed18f4eda3dfa1a8465bda789be823d0da64cc87c9fc3d2f4ddf60677d45c98d4f4fd622cf309eeb9370a68124e4fb2793d54cc85d2ffd70da6c6b944ad3103efa3417c284c49d0bddab48898f6a6f4ac471f1bcb530b4ea246abc45a39d9a486ec12954e1df9b184380b4071b1834078d9b3cd95a99b5f2282d61fa3c3f713f3811b177c66d48805889a839dfdf40098a09b8010132dc62f1e78590642878c5270952139989e98038091fdbaf33cc5fac07854269e0d199197f6625105c50298ef715477f2c7d0d1e470af62e8bd1b607fb4f25f7a734632fc73f0ade7b5aa1502153f7e40919ff7e54f7b77bb2378821c3857cc97be6c1111e0f87f59a3cb741e3eea7263bce4a1a0d6a97bd2283f747665a826cc759606e05aa542608280addf00759af796a2fb426a7e0ad593a37ce0e62cd7947c1d2faccad8cb0d14be1794345d0cc74ee9e2d946f9d4973e45acb2e4829286e98f7bc56aaca2cc783dc3dd3e947be0a572a486b10d6708bc2b51b1c75c4589bbfcdf8a40d418064c1c49943622c3dbd3e3afed8568616301d4068d921a8588866e3fa6f6f12be800563fe9e5f0195bb1f43588e91835b76570a7e2e23574f0b7916111d5d918ae6c2c5601b7642a15a36caf2c483b670ea6a1c018adc2a01101336d0639eff2159ef541d592b3e54d14039554c0eccb85e71f6545a63904ed2bd3df95363f8ba845422b0062b7a6226d9d9848cf95cee2dbe9bca232fa0ff23c66f2d05ab804b5182113f3ac681d452f7cd40c3e47e20d2127c716216ef67f97141d2bc5fe1b8c16235c8a36dec5c979e59fa845da729a9c2cbc18deca9094646e65eef7886f211aaa1282187a0588e7781c30a0a8664850e2b00618661e664c7bdd3130c56b82342b59768692edd490105cf36ad1f0d95de5a7b9d000578d3703ee15c819a51888498d54efed6f791da595b84cfe7e5cf27f682d9b8d099975679f91cf4cf9f0a8ceb078d5c26fc68b0fa07d0f1fbb4f4cde8d4796f52185b817515d77dbe8295a7e8dba0712d4727d4f2d9e943aabd8c5b85dec51131429f1cd87a9504e1dd7ea11865d0f65f9f4f91f19bdab5bf28d6ce89aea4aa6db0c7f70b8a6d6033b78c84c0dd91c6b6e1eacc101f48511aac21814a4738c17cae8a227b056852852d40240c1cbec1576937788a69578d3ce2c99c33b5852a342f8122df760d25b4f1140bbce57e6c58a5a3a5daafbc1cc4d9bbda22ac7ee9ab4cf9804ff21e6135959b084f0f338b2af3f9e5cdcc34b7940e491d8986b03ad3b0e9d2011f64f6f3dc2983a103abd937aadd2203bfce2e099b2416471c28dd502209c42cd553743fe13116ba20ad1bd7ba6c7230d3f6f2fd874813892a8f568ea55bff8d97bb2f01a70c85540e38b72a7195b9fece366480c4bb0b1fc1c4481e8e87fac0eaa9663178ea83920ec86e915a68b4a0d23ea30558cbdc55ea847fc56afa90a5065db431b81d65d89c2d871c2c19445a86ec1bd8bc81f3af90e1f66ef3271dfdf0ec81f773503e22b54b1f64b7894423a8bfc9105d00b957518a63eea009beeb84a098694aa6eceef65d70037a9a518e2c16ecdd32846ea879f1378b69013b5af404137b7d901549296d9c96b4233302f24f75545625b2bd9287d289d8b2ca6116db64fe6a562702633c43d6a4009e27b6de0fcc53fdd5cd452cf11c3c029e539fc952b00d03f31f7c6026ed40d517d0dc1ef35a85743959e52fba6c53100868a7f104ebe2da13603677e3d9ce0234aa6828d8f0a9949ba4510977f02d06499ab1ac5e7a5a03ea7390c6359bafa9ebbfb49d7a8aa4b1c6a17ee9c13059d23042e5f9b48179a0ad4349c9d38a9cc381fd4943e1bd34273403abf6761d3b7eb99a2aefd26a9243e51752d890f9e01a0ce95d5dca46b2137539de79d48206f7b282735b93ec8abb05f9ab2424c4c5aa7c32368725a5663fe8b27b3e556dd911701618960a0c48317bc2045739747f718cadb49ada8f7c7b6845b32f70d046dfad1c42d714b6285a00e83ce2657c59677540c02ce26eacb74e4941e5bbd1d853cce3e40ab8c92f90ecb85b13fb6c3a8338c0a0a6657da0531c0a9ce5a75b78c9788dd70b7b27e4cf3d2638e04c739032e8556da19365644c9ab7c97ebf6624a8a04cd6782f935de9421a32d3186e93323aa8d6963607f5596c0a4a557de7030f24f8c597d9563c0d92eaf4762f0c777803db98e6c9bb97959839c645920cbff866d268100ba97f97afbfb695f76c1400d642573834499b7dd069854f84f679ae1ba90150ac3c1ea47aa41bbb224963baefecadc9a88dd87cc000bff9625937d383b89756ed9115ef65420f466bd88e8748b4fa36709f3e0bdf6b7923bbd2f150b2a98e88c84a34c6fb78736299ed41d6fba3c7bb72770772f500a062d25cb886e0df89744e3ce411cfa03890b7820d1ddde9e8890966491440c224351ad4c895be32e151ae8fcbfb267d83e24f7ce8cd0394e769b393554663cf4eea1ae9f66b3ca2133261013a1da95ead7d32ac3209be9a284e6f0e15347bad5d3dffd11effa25ae05939588b325f98d5b2f4fd3c6e5d018aad1470b9cb1faf4d9b002166ddf347d179fa5bb667116eaea4d2f2be657a96592a3fb529d4a48c4e0ada8e0fd2d4613b5c4e48cd94ffddd569a2a58fc9fa69bff1c8707d16262f7fd904f8e5bb55976ccbb9ab64756388e72f9c19546778f7dc64d1719aa6e0d9f64ba75b9dd812b450acb470f7db3633e80e904bf74b43a598eb829128ba23b99823f4e2c1eebfd18afffdb074fecc59ff1475d5eed66140699735a70f64ba47add51e9d8d3c9ee493c7f2fd75166fe5832cd38c3a99a3b890b13289649c96d46d7463c7df6e7ec457b179dca51b59767101a1ed8239cd1865be73ac66dd0005890a92d338b2a700769ad8b082115fd095b16867d02a5d83486a1a58a81d9f043fda0cee8cacce29d6fa4e6b2b31fb556d3f7d260917ec6436c91599efd4771269444506957910d83c56d3b39d46c52f1b6ead9f751b2faf736ec0a96692c5e603aaaf4cc648ea03de25bf6e8313eb10bce0dfd1b275ad17dbc5d2ce375cdd50bb534c4b15e9b692c57a8846872ede703b55ccb50953bea5242d1d7de87da4f2191fe536457adad00d1f07b49cc9ac5bb7001af7d69237936280e785189e2b0659f3e9ff869429c568baf060eec97f4d25fa4db7aa94d846f864fc590d843555e4702811b898a7c78f7645bd7d3658d50612b1adee190467e705dc02c7a7b948510f212581223da3c88d140f3dabc008193355fe301fd9ce7c77147bcc5e1a647cba4c8fa3f6f2aebaaa44356d778aaca5f96e1463eb74434833d64fe5df7a12222b14e32d179af5f0ad7564e97bae180f72175a7c0d2731f0009b8905b6da40220efa25a93fa3422b1c69d6ff9d79b9e83bb2958835f4734200ec6daac488d49892c71eb2a4c026269d7539d4bad250f25f800a2685b01550ba19294f4c59e2e6f61887c452a391a780890b496c6a2ddb92ae8a47032f964a28416f3b4532aa460ce99c9f239105ce1b4afd4835b8556534fd593b21440eadd3cd2afa35a1cebebd3e45acb3520793feb00f9b3b3ca52e9511e577fd5df896ad9948ae75306896da5e3ab8b1943f2b55b08bb863cbc5f2afb849653c9d856bee065f993b42512d127ebff2fd3e2f1f531be771150222210cb15c41c4998cae6b30e222ff273d036a634ea265f5d9a6d59e8bb8d4cff1ea66a8a144a1a8ddbda5304ad5858e76b84aabf986cc740b5c4631175726f00b7d1b2bed0a1f851e3f5b5d0beec677e234171638bba5d21e249990db7f4088bc7294611b0b1fe54a26f9a6974ff593e3b5850d5387c3dd84bf72876e436f0b9b7f7341c4e27ec38386a8b8dc3cecbc418fe407c7ac046bc705413e13fb2b591123bd4ff439eb3be3406b7c616457e6fde1da342d2d3391fcd6bca10ba93b0b5472157b72ca1e5c26487491dde45b63000f07b8267b6a2d466e10976030866398e29b9c7d9a64a097ac5deb33e5db01dac5d9886cf16de8e1029376ab7becdc0a4c65494446edde81750d165b7a64ed7e9ddcb6b118dd21611a03963ac834bb2ebbad20e7a4c56589b7caa89c5861a8d092c29231c9d89e029de4c619cc7539bd04ba38590ea360f558c3cfbe534ffa891cafd58be2fb3f15732e91f2e5275e91c1b364c9f917c312ed5e0cd1bb679825fe62c030f5ec603e908d6e4289a3dbcb6fe78071b969ba649cdefcf0d02028fb7656d015b11dec82872ac13f2d24f464e89e448c797b8bee6fd7c7b973d4a3cb27dd837f249e44f9aabbe793b90984676d5429de417596de00dcce3b1505f4c07dd0954dc88bb4abce8b4b528e023a92d3f16c4b1cf20be5c38cfdf401eca80cd9c5dc4efbaa9cce45d3ac1b999551def113154c98223d4b3991715b2af628b2d8d8eed15720ed858ee8192ad96aff1d7bf53a23fb090abe5720bf887a985ef7337d6becb7f96a6d93132ec0d712e2e2d735b0419b70f57d29dc991d4fae318946a5c53c770b088d014d6bbcdca9debf2061bab71dc4d41a572c4620e31552e3b0d273da0922b2ed96e44c332d6776e18854fb5eca3f9ffda7fb544df5f5fd52eca77bd25fe5d5016e993c27c8a4a763a3db6a67810e8b3d9b837d52e7103d194874fbb8173f6072dd17be84a69ba903dc3f4dca3e71eb897c653967a57d64b4b8331a3695) (by decide +kernel)

private def box34 : ℕ × ℕ := (0x60e000005d000000183800000aa80000155000000000000043d00000060e00001d10000,0x64c0000060e0000024540000155000001ff80000060e000048a800000c1c000026c0000)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma ok34 : Closed box34.1 box34.2 :=
  closed (t := decode 0x1c8475053ac9a1d75671c3bb7b167457ca84aac3a91b2aa442c7e952457bd12fe0c69e4a3e858d5753e13f639dd8a68a39a2554fa123dc26ea3feb58ae415414c4b64f9f045b5d24eecbb850214a9a01d29ba456b0d3d5f6e0d022ab9a8ca0d2527741760301e7753ad267beecf5e5b85cf56be85bcd734de95bd84ef46050e92ed968a0e1b029ab7d69e7a4f2fed855776e239f98dd52c169c120e7a0eb71b72d10b3a376c09a57c0a34c485a4f398793d06fb9fbae6296686e136d78a894a072eb01ea22720fb4c7220beb588894eaa998f17a0ecdee1d4635bf282099c17550e29738dee3befe5793ac05a4b02a69eeb2ba92e3f86dd9b2d01689590f628deb937193ad9415137890625610cb11e76f9454d4c0eb51733683973ee405bef2b20ce0f1a70541c8735bc3e26936ae6b747309dfcf7bd79997f9031f97d9ff01c5ff9b1119ea0e0b6ed8da9ac3e30ec9f91aeee21be7b5e9db5d1c12a9d6ab56a4bcc23285b3cc420e7cc07bc8a0d3e947fdecda22289650d57cae09b2b981d7feb5a3db1777b0dd365d8ede6c7fd40629c07d492fb1f3af28feb46d17e492c75b139945f88ac539990c8ecc14463d8d7db8a552edd28d661902c233a007ced518b5a4d69463b3baea4c8b1f8706b2a690e08b755a8f679de7e3ff27e8eae5d76e1a393e7d200b0a67616553b3c27f9859feb8cbb6559e92a19632526befe56305ba001af37784b3a4132d6190ce9a3065deb3d739a0ad4708f343ba7f0ee0823a27d5493d25142ac2356d8a125c0126d6237f180e5b792458b568ddb5d2b64f1af6356ee46669d590552f39c6d84054e931237f7e8cd735494bb82f80d8a05e9634bc24db641faa915e59d2bc8938407540e21fc2fd4109f7b970a264a31671889e577af579dea5f968727afb82645c88e61b57c7833404b0e8514937170505dbf58527d7a18022696f994de59d3f0378503badc0e358ab3cbb1d6bbf024496cda0d8a483518a4b274ea711f111f724ff1f91f098174d44cfc0bcd2eb5e8e922f9e08789ee643425c7588cbd71a56d7301b5c0e98f544a896ec47550ae9c612e23243f47c0f51f133348997f0b15f6edee9b10bf96d38511ecf6c5984e177c0963578e1d31f76b99a2afa9882ef40dd974652c9f31433327a0673345e542f3b14b47bb1bafa472d06cc7e98e9aa418bbc3e5e80703af34a90a56992b72b20696fb46a97933576bb25c4e5b631b4e8b4bc2d6281619a95d389db05567ca6c411937575a4e24b4d41ea2472e96d940cd14b1bb443e0e7fbee5cb682d075d96e821806d0902c1b5fb966d210a095d590ce5b5dccce88760ff897f1e10d47db90bca45cca3e4b2d37512670ce55d15251d73e6a12cccc8150fb30f431135407788d7c3d45bcd28662ae080ab718c9d0f8a3592b9ff0313eed1a6409ef35ec689ef55003574eff302b0702f2e66fd034c79910417f5c81bbf0216fea42866361291235864c5278f51cfe0028260ed0b21246ce528207bbbd537396eae0ce2530df3cf36411fbfb08e484d9e4bd08fa89f42b5cacd7e19e64627a7fbb8ff529e6c3d999db68a7b5c5247cba74061ee28c4b89f5bc176811ea4ddb1de2f34cfcf05351b8ef956c8f143c61079ae52ed10c7a03b1a9da8d81a109fd155ba26c0c69ca16c208b8fd57d37fbf361524fcfa421446240fc1cc44b145c4f6b7ee539f35ef1cae1dd3ce32821080da2ec677d6710a9b35349235fb5d709ab5492ac773b5a07fa8f9a6fbae4fac68cd50ca93a0be60c7997616e72d1101de9c0fa82220e1a109a213396888acaa2ced67f193d51927260a6c7df2bc8156d9a902674a13b680c865f4a16bf42ec6f136c3de6eebbe10e6c9259e3e884325e8b640157da82b743a0c0e6b58300bba34dce387e1c18360ca851aa46d1174fcbe1f2bb87123a12bebed4d4db57f4383fd6cee1582a9bc72c06d43d0411bd75717e04c0ad7466df52b9726a5d81efe1cf631831880213c358f036a2313fa0e44d935d2fb82746ccf48ebd5076bb5a4d0354239755e27faf9902a08b0abfc57f04ab6e49271ae254d81f97898b349dd1362b65166c279a662ebb069077a6938b8f9d7772701f2dea79db7e38d35ddbf20878013b1aed95d5df062fce12602e8729a1ed2953edec25fcdb8e5b92daaea524f6530f89288d957f8bd061a825da37b035554f7dbf3417eb375d479544f6c2929806675f27cc369b8db8131fe181c12e05cc5b56af6fa07d6195b5b7116cbb78380f047f7eed92899ac2da10b79e5d0533e23662c5804b848b278861cdf24d10b00009de751a676420c83e0a8519fe5a722634634f872b0395a28315060c2618c595acbce9dfc3ddeafa194a82de7622133e166ababd4bb12b628fb90f493db4bf0a106345ef401d2b3b489c94d5fb06982907eb2c5b891e073faf754da556202b2e6230faea68044ca86e80276113703411234a0092437f8cdae5c44d44f285e288de447f3218c0a688ad8505553d2a28c0803abef8e9c8b252655171378055007d06889011bc5989382a2cd440b886d2b909d92385e4fe606852ee6f054e4b2bd37707c2c3296dc07470f15a2ab3f166b781ff792dd7214480fb0f0b09a02c40f9d8e8c9dbd34bc21aa1fa12cc930c29d14f45cb1c5f7b88e74e0cbcadb03b3790fe15ccbc6f5ab3d9837e23407b7f5c1c3cea9a431e52f4adedc39cd5fbab061d8aa1300b2cb39d2f2548b7c4221d9bcd0b7882d2c48ceb8362bff71ebb88d9e50938ed37c02b271af41e1e03dacc9a79df450176f551c895c23bdbb6eeef8c08796e5ceed292fa25cc15128b7e24a36d2dedfedf3e6469f7950a1c189c3f9615f203644e49fadc694954f2652b03e6b9db2f60c8998ee817c26bee0943389462e97d093a7640750477a1ba2a742f23cee8e16693ac5ec1fd1cad39dc45029f3162937323efe9f23dca967cfe53c8eb3d44056e122919c184a71116f5152ab0955b6f20441662fff56681845bb0d048c810dca09c8d72c333dcfbaa55699a38f17a125b7cfd58784b6307966354992e4bf397d400faf5f4373b03bf41b4fc2bcf4c637d00e8f283409d78d0674e6e757beff28d5e032beca9d3013423aa73154c1305643bc3775608a827769f64cf1b5904e) (by decide +kernel)

private def box35 : ℕ × ℕ := (0x60e000005d000000183800000aa8000015500000060e000043d00000060e00001d10000,0x64c0000060e0000024540000155000001ff800000c1c000048a800000c1c000026c0000)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma ok35 : Closed box35.1 box35.2 :=
  closed (t := decode 0x1a6bcfafedb55c312122ea07b8e82bb39b4853659fc4563b954d6c5adfb2f6e0e8ea0e93af181831950a0cd026f579ac8dec98f67e690a8f77652c013f88e1ab9fd379284c819f8dd303a372b8b811690a18b868f38cc25cff7ac00246b3dd0986f482e82d6cd5cc0b2fb01d228e4b69462dfadf7445a1b00a0cabb4e4709d91fdd834463ad6c1aaaaa9863ecd7c6a9ad323b31e4a8129850712c99131104221bf268f18ea0c4a4ef4b1f9e8e4076f9c3b4e367e150ec3c5a0dbb0bef6a769f3c839d52ff1ea46d17db9c8cdf9161bb816295cce8c7a9fe31ceaf499494d1f08f602f69f8418617d13f2c3ef4db62870a08683f1103debae857d6c5f0c91949fbe139963734ad01ba851266a1341b48cc19f67a30d5b0fb84f42f63628ed7dd120844c6b499d2e202f3db458db502709e230a0ac35cbf155bb7cbb4a26f8d9f75d8abadfb4216c11bc31e3d5eeb91a4efeaaf2d097a976ceb21b7bf3bf06d4a91e95035305209b7fac1001dcdc38299d4f5490365654661163f4bf4b845453e76c16a32aa31bc30074363a2670b2a2e1f43424ef92bda149c6aae8ba98ba10a888bb184dbe52ac3289b61c5e5b8931d03147817c8f0da8cf6d1a57749ec0e4b586e4f39316429324a522a237d347f1f06f6a03dbd4763cb0f28f4e957b248811856f5fbd5941bbc5cab0343a7410104f8479d5fdc71995dab0ca5c6efd3a571142b931fec00d3dfce987f1b2f236a773f1d7fae49fa4f0d38fc9b5185c620d3c9c70adabe2a276ad821309381db4bc77bcab534301976f42fc5ba6075d16bd909d8ae24b069dc24c13f04ff10b40e3c7824f84875290da78ae5a427ea8859e9d6f8138d31b25875c5d35cedd0c3d03b340f8525a34db7a0a0d338b7162c9b4ade1e9ddd871bd3e4cfbd596ccbb1bd4d99f8399b5bca7c785db499c2de1c994a987a736934d320bdf388b615cc61a612863ebbc01a81476b0a3b0eb2641b51305a4065ae249d31841880657f09b8e3a916ab0c8369f4c1cc7a9ecd491765b5839f233731e46d9bac47e58ed7686d3e4220634a80000dc68d4317d2d8d3dc60a5ca14d770d002f51b95a2945dd615fe650f1236bc85842f95885d126e391139a92b11ca7baefb3fd1712f2da4f10e2bc895971b685915fb87b31af8836c4ead80e9722f2a431c56e8568f49d9e4ca9e041ab0b9142e8b801dd644a557991f88539826a0e730d996c6279c2c46e801ccefa91ccdc867b52c79aae148274baa05933b769b1d413878c51101793821a78088ffb91b9f2aaca7817389bbb66afbece91823a7b54f02e9e63604103fd8ffca7ab0dee6d9307e4bf47b4415f2ed50805a335a02d1290e6817db37de80c7743d9e5df3532f0a91e853925c68b36f4f8ee72872769849f41050017eedab65ebc67a034e28e47110d78ccd60ad8d6c1c9bf7c4c0527c4f4620c986ae9c5d2f8c5475dc41e62ac6480df2e526cd7b521534cac7310baf6530064441dc376e4f310b867ab6c813dbe6b5e6c235898b6518854c05b2f84789eee5ddfb37ba9cded356635b483a93ab867d40a76973adae1c4312c8b11129c9642440685205d2d233dc48c413d17d617133ecffacff4ffe536cc57fbaee575e3de9d912c61eadfe3d07c546b0f77b870642b5ba0033ae11a4aaad81ece414a9c83e0812906c4c57fb101b16a60705c1eeb348c00ae3c506315160d7495059ba27ff73863d4777bbdd310623753ab4e1ba37b6f98aac7856c4fb73ac7c7533b7aceb9ad03bd0cf7a1f59d1c1fff4ce14fc5ce0130ad8059a530ff2824a1cb1c5b60d3be914bfdd31b39f91ee62e2691ec7ef46b5beb8f16d890414b6c9e1fb668a9dfc957d3e751b69d2dc4dcc1263e742165dbc61c306c13a1366fc62a1334c1eb2f11f50cf7484bf0dab0068b17e5bd2d62c90f6d13d19edeb68eafd3067f813d98ef7d28e8df13230b5926a5687dc331a43ca2983dcb77b43d7b2904c072af1d716bb87873618614e53a250ba8b158faff6270961541bcc7541ad98c92186bc5415d344fd2886aa787cff56609c6f51fd4b5482f7cc8ad44dc2b43531f6caa4e8afd84d8fb6373b38fcdb5ef711c7d822e74235292c5ea0b81e3b90dbb2a38e3ad5da438ea007cb2b9972c4e72292a990d8c894d3190567c60c949a5c44d8df54aec39031c36421c45e625b3a97ceaf165ba41b1ede3cabfd100572e1e84e5c4894acb660303adcf4268e9d897aa90eb33f083c087af93f4e55d1629e51afecf87647ec38f84edd5e4b87764af477aa05dce3a272887e641521ae6a223b2fec816d6b2f8f3b81c3601443bb28caf4d754c634a6e9b3fd6e534d58745893d6734528747e07e57538549bbc167d1feb595f6e788d2b0a6e6656c12a573c3154465d494d46609de5be9089c09d1a4f4c1709741fb4483b4bb247cd27a4f23ef3054973b7e1e6228c8d0bb9a7232fc0c10dd7f2d4401b68738392683fa64e0639c6ae26301ea8ac46d086a271f11338b64146d3c1d9e55d1bf182c92566ff1bf0a6cc3e806c562a30b330dda4bd790d5e08aa255a0231f822336b57558dbf795d763225e935995a6e19fd32c0d1a0517932c62339b8933ed7e90e530e4aea8ce8066b38a11b052a1b024138298a2af13825e745f3338a9499a10c3ca64d3f1ef7df949c85e727110282c7b2043af1917b314bdd1b671de2d4b53e553b8beef7b14c3e102bb07e8ef609388ac0f781cf6460b794699a9a2f79f94c3ff45e151d63ac812ae9eef3f61cf8b2e42fb486212ab4282ce050c8318e9b0f4671423aaed3ec41bc70b6561fa7681fcd29fc404ea744cdd8b744c01ac5dcc964b50b58cb73a96e00e30bc725bfcdc9fc71bb3723fca99a6c5296f2311fb7d99e66f108a64b0a36a92d8fde07d3953d803ea16e12ff873aa73dea5b76d83931f231282d9a1a77d1125c8cd9c4c92a16e6d05a28285a746936ce581c3cae02f9c52c86375f7610eb0c0b1fe8a88eeedb49bca88e892d010959dc74b7398d6c80a4cced8b10660dfea6637f55c13690fefd9336020f261099f453168dbd57a5203d36427f3b6d759c44f752ff653072e47e3b8617f3e137c61bbd80e85284877e2c10e8ba6a6e211f3cb140958f15d927bb533f4edf024473ef372aad34dfcd036822042486aff5f91b93faf42d116b16e59a71b9efdaaf628b42524ad4b3b8146366d4fcbd22145b2d8ea8de08172d7c4b3a3ef1225320f2d013cfaf3d8747c1e0d0909aacdcc8976f83a15b1736443103b0237dad2f50e7ad711684ef0d16b0a04a39f850e74e22238d582665a7181d2b4134626bf8d087aba3728745be00a17c05b7ad423c086c973c66dc510ec5fd709d1c5b4c20d647c54d4371795075dec6df8f1bc81cae5337e8280cd7694a2f1d52b9a69693d82c6a5fadd5a71220c4c2f19a842cd55e95978da9968aff61be1662e6a2dc92dc85d0f676fe19332ae2f60874ec2b3b885313e66a6f4c7078fcd002a2ce3146b27346d746335128477bc2f41ea957016f53008d8853d08dfd9e1da0551f355115bfe47c7c5f4d87136af6ca471de47e44c0ab9e9c523e047a2028772176f3bcc1761199fb1741a6f47ae21dc2c4291cc345f29ea07bd54e5869a8b2c6b0fbe86b9ed418f303a6c4e8c9720a02449af941c241fa3069c3fc40f02ee6cfc20cd652505b) (by decide +kernel)

private def box36 : ℕ × ℕ := (0x60e000005d000000183800000aa80000155000000000000043d000000000000026c0000,0x64c0000060e0000024540000155000001ff800000c1c000048a800000c1c00003070000)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma ok36 : Closed box36.1 box36.2 :=
  closed (t := decode 0x1da7a9f01a844424ec1cd9a41e0ad5d7f9149e6692a8fde22e920daf7dd3a9658fb42b171908934b06141dee2050859986f38890777bd64eaf9604ad98ed75cf3b0785728eb4540f4b7e78027e301224c505120f76da03af856f25dcecdab1dd5e163c5046ee7534d78939297509ed1110af15d1f77d3e24809e078e373e20fc5e9db9d6fcf9a53dd8ddb88f153b2233dfa2cbe95134b616adb6b2068f2f916cb50069d5c1023d972daf4b4a289ad82db7cfc2ce9ce639c68402822b12d91d05f08e905342fff9300eb0176b43c5af3ace58248ed548013970f7ec26d1bf0d24eab0e23aa31bd86b135ea97e91b354dc218798b689048375ad430a364dac2fe88c1e2ecd113e3b4c46dfc0680a8a9193d244de5cc20fe1eb21f04bfb4b69a58e93aae9ecfc1bb49e95497c3a2c1bc6100d31800e873557f9d7f705a7c146a5b531be6febec305baa4304c5a1151426ac4d57062ad5a22069dacee2a7a05633a6028817370c7e4753a520f89005e5b71a2a028ae572eecd8706d7bd61c3b339b36c4dbfc68d6255e480f168655db18c9294b128e5bc2a1825a9f8e23663a5c1580bf9c36c0a5b6fa0559ea3b6682de598fe122f20aa30dfe4550871cb643ac34bdd37834f1f3cb9af5d51e93210907f83e0d224ef462bb249ff75cd33ca65224d0bab75afcc536f74edbc5b55803511f91031780e073c6db7c175922026793af4aa208a58ef84725e56ab78a5a0423980bbc08e9a843129c91d560d6ebc9fd2e20b487203cbd94254174a6d8a9caab671f71473d2b492146c1925c0a21c126b383ef62b988ec1a18b4ca8777146dd69bc4b762e4f76efc89b9b01ed10c40e85d159aae2635be6e14233104d8b91c48289456eeea3eb008de7f651adbb70573793b3432470885961d6c51c09a2eba2e92599333c7580a50836dafe792dfd7beafa69f86b09149190d957c62878baf077afdc04d4628530a26a85e444ad706afa367c2a74d282516965c9d86dba0ae8d46ea2d64fab8f9b521f3f29bf7dc41e59906a06a368a73ebed6af8fc74be931bb71dcb47e5941301f4c8d50a00669c24342c6288ac31ce8196440203ec4728944c341caa4b40d2eedbe7b3798dd9094afd7893871600181b96474f2ad36129aaf3882f3bcd3164c0980c5662613c2c159acb56176335de43c9fc403d814c264d2cdae51a32459a468d885ff59c1a1ca1524f00fc0c2aa674633c46c5b6c45884aaa66027031e4a7b3a52d80ac07471cd42b1fb825b2cf09a67958072ed0ddfb315152f1a9476504d673fc3b3422884bc1a6d33751159a71075ec856e8a510fe6bed0daeaa3776e0aa046c9329b24b1e72145bba49b7ab166845ba9333a38c3ecbafacca54fceff297aeb3e4ec7b730a419d87a6f35a25638f0303fc4b78bdae4f15dffb73df7e78f6d9f234fb2d2e6f142a021c84a93a201d09b1bfe7b8d7e99b40e22c0252d139b94fe32ce3a5fee6227770660743e5e61dab83470f5af47640e30289996bf87b2d2d6b73760e0f30fbbdd1209d5c2494f60e00cd020e3ec1bef1f2d1523ea2792d85313679a2312bafe71f4829859a582efc2a4fdbeb5e83f7420e8e81a2be746887c62c1027575c58562bd6c793a4289f8984b0ae18a224968095af4ea4b60c2b985b8488d59140350c7964ccff649a9fe9905ee471f19ed9dd71abe63e8e1a9e33d22bef543c6b40c0dbeb6bf04c52ab09864a518e194e7f32db1e2a237a65c9dd41dabeaae93dd148b1d002bfb1b56aceb0f8d476adf1cb2a5d02a36f030104d387102ad08a4713f11922e53b9f3dde2cfc0a210fc63cd771c09ac18283fb3c4ef855c7a17773022443d06ffa14a5f94ed8d02c2fe78953b5da80a1cd45889fea192979f5dfef97768c093b1be0396cd41789808e17d1a283a078b8cbd48fd02c0a6b117589b2aec6a49c6656876f63f82a5af6cdca599d879d14189b122dba828231d0bad868516870c8cf4616fab7955bf4e833720444e5471370590cb43c04b1e228f71e6c17940bdbbd3c3d643cde78931781705ee230b5c58e3e57900a26716ad20ada13771f062b4ba74d8c7842cc578db35e2ae817f66bd2977476fcb0ff2e598d928188f5c47f4965f942e43c4b9f2ab716f44dd3101f0c29f8ed110cf44c0a837bc147c985c00fdeb54ed8e7cf308b4ff94939be5049e8d1b795b6c1e0cda9de7d4ff1a0ecc3ced1b120065c583c1f8d306bea54b37ad4a1aa08e035c2cee8eb54237dd0aeba428170858938531e056351fdb30eb5d071aba02515c17ff24ccf081d1b602a46c975aa4a6680ba63e32663396173def40b8f1c4afbd64b84b2ccdf29e436976532eed1a42d8233a117b63b341e019b815cee646f02dd6792e504821d3927e27f78899af6ace6b5bda5b22b218747b21c3425b087ea778d7d207cd2a7b3b2bb253e182063ccb7a292817dfda3f0f168ac33ca8bf9e185c3345e292af47f2d31a52cad49134d38b079c12ca922a2222439a498fd306946c0bb4b5d5508) (by decide +kernel)

private def box37 : ℕ × ℕ := (0x60e000005d00000018380000000000001ff800000000000043d00000000000001d10000,0x64c0000060e0000024540000155000002aa000000c1c000048a800000c1c00003070000)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma ok37 : Closed box37.1 box37.2 :=
  closed (t := decode 0x261b1c94fbd44853e90ca3fd6b3cd0b82529db116cf700289bb79a1744feff7e9cec1f248ea5009c192850bbc4d288e224f3e7529ccfe8395cfd9eb3108aa2430b5554787480d3e754a7eb34826506b0b334f58b6dbaf522300e8ddcf37b7667954f36c45ae7c89161131bf52f0b604d1c2973474154c7298df817f2b197ad6aa9ca6e2c96404b5d1e58d6547e5a8b6e7fcdf255e502a7a0e425a7fb59aec706c24163c1abdd794a4212e4065802d0602588ac019c5165754ba4b86106468bd216182fe00d1033a380d0f0908873eb81317804f497d81a88dfdf8ab94485c19ba65e37c3ba22527465d36619979322c2e53cb26b1f1ac2b1bc1bfd711744f553ae5ce09df20845492228a062979e0308d51586ceede5bbaaf528da53a043ee0c399d49f46038699f3ce58454515545ac41ac8d9bc33a3daf4146602a791bc0479a764e8eae5d0376c5f7c91402e4739926ec9f7f7e9bdf9828d20af70a040cafd712b29c177652cfdb7e0922d0e40e5cda1ee044b56d083c8128d573ad540db69e2b427917199cc96a0c89efa532d049d154c5266230a5be4d2297abf98e07f5b9e436a25094bb7197029844b9f10b4f9fa39b079ef46fe5bc09f8b1e9b99aa8397e92fe9c4fb0581b85dafb28f772a20f2f0143c791d892e4a948a9a3b2d742ead8ed6b4063f909e86cf34dc4bed0d7eb42300da9aec01fb3adb413e72cd0a4184cdc9d4bbd8beec58fe41094ca2fb24dc108725beaf63db776e47e95051b1e98c6429e81f6803d3867625ba6ccbec87798420e250372a783396faacf7575a6574e83c4b5d93696bbdc641fcc7a7a919215fe482272937e2a1f4748747c39ec1906e18b99d6ecd9abf73ed00ad9198e255ad7c9c267713984bd72fcfed64fe398b47f5c6e718e08e926257b5f20889af4d5a118ef1408b0c0bac30b970a4b44b7a2b4bd9b32028138a0829808c0a89ba96b9d8686e8f88ef68233671cc57a52a569e7c3015e15a7360607109d911688fb5be2082ac5d1cd1829442d11d6ed80abf662cba5f3f308) (by decide +kernel)

private def box38 : ℕ × ℕ := (0x60e000005d0000002454000000000000155000000000000043d00000000000001d10000,0x64c0000060e0000030700000155000002aa000000c1c000048a800000c1c00003070000)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma ok38 : Closed box38.1 box38.2 :=
  closed (t := decode 0x16c27a562116781083570494a228ac83df81fa375875477fdb5a281ea67be574420ab5b0733ade54f6f0a6b5499734e6032ff19402d174a29027a643c49a91a6b8365fb76116ee0efdab8956dc0cb7fb6ba4e48f498ee56b152f268abc2f3cf8a8033784b77ac7ec997167f1056005a3c71aeb78d7b8e6e37848dfe55d4c8e4ad70898931fc02762d3e9126238ac3dc50339890a952d0eb28a8d0f2b5208d1539888232bbfccad026d568d996acd3445e9199a64981757bf190fed075e11a8fd5862216f4f3a9d5c7f9731383fbaaf0cbb6916760e91a3bf20c7690ef74814e396acf8d1634c3d08502bc6cd6b52c13984be1208dd34e9216ef0384471630029b0310f155323c8a00f3efa6afe98bec78b2485c1c56a1df148c325d8794f8f66fea476a9ad52a9b5a1abd8306fc7bac077abda1c2fae94a6fd9c4851f50920b297744d1ec5a573a77f6a4aba217ada40494390290bf082ea80fcaf29b1d91844872417ccb3c1f893041dd86009905fa0a333a7543b85bd3ec06e5dea41ffeac5c682d722e3073ae3def95771d418c6d3aadd363e95c8868385143e4abee80084719707d29ea83f8dcc00c1f25583f9e39e6d2455f194e97e98d79e81a1f3f7f27b042de6b1365e4468598ae150c29fd6f30a9fc3d0b93fec0d56616290264a73f6846ce0e4abdf8c2f8a02b847c5a458e55e52cce47bdd63992bad069c691f85c5fc3e08f21afad9053397f460892aae652bc9def748c29cbb5a8bad55803b769eb169fb42939a28433c88707e05c253be5797f9fb9db22189f2a60c633cf7963e541805a59ae7dc6e893d8776c380b19bcf423624e3380494130daac97c8b9e135a17c6e10527cb45e2b6ab0ac3c2f1e3f4e7a50088eed52e282979bc523621183910f3fefaa886cbfa2b82d7a465f8c983f61206b11868aeedd855eb3c132ec68be2664b3cabc002a670dca5733055fb4182ffb73139d937efea86f6d8ea11c325b91bd968409c363a486afac20972573fc6e4248da515b1414e71fb454fb34987442db09754dcd7909f8dffdddad0209438b8f34f2d4106a87216e41442fc992a042a95fefc3ef93fb4e72008d327333c88762ebe0a62ab4409d3214532ccfa1855056d1023a0a6a09cd1065172116a9502001734be311d2bca1f57330e983578bc7e41e7844698c776dd11e12f56fadc83d8426edd86ddd096e5ba21512b5d3658128aedd25be6d49997fe94aae992bd939fe689761afd9fb6db34581746dac36ab8f32f7ea343229b77bad49749ccf8125ac18baada457dd195621934f716c8e17e922cab883116b8573bd54cf6f1768328122e3d8d13403684f344249d39ff34e3728bbda568719e29543be0933d0cabf191007451d822465a41778ea7f618f50f76a473cea6e1001e07ecf110e673e3c91a221bf064dff9579dec4267d52dad5f9d40d1d9cf89ebe3730acdf11cb499242c83711303932ca2c6872987f8fb847eaf5f6b190ad85c7ad8ae66d63d46fe8388a4260e39bb401999758c6ea5a637c346c6608e2b291fc72ade2df6c456d8c8b6fbc5115519a5259e9c175d42b0f08a41e440a33fbbbd8ab16f34be0c5b6b660a41be5e4c2426b10c8ccff26b10e7f6de92dd83bc893db59aa9ffb31b9aa99fc562c771202a32ec6c25b341ca26f399bbce395e17bb018bd55da0f2b10a48b6a573f2d0bd185a7ac20ec97fca1c92d50ee93f5c2602cb2314669c524196f107b17872bc25eff7d38e8fca9989be089d7fac7837f0b6b2872c6d1d6ce482890ff974d3bd2c5cc6821dcef5ce490820a1185bf660299b0c7a05a9502a1a7a58548c8b61a3e09979424fb9f6445f4ae060fcfcf9a1734b4579d2bf7653c86cb3705fcde9ebc68938ff6b4849f669b672999251333b89ad3e38d14556ce7067d19c859e66dd0db5e277b9e83094aae43948cec4de1c1e54ddca6c43c35717eaf79fd3f65bbb7df4819afa41356c16c4933444a64e4169257077986e1c535de46f0d5a14d20c9ffff2b02f1e902518f8f15a66b19465cea835a5080b8d195815fdd63adc1ad7ed07faab77cd5f1b833fdded10e375eef5e96e61fa940e4d3a1a9635097363513493a65199a874d4fe87b69dc9fd8914717db4ecd204db45a0e02e67e20afd4eaacf38abd42342b12d00e6619922d772999fd06bd270fc45ca74ccc4d01db6a3bf6d7b221fa2a36e9ee068c82bf344f48aee3ca219f5ef86a4729aac43349488f979c40a7b527d30bb90055f0ab05f1ce65c964e4479f016b9a8ce2685e77e474a38228ed810dd1ef9de77544db3f3d1da2ab4cfea2e1dad9fb8348737353057f5d3513a8433148555e642f12fb4545f45d894c5fa98739e05753d291d0aeb546bf607c47ef73575e5abfca280fe380fdf2ac0e0addf3b7bf3b9b9aa01a710ba34a1c81b59231f50146e9050d35369785c2596439ebf8bb394649f7c8ac46d58215afe5cf99d648d5a8063ce1ac17f61d994660d8f5a96c7c46c23daa2d3e40c425b9560af350f25d3e00e536755c40fcf5a79a5c6a39f6afbe15ed9e910e56de7d14fa477a9f4cbb50ba40d8b2bae0734861fec4513cb407d627dd6970edfebbfa9ba41ae7fdbba1b9163ac34f1149128dd2cfc91e5b9f1d6358c942c8d5c2761da31c0eb753e90d1ab1b340182998633fa0ce554aee2dcad191180cbcbb0c0aea523168aa6e7a8232dfc73ab6212c15215692ab855ee817097f3b9b2ddda2212438a33ac13aa0fca66702e49d741f1e6db1a87431b4ccbe51286a298a40e28c66011af9e446ef16eb76b4e0d65926c38052e6357437aaf254e42e04fe6f8263644d296340104fc9a810e3d76b21c639536f9c6c6834597535a0359cd214aa7c809adb0cd73486b6df5561cb278cadf64402e145d73b379f8d21af1ca43a1c4e3aef4e361fa21eec79614bdcca51d97f03dbbc749cefedb313cc2bdacf023213a062ba6a1e6c603354132eb5cc490868d85552692c5bf9c3ab652366541e0305ac17bfa696b1c4e62fc2e2d143f5e63938f7415b56bf381146513d87e86c383e3e1b9866f4e449ef134a88582381a53872e7b8ebf61a21d30021e3b44e300e771686ea2b838e99498589dc7820c1ac1de412a19352b47454546d4e0df087d9b9f827e1211eae1386ce95cc8f5c03736c01a0d3f6c8abc477b7d92f49d77feb2d52ee7f0650e968ad3fb64ad30e443174c237852df73ed7ecbc5828a7b697b0e5f72434aafc6259d1b36288223f19aaa4be811ae8687c1445018bfd1dd5176e7944650e0e9f6f2f152e08d20ca2c8bdeb98a11296a2532a585cab3f52b24ea83b4bee7c91f61a668a63d27a3f088e7dfda94d2af50323cb3e704afe30e3176e53609abf2e788b0413767b2ccf60b011e09f15319513799a4b3f4781fff1b43f4d907f29886d44f41c057e7c515c10f8e9dc68fa91ee42a4cb64078960a3937f08829df1ac7bb5765929c6c8794a1a15994c4c33e883125bf7af1454a0f5e05f9c5d7f2608e356f3523fe8a3efac98928d2b04026a0f585b4a7dea7fef171e0262222bc22f910ce614fa21ce1d61baebe989821a09f2ea8d16e43eba6c2aeab73b52298d5edc15cc26143a3dfe29e817bea699398fb2210ad307b03405a6e0ea7722e08ca23537b31866862a374079d8e02e6ee71719620cec3f070aab5a50a7d4f3ea3979254f77d10ec3b8b17759b59ecabc919734069516dd6a79fd556ebd2049a328281caef457e789861fc19b7528b14ff6259de3dee40736bf4c291bdbdd47982bb254b615b876228ebee00df5ca3222353d3114e49ef16f33f010afef61c7296fbf9219740d4339a1ab624e9920daa6e177b9a490d215fbeaa168002e35f2a75c35def509b77c68e8050794ac3ec89cdc579c8915b9448e2ffe) (by decide +kernel)

private def box39 : ℕ × ℕ := (0x60e000005d0000001838000000000000155000000c1c000043d00000000000001d10000,0x64c0000060e00000245400000aa800001ff800001838000048a800000c1c00003070000)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma ok39 : Closed box39.1 box39.2 :=
  closed (t := decode 0x3b848d4f03d51eb0e5afeb4c586a4f1ed37a3c7eea5cf338c2b108b8157eec664341d93b5fbca630bb90f8c6a59c59595531dbea0425d58dc638e4d331b6a851be2690ab507163a2790c2e5de0c6459ccaa91eb4cc7af4adb3780a81cdaad2dee57e053a8bc86a694b84e8842f2863e1540e06347171062511f5d9d17795f57ec372861a35ea09b2431b51e614f04c173313bc6a75f36949696ec5b79109c2bc548736de6ea21f3a13aca8e7a4f9009bbf8ab6daca13d8b0b691347025e8b3119069284d4e4c5585d94fc1f0b72cbd0ce534e7a1be477892b0209874ee46ea720afc524ee661cf1abb3faf3a5ed155c38a2a92261e061d8ac5124e5df9b57de51d5547ea0a0ade519492c60c886eae78537153833ba9451fd98508697a5df90e55a739e86e394983c20c432a5a2da80f4b5b0ffa1416a1f8bc80bf05a5e10c6aec776f08b2eebc6a330b97c3940303ab92768ff20ac28f5feab21edbeac15ac2e45e05a4640f0e8a9e360442267fa1434a129e6f03372179fc22f0bee804ff94f57c7c8baf3550a1f5bcb3bb5b96fd1ad277c7ec3c853bd836330bc51155bee60b149ce925e6a2e096152be2b36fbf5dc24835b663958283e13935f626da15e1de6ee8a284ce5b6a2641ed1ce92c13642579965f8e4f7a906210b57c0c925caf9d7227e900baa3f9db0424e565f38db3edf55d23b3066054e127739d7b9f9a70247b1f17a5fc60dbfd52874c7a30f0c1cebb9ff311b6be8be3a7e4d92305994ecae7dd0e418ba4a1eb0b01b32d541a09d3f71a168c127b5e545150e36593941a9947f64dff8be14a4ab6e992a58cfe76dbd73866b4eaee6a3ed10f54e204cc3b89748b9e89c505c1445e87d0d8e0d1d341f69a870b401f81bd5edd1ac9cd62a1afa0945b9e7e867a9264108269e8bd78bc8d2e3690259f48f671818dc46c1412930a232f7e8459c9e212a1320fb3b7cbe947b3a056bb7b1e06af7308079158db073fbf99058144379ed6584f8dcb2b4b38c1df718094551e933224c5900d7b0c037889b65df77578266abb445f460811b39f5c2f986f0887c81493babceee4b68889ebd9c40db3e4c94305b09468abed2041313f4a69bddaeb09967b0cb72cb31ae0dc9da4c3d62e96518e6b82a67cce4a96dc2035ba5325277898e491449bd9a2d218410e1acd55688f9bb84d2bbffb293ec9becbdc6837889a50dc37155cd673ad1b5f8b8830f02425f0b5fc8fd695c75bd5d9f42c1c99bf1e60335dc24099780d413e51311c593196900d7b4f177b294f806c244c8e74d5ed156f0866292c2a18774216fc8d43434e14a165f5b21023f47054f5c374127781287eea60061dec1b1bf12c3e55243a540ee0b3cecf0533bb74ab826f19b7f3c08feb6b4806d1bc98804e3d880f1c0070755b9588ccdd10f0feabad1be7a28d22d83e1d9d934d2ff7dcff20b0b3004d9f5c77b42fcc2ea2f651f666ab47b661c9dbc9346280f0c4ab8729b2805543f0e624633ee95886dc6c19f46654d320925ea93384f0a3e56e4f6859e42f1b824b86f753c4a49f377121698fb50bd80b81b12caf68751f8183b07620d9f5d6993539848ff3d201cae83350702d290f6204cc83ead680c5954651d740551b814c6bf526d5b59801bbcf549646ff1572d0a278c3606e5d6ddd6afab7ddb5406bd7715e0cf5974d7d5f3e8e47f727ca2ac55574546c9854f84be8656f0a01fb5592e350434b85271c4d07fbd0b46b48779dd164018d034dd6e5cd241e69060a2246ffa2b9afc8d1e16d41cdd0aa78334694c63860e942b56ae75a6f5fd3a2f86bfd2a9f4449def9ee2ac54c9bb777aba3a89a58f8f62032975ba86cced86ebed8da2b8fd5721e992000eb63285d29576b42a491c4d9531a08ab0d9d68955e6ff1c1a31a1c1a1cb215340be0c0fc23dabe0c4d06222e9cac283ac32e15181bc265ce15dd52a4106af840738d4b996991b8cece8a28a66f21b4d1c01a04706ef8da3d6d3afaa4f9460cb41717651e8ba8f1e12ba1758665e2639445865de92a289a2c36a4a4d6365540e055f667ef6211f66924bda70032fcbea00d56eb53ca75ab7b) (by decide +kernel)

private def box40 : ℕ × ℕ := (0x60e000005d000000183800000aa80000155000000c1c000043d00000000000001d10000,0x64c0000060e0000024540000155000001ff800001838000048a800000c1c00003070000)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma ok40 : Closed box40.1 box40.2 :=
  closed (t := decode 0x5ac81873bca1803f8e11fcbdb664ad05f3cc119b6684a1d0351d04558b41ab689c2e510876f984c58697c0f9b01bbd54e8fb93ffd658b72dd1b05442c7aff3c4649247d18734a2888f708d6d1706b8bae6a9449b614abd7d6d41e2fb5d409372dce4e9fd3ee3dc8668fd8f6ae6856eba4cd867f84dbf813dd5a68c54dff46b77ecf905698731d3ae616c18ba3f84bf40cf45ee4a5196141eb0a3d9dfeb5963e77407ad0b4469143087e70d8ffc323720181c831e9f8e24ec62652fb436aaea9e77a11c387d4c25bea954abe32f0d621b595fcaaa056fc9a358fda665b99aae5ab6f180f52195513270728855cd30c15579d95e28b2eeb1a28e246bd60d42f967b6f7b9d86da646682d1aa2871a7239bb904400f1d19195777edc8dc5b33f365ac409a5df9b5b329e9176761ec893a56fc3973d25cb0f23df2defa9ea77c8e6383353475ad7d31d192d3a9c266571bc8cd0c0338817fb6b116bc8a74180a39bd76f1fad6972de1492f121d3fc952f672bb83260e52a6b96d8d18a58c02f0925f566d7e349e664e1a6f52d901c47dbe6eed35055b8a2f130dee80e201d81b907b2f0db43f8fb2a2cde99adc550e3c87daf022def1f4aa2fcc97f3354ed4096d6d8acb725647595f1fe7cdf33460dce2320291b5a025d8680d30c9bc55504a0f321a2bf325ae288ff397f6c068073f8c270321b9dbc8124599767159c3bec82382a0d0ca325fc2dbdad222a9eb928617d63ef1bac9a85a1621f1e5049c8ca4a4230493bc92ba6f93833becf1a9dfb408a1eadf8e2ce62468b0fba39eaf34a86f3ae46ec87af038740f33f3cc884993a131356538f681764f5b31deeaf4c9508f715ab526b3730fe03d742d7f4d0df5f486a359aec5bfcd63641ebb0645aa658d23502f06644eecace5bccf77842dace1241a7e4b1c7dca6731566bcd3dfb5b662f4aeeb5d2261bfb4036a5d3e92d6ecd01d03de68be969a9b7aa93382a36362ab11ea6796db36042536dbf88ecf05998268cb0a80a88f42df86d9c0f3d8231a4a82bde4b04bd7302555705cf11f3e3a9e89227cddef70303470636502b2bc8911a841b0ee0d788a95de632b5a679a4ca2b65b9d188cceefbc8f3f1aecace456966e9b0848640fb5b7b1aa300a94e52959d029b17d344c44f00cf4565cb182d39211da60bd6e451e0107300049c364c36e3d64e530bac06bb8fb0c8cfc376bb92d076007c8e00e86b7b02e6ec71bd8337e6b0eec2318e95726736e3bec70bf26c21b68a0e57edbb4b69270278aeb19dec9cb7cbb07fe887b75d5c445590f33e846fc3042ebcc3aa3227bf7f6ef01864437ad2a99cc9d7bf8c2ecfc31e1b63d6f56aa2e23f97427a548a79b725bf4bbc922f6b1be02893baba38eefe6d2e4e25b6057bd865cb82f50561293fed81e0cb602fe3ca8bf1a8c72221580ba53ddc62e49cc6405e2b89d3eccb3dda4d548c9b3dbf816862be060769414f653105b5b08efb6b4db62d233055c910509ee2e01f8d3adfc7eda97e388d85a0296ec91cfc75b6233c984fd7c1435f051309b688cccb43dd948b7d6dda094d77a6ea235b370aeadb0fb12af9472497605bbedfaaea9d612bdd58b4453d68b55e0df86c1d0dac3b7f2e70c1dbd9b2e326d5d2cc061e35e123391c760a8c27394f3ee8b6edca46688b5af5725b4058bfe5f605e287311e44dc92ed3ef50377405dd3e1e94d828184e0edbd22094eb871be5e1fd09a59b59ab72819f8afeba2e6e83e080b9202bcb022066e380c8a56acf34d513c1ac8b146f87e24ddb36c7a84f0e8d966185be51fc28ef7171430a6b9003f831fe40b7d956d510d687b649959efb937c89f463b63f45fcba97a83f844f0f05b25ec707b81d76103a6700043a922d40f09028c2b8fb1b48dc207067f7bd3ba347c1ca18f2a5d77e5e95c2d8ae338b44786447c52dce40403e8a76388535baaad6a1a14b5fed66b9b7f6fcd53516b57e9e945eede6168f6e775719a10e1786b3d2a0f4a8f5637fb9fff5198be4b423729a7476187b76a72f874c3e9d2945b02cab8fb7bfe29659c3c0403bbe91d6654a551f381924c99a373fc4b1880b10e305e131db96ccf470a0401406b33a0ea918fd2d9599636e8cc19de520b970c0546fd51a50d8f8d45cb614183383738911c5f5a6e7dbfbf9bd57e51247fa5c365ed0123b5b9e98b459e5456b3cb195a5b6860232165523b7e61612a425a2a8c34eeb0356c78104e975463a00c745cea28aae78357b52396b385f7540be34562009741887fba1e3228d19101ee16bb25c77fa15169cdefce1c7c5c5d80a090744535e2ef8115d23803146c3930650505a67637675489f79fb8c2ccf3adde639fd7d3a11d185bd1696c190e669e4c6a713ff75fa84e8ad21a31f3c900e645407684eaaa37931ffe6d3b01616326efd548d16fa4fdf19471358167a271ac84aea5a73812ec0c3496ddc4e3b0bf02535a7ea685693803fe397c31ad2d816afb8a4a8319bf1e76b470baf94e75817955eae07a4cc3b9e7a26d2faf6836aecf2a323e48ce7e028116df92f26d765db794d482d27921143e0ac1fb80a7442113108aa269d5ae4320f12da02ae9f53b3315d0808c210f9d77a31cd4cb7c04279699d393fdcf49f215fd9d4cf128484e576637331b3574fe6438eab7711f4766aae48fc0316dd7388f15567b9082b20aa04987d37070d97148651ac87022e42a44e218e61419b0e331d07a012f8b15b0c4d3d482f4b9d23e6ebaeeccab6258be475284f592144ccc8eda602ad3323ffa475f95a76a263bdc46d86be8750a4cf4c38201b238fd4b30dd909d1801b0563c5bb0f3893b0740b5f13de9b2940c5922ba65b5c3c7ad2364be1757e10f327c39a08095f7531e09abc1c10c0f5fc218b6e86768c964df2a48f4550123a1ca0da5716910a7784da3f72d9b7d0a60d2c90a7fedd473073b963ac55e836a8ed1379adf82e92ad9b0301304f39c816ff56a4d944d7fdab2805d061134a5e766c638a4dfefefba8ed648d7eccbb3d0c5fbe12271bd7e67ec8eb232006df62020888c1e99601c970a7876f819727267adf9d71b02c9f787568d4ae1988be5643cd481553521fb981f130310b5365d015df68e6c41d5e46d6a553b20e00e74027bb6a784313e9a6a42311f41edc0445e5e7f353fd72902079999f64c1d3a275e229b8cfe5241889a951ef5c9c5aa97116b3587713b15b5fb8bb44575a2f2563e1c768070cd384fcb66ffe232c4b3ea808bfff3013984e22bc89910cd1d94c29a1c3bd221866a93efa8ddf86c9b4919a1c417e917fbc79f0a808e0615cce144d277952b32d6f6f542c3ba182b05aa5a827ea770c39cafe3fad3d50a95b67b4806e996a03c3e190d824da93ebcd642ca322ed185e05e1cc4b3fe11df76c6bf1fa6f3cd6ec7f2c670c77f23f78ccefeba45b886cbb8f606eef09715493b58c1ae1902a100d01cf90fda28560350d50f0fad6cb4b09a1b74e774fb1565afa8a91d1a68d32b958cb552e2aa2b78588f000945ba3c5bf4198c27801ea34cfe0488b6668ef99f39094adda837bc695bc000296d449df48b11c00f965868e8eaf7b040fc7f0f5b703ed0613dd853a0f7596b2f813fa67ececf352c52e3088d3e22debd777b06550f80d3e4568152ca9126b8fb273af8c466ab230a1c7223f8dd265ea2b2b9347cfb64bcabc2c141e5d880c8e0184050e2fdef427e4b66baa3269562174130c64de42095266116c0ab838b46fd5c5e106fa13f3801d33e4d27c64e033c0f3c5673eec8f93a2e4bb82c601100d9e382599fcab16f7ca5497abef7bcbbddfb6bf2b39967bfabb03eb64e89fa06b31096def423a0c45abf3cf27e08940501dad5c58fc20f716252c1fb6dce49f022f8daf082bdf3bc04cbb90952c48f1a4e7059d4df74eb76a6db3edcb6fabfa8477146b801fb8572ab2d474f4dd40c54b3312bdbf9) (by decide +kernel)

private def box41 : ℕ × ℕ := (0x60e000005d00000018380000000000001ff800000c1c000043d00000000000001d10000,0x64c0000060e0000024540000155000002aa000001838000048a800000c1c00003070000)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma ok41 : Closed box41.1 box41.2 :=
  closed (t := decode 0x2c6daeb1c5a518beb67c4bd6c2eafddacb6b5afc940b2ca56c35541763914b31a20fcc846affb07f90e4c1ee376571ac7c31c) (by decide +kernel)

private def box42 : ℕ × ℕ := (0x60e000005d0000002454000000000000155000000c1c000043d00000000000001d10000,0x64c0000060e0000030700000155000002aa000001838000048a800000c1c00003070000)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma ok42 : Closed box42.1 box42.2 :=
  closed (t := decode 0x3379b245df45a6ede413eace3d2770b043d0df00b979758abfcedafc67b4e8cc040c6d733f0f9ba8cfa0f8076c8ef2a83f7180bfe537df9544e5c708cf352adbf6266b32d3b489ded24d9bcbc713aa5b10e3186b02fb38cc05523274611941e6510b5ab95336053877fdea62e5876059a6121368dfcf9562f7615856912f9747e66ee833c9a6cc7ed715e22d781e10b89aa2565a3ba4cd220ef9046577c4bd2c6e03f0eb1a23295a970ad022c3b55a6d2cff1905d92f7aea8a37d8e4f2421f4d05b938e7c47bd8c2b5026c98135edc28ad1c08d4f19fa5f35e3964049eb366d0bcf47e37111a1f69d4659122ac1d0ebcd73e76282553927d79f21c5b61a0bbfda517e2501baab6c00690962a97200e92d02c5598c389c64ba35fc8976998884d7a2b01c75b13c7068cce6f816cb175d0d450d9b9fe0602437ff4) (by decide +kernel)

private def box43 : ℕ × ℕ := (0x60e000005d0000001838000000000000155000000000000043d000000c1c00001d10000,0x64c0000060e0000030700000155000002aa000001838000048a80000183800003070000)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma ok43 : Closed box43.1 box43.2 :=
  closed (t := decode 0x9e751a9728680a396bcf5ca1abb56179e05733f9098d9e77a4fbca223af201c6cefab0a1b26ba764cf99bc1b51ca7b8363b850ee273712914c5dbc8e76540a551464ec4ca7ea3ee6431c2ba8aff36be4d3369066b5e987b3293c31c848d1a8cd426f26c69c3f951704b330320017032eeab6c7afab07aa83488b8b5d88ebe480d16e51af8e7b7c1a9c29505fd1eba3d4b3a19a704f62742b34359e4c2c8912474dc63d794730a2bddbceb24a5bb02468f68ed012cea5635499b590b766371d13d25f69573f63fcea91e0bfaa95829e6ef42ac6d878494861a508046689bfb65633152d54b3a621a1f9c5180138b1484e9ac48a25b55c997b51ab8c47e5af7e3f85afd451a4219499662cd4da31e7fb81ff8505eab401c847a1fc1bc7c66c201ecac0479425d52ed729876d07e7e536973572dd61ad73e133c7138f6c2f1271d687fc9668f68b75b40970dbed3dee76b6c13027baa10685c456252f8d9e00479075ebec75366dc6024f10f3e6cacf71e4a0266152c63eae8c1cfb716095997431ab46f261feb21759db0f4472a8e10d19bce80f9d9d92bc47ab8d0f557e92f2c2e7dce3ed31e5682d368621a4f3aa26789d2a2869ad7ba1f8970d45aced05b8106e0825bbb44c27c2acb17a459cc8287cd15619862df3ccdcf58c68fec65d8d95755ed6930bba114369f861176871a4057801dfa4a4d151a1b649cce44bc950c42ead557a1394f1805ddc4443aee323b5b9c86291767626197a3e4529988272c6d3909c2d78925f32c1aa65de635fd542b595f15ed56a926cf76c804f6c919bbe524284d54669258c66731759fcc440f82492dc3c4c8f4017459666625d8f3b4d97626baa45842538e2dfbdae72e2e9fca008c74dd17d289460b5d0f9ef7f8d573f47b23001fb5115c04f4c1184729ed80c4ab4a0e5e266751186a07fa360ecb332bb98f45cad8770733b75896dd9aa29ffaeeb6c01d6298a6aa8e9b4274e92f4a9aa8ce5e332c28bc3c0d13a7bfbdda13a640879b71f2155f51ef9508533465cc7c719e06287f9a1ddeb3e0d041ece765121294f58d1a073647ded310c50ec603bcb86b93caa3110cbae3e47c7203d64369553dc9e1a073fe2bba555b7ad85d1d0cab4bed2f400620fb85e4f268f55478d7b46e51004cb6f2ac8914faab90366917f96459e47d20ff06db92dfadf652b9f27e8525ba8404315f12f7eff03e567a4b62cdfe1f71d6b57a013d52b9e41e68234370b75fffe52cd53fc8c1427df2052a8260152692df3e41350d4f26b3e8306ca022d539fda2dee855eabd849c341372f1706eaeb2e160e947e679bfd33a2a2907557d29e34384695a64b50c77ac0c6f1ce8da6fb7ddb462f9c63600e35ac1e54e7eacadc00136ad07313489f89a7da288e33ae49aa7a9e460eef1c25c001a8c4b82aa7a09aeec612da611ca008667b50961e71509f729e63929c348ec32ef309afbe239e4f5e0f7576614576dc2d57bd29fe0d59e366183da165f18c2b63680c8a29533ad704fe1fd4d28994ff7ba0d5c10a3986abd17f6ed9957a0b6a2d4950c1fef289869351ca136caa5961a4c74d7dcc80efc59afc75f59d1f293a6e30032fddb3aea33a95ffd0cfd8310d77b35f4ddc75bfcec9bfca18a16db5050cbb76e5afec6898700357571b568383100597e96461c541e707a2c43e03c4de00738657efc60a2b97e2f85f8e06b6c2a0168fc8f7cf5f293f7991a1637ea0b029782c9903a607f5b2eae489987011cb058d9b172a92e43cd81d2479b367b40bf3f7dff93104f9ad6be35bcf94d0eeb72606acf09834511c9e73075216e368654b9ed1bd5234146bca8271f165d333eaffb10f2005dbbade49a19dce7bca21359511a1de1286ed870bcf074c215cdb2d831d3fa026339aeb7a114f091e2d26a4bb9d71ffe2085b435015459ba817c47d33f96bd4810c1128a78b2127f532126ed81a60bff26b8e2dd0fd5bf9f0d7c61747725d1cd5a1d29b827b534ad87beb532af8f758c09ca1e33629682707f3233b0eb6fe4a84e1b74bf871d1edaca382bb2b25dee5cd0ba835285ba7b63e434dcbc29f45a0ef59a9afefb5c21969529f70a58eb80d41844b83af5a96df1121cb66839a0f4c25ccd9e03974bcddb45566e9046cb42a4f36cf919b1ec42614c28caa6b138edf8847d8ec05ccf9aaca3f6e8d3ad7a6f8b5edd6e10f408d1c66bfef79cd16e41029cc25976e70bae1d12a6d62f3737f70d1ea6e724490cffddab2f18de7ad368ec384fe80e48fcafa995ff965ac471cd3056a1a2cedd531e27d1bb012ed88b803207cd5e6db5a4ea71a112812b803dc94613ed67b2a64b1ae8b05bbc6bc8adf1ce780bf065597f3615f3e0986b12fc5283eaf757dbef8c175a3935f458a1bb3f35f4229af9435d0cf1754f52e90cfa2ce248ed6cfbb2a197e470a77b77a30df5d2618e4b631e13a62d95b92cd699e1ae72f9de5e8c6bbb36c7b032eecbec9444ea1bbaf9a201e208b4a399b197e39f93f64eeac4a6d39d6e6545a1819dbfb11c437a0951ebe0b4d08b74d4e8a2a44225a9546bb5a1ab17d24aec662aac4526e6787d9becf1bbdd0422d988a400aaad2633f85b1997357ab4689831a7a40a16941f0196ac3de3a522a4dd344d4899fcb6adcb959a94ef2321ca95d4f9048707375ab117c45f7791077c9902b6e3142335aeccb40d2a661974a1829253d06d703d34eb35b02c256993c127558c64348ef6bf26ad7433be1c36454abe05c1fbd190bcc5677d6405592f480f627d52f30f8be8651256a882e9dc30def3cfcb9eb59de33605e34f32331d16843bc7c3da703390d2c9c502638b023e49d55a7f9f30e5128cf6a16ecf4936f3d6b17d125776a36553327b4eb7977d20276a0a317311a83bc124f5e1fab23fddbaec648c2b1ebbaa6d1f283a66eda21d03af11e1b3eee8f03bd979fd6183593240b43f8a0f726112d56c8ed89268dbd74fdcb41061cff613109c1cb384584b94367d6a30e37faac8459dda216df44fa403785beaa2a4164250c8ab06409c644acd26c279e0402c6feccb68607b5ff8e06259872551eee3288e8a8d94689053461f58d4d2b3347a5234a5ce33d0bcaa7b0cb56ed30ff06db85e9418bd4636adab01c0e645a6438f887f468c8d900f2b6f97711405998ae3dd456e22a151263d96f004e579272ebe1c679362443cefe790a304713c402eb124b6fa0440b4fd9fdc921b6557c55fe52773607aafa2ee96243d9b25532eb37e7b2d8447510aa54530de3c62cc937333b896652dcd0832cbab63a00ba2b0d246fae31c58ce6b786637e809262f9802f75bf8b0980ddc88a7b50ccc03b1a8bfae703a335d829f0663a0953f93582bbee043ca9f86d37346c8145c74d5cf1a2e946edf8eeabe5129aa18be1c13d4a88586dfcde1e767db2135950ef66f1a6933cf4046d7a17b57abbe3a25ece5dd6f2d05b2f1eb09839d8885e5b3289cad0d27367369b8f53d01b1b16412aab9319d8b9dee2decbd0a6db0a5ae65480e9866f33837678ebc990d113c0a88a717339a0bc7ae950b0d312a7c08692b0d52ca3518283720e326a4f12afeb00913afeb0e2a68074dd9e1a824bc8cb98fb7f449e7c07f71c631d4d1c00ac5fdfd4fc4007431113e8911009c4b8ecdda602d4e39aaa83f32b46f6e22a6aa0996c268260da4eafb39f4095dbbaff69e6ee3b44d6c99ae19641cd73c2a427c0ee05aae4bb540ca30f71fd60b64ed93f2fd151c6e9057dc8987c233f02bee63ab5198e7d9ab50cd786be9b362d578f830c5b7807bf07d38eaba2ffd6302d08f52653dc63b97245dd18a9849a4316f233925d8bff6a9fc1ae8cdad6b120f9a9eaefd2ab2cb2feade8ed1d2585b2d5cc62ae00e43769e54fdfdaf7da2f768afd4dd7697bbfb5246e385cbb41844163e1c5ed7dc90deaa15ee1cf9cde56641895660cc0f0e1e13d14d49b8ae946bd3cd1fd34f3d10d29d27d78e083355fd07c64553df4b4903833015ef03cce67eaaceb5b238b357a7e3a87f751155ccbf693f377ea544497a585be05eec76bc7320c1cf74201ae5e2dc05c4e6fea53f54d2270258109cb17b0262eb662b51c4f30b6e7c45185c2b26438d5fb7d795b95aff9d228dfaf47dfcff239e9397d75480079f17f7620b68acabfa230ec06ae240291417c18c1f121c180427d66a6d10b50511237a9e08dc3c4117e866757aa8563c6cd74423e2acef1fc31f002a098425da0e4ce2d436148bec63d1ba03ac6ab42b86fe521dc12bd0bbb1ff212f15174a76d85c3757df385fa578d41f4146c3cd35c210d3444b55abf644f4934ec552d51fdde04ff5072e4575713bd58a95354dd3c2e809737bcd0fe658fe57381de0891086f328b9a92a3b57c08620353993edd0505853089b788bcc0d140b93b90b8b7f66433b721d9f965419dd31598127610d70845026027ac368b132c4a1e3ebdc3df0ccfb901e93f6544860a1fdb7e1d5987bcdcd1635e1f70944d151ef92433278639c787d8ff739f4d3f597d36655d15426589f72216b9c8a27fb442f74e038628c90bdb775abe2c93c73781cee160c32c7e9b91ae5591ff44182ecdff4d1d5bd0e429deea100ba4415ce5fc21cb70bb4ec65a9358edd7d3923de26c5425c29f228b2881985e7a9d653c57797bdbc53ac1698f98d97adbada983e2ae31c806bc9861440305f9caed2ac500dcf8a11ce430a74daaa40e8df818dd1efdb6dbebf28714cda726d7af4818497190965c9ebf8c8bf80710137daf3e0511c115a0c623f812fb8d7c6b661cf61526a7) (by decide +kernel)

private def box44 : ℕ × ℕ := (0x60e000005d0000001838000015500000155000000000000043d00000000000001d10000,0x64c0000060e00000245400001ff800001ff80000060e000048a80000060e000026c0000)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma ok44 : Closed box44.1 box44.2 :=
  closed (t := decode 0x10b2a3d7f2fe2ab736f9cd2f9c86b49e22bd1e4a5e37df7c4e29ba5810a8431256e77f070c4ad87ae2b27d1082e60377e1e0356e0c05f1dc69e9dfd90ebba4a66a1a92f8c2b1af189a82f8313addac508692f16f1ac51f7d5581812d0f8da5d9980fb958bda16b2357de834e0e753729145268a59b7fc90d60c5b199461787169d83873003d517d040bb93b7bb8c79ad94c6fd05338b8359c1f431684bb0174c51f3f56a1d47e946c7cf26ea1c97da15473a81499e515a337802ffca81c39e8f7ebbb3b5230501989825cc5406400f61bdafd669ad61a26b26e41ebd38cf88919a3e01e3988909de48bcce49bbce45d30660d159c483c68a4b9918a7ae9b4b8a9d906857e6d0105963de2dc7133a35aa001a03fdc158be36c1f1590a7ed4e4ea1b5ee9c4e71ef8d0e4901856567682c40e539664c8223fe19b819f6cdc43490d774195d27e9ef64de798cf474e3729241cac60e38019547ccdf1714dc799f97e282c29a93b9105bf73ee4c478a4e82ddb7a34c76b9e69126cfdbeaf2abccec4924be0887533647414c47d20174040756831aef509382449056c0adff4d303577286d4f0800970a50da7bf7cd4095788b5a5cb3cf92ac7be6015a8fe6b0324a8f1b906ffd1dc85df2e7bc7bc8630e941b7d5bbcfc96b63b8f6f2fafbb6cc25484d6166eba2e03a1a820521369c458c488471cfa7ccede1720a835ccd194a1cf4c5aa3e2672037944214d58a98dfb51fd56ed0da6c8e482dae6860583bc8a77f2b0fa3e0130d3712959d0fb032b1c7a3e10d62bea8b41432ffe5a89eeb3c18f8a49859331158900dd770209e5de3fc7a3ad90fdc1ab8922fb2be21ed005e7d4e7ae30451a5178d9ff86fc31d60ced6135fa0378ddb4fc6b097593ac6309a23ae7d28728709e24df915277799189b71616f7c6b795d81880b71de6da335fcade3c7856985f6f4841d39316fa15f3339ddbb3ac35a5f96ec74afc44ca7e174314bbc1dd51b76a0f23b56feba671368a884ae7528db509d40dfcc5a451ad0ef91b68505ead56b14776ee60821f8ba763262c28f6f6dae935a0f9b17978c928187489b2aa9a4bd3b0f39c6ca866acfeb929a48c7c0c725e7a1511f87e07ea88b0f78acadab25161ac7bf0b2f2d831cc6a7bc84ee9d3c09ad97ddb85811195d69f1e4bd01e339237d374a37d1f1662b9822cbcbc77886c22f7ff98290865155e31934536e84695a47b718c82db67b28ce9ed67ce5d8f9282ab116c96c9abe2481666b69cc1cb6de022e11a26d260a1720bc42c2c5faffefc9ff5878649d72d348070381d6c7015fefa0574026e214cd4e4588b1767ac0a0a041e45fbd238b357fee58595a5fb14b519e242b424d3fd50b02f1891839af225079c7b8dd8b6adfa68d240779af85bad06a71796f62997c28901feda5a6d7215c9aaab4dd751ab4f6476ca0cd191253649e09295a22c16d6ad0f3980a084a22e94f11476b43a4f8c9eeccd328ad7fef45d5b39bb2499b84121bd0cddc047dc018320206956c5f281221950ac66e65625dd6d9162e91792b9da01c5fc273e299aa91a5f0726a4d98334f533e33acf2cf5745bbdac47041707aa8b08be0b61a3c5976d5cc682e604f50bf8f022d73a547442879a76e4274a880b834301fa38ef0e8c22cd6a30785bdd1083ccd855135ca55bde79325e0c4757185daa27199f6fe6bf21e17bc62fa48975ce646f1e1a6692d0edbc2d2e83a371df5d8a4e4a239a9bb5f01c3500bed06b3a288acfab5a22117626a1fd9c619e82e023e652c065adf3022e6a032cf298558fc0584c98dd713b637e45d27be3f36adaa50ec05849fdfe00d17c8b612a0fae1fe0df9366834dd2bd220c8d50e978ed6c754398bfe9d692d3cdd46be4d6cebd8e5ba1261373a6be63ea4f2713edd864d135c60327b75c41ad382c492fc3a0e76fbf6872bd2345acb331abf22e554ae389e54b12a4e2fb8a22d2412e8cba7df2debec7ce07c352c675ba280ab13be20d73391f01b600e397dff6546c77813205346694bdab6d4eb73335c38e0930b3e8682be4cce2c533e1750f67e7d6412c7436527df33f41083b6d9021882c89d388f86d3a940c9f11152c9d5feb7f98a625876ebf08fb7a684712cf893d8c66866a1e97c305ae9d3997fd1a84af6603f5c2eaadc94bb0cc4d7fb25b4e4058329008dc79a9d9bd4194f72b962f52bbf95e8dfc8927ec31e0b3affe74d743f971c63632493b3d01bed0cbace5dfc1b6b1d4f9c684cbddd407b93694a0fc5b36e5a18cc3dc32cd832dafc996c6e23f37fba5d1ddce63d96c9d2e871027636c0f5d21d47b92534293e45990a2bac8543f9b1fbf11e034544db89e31bd12633c285e5c96a36d498f0284a935011f1af00af56c5bb8a867743c2c3f3c45d5cd50d5babe4954f9d7ab3101ab7d17f81022257e372924c68e2ee58c9d1310fa185c213d301ac8fec858e07be54114a70b14918000c70a4a4fd584397671096a0138801a14682357d6f2097ebdbd73c77c4ef45901a9a73b5cc1d12cd8c2d88554018516ea0d77860ca88a5dfe7118b10d916034ca34c641162e9fadfac73be28f67719a38965763e4f3c8b8707b286d705efa3c005b401777f6185de66fc33f789ea295e9b2f5d431b49157541b8a50c29ae63c230d8fd0da1f05b6cd3a42f1ccb1920a4596d79ef04ebc217e44d93b058416864938f2008ff7fcdd9e7dd6a732b72ceafd71901a130c385bc6416b241d4790ab2508573bd2d93678a6d67dab4ccbdb9087393a6303b3fa02621616e58cb07579132b305e3fcb49afb442edb4d58731ea2f054e0cce3244fb376fc9633492b3b9d64c5ef7c0b6f2dcb0a8d8b118be6be95e1cc4df6ccfa68a39194903f94cce013bbce96d0f70e698c66effe632f778ede52431168fb0e8f85776567da8603368e1bbe4a6c38e0420c92e6ca3de7fe2181536fc36c5ec46134c963f5ac9f4a4ef2ab60e55bf5e8162d4a84c832bb5954ccf55eacfb75cad52a00e9a8dd82154eac566d07c13881f0940d79be745a25460b44b68dc9c7b021cbec6d075be8a860f72b28f3270d6080b1d8b560ce5fb1c01ee13a4939365aa5261eafa58c10ae23de6d4f544707ea4f149fac1b1503b290541b831194244697e692a071efae77490260baa926aa1080) (by decide +kernel)

private def box45 : ℕ × ℕ := (0x60e000005d000000183800001550000015500000060e000043d00000000000001d10000,0x64c0000060e00000245400001ff800001ff800000c1c000048a80000060e000026c0000)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma ok45 : Closed box45.1 box45.2 :=
  closed (t := decode 0x1256d1166a9c782a867f45915e08d9ab3725fab41f63d46a58b0428359df503f3f8ce2c2d2076d55d99f42ef2221da28e0b9048827fec0e81bc0018335bc37524aaf3fd101f4b15a3f52c25913fb1c9c382c11e7a58e5c36b86191348731cfecea48a3ef3a4b5da5a2cd5c1c38645adb186c7da2d5e04974ba1c0debb8877c44974a43d2557368f742fdea884d847b0ec8ea3a709a5862780b67247ac3b3db3cff9e872a2a28609dadb375e4d31c6f5a161a6f76f67156aa795b3dc7af5e51952897baeb12347a5f2d4bb64c222ea34c0470fc4106712792f539d84699fa430c3a29db8b2d3d1f705ee6044c38a6d3833d02db6d9a976d3bdb42897f5eba0cd7ec8aa065f5e36729a4c5626f37635fc0e1495a37452b11477ee032dfd626098f97b5065b4ff22cf1d7665c56a7f23759bf3d01e5867aed57e4d39aee2b40494d06c1fa8fc881607020992bda403240451fa559b22559ce8b8bdcda287197a50b571666e55b172e856f47a5097640854a26dc7705ad2311942c43d261400b3576f3081d3b41bf00eb4d3b65024da3ac8472be7290267106f7ef2f339d6bdc9ad1af6cef81dda6fdd0f966f87fe3050041ce7bf05d3d0ebbb8538af2a03a46a772bf0eddca743139799b4635108b82ef8c1e30307d70cde6be1014e0f3b97ce183e0e5bfa8caa0f0a5946cc3964c23037800e8caa267b1351156e4133e69a3c55857b59cb9eba125c967038e97d13c02f062cb6363c8921660458b44991474eb6f449dbdf0e605d99ce89bdef3710e2d82bd6588a00c7d0aa66d4f882c297c1564412d229b08b8aa0d003c6cacdaa490402cd967a3404bb1170065142392769a3bcd9c9688b57df60dbceb43045e95e067e71d5c2a5ff00b986edb8634aa6e2562340731bc69c132c87bd3fcdabe415d109264fc05ceefe8ab681520640cd7708eb6f685e768abdc174bf5db503b1b9caba667fc50e065fdab82fc1058787fe708ae20501979915291a7d72180151a560646b4802d1dcf0cc9772875668d31d8488145c388bedcca9238712a76416ee684ecb19bff5219bf91be002978e82a7930be9ef7510cd012a89e0668c273c69c325153a7709d72ec8add07e065572d62a7f1ed9057c41a2bd85e3cae72589d2c17518ada9d678e24e52ba8f268fa3c1b92635c40492bc90d876029a0dfa2e0dca822604e8f2d2bb13a883b3a80469d3822938a9fa2a8a96bf8ea8aba608be7052bb5833d580b5a9d69723ab50a2351c7a6ac0e8aeb2b6375c0f4848d545ffc62de4e3f1ad716b67235024da0353b9338acbe288cabd421f4db71fe9316ba6404a3cb0c64f45ad941f572e1ee99d0c80acffaaaad3bbd747297c0fe5e368a0ef3c5e765d1cafe9e7fecd99fa8d43018cb0523c8760bd914186bb4ca7ef38add0a7149d5c97d758aee802d78d9994ba404413aef159694955fdd1f7f8abeb51049c17ed4356e5f85864281e48a200f7d7f278788c4d47d328decba0c7f90f56b3ee2c1d050db3b3d6ec2f5290a7850f32ca0a3d0d9ce360928559f1e99396d31890e4c218065d1b148f0490e07a708e9a978a3fa6f5e08cadf6f36d13a8a8ceb1b411d475fc3f09ef1336303c249ea8fdc14d2717e340e5b948981b8a046ff48be010f466a941acdc4478f3e474725cf7c926a568c3d55598bfef8752a1767536f53096ba84664ccf12bb7db5cd91aa297f735daa552cc928618b0a55162a2036cd9e453d792baaa028a6026f365d6ea44b6cc1914ff0423cfd78ca6d1da33c5586be9132a5e4291bb8a4b6ffe8eba2d9070cc52fde2cdca89f9c810a0fbd230715c85dff567bc6c0f0114090039e61545f190702358b9b6cbe4ae02a1030499290ffcc1c7a8acc2e915aaf720ee440c7e13ff10526f9b663e9d53fec39fb0d1d192e2e2e86cbb2fdfe9a783d556ac94202b1131981bb956352dc21c609fef3b93734db438707fed2bda993a4e391ba2ca94a364b421419ef77f6efa7d4d9f20e93ae602c7ab8a60759cb072cc8104c32c6c5d4f410c9f80fb8bcf8a99bca658d5d9ff3ede7b985fea5bc3bf5785d3750aaf83b58e3c2ab4781fc9eaf0a8b123a827fc2e24274e1f987383e7653052d51d0281b11b560f1883aed71c3a8de0d1da2eb36a9840febf561f9844555abd8a63f465af935e8b3c6d722f0e14dbbc633553fd46c58fd5725b35a0087ce102f1ca3c295e0e03c34ccafb85438f2b1548cd8d0a8eee28e31309aa7faaa1ca1340518a40d49f30575425c7da6f9733dcef80571d9ca32cc2af3bfceff0338dc1c6f881b019d17290bc1ddb946590fbcbcf2d2314dfa7c986a9c73df76a489b7e398f01a41e4a24cbe6077fa337d7345f1019a632da5105b788b6a91349439e542a9d4ac6b013c15dccb2efdd974f72c7dbdf979310e225675e035cd954d1f11ca9b0e8cce6923ee2c1db991184bc571696bf62a09c727283eb85156beba778ff61670a7e9acfd162f0dcee8c050743c1b61e8c32222dff766c8d7d4f8afa398e654aa636559c424692af34c3834245a6ab51925ce59e3dec244d35a7842c063e884629e214194ad6be6caa71df0e6e4c526bde9f4576685ef1ab52ea0a006c25fe9f875eb98a09d57759f636ac60e7b05babd4c49717f726fc008ac7182eee0ba5228b38a688cb35eb1270a2c805c93a127cfb9bb515879b765132e2c1966f91b1c90401c279adea8419232e48202f7f4239ec455fba837c704bb64791101c4c4475539d89365f5f6793e7cdfae41289373435099b65fb22d90726569ebc45dbea5caed5dad58919f2d905696bf55bbe5f4c3a24d35eeebcd3b05d3884d683478d1c60c2ec973401cb99800109cda299ef6db99312885cdcb792af828594b90d0eafdde4037fa54065f39292c9a6c7b93a77aa12d8c5e1e849b45bd68f7b8c10eb299905a675a2cb13b3148606d71174f5fd92344e413d49e2313465d57422a99c88f794d653d70e74287d4a452ad5b6d7066416bdf451c8c72cef316721eecdb07eeddce1b11386fe28b6a304e7490ac542680f7c931482545ab1ef66692fb3d0e16cdf8ac7468b0458146cfe22b80df64011d066312ef44418e8c749ea344db610771e38544887a8538ee9ff354da8e741034a0a5be97b5e4895544d7832e4fb18b2a58174737a32f37b74b405444adf7841e71b2abef42345538ad2c375c74baf7eabbefcdbce83da9dee734de292530d24b76e600ea2f1264187c2fb88ee45a86c2f5a9d47e5f8b6b0dab712a631e6d5ca6ecac2809f) (by decide +kernel)

private def box46 : ℕ × ℕ := (0x60e000005d0000001838000015500000155000000000000043d00000060e00001d10000,0x64c0000060e00000245400001ff800001ff800000c1c000048a800000c1c000026c0000)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma ok46 : Closed box46.1 box46.2 :=
  closed (t := decode 0x282e77dd621b822ff8ed9355b48906e4a7f668db9350d6719f0a953a3b921c014f3e8f3ad2d5641e01548ddfe6696f18a6cb9c013be9fc6ff36e349cc061c58c3551e066736ce9fd1317f47aa4c663703c1de807ee2958c28e8fd180a54b07436e3b3550e589349e4249b6f31cceef5ef65d0909696f6d67c97a5d68bd1f5fd5980b2c1576637ff62745cea89c4fdb2a2ebfea70185f801e600d9bdd68fde7ce58321b92a9779feffdb2252ebf32c7b11ee3fad3fc8cab2b2ac523a0f95bff592d06a312292ce9ca423487bc2864b63d26914482af04f16631b163c65a118a458d31d129d288e2778bb229db9fb921de66c56ca7671fd893bcc10be00738c753e3f70f19c28ae1ccefed14003592bdaf0561bafe488887d34ec6e71ef258b9bd5288974f1f7bb4dd45c02fd6aeaa9857ddba390e9889758e7cda71b15d99b534a3581f5655b7f35cd90afe6be8e2af6a5a7deb873480768b3e7e3ea8dfe918b853181dc13f33bda54a841fcd8dd7e42721047959f1a4a498659cbf0d44a1363f36a31212d590cd4a2bd7825fc67eec2a00977d29c7b2ca261b3709f3d8d5e7d70912b51b74b878aceabed20ba0fb59c11187af0054528dedc3832c26e6500e43bf65380ddbdd23e9a335e002e5606fb9afc098fac840d59104a8c15b166831137a12f15bfce56fea44d28febd577afcc4ca670096b48a512ed1a8dcda13b76498855b563f07122263303d6887f15a483b9c387acc7232231c825c64d0aa11fb66ddba71e0feb007bbe03dd473505bde6c390e8dbec2167a8c2c4af7e78842e68e8111c205d01dab348adb2fb1f290dec2cd1b31caebf0f63f3e2dd15cf219f777c96b1647edd19bf81cfd16910efd39963040b3dfd70fdf67cc708e75bfec0fcac3fa75061a6b073fa92cd8d4a54c8fa84f01e3f2276d91d172ef97f80d9f6b5336adae505306656ac1eaf0418c0f6ad83cf68d686e618921d0a2fae4c010c48f58f14db362144a7cac1f7f8778e60b1179318ac30bf3ac75bdee0234498ac2a6b57b7b32daca68450d875d8d7b07d6a0df3545afa741df175fcbba324d7f760e3b19f6f5d16165e03e82b44c6f6cd29bcbc170f33879bce0079be0eacdf0e88f49ace61c5e52c3d550c9537b0b2e1efaac258e9b41fe90ca76864aef075f1269410cf7a80cdda3f91afb1ee65ece880d95c8b563b509434182cd9af14c4dafff52c5da48f0029d32a88be9198fd9dd03e7690c507cd783cad51724658e76a9b769c509d22519c9690810b3639813f13c3216d4eb8be35596d04e0f3ac14d9ff762912645f18a1b754ac6ab64d3f17a3b3fe33a1104a0bf9c665f6f1c75da9ef8173fcd765e6d28350ba41a077aeb2050b98e0b1046aa512f0a3b68427c445203257ae159d77dcf0dea6bf279f2b3f2dc61a05cb424e6031626dac98c85b4f27fc464b892335fde2537a37b9a51c9c3eda3e302f42cd465f90eac80802e462b8ddf4fcec8ee4eba01c383b2aa4e19c74f5b44ba4169dfb9a4cd859effd37d6da4d797dc6dd2d03d018ef6bfd73a67cdb99162b637375983417c3a990510a02d676a3740a0819a09c593cfd934ba2b6095303dc935e33328a54f38d4aa8546938cdd1c9c95a3a589fbf175d8c9d4427040f851d102c1b7136a0b99aa81daf4ba09d9c3591527defb1df6030b4def2ab12ab70dd6a73949bf39b6fcbd11db43c7d4ad18af2ca4a2606223176e8f6520aee78b317d64ca2f92678751ee56da29d5869badf0eb5842be68f92004d6789ccea5cbaf622fe4b287225087852a2ab459094908489c9c10b586950c8d3fba026971995ada041271824c0f8cb92a5c4a7123e2ea7513259a862e1f4fc6497b98fe44f02d36fc7028876c4dc6dc0ee1c8e74085e92716bf41518b2664faf5dbaab5e9a4560b27dfc84f9bb5e1a13ed6bb0b8ee811d16d4264ad63181228cbb5dca0aadadd99a0e5a8ab36ad786eacf073ea4f6068954c11873c800cd8b30fe4a77e6dae56e8b4832b978e40c7b1765000da39f0d8dd12a860e23ed2d71f1be6f97685461cdf26cd15409d9556cde8d493d5f21714abfc288ada7a3c6be989261922530ffd20fad4ed910dfacaa1e64dea5a8581b045f0149e34b48dae6481dd31da3395694f777e3e4a48ebde1e4075bfcd9bd244cdb87ff58848c8ba2cf9a3e91bfe28c3cd64207d2f6b05b2583b395e37aa698f92375944aeec580a035bfac9bd9cf7438a30e53199121a745e856fde391cd4a48166430b92312df488c05caaa6e9dac995dc1cc372b6ed7564cda2d6393390a5beaa8c6a713b674ef41a94629f3d589b4696b227f98c5c175e3602512b96b1b070dbf64e0f9fbd209fd57e09d9dc27fb01f8e1636a03288028040e15583c1ee8948f1214885e059204b388eeaa295aa94e3d9d06e741150be7db46bf39f374645527129e91dc666d55672a1022c07ec5df64b434b091e4e65db771245e03c7021ef8d95c4c50822961e3702d16b554b623603b5b817430259698b9a39ec334a745d589c99428c0340088d0b22526010bc010375cd1c56bb037d4245987cfcb7b34de4d42d2eeadda0a0b95c54d44831005a4df65e6cf8d5dc3bcd662c043e7d991a700bb52b91aa6783f4910c74042577e6f7110fb86879873460cd017e01097cc778b766330a04fa9e907f7fb7dfaa4d4e5ca6a6dcfbe23eae85001e2a56882e55cf40210a49c698f03842366624a356bf739d469fdb169e39f897afbf081b8933367de8d2eb2abd43065776c482329656ef3c15d3de4ce674cc1958e45e05f2cf54731150861c57b64bf685efbfa5088a8b3b37a3e1a1af309e804ac0f9f60c34dfa7d71aa8d5d1ce8cd16f59c83c85a4411febaae56b8cd80707b2ca59a2ff6423d474b64574f25c6c7698594e01db19e5cbf7dbd491ab808a7858350c259b079eaa08cecd4945f19d0c5d1ed14782525d1013c46f5245823372880017f08d19e2180ddd59b63f3ed9e628bf809dcb099e7f19c897247110de3f9d14d1c85fec1d17e2217a8c40d15905f28e8ad76b8f8c80e1afe9b17d190e42687471b9add2ad9020026309d59196da3dfaa7f8ed20bf465c547ec2f399fc79ef67850b7281dfd0733c6cc4cc0f997c01adaf77b833f67a20e9171a749b0df255b2169fc92594c448746fa088fc77f37e217778af10804008c1ec3a52ce26bd6ec) (by decide +kernel)

private def box47 : ℕ × ℕ := (0x60e000005d0000001838000015500000155000000000000043d000000000000026c0000,0x64c0000060e00000245400001ff800001ff800000c1c000048a800000c1c00003070000)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma ok47 : Closed box47.1 box47.2 :=
  closed (t := decode 0xcb2542ecb6424ac6d049685827c2d113d84efb451bfe1269cf39bddd87288d22fd23b8f70ed13bd33c606312abee331667b087f60ff202421cb315053163222c36a5292125dbcffd5881700bf22c57904e17e7a21b8e8e7a92dfe9a6f4dddde054837235ce82b5b49fb34bf9a21abae884b16e907f76186ef573cf8def6e6bfc0b7c77de8fc7acc8e200b846fa15f60915c9116071b8e9c3394f20766c0896f28e346754b6832120775ccc0a3219a4b7affaa1d6183ea6f1281624a9f3470ac446ae4444ccb5700736e70455334a48393c29818e26659547a9fbc73baac83df41fdede38e4e3e9c7d9ae0583bd551a) (by decide +kernel)

private def box48 : ℕ × ℕ := (0x60e000005d00000018380000155000001ff800000000000043d00000000000001d10000,0x64c0000060e00000245400002aa000002aa000000c1c000048a800000c1c00003070000)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma ok48 : Closed box48.1 box48.2 :=
  closed (t := decode 0x64051aa6ad8c0d46bb8281a2f46d7278d17041e492a30a5a1b40443021ce84219aa502374d6d881373d2ad63dc3eec51bde32af909d019c239c9f31ffb881808d1c1c4963d955171566e27898dccbe3e635af725f1e5a090dc6c26966e63feb36eca2ed1e12d529a6a069f60b0ec118f5b5178043ba5e917fc7ad55bfed0ddc3057dcb999d56ea0962ee33930ad1fbaa22edcd38416d8c434d3e0ba7281231e) (by decide +kernel)

private def box49 : ℕ × ℕ := (0x60e000005d0000002454000015500000155000000000000043d00000000000001d10000,0x64c0000060e00000307000002aa000002aa000000c1c000048a800000c1c00003070000)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma ok49 : Closed box49.1 box49.2 :=
  closed (t := decode 0x20e95b919ef92bc1fd0c511326ae1923ac40930e030b54bd7ff6) (by decide +kernel)

private def box50 : ℕ × ℕ := (0x60e000005d0000001838000015500000155000000c1c000043d00000000000001d10000,0x64c0000060e00000307000002aa000002aa000001838000048a800000c1c00003070000)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma ok50 : Closed box50.1 box50.2 :=
  closed (t := decode 0x1fc33a439c694ea0319af5e427bc2fba59b0b587f8ed4109dcae54bd27de835b78bbdb60642b2bc163f9d9a8471b7a5db942ef0040f51fbd14dc1180469bea8d9dcc07e63164fe19e54586dc5915a87c63d8eae9f832265f0fcb3fb44119942964fe73461b194d59f7d7655ba70f9217acaa77b9c7550935c533103a571e155e1b81cfde2b3e238d8375d6eba62568d7a0f460fbb48eb3ef72fbcb287475de119ea33e3cdbea256dec02ce8984922fda5236219ac796689c82a4be30dd7d18b4871eb360c4c894546c89c133d203803b8c676cf0ba4b49366f5c068c3661abd1fb8d33617518ab651b698b7925e7554164d10d0e392a859cfc512f50df9afd01a6fa9ab9f27a65e1a63bb81c293029bea4d440bd3f348d9c4306dacf5cd8b110c54a8ce37876e4397658e3cafe22c2667ade3b95ee18b27cd93e4e8eb97b5b3b9f2e0fb3d422bb151d34e6f111212cfa93c3ebe33c5d59f09d157545431e41b9831eb1fcb70ba4d267a1b76cba18cfd6ef20d3f101751ed5574fcfc80e43057decc9c9c95fa3737f75e91a17cd8e443e2a62a21275ba2a73eea3404f87c987bc327c6af581d45a6a034f8c8ff1cd3bd3624f47ceb2a50e4c9615295e66c532391adb16aa60a540477ec753dce39172ef3d54147b68a8bb3772eed2aadb5482c95f9adfac5cdde833cd5f4fe2e7d7db63f7b0c6cb47788d2b88b5be0fe155ee30200bc953c1e044ff3596e66c67be8a685158ddb5c245a5622213bf9039a3dfcb7c05a4585d9596c14ec09f122ded19b8051c561f74f6bfd5e1a0306a85e05b25564bf82fc10c23bbf44c73f79e0252d978fd77fd77e85c9e5b09b05d887e68d5d9a63dfc45276a6791ce27114c6c97922886d7b6e621c27da0ffd466b915efb545f0f135c96c134be8fd7f14a00a9e70119aa868e07e6bf014159f5a304bc999e93d66ee7cde12c0dad08f3ba01a0bc945e9ca00a15d1b9723d820c6245764c8c3e1714bf89285195dc2331b74f3874f2fdf94ab1002fc9) (by decide +kernel)

private def box51 : ℕ × ℕ := (0x60e000005d0000001838000015500000155000000000000043d000000c1c00001d10000,0x64c0000060e00000307000002aa000002aa000001838000048a80000183800003070000)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma ok51 : Closed box51.1 box51.2 :=
  closed (t := decode 0x91129ae6ad0754e80caacab1c36d62ce23c0680ccb15e2e805bf47d1c573ae38dcca68102fea5a3bfa03f9c8124ba44914341c2986e12f5fd8b565dc26da8fc112dc3c3f2f652b6f7896aa0ae79b920d0fd9b026212d3bd841b91b2a709bdc7ca6d0b179384c44a3daff3d85be35cb54881ce17b8842b31cad361b72d42655db75261e9e44731da1830c545e6c28cb43f3e547ebfa5dec22c1e5c21e44236a8fdbc0e690ecd005d34b0aabd28db103838db8140981f3c31abc66365cfb106746a00f765abc8ba9ad16e852772cf67e526052fa4df24c565657e5f4bf2bc45ddb7b27c7d8e5f5fcf85e3fae0e4db338f75aac6865a9b2792965b04ecc2644ec526816fec2ac4b9e0e556ddac824bde2ac11d65fd94c648d680a62109bb26bf668a57cadd0e3f8797d9e5fc815) (by decide +kernel)

private def box52 : ℕ × ℕ := (0x60e000005d0000000000000000000000000000001838000043d00000000000001d10000,0x64c0000060e00000183800002aa00000155000003070000048a80000183800003070000)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma ok52 : Closed box52.1 box52.2 :=
  closed (t := decode 0x148b147dd0a318b617ee54cdb9c07f7d112b24ece88c1cbd51a98940271efff46b94cc426ca5dde4bbd569ba0e309b0717a1a5923ece8eb464e000b975d35ef750353011832ec454c430ef77ae1ab5aecb759fac32a75e8037ee03211a9c2e3f3b946bff91b3d5dd62633fa2bfd934781a7880f5e4e7f0623b8741e3d28974f292861389ffc433b540e8756fd534a1915f5d3657bb544e126b13eb4105a08cf560858eae56464176b9d8d1e6bb6c8256881ab70026878acf3ca4af0e599a0399b404da77c3303417b3192406e3153f5da7309057eb032c244d74b3dd5bb6c0ddfc60f21392a4f285e287fce12fdeac2b942ff4307043ff4546f6cf89dbbd9dc651dfea8fe5ed6db0364924d1fda8c0ff766a18f094668c7b857bd29ad8d3256b373b82b656c3a191fc82a93bebca8bce3f680ea0aa06981c21e2ce7d7ec6c1dd9d3b3d5def1b92a0b3d356d5f29e887c0b05e72fd73fa20b133c497175d86025b8267cf26228ca2da3ffc571fa03878071643a24d889ac39cc5eba3bef75ee47f9a935160085d141153830db6838c9346c880da92272eaaef8ba3f452813f6be36e36e2d6a05b083cdc360c1ffb3204e38c5c3fc533c1e362ab0ccba9df38875168f42cfb1fe69572fe7b2a38b2a716b010ddd3a153e4bd35e686b460a3f0f7a7c52110b3ae94dc85246721f4c2a95c936b101f610456b6e8a83f19a126c3a22de4439c25efdbd862dfd014e90755ada9dab167d73b0882ee4fe57a27be549ebb2557ba474b04cb492034f9edb56bfc10ce1cf4ca4e67b0df4f9f626a8a94748ee05194244ad9e59e656061a112b57f836c4abbc6781eb92f98b482830076b8ae2cd13dfe520d49d65f1b34a73ca87e39335098ad8e76bb14fce3db470ab9f63d0ab98d4267219585fb37e8c746f41d8d58508432a60e199c3f3702a3e7a472f373f80eced2f9d396166461dc0e3ace3ccf890d116f5267600f667e703aed523d6fc8bbed64e2f3c4d29628292d73066de64d3575c0082a73d46dfd1122399d0df071a0613fdc44ce636fb3c8717ede86eda576bcf3bd3b025efb6b7d95c6de5f3f52c517984889351bb6e3961d4416178f70cf720c79163ec30aa09b5d4e70ebf3bee48bdbb1892adaa7a72da83586b339ea7aac5afc0075f6b91a90351fa34a9b1e874c4c53476a632820c3fd486521e9fd9b176049499fe90d3878efbd37729b1595234deaa011fc99e30540554a2bad7d6c275e9deb3059be6e625c9f0806fd8038f84a50cebdd9af9e3c1ab8439c78febe5c497bef0ad0f925e93b13dffdcbe47438331851c1b193ef85b1f34ab12a74a31164e1e5ff7ef56ae038e65ea8804cbeff5295db9593590f20e2ded9bfc793f6ead8e77dac79ab7b17a6e1b691523d74d2231f3421b2b8384464580c15bc73b6b08d0e3433f31f33a53ed5d2afef30af06fd8230ee81565afaccae6b44a39c0eabb8e3aea40eb192a52c956a79662640d841c5052bd465791739d81a8d6180629a4b8a9c5a458d041807bbb4d484bf027835868a38ab7e8e03ccf5578d1289f7c7612335ac02633f5915aadc6f7ac4fa4c6c87113e0abdcabf81592d3c338aabebbc8664c12b4b31e554c5f6bca8f2bcd7b3b09e4495155da1302bf1507fc491d6d44f50baa9467d4b2cb71207f51e9d70872307549dc24113bad1222b3b5f9ec1bbc93b43f444c2f1c6457fd43e40831d4f4980f82d837694d69cd39b0240205ed4cd6cc494466a5f4ae3b92f64ca7cddc29b5bac4771e2c6606a43daa9614ab233cb43d414fd5ff8b077bc265ce06deb970e3704d46ce767a95431d0907f323f2591bb1ab891427c9f543495e0e06b53939cb55504785afce4733d7e96caee50069aee3da2bf994d156d2096ac2eb8c8399cfe5ae11d718cef35dcafba7c815e829087683a5ffccb08d2d87daa4f79d9b8b4ed0d2f938683ea0c135d505e96b138e511f4df17e0e4f93cd7ecc2e1009a00ac99519804076be12f3d321d55cc7b5cb04e6cf41fe6662d0c0a8737cf8c3a45b800993222bb90281a0cc74ab978501500df5b11a8b317596fcf5dae7e1b9144cd87f0c1cfc4f91b665676f66b0e58968302cd1832d4c8e9dbfed4e5e2a59d225817ff3270a9ecd1a8cf9f6c3f20d6c980ce351348b6043f33546a2db3447496f872104054f3b310fac6470a5716f9a4827fa798002ada45ebe83a4e584846c54c1067716eabeb3255c228f7b570b7fe432b6c421e8d7f955eb9eab8eebcfcbded3ec9ca9700946b2298949d57f4355fa9a0a3467b57ec107d15345d5aa6c75053ee295197c0f60858c4f09428152a315f452d0bd479791857fcfe84044c25c707a5333a9b3dfef7d973765f5878aa2d381ba94ceaf6aac408924ef8a28cc065a612b039b0cd94badab736d28907e777b2444455ffa55d7ff1219f11fe95701a382a884207b4bba6add7b40d0108b729633f83e7dee3b68bc7b967d07dd012b92675e90695e434d331a0b1dfe115e117615da8e47f263b82f9b498160523564168e879bb0a4351053f9e9a5c91320d97d759d85fe61e6d0b19a700142fdeb3d6bcb04ff21773d1cbfcbcab03faa487c77cca35409c60fec5993a84b81ee45b16db40e247717a1afabc76ae17c9e6f76de417664e9480f563fb43bcc4f2ff632011f4455575906515909944713c2ea289aa4fc1a9d3e4635eb075ed29d92790ba62722806a0142edd8f4e57b257fc5c642b526fd16dbd764edd1597eaf1025d7287df3a6af5932ee2fc02698569add1c4e5597adf4dc6c2e9f6dcc4d90f0438149d188a536ef9dac02164d597a124fb5ac54a425227adf35b72f2b9ca14d092b0c5825f013196a071f7d33f727b821aa996c43fb4a2658fb7a5a4b8a6a46a81583902a16fc63edd450eb14f3c4f6487e0970571bc21c3ca042a948f4fa9826e4f2f33a2e16e53895ab6d1205ee9fbbcdaa5c2f634a94e86b08cf50e26cc146270331609066cf67348614a12b65db6db83db320d0319c7558288ac6c4a902b07d3e4f1f46043f19f913ca410ecebbabc4a124eb78c2961e2ceaba9360e0c3a6c48c63f59c5e27a9fcc093bc7db76e5ab1823edd22e77c560edd8d8d54e1857bab42c27d5b8e588b85b7e693fef814bdff087426b66f471fb4cd1bb3f42f3fd52913521b22d05eaff92326c9dc10cf4d4d59a49a0865c4fe2bbd8b18fb6c979ba271f8e8c08e5d03842c9647c9bfe0fbfb97b402997d2fc82dd807062897addc8d0ea178a6a46c75b46d5ea93b122dc84e534d47bd272ad150c55909ee6f7740fe512636c6a55716fd4255136f3c38124fc78ae53c928b7f9b719b82b2a4b4180d758c275247329b80fb921a5047ec4d45133da07239847a2980fd070f76f5706b8d507b8e65ed4eca4852dba6bc8d0a0b4eef25c18c5b02b8bdfd2f2da5b80b591a203f6f78cf818f578d63c68063343bec9fe5650917db21bb11f6f5f06fe5f96257df33bd959462b1863d26114c88c1c9c2c4e1da46346cac3a1c446a0b691db8edbfbec460c746e9b64db7ee701e70c6e6221357cef5aefa96fc9e3d28e4977dd4a89673eea19b6d886b5256b8bcc737b85bf9dec491f5c298326723e127ac850a70faaf7a5abad37bb4ba757fb9a46ca29a1c66f457d2c7bd572a39f686c6e6c329558cbbce878d49bd79828d23362f2df81570e07d333c9bacf5249d0695cceafc11a5e37bab387eca0f6ae78dfd779cd00a47a30832a78e64261787aca375fd05822a16b33bae469d74ff52d9647632b3474860703f1d29ca0bfdd0e4d4e0bc21c065456c71efe41cf672c1f6237ade5b17adf1c92aee84543ded15bcacb673f912c8035fefda8dfd2ea395e4b36abe8e4089db0246ce1ed42152a3759f16ff0fd781e33e8ce77c7431d03adbdb1e808391dceb9593aefbd96552cbaa6b7de7ef02bce509e5f40c0ae8be3f7afc62bde1ec263cfb082c53a9675b11dea2962099cff7586ab9ea5d7f6770a794dfb8f1beee1d43b6ffabc1c86c89bc766b998c4568b96d24269bca64ee41428e1d281ad02791a678627a99cf6a4347d2ebf62bcd5bca3782035ed3fd89e327b4c3e6dac2b58162db0d3f7af76cc82e0ab85f0e867b420e1324e98e03b09997cfc4b23afa132bc3d25b67f7ba91f1993d81066d293b2ee5a5d6805397877bc66c7da23a4a66e048ad62e8f3e8304368c0c13d8472edbe2e5534079b5e37bbe09a28e1c97b11ba13ce70c95da685f212e7d88c2b7fcfc18dd70e5d51401f11da02ddb777018760d6fe86541212778b06e88dcd2910828238b14c89e9be38ba00b73ff9af0ad315c401e6853bab01e8013531a3f143ba45434ca1c5758a2fab4e4fcafd312a3f6bfd98e10bdfedd28026eee484f22337c148efc4bab28bdb71637903d5cd1e64bbf39195933bf574808ab55b8511efe2a31c68de06249a4a8cfff0cb9b8d3e6cdeee36fe08a71054900e10373028bca1d4ccead35bbc055b1c836d0d44cc8447c7c542af337d99c5e368043499f09b7373559d1077e2b9e1e9e66866e73e3828db2c7f7bebcbe94d730ab4d7b49499a8e45b4209a0e324572b20bf53e96bed4df5dfdc6671fface7f9ea404bc94008aa99a21d176070a8cdde21794958e8b1db3488994f303512f25ea875d88) (by decide +kernel)

private def box53 : ℕ × ℕ := (0x60e000005d0000000000000000000000155000001838000043d00000000000001d10000,0x64c0000060e00000183800002aa000002aa000003070000048a80000183800003070000)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma ok53 : Closed box53.1 box53.2 :=
  closed (t := decode 0x7fcf981ed58b2ea711a13bfb863172b132a42b0c850dafff74fd0954e520ddf23466baacddf75ac613d723714ea7eec656cfa734709b1024c416c61f96606d70fd67111d78d663771c459309118d7c8e79b5204ffc4fba99893d122f67873a0a66d988787453f5f0da7582ba2fe074b93acb527028863d28a6c7735ec2fbb03b82de1112d46c09b38dbd395af69f8a3ecba092263fb9723ca1897127984f2e3119dcdb437af7c5e0aab070c1992a8a54ff7106517fb41dca37875e4128824028015a7b3186805f1bece5436c5a16c9c004c95eeb4b8e930e833db93383541e8126447aaed60c033630be8c64b247d88069c36c9b7b8bdbd0da218aee12445401ea3834492faa096dcfc4f5b8d5df94be8920474955b1f2e79a83112f896b6f8c07824cefbff35daf2b8f6a9e476d3460b96e9d4f3e35320e7ac93df08e5f505dcd86b4e457a4f0e41fe7028c88e0bb464b42e7745e933422c743d2959b0c239d1a01b2a564b2f6a8997ccb9e86d45800262e253b4910a4c0af81abf9300f03046533e5f2d0a3af47d43f34768f440a34f73fb4278a66b72846a01094f512ad6fa2d24bf02f07c65dff4d4fba1f554139a2dbef5d2b8d683a061000c33be100f2ee7662e866ae2c2d5566f6476045b7644b2c8f3a2cff9a0ad937197c5db64645cd93933602b4edff8136a05fcaf9deb33864ca4213d8ae9c277fabd502116c24df3f7f5b43e612f5ffc9c1cfa95b8cc5470b644a5c745c5c0cacd84dea131318173e7ed15c4c94c9a2d0b74771a69fb7483f88c7d6ddcd74d778e470d21e8f68a388053c1152ed2f09d930fc2c7a7d70ac5e5348a14b4c2d749ffef4eaadcfb5b09d71367c6ce9c23b7cbb1de3e3d5583565060153c4f67c503b9ac54a58ae139b2d1fe5261621441d590c03d02e00a49fb620ad454e0a6ed06ecfa7d4b3e95f338f940246401d40eb5942862dcf2403897a1a275205819e7530ad02129c533c63afde35122f79f0a88a10d01f360c115011d0485c9bae38a1d16a6a9f5dec845e1488d3e08ccd3c03b56712655d8422b07cf826f0ba625902c4713ad3238d0ba1b792fb4c7c7fa45eb52498976a94cac33ca0498045979ea3820c8467f96ed5d59f8b87aa2f2b3e67ee70e88ae610b1b75b9aea1c1c3bbf2e46f279f126412980c950a08ce099e808aec96725531b55620cdbae405e3082b1073ca3f983a3cc8394ced3d5f28116022a44d8e75e25d155d976612b20d27f60d2b779c515bc5bc3e452c58242ab8c023e276c0ea4e96c92020c13aa4f6dc7d8ec11d60a44545b759bfa0d0d0400eebb4d8c0fbd818fad8dea644cdd5e8698f1f5a69d8b0833d238d44e5f382b432f999ee8ab2068a1fa7dc9d93cb1fe93b08212ff3f976c8710bfcec74ca43adb9566a61df7728e8e9c1d674d68e1f99375fdc38c0ae002b2522a74d58f94dcaf27dc9a3dbe56d0c87d51813be64654988629bee2728235f151c66b699b1a696aa4a62a1535c29ce3af37b7c63f0b0ec981cfb2042bc7ed595d8357017309ca3cdb8ce32f2968feefc4e3971fef8439149d4737e28a70f4df6899905f2e431852b603fe77444d16a4e215fdc0a632bb603230cd4bdd1e4053ec5c33554c66f01a522081b3a4a609d7055bd34ef3401cfe5e9cb998e6270c3ba9a52f9f6035010e05e91394e39061eb742dea7a95248e6d2e3fe1b05d53009aeb60becad74ecc4a31d40d750299ddf09bdb3d6a57a0bf14f888964d0e747d817a0be28746aa2041ac90d2558e57815c98a55c0d5b7e4480574d89efc478f1e38b6cfa614114226e89239efa5d97c8be01c88447637f8193b9935225415d032a772f5736196b50892826ebb2736235a8a6d489bf412c4ace6ac9857de804c01079130abc84a841600599e63b38752bf12cd6ab0c6f55b994d6a18f0fe99bc33c6c09d62e8497421b7bb1e29333ec2bcf4aeb105a0e1b7ad7977025c0b18b655cc7a71ec39adbd0a2ad0e28d97e01b55e40fbcb35d4f2734727bd4c10373e6365e49f9bbafb453c50d4ba78bb560232589d12ce80ff3b89d13744ee5e85684cf0732164ff4c0edce1f99ab1df812d551bc6941ca93cd3573c5840778bf5e3f63d2db541237f3bba42ae01372ff1fd6329efacc045ef57bad992702e751f403028c3fafab15b06638c50df7ee88ea953679cf19acafdc54bfde0c97fe68749907f1cf24c30ab8e7dca9021f8389ef6) (by decide +kernel)

private def box54 : ℕ × ℕ := (0x60e000005d0000001838000000000000000000001838000043d00000000000001d10000,0x64c0000060e00000307000002aa000002aa000003070000048a80000183800003070000)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma ok54 : Closed box54.1 box54.2 :=
  closed (t := decode 0x9f373e6ad4444d623548d12de56470b9831ec9ad3100f37008951ab9fc6d874d51be6f1ebf1fe3426833cdf5a012adbc0c89061dc1fce6dca1dfe9ebc9549ed9804a8c0e5402b3c869aaed5f69fbadd01fd7f35042b059a7f51d8e7aba92cca364d5e4e23709a2e12c59b3d92855b492edcb81a92b09ce7ad3b3e531cb8f0f683208a7b90bfca57999de70955e48bf3c286b65e772277052b79d78a68dfd488b16209ab42929d316598ec7455a9b4fdde212c567a3a61a89aab67dd5750afa9f9aee328afa03943e2437138bfb40256109c6c36598a8c9ab34bc93596832c77b937e822fef7fdbaf197f826ff3948fa893695b446371fc2fefb61c2dd9e7e73511899efc06fa1de4f2b79e89b12712cadb9facba2bfe76497ff21b39068fc56dd467e477ea4e8291d146e4dadaca4dc87c074c84fe1296ef71cbdafeef2a7febcb33b3ac56aa3853e9ac33c34f05265b50c0d36f21421464fa1b13ddc285c0e5ecffb40d14b3532165a882f2e9d0f012c0aabda13460ef0c7199e7c7af568d35461b738ced15fcdb2b7ba093a46c79fa7ed2a91a6eeceadcfcb0e8192d0a75960d65119a8ecfef95a50c041182f7c7e0d0564e839bf9c11376e821f678facb819d9bea416eb53f04b9e26532285dc48e270bc04d2cc5a736691cb4dca0c89aa827e9cf66e596b59dbc85b308f707307290be256f6b4721ca41e5c9c10164629b7cb898fd63bbae63a7316466634828dff09bad9c6fb3d5d15a60963d4e3a89d9ace463a0c1b14d932cadbaa0fca883b48dc16d446fad6fe428bad7a7f793b6e141ff3148fbab6972bbf0ce03cb2af95397404858d71f5e6ef8debce99df74f03c5f7fc24e66480cef73fbbe9b2b7df0901f3327bdb5c35bb39195c1b68900f2895e34c367b20a881631a515b36a935ca61f25df1ecd94249e2c6b001c25348bb7ef4f821000737f53e982bfc77409c390275b53afa7c81ad1241a7c0c54bb2008edaca156ec36e0be1cb64554e54ad1a22bb1b472a4f69a3a324f8b28e866866597d5698360a326b58acd8268afec47ca091ade0563f0e495ff1ff1c88c35acb1a07f32c20a15f3c665eb1938c61243fee95b2d62e8806a73c79663ec1073e2669e76fab082c638772f294291160056583a1da11a1d6e132eed1251c246f62678ab0180eb403246c07afc05f6139f64f399b9b051f647cc482e07b776c53286d8929e02d2fb8a6e048720c2054d6347355e9f3c0cedd25c1966a7c24011aa4c54cf935ed62e9615e5593aaac1bfa85da59af0a188d8284881459064460f37ffdaa70a99e0c1dccabd33983224f077b93a86c51a6a536a502b48b61149fd759bbe6b5295b31b6568a509a8a803499bceabc19dce10a864a2aad21cdbfeb16a00ce61d327401da96c645f53fbed2b52c3e663879927ed32d0b4b9ccb2694ab78fe957cb1d4c5b27ef06e10148e706fada1a5040d91a736ca7fd007e00b034f4d31f05ea4b1ef80a9c2ff8252b12463cfec047a6897046cd5b049033793284e4d464330a23218d2541296380ff77ca74872d5fae567dea8873b36b2c87b9af8f4694acab29f192ecf61497dd9a4cc5c8e7b87d1652f2ab885ad0883954bdc6ed11adc12840c36aa0dfec59383ca68a7ae3980f840e14e534052ab025676716ac76354d740dc8596ae1600be4145c3233278ac617dec9e8f5451dffc5a5f8b41d363132530f12e639da11249a4c43ba208594aec7ccb6c8c3e5975049c8536a63582f8b9ad71b09d9ebcc28ebe8e08e6995eb82b30c585bc79582f9df218399b9c6a164a717f210c71a211c2b724157cff7c1119be37b089562d4998725fccb7430ffad1b65c29e4080c97ff43b198d14b80cc4f97146325b85c0a5f86391825f83cd078b0ccb6a95564c41c40197433cfecb6426a6fa331aa5b97a81657cc80ac3a40a7ac12b848e7bd49b6ea883a92a821e762693058bad292328daf0e0144c59ce4f73a6f6be8f2060a1bc891def950a8f39c3a0036e839c28ef7c6ed5da492b219d8605f0818dd1d7f75fa21beb5bd2af0a4cbdc2bea5c18b0e01fc8a7c1d8f2e2ee2ba01b11878ffa95e5f09563f74bb6201b242a4c2c2606d45843971fd59717dc1eb1eaed95f0a7e997115fab43af125184ee25a4e5bb2653b6d5b7ec00fc34fe3805b0c481ec3bd42e9b2aec9c35f3b7948192764446fc597e375c99491a590b4bac79b00512f01263067c8461dff1275aacaebe4218a18e7f2a372dc127c1156d884da5f064f0c07d60abcf8a34fad2e39e51ded3f4bbb23112c2938ae96f29036448e2944fc2301e3cb67e7172e613d6c39b9354fd8df6d898a2d4b2487000e6467f1639f032df99eb9598f613c89856f1ce34a34469deafd72b175a934894ee1b67b69e67efab8ebabf053a2264b3f15406c3f88c1bc00ae5c4aef60eb194569b0c206f28acaa63c6c55575df04f961f1097e619ef746f72a99bca07069ce44ba894650c7efb6f827a1c5afe7579301b61f2ab1a4d937ef24727f907ac796ae985e506be3297fa38738d8729d7e01043597f0aa8446ef81c7b982da9559a253c7c4020f176f326f4efdff9e8aebca137d964a51d4724be82a8f02fe02d41156f661e87d6026d73c786912d7c0b7c087221d4020c8769737b55f0c7cd304f6ae66791cbc7d11eb9b39212ab3c704276f82c469d3a969b4465f0643ba57060dcaec3f2760e47b15d18704af2c2cd8012266d37cbc1ad7b21a454eefc44a0a874dee2af2c49692de1045de16c1174f8c8401a329e0a0fb7966d4c293fab567512e547aac8d896e69d23f8333fbea61cf2aa612cf646c7aa13a05bda25b6e06d6c6bd386203fa81351a2b08dfb22b47a8a0e26926b86b46f929cd73ea49a3ec2e23c9bc7658b3d7a75047600d1c70326a8dca2425e731a8fdd60d037e8f7a343326c40eee90b593004671e3d9f183537ab10605efcfe1ebbfad3b54a4ac488e07106216c57d528e9c508e314314d7b90af3d7fb75171be12bf76715938a105457bb73d81adfbc4d20434e275edb8febe9479bab7e21f09c6f49a3fbe3cc4349e52b40acf6147a6c5974e5685d292dc10c25dee127dd664b271f0a90ed1d713b5ff1baba53ed0041e7ea2bb3eeb41f7f47b79252d8973a4cc08e6b7772bee646acf90b12edcce4ed73f673f6ade3709b1b959948722f99bfcb2310e38376dc29ff4b683053afb23f7a3fc83a27e4117d2ef388fb96d1de687660f8b864497b21883adc7fd4dc9cd9c1bc3e77726809def14c4fd5b84e76ed0324d4d813fa636a568d47497e6de96164a23bea57885df8166c116e430d494c98a19723b1c384bd6f1941533716c8df9c5e4f734b40b84f78239274b7270075636468963272ed0f61e5e051de9d34cdf5929123e077243cf6ee3ff66ad363d58bf9f89a3c0ecd173097cbea7652665c198a55dc8933855e3ac3b6c4f511d71df23a9791c1227c652623632454bacef1b830854cd767fe2dadbf8dc12ad9e66ffe8432f31e8fe86181a64e6ebcfdebc84b86090bf0b261d16b11de4904098d2d28660d4f00229e827fcd5d147ad9bd9d2231292d22ad7e72b835ea34e6d51c7e982a68b581bb7d6da6e8359db1cf23ef57507adb4d6fedd8687329af27f3fbb57287e0d32190f6c1dcf90f15cf79813b0c846a7c0f69e669cfca10a8175912ae027c303f7f5d2af8a6c1934384849d1b18d54c439e5f2d9285393f567fcc49caabcb534fffa9c7a26a0b8472abca983a9c02fecf329de4f42dc793a93d67074552d94f201f78046764cdccc090ae2f5887f0e112fcb7a84f6) (by decide +kernel)

private def box55 : ℕ × ℕ := (0x60e000005d0000000000000000000000000000000000000043d00000183800001d10000,0x64c0000060e00000307000002aa000002aa000003070000048a80000307000003070000)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma ok55 : Closed box55.1 box55.2 :=
  closed (t := decode 0x1640e9555352467fdce8b0dfd5457742bb909c09c9ddd8c58882af815dc16a7f5202df4aa7e6d21cd9381d9fa783bcc2ef380be59d3129ff47f7e1c0c9dee72bed508425502d81018bc68df04a883882b8c6ffd2d454f8c7c110282c5bf7be6e019c613444eaeb60cf38b06dd7fb4cfce200bf2543509354d09714253a0700228eceafa7fe1b9c2434528743ac16d11f20f4589570cdafa2af5d7e62bce326c36b71d3ea2f2c381ef88ed7154e997ff01bb70030fdf1bb4ff3770d5e2cb631a784f1c3bd24251869e44a46a876bc20d7c616051c1757c68212f12e3a67c9302763e67af13a6ddf9a74036d4036a8425395fb52d23dfa8f094a226dc4d7709774edfc26534068f1849c5fa8746db35ffb0828f2d0898350fefe9b3ad1b9d9adadb38a223338f7dfb126b365bcc12d49c099fa592a8e522d185546d8bc3f6434ea79ed26b905245592ed65757d2eca1a05345c2db97670b3df9d5404132daaba43de016cf99582fd5586a63e9ce1aebd0058dee8394a45e0589295e9e49b7beef78dd483994fca482f1f11ce8e35e4c3082a9e90c787fb0c66058b04efc9a9bd514b82bd35dee71cef9c2304e9b9af95270dc8b4c8a5c5063ac6b8af6824b327e963cc66b53770dbbff8e960734a72f845ca615272888b32f64a4b159daf88f05902e1e2e7675ebdd89830ac98d8a514a24a86b49343a04fbdb53e2d1a5e03c2bb12b96e27add338398bddca6b762143d3c10ee6d8732cf401fa415ff84b455c99a44e67ded9a82717d0b303afaf47a0b1b0918fff65e48e0728eb03d1b30edc107f44744cc14a972e0fee1f22dbd9f2740c4424a9eaca009b1e3c5278ef8e3c925fdc931c4fda6e3c74f7839b899abdf73fe82d1057b9c361011f30539a6f46a64d80934dd513d8863627b5c8371ea4026fa51c4c4dec6a0ca2088ae355d7a6fbafec9229156e5705322ac5c433680b0480a8f6a961ef668e8e2869d2b252b3e0bc06e1b4c3aeefda9c86589425ae340e142ca0070a576010161e0d7bb6f64974f8a7a5b066dcdb7a76392b76c79eadda7299854c819121dbf1f4602fd33b7618ca04c8e4b798b560e9e6c67c92215ac4d33fdea9ef79a66032a1a031135e0327275caad439a95b23d1d8f10731577063f80537b00d9898b4e71fae0fd22cc5381a358030513e9b7b252fce2b51701850d87afe7e6047293250de1f256c2e48dcdbed375adc8699d8440c18269fc11d6d57473616a6d26270569e2df38cf918d63c1e8c2bef8c3459e29d6f3e561be2ee2f802cc92bd8359812529eb42b550e72372ec1ef5bfba63129eed714704c3bff3b11e411d5ecb1fafbb2e4d991d47d8de77db1e0e64e352fb088f51a8976f0ced955fa064fbaff6b215a9feb4c1e6b0a9b06511e0b06b67657eeac35697cdd90ac1b37293d1319679421594f57e08bd67ead40b68ae6eac7343cb7594db6e07b6a8e645273c01ec1a0eafa2a05b0fbcbcea1fcb2e52f82820676f565908ff743de86688bc12bb01346bf6f168b6251974688b64be7c1d898a1e158330f7a7d4d7b1f19c29414e1e04aa64d0a81a270f021ab298f07f16f9269be3ac182aeb4b6eaf101c5e80714947d7097cfd2c93476efcd357d696d3709c528e1a7052c9cf27ec01c3d27f62b8bba3c0ade19e361b412a5ad892c21449e68fa8dee730a72d4a67ea05add11321fbce34cb37c5985c250d2dd1b99fef9322c480f1233b5f7d4f5eb24736b9aa94c20505dcbe153f3817b891d09da2ef9b1d18a9010ff8a55b548fb103c3db5e69c7330670aca8801237520840a61dc1f3c7f18a37576e21ee03b61f9abe4a4af48e222dd54385a349af4f3a290dd2ff373166db69bd41992b3eaea1deb77b19467bc2f5a99c8fb3efb8f56b0898d98c08d9616a2be90036f88df1c4e5ede39717fab8111e0fd39b582d1747cc385792d0e6eb9f8f6900434ff14cea77188dad3889959e6618f93af8230de246d592c6ad92e7cc52237019e6212b460ac64b2c87011bffc0032ddcc404ec2676256641ee8ea885443c9e315c7acea366ed0e4ad6a97b8beb2f2ae7ce32514468792bc93571b40196d44260963e4941ffe3b892b264505ddec925dc313c0ae7aef568a3999fa2bf4576eca69fc869bb1aae1aa667ae05d2b363f05bf7cb810656b7edb771d16017bdaf23323deb4d2f3ff2ca276ca3ad0d850fe95fce420f889dd8a4d0d0c152d4a03120264a707a38afd2f74bd0f5b2a0fe1778396be11be5ec850336b618d42390f8a050e8466461fbef4ec8e0c2ba0ba612f7293504cc2e78126a54918e160a1efa708277de5b7bdce88ce99fcde5c3caee4ddb90573bb36c45a225c83371eb57831239f4e9f0e5e4633f2644e894a0e71620e5794b04c14b30e5aa5d2f8bbdc7360cda3656d7ae76c38efb12679932882448ac999e0343cb48f6887be565b6fc74ad8632c90601b48c679d2582d271a3c95d42af728799bc0a19fd117ec6a620dbb2e5fb0813d556126ecfe3a801af1a05e7c8f8efba58ad475d68c03d6b62f137a792180fef2fab4806315834d87c8fd44b10ce046ebbdf924368fef894e8d28d609be5ca249c7e6b0b0fd9d7d75c275a61302311b877e9870141e10d63ad0066d452793bce0111244209164dcc53085eba25c666e0867b13820a491da7b49506aa0a8d7fd2cfa07b71f862f0395710f6da83bbaf5d8246f38e4908db3a350ea850741d558889fd074a31c9988ecc7c660f0c8d1ac762fe0aad5b6315a3d6ed2dfa5169a96b5b939ff4a630edd0abffd3258fe310d166e8fdef84c58074402084cf7d4116dd82380a6e170fe61963bb3d54eacf89b00e404ffd29eeb58fb9b3900491ca58b85c9e9cb9cca270122449299c35f15df1595e8463f695507b4f7c47cb2cf22a8bc153b240e84909815c8d825d4d77caf71a57ffc8f9b45008256bd1219e15760d6977f4157b474e273094a9d6708da994c17e45d68821e076f939ebb9608c9332b701b1f2c7045ca473fe6ec16e071646) (by decide +kernel)

private def box56 : ℕ × ℕ := (0x60e000005d0000000000000000000000000000003070000043d00000000000001d10000,0x64c0000060e00000307000002aa000002aa0000060e0000048a80000307000003070000)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma ok56 : Closed box56.1 box56.2 :=
  closed (t := decode 0xeb8c7648c11edde5043292cdcd31029ba3f43c0cba744ae8318ac23ddf9c815da2ac0fb0c24e65c79bb6683b8988a0494b02febc34afd068c4d6b07aea07e32004c25eaf793ea67ee8a776fe6d8bfdfdc0c356cc16189c23a5797c295c60fd2dd12f3643045964b500a31aaba8758de0c9b0793fdede6623ca70ad2f9256c25f13fb1c4a5e99df856eccc5b83a357e4132a5fde244b61378e272b933e8bdf40197aa5129c56ce5b351fa4e7fd46835fb1726dae92fe815a6bac7bb9e5fc907105d995c7bcbf6dcd7e92360d6e40596051974c6b3f27997f2640ba2823f81acb63e0826751aded0585652c2bc54f8df08cd5926519100e3def8d36e34e835b09a32ac3586dd16b02075eab5cdbbac94fa43af38229e668920c80f199d23f37e014b00faeb07efafb19f2375b35d2e100292e5f8d6a0a3b233b8a892000e25cb99271048c83670d30700a3eec53c292c12139f73c27412d521a5fbbd23dbf339b1a428836e865468dca76565426e4c2eb30bfb2437bc492c001b3456f211c080524f91d155591d0cd6631e73cadd9723d713f61de37e533128df6b340cd9c9ae88c976081f838f735ac479a8ba93522ad01635a87deaf6fae745b21b9d52729d632c67110c44e01f8711fc83634982de271bbbb83a409eb3ffd58677184e720b096793ab47722982db82b0c8b09f67f5e8e5c7b5d1702ad1c8c79a8a199e5bb1ecc0fc37379afd9e8b6e54120bd7a480b845bfdc59bd677b05eea765d5aed499a562c8e2900d5637333596985e0ff8e847f55ba9c822564da450a6581d7cfff24449fe0974ead8733d6a9c428ad13b82ce54d47f0673b886cd30fa5d9a0d2736d7229ddc231d3d7f24562de5c516976e8ab582) (by decide +kernel)

private def box57 : ℕ × ℕ := (0x60e000005d0000000000000000000000000000000000000043d00000307000001d10000,0x64c0000060e00000307000002aa000002aa0000060e0000048a8000060e000003070000)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma ok57 : Closed box57.1 box57.2 :=
  closed (t := decode 0x3e663d37d1b8432af7af16b1b02e6edd0bed7cdd90a2f4f3c31feb8bf7f80d) (by decide +kernel)

private def box58 : ℕ × ℕ := (0x60e000005d0000000000000000000000000000000000000048a800000000000009b0000,0x64c0000060e000001d1000001d1000000e880000183800004d800000183800001d10000)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma ok58 : Closed box58.1 box58.2 :=
  closed (t := decode 0x9aae137b94c13d632e5d87eb08f54caeb1bd80f1276c3c9e3370d3014069f58548aa2a6bd5ac3260a6b1961100d98) (by decide +kernel)

private def box59 : ℕ × ℕ := (0x60e000005d00000000000000000000000e8800000000000048a80000000000000e88000,0x64c0000060e000001d1000000e8800001d100000183800004d800000183800001d10000)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma ok59 : Closed box59.1 box59.2 :=
  closed (t := decode 0xc4c03e6f15c3fba50908d85417bdd2c27c4df17bc5070b8fccfecea3746e00f8e76a09b4d13990db893bef217bea788f3d1b22c0a9939817630f2e0d9beae4d8e057ed0466485eaceeec315069c4d242b66b040d0f8fee3589ba7f41e324f16782ab201a4f6952d854814bd7efc0649a14091af8fdb2bd2e4f696c90a44d510411922a64161a48c68f72d0a455512ceb581d08adcf91eed1cbea9ae2ecf3388548fa1c8a7cd42abfac7b35c100f6c066fc0f5e509e6644359c6d5baf4e5ab07abc8de304f3962bbad9859fa08bce4639dbbea7cb61699e7c733b70953c71905a7203c45fed346238bf2d3d2553643e41aa57ff9861aa1f9e27f8f8685d679585643215194bbddfa171b6e47c63933019bf1e578f63bd118f74c358d21cfc28446e95b3e23ddd2d7c6d190b98500fbddc437768decb8d01b2e23eec9a01c6c64516a72c90fdf441df3460658a714b56f3e84aaf85fe22269d8e49babd3273640a5da5514314bb1e48f6eae975e13f2e40f4606280997badc5849fe30c85938ddd390761feb7ce81e73b70d8f3a7809932cc50d96c6261011b5c003d222bd9d11a870e80130b0f623229dede554e863f6189d5aaa311b74e819dcb46f77944d27ee0c7ac3ac618a4802326bab38a85811f152c34825bbdb926efd62578a33ebc40774b19dec1fc2abb850d2ff13de99ce5a8042334683423aad427d347e7add7b60417dc49502eda4cb201f1de482991a9c75fa1c7f604c8c24af1184838af2126f89b3cfe3c4f72d2a1a3b21d45e46fa874ad9075f706a186fb5a830b8e991a74b3cf3e1466396d1570a8818037b0ee1afbaa9b50a77dd67e8bb34e365aa554e46c953828c8b9f09bccff55edff8e6988826a99488cfbf0e221a0642cc7ea6ae64d748b9cbbe57519856c334e52244458ff61f8bf992a474b74013853461e020783189389a4d8ade8965069e78cac89b34e1970f79debc25d6e08f7bbb3c07ba821008e6ca1c85fc5cf7520584930549b724ad141bc8a0bb4e920e41ce455c6b586d9543e777439b51d385d120d11eeafa088075835eb21ac4a82208b6e66d48037d5b8168fa4ebead78a0ea934bafb0c7a67229b6215bbc2347ece1902db6661396ceda66a9c6e6fea07c0e5d042a8d2c3419216e405d647aa55ff51f5fbb66e9b1ae64d9c7e75b9081c8995721a77e7768115a52e8c5040f3c5d8e079f73b6b77303b9f174e4888122145c73dbdb6c2fd4a66a0be293685ab87222dfe2cbb6c94a215d00a75456acd32f7220f610f99847458c0beb1c57a26ca8d51f485061443c813ba06070dc589fcb778a72a80cf69e3951ff9d5e4ba164bc13c774e8bd37f6a9847b9cb1954c1de69baf4eb5a8049cc9e1d5d4ab76acf3790be8bebf9def48c1007861d7f0bbe8c4aa7a54efe1007bed5cf75e927feec5344f8a5ab6c27ae646356daa52f1e710b8835984e921a97a4dd20587703191bccf07588ca1722c5cd945f950711f795eefb9776dfcca072fb1c5d99c86b4c2c7105a093bac8c23d0d1c7df156a2486eebe030be7d3497c2f00405742c544dcdedf0b7632f92ec3bc8b2036982a5ac051bc3293271a38a765eccaa1c30fe3b6d9263b6c15a77e46e2ebb443ee46ad4d377b77f345ebce799310cbeff460a2edd0aa03c43d7517309fcba5b2cf592cb8ed1ca279372b13861a581cb1ec6ec88d2fd7c8196477b14487d603bbbeff66c390727e4230f51d7c5bfbc741a8375995b928c93fca30c8b5059e4253bc7d26e0115e0f4c37c1a28860f383a6cfc48f5e1213d088672ed46adde9e0138398177dc863549e239be87fa50ea4d189b607b377536da1c1094485e01608f1ed71fdf909c9319792c7badb3f5f1a35e89890f7afdde9c9ed77276c6e38368ecc46097738585f3c47fb4cf901f025dab8af826f9bfe6a37e84c890db7b81e502f89a4078d928639b97ae9ced465ed5e2c6fe09b07b57e9602587039) (by decide +kernel)

private def box60 : ℕ × ℕ := (0x60e000005d000000000000000e8800000e8800000000000048a80000000000000e88000,0x64c0000060e000000e8800001d1000001d100000183800004d800000183800001d10000)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma ok60 : Closed box60.1 box60.2 :=
  closed (t := decode 0x5d6a6cb472744b4bc0256db4179b7852e7ceb92066298afbf9146970eb4a6463414aaedd814cb394a17d5f69f0dbb55f76a8f52e46785a65dcb317be7dd24a4fb4c4ef2092f3ce9e2c2245545bebdeae4e1f6a3d02eb54b0471162a96fcbdfc909be9349821eeb33e011992ea3de7789a7e2e5d227042c7462c4f0658dc636ccee094976ded800cd3a8b0a5f1beda2b23ea2db8619e92dc6e0e50b80eec0bb3a5a036e60cc9e4182f65d821f47b4756814fee9e0430a0c827589c4e163d2fdc7ff43def9e092e2745127e1904108ad259a59e150f06ea4484e1a1c52cec60ee3ce8cf0dfbeda47faa8bbc7741c3092bbcadd5b1dc594b11cece6f55130c050816ff6fe7caa62b39d716247652eb71677cc0f2b5d8b6aedb043dee50a2e69937fa50072e75d767f9a933deb8ddaf4b554fa51a6eced4327422d114cd5120026333cce4831ef37d22359515fc5d20c55c75f7d3d1bcbd054e154cbda7b7ead3f5b530c0fd227aae3b46dfa3653dc2e471eb5f10e8ba8292720656f5909c9b7932db6bc24c927adc5bdfb7bc8b160c883501a78cc347ba4581d9ea81bd59be2bb533b1f17bf07fbdf7308efbb13261d5d1cbd14c6ead5f0801664007599c707bc1a357cb0716412cee72575271b7ab2dcdf96c60abb6dd128ce3e7603223358b7e44f972976f270a1e0363279a0911dbe4f7463afcbb326e2fca060d3762ae68b2a08a760b64e38bc03f1eac01a1fae03e89358dd5adbfb3dbdf6591ab1573a4551ba4dd5e11a22864aa9e9fb9f6f1254415bcb8dd4eaf13ecf012be0e970f978b578815cb4ef9091a7c9b31a7fff50a6f85cb27d34a710ed2b3f9d085b6a5c2f8908a1482270920f0c3cd6978dd7dd0039b3d384d60187d808bf9cecdd5dab7015f70e0e9a45c114b462f354a362f7185bbee8dfec1164614c2ad7218468f741b794d3b732dd2e52e4dfb03902c69c813a219d731d94d461cf209546984fa0a4ed606ad0e77ed2f571b6f9aaef882c7c888be8c3e3ed31e5ffec6f1a118443f47ea62d9275acd54c5cbfe2f340e76ed48f1918ac99628e2fee5ba218cc4ca66c2b879b65b99abd7d34a3660500fbb1a4222e7bafb19b756751d1a3adba2adf76e464a44b622d420706aa9f5a73383971f4d9f084c4548d71b884a891b5bc26198467cba7cb968130b762d9e3429c8485560fcb845ec81637497672110278a5a47e4ed00ba8c052b2fb0853c5aece9bddbf1d350eb007ad4bd046fc18db0734c53a00ca796f40997dc1e076e952c799f4d9e8f7206a39341517055eccce2c98ad697e8f37adccc8c5b421fbbe8158dde0d3222c36af8509a22834d4511c2ce5477b2abd9e6ba0ad0ea99bd59fd98ae6807ec2fbf20484fa201240db156f9d230d43f3f08243955f4688beaa6d2295d4442ad91e5b387cd8a4649573ab68d551d129a359f84b254a4f14de8182dbdce4f0b612f3c3b12b6fe11801ccb67419078697084022dbcee1e72ee744258cc211a60666a4e227c5ae51d55d8dc0cfb1b99ee5c00e79dbb83747f256d56ca54a92e01c29628a26702a61da5c00183aebaa5a03c9c339853a3dc2a95d5e6b4d7751b1cf0d287e0b9318700699f49371f82c382c13a920a6852b5924f58a36dbaa4dd584) (by decide +kernel)

private def box61 : ℕ × ℕ := (0x60e000005d0000000e8800000e8800000e8800000000000048a80000000000000e88000,0x64c0000060e000001d1000001d1000001d1000000c1c00004d8000000c1c00001d10000)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma ok61 : Closed box61.1 box61.2 :=
  closed (t := decode 0x1015cb701cb25fa9d261db4f62f1d03920462b55f2a6d99b8a82e1de75d98782002d56c5b22547c57af4e55f970f372a0d819f52c1fd8c5429ad78d231fed30973d021b95e9939b801bddd901400a3cbee00575ff74ebcc3c289999371dc405b1c33b9ff1cbbd5f9344e50c2e2f4d90032038a9c8b3b6cba9753fcdcf401c463ba2cca8796899a936f1580b869bc53b823cac88ca9b5f6287fd82a4ce61727e3186c45d0bd9bf2e18fdbbbed96be9a8977703bf12e0afe82769d9dbe773cf3d7c0b2f5d9714d7b5dccd1bdb2450a225bbb41e1c1c83ecabf2fdc33c1ad25e48ba32073a58d7447bf8c7c1073202997c51cafc720ef10247a37f44ac19d171a9f07adbd40d6fb3b581edbb94b4f1b01a29b5f1384fc6f19b273f8e6a9969a0db2814b38d5a380fa8938c9257bf115553d4d208d5e49a15605dcf661b1debd3692d5e4430d3a552a7daa57666d0bf3dcfb82e2d2850df0e726229a27880273eb4c4ea1d4571386385d25d9b22af0d2b7bdf9142e5588605fd7578e83835658741433c366096569c87804bd0e63b89fc1b07f94dd59b5736d78614992c87ea794e71c8835b216e569583edb5c3dfd7c41f81d67e24ae0df349dfab9e53711df33e830b990e8d318c9a64a4b36ab467a5cb63acafeccd325aaf87f097706f96a38778adb9fbe8243664a3ffab6a49fd4823333ad41cb3a461531a8078122cc3f53782aa93f970c7368f232197b03638a910bb562675181d89cdd592d5574b917d4583472677b11698333a0a4a72458399c78a66832c3fce02656d6939c4f6dccfcc5fb4fd81a14b0040ea7c9e3012fe06af50dc732763275bb532320421c03ad2cefd519c954692cf31147176bb3fee087ae927b4173bb1b7dd1ea3019c5506fbabd0626d57174d0a52d04b606aa2f758fb927aed4a07338fd69b8bba4b3f5f8bac28247b10c4473131f6dd30f33d6a6acce0f4eddbd85957cea4f5ccc44209cd581fcb5cadc42584ec942c927846c1a1e1cae0322e14333c0a123e8db055faf51677041bb54c122548f5add4c98f427aa3246c6cfba0ecb8e1896214d29354263c5e7ccb062cf9983a1baafa5c09998dcd4e9e25646d9f9b408d4f9fe12132bf4b2b724adb54db14b8bbbdc8a0ebb9516f645aca82330ae72212c34f621ab43e51e7392984b6ccf9a73ca2e6e3550d21e0a205634bcad1e0bb20491ec75828c394e662046b5267ff69a4e1e9bf82c9a477772293a930db6152e8ee56e2e03ac8ad7d6dcf22fce73c937bdf241c0641828c41712290efa98706b3f616a8b306ae0de1c29db3da783a83153f16f2f87e60a17604b37daf934a08f4bf67958ab6ee6e7bf4b0d2bcfb0e990cec2236a93bed9333d03f51d6ff84049fcdb9e51a8dd6a611028d1c20e003d7e64be0b7f6d16da10d9bfa8d812cec7e8b45f1c4f673580934fd427aa34bbe78025f39ae1f8330c6f0f975148cd4b1866dc113406b4e30a9c6bac6cb4c6cdc0fe9975b5ee700f2f0ecedd72ed5ce2f2b2521e357fbb5f18b1b2356d838dd7ab8723f2e998d754630b0415d83890aad2126c50f510cf9275c030c87eaf49490337d119b1597e1f8377e61521d330346514c3daba726fa153d8841a45a5405758ec0b7e86d1663816255914447327746a2a66412a485c82105d67be067a71a255c275f252db32276ddaff4c8733c02d573d834668f0459ae2834d7807c1e27fbaadc41884f23ffa7d30863da2af259daabaeb0fbf90f1caaaedaadfef1ed15fe0ffb8cd4e0ee4ac5e1a2aee97a4a343ec82bca2d91f9dc3198a3c6185664f2a3ae79c53d8b949184996fec9c3d6fea1616d3045781a29ecdfc30c096168846e2f233daa9af885026686708077cf87f6ccb042fcb02dd80afca8c154fd3aa7e09e5f48b4a00106d48072868f99588a41bd43cea7e1611b98b31cdcd33bb76aa983970948e9b0699d2e6f3d7f7685349c03a19ac92655bb97b9fcddce6c71047137831d469905f2957aa96a863a205d14c60f53caa715a4668a1ae8020a55ebc29c2d78dbaf37af206436aa777d9fa4ede4cde79dcfa1a8ebc91029b1ab2bef846c2e569d6ce004b0faf1c2277a556588f1f039435745bdb87327e2b4490e06cf2df523ae4c2451b46173a875fb13be9b5d17bffd3645aab9a05cb81d6efe732317af2ebcf4cbcd1e2027d595547b544e11a3d14fc24809e564616a40e9fc5789316f0c0014a7ad8cdd0415e7454828afb4c6a383980c1a34a3211fa5bf50baabef1e956223faac823599ea1acf77119db9fd84398d0fe935583e27c3b81dd50bb7836f5b1c325fe6cd1e7fa68017d6f00585cc8734efb168df83b242386106d65f7bf39640155155b6b20dcd62fdfed293a67181711137a69f9b89d3d2fcdfb062131d5e64357490e309a91ebb3269dbe86fe96b7ff8d9ea2be32bc2970c3099dd28ffe8baa50c03c40ebc2795605679ffbfe550f506d8c25a864bacc1e3efef60391fb7d898d5c133daa551b38e840d3b435c7a018a2eca872c6f51065dde1994000a17aad1e15c09f04a0904fbcd1d275f499e126ee869d6dcb5f72891fa8cac4115e70b36c3854f756a9424e7d1d35a370d4d620629a5a871d3eeee311eb8c557063841fd8b9d0365099b6e4bad7f8234d9753b9c8753e28f923c62c5ef35950802558a5b55ae17e9bc2f49818955706c955384563c6ea484e375c66bc01f448ec4eff51bb624c7198f6ebb4df7706cd5055fbd8ddb062b49d1469a740f91be049f622d5a249a1d462544960fae207ddd089185024dab96bc30e3d508966bb79e31f8171c741905799d8cea705f0327e8fae01b2ecd804c7ed817c218b9468d795885c2eed00422cafd4a90b08ecede5a7d213107e14513e4562587f19e42d5eae68c10f31b698cff7d57c7f34f90820da3696ee893add07adc6c314539a8189e58f8711f598f28f1d4149fe3a204476cf3e0a00f1706112b06584edf9cb9b5a9f41a86936f49ae14e4f557b1b4c39e6820c52bf1e6ce85b7b4a3c7beeb7259db96a86f334754cb240a318d7ec086933a2e8a9118bab5faa9de70a1577f8131c605c37742caaf852617621558624e7a161ab02e8da57ce1d4eaee2fb02526495e20025ea0b83cc1af83fcbf35ce0f85999a1d26e7009724f6707199b1820096b4345ffea3e16e430c0afe9c7397b2896fa7504d4a6e9e1b2837b1544903c2be88bf4a5b510203035be6c3c160243a87d5ecdc8884df99f4c49e821dfa67cacf3b0c811a5e2404b1849fb3bd6e15cf28ea71e03651916620b1dce931d869be9d09b647c985c478ffc283822193a8cee5d615d1caba50e816a51ea2e7d7b2e6f124306742398edb85c1cff2df9ce33e1aee5a65e3a5c29ee1eecedf25547c9949eeabb31d2311d2fbb3c3b852454f3fc0e69931321561cd6566aec810d37678926a66909e7771e11a4c0adab6e9590885bbede3d4767edef619df646b4eed1f0a5fb4d65a29afe066b4987a848b6448463d2dda09fb5a20f522941ba0527946c88f5377fe55210eab2decd37498ed6c0053054c264d18f1a4fe81797248e271fdf7139570a588f1ad3375708216fa23f4dc75780ee9b32e72d50993134cdbcd7736154778f9d287d6eddf4497f84175867bfb9d55583416f7712a4b4c056c80faa6e873198e49a00f24c9433d04be96463c801437c20783bcbc60c8f4f6875ab2dd627729ed1d8d8258c7787c25ffbbfbf6f535bd77bc7a2d6b30db1b2c5a0a681f56c25b85ed787f9a88ae34e2bc29314262d4bb02e9b20e37bce3283ff7b5f62b19c12e2b2940c6ae4dd7b9acee4c3e4137932a1b89f19c163c55ad104043ff195a06342d5dd4e72d1f718b1ebbf5cb99808881f223fca976165facbb144b83d1d269a130008e0a2b987616ce728edd8b0245b8cd9d476e442ab43e39da3b965401bda0bd7347bdcabf6bb04fa67df72af36c1856762b17f0f656597d8379dd087ec602f68fe681998e366efe3a27f14de59e9f452475dd965205cda481668bce1c3358b7c380e0b6bb6b91a59e580153902cbf2129b889a7c4554d5d7a77261dfebb28b99e92cbc00c8ca28ef3cc6830fb285e85f805cc916d0d64cd3b6e891502a731e52f7f2ca2c30620e09116ac354fe48c164dc4d917ffe97f2533cab3cff980fd3299a8c1ad67ee80d01643331e482aecda203e1bef4d76f3270b93d7c476444e02a400d2673048546f683d0416fb04e698549e99081fd7a8991900387d1ce5ac7c3130fb326b0e7bc6c804702c406d3fc2cc1fc8b96d569207b027c718ecdded29433b8c28f7ca3554f901e4fa58b2091c5782d2a2e6e4133c2a2ca3a8a08df09167debac26ed6ec8ef3ca750398f4033c9b93d6ca584f7e954ec15e520ede3fdae907a9e2af4f7ab37c8582ae9a58e32f8f921ea74297883c3bc178b16a5aa46e93407e544f0f1d43d3cca3bc93b181cf2ae5cf2e638fce6849edde4f132972b5cb6114adbb4) (by decide +kernel)

private def box62 : ℕ × ℕ := (0x60e000005d0000000e8800000e8800000e8800000c1c000048a80000000000000e88000,0x64c0000060e000001d1000001d1000001d100000183800004d8000000c1c00001d10000)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma ok62 : Closed box62.1 box62.2 :=
  closed (t := decode 0x57db6634882f05288ef8d8d83aba40937105f0736a32031c7aa2133da40a10dacef1097ec735967d0b149fc55cdf5376d502f9fa115e3658f32ddafc97d2697486d9930f4f1a882ce43255503699c26ec407ce2173a02a0ff4f89e934b9588da364236f6c5332e0b4da81fa80652d0038001e15f6cfcc3b51407e79b528f67888c046cae8d0258a9a0df0dc66f57bc57f9cddb07285f24d6c64a9daa8b93faa3817e5196f9e58c158c7e0d803fbaa3ab29cfef369a80e777be7cf90334ba37f29028821135616dd7e4f47d03e181c11d346ea6c9a59571edfaec9831af49575b964e730419c6b46eababa5f0ff79f0adcdf25b736cbff54c742cf173ef0029cd78a5f0eab328e04ea4260634b8079b003113384c3b29d6b01feb5facd1949bfd2d99c39848b506ad74c0f098342d757d6193114f1891345ccac9f8a07e9016b1af643ea624842994ed2f585320672771dcde2ed4459444ccd5229cd8af78cbb8d69cca5e19c13365530653d2582ce0c106d51f96c44d3429313af2f22c5882db33e8070b9a4c03df2dac7d005adce4d8e3256a4ae4f441c0854ef110d1a3043e858df9f89162d3e4203d82bad70bba85cb48b3e6a10ad368fbb52bcb123fec4ca2252971d60c6ae16cf53d4b3892e00581038f8818d817e7fa92f751aeba7df1be4655b5dcc796141622c9d4f02935446f208dffb3991833231b68bb0590b7787322fb19423021fd9081ee097cb8a6ed076a4d44b430cd612735c5aaa0d565881a477acc7fe8e4d66d0f132b0f6f134d2dc762e0f9c4209d2077439055d38c73136e55f504b9b1c7e4abd0e38723092e97b8c6a0648fc4fcb09ff53a1740165461a5521d4e9765bfa13b6dd61d056bd6e0c0af63911228a464695516aa4004522b96aa83f77466fc5cdcfc0eb88f9f6383a706e5160cee28e6008d151c7c9b53b22de78a72d2f354da155fed1bc36612e41efdeff5bc77f0b0efd0695dba7e944083767a26a9b6da5021a230f9154e8978fa9c437e80ef54612bad77c7ac27158fbba38424496b868af66d1343165ac2b4427be7601b7bba0319bfabcd53c1a038e25574501fb66a2859ed5faf7e1ae08bb34831499e665afd6b7172765bc97bc9ea9f01aee0e8da7f82bc9fbd19ff9e2cefc67631f0de3d2e3a3b19872b7dedeb0f5059cf1a6ac818543d887e7e37c6487f2087278186a741d1b5f5c9179de6080aaba0a6c97651e31fc7d42f52ad0d7ab8715ac795a86719101e27562d0c714c3900de3eed699ea9a57cdf961d460782e996f013d10c95e4af66f90590d7ade16bff1b666d7a159ecabfc29e419859e48624851524b30b492e326f6ddcf2f03bea2986c86fe97a256f86675ad27f445f18f6aa4192cf9dc94c51959c4068408f3b7449f42f3650bce5f447582f2d89fdd9af0b4b5ac290cb75e94f2d8e9ec1b64e70a4621b33ee38bdf53a1ea5d2e81d8bb205d44abbf7a3a0fd7259d59058b28396d601752fa7c92bfcf7c27ed288b717fe347639851d039ed9f27b9a89ded8fa95b041711b28dceec3339d32ed4d34eab59064c3954ec41dca83124cf63f4b77dd066eb8ef1726338bf449c4679f46564de0bedd112e5b0e2c3fb82e4d20f66dfadb3f6675a58baa08e2cd55741d859fe634f21db9e1f64c1638dc45beb202a2110d0262c8233f3c044b54760e60adfacb3e3e74f7b6c6fac9bf1316c4b028e5113a693f08b3539088bdc0d2d943da59d966dd12e39399f3805f7b932dd5a4f347d76d303e03de6aec444518acc441625547dad321c98cb1989277397f6d21e26d71b3c6811c020df728e46b4bf5d4399fabb3ed6be3d4fea812273cd65465e58d15b8412579eef04967ef2f0cdf1626974046b24f256064723d40892385916e6aeab01f007d4e1ab2a23c9ea8f730cf0816627f6ec9d03865edc593ece98ba6ee034e5d281ccb10a0ae33458d3cff76f711065acbc709e92f07636e944ccfb3291eb9a7148de3732e92870f9659d43f043398caa8303bca948868bfd3d46405316b87144b75fda39a267f4b1bffa7825c7afcc8350b08e7e641cbfcef801d7333909d2157e83ca6713cd5eb634b17978d49ca1cc32478b8f79b118775ab4e29703429009c296c7ad10a49b7fea1f9033e3f17d8c1270dd2a60d786dd079ff7d7b0ec130976b04ec56aabcdcf4e5cb53af2b8d6a29a9d40c5fd76d586f4a81c49c49486ed145c7bff04569cfdb070e97d3d54737ca899424e60e4d4d0ec811ac859137fec666fd8b1924f762bb79580936affbb84407fe81683bcd9e85c9bed9bb0b67c57d8df80eae3b5e9df1511b1ef2c759a57e1aa8853d605ffe0ecf4c9a8a703e3c8e70363ab798fbe20a172a76e11f0df9861295cc2a966585056d137ea5ec8ec8066cbb722b80f56883ded5946d8cacb8601d4712271bd79a3246e6d9871364dde7b2154d4cf0c7d7c6cd280b6053ab2c5e88360b5c1c99135d958109c6e50d6a973a63174c98a8242fd013b88b76ec19b0d854d8b9c5affee08479ea71a94fa7e0b26c40bdf2523e7e8b43b79e69bed4277d385b8b96b0f2c0ec2c804a79fc2129eae3178368628584b0c9bc73de1cfc9c00bff88db46c5cf56ab9b978995a2b59e31f967199fc84cf63e2a9be8825b06f9175e4f86994669006cb172626e6eae5f08f3bc01920615db4ef18668c752805fc72186cad6bae7d1de2547db12d41add91fbba2b26abe374acc24f785b2ed6b4b36f7e3e46635c2a667e7fa689f094c2a928c0e429bfb8a6e6a3052287fb1c90e07ddf52713bdd404c130f31a5fa71b27695e6694903a2058ad0a1195cb8b971c7611b2ca9cd57513ab2467c8213a6f55fd9dfdedf033bdafd485ded0649f620868c735c16a58454ab5eadf913f56e604332aad5e29e0ad3de958da39feb69a98fa58c148108853d59fb651fcb8c8a0e2ba8ad77bd83b71cb5c8f8981330508bb96ee191eaf4949d47680f0b63815eb4c3904c87f85fbb22abf6238a6eab772591650e540d789c3476dab0e7741bac54f14267c2dad19005664564f341e3ff51ce3b6625584758e16e895e251af3e9a2ff195bdeef9a1d1ba0e3582bffee1adf45ee588bdda1ea5ad986f80129577eeddb77a28d9e8e98560bbb2a298fae572b42fcd5a34267b41b323a1d0b6380113065ebf6c5522e229004317ddefaec294497f8156c3461f3f402bd3eda75d8fe44209ce95093d2148375647cd53e6bfd79a1a40b60ebcd29952e1d18d7c736824b106bdc7c7940ebf7a143ef0f5eef36c118060829d4f0473b26789003a37f42e4cfabe3bd1ba71110056c1351d0b26a15a96a3fa09ee0a42ee38c3e184ef36729b34b92dda789b468a5af9e09fd41ccd8d26f519a6652b3355ec00e3fa4881ad5d18087dd795b24b70fb496facd7e1839dc00b42ada6dd19034d434de0fea489beb3da43447b01e197a513c7e7b4b243eb6d7d17734b314eee43e3744bad9ecea6e1542138013ab4608b58c1c6a34642b85b122d9ea114c25c95acb78677865d3d94f429d135d60e8f327e7dad90cc2f2274a83b8f8ad2de96d629192e8145c2c594061c0334ae01c867a340b28ae3726401fbaf80bc3bb77f6c98a2d611ecd15a170728685a115786eee53afe89064a0f36410ee06cd7677936dffd5edecc2b06359d32c32226340f1d2a548fa3496cdb42456fdc53803554ea604139e9e1d3d1ff9eb2307fb424777204cf7af383c4ec296c83b1b90c794e23522976e68a5d9135d8a9ddbff4c6f852af96d1b368923bc1afdb3f943250867674cbb2dbbbec7b90071d85744e521b9987a5f62f33dfd997dd1d6ddaf1262e85d58207b08b02ba52d4ef7e6095e3c7df38a650ad2321799d7daa6a1ff8908dbc13b3819613feca30facecd320bdfee4bf0bf1d276706b27840179b95410052ade905e18c1bf8569e695f76a2a5605cccc4e9834e7a15e12ee849227e00e4bb2b356634923436c4233858c720d3c1b3fa8fa666e634c5f0a892561b01e4d7d05bc26b5b6d3c765b4fe12514f964da4b57a365b048c56ccf15a9294a7c0cb44c01578817257a604dcbc22b914898ca0f40a1c4dafb6f71e26edd8a53b02e10a008b5be94115d7d1df73dee1600807f3cea4450720944db02f7e02a5f9192791739c4f79a051c9818660a904155830f33c023950ea7fc27333ab0ab192fbca308ec00fd5bf647ab20bd05c342fad800b407bb5dea1bde263ae5dd86a4d4ea4f252d5baf328fcf18cb0b71f48376c32d1a8c5dfe0a2f0a36d7386f250ea623fad4b46ea36b6043702529dcc22f1fbf66bc9e1f49d83dfa25b705f143e9aeae81b3bbab9ed2aadd1b7a29740f7526e76ad1b998ea3228dbc02b16c79c8c0fbb476e936fda23cf7438c1ca8e85ff267b2ae5380163230f83a86773d478bd47f5d79b1dafaae361132073749f01f63f626d57ddb2533b7c108d06ccfd780e6fa3fa4d547e75aac47cfd90f46e89604d48ca317076fc7bfa4d2d6a8dcdef6e2f39163c5bc5d6713ff443700399db98a057d28c6216169395aef0cb617e78f567e1ff0232360dae5abadc90f21e24ac7b6958b3443c5b84ff3ac948495f282cf4912ed0bd76746800fc8aba51a2d78342d9286504b52429c3bd96d225b30960ada35384bad3b46e3b0c6e18fca170cce7c88136c22fd5ce06dace67304614d65335af315bd35af74fcd3cdc148cc0a0a1f2dcd5957a9d6de01fbdedeb132bb2f17c79f9e34390aa0fe044364bd5c329f3285dc28ae1fa87b0c151a132323b0cd7cd7ca29a80b97210704c81b765083a3eef4f88aa6f7419a6bbe790654eca5a76fedc3eda9e4badbe3) (by decide +kernel)

private def box63 : ℕ × ℕ := (0x60e000005d0000000e8800000e8800000e8800000000000048a800000c1c00000e88000,0x64c0000060e000001d1000001d1000001d100000183800004d800000183800001d10000)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma ok63 : Closed box63.1 box63.2 :=
  closed (t := decode 0x56bfb1f02eaef811ecc763174f120c259c11f97b92a42c6f2858eedd27776e34cb0d7b83a6e945313cd7cdc8465277f79876d893d023c1860b9f69c58ed82f35ef7b0f7e6fae4ad706552fdfc03963e08850ecddb04c15cbe2a97acb4ba416059eb33a2c63613eda495b18f043d758bf33e55a288e94724a9a604b73cab1e2efbd88065cd502bca3ba7f9b9c3e5457f07913ea89540c50f1ab3903d23bdc394d2fa16aa6f269a3ccbbc80ac35aab4971867b8945f0e862637d66c54640904f720c561d9b95399508cc44bf3a7d4b9dd2843c168ca4607132ab90eca2be55df55276c48d0eaf59c377536592a4848019431774cbc71b5cd381c22a29b469ec4cc6ed6f1bca687cc48e091bf46196ee3dcba06a6b87eaa3ad18e44dda1880843cbd5d9135dd8a55c02b649e6fca34e9f755deae1be30f9bf2b77c4bd7cf12c0aff4521fcf7a97a56e3c1dc5ef404b18678c040bb66f11fa4fc5d6d12cf8a76294def4c56d3b8ae4d7121cee70372190f905408e88e2f7a9ba868a4c22c85ac6b5b8a09e3d2c3166eea87a08cf4f356bc01f8c7aae24dbeec683e94a71f4d1d7ac3d05d913737c272fee8f3857f6fb278851724e568c48be36e26ec36302607b8a7abf152a8e2107187ba6d252d1a7f00fdc62af18d8e2986b39afe775935072050df10f7b339ddc671723b842890baab2f955227ab69a15faa02c6d0165f901e606cab626603ea68efbc55650f75ac4c3975df3e9154294bea26208969cd685ac5a403cffb1dc34a7624e3759068beafbd425c40c933a4a871380bcf724be440ce746624563df1d6ebf3b4ad9c53093582a6fe38c7c5adf5f8d1e8c5af8ad2a0fd010ab346fa1c49376ddcb6dad5652c9563a6cbff0b0d468a7af60061566b1283c5fb1e2f0c23dda538bbbf5972101d36052d1f19b6a082009cbfd5b8c6e49510ab1c547347471e798d903b8480f856b87bdd8d62e95d07d221048bdf11869791a376ff69fe5ab30c35bf817fd7adce76fe37d96217ef55951f3d02cb5617f7f93add9d67614df7d9fdcb7a4afb5508d768cd0616a56c8de1cb0a71775b5bcc807b146bb716614e357160e3d7efa4004c524bbde998a3a428c550b2aacbee233b29c510faf00febaced38207f9f3e3a43376d950d72ce5e01c53bfc59a9356afc7f10964b0d4543b81c430aa32eaab8175e248821f640f7d8d8ed83686b61163ba43233df8433648c75a319d25dbf836db3dc8c425da9b95834cb6d726bb5009236a40d5cf3e55747e2de9a8e71a34e7881f81b1ebde03be8d4b25b02a61a6a9c7012bbbee9b43c0e13c3570c8eea1a98cb8d517e6f50ae9ebfda3ae1b9e1a2b800bed301c29d815bd1e613769ccc338453c39e26ce6a8f1d17f5633cbe39797bb811d5c75d694e5b4efd0c845b7a89d8c0ba94d633fd07985f5a7e627ac23c3593e86b9015293b9cd53d365367900a111f14245f9ef8be4808b59cf0a68caa4d441f81f737e607e6c9d1433c79c878972bf2e8ea69ae41dbbc99feb72fe2c213d8bf28140df7c5671839e162ce993f664209ec647aa5213d657de4d407f5ae2c250fe025ac8abd181f55f32673ef55c335060e4162a75474a5dd0e738407e62833bce973e80a13c24f5dd414019a78499a7372b30c42b03c8ecdc07815f8c8086ff5f61f3da5e604a7b6e6d0f420ef59b8c03867a2b338353128364dc59e61035bb5d44966fec19cc745ed8cd8842e4396bcd3c45926fabb4ffb8d5d134b1350a34e6e41db8e44dd779eab95f5e3b75ffaadf64d0a139d7cff2b3d70eb70b2b22fc3f215c1f8bee66ea1a3321e1581ebebd769645021575f17cde760e4b69f2a283b58256446f358200cdc9528a34d04cd7107ef1ac26efb9eccd54e9c173f9c84dcaeceff5d104941a97e18a9d0b00e1310ed67817545023a85786ae7acab3305916cff741895a33090319b8411359ce6672431236390defb3e07185a703d09d25efed3ab988c1063ca754017789cecf50ee2d1180099796c8c7ce8a92dea02dae9555a64163c72d8795a80c3b0688c8db7e2cca9d704739277190b1bbbf0eea90b4b73a66a90a8f9d2e34f54ec1d5beeabbea46eab464b28975909e2a6486db6d42e94d5966398d75b517f7dfe0644cb1180b8619b3f2630cd315e965edec35b7c74359e83aca842c85c4830c5a8eb541866ecdb91fb3e17b3d233af0034134a2143886df04e32e55a0f1b6a1258f44ae2e332bb867e62b940a249672ec72953ece47bd3cd8100c961d15e1ff2fbb75766b7e750d8cb0d38692e332c48b822b30ccd7c1e561bd910932a9fd4a55f2d42895a3696f7f4f70672721a2cf394c9d92ca5ce03967a364b884621d521e2dbc79d94f838b37cb453a61b67fad8b8f425fe51ed33d39af80670656fb32b7fe1b18ff443e5c46805a9c8c305a369d6ac0bdfee61347a290662c9e54c3f03b606974adf4ef8a1b16b8467a6fae67b8088ea398b61244776c3b6321e760c6cdf7a3724a8aa9c2badfb521690c4b3218b5fac2c04f7aeed32462134d94b4f225189edc3fd72b22f536ec85350dc643f0c2c91363cdab4d305b90d8115acd24452fde7c907d185d7565e3dba2a39a0ba6e32d7a144883578bfd373723d74f85f08dbb32b259fe5c6ea32db161eff01feac13cb0fc0430443df455afc1228700dd8f0f6b2f8b4e9a463d771494db18467b3fdd62a3cba1a587fdde3c48c38b9d7c1ac151fd1331b645898153856c248b284ecb2e699e7959632f19ba654c98eb2586ca90a416b5390a673a5b39888b9e8434c732b70cedf332ee72f77ea06f8691ef1bd53bafd329027db45f1fe46103b8cc8879248d48c033fb78833ded21da875ad74a6c048e72dc2f2156674807c97a1299e42f391bcca3a4e4294ce5ba6ff34d36ce452f292d3346dfe7a94c21afa1fc1ea14f0c17a63a72fb356168d75101e9653874aeb0e0527d7cd6f0b53a889a84ee8c2d4861be343db4f594f4e5a8cdc1c356fde4a31ff2fa2a483a08ef3ace123541c8c7c8f45bf18d80dbdfce63da02badd7d6f926ff66aadc29b0bc0b8ebaff99484316d747017f232e74cea8dbacbe80af56fa15be8a379ec78f29ab24ffec321fb744b09cfc88a29b0f1fc0cf38cef1e0d8691c97e01d57dea1401d0c61d16007f5b2d236ff1a8100838a078f572d61681e8dbafc22b6b8db522a4a7099210803950b8899ff0fca15b4b7a6adb0708856c388bf7e3822f633a006287ed346e24d14732d1184d2d58bf9311cb379209e59c39b99ba05d94c28b51881cbaa50f523b8c305194a2e4893f399577850e3a5e0f840ac6c4d43ed6a830267142d6aedb52d01f2bfac3a3985f2e31c5725c1f97fec9528a9bf763f74ccbd573b9489f22291dab491a6566a4561b28b0a36025761baf98e4dbe806d22f79eba903fefb11cf3f4f257a90b4184dc23512afa4639922e3f76d9c1063f46ec6975451ecde880612f86d19c262092fed8f14d62c29180a953b3f3f575955a0567289c8ad9345e18f22aa07b6ca9b30e6d44074d1cd28d911e9422e5638d954cf0fef9339598a79ba8aea387f44b2f277d00deb5a8b60bb4552f0066fb29bc221bb86ce36ad99e3a88fce144de99990f565f454b573b0cc22534946ad5123dc6b9f96cf90a6311486792d0e2ced27301a383d15681c0513628a1166db2effd4955cec6287e2ffa820bd4cfc26ad4a625f5858bc092b206613181d8fb61e4f0b0310b18302895d1ac2a0bb838d3f0df20692889dceff0b0c53d5aaac1d61fab9816a8a25516da167a538574ddea57eb61127abc73f30729c3cc665dc202c3af13b478ff3e3bba009fd137bf1f6381f7784a169e0878fb21e2a1ce76e95813ef17516b79ecf2355c2fe65f90a72147b203364f4c12ee57c543bf14623ecfb1f044e388244bdea34ef55e472b6850fcb8a7e0ebe460feee38853d1309b4eb6a3db9ea854b04c16973ba7ef23eab7e16e0d33db8e4a0fc9acf06bfee2f4ca0ad945bc3943bf59f00136f94179914fb2affc345f14c9b07b5c2dd1477ba3a06bc2fc14bb3c21eeed8647ed4195b183aa223f56f26340f49cf43d62449a0cd82a3fb1e7bb416aa298b9881f0545a6fa9375aa44dcbdf72c73994a4370884f62961b350d55ac35b07e662cb659a5ce7f31a0915951f2f4485aa20304a50c3c74cacd17f391219cce66648e109776920365d4adeeeac50d96014a5a9c0721887f819a669e8a4a520f1b18ec7bf3337a1270b7056cf997e65df97efaaf610217addd85ed9f7140016301ac5526398dd44dbcd97018ed292f5af5ca5e7d265db027cf4861646457dd07e488ff48d679c8569608b5d61d494b2f2a291d0ca94f8dd632de71429be1d3f2c2ab788988e06ce539439564b00d33535d518b5daae0b55a8302e422e6d570448c5e741d02de761e) (by decide +kernel)

private def box64 : ℕ × ℕ := (0x60e000005d0000000000000000000000000000001838000048a800000000000009b0000,0x64c0000060e000001d1000001d1000001d100000307000004d800000183800001d10000)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma ok64 : Closed box64.1 box64.2 :=
  closed (t := decode 0x71de94c20ceb87b641aa7177afc596a4de367ac60d7dc1a4f4697c03c459e825a727c13e0477ecfd03dfc9be419366fae7c6713c788413934779f2e402160ba45c836588e82bb10d3ced2957e621ccdf841d8d4ddf0c9cf8ec2a315c9bf97ef468c2631f2c16ba207b2603fa25d3e7f966ac4b305bf57ec62725c3d380b22460329a34c8829152a71215360bd9a9edea7dc860bad7faf8e8bb37873bfa26cdb1dbc2d5efd6024783acb7e36fab08bbece7bd2060fcac3eb15716e45ab2d441d1480f9734c43c5b5e02bae84b1c01beb093fab5150325debd5c1f949d5a59bb35adeebbce8ef296866ad5a9420694c5c51b3030e52eeeedf8824c897f260310a1cc04b010d0d633f98b4da4b4cf5bd6beb9cdac7ed89e7d275176e85d065f94133a4da44a997d96095a13ba77dcb4ed1244085aa5feb2d203d7d1c95c43dc4b1f451ac2e9c06b273751b4695d7aa9a6bafa91fc2c64f071953ff7c5063b9a48b665b6a2b680bf5835ab7f5b17c3695f9f4f9b51495383ae62247eb9c6743f879f0e53fdb85414f799a24245e1635fd5746a52a6acc4335dd4083b1abf3869fdb30e405eb64e6ba9dc4f655b29e81a3716e815d6a9a48eea55462361df843d95240f1b41fb50f700f8feb3a6d1e4b9e7144bf3d4585c61a5f44f4255e2f3052b2192e5a8edad51463390c9d1c96191069a8fd27f0fd42251a255ac7ea4f2dfd12702f828b10c0bdb48008553d4b448218838d3b05bb78d331e15bb33b628dfdfdee506a40e9b20e4974d95470ebd3b656318988d709e03cfde807d479783f4bd8c6a0d9b61616428249ddf1af58797ae008058cbe150e73155ceb7ec26a7321ce2aa8c4a39a779e7ddcafa36d2bbab51ed92ef517b3004b76dc5dfa39f061ad4af7d3513d5c4f966b27d12dccdfc0062ffdf844a609167f65185546e0e6da356ea0f1e28a77e5d01321f0da7ac66663432ea737b371a79447632e9f4f235c0ab853da0acb91a3d70d74c33f2584ef1616710e9d6614fdf49394b93d781599929da19f4e7531d84949f66951d30dda5ac138848da7c918e113ca451da2c47e904657a16aa2b5bfd0e058775ef4ad348247eb1a6b08fcecc43ae374855b24c76e38ef520c80313cf45203f5c950b30adfed8f28cd4707cd61bd4724085c46759a28c265d3ea0427f97a9d842048866a6f8015fe414b6697e826a9fa006577cd1ddcaf878d94cb708f462d9ee5e9d15c8064436737c190e7853ce1b67055dc44cd8977340dead8a4e20502c3ca1b52db3bb84ef60c75bdaed03a75a26e31b3ee665a587504589a26562bacbd4edcd56a5b643d026fcf9f91ba83dbd89774322175aeceab16ffaebe21633e31a995cd33cc5b949f623d84f1cae509af7e5410d2d287cb39952009f21462cbe636222d3c60edbfcbd4f5b493353b58169245bccfdf14264e010b6e1bd9dda440f1ae17e60242aea027a92e8fb006e69c82ed050d66864d6d3056cfbcb1668fff94afc86e9c5d5931601a04902a17ebe21b4816a98b9f692946b5bb91249634e2370503633d318a4f3c21f8ab036edb26f053a0c7a72daea184e064b864cb6942c1a541ff6f9eac33970ac572fec82d9e80502cad79327eafa486b409e17ca90566f3e44357fc148c803b119c679b587fb3a3009185f092a340964001e3d5d1ead9705f3531a32dc42231fe8bf6d8897b532ea7acdebe64620ea38a1559dedd3d108ca6a39c9e360bd6726be2e0d4b2155cb6aab644f2872339484750897fc0c691c7fb2dbd866e1bf223d09dd84feb5e33dac525d992081838cd191d49aecc4b672034f2c412c6f42b66343b55b3d6f06e803a45bb08580a30d3bd3f22c96e090c6587030c0e4a3b1cce4e156db31f6b87c49850b34e1add414ada2fa592d6a8148f73cc65c01d85659b34c4a85996a6ae758a1596b5c13456385274285c02d5c6c4e71df53fbf49c3ca712d71e4a9fe1ef6b8f309baa45333c064bf96cd77c068aacb29cc748579d86ac28a118931353fe5548de8c5fd154632ec1dd95b7fd60951bf291d0911bad80a7405fb4953f0ca37f95baef88216ec8c4b2e403ab92b5dc3e4c56aa43302a6b6efbd21b7bccaa128525654b47ff64049475bca0a1648ae16939d94bd364c4fc5052ead5fcf5ba116fe9c226ec5c08dbc85ec51411873cd680723be412051b616a2d1d7f15874f6140bf2dfb3e0f6cf7792aa93e0b56b7f4fb28d3ea26a31133e362416341d63bcb2bf8e82429ec8427702cf3e3fae48bc309466cce173fd4bed9b116c4e6dec7cd5ede8946d37802a3a48b1a641ce691d782b6c694392858a94c324f2c545bb0e8f400e9e135966336c168018a0c5e44ff2b7f43d93ccc0e340c2133f6532877f9312e078a6000cbb88ed3493ad8c66744b348068ec74965f23078133b640022a7c60ef0680cc2ffb897357f6ebead2a0ff628b347c5d65549dd1f00347ad1fc784384e4) (by decide +kernel)

private def box65 : ℕ × ℕ := (0x60e000005d0000000000000000000000000000000000000048a800001838000009b0000,0x64c0000060e000001d1000001d1000001d100000307000004d800000307000001d10000)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma ok65 : Closed box65.1 box65.2 :=
  closed (t := decode 0x1255e5fd063de5d282935d8a07b293cbdc379a9f9ab5a4d5ac06b0db341028a3be590a1cef9782a1236187d085ebd5938fa8165dd7059f9aa73352fb816b5d2cd2b32de0fc672f1aadc91b1239dcef83653f5003666c0fd3e3a8a427d1b39b652d5c92469adee59900f349371895d36c8906b53cdad68abf52a51e27a65c0e4393c8492d40819b4ee0d9fb6f8e57ea7fe7c4f4c9e8b4edfd59a3e5ca5eef482a77df49420bec471c7c88113006011826885716cc9104c3f697e62da37204c92b7219ead663b2c31ca218df326cb33f0e23e68f12647930282cf93c704660a3319f205c3b48d916b967c1047433b2717787afb1c26c78db3bcdd91f304f25caf1678f82e9ebcdff2ea49cb57b3ee1e7019c505741c34ab67b43484bc4b85901f678e64dc1b6da359822d5291ec611bfa8a9419f217f30a4133442a452806ab2bc8b507e5139f21b7b8f90ded439aa674b7dcfed14ee5d91c4470ddfbcbde9b152e25bb34719e966e8d241fc28af8983c56b5b86249557dec596a942bf0ff8becd22fee3f1ded8e57e59cd90da0bdb22fa8ce28bf5049bfed7ede4087d6b0791c50bbb9016b7f6e3f6382178b17c9b8e4cccfed3c52900858a5f9115554dbfa93753acddb8919816a7c1ba95d8a0816b2a85a0bf2275904c9eca16e75f99791163b9a5f0a7270e0357850727a7ef127eebb3af1a5ca3e6a566a335a712d7da0e2d05a8a2d13bc410dfe8f2b7a3fad94d3ffce980b873135907a11eff9af59f2007388aa0c0c7884dc6cf8ab7e3ed799b595165276e9dc146493429de09ac48fe53cf44d47effe21909e06c4b05e3eb7ea6124b68e7039fb5fb6c5f3a80c29d45470ccadba9ee07fe1d50faa7368d7ac4d978388fc492010acf13086e51fd7a645f925fbb5462d3654be542977d0837d7ef7e6bacf4db31245a9082a25da6bec809c87e83dd93d9d65202a96828df2b3f92c657eaf887988dcc0a3b2636b23d0d1e5d63a8db6cd99983953c4c7ba1c1c41960e28fc52c5a3bda625a0b522120bf034ab2a640cfe8a7cfbc72acc9e900a759a06b32e57f5e72d6cbbb3f16f1279fb231102337dc310d76e6b9e416a139f854bc25a3e093d85ba90a5ecf0a0704ce37c08f99b174030da8f2bf866b59a625d15212babc64adac7c7268a64df8d2deb544c5a86a2b2f5d6014f55c02d054268c4f780cb12abb1287b53059a0512ca45fd469a8a0bf7211150e9d26c8f421718651cba2a0a6a4f140e17dece9614fcce113c249a5a47b302236b32bd8031dcb3758ae97b1698dcba878113efeaafbbd89bfae85da54a1d7044d16531dbfa1cc0f026e480ce170b1c335c87252d016d815d699b70814c10f8b7190b45cca415f35e4fefcd63a1599be07f25fc3e7705ef2ec37272c3b4f6a116e100a217cc5168054e8801567b596057c816de466fb26571afa6e1a4a58aa47abe359c00c88a56d2053026e2359241f5ad0c30ee64c9ee31c62fa7c6c733ec640630a1a82f91e40ba5758b12e95814df61ed27e42992ee2a26d19f033349083469a4a3b55206e332363c7717e564ab39d9d46aae7aee6da6a9e63a42466801344d63baecb23c451b77e7d9738bc555e3dfc6f942a09d3dc4cc164da56a4571d644d6204cc8c5c1aee1bc106fd71387217a943fd300300b5dcd0430644a64215fb03c20226c5eddeaa89a3461d87cd5c92612a9a00ede6987af2b3df0784ebdbefcb9acebb8d46166cf3f39b10fe51fd114891f0bbc1ffa692c54e97d51cc6fbce0bcc4a3b7b7e17e0781c073c01f33b0a85399749bfe1f37486099be16da7a744bb4e3aa98762d18d5cc2ff1ac7e9aaf835427e67fc937d9747b8978eddbe433217570fd7c787522263e8a584de04c16e62f5c0669637e75c3d61c0c9635bee698642933602bda79f1d369fabc411581a514d6fe0ce554eb9e521f198a433ddc5a8cbf7848c78e6c27dd8e0cc7301abcf9bb8c7730fa19629) (by decide +kernel)

private def box66 : ℕ × ℕ := (0x60e000005d0000000000000000000000000000003070000048a800000000000009b0000,0x64c0000060e000001d1000001d1000001d10000060e000004d800000307000001d10000)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma ok66 : Closed box66.1 box66.2 :=
  closed (t := decode 0xba9536553ca90500587de672893d13873da1ea5c84b3ef7df25052800b7b1e6e1a0f756860777804b23a42c6092f1958d8e3c87c5d645a0f75005a6622f99bcaee11aeee160ec8e6ca3c09507c8444fe83ee3e110c402da296d651f87194c5749b23799cd9ae15266c9abaca3b09a52637a0dc5b5e66eeba73156585df3d60f16ed92c68eb3f7d0a109a3ac31e42a1a278b2df92f0fdc37ad18b0785f70e2db2523689bc4fa37f95f7cea84e6bf771d3fdd4ca331f6669bdb99bda352774a04a799758723858f) (by decide +kernel)

private def box67 : ℕ × ℕ := (0x60e000005d0000000000000000000000000000000000000048a800003070000009b0000,0x64c0000060e000001d1000001d1000001d10000060e000004d80000060e000001d10000)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma ok67 : Closed box67.1 box67.2 :=
  closed (t := decode 0x186756cd17a1b094ef8ad03b6097452984d10fe5fa8998747d682c3cfd8605f2742e18a229f17eb3e74283dc4be000366ea9ee275e264395bc7991157cb3323c8484a1d00de9ca8eae735c5dea870732cdf1762519e6b208d3b61b6d4f940ee9fd1943b50915386ecc70f0e6c72082cec6d5ec7fb2799c637f80e) (by decide +kernel)

private def box68 : ℕ × ℕ := (0x60e000005d0000000000000000000000000000000000000048a80000000000001d10000,0x64c0000060e000001838000025c8000012e4000017fa00004d80000017fa00003070000)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma ok68 : Closed box68.1 box68.2 :=
  closed (t := decode 0x879ec813e8ac2956cb10965c44ac1d1b1181087e7add9ed69959a6d25845d36d48d0a2d7b45cdb40cb2cf7a75c338355e7138bdc8b660cf3b49b6c9c8e5b9cfdc11c3fe83e80d7cda6ceec04bbd995cedfb8d3aec58020f103b76e7ca3b87983e264182788657de7b419017d83b69f73ee27444f34cce22b4571733232d348ad05b0b700e3509fbd8b5e0511b4dd72d8361f9257c17d9174adca2ceaad03e69b366c7f811f4cda0b50bda67dfd541f6047c54988e96890de3bdcc285b86036a7eb8aae52a8c86048583aa41c054de79d0859d59bf75dd617257b5573f9800b1058ad5cb19c8da23610bf7c0bc50f44a4f7a3e01f3bc70f55e2f3ae0ae896291cf2549e05efde224829acd3c0c123ca5e005a60e5549b65599b654df9680fef37487007fb528af65ffd3ee3117d75a55428444aacec8980608dedeabce289d122e13c29481cca1748994e4e73c1ddd06e81d2bd0df524573ad377010c039c1e9b8631524ade5637badb5b6ee0ff29ab561f819bcda694eb67612116a35cb39264b9f72b596f81bf7d92c8a60117d5e19f58f88cd79ac9b9e028f7a0a03c9b6e8772ebc7f91ca12d5c69332618b1f9850b07498198bb3fcfd131d4145edd19a62dabd9feb74d37154202d7106775fa7fc01e99610c1e9b9db2da4676c615a64788ba8a0ff772cfd9249fb6de23b9b8e909f6f6d20c980954df503dd57ffd863aaa9a8d41d002e0b2a47b2a3b878a7ba4cf6a6d44af0041527c72734163d6623a9e45679fe98f1de621d4d1b4d880102f6a2dd79dcd8eb65ecb7dfbf3ea3e4f6d7d0a2b3cb3c5d9aef5896ddbcd3956dcd5812227f7677cccd28cd11e8e574d2686100ac16b42e867b41b20f28663d72517226c2df111241459e6b27ac6000211001e17e96cf17057a4fed7ac31907dede394001a4dc087f1fdf31c285e80159fb4d3633e16d512a0d28b3b8bd8ace5c6ac3146e4fe2c6b6dc3b9d7c9463adc809902ddc60c8326f2afdd4e6c6a131084c177ba05f38e13a21f2088ae3b4a69aef898760236c56dd9413bdd52d19282be9deae961722ef06e50423a22bf632dd5a408cc583f583508cbd812c322b1f7db3d9d2b726a5a221023b6cba793aae5f5754ceb06186bec4a7ba4861c578ea117fa23760f752e0a06de75be205208a5cff7664b9b77be771b3c1e93cece6687ce836a71e0b7ab1e17b6a0d9e99a49f61071a7a6117207ceb9df7b7ed78e50771e79f61ef4c5f7f69df2b81aeae28895df00338df0d1d907236aaa12cb8a98551515dc90bdf9c8cc2883a66c13f97fb92dfa5b174772c497621400b22676a03924c3af366e0673a3ce580a3765a884e082b54bd1677dd98da55a5541cc529609c06992ae15bed27a3100fc67161b864a738fd10aaa239cb66891c1d6b2ae38ff759d129a4be707e4077c81a65c8089d60b31d92f53bc0283d2cf554c80744d633bada4ed325baa035d95e599d2b4c0895f52081f23126465f86eb57cde2b9598bacc5500ac1dcc4a21ede71283a4a4a1344569ce045fc1ead7d3ea031580c93aff37ed5729b5be45bb7e9693d43b57be96c871806eb0044ec7f566f8226551b7d65105cdb5660b800df5d9214c6e53da4a2115910f9c003abb6da4b29682833ba344cb3a3ecff949f2e9d7be85b13e3b02457541b8f1639fafad4665716b7f5bc30b9297e6f53576c4892817e807b5621ad91baf6e61992fcd495f68eaf12bd165f65801b21e1ad536e7c06a76569da333b0e938c393775f91ae3f51c8772a5f310acb126327bcffcf751c1b53285bda4459f0d3624268f60d85c510ed0bd9944c1cb741adab8b1ecdaa8c97a18fc72d36bc9694a13eeb92c028f08fc00793343fbf8e3a09b0255751ca0a5fb5b41c24e55b00a35c8303fd4f53ded47166f0e4c91a28c5698499f1d1c075225490ee5adcd13873b13ea83a026c770facc64b38b73c6c5441826bec7e54f0c62da55d73ec5cf124d4f781408ddaecc2a61a0a6dcc712870877947217cd894da9a01ff7bff673c3846a8755c2dbc2e806908af6a8e15945e34de41c8b3b5c23f988dc83502a22915909a487f0ce0186a013a38ba30d1defa5e881517849118bbd4e6ce4b9c5c5153ff804180f1487700ba53ec459c81ac80ce8d74ed75ea7025f42a0086608e3f5e8a9deee5a32657c253655348a24e678c586439f06331ae254ab58e9a1ef7ab1bd088201ac44599958abdc21d73ab0c7714c83b402ddeac870cb795bd34c800f76e107387d21c17044a1696ec5f0acacbe6a0f605e8c5a12f604e486fa0cb071e2fc36dbf9ad2c94abe435c989dc74c818bd1b1db79b60eb90baaa5acb8b84d9c5f5153089c9008115b6c5bbca793c18a68e37a517e53febc58dbc2ee73de7ebfc857eabf86bb778895d56add304b565acc7ce8165d51f3159574a323f128b8d6b2a2e438d0778200a0f6162b6abb01d9eae3228bb7afc5f1cb5e82c802f024cf5f606b0da29ace543ef1f79e09) (by decide +kernel)

private def box69 : ℕ × ℕ := (0x60e000005d000000000000000000000012e400000000000048a80000000000001d10000,0x64c0000060e000000c1c000012e4000025c8000017fa00004d80000017fa00002ff4000)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma ok69 : Closed box69.1 box69.2 :=
  closed (t := decode 0x59cc5b183119f54ca7d880d7e2493fb835074b5e3df8106c087f0512951179b544cecb92ca9dbb5c6e839046e15e0ef163be17b5643b30390ce87a6feed052d0c5bdf1d17b2e2f2ab8d0bca34e1a6c913cde301b9142927448da685b656977c69c13ccb6b0d0d8e5e68a38aa546e93e62544b3ac02b76849495d7e10cd930c4d66e16ea471e4c4c300a16fb81460db86e37c867fe86726c24e07fe904d70c03c5f39f3b5a54d46934401e24c07483386beadf62b239c9cf8ad6f3a37d97238b43457b579bdf292fc85a2fd2b07288adaddd5ee2d1e619e0512a0fb5d87c1ddad5ea4fb365bdf10ca80440f1e8863702845808d26c8f306643df5b017e9711911487761c880373696147eee56ab354915df3ad7be9e17bb586e4b7bae71828885cf18b000b39e89a834fbeef375bfb8b478037debea7740694c53540bfcccee0a7d3770f0b52c915077ba2051a3d3164304749f4e06403346d404a04945287badce60900d950c81dc5468a74f17bf662fed70a85999d7312d07af4e349eae02f5f7df9c3cf754413d498d8ed2f4a32137def65fee513d23b89de5c0123252f8d6b46fe1156a74aca9c472d3643275f80462081edd594) (by decide +kernel)

private def box70 : ℕ × ℕ := (0x60e000005d0000000c1c00000000000012e400000000000048a80000000000001d10000,0x64c0000060e000001838000012e4000025c8000017fa00004d80000017fa00002ff4000)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma ok70 : Closed box70.1 box70.2 :=
  closed (t := decode 0x1449d2ea7a2ba09a43896fe8d9a5d5dfc46c881eac5cbc84443c77d24b63bdbe9d9a11b754147232109dcfb16346fce29f4f2a659bcdd52c1e3b8cb7898e9d1312fbecad5c360b6294e8407964cf4e586fc08ad96c6770ba4b0c5c04fd6a254ed7eb5f46316ff2496f5ed56499d895e710ef9959c6dbf07ccab0e981d747a81c13e77503ffa1cb4f0e3a569efe97ef730d09a9db6db657b4f4be4bb0cdee003531b6812ec6bfb9d2f0148f331a31b4a5a93066687b0af7ad2e562700243799690c0fe5d3472bdc8901c563f6a77e82a39d45cafef62a436f0c6146040916c56bc402f892638f30bdcb12b6e21cfc641fe8250182dab6de27e10008b7b16c032c07f88b349985e1f5bf57a047b4ca6d6353624ec45ce1f6df8e3cce9a3ca6f1f3e9bd130698bb03fbe1c20f11931c85e7dfeb9a46e9245789c375c3cfc231dc33a85754f8d36550cbeab4629d9d9f431c681b5b006658e860233baa01801c59a87db0b363c9c35c4a708a9416c8f4d806933fbf58f4938cc1f7fbabf7ae6450a6a3a95cb086c8727ce3fc449cc56caa81607c099954373f76d81f5b738da7440a3d6ceb5b3696ec7e4927e91d58c418c708fdd6e792fb14b8d90289af0d95a57b0be656f9203bde4476fef343b227614d0b2e07076490aaf72ab295f12068e204a3dbc17d92690bb510fd267e2fa912c8afa6fbb0127a8ce4c0dbe9a459278da05187c109d720e7326b8daddda51441a913fae23cce2697f765ec3026383482e302eef5e7b17c4ab957700dc080ae200b935a3e85038ac5e0d1bed53ca68e564416b64fc704e816360de1bbbacec40ceb4fe5c6ab9bcc560590a547bbb7e7a6052c223cd37cc8af01b4202ab1bb02e9b590486bd8d88d23c7c45abd28d94f2fa91ece5201690108a73fc5347deed4e2cf88545eaa1b0cac4349baff90606157c440bcf3ff97480e994cd819b908f72b637f9e6f3ba7e665157cee49889385f40c59a1620a38ff7277f54f94dc14666bd319137bd7d8a65f7d346593fe190dbc4478dc003f0c3d5bad3b97e9589606df6a12943d187c10d0b2c1675611026ac36af9c19118a176c83df6fa1b2bd007f0d522f077c989beb07d995fbe4a3bd8077c6233bfd7c0c20b39b81a754ad49830efa2390d4c198450b9b4917cd1dc2ad00e9e9834ef468d8284fac94319fedd8032ccd2f6556447b4d7b511038de097bf50bbeb9dc7f5040b80ae142045c3391cbe419971c7194bf43eaaf088749950bb583ee9cdfffd27f383b63a10789264fb6b739a16568c49527ef5dcb166302a8bf4657f4ec771c7958c786f810c681830d27ffce0ff25e2c5a04a37fbeeaf4c2f85bae16cff3d60aa2b4eaf65c23bad542218c381b7aa87c40e9dad687fb213c445b50f5d9987e8885d8b5fc560adf2c123e4f7d93c979de4e5dd69494005096a97d54957ab44596ce94f7d61d0a94eed3af22c5d1898b1604a542ccee524b44bf41434654f7871e7f01ccca9a3d045d975c4b79fc1b021deb5a3ecd554cda3a80df78fdc7fc4ba27b3f07644827dd9f93a805c9ddd64ad06804d9b738c1e9be4ecefaf8cd249f4d8ef232a4ebeec4acfe6485bcc9f3452a40d063615c5c7803180269f337ee93fe649351a7174f1293039b08146e1d7835baa7c3ef858685fcadd26734972ed92533ed31038117924d5952c5ec48ccd114697ab41b957cdc6ef03816d528e1defbe3bf65d33e9ffd8085e4600fa472a65a72b9889401fa4bbf2e45d90557b97ada4ff1db877bbe72f8d374d093ea1e9a64cac824585f884e02112196e62600edf604a220c736a3916f4b257b507aba7db786356de39dd6dffc182ca1360e48444a82f4279288d513dfc8286410b3015606bdc2991ec4f86878d1e071c5cb14e9dcc39fcf7c8a4b594cbced53551245c520a9640857bcbd24cd4ccae04a35c33be594d343603219ddc040dcaf0eaed6d01ca8f21d13ac7c29cce709e220bc1320df3a7407675c8c9971b7de1503ff5512a89e28b60eb14947adc7ccbcfc248f9aef6a388ec4f0e9c50af5450c3bc69aa3c9c4c56ff21855b83c44fde822b4ed89f4c501e59b2fe6bb4b924e14f29f5c55a72aa49e6756a3bbef7cd1c09b9cc57803bb42881038ec818a30eb63250092d5b2b2ebea1ee0e976a9b2f37cbd70edcebdbb6ad8d1c623cd3776cc531612dab40f590379e21b0447029ec090b7ed32f6536680e30bd0b95c289bf78c2a4824a4f18afc229d03ffb0478082a4b3166e35f9fe6423c3468e9cf61f9df1b2c3317c03c723161c91ce7d55974e500e38820598342d84d26a81fc931548e2204ee256baea06cc8895434f3edd9fd7392fab7389d55f82a133324f1e050b63788f2df85f2c7028392506ae99e2171c1dc7fe0322982ac46aeaf96364bf24e2e552fdf782b923f292967e3c0b24792157eccd9de92e6ed40232f1d9a3738ae1502ac92ef0e8230bcc0fab8156adae7b6906a367a540e271302f84b0e4cca7f63ffc413cb3a2d8969e5b218f4f96cad526a44a79aa6006016d5c5c642c1d6ad90a9da6af4c01ae2d022944a4e944faba4b2b6659d0d45bf629b44bf8f5be00279d371d4fff8c33e9eeef0bfdb57b4e4762848152da81303fa893bacca5ab366368163b47ec30109f6462e85bc186ecab6148b3e0734fb0bb65a91c0b22ec3d6f9c02a075ab7628d2aefefccd59e6b9c1d075f0eb941e6c0db18f29b0ca95004760eae6c8304521f6ceb1bf23312ab9b3234f7b53aad5ba73ce223a19607c75648599a2443318af9b7dad0ac3a73faf52ec3567423f21087d6f01eac74938346abddd7b7b27c3a0b294e142d5104e260caf71729bb3fb53323a05d772d55c9fb5126445ef8bbec1d032e85b456f537513cfe0dc0d6c9c81650f11a6ad1ffd2f074b47ee61cd2d4aff086251408a9684dfa368d0c5836841ab9e48ad59f3835ef305ded21492866046649d3083ca7eaaa556e485c17a22ca18d8e5058fefaf957af621cc46707a315d62b136725310063d9935d2209bd4e6b3f2588fd2fb07ef27617bbe2d1f1872b82b0309e650250a43860197d450723642ea751afadfb6c8491f41e18e559504228ca2837fad884bdfbf7353516b2a91a83c20117a2fce4367eacd01b51025d19ae8e4f2b5f3fa51ede2852e19740ffbfdf9cf7fac70be02588edbf151cb1ae093857d92fbb650bcabb3452e1c240234891f2bbcaf0ac4b02825f5fd5aedd2fc38f1300b2a70e2f7d56f3f35bd86dffd5d17654d945b4327482e13ed68dc6fd5158ad964a29acb10fa0c0e00571b156ee51b33f4c2a4aab79e06288cda9d544dd2dba41cf8306c77773f9aa7eeb0f9b715974c7fd32c573b2923699dc317ea8fb9b810817c06d34ab935dd7342acff3bc4322ec6c821811fa93ba4668d3f77579315b2c73df449de6df36dc2b4853f14495cc8b45d99e99e0d17fdda3dff57312e8c2fa69deb9902d1f864ed33ec1839940b2dd3f42e7a87f7968daf019714fcf631f7fc51e125a18dc91289f124ce71ad440f2020796a4b4675110a37ee599c2ab65ff72718170b354c4ab4369af307753a78b689f401d726774ff41b062f1215be6d58730c7fe16e194359ae75cfb07f83fdd110722975913b3a3567796d4000c836b02eedbe6c559a48c3bac16da4289973b3dee1029666d025d9b995f7ad4c094b609b7f36a0444d5eb372a94b0bed8ae32449a1d953fcd90327b9eee26e4eb1490ee6bf54e5acebfa6bfdd6be031a4853728c15d8db085dad61fe7e748f554e30cd270fd48dc8a64cd9ba87d39702eac3795eaa2f541c4bf6c0867f4501369cc06236fe1b1bd901c15313bccad4c1ae2cd9463e94b78b9f4c98fc5419a1c3877b4639f29e5a7520f871ecb82c5ef02389e1c71838b807ffcbd8f2e89b2c9aaf1d5989b248774014b403e91611689b11631a40aa7cd88ddd49f856e4271a9cb79b988efa1f2f83c0e931bf33a5366563b29d81885a341e83442ba14f77fe2a5545cd36e5db3efe7d6317f3eb4944fff1637080c2927a69ba14af91a80fe8d25cb1978a48b4adfb071512448d2df567707c97d80022082079d5e7848a0d5144af95d8204b0531aa13abf4f0b45e19ce24342bd1d172e25e32e4e61dc52fb0196527a95f0aba0db19ea4e6385a592047898784b87f98af65e81f65075483adfe4ad09690510844f570e76eccffa087e417b2b93c45d5) (by decide +kernel)

private def box71 : ℕ × ℕ := (0x60e000005d0000000000000012e4000012e400000000000048a80000000000001d10000,0x64c0000060e000000c1c000025c8000025c8000017fa00004d80000017fa00002ff4000)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma ok71 : Closed box71.1 box71.2 :=
  closed (t := decode 0x2c7159d9878796f9cde9278ae629ae4b0e6e90c6c55ffbda0e62c1073e6f80890a0c9a2cbc702340ce50e05105788b5b0e1ff14bbec1c6df11ff2a75366903f46a532819a7e375b7030c79ecf219b2267f4903043ad18474581555d43a99add095e8312fe3e366de6c1cd87eea1d4af6c3b8210ca9fc4c2a1c3f34387d6505a2e82f0c00d347d03f069d8aa1dde36c931fe7868b8af26ec4fd50712f823809533db5ce9512cf2da945dd38263fa1f848b5225353c513d89452a809c7eeef3370643869c2b37a2b655d46aa9f98a2db5f692b8d32301ee04a482d4320c2d92525606416db2a7bbd27e8a62d868075ab975e2a89f340370d461ef62d80be73ac3f6264e9df1b688ecabeeebd67e15f9b8956394b77238018e3fd3737fb51b22f141c3d035eaa07be2cd2851c0f36d99c44be771e4f08dda038064efa55438252d37cf21517a16e252763b930a979e9f4845d9cfab719fcd51478e23f49ea9528fbf1d475ff34fd6627ae6b0bac6f33538fec896310bbb474735745b010c64b9e813fcdefdb5caf56d632374f844128bc5d6076a6fc4d9311014623506bfdb686fb65ddcc185c7c9865da695b22b61b1201effdf862cb24a7a6ade52b6d467bde9dbcd5c2d85f88492e1cdfca45aa26ab9069a4106950c6bf10ab01bd27ea2ab077904e39bff4331ef9c3c2ad5a0a9e0235ff3d4c25a7573829b9900bfbbba43f137e109dcc8841eadea6c80c69d790dbd86efffb8e185e791ac6cbaf39077ee002afb9aed90d71221f6ef5b0e46321b3766c78901e970b548831da9fd0059c8a45218cadafc12b199ed396a76c8aa1701cab1ddba76dd0affc31c5648166ebb25eae85259cb6e996e7f995d8215fab6205867a471be40d4f12cbf4c764e021e2cef29b84ebbecde0286975e27a3e45a4ea33e76f4e4d5a0e07189cee69e0f104f70980504b33a0a2e31a2970fbe8f55c80813990df85b1817d4475934d88af1f0721d0e859bba7767bf113be63baccd5018001615aad6d750d1285f4f5591241239eaaffc91ae1f9cc259268c7dd857e5363205ef65c5e7b61450b783f9c25741b92cfbaf3c05f90e20816d218c512ae489b228f03f8dc2d304898188894b5f9830d15127fe9ee154dfe05b877b8277fdba68621e7fc150f36166cb99847a16d03065ed14c79ae5772df103dde9ef39711293d8d5d853a9e69c447ee4750e38ea78edad6f95df69d02fa8e052e32982512dc041cbf022fd5df1961f76f10b6db6425edd9830dd79a2e540ee32b0421c9c52c8d326b2bed9d0642428caf07e1e6a8f772e6ee8027d767b25aee7a9ea9dec6d9f434adb6c7f63c9cedb677a09f8b0aa50bb8b7680ece8d86c3f9c7e085044bd5bb684bcd949988874fbb2f97efc1738f8f73eb3d2c322a5b84e0307ec87c1fad2ca87fced64aff6380958f971dd9546db4fe0d3b01f466cec61218703966504007cd39645e82e61daf60bb375334f91ab6d6ea42a7e5d2e44861ac5306a6af37c0cc06b182a575ed6fb24e11f54918eb29f67569cd7637caf26205aba75d0a6627e6d803da4e423b16fbe2b431da318cabf666afe3fd03b997c43674255091a1da9278d0c02acc18081c0035453f6c85ac7c31b589eeea2b9202aa7494eeed70084bd30f1c0984828f92afdd16ddb0559b8af2958cd34c019332cb5bceb0bd373d5662fa05cc1409e5c78d8fcde9373f48459ec66a012b523d543f733c76437c8dd92bb22c5cafa10f229cd91efc1d6adf6aa47a7437029256f27d20f42de08c3cf6a42f44e95ffcb100828d5109f52320e77a2f693100bce4b0143d9c22954b65e6422d33a666a71f59d7d0c249814f5abafffa352073fd790f7a749471fdeb422b657b045c1167b3699bc40f865015cfa50a6e0a140bd6206aadb6d283e867818ca9712b26cffbfbad1038e0def7cca89471113a424b3461bc4ad496847e97bc4bc6a9727c7812855ebe07d85c7739dfb6d44892d81a6627544149bced7f5e0db90777dfc57e69dfd6e90ff5794a7168652c45f1ff9b89d145b80f55f38dcb78e53c3f7577899a345d2f8107833a7cdce07329e8d5aa723e1b9b346852b8a6be2ad1de092c36559f8c50314e06c8f5166fee273ecc34f7fadd098f90d3c0c6b15394137e18be9a9c41334dbeaf3af637971c21beae24864165579aa9c846ab2468a25172f5c40f3e3cd9cbd88606b5d0f818be7eb14a6ad7fab8076f6b6ff2de0c2e46e0292eac8471f45e41823d4009106f0e806a76a23c54ddea529cdc5d379a65534ca5ddf4f6deede8f511ce60c5e5acac1308d6b6e74d60d406be98d1fb731bc0395742352514dfdb6e60b9a5df060dcfef0640a59288e0acedfff2304003e1cc70351a719aa34927bd12188888a596) (by decide +kernel)

private def box72 : ℕ × ℕ := (0x60e000005d0000000c1c000012e4000012e400000000000048a80000000000001d10000,0x64c0000060e000001838000025c8000025c800000bfd00004d8000000bfd00002ff4000)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma ok72 : Closed box72.1 box72.2 :=
  closed (t := decode 0x579cd0461cb9a31e7488a78d99bd1aef95759fb2707a3e3d4c194b8cec4704c3cb89051a675cb25a208cfec1443e5f8f21503ded4d549dcedc3254f12c99427cdb9ff46c4b959ddf9a58e20b5716cf7a90ef4edd5fce2ef484894c391827febf4d5fb0ddb5c660d6d049922b3ce8ae5959d9ce997d0171c44962b4cb7767894dd7bfe169e45ffcf9e3af15437c37d2849b753a4e231bbb97f640daf5b3a54356c21e6c5eeb3e11b47dd1baee29e38f49ddbedd8d6b327405cacba541ac1f15af4b1d5717f2aafe25413eab70ed2039d1ebc63644e336fdf5a4e72d7d4cf7ac8c80f74a48e1c3a4dcfaf0b25857c66049ea51f4b65037da1db77397070c2f0d6133b0779ac2e606dc9cd98ac90048e452f5e97a4f678824ebfc288b9df79b17ffb76940977a1323e1145415e71ec007e0108a593f7844777eff381f042b11656184cdda89849de77b25a98af90b5e122fef9de79bd9240ff4020d7b35831ad512bee463cfa351a24949b810f49aef847d41c239e730331de2f0a7b14e5b923e104066986250c2c3c1066f57bfbab14fea0e8cee2b433f840db13e1b64455bf43cbbf92c8738743bb901d0424996a2caed4f91bf4c73b89782a6304b52f101befa8ebf77cc4636a7cddb20813cc74a54b36573d611a5c5ccd5911c6887b0f8dfe51e7faec0c00043d9b8660140f60d66ae866ebe007b0ce19b7dfad98a8e8cf5cf6290904892e6bc65a2368dc7d3b83e8c28dab6a33eae604a47ca713c89f2ef087acead30dd4ed0510a7511a67bc634c1f7aa73f614f9b1a6c0162ae2c5261c8e96fadb79c8e4dad6f35df48b86e935f9993436d95763dcacacbf6aa2722ba7b952085f0376d2e31e35c397fa3964a0e7120d6445ed73595aed3d41bc93282bc63ea7563b6b11c4f24b6bfa4bd4a2ab4d38dd635856d0d99330d76aa6c446cdc5283409b73d0650985f57cc8bbce4d3cc2c51e98ac29d81244164d620b227bf3d30ec472aee79e3db8302fef8fc14d2cc924567af274d544bd8416a12c904c51b7b4b4b59edcc5138c7bff93121a96137a7638d23147d62d75c10dd85c71e13050b258c9ff42eae9e5cd03a5e90112ab7f85999a0b9d22a0d861cbf8df4e7ddfc5c45a3cd0e25b150005ced9e7091a6ec03937308f5623f930d9a13540dfe2897b811896fcffed853545e06924ff90d1660c62950266948c5235bb37cdc7e8173f17adb3c0fdd0603ff9521afe631e1d44ec1250dffa7f41529792dde030904958f848b821ea25609d8102fc35ad73c83cc1fe1f3766cbeab46129ce4120924a91e6e0831ab8ea5f263bf8d0d70a9fc05ad248394f9cde86bace48df6618a3aa1c546cdabe3cc0042661342ed4f267d2e84a5f76c0a086ce8b826a905aaa1eb755d749b0deb557e1d91bd394bab86cb17ef242ba744df825e81690434c52f3ec3ef7952e00a8c31eb0bb1ec15b129610d88db9d10fa26a2edbd274ddd092aaa3c847a68b781f87b48e69d1ae8eebb88c677d315993ca844365f9a76ba828fcfe9aa9ef3e87e394cfd660efe92ebe9a42c6e963afa3f6c423ab437aafb31806541216db43e1013ec308717038fbd25bc072b15700d8729220640e372d4087d0809fcb43babec4505ad96634c27a42f3d8518a39504f0dcadc8f8b9263f2e86027a94f47c107301b9e220687c7635a61bff3fc917d409d76ff78b42337903698e078ffb31452c122012378eb2db245d374a59b04c1867024f90addb2fd70bc10b2595dd221ba48efb7c947b054cd06a409b6f06ede58ed43a81665da9e57000d31192c7e2beeb9536afb3e4f193c584c0b1c245f146b7b3cd79cd157099857d31999b3862addaae0ee82593fc6d41513b812816d94743bc6bd862f937dc5bccee2512baa066a797a08691a3d5fa9f6a683fff6e33c8acf79e93001db620839ab9a7be9298a8a8bad7655c6dbc0823c3f3c394d38b664e857dacc67658fbdeda6cf9703ffd26f227c2d8b323bf83519ca348c356148cdf91cd8b7e817d1baead41b7bd2dde1e93040d1fab3d61b2e25d8cd2b5936de845dae64e0d8c36aaeeea1ff925c28ab27b54fff4db1caf72bfc381f07a02ce13443de7dfbd88706b0f15cf172501fed85b43c852f7794ff4898b1cf386b4aa08bd9cb6643181fd9b2d7e4a1b924fe87db3ce2705e4cbeaeb4bde73959c14679da76352eaff401340915d8202dd817f581c1f2b2f51c0c4b849af19dcccfc9502bf0712e62b4088b382601efaa09a8179b89e695c90aab5361c8953eea6ecba7d8407cfa0420cb7bad7f4a8ff1a927452dd6007a60376319a331efbaaf94726a87e2a9f3eaf510e6842452721cc9a36a6fe99bf7bf55a6158b4682b7c13effac4e310ef8367a68b3ac794ec252f06cdc69e3e25472b52b9a991035030ff0141dbbdda6eae53c325cdc4f34515ca4f185a51353f60bdb2aa301695703926191a5df8fabd90a2fe6db8a7f8a2e475b4a9b7cd4c66ac646e4be2f084e92738f5cf22c75093c41cc22f5682a4fc6c76ef70245480977b0473ed94eb883a09126dc34b12f614e7c92fbf4c15e3c9e0efdb52479a2e0289318ae52862e886f4e7e332bfad130994557b2d96603c5a83c281c7037d65fdd35ee23d4bcc92ae466b6aeeaff0357c88e963b2d87d61c42b535556ad3c2641a93207e20bf0e5d715ad8976c9e676bf1c735238fde29bf250a57096e8d83777558f5fa0a4801b9aa243973e615e87a8fe631ba473955ee7aa187752d48992f1c4b31774f033a057fe5816745ed9cce07309eddc23c3af4866d6d4d7a32409d1c6723dd11d263bd77d91f566e720969b45661e62ac7297c019b651b9f9180d9a281bb6d3a5060d0b6bd4781444499b2c52f7a8f31fc06547bbda5ea4cc7ec8fa6cd465645516f2d9e5d568b577ab874d3caccb548948df5d05f6410eff5bb49362c593a5e76ba49dde5f4d67b81c17296fabba29e2971b5e3d5acc153cc44a297569584c18323e22c53395d878e1aff1a23530040f987f767b68) (by decide +kernel)

private def box73 : ℕ × ℕ := (0x60e000005d0000000c1c000012e4000012e400000bfd000048a80000000000001d10000,0x64c0000060e000001838000025c8000025c8000017fa00004d8000000bfd00002ff4000)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma ok73 : Closed box73.1 box73.2 :=
  closed (t := decode 0x6d80dc0bf6d9ffa4393614e39ab256c31ddcc3c5a0760a1120ef6f36aa7747ed933b5a7d4d5e58e94add301cf0fa6c45a73987644d201abf9fbe0d02ded622d99fa4afb6473b1f7a66387370847d8dc939743d101d8e7f22e688f79cf9cefbe2a93935b96e6caf182523d6fe883e74c7063b8ab587df9cd810c365c8019563358c56174dcf8cb42c3f19689a0b2108edfd15d330fdb5c2fd666197474fd5dadfeb9a2f863703d170027cd562e40474a9f4ae31d4d46c5e3bcc4278766668f2ce35dc47893a3d0bc6788ab4c7c9cee220e90a13a0c1b6c32deadeefe8b7a50df09d9f804e2ffacaa06e03121d05342c8e00cad7fc93b15e75082b156ff67243be967e5536dc532af478c0eb8991d8828eeada411670716411e6c3635ed2288ecd90e607ca96d0e12f7b966c5aa0da3230f7efd700d7f7f08bb21fb8017a3209d1e0e8fa4042b75feb97ca1ab94d83e701b492bb55b707f4c6ff3d1774354d4f89c808c8600dacd91bce3e7413d3b6ce8b1f0c7d78d4f454ce7e0713a7462cdfc1afd1f90ef5c0cba741c97fd7b6117a612ce10ef06f769531e8cb31f4ecb506a708eb260d16f7ef50b4db99a64158d9710cda8ed7e2ed4d197af24c3023e3f1933d5a42937f5283854951566126afce4821886807cfb63faff53075bee954034a62e1312076e9a3a97749b9a1542629698bbd18ec999c5f08c7c7707786a4f623e12358e1f6afc7d1bd71db9cd573ee8b68fc6710ed16c5fd0d5e0236a08a31ea0f1bf9bb68cfca8f4e0c229555a680d986384f996a32d8a83d4e92a08a5479db0800e2f33c3957b8fc5377633dbc9124d1d32bee7eae54ca0fb02be9226c0cff5b9fe92df619d7885a23f8369b24cc53728dcf7fff99d1aa1db20d08dae458c174bc633fab6b3f08d597831a56212726a134edc9df0493f2e93974345ffaf6572c977d1d1eef54f8c111b6be0be55c16f25d238cc4b7d8368c5e6f74e7d5ca57d35da5bd173a9a4c3f52f495ea52496408b80dc536bb0b46a5099b69d6c9bc655bc214aeaf4f3dfc93523430d88af523e31fcd58a3a807cbd45a6514db7cabf62f2dd9a4b0583815b00fb304eff6fc1b70968896b57885ac571fb3503c2ef943857fb5ed13b82cc638bec3e1e9787d71d6e8f8715134f879ede9ed6635a884845049b84d6ad47489b900e9ba0662f53c9259db72a3151423dbf3dd279bd32793495f28187968906836f30eed3b178d6704df93bc8773721997f371c8e706eabb86015ad2d75b5f6a086a3846d2e7c2e58cf28b9d004ef8aa199aa58ec1bc3ed656d451ec94a0bda61fd75baebae3304589d12302943973e537a3b4b124df46aa95b16051c8a40cad602579a47f37769e32af5065ba9a1e046f239974b9f209644ca6e836169a82bfab4adabe70fc38b02bc981b04924a8d823e818b90597d926405dde966ec1b741a8e5b73698d91dfa95f32df13340c19b660c17eda1d7e270472f0736104f12a6ac8f6468b2484e2a877d66cf7a5781dacb54ce3410b403493c5540f46293e17e453fea478342d876f23f48ffe8d903cb2cd4919affd6f1cb5e86abea746c37487e0e0566233ea0753d0c92082758e7c7721c9226e3b8ee0ea119c7cb1383aed047a200ce410a87fbb8e4263001f686107b1f63a6532b4b66f8bc7b22c7444b37538447c44f7fb492fc747bd775e0dcb38f760322132a3859c5eaee082864b023984db1377026998c5c878fc200f713429993d35d8e9a4d472ce2ff2c226249e3e78da64e59bba) (by decide +kernel)

private def box74 : ℕ × ℕ := (0x60e000005d0000000c1c000012e4000012e400000000000048a800000bfd00001d10000,0x64c0000060e000001838000025c8000025c8000017fa00004d80000017fa00002ff4000)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma ok74 : Closed box74.1 box74.2 :=
  closed (t := decode 0x4d057223c0b05ab826f1d1d908b29a6ffe839907c67e9cbb97553e02236eb234bfdbd39bf5125d38fcbb838269dea4a5d453643b5943b36e9bc3ce5b2bf5b676f99695f62c36b740d752824db4de325a1a6ac26e22df8d8785183d5eade07a9d060aec447307e679aea2704a80f4a15f0c89ddd9584544a6b57cf746b733383e1762fc4fc2e1d1dd87f95744d6ab83e8488431db9a806434b307dc2adc48f667df56c9906bdbaeb59b76a96ea371a31a9c1696291c437aacced26229929f5db4bcbbb588f2e0d7d660cd9d86d0c5896aa77ec26ef0edef1daa404cdddf00a60109d087137bedaf5d416f50f1f58e6e40eccbf927efbcce6082d087a420081911d65376ae5b9c16d3cbe7c3285cdf960d40840af7503b5eee16b0e7957130b3f6cef16f09ec3e80c2996f12555f2881563de810feee9e3a7152409f5efca0c68e2069f60ca9758430f4153e18bf7d1aa0c4377e468797a12018244c6a53acea463b7aff2da80c671ffffa6b0d8ebfc0a7a4d6e7b745cf28cdc693281fd2c0a35c6238da6d4d0be6c4bb74d633f81d13f2a0f89b24a6734c532a958310457a890d94a66afbde956c3083cb6a5cc914924c55be19f1c985742eb356c7aefe196ec8f460c551d44ec87b6f1645692f2de6b5b0e148c7e813333c61250cd3cc58962dd11d2f57571b21dca3456133ba36a88682f359dc9abf9a2a7cdad10398b7dbae6f47679caceeaf8a6cde8ecf6a754e7daba6d6154dc56576deee0311fd9427f2055f570a2385086776c28e484335dc10b5f466dfda53e236345ec090e662eaa868de1f0b669bd2c4725d483235286a86aa97584fb778f798f23a3ef6113e85ed40a3ccc24c9d1b4664d770bb8d8fae893eaef4b26bd5f99ec8d52895c8cf5185aa38bf557ed4d5110b916b5d8ae405965eb84ee80ab8f41bda7c35009efc22eeaa7fdbe098590c6415edcf0019c8ff7dea5232cb8bf461558b948c7815dc23f763ab334c17f726dda377411d43bd89bcad702f7b4614a750a4fc4774b5295cb44ec67df25c9897d36dbb28ea5bef298fa30831f033a4b38be8074259cebccb87240925167abc2fcf171a5e53ed644572f8fad79242981d86f57325dcf1ce32c63bd45e978c0e99642) (by decide +kernel)

private def box75 : ℕ × ℕ := (0x60e000005d00000000000000000000000000000017fa000048a80000000000001d10000,0x64c0000060e000001838000025c8000025c800002ff400004d80000017fa00003070000)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma ok75 : Closed box75.1 box75.2 :=
  closed (t := decode 0xafc8c127218cf3bb97278cec23213afc94366c4c44684d50ce9d6fc087b6bc8127fdfc4e378adc480d214b811302781d1cb5d87868ba487f7f144a2d12d495a09baf08e57bdf3245ee7d78caabb64f4a1c7e35fdaf71ec724b784dd3b754b00752cbb0aab6eaf2e41a5df9705d5d0f6bf2795a8322492177eebc6875db38d3ec44c6801b19594c93c93145dd51c413f55cd55ffd62bd16acb4a23ee9e5fd16be210f1d3f726b60316b54255f916f338c66524cd8d61b59da43ee00ac0e474b1443a1bd3449500080214787063626dfd1308fce88a0572c1fedf58ac414156405ac79017c441c4a965779c124f5a9670bbd188a74c9e27cb3d20c67e00320d64f6226eaa5615166920a7940e4bb7e42bd6333954081163af08bbc9c8e3ea90d30a7b9fe4316a2219a1c346152a04c098c7cf154ebe7ccb375f9859da75fbdfeee60350141e646360e5be594d6f6d371e644d9c1ed83d5fddb39ee1951637478b18fbc909d5f672bdbe13bfb5ae58d23a072425d62f322ceb27bd34abeb048bc2413a7d236c044dd6be54cb52a2bea1a066af25fec0bd8358737104d926f50b2428fed6503aa2fec362ed7c6358133bfe3275467eb1637d7cf644cd4627a7811dfd4a9a42a80e38d295786787255ea7039bfc47e0c29000e1f93bec6a63c4742b1ca219cd3d77383165a86b54b32ef0eb7fac1fb75bc07c5b80eb54c1cdd553115bef2dcfb484c80889f2a1a9fe458733d399b669db56aeeb95564f10d7a05f2295ca1adc8ef396bac55ebd78d614bd3d14de69dda46a75b2b3277dab89ad18dc1fe1dac0daeb5bc98b1a48ff3d8e1d831a9b33e79bd701708db8b225b479920407d148ad40a86d2b8daab1db2935cd4b701e48d7b6ccb45dde5fb966051efb3e7249f0388113bc5e917b6d1d0a0cff8e8039eac3789268963670768abd33b43ef472c88584de56eeda02e820e720891e874950f2f62e66307a5169e7aa112fbaa8b24ab29572b0470f18af9d78e937366c6477147958ecfd88ff3b03ca346edb74b364cc3c05169b1b13ea4009e529a204633337b6b6b040484741c712b08e751282a305bc8eed7ff62eeed318e2629a10b0580d4a10e35fac34fa9c72653d22b4cec89f35cff66b741510f14b02250249d07f7e334f52c61e81ab147ddb7ead8c56964ebd44afe130b3a15eca87cd4928c9890455cb009f6c1a120defc92fd06b31f36eb415ea0ed594b447b779ef2bd7dddc3656b3f18407b92ee36a166c704f2bbfcecb813fff79ad19c5a02c9ae9c2f6f1022ee3a4650e800547503701324d31e9a608f7977880a6bef2d4f392b6e0330e8748cbd4e547d870d9a85de2ad4cfd322775a050d27f258b926806363a660491bf69169d785e9fea5505f4254e4653e6de2fe95af7964375f2dafee6bd104fc0d5b0e82f10ec70a92efea260fe06ced7115e0682cddeea1248c96dac5928535f586c21058dd5737db61851376e9ae5bbda5595b0a75201bb116cbc357b4f846090d7974f6eb1c0f568cd3380792bfb462dfe5582f5f17d654aadba2c16d5ea94da5321184ab20638433847d6ac84adfce758aa0a9f34ddef5de9b0e6ac68d51d485cb0d4e74fc057a0e846f99dcca89518db999eae8aa574afc4c3f3d91074042b86fcd4a468412a0156ce9731d9a9269315de95b384d5712705156642e2368d50c3e7ac554a20e1d9573e061371f20ff6ed14b9fe5fbf9a2f5b503a8dbdce2c31e538488ff0a4e4c63de823e27b462a060fd73c1046fb83ba1b1dd03dbd3ba51c7e778b6d4510eb6d9b39e444664fce0bb4df3a7fdcf9080953dd0330631a7c474cfe0d986af4dbcc7bd0662c1996eebba29ed95efcfe938db7d261f31bbda177cd3f378bc28df7d3d37c08e74859cb01834f884fe3737d5d8486bfd6079e7a125ffbf8130dd01aefb2b5d51099b8167711702a0466c629bb8166e6c98a0c152b23e4972a2be40a4d7fa87b4bae7b255ee988c5c8cde4df46285fc2bd853c1b52281ccc0d7b3d34bbd2d627f47a3ba1555d47ec1a4d57374915e31ca9a7b45a332fe4b8a9ffa864f6340c92bc211b312861dd858d833d1c968f5856dd2fce74741b23360267de252f9504654f99950b9ee2aa09210c37838cd8e94b41ef716d59b38adde1823b9d24e074977fd93df6ec65463d22e7a0a85c95d89e43f70da5659ea54733df69eb1ff60ca1f1d6a70454ecab2fc8f6f8eea617c4fc2634a12362af552aa8e8afd762cfc0cabd2e7911bdae971c54b3ad631170df7847ac4d1c1cdbd579d9b20165f36ba56a3c81260ad54273dd9ab6de1fe29261b14ef1b1b958adc00974e2a4d984370d7d6d055afd588f50eb7f91f1439f21f628a1c62af6823fd9e8e0caf4b93cbb1494f799be694ebfd0af4f426702358e0b54c62ea663a56b64ef4ece116e8fa5cfde99c723e887b7742a04e9eab5cd5095afca7eb25749e5852b5e4177c58f1641139b61b2ba18bcc65e70c014719ea7e5914c98850a2f15f0711c5f714ce4b5030cb5cfb2587ff3baf4c7617258bb8c7eb50d1340c05a3a25c92b371362b34388f5f2b73f3cd553f1556b5360b324d9af377e7d5e360c48910765640376c8553337db6ae40c97286282e7c8b938b0feed40c9dda7a4fb17f331df89e96e55e8b307f4fbd1bc683351b1ac464b16f04bd80f370dd339ac0ba1ea89cf264226c05798657b7797117787038fa5113daf4ffe49e0dc4adec4687c72a104bedd9739b02d41e3bd96ff449b9eaec29c76398e502a5d744f3f72a478422a36abeab638e00595ef43954b2b9b4b1d58e50ed4b1a670f56b42e09c740f5fc949bc20249ee8f5165903cc4fad43ebb8f85904411541493920fe2223664a2856ab88367ce1b1458ac5c409d36a741d2409d842adf0920583c929b32ec88b2ca0464549969d0e083a05bc76040d220be4774bfbea866d5f3aba2cd332091bc2ba73479b6263a7eb59d56a27f24555809ed8617c8ed7de8df778b1e1976f42e05eea1bcdbd426d69d77e45b6d9df34445d36209269f97b48119fbaf9061925232f92b12d8fea3f5167e07926961379ec9ce68fe94305537eedd4e8a2e53070ad2a5f3ee968b939e29b34ccbfddb3da4cf5e5407906a0ad4b9bd7b1d2cbe0b7030cf7ed1627de19142140f473654740da6ff810ebaf22758e4fdbe0d14819853b1223e6023ad96655850dd061fe79009cf2314c555b998c70f308cf1d4e725fb620a2daca6c2a3ca7d0b7f1a9592b4aca00138fe835ab5e42e4534dae1e3f74e440cb45e5e12cc286ef41609aa36589985e885d5d8c9c4feb9579be5de77784de529b7172a836b36fc53225e1f63fd547cd27fcc23a6b9719431f4c654702e071aa9ed62479f4c7b5bb0332e0e4e13d518e00e93032b16c49d2131b6924e6ad7147032c7a65b3cd272a9d8574bf791970d921853378064460d93348b614bcadf072888488337df7b97eb2b85d4ab662de7bc622e0f965c156492ed06051c63a9673feb26c7f801941f6baa65d70ce0be9d192d9ee0e4d0598e0beb5ebaeb794de19dd2280c6288b00f7be30c858fc313542af90d6d3a04cbb72f976d483fc9c08a513860db03747a402ffe845c757f15f5e62b6d305ed8a667a9baabd55b9b14698effe5e5a129e3524509cee70ad83a9ee53a42548cdd0a77f059d0964269cafc8a1e5ca047ea34f873d4fbe7d5d169a346b8a704270c2f40f8e5425e514c57b58eda3aa3903d2857887f3f7ab1fc638f1706f0249ca354ca2af0523224180876affcb23315830730ac66612866f7d2e5d1e56af7d453a763c5babb1d72a201aad9693844d6d13ebcff10079853229f82e72a79a5f3d802df826705405a8dfe3f4f48e03d9fde4691e4b0548865d1f4bbbeb12b055b4257b1f63cb43c79a9faa08b6478eae7f49ae72324ac3ec6e19afbbe010de6309d721b638eeb26f09b93bfe24577f8be23a6b996ccd13cf2f9c5ec2df51857a6c9a4a5f53d54047b4f83b7b9a156ceabba0cc7cc9cbd217c02102f799f0821627e31dabfd9de904b6fdab86887548098d04238bed1c42f882c19ce1b7c1305070267cd6228b9f24dd712bfd6d3920ccbcd3d91223881c28d9fc6f17d193a1024f73c38bcf682ec0e6c3f5e3a72f6710305b1dbe3af03440ccfeea2947d981303260837a867a19819dabdadc45fee8e73ed5eacde80f14b9b9dd1c67862ac086c1a50afd6b32b435c1b7538e108f854f404f5305d11a5c6351a6797cdec60fb6154e67a60d3b84f210e32f66f087971bad84ef3c27d71e2bb92f14e69f9729eb174eb068a3891651b6d162687cc89c36bc38cd6e0de7884f019192cf8b9a938e0732591f46f961beaa7d51a588fa15d3cfe405a47a7ba063da144e6988b2241848fac506e77111f3f70d49607f7ee05d346129668b33b0b81b6e832b0e10aff2764f80c3c2fd75967cc883822fc48170fe0aa9bd9c522dab2855cd1226cb8303ea48ed96973a2de4a7fd49f) (by decide +kernel)

private def box76 : ℕ × ℕ := (0x60e000005d0000000000000000000000000000000000000048a8000017fa00001d10000,0x64c0000060e000001838000025c8000025c800002ff400004d8000002ff400003070000)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma ok76 : Closed box76.1 box76.2 :=
  closed (t := decode 0x690eaa5c308bf9b149fe6907c4456315d66b3bf5e196e04a8d5a65d3fb81a46d29b560b7b6ce28edf392099239d9865c1c5df730cd1aeb1d6b91fc91747de2ea6c56e7f427f3ef6c83698bc8c903e803acb83076a6ebb46446f32cd723a7af9ea7ffc0a79197897d262e0c1697315223431e9cfed5d46d1f953f0eef2ef6412e7b9833b44ce958aa675fba109d8436cc3cb4ad86f647857be91b23c9fbce8cdad5a44bce2e63e96b066dafb9383dd9372fabfad894823241793b4045786c5846ff1ec6c74bbd3d9426d6e756db6b573c7a3f2f8db2bdbf265d420a742d16081ff19ba66eb4e6efbc250e6d3d577ca658fd98dbb2730ef045d81525dbe0dd283afec75202da4eec358fd37890065a7393a954845b3753fe520b4b4e66008149587628e6170df74b70704f82c90bab270e72aeb707584448f82e08ba02ae288252e44f456a46e9dfc4dbf103dc80ed2e983ee8083beb358238dadf90ee7ce75f864fbd2ca096431b445d7e52c7d068fd8387ad03a9afff06f885eb22b51c242e6b67526e19394702e4d8d92f0acef02fae37ef7863caba8c0d41d9602a7fc9560c92ce5d849962e96f551f44e275272291a7dc14a80369b438fc52de0fdb3b5037c2aca0baaab8235e0c36001d4951298c52425645df07342ccec541b927a425457dedfe65ab39a32897619ebc6e8716d6a8d59869b94da738a5e1823e5270975c16438eca5b6756d1d3697417f5988dc3964566bac8e39b79c86a5a6c024300ed56302f5c65e9d547cdd3bae29b2144fb2efd6788a0a920bc64d2f385029451f222d007a3ef8c481b5f732c1ad23f2ffc942ac8f9c02f3234c934f755fad5ad8dad55c7098de3beb3c07f36f43cb9b8f1aef1308c59b2d48112d59b944681ce52d7e2f479676d1ba3ae4176d7074f91885ec1dac2cd189dbe3c33fddc9f7a78ce1bddfeecba3e512a785fd14b489c3c77d17d3e7cebdc375d88086b5c352f2d93780d793f2f6608b41d3fc82b5e7f0b585f804369a7fab322540edb5f4e683e974eb6a49a7fac7c1b29a77c1abd010dc7da84b992a1a5100ca684e9d73bffcbd8877e96e843145c5254034846093c8321e8f6b1f7568043c3d71ea56f82fa9858e356ae358ace704b19efda1880bdc94aaa0dfa0b4e1743768c30cb3dc306b06149b389a818b840286c50b845b56096891c0bb557ed8445117f0efb3808729b1ef2fdcff06bc43afcf3cae2271b07d64327c54313f746ad46542c262147b36e5) (by decide +kernel)

private def box77 : ℕ × ℕ := (0x60e000005d0000001838000000000000000000000000000048a80000000000001d10000,0x64c0000060e000002454000012e4000012e400000bfd00004d8000000bfd00003070000)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma ok77 : Closed box77.1 box77.2 :=
  closed (t := decode 0x1f92b75a8f361b376af930113de8c7a97f2ee69b7e0edf31240f86fb8a7df2d77674899d4ac324371ac43709a6c01224b3c596f08874332cc0612355da37e531e0210fc18a6c65823e133ffd909f7586ad58efa40b90d753776ebf2974167a1b15112078f22ca9287ea0090523cb735e80c18972b4a9cdd4d80b87d92822477c2c9979191eaa10f97d24edcbfe4e9063edd29b6d16635b5df610ce2fb21e34d56fd905a1f0e49d971e66e3b8150c4f3e9c760755be827282a3e53f9121e85eb607b577cf6fdb103cf8047efaa866c9d3f88813613c629582c8d84143dcdb5c384be895c863110d1c966be6c3cf36a2ad843ae4134a31a2ec7f5a1372ce3f5b088004a317ed0e0d7fd5257ecd61fe7b168212ee8697a95a72b577d01882ae86f40a2ba77502637ea8106d44a0874e965816ff9d473d6dc1fc63f7c2832abc3208e0aaef74ebbdd085a3dac75acc852ee6641dd15fcdba9623f7620f94931126831ec268364c0cfb0eb64efa2273eb6a516b703c91721a8be746eadcf9fb07d5d1d30caefc69fa5d7efcfd91431000b51b8d48f0e4df22c381f7aa9475d14a389bbebcc75d03b9656d5588e492be9a4d87c669f1e7d48e87f34799a97aee04eed3e404f3a22c08cc9737d7f0435dec8d6b6d26ff5d83a49eeee7c3332aec8e3ef5c61a51454c7fa4d9d188ff44903a158ab2d9ddc09811c1f9cebb974917e875504637257412a1dbc1c017f319db42bd86a86bb8486d41995e45fc8ae02a3f245caba9cc7b66ab82b59460b796cf36d00ef2d6838426117450dbbaf74d17aa10092f890624a192dfe6ce3221f4f8a14ea3f3565a8e4c6ced12c15312fc537e29c701de2777f989b9900f3d5e07225fe635ebc8fbda810788cb88816cc51478738daf66fb8ad2b700f4e46a0309a0220c3303dd54a54f0d4722491d9f9112c9647b0c66839f9db2076a9c48e634d0e0e09d243386eba109b79da4d1510e095c275798e3ba2561e3143107552e00d524760bb0c68c0ae8d1135fe74765da38367429b6fe483697f32e66859f00b43645e95d69f3b5dc115a78b50ddb5d077e2d45a874ce7f9675a0d66af5745da70d46900d1f938c5e15c6e095e529f1925b7f75f3198de00bdef7a62c96932e0204766f109ada840307efd07a87879fafd1c0a48be37592d23cf84ee20af00c0a924fe5cc7c5a9e57f63b8eff12b51513856b74f9f49e8e3bb0be2a65935426078d9a410fe990ba9ad8e0fdc642c0ee18ab974249cba978a75d184ae28bcb672db1e232c4b34926ce579648f58dede0bf00169b50f19cf5a22a24beb58e0eb8639f3455b996837fcb74f4afb6ac71a826b8e3778d213686c9784edf7ea3e1f762a4da25c3301303e8d36fb7bb486ca4056fe0bba303eda5410d95fddc7187b31ccca003ff6fefa8c55cc200c8c8c98ee396715149ee3ef22028eecbc447e974d15d2691b83f0ebc90db09b74a305a9bb79b48e43dc274a5bdd5fce960465eea4722b629918434fce8aa56a57ab821c204b5411e71af6d311d381a8e5abcefe1c4eaf1b4f80b9e1d5d2dfc1d79c3188e72b5430bd198fce197b11bbe72001c3084bf428fa857de3f04ffe0766774772e33b86cb75b135974e8a3034310d659c021cf3523abf248bd5ff9c395db37e078129234d6f01e3559651bd5d70312695eb0b713cde79d0bd70f903147af7ecbf7c5a4868688d0d9f861b87bd0ee8805610c469118f04274ff95eb2b5791a010d0404c86390b27af14381641f4e9bdc42eea5f2ffb433c3f6d58052115c79ed0690392d8dc0cabab6171a4d561f1d450af5218b6fc1a1691371febe6de9ed38a076bb9419a7224415c09cf75bbaf0ea66a5ac8b89c2486c52d54c4faa12afa4203c8a6946f61b249b0285d22e7cff3430e63c74b273425c1437ffccf5d320b8cef246153e6f41c9fb45583029d39044af956ddc8e51a83a3a4e813e029df270262a1ca581b87ae4c605180b3bb6c43f71679734b7accdd6c80ac56a0d7e80bd8a9d46974f24427c5cb8808712e2e3459992f3d835491b253f4c34c327e46500ac545eeffabeaff26747a1e40fe6fde4f5a40c13ac0116b4e2280393ea7555b51aa2dca1f78f4e65d3bb32df3d2e41f5a27ed332010c65ce6df916c5d7fcbfcaf78d2cf8176a77d9e443e601b3a5f0f4ef3d2cebef2a114d0d9bd5003b6aaeb935debaae0d3995f34ec42bf8cb804df03270171ff38f79dbe57aecca556ddb1b84305827cd37e6be2cf0786458825ecebd7cdbfcee6bf6c449da618cfeede5714d891692ac738f1ef8fc3839fe0ca5ef6a93c8a01918ee4c600bcbe4b0578e207b1da793201d4e5c56ba42f130fa910dced306a17ea6b8873bb69cd27aeab25b4ef96ec73f23a57d96ae2f5f02d165fd444f25dbf61ec74a3c5def0b99de6b2e935e6b090dcd1cf7093f65db5348c1739e678b4d1e6dbbe45e9f59f4fb2d3607ca1e84dacaacc1f3208a4c817383c41) (by decide +kernel)

private def box78 : ℕ × ℕ := (0x60e000005d0000001838000000000000000000000bfd000048a80000000000001d10000,0x64c0000060e000002454000012e4000012e4000017fa00004d8000000bfd00003070000)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma ok78 : Closed box78.1 box78.2 :=
  closed (t := decode 0x1ddbf25cde9405bd38838dfb754aca15cbbae88552a2850565a59bb59969ee8a5abd52e31374906b5b47d5ff01cbe08a6f67b031deb7b712ea49f1f304a02b107cfd7a7b9a8bc950aa1649babc5aa9f6008de0be5d5f463e47f9df748b46770fadb54ec0534f7b2f0ac6205150af532d9e412db8288fb1ca2629ec9128ca3bd7b82333795d968c20db29b21fd204305aad84597c07dbc296b94e77e6b1332c7ba6ea66689280ac03f97c2b995aa1429f967c18b3cb350f43227d6791a448253be7dffd4463208c0e307f494fffe25277d5123c608006525c676262bcb35216c317908e6fc8d4026a2fcfc5e96e358819e755c339aa9db2284f5a6e156b8d067980743d5f2d8a6cdba36e0dfc1ce6c329444fe5e06a235a2ba5c4842ff30cd9c380d5512a0e9dfe2c1254620307208b16350dca5b65911488c989a9b0b6d512c087751f1b23064a9783f3052797ef08bc99853eeb0221ef2819f769b25e8380a3d170e6550358661a6b5940d54a53d30253fa28b269827e84a52a1cf7bc4f414574cc082708690d310439e2aa7067623c16db775ee2cd399a26e890325a7b4fc8c131eb27c0c6b3ca22cb57ac340da1b78b376a564e257e8f44b2e65baf9b445be9407f31fa530d5ef39eaa8238c126518e99a22e37c43381fecc697cfa6b18951a67079de52a3264b533fbbba93816f7faa74c690ec79190a7857287c1e6cf868776a59dc57224115878638c8fbf6bf8b3b8f14c5c63c4960742973678371894f25c514be1a822908fe30d4e3c079a410e042b9a8ec96058e35b725e5e04efd3a963138ecccefb4f487b988340f3a17b427a4f604796a958ba93bae1a44bf32bbbabf9c97388b1aa6af6a00a0cf4b28b182bc780ad0c498207a0212f8f6c4e15605d4da140133dc312e900c1fadb360260f4b2fd458f025d9e1bd4c9c6b39bb118a2f2da9edd97378007be95bd30dd4097c091d7b14b5f85d1fa3f077a8c20712969c77019664daf368ebe6b68e45ae38d6140acb650190bab7d975ee5599f8cfc90ce81438a1c00bd20d814975e64c5c8ebd7674c46c4b8bd1f1016add2eec5e03c5fa22a7910632b247098b4fc0d70bd1182c974b5cc8f6ff6365160c936b7d450601dbe5f213b3731bf748525033aa9ca058b2f8a315f673b0a3988f099bb3df85b688742e5e3c8d06fb0faf4fa6c735dad61647460d6b8f01afc7db8ce9197b5725f36326d10a694526764ef4649e71b50baf84c0feb89d0e05c8f86a72f8d88c0a8dca3f2f0c6b97acd837efedb6d18cb1f21f68581bf4e0bd706fcbe125a5632025d0a77f28138a358b507f056ae80d64049ada01ed668c3f702f39d25545176cb7d3669f16a2fc98a4d19297fee72b5a518d477b5bb385f9dbbc17ed0a461c5ca485711caa8b8c79a2dba7124c9ddc92169a9a202886b3f806230fbad78268c90064bc68cb584b9c31d9b24c91d3ba606dd2470972af8f8cf1d9137ebec7c5b52a9e2cf7ba64b2e667395f1eba3c617c0cd28039df7dc69c96815673547eb5830b7cf093c112855b24914ac3b57dff7dc6a8a12b22e6fe668a1d4bc87f1ac08edae31c98e344be18bd9af837bc9b5b690ef9f60e319408af3efbafa24cb201b2edd24719d16fc0782c013019ef5b94a923704a401db32ceb66b06fd0aad150c186e69f93e18ee8df005b2cbd1ed77695a87264abced611ae7f193016704e5feb11d0104888ad3886e5472f870d155e16d49fb168c80919024f9fdbdb7c4e55f5657b4c79f010c25dd069c43489d22a4fd11558da8434bc4b79ed9a5c24e038d200c6cf61b0222ee7e878ca47dd72994639bc8338162139093b5eb98962c3ee200f48fffce52210cb5eaec47a224d64ffe528a8264cd7e2f1822e0792237500174761f811c2e9132bb20d1287e2ed6ba0b65d5e35e98947047c069bfebd3a3a7c150e51679c484689276a0b6a60f69211a054a547beec0a96cb605dec555a38430486c9c3d9e12bf2f60db128e3232a8f36d96f2749bcb0936acf92d8fb615796828a506c46dda7097a18796f411b7c03ae99cbe1208120bd25d38964f1e91b8e0789196e015fa33e2a2197bf3ee341fdef9e975470584525d3a5cc5cee7b27fbd597cbb9b520872f0b3d74056ee765baf02a1ffbe3c7520fdb475116f96b0989a23cf1261e5a59dec65b3ac643d6b627c3d01e82c5e799c0f62be8111ddbbba0615955909c44dcc182bc54ed11daedd63a8afbf1fc0d00a01a5fc870b479449a0ac80aa39a314c63819465b60cce70c307361e6ac59eec7f0150e1223e590ef2003af1e13009c867374bf0fb93f3efa77e169edf3a810cc9d70dc68a6cc2e4336a7dab4457055d3a9dbef4fd87cdaa9dc7272eb3d165ca6022b8fcf268b1308ae4d29ed9eea95a6f7441af29c5e92a08c7f45002eea756b5b5a82e6d8913ea52a011d751c974b19e0a98607d669585d0c8d5138b35d303cf127df4c2c0c584ebb4572cf291fcc3b4d1944279feda79315a9abc6699bd165e09e03a77603a0e1aa7994b07f6dbf69031f8cdf41340a6661ca678684acb1940c090e715412d7e49e9022bc59f805232e3c20cc51484e9d9851d39a5ec819814b5d3ee6de48e61c75c6f89c74db16cdad78091729333114d43caa1a03e1d1b685b764225e2ba3d164137ef674a484e9632f449119ce5cce8572b4e8c81dd7f064f778be8c2db8a8a3d39c4663a3a22f191fff53e73ec96da8654eb314c64bc632ee3a01e397d003f67419cbef989f286ce4f618eb4e05733e5127adf9bf49b600ebbb3098f572b17da37ffea768b324bf3fa7d03cd4eb6eae034a1f20705f8b7aa2f7ad956cd4bbf966d372a7c91b37839e3a96aaac3d969c49c477f36034ba65acc75c9bbd822cce361ffda3ea1ff325d32f4a818e47ba2512ce93f7d13fc5614c943da8fe4fc2ce07171680e0910e12da571be7a31e6c7cf09caabc3020e95c87cf66842305ea270876eda23bbcc58424ab6e1c45dee02ad525b70fd232946737fea2ce90a2392fb2b0009a6b755e4043e35e464753c8f369780fb8bb58271a10830c03c819b9ef8c281359c0463558e3b40ee93723e937cdb28feb3b8c6c945002f7768ce5a367a3279bc2e7fe762c3688ee2f920725cfe0d362cd7ae232b1b4d81ffa75403035a7ca1e16edb44294bc71bb260aad7e33abefc9fd375540826384ba40ad9c13112741ee00265eaa844f775f5a083825892fa7bcdd2490e80d0a5f6df340961ff34a4776e03350ddb588f1ff505b3731d8253cda74790ab2c0b99826826bc5cf721793f3d6f0a037d0a31f74011d8cc823e234df9eb1ee03064b6ed53ce0e343c174e3b762543ef4f88465a1d2379a8eba45912a186464ec1c2181e84eddddfb0fc8c75b739a1851fd26a72d9e9ed80478182ebdabef6a7942de5170d4b8731e5a3b8d3246304b4b2d12002fd441264fbb5b9b54daea211a3b59fd19c60dedbe7c9118b32b34076511f949d58b1e0cb2a026d1d72df027a7403fa8ff454b00bc8b596063d0293f1aa7d0ff39fbbbbf0ba46be500378cb173d2f67c5cebb2acf6265b73a4e2096cd15e782e0c30cde98baec185a3b90a8cdf97f51be7ed782ef5f82cfb4bd89a98659821cfea3a79e70247dac4a647cfda23a5c1f728358f14d9896429f0562a3c3a58ac4dca09654101c38ca0d72c6bc7ab9c853c21f893289de6036cd464d22bdd7c69a5dca3adb8747fa50985a1fd5265050e0d4752f5ea6822563a3dba6a251d14fe19f084081357a532a1642473687aaa49994bec2561be4a42e0e969b65d5838c6f2e43eee33e189f57d5300d4f5d345d52a717e024a68b390a68c324e006708d9fd4568312e7838f91f7f647728b86e6819c5b09b530491ac98b2488df4723b06443afa3ce7d2bc83fbe5d1526773ad1db6034924753af87f90467a4fe0fb4796dc3fad0250b223e07ac8f963dec878fc58df4854d9935f6c1baef2dc74514dca608eda6ab7882aacab84ee20ce143b4750ef91438bdac2c1116ab7381c2317ed5dbb43df4cc3865e3359339348c0df5c894e2ba3de232b6001a9f608c194822b4d24efcfb6a3d58a287d1f40a61b5eec5515d95be0d36757adb9061a5ae767004189357543f775659f769d4195da6993ebe51eb33437c68740b44716cb51294d0be6d3bfbb21c6ad229b45e018a070457213bddf663c6367e04d92c3905f165c628cfaebd9) (by decide +kernel)

private def box79 : ℕ × ℕ := (0x60e000005d0000001838000000000000000000000000000048a800000bfd00001d10000,0x64c0000060e000002454000012e4000012e4000017fa00004d80000017fa00003070000)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma ok79 : Closed box79.1 box79.2 :=
  closed (t := decode 0x7e6ad35ef7895f93247bb435fe88585e9426c668a19e997fdf993fd0d0bc25d82e7dc52ce63c3107506537624dde9f525c4d3a12dd80d0a3ee370915bd53621be56c9d21ea99cb25d64227ef547e9d82196911913fab6a8d3d21209413bd6838fb414283bb4f87525c3a84489c775cb990cc0389288695850d149152c7168a4451c14694c9b8d416912e08df39b3fcb9976f6c7ce7b502da0174dfd1c028c6ab902b1a2f0e72ec1af898dc03a9815f5953ba53501e52c2399a78e6277d8e0cdb46166196c55eb2d05e96f9f0da291b9d8ea066da3eeea0bc4050dbcf8fc755add8cf9998bdef84d398cc1ed05682ca1e96dad01c16856a2ebb6c9cf98dd9b173e9d1b29a12a4d8c6bc100650cab231ef560027c74c6219710b53868a6011d263f08365307ce2e7b6761fa5dd51a8d36d4fd6a6cebb959c603cdaf5168dff346ab9f7a4ffd5b1aa3ac096095a8c9d1cc61a62b23e6a8f90fa2da07c561b61cf78d9dc05554fb71cfc86bfca0661c8faae2e8fc754aa368af6f0d331934fa55cb2b0c405a0b8097fb0ff500a9a0f2962587089a84f81e946b50e1b8acd00a53aa1222002a26ee98ec3565b06da10098aeeb14cfdbaa28435f2f92a24faba527483f034ea9b45f790093d3036e8a2b3e5492000cc05ea522dbaa012e17f36fcf54aedf7fa148084ba4eda8a847dae17cd3814a991521e5b4bd18a87dd8343a763cc2a760fe5978b1933ecd383d8cce2e3cfc7ce4f999e89cf774871cac59efeaecaca2ef7073e7be59646332e6ad2fb4ac0ae23c5a56431046b16bcb509f4ac43d655c7c0a252fef113089ae0b7e08d5bb33b906b6a173d1af48926d7171fcefdd094390226b7d896f37c5b22d9fd6eb07276d4a57220104952d9c43cd039f475e3dc2c9185e04696c82454c500e49bd8a2b5aa06cf8ee4bdafbbe1002fab0ea0884f5d4d3b60669bdc5cc14235e276b558c8ff7eff1cdc6ec243808aabdaf800d9a9283ddeb1fe80268a1511da2fc85dfb31ff223a9412f15c4115adf2e20d0ffffb1951f90a9c12bf32e156fd55c7881da905d01b6b515fefa63e9ff8a7b125db365c1fa9ade69359bb23b5ecde484b05c3488e8dd5f6c47e3d67e8d384b1af03d11c6e079421a760b23baa7b99cac0917f3452f2ff789d396f84336b4af9c1578e5bdc484e8da64d8f255a366bfaf6166b72e8f1138bbc5e5be2800a87cef72bfd2e0fe152b54434e353182d2164b34801e0397bbdae55dc42218e4732d9fd6d547aa6d5fe4fa7b9946855010f874c090827b8d5417d18dec142816af3aa7928241f996761f66a316b5ef45715d3f5393e27111a6b4f980e7bea2f1bbc6771db4479d49be449a6de2c80c2a55e2797605adb706db428095fdb238ffef66c528a0394f464e5eda3c016a2f1159e1f0992090862b2c4d4055437381e1fd2e83b7b991259743e8680f0fc9d38deb12caf7602d5d78e029786a2a46cacd86098b1eaed0d42d94c498af4f33e539b1b09171a69f43b8d3ad63903697d6e1c5c10756b3966c255ccd804c319d663d515a5121759b23fef9e8ff5a2918c3510aa4780acfa6737502b92ad8d2f8153d7362dabe5f329eecf0d757180abb6e50197cafb3bfd16d3d7a67579fc537a200d6647159c0199af6aac6c1057abf6fb30a35fba4714914ad4477c672644c003d31e4250a876df5da4fccab09486f7c01279d6317338a450611bd0c2a673b19c9332acb74989cdc27358ccad96e9f9f3d36502553ed9a5c0f2b619d6044019b2bdc95b9e6a02e556a2bd17b134011593e09d783bdc4e7ebcadb1e90a10ade0ebcd97028a34cc668a266e7daa3bdcfb8c243641030cb5a6e84e41210b2622e8f30c377f011b76867dc8a58c798409be51912a3d90b3e6b70d033e9d7477fa21ecb135f5c002d2d6f49398544706ba5dce0b3c0c0081732cb133a0ec3f341daa291be656b9da1b833de53f63c0e513ecc3b84c38e75ce45ce74fd2853a741e630064d21e0106f43715d19e8a3f5db3a787e6ae2e06de6b061b96f1fec7a5c500fd7d9f1d6b0b6c01eb760175aaa2aeefc46042249de003bb619331fe991d5e554c7f5d828ed6b8b4572abf565d79e4bae2a2d595af4a271ad6e9705548c540771ba5d947913ea36c9ecbc87ac7b982209f4734db1957ba1a9dd85eb5b37fb7f531d194415e1e45ba29bdd12c1d03cb1edcbfec3696bc055b6a13ee153b59be73be1a3750e6046c12848a25ae14c6a161c12a8a4330f98ba1fe711b00c390cf6206b7aed357d40dce1d70b68c353eb9696d5657c95ee9dacddc633d81e4edc518b1b40e01376b0a5346e2eb6a367a954e9abf4ed98d1399d2425f8176a1e2edc31ecb9d3b9ba999e695a968f64d6cc854d738d597c7531e31a82a04318946685c140f956cf1d28078eda547b107c8016c94bf1d4eebe8243f8b51fb54a31b998de8b461f8f19c4b4fc02cae4cdeb160ddb3435b9af06c3e67d311137d26deac63f9e20e3a972b00b1836e6183d62216889c61f2532524471b22a90b7d8252834bb13afe8f5426d80cbdce08a7cacad8c6963144fff35a9f7d4c3c0564e894b3f3d1e667a29c90bf80c2e01504bf1240a4095063610cde93fff6de3fc15e7869faa220ed6d0516c8d6acad5b888dc52eeadc6f5baece7980b2fccec99a94a093c589f887f26548fd99b13eec162910715a3490c41a509b321802458ccd6a815103c91a90ff3efeacf9e9d377e11974a4e12156c6bb0633e774cd6acca55acbbda31179b2795d9ec353d2545baaaf2cdfa741835ddf39977fdcc5992b2c813b72e0ac1584606562df49dfa147c5a61f4fdb265a92ff063290800f832f47931718bfa30720735c6618b8f25ff5454b93f8eadab450c8b7a43c307ebc023f6f318c2e3102a8d2bcb080484f6d92d218f26ddbdcebed785abdcb2ed36dcb1cbd44b8c60b4377e2fd0599f67cb0ec0d304064b251585c1f5d9e0ad967f17c141366681d6335e70204bee89750247f468e1d2adefa8d0f7dd1d05600e3bd6b190a92e08749f147f8fc0e0f9d7d9762737179a05954b7349be40323b57deb6d46e9e93b83e517de700770dc480a1c7aa40614) (by decide +kernel)

private def box80 : ℕ × ℕ := (0x60e000005d0000002454000000000000000000000000000048a80000000000002454000,0x64c0000060e000003070000012e40000097200000bfd00004d8000000bfd00003070000)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma ok80 : Closed box80.1 box80.2 :=
  closed (t := decode 0x55a219f5d0bdc9fe23d11f48c8953141220c85a07a44f2d5ed37db093f276faee25928cfbd99158d7f7529989b5ebd0e7e92947f87d7152c27e19b274b2822222a53b5a9b62853bc0b9225873378d99d120da3eb8fce71961f155e5ae71d40ba4e53dbbbc3717d733d4e2e38c685a39c3c4125a764077b7e8749f51b53e07f9b10b65b019f003edd10308bc0ef7c73bb507293e706d7de9e0975d821e852e579b17076567b081749dafc61ba723657c0334ad4f7ca778b770ced880fee63c881a8115bd8fc3d1d08872c546dfb58a591c4a35d262da5f65453ec8a851e81e08686aaf65672e4ddfedbb989b3ed9a2b289bd8061182216717abed77f111f24b29708bd7e88c53d40324ff3f5963e1b4ae335a6788c1a053defc0800a2b0d998bb5e148c1535017966b6cddaad60122855224953500fa1a50fcc518b8e058a217489e623c0f13d7db1d700b963094cc457590d0d95c1b5e8c8f5134f4c14e93c22fe79c695196166a74e0805b7aa00e4e0229e6ca3a19a40caf7cf656f3c434291520fa19a0641fea4019d914bfc75f6fd027074d081b4740e027c8575a228e460f2ccf4d90276f38c8d48106946b57afe7c2079a00994d7b587128615c4833d5c7f5cba399ba0d306dc83c40bf2102522bf56d805587d108348e7b933ae61ab1f8aac1590e73b0acbb2357d713ddb1f7e6e4d01a10aafccd23611c6c1ec65b0e617f1cf12ca2faea468859161335431cd63e8da3013b1689d7ad0a9482ea533ab60c0bcf4546a0fa0daad37ba9fbc4f3ebf8655fe94a70ae75604a8a14ec1e84766cf76c7eab725facca34a037a7d7c86323afbb13e77624ea0f1e6c097edb7ab39e780182bce9b0fbe85577c524f54efcccea0c362c759de9a2509bd5edf4489764fb124cc848e1ec8e97906ec5f9665bfc9db2e681c0ac7d89816b467ccdd5dafc44dfaa65e854371800de8ea64c607a6d18cc27455a8da0) (by decide +kernel)

private def box81 : ℕ × ℕ := (0x60e000005d0000002454000000000000097200000000000048a80000000000002454000,0x64c0000060e00000307000000972000012e400000bfd00004d8000000bfd00003070000)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma ok81 : Closed box81.1 box81.2 :=
  closed (t := decode 0x1fedd7a3ae11c02b94d4fd355d497ca5465bb95d2f800baa1ff157c26e1c275614328437a06ff2dafe337037ce694765e3dc91b4f66c89590309db0a0b84c1379de18036474f33f8afe4b95d8853c36e96e79b2c17281f03908e57a7c05254f5659db17785dedd5eca66534e6f55020f78c106a791c3dc1027b3fd9171d1975f51caf0c3f2db46651064ee3a3c8b657e467e65e3f777e7125b8e9c6f8982369320f1895b04ad9d6dd7fd8d7d1cb0f1ee8583461b49e58bcba340848341e9124ecf88086ae95d7634855372138beb81e6267c021f853a994be98f804392c28d888188dfae2088ef0a6730107aa7fc0f42efd518dbef4398e1ec12ad18c24214f1fe93b7e81d209f6c933276803e667cd28be96ad54216f144288221d1cded207dca98519a50e5baa0573f4df263413a572a19ff3373654c28e86bfe288f525077b1d7d715483de144648273597c225808c5ab2261ded9c38f8eccb8356c4af19ced97b801dc7aac525a212432676a09d01f560b801f8eb08466b6b53882578fbf9d73ae2596aff245a8fb415c5be28c8792f10877194676bb26beac9f6b00476cec9da18830fc77c4f61a573bbff61795016cc37281f878d31a91669c1c67469335dbd9481fcb311e2a1eb6fe586f64fbd1ed5ec1dbc6ff96287d321ff6abcdbca785377c1871193ab4404d85e8841c5ff40138eaf508f17c1e5fab3da6e3c464dd1c71c2974723345a59b9f79bc3461c7207fff8501e2e058d38a365d61788602d16e00a0d0690f468f3c6e7cd7b2252a5be664a3f119de6f65f3fe7b38f7149d047f06f39a6ab434ea228e6a1f097111a7b7373e36c71b512435e22885a74a7b3501bcb4890c343433d12aa6fcf058de036e53869b37bc23f43fc10edebe32df4e7df9f41343bd31d50d55d8e7fbac1a1f9ac61b401728cc5136d5fe092a372cc066432aa68eef52ba3a06b4300b958ae7ed1b6a9c12f522516baac0381a00beee3d7ac4278a05ff7f7c0809acc25fb3fafdbaa5307a6135c1ca2c3cd608a22557e24960e1d999465191fa1bd9bf646e83c4bc745bfa246c649caf6203d8823fa2c4751e37ec926fca35a023a13f62174df9de9b2f580c3cc573b4fd975bf2e0bad2e1f6bef049ef243173b98510ff0807123ab0fbf7d0ca1bbba54e6c850ae8623f7cb8fcc1917f2863f16fb34f19d37da665326a9b61c32db79aa3bc849bf1bcc59e6362ac01557e756e7e23d1860ff784a9c25a38ce4f70f748add0664f27ba886df8249403abc2144d2ee6603208441b05e4ed0e38b3be9ae4d4e46bf08424131586a9cabbb1945f01d5d5810bc883f157814cd3f0c4b74c6862b2f9dbe445f8adc2460e914a8eb4f8d9e90e9f012f9843f791918737809dfc823d7752f6b5d3ed81163417031346125f62052a21599999537458fc5aeb3a1d228e1da561502ac11464680f62ab900d0224e702382bdda42c999f82ce3ba7a26f7fc59e1bddac9bd4dcbc5cd84aada88666dee8f6b9ce3bd88ced53a2c026e7c5f61568c4fe366d201c4d0f63cb7b6135256e7132f43ed3b9dfd28fa5519471fe1c471f46492402f5a269adc54325225b6aa7d20d83d9333b94e4b4af4d44beee7129bd2a9e14c67eaa84b23eea26160ee265b1da7a700726aab817a5a6182e0ba884ec8c4e8cc809a477348f49bea114868aa4571b7c9712d702c6716c8dc891cd228adc63512cb2efa7b9d5f10e54b5ceabd4300edfe07ef09c8200683b11e9a6fe77bb7d2c67150b2e5f0ac2b86b40bcde772b491f715bcabc5b8dfda9f7849fe869948cce3820ad213920367d9b4a1d3f7b35715480e758d579e22b689b151f7d5756309d576a19d0e9d60985c581e6d360669728106015f407686d57e6cbbf7d1f6e547423824c63860d5e4256ef3b51497185148b8f36392649e75d56bd221b23bf39507cf8ed2f2283b7ad3aeb6c66564997ff5940e2a75631bec04b9a733eca12bb19966942eaff6c796b13022d1f5abd74f6bdc59fc8d85444a6ee93f2a7632eba45e0c4f986328c8dd5d9ff76215ee812035ab2fa3b6ab665d45897714f4dd67ea06d36d4b3acbe6a5b28b7af84644d5fc89223bbcb17d5bf7c1f620466996536eff47573ef4a1b4793dfa6cfb63b3f5d59e078c60f9b0f53396532f51ced3b401dbb1e9562991ed1bbd9037d51fc3982fb23926c427dba971c662a2f7ffc776a49127999b4ee0058a6c3ca756484fd0ecb3d0e2e610adef84ad804a36bc73936dce7545df0df3684f6e8c002f80b00c79230dbfc0a9c20f019b722a84b1209d02e5aa592fdafb7763228eb0c751405c0982c40bf8eafeccec371bf5294c76b727a0d8f8b514a9a2cff9ceca026909cfe8bce940ab52b58e135d020887c66199ca9a3807a846550d784e4050d133158621d4fbef5162d34f0d0804b045b65f428979c6050740ca7f80ed7b5de8683f770a80cbd5e26255f6dc59c3eb4ee04e9e2f6937deac58a7c1cc865731f8be0d64718877f208ac3a1670b2fbf3db54c2c8ff5332c8803167ec278d83dce79e6e6c8e4029632df03aad12d3dcfdf9a8e9ddd0dc925959449402f9c55dd45bd93ee063db82017d2636a149ea48e1492a05a2fba0f81bfa5bb8518e4e23067c2534a16ef1b1c00ddd3ee1a35f1b2930838789cc29d3ed2b1dbdf0374faa06c6c317c0470dea8b9cfc7a76880e43c7c37283ec0e533abc4a33217cf7653e593cdb6d267a24166a0aa44ba16f39d4a28613cc0f0530931ebe0b8366a18964b92d6c6903b2ea11914bab9545c866e9429b2dd4547af179cd62cbd4c3e284f44708955ac96e4f12826032ef258fd911edd866fb32aa6cbfef4b392ded62fbb44d42d0ba39b7a6abad93fde4cb0b0ad8e22e42e29481383e7c2401223c83162ff6a7cf01e952726f5bc664596709c7d833e46eb7e3f4defded1410702b81f91efee027a78e9a9a0e10e8c81ae401874a04a0779e7a60e342ae95d0f4ea99245e7d089570fbbfd2bb9a4ad4c97a9a22824951d7fdba99c1f8448b2b2f536abd6be5077381862a876c63ac65ca635f23e70ec4d66ed241dc8b44d5792be1cfd2f802f02cd1cbdf531e2dc7cbb14779599dd377127e05d91578eefde4a509ab5f73d5ac46f0526cd4c0f38e845af933122a1a7fc4fe5adbc3c412249030f73e9697e76dcbd4b0552f34d47053c12da8836c32b2522a1e570ebbd7e294b538dd1de53d2fa313af28950dab9c895a11924458487645753936add70280c0b35dfe13764a6806347537366b983289d89477846ac9eb72a00b2c4c964d26b6316a24e73095bd7f9b1f4e14edbb9596bbf5aa437fb92c52c0133e3f3b9dad2977a6bfebf71f7a17573f75e4193755a61b2c79751013f1a12f305f64d9a5701b0a30f09d9be1c63fecefebe98e3fa661c96cc91a9e966860d08617ae4f366ba3) (by decide +kernel)

private def box82 : ℕ × ℕ := (0x60e000005d0000002454000009720000097200000000000048a80000000000002454000,0x64c0000060e000003070000012e4000012e400000bfd00004d8000000bfd00003070000)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma ok82 : Closed box82.1 box82.2 :=
  closed (t := decode 0x15f63d092cedc8fd5385bed8f427e0d3d738fd3026301311cce156481aa6416ffe6f910f4dc3772a24898800bd31ce09461181e98c875db76b27c307322ca346b79ac3ec175c7e1653a1317f68f73ac554c67c688305ee06327d4a439c017d72d7d771bd4f3ea0266e23ef42bd6ec5930d20c730689e93c8dcef95b1a2c4bec1b2a557ee3e173bedebcc853b5089e764b2d25ec877c8c9dba0c9ec1b3d521fc046afdf0a3d703e449fcf42d2a96214fd38df82be606f262ba002f205059c1b7cd93ab92ed3985711a90ec8f19db5a7f89adaa275852dd9cac16b5023029c6bbe00f27e3b34acd9995080a60cda27c7a192efcb05b9ac15a151d4791a6bf37d3130c5ab596d76e34bfefff2bb94d781f393068804e5e15d1c19229090a466404d5df00d1ab3fa02c99c6588d490911b7c66b8e915d94d0eeaeeafb3679181c8c4acf2c9f721218b4e8bd3927fe9bd8739776101944226acbda706b2087a2a619d951b9f58cf1a60eee167f983f43a118c2b8ff92184951f860e75ad7db05151f9cb4d037441f15964db4a3b69602fd65b00de40576455dcd7afe96bd0b9b6a2b8fda5b30ce7b8ad7af1b9ae22f718cfddef8184702cf5aead70b800dd205f03f57949db36f0ce9972aa7760467702f4c12affa4c7dada25710025b8f523e2b059bdb70f3ade60305abe2d5b496c4076e1b06725f9fe9b860988ab68326fee29bea50d27e42de2e0e5680dfb4d58323d3abe6dd21f86372fe3a022b10b1efdc7ebc19841d37f24adde4cd06326ba2442f9496612a6daac1a7b5656ecfc39f62c9f6c5e6146ac283a0733b60068df8049fb6e5936aca2e1c0d72dcca6049c2b3476b4977ef2421a42e508b132a9cbf80c295ca49e9560f43d8288eb1ca01910dacea4bc78edae48ab6f6bf556f86416300e3df9480e0b2e7f67585920f2301438a63b50273d3092964c1de7a86bf444bbc5e17dbc234629fe72adf3eb1f281f33cae9993fca3d8c2b4ebd86b38e1df2964c9315ecf2abcf0bd2206677cd56088684b6e2e0332e9d304a6daae213f9eeb905e9783474f9053f17d38a20d35c0cd11dec957191d7ea9d7e0ea35b015845ae1fb4344cb54ad7cfc576995f3471127f83a5d54ffe904cf01501d0fa61697e1e35dd7fdba8fe156098f6b4dcc4f5ad45b2582c43ac2f861922925b297befa7affcb052535aab10b7986552132e375271ef7ecea071ed0e051d5547bf6b17a920e71811cbfb4880fca57ad875f04c7301fb9d3cfe8b7b724cd09d37bcbfca43ec46988f63020dcd01b2d53d288c3dde554c3efcbc3bae3e68fc834aa35710865b2419d900500ffd5053d5059121575ae9846fd52bb775988fdeb755c5d3dd85d9579fd3033d092b3d57223466abc90e3957700c608d933822ffc4eea8316a32056526018804643b245582f41d3bbd8da73e0a3b93a5b93d5a71c7e13208d128d87cd6a76ccb02d642b0a7e37d34dada4c1b3d2aa3141bfc10f97ffad560678a7ff1595d70d861f0f9433a2c9b596f3545f774c8ca4a7291840c8de80bdee1785d5f34afeb54bb9bbd9250f01ed9fb493f1466e292b299b2bf2a7e1aad0ab687fb09a5221ffc32ff87662bbf0e3202d06fa929237951d61bb0024b6e2844935fcfb3ca3f5eace045b10dcec52723dc6af6ea59625095264be681b165d4692ed2778ee5b7c0dcc7b63554d537cc4a62752eb360e61d33b572383e0c3d3f439f4c63ddf33df79de6ede98c4842bc9878114bb79db9b52bb90fd44fb5b8b44d7e307a420252a6ba75bee788a4e3ede6883aee5773cf75198c4eeb3c5d67b660ebb02785d553f53861067024fab9ee6784259552e299561b03c67a3b55b4bb94817bc6a5ff8dbabc0f41e893e366dad8f30897ac7f5e06663a89c2256d4cd4162fbd3f1c3f54f60a32a5763f3e6179a5bc77723581dedac5413262905283e88a71f4d5474961333c80a515dc9f937ba9f5883032447d1b2f227ec3c4772cac7081db80f97bac2c75a488710fd7d8990496cd8fbe5b361f4c388082dae142a777ad4570ad4b653367a6741c4d41ec5a3777089aa5cc1f5d66e3daa99e4ce82e6d06e9511d5cd1644e4b72e8583a03a5070ec2a7dcc6567f2d1f046bc2c712f8a784337e710d4cd76f0a8dbf4b629c68da83e36399d5ef56ffc1274516907cc494bee2a23721a00c712ebb6e0fc2b147d7ca0bb1afcd09ebcf8cc4b55c2bfb69e43b5eecd527e89f014aec1c0619158a0a76dda8035087988199d765769505ca23ca1a1613337981b98320d2f5985fae2cfb7985c4212fc0c12ed01b62a1ba53746a1f136f06d11648abbd25ddd58135749208ae656e8c48a31682f5660408706309accda87a5b0a955c5c8b622cf11eda768960d4d211fe26ec0380d1eb1531a47023933fb7c5addb3571ff3ac93939f8fef2673b0a37de2187af684d0c68054059bc1534a208a6b2fcc7b67f588046d922e55bf812052c4d55c0658e30b32479cf2e52829a6024e18c4293aabd07419fccab6e) (by decide +kernel)

private def box83 : ℕ × ℕ := (0x60e000005d0000002454000000000000000000000bfd000048a80000000000002454000,0x64c0000060e000003070000012e4000012e4000017fa00004d8000000bfd00003070000)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma ok83 : Closed box83.1 box83.2 :=
  closed (t := decode 0xf30eb0b1e5c3012b3b6ab7b03e4d9df3837d96f1e60fd85872d28559c8b51e7974649ccb29d155d583cc1483236f28777951106a012eff55e794011a6155827fd7a7d69243e4119612819ecba08fd16e4086bcf97dc845fc291200ddc7e3ce2f91840da31250b34405b2d2258702d8aa188bd92e9b9c21d4350cbbaebb08317980e25400a3479892793d57854bdd40f35dbce539d14341756fbc1877da62905426090ff1d6355639ccaf178841397c2fbdfb988b9a2eb2dc445f5ab5d95e38c200dfefab2dd7fe92ac38463ec75fdf989d4ef034569cddcd2f637a2d7811fb3d4d69f20350676e7bd0541c2994ab80ffcd89d7a8b13f03fff9cce8f5c06ca252a9d2ff0f00e76248aacf6d889a5fdf4ac8dd66be0cc1456058178407a99ad73df5d09a942f6497b822e22d7dd387169214c046498f4297842c6eefcece5968f0cc432c4405fa12fc88f6d2d189810229bbc1f9fdcfaca229789cea341862daf915fb5fa336167eecdc89c671e2006bcaa4976e30996ad5f6661cd1d161bad8ee81e38277b500a9517af6796e590673875ef8ab3be72ed9361902d59c22e3c73abade9f48f3bffebe983743d89c34b90153ef89cf17e955f9a00f80fe9d9a1e6e3e515799b84014180d61a17a7b4b2ebcf9442ae7d84cb7ae95de555f68e50da1ab30b86c37cd9107b919df2393895a0298a766e16104706b8baf6adcc00f5b67daa8b6b1dfc6690b2f1d57804fe8a9a6470f97ed4cb1c029d18657a4f7cb5c67f22c7c09d474ded2219a2930d1818a425188423df580d4bed66a415fc6f4f904915d0431bd01555ad062449a4a523d0b3dd37797847c88861e06913f2e08f07d6815aaac21f34b7b5d094b19f91f665b47d0859ebbd46881d418b3cdb8f9f01e5b44656d290fa2f230e08fce106e4e1bb865ad2e0665515716d6cb63014d1a22cb062047d6e71c2290678e1a3a035d694a2f48619218e487f5500b8948804e7a821f2be7e05dc479a89ff3fffb3eb36c54634f1f0bf5753ac04d934efeef05da33b924e164f44ec0932b2d832c8e4e90b2e2f14fa6eb6c5de19d98f84cc7d6ab41735897eed21803f6d26635cd89ac6d52a1e17f9bac201ff47482e357176287ca21b446b6dadba58aefe200ad00c891af9e047238c436a3403c1bff81c2a126b83a0d8db855b9a679f3c05da1017163f792eb328e66673fe774285dd89befac1c9826452b7a4b32f4a40fa673f4d4e1986c728d11af8c1122361b0e56a2ed8066dd7e9a47588674a30537116e6805894160e6146e3126794c1fe2794b50f6bf18e32d635968e8187e3cc1c5a0c2c66f0ed7224ead9a3f10336528b281a6cf0755338b96f2b5426ae8b971409678c72dc6d27f230c315ec8a7b9144524ccc8eb5566f2c9f535fe1482d6d55dcfe5410287ba4df410b8d273c41040cdd42ca83fbb8b8ee892f106f6fdee8ea9028c2e7a62f14302f2312696f8cfb688a0e095a0246ece2b5a64024924cb307e3dc60d9839e78e4e1199f44630e664830ae07663cc1dded1db7ea3c61ba4450833a95322495949b8ca947256cf6e099a6ecf633ab53c6d1d9b6b7f920206284508c43646985348de0d73c3772267799e817917b6bcfe9794637783b6ed438134dd28577095a8cf1258844d20ef959f90c3f33156cf56d5e09e2def52b9f8f476c3e7fe029fb58679768216b8bbc395bfac4da2e44e4bdd5296e358f961789088313ea31a550bbabaca99e17eb71028989d03a580e3e1d9c34e5af8bf2816390c52b5656494f9265f0711234bf8ea592c8b7680b9e7898203c10c23f56e58e3a2c46d57206b1443dae4b5beae098f44dcd941f569bba2ef0037ef8a9960f91f341a3b58d0d8b55e18090696b777683170434586849eedc4d6cb42d3d6af8a78a06bd32af0404f0e89a53a865648ef1b157c58307622e846b16290906961305dc005c05a21bac1da05aa209bcbb0f9761155954e75ade035b7a0d2404333c74b2b7f4c171af6a10b8ea8644aabe071bfb7d2acf2cb6c83ff05e2ecb51d243fcb837b3d3598e96008dc2d571a908cdfd33762d4408cb13fa324bcbad76adb8f5ea036b2807c5ae3ba74659f4fe91027ffd19c27434de01db0a74939b7f35faa1ab4e691542544c0534a5e8e506b79a8920b139656b8cac38fd0b89ee9a6d4f90f90d8676f6e1cbccbc0d2bb726b59dd4455f1b3d77774b88b90b0b66c0db2f6e8cbe6d374f35095abe14a80d948adb9826efeeded0b4d4df466cb297c4c5477dcba34834940e61963a760c3eb26af766d62c2b0743b7025729faf9b1e3b19e1f2ec0eb38ff9d2f9d7c0b9a9622b244559429aca4ac77fd5a8893f7c529affc62c777178bb510863c61bea60664ad9adbaf5f6a0fa0dcb8e3618e13ce6f7e7852c0597ea40f044b6d55ae3b649a990a8a77e24163200b3ce88cdddbef29a86bf53ee130ace3456c7717a00916d91fd60a0d7092a7a2fe6fa2ed29e6d6991f37771a68172cadf66d5ff49bdc7f61486e024686d57a7c7250398b748b) (by decide +kernel)

private def box84 : ℕ × ℕ := (0x60e000005d0000002454000000000000000000000000000048a800000bfd00002454000,0x64c0000060e000003070000012e4000012e4000017fa00004d80000017fa00003070000)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma ok84 : Closed box84.1 box84.2 :=
  closed (t := decode 0x16de8b7b86561bb8e84e0e9101820bf74c9b4a1f80728c5a64a10529d4438444cde9d58dffae45ee1ab8d062621fc3f6a4870cbd5f338a822c8079ed2658dd4100e444557566c58d66889166c835773f587060ee2350b6b0a3464a9d2ec2373af2d74cfb1d8680c038c70047d06515a1c94e53f0c903387e3e1d176b3e675dbc35555504472253d3e66b4e056602cbebd231a9c2d3a04166467c6d8820eee21f5bb08c6067d2cb1f037479df3d171a75aecd13967176d12fb9f32542c5a84c96e259afbffee18241f012887b7c0885adfde9033721c14c928c8ee59e813eaad03b097465284482c53b92218bded27447e674ad0b9e96af2c4ca2ed0a56f263d4ead6f821d380d4d88d00631df1c39fe256687d43e1aad5414ca215159a0815b78f594bb4616c94ea4d3d4ca21c594ef6cbfc3cfc7df54d8793e8d00e4accaecf93955ea21740778989561c80267c9679cd8c472d0bda412c19a2dd1c26e9a366b92bd3b03e86057b17befbf331b7874126821f51e33e8f5205754aacce1ba5093033885582936accef4c05e5d0f62fd9af8ce282913db41286b3d426f56926861bf1c1de3cd312b38ab0f21be8980729b782ae702b5409a193de04ac28ec10bec206d72db6056ba6d079751530c64c9f6b07f0f011f459642975fc85b7bc915d24b8bb5fd72a0333b52bb5e04a3e906ed68c9d9f3bd199dcbda3120c2265d7d8b84b6cf31000b80bbf3c7d5835e71e686646b9b2d22952589626d84c3a08a8a9ba231f603a82cc18c73eef33aa4d78148192363a56c077b47c457e73b4a6c0) (by decide +kernel)

private def box85 : ℕ × ℕ := (0x60e000005d000000183800000000000012e400000000000048a80000000000001d10000,0x64c0000060e0000024160000097200001c5600000bfd00004d8000000bfd00002682000)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma ok85 : Closed box85.1 box85.2 :=
  closed (t := decode 0x2e335da45cbdda6e2f2358361bf656d8be47ea31123c627d45a1f039b02337ec25924ae5cc98beae4b435567ad83558139ded7ba97cc9af1025cd86feedc48bfcaac3223ed7a1d1c41e2edb6a7d92c75d567e36651cf530be6842d657995f4b59ac3cb864aa0a1a7cf6e1fa62dfd006dbc7130a9faa6761a468cf35ec6fb0141315e3b5a9c4dbb99088dac249a6b328aab51ccc641410a329a9076b89e85967bd052419975737efc1036006638b3fc47d29627ee2895c5c6fe4f3a9a69ed2e273827a14b6d0c7b83d81d73aa724f89c5a2d5cc24a142190f6df8ec058ca8c4da5b6cf1f6e215aca141a51872a4072a571855b6148b88174c1b833a56c0847e05c8d372c359cdf2e2a1f1e1fcf06b23fe3343c5893a6bde9e6d2f886f0907f0c711b0e3741fc84aba00fedc93ddb3342ddf806b7819312f4e7b959eb7c0732ee200a8362a07aed06268e4f397e96d0542) (by decide +kernel)

private def box86 : ℕ × ℕ := (0x60e000005d000000183800000972000012e400000000000048a80000000000001d10000,0x64c0000060e000002416000012e400001c5600000bfd00004d8000000bfd00002682000)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma ok86 : Closed box86.1 box86.2 :=
  closed (t := decode 0x50379feed6dbd421e8c8024eb109ddc5c0a6d278444321439602fc29e3ef3c4c5ddab7ce0705b6cdd54fd2e5984f2ba76a78664ab5b451bf5a4f0af71350236b4d119bcc14e54da1e16aabd9d04d85df349aae83d081f3e2a17023e49583779708427180ffe92271c43155afa51bdddc45931ac64ab91dcf6e97ebfddc25f66f6cc255b1c5d642dd4ed813d36a9c3e7bebd86b75123d437ba55a61c5d9401269f3f25d86151f2a74bfbbdf60c674de1a2b697294269218169d61b69339a7a57f7efff326bba497a44ab8bc947c7aa9623eedec62663b9cd9032b5826eeb9156ef8a7690db07a9dd148d2175ca7bef333cb99eda6719e366b39ea61deab57e7a2b4508ed0e04900da3ffd633103cca17b1e8b20ddb804518cf48d77d29fd30a1bd692096f69300accc6f6ecadd1af2940da68ee0586e0d7067bb374971d322aabbd7daeca8c7fa0204f37646e989cbffacadf65a698dd4e3a7ece8bd8666303715f569cbbf05a5883795cbd3f644d276a9a320228c805047710ed021735f889e54e4a7b569a45e876951f1d9887d4ac24e1d43fc123366c81e71d581a8a3413c8733059810d68fc145d320fb876f9e8d68abec40023cd468c8e0e8bd2fdf573fc8ef98581e9b13440ca5ba73144fae5e4a80fd06aa4be33248e998d3a9dba0c8c2630ba1c5b452d9f57e4801b5df02f21e9d379ac953e7efc83389ab8bf1c82192d25e9ab5ad75fdfcc36af14823f67fef4a9b9491027b93affd5af5a3e334591650eacc5cedb747a487e48e7fc8e5d64cf26045bbde1a7ddea9643538ad9df787919a1df560e1ed8ee5ce61aa31909fbae6e4ffacc998c9807a4aa374d61126aa364e6b1c6e44a780619be43048e6034d90a24378e2585de3c2434ae6e3172b40f5be357ebf8489e466f8c20390e032963bdd7d9347d61861925906fc988a27ac22c0ad78eeace9a0c4a48053696ec4c02656e9b93a23c5a216a3042d3ec5f8f645bcfd5d41600dc81cd07569bacdc74ba510151f77d83744f4cd5c2ec5f879b4b26b7978fb43d61230b02b97cf1d621d3761118c01f3ff2953f306591084ff987fd206f5263cf0d1613ee2bc3c8e1065ae42ee5113dff6cf5fbaa1765d7139afa8b52db9e6be04c3cffa249de128c779f50822169511985ab82121d94ca8ca7c81e4ff0cb7dbe7964dfa3c94623c2fb4c29bb3c806a998306ef84c759d8f768bad5f4e05bc72550748bd8e3206b40d94e6ea4b33649502d3bbd4f28b4187111295742726fb33b2e7033bec04761e498275425a1c0ea5acde164f280d5fab6685b521aa30d45466ace63119697c214774f53938eec256f4555dace56f4ade6ddcd727a08918fff012a5b817453906cb10642e92ed0ba0c63d21b86fe1109184939398ba5b273d9f98ba772d005dbc04820fa8c8d9e2caff0e5978b4000a39171a865bbcf1a77b50b4708f7b9e70b3268025a329d622df00e542ad55518efb3e0ae0a7b418e4982503492239a7d1c2d565d13e767f2089095718921b4f8bae43596de8fceb312e789f74b60f6a2de117eca909a13b97fe5436f21302057d21d3c22379da96ab3874e10fe3429b4e65ff2471a91737f27a8332bdceeb4351f6bce1310c49ca7e579aa37d79589518d6c23ba674763ad035cb74b76712f992544d7ad45c21cffd51fab6ff6b94d68cd06b92b0e3b3f6f675c11cd2cda0bca87d87f9f9b011f7ead739deb834db9d350ea18b7da7e18abc62c78cef455127b96eb89cc9d6769338a23f54851edf3eddbd0284d5f76e7d497992349bf6498d0076b063e81f107dedc04b589fee2c7d1f3e05cda9c4d9f60c3871c14ae91e3ddedad1cf4da5ab79cc6662ea3770ffa6c746f016eebaaaa577b33ff42f00b88e9dd428dbc4d3db2395bbff57d5a67f9ab6f53e9a0b18360068680c2502f255f6c810ce6749febaa1c72ac02875110d608ba09ef3aaea1dcb8df3c66766e8589d9e31819dd7a1212a9d36eab9aa7880b2bb934df938389c3cd4779d435489db34063dba377dbb1f6fa0d1616feaca864780b2ecc393f718f02308bc2ebba0ceb92be10945df561931bbbf91e2ebac6b278832cabe22879b0842ab03da0d1a7774803abb65b40540f35ccc2ecd8637c21dd82904b39e097a7dff0023d4ee772a6b6ff402c868c84201f12a09e5383dc156725d2030aa28de4017723fef7240dfa2583be782ffd103a38dcf8eff7c3135141a284d4d6090f6f7c9c575d337027f601421c5295d965da71b1be27dcfdf795ac291753f06210f57e2fd7b6cd4b9b9ea67b60cbdbc285dcc436b58c8b2d1592dc40b8ee8e44d82416fb0f057cc2e86b883e53165da73a00fa985f70c8abe9a8dcbcccda2d7fe77ab5662447af188b25fd13c3d96fc0d37490e18b62cc8d374d9d5d9e703d0f23cee2b2b9569e1e43e7a5bd7dec97b8aadb5843e3b77bd974901ca3d42a3864d6a11fba631f934549e0d889380042726016eab6926157b1ffb58299afd0e0da9c403e520481bf558fe348512b4999b937baa744d24300ff60095b33bf12eef0251e2eaf5ee5b6c7ea4caf1b9dc640338dbbeeca26c47f93897cc53e25d1dce415e994b3dd7970ab1a09eed20617c5890e68d23a0789b6cdd4299cbbf80c4239e238b23a40ef8ad8df45b872366f00ea775e51434a1d92d8775afe94741b01f5ca875f77d971b788b9faeb910a462f52870c833c5ef84f85acfc05f553425b9178978d46ed7c3aecbf58d681ada6b5a38af0a945eda9117493765d8cc95513b0ac73933749bddabe9da4f53547738d1cdd274b9ae9580522fd2dd581bf7c116c222e5873cf5517c6d8ad83acb8cbc7f12a90f2aa46a0a287cfede019e5698aa6c92a692393099f21d2cbe4d75c8caf0244522705ebf38328a0c797a16d28f8c643f5d677e5135053a38aa307401fe6c622f9666d96ba4a5d675e7e2ac86caa554e57d64b72f7c8e1ee87f06f1bfdab86da1bcb8b266359f5688b293a4d1e0d20e0b6a7578f015724087079221e118c2df1467c1bc526e43d8c6ff4f2375e92f01ff43bfe2a8293f681c3c98382e3c37fe0f9a73dd6e2b2ce96107873c31c347f264d21679d3092b216264652c2eade5026b87d30b2519b2f2cddd5cb98905d6457ce86c52738e9afa096601b2d1052d8d27e146644c09e33098e38410c312773f7bd8e526d21097e9bf5b729c72f315ce02d69710526c2d03e04e21cb124f093448958cb50bb046ad914788b2a83d077894596a5b1392a431b9c5b262a572b95920bd9b4a49618856e68b9a0db89bd1a3bb69b6cd21f61b446185551f294325e81700bfe17a334c6f1a8f6b801265034aa2a54d89da13025b9dc7f18fd359df2b5d1ec0eb6de8ff5f11a1e183437340eabbaf182fba1c94415e85a4dae36f9c797968c79bbe8b44a954bd6a8bf5a1d481d07c693fb2f044fbd911466250028758b7b4ac7a29eb21aa8bb3ebaca404f0f81855ac58733659fc191f33d225182b54aee5863c101fed36606ac73fbfacfae80ba392279d400e54e01eb768957e9ca375edb9fb1d29bfbe1cd67ab8276bac01040258461020f645bf8ae2b58df644762b4c5a4b34a3de01c61e7209900dd96e857cff39829d99caded07cb74f4147987bdecae129758ffe00fd103a81a08103fc5a9c1372e3af76d0f8344e9bf4299fd970a8c2235bd8f1062c62ad5305f9a232555fed396e34f72eb71c5fd0f12f628cb5d586395c5b299f81a92ac3530a58ded318633d1481d0d028ae188297dd63ab102335b15e7b3f32a6fdc21dd771c49657724e06a450e9e0bc37af9677bf3fc3803226436c3fcea914143c6811b26ce97282667ab6f565eabd00e88ad15d71df0711266cb4fabd736400455ca31b288e64793f69744090e71015a015173a593cb820b2c92e0ecec8d2b52f40762399072af123b7befab0273b9a40454d946e725707702fed1daf4174b38e6c383634c151502a1116018f03160061c1b45359e3833a412683ddbf2ce38bc3799dbf51c7020dbbcf62e58dba6ff24176283e3d94b3ba50d08c15b4a2657c931c123d707d7351127a2c49ae6c71ad757e745ab0382825a3fbc406b0d8a717bc56457a721b0498b0f77f82dbadc03e744586494f2b39a5ab517f352ed2f4fce97b3c9e5c57a26bb3cd5a730f101a7d1d974184e4bc48f7b2dc907eff64de8cc1f61f45eb1dc9c8bc94a3237c1657ca10c865986e1cbab29cafe8bff922fc67cece92981d9dc0b993ad177c9eeb9f569f07bd791829b17c5fa4dcae91ca2d479eca680659a4463b91563db01975a77156f803abe04bc26ca44a1259bef34953b8ea960996fe6571bb769fae32608cb6194b660a26aa74e667a31fe31d972b19e4ecb97a63d7952b28f11ab06d8c991d581abd400ab29696027e3902a6ae61fdea408d6e34953c8be6db9e17eb925d8edbf1a50e3182511dffc74bd0e353c1c4455f5bb4e7651219b61df7864e0b7ae31108e2fb5ddd7ae89677c8ee54af838f41bae0bfc5ce83afedd75e44c87e2500934bc9a64a12df7aa6e8a80dd1e9cc2ef3e21318e0f8bbaa001d7d2a5ca716463a963ebb3d9e0ad63463cfd1a6456427902dc1aeb1981fa8f8bb7ca56db391996e64295bed3832bbc412f166bae05304e7b54dc6dc3a1f433707c574eb46ac4c671f7617c5d3151bd98a37a5cdac88aa2205b31c80e5900079b72b5cd1c7270733d30552) (by decide +kernel)

private def box87 : ℕ × ℕ := (0x60e000005d00000018380000000000001c5600000000000048a80000000000001d10000,0x64c0000060e000002416000012e4000025c800000bfd00004d8000000bfd00002682000)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma ok87 : Closed box87.1 box87.2 :=
  closed (t := decode 0x6e22012af0e805e890177c3183192c409eb3b74fce0bc22afb057476e11723519feac6595100069bc646e4256f5647c0ef93fe84214e76a8b3735509052c60192d6ae8be66e82ddc71cedb455a35138ffa7dd7fa45ff186a50e04a06feb66887066a5c1db0d4cd35cd2705cc6e64ff155cc193492ab27c85bf31a7d0bca68f012b94e5a9c13d5de8e1e378b08138fdd8f9f13e84fde65805dc9162e18ef54bc27da4f9f6f8cd57444633c0e733940129f0e4ac4a4d373f32e46f6f2eb6a603d155ae4e7334954384e31e7f96b4fbc823ff74133aa7b1595ed337b001ff534293fc7fa05a3f9ab2c7c79754abbfb3ddaf5d040fbd0f013fe3c167ff92491bddbe7fa80ac3be6a4cf8db3efeea38536c9098e3eb92020eef454c2ba8e8ebd353d04bee828cf5a875468e516dc9c190bd9d114bb36029cb2eafd06e42e8c38fc2a2685cac7aea90377238d3808446e874a53e41893495c9d354a5727eaec5eda7713dd33f90d9965ef10112945af30f16d1e390f901f2f75f7d2582b396587939ff016adbbfe68026b4c8da667bfb23b0c8217e2b2c51f4696a22e323ee69259ae435753eb4e9ce25d2403379cc9649d67bfc884c212e6ced08fb6b06958cb63a2f8fce68715ae2a1f28d167e2cc361d53472a882485041683e30bf1e5142efca020da5102ed550ce089db9e35a27359bb0881359094aedbaed6a865f313ae88bfe7cf16e558c893dcd7524906294d4a87beebe2d3c3c4ad636b1ab810de56adc0ceb02c06bf5d0b273ad85499b661a3f2640736c5dd22ad31c30e4f0f8d35c3e26d7f88e91eddb6ed8a4d17fa0536b4cdf5d5c2736412e8ec147bc4d9cb01e2a9b82ec3a624decec28111a036a6a57a19938b4ef6ecd8ead5b023f6cbadb873e9ba73a947eddf2f8086bf2f26a4e44d523cf9635e8a7053a48501ccbca9e3228353fc8cab4ff017bea1362c58e0f4f50e077cb31cf73232ce22380cb4ad494eee926bdd8128a48c2e5560e03d4ba46ef0730c35642f53e05b18575a9127ebe2dde097a605cd21177c83d815ebf) (by decide +kernel)

private def box88 : ℕ × ℕ := (0x60e000005d000000183800000000000012e400000000000048a80000000000002682000,0x64c0000060e000002416000012e4000025c800000bfd00004d8000000bfd00002ff4000)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma ok88 : Closed box88.1 box88.2 :=
  closed (t := decode 0x2bd62edbb566aaafe63d25e357e021729d209072caca970b8186b118a6787275ed8751df674694e1b17608dfd9839f8fd086d8915d25462f7c12b4006982028963b1698995400b960d03dbcfaaae451e67823c7244e242d00b6cc7accfce85bc639d2883472c0dbc0a151a192fbeec3209dbd1cca11005c3e006027b41a83f56ed664695210ee8143c89380d332f0d057eb63549e8112981f44fac2f3da3c8cabee80cd466e55fbc315a48d7555a4c600a84a61195b6fd54abcbf3d12569c3aa2e0832d52058efb4f1d865127a0c17fc6e2e6f90be5bf6cbff62891b0106a792f94f5ac6d07b385da4626836190f11c2f2c225636ee10929d349656fe5780dc3d7305379e4b71cef7502eea23a588a3cc3e98ebb7fae31b1da0cb8c43e01921cd986fe9e4013ac59bc734e423f81cab0669065f8ad3e054fa983ea2cae2ca258fe8453e7d11b2ccf0b9f2e66c9123215e9afe958e586379dfab6fea07951824853161eb5443ce2002d7b64c91609e67289ee1f3291100cd26ef0fdd9cf39481a2329485612e12b7cf331c1b20085479fe1ebc6f99f8712281bfe9700465b78afe692f657aa7765088d2ac22a36ce286e23edf5a36c702b6a9522f638450047cc61680eb970f34bb7f9975e0c80656c0fdcdb5c795f29f37d3c36e1dfec0e02c2f117ed102009e36f30d3f67e1d0c1eeba8b2c373d784fb8367800628dd0a1d86283b19ae21e2f95802613a8adcf10c9d6b78540cd11cc8148f73ad0e733cb3f423f064b8f30c53284f54ff7da76b6adeba838c6e08812f24e2d5ed1278853251d66eb74db881c9781ec208f35fe14635fb0f2e1cddf787c6bc2afc862d8fef349d657a92ec4f93ae5d12f205ce4f6a577b41800cf86125d642e0b41faf66fcc4498528f9645acaaf9984e7c372177d15382c0e5d85a03c17837dbebf7e23300449934b6d1d818a1e133fb7fab1d2d1a4a66f27a346b0ca8f269178e302c0459f7306d838b94341c0e113f8b227cec4a984a4f88284500c6890de0cd490a97cff7006146060c6b5f054671b59d8bc2a152657c8c68530905c8531e960131ca466c141cc37f5b8b70d32581d1b4ac68e6bf65ce08859be7ba89ed3a1b2e54958fe893888515499ad39abaa70fba8fa4618422a591e730b6045cda82f5988050c4914cbe3a135d99bf3531fc938efbfe79d34c8de13e83c81a8a35c68d61a287ee808ebaf929970ad04e504a4bf713e8deb9b7100e3e48d768c133960b1842876f9ea5510294175a216c8960c3ec17b41748ccd5858c3a202eea5c3b50dd818c2673d0b08653b471cbe3365aa5ab4825ba334cb0f9ebf5308d9b213287294b610ca3f9e92754c6e54df5e02ef7d6fe29254c13c547bb6d23043b7966a81b6b94627030b1663a924ba3a337de097c98eb49cdb1baa0a25a5846fbb4afc6c6b91272ff392275cc672e57f40b642a32773d9841462ee0310e740fe1917f8a80) (by decide +kernel)

private def box89 : ℕ × ℕ := (0x60e000005d000000241600000000000012e400000000000048a80000000000001d10000,0x64c0000060e000002ff4000012e4000025c800000bfd00004d8000000bfd00002ff4000)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma ok89 : Closed box89.1 box89.2 :=
  closed (t := decode 0x68b5125ea5e6e3fb9c416624416a650de2d760d34d08e4892733a2789c537c11cb7e059b7c04aa0409f3004de1fb43d56fcfa03063616adeeb3551154ff5e440dffd0047bf7b664d159b98f373e8d35a6dfa1612a03a21f8004c67856d5719120f0fe319af2114205a8d7d532d795947f3982ba9651b2c4521766171d9410b66048648e301db171e8008fa6b6b69fd3af04dac895354d9e26eb9da7f85b30ea85097a882b05c44e8e3dc0b67ea44ce0ce25d2c703ed2a1e6400194668d25e71c48ee75d95345dcca5864b2b74c12dcaf711afe2a2f6e0749c9b53c3a2c44fe83ea84c7675c13a42b76c8da590b6b90bf55ea47d642aa0c5f89a333cbcf4f9dc63843a3e705d96e119dd36afb7b50c4f7089105f85cb6a0a7dc4977d633ee49a4ccd42358178e3e6626e4549951dccc11b3ef05a87983989b9ef2d1dcb4d602d4a1efc531b55edbd0cd6c08f9a63d61428cf23825af3daface0f96d6f33195e6764af8ff8d8d3f119b58d65d8eb0b25d8c84d14b35ac2dc7539c06fa44ef242658bfd5efc26e4c68d26206239543c58675f1498990e61bd7e1d89214ca6d319a61c736797d1db7cdb30ffbf3539f6c114ade4b594c91674a9d5a51fab522b32644b2a6d112bf6a00898207af6ee6ab4c2267fd40c50863d2c2f48b135f482e24d9a82fa27cf4d79ee2195b6ae508b0481564bd1647c6e5be745bc089363e359c73a5e154b15c05fd4c9337cf5644d403900216b23a41a5f3d5adf4b926187b05add603a7236a3374a7472a214d4d623953bece265b9678eaf8f993f01e74acebf8d484e9db4f3d3a38885b6831939d3e258b7b1b75c1e19fea499b2a2f404edce77b33adaf961f25c8f0057c3d4044d6c93be05a95abce1956bbaabce2c56f2581b0d4a0b68aeb0caf1fffabf2c39c1c88c507ebd2bde5e51452036d3684af23b9e850ee3ddf81af98eee00f94af177fffa1b5942c62d8511f4698093978d7efe4e3e34241e26fce981072a05f020565403756bf4b8a690432d994502339285b928b86e4ce60ac813f2bd3137fcced31a9b474005579df14dd61b53f189d651cbfb6ddaefd306586069369d28bf131c15720b9b9084dbc93d5aef8c4703d545b2f1d957a2cc3f12279bd70b22fb9222e299a97f07efff6389ec3027cdaac46e82f4554f26b41118655e7ee5bee764f0c40fd553dbe0ae4898def6b3dd3f77a5f78d8f3895604756f957a9068d0efe820610d1b0a1ec1424721ba50833dd873689b7244b760a6d091127eec05f07b79a1c05345f042011832bcfa3e099ca85d3514e632b9fcf0a0037777b0967c15759f251623f096287a9801b50faca29e0d58253686a8beb25c46093213d02d1708f4d3710e17c03e2fecd52ec59db8e7407f72daabfefd6e1752d6f04926225507d723486228856e84aa857196509cf03f81c6b0262a5434cf2b4dccba162932f1a050e0fac361da3ed09ce30dc6185f2e380b0b88aac96701bbb3e40abee6db5487d42d9b1affd508dac98d9e0ed36622f45d325a86335d997dc8a7577f1cdfa7d264f1af4527be678d0cb876047933b28f2133c9e6f76244723a358c04479908d9f6d1f309a093b967a8840e60a73d8c6efaed1ff41c7db1a668e40cd1269bcbbb9b6601f5c6a61a819d013b05e7d94b56bcb9da798422fd3d9a4559a26ac1895c6b633efae5ee6fcf99ee3fd2) (by decide +kernel)

private def box90 : ℕ × ℕ := (0x60e000005d000000183800000000000012e400000bfd000048a80000000000001d10000,0x64c0000060e000002ff4000012e4000025c8000017fa00004d8000000bfd00002ff4000)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma ok90 : Closed box90.1 box90.2 :=
  closed (t := decode 0x195a4483ca3e1cad719c8f11a9a70052b8ce6b842ef1c9c2b7faf8e3d07c63271faf8a0de4da878a2241579ebcea29ac31b7ba2c7bf65c873fa87e740820de962b2f76a91bcc3f1ced6d2e922c3095aee0f73120bf7af89d5345a6c0dbc875889919982ba19bdfdf4766d737f072ae150a903ce2d8871574adb511c6b2f7e16ca05cdaa484b5b6881178b4e0e43a5feb060abad1790febd0c66db7708dd4473028153f0d98b3134f4a748d94dab1cd17e6466840641785214297ef54ccd0cd3dfe429f55fa117b91dcb91adc2a3114de3173f00ed793ee0c7e9d95f22f78f0933ac463a4f40e99c589f97c6ba76f05f21ae2c3fadea432c09a42eb392858d3b33c9b2ee097bee96de78719ddb7592c8599663d222397f3b2b6751afcabf7cee19638ea7c791283abf2e642dcc29026cfe458d2d8b409dd7831d9d708b6b422228d304a4566a709989081476d9b2658c525847ea4dff3433717b6b7f2161b74c9dd424b3d2a86fb59f032c85d03d933bfe67799db26f58d0a32546db5ad4a0aba935b3ac924e223004475f039bab6ec48b68231e453aa43ab983c0d10e6cf56218eed17d2602706dc2dfbc6c4fe806bc45bfdd92a1bcb2caa12bde1bcd2d6a3bad8dc833290fb713450ef3834c33eb603b6e4224cd75bb95ab0ae9adaf72af9d52abd6b6cb7b81c925ebf1dad32e4961f2733a083d7a7e7a5f536ad54912b2accea5f460aa7d50cfbd9600f32d167740c5c993ee31632db5f2ec5a94352e9c9cd51315206120fbaeb22749634873a55348ff71ba85cc7f0b9da43bdf2599595e994bed5e7408f3df340edee25c59d53e4116969fb0347335b9d5d053af20be16bbbb03b7c4ea46e607b616d8810b349481df1bdd33a5552e5f8f44c22f41cb5432db523172515dc07c7140eb480b154a5fca69937294de5895ed1e57867ffe8d88d280302479deeed3bdcd0c575235a1bf7192afd7d97deb966a0326cf34ab7ba8fa9300a16612f8559f65040b6c4881f935e6ae87e537ed91cf851b2a33028e2cbe7570fc1eb1629d86ae72db2f1bc025b53417f4d5fac2129d93aebd8f72d3ee4edfcdff732bb1bb610ed72461006f561861594eb003fc419ef02ed37ab9d1f8047d745c7ca7116dd8009a0f66720220a5ec256efc24e0b2e421a648d32518fa0db24e5ebe0a2cc7413d22100d51960184a2c736cde4f2c58dac3b9d6a146bed25aa92e94f80d83cf9963bce095d559a0c81b0bdbb21a1335f2ff41fb8dcac0d8bc127d00944c09c8642a47fead0d581f01d6746cbc41a7a69a46a0800d5bfc8ba788d63c076e79bb9748a76fe39b7e49adfbad2de4ffc80a3c323931b904a750b0a9e1c175714ed334feec3109215f0b69d7ac276407890816687adc8a1fdb76dfc52842b730c8ece843a9923a427ba42c0754a1205f14191206b82449eb37945b8f443a14d321613d75d547b3cee6d5daf7e2000c81df95c87e7f2fc4fc97d349aefb4552333169bfe0364636c7504e46f250966e0c540a9b97e80265bf6d5db6e49b292f575a7862680fc3e13f3b59a88acdb3835b5fac1030180c0daa000ed66f8ff3ede3821ff3ec6db2330ad65c717c20a07361c2a00b9020c290261608c3f842e20abe8410ef9b38d6740449bb9c40f52cb4fb41f2ae0198fd11ae94de449d475ce0409e54d35d67a9946dd8c39b822d01e48a5e408064035a3a93ff497bb7ec72321d55a3fd87e81d7026dc132bae8febeb66c9125ea71518dffade6764a6de67c0cb7b914f0fbe720f7604ed3d7b9f179fef53f8c93d2eec4fa7e95cf6cf3f7a779364f1b55d4d391debbe8a691ed8a9f8146eb744d46ee17955d19a36a2ddb19f57d63c9a97cd9924ba8ccd374c4ae91f91bdaa021e450120b55b1ba1eb8d3c315d0e0b7f0eb5ea7c99274a4caf173edf8d9c50cead0f33d44d2ea8ed1c394c492f4fec5c8cea84ee3ac72b0165bd7fb8c5b3095283e05777ad74830f02ee05ccec4a9a71eec6fd580d9f462d62ecc93bd601d82d51b428c118f018084319278ec8ce8f4c511833fa1ca307e1de4406ddccd9a35c049fc896c0c51f934e3257ace8ca61708732c23b72cc2ddb80c786c6cae938b647603670da67218d834c32f5b496fc1171c58464b3a1263db150f67b614fe6ba8f4cf5a1244a0622b160567781c20e98959517e64aaa1d834429ee697f106a5d1a895c26edd4df9af58296557d1ed11b6f8d88128de8801aff2ceaa3cefa727a9deb55b10d42cac4df055e0aed0d06578ca36a940c167a69a4e310d2201296f22dbb5c1654c37516effa5d1a7f3ef4d766f6bafc090f4c6dd6fcdd744cddcc2fa27c6b5a89da1f03356168a26ec330bc15087fd6b8e7d185ee02a4efc639c1851bd93aadabf3cbc237086787e21272ae3a7c4f600c6cd8730d3bd8217360f0c8ef16eb932f057e772e7226b9b4ec9fd87499aebf3288721c4c16798a86b8d7d3534ff3eb0c56e2b50307853decc1f19823708f8234d2748fcaf84cceebeb7ba026dab1ae5f77ed0570e7691b0863dfd4c2db8fd02a8b868468358eb26dc167466b879a7f418ee674ae2c2018c407a43d4e30b54a9b4c625d5f41888d064993fc04e06ce82a0941766e06ae2900df1c7ff9a265f006b5b9b698e6a903445c5cacebde506f924669bc6a97924eb572e28a00276965b286aff8f6671390e354b7a4d9de9d9642accba158d352b691ef08a89569ef316e954100f8c0550896fc9cffcd57d28dd678564a0fa9917560c7764e8fa270fd29b988e6b3dca45409264ba3551ccd8c98b2aacdfada05394f114d684ca926a1934f6db4a494482362ccc92c8c0c590e83db43b1b2abd000b0cb7e7793fb4e06dc8609c284bb613a4898d0a44b5043404cf09dbbf07ab6cef0eb7c53f511950c784f9ef91838e688be6872c3f26b61b77b6f29c3c152736cc70d9f3c876cb20eaa5313e8c22710e1575d52a5cf4cdace5ee1a65443dc80c5a01dfd34ab43efcbd6014c1608982b81ac0c43911cfec72cc9d35ee6c88b33295c1ed682656125967da585f8c388d10443f87a7a604e033dedc8a15042a84420b97b0f8082550012ed9d79f673a04fc281b5f6b8d3a81f2510ce4b97b7ce715d4b2658b618567772b110e45327b9aeda6fcc2a4e36ca52cc8e13d9192acc7c05b77c9252968203a10379ce4193357cc04bb145d442ad3a0db6b507328eeb980897665c1344d130b879247ca367b32d3d0413ed7d83ec1f3080ccb3569b8c22cb3107fb46ed9a84ca764b607fb3cc5ffac9f6447ae5405201016e5bc8bba40435655695dd7eb12c9e80c387311270e59f24994c46abfe99063d7dfd08a4fbb87c00c83d0ee95a5265775cfbeb10442992d16516d709b5861e8e75084a76e2e14e1e50890a76a40313c6e657f6eff38a44b1e8a5d28874fb88e97e96f83365729b5de9db72be34a683cb23bb9d2f4f93d587cac8a1d21a76bc01648bd4c9e2333cf02caca4713713d0c125a6db562bfa3617c6b547079) (by decide +kernel)

private def box91 : ℕ × ℕ := (0x60e000005d000000183800000000000012e400000000000048a800000bfd00001d10000,0x64c0000060e000002ff4000012e4000025c8000017fa00004d80000017fa00002ff4000)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma ok91 : Closed box91.1 box91.2 :=
  closed (t := decode 0x2bb192b0022bd90bac7f40eda63070764d57efdc75e0bd82756d6ead31e78f85c002b1b3f36a589eb966c394513e55b018d56e127221ff1eef5fb18f3744b97df6e32eb82d5394e14b9943a282601cad640c72a5a27009e4351ae679e426c41696dc50dc35c776b7fb2d1d67d89d704521b83a62236ae2ca26aa19ecb319c7523b9d8ef8a452af02f6c589acedceac954c7836e355a176b977379ca4450d4840f62486ec16310a9b9892e7de7e7429690d4cc69d0eba178f659070408ddf80439788f987b4cef405284bee469a3212d734d82930b77df2ecc8c7c56ea95d5b95cdbb38f79c783f27e05b7d4bec87a4154b2351669dc15e3fc758bca37c012971567b1e964352f9dcbe5afbb15e8615001ea1d6d24e43eeb616dcb30c1ff88b2d4585d9882fe8681e40e4eb83b7a92f3075fb064e56b5d4ec9b3da6d637626e4137fc9755ea15cc1f307fdf33147c0c6ee6d784f94c660d23e93cdbb34061b550528444dc24550a3db3183c2e1b0551465376fb2ccede576971960a33d8b75d064b1f082d51473fa22d86192ba1b0329db29d9c465ecfe59781cf905993c48cdbf1ff05dc3e2b865c4adc64f30db10c3ff622147375ac4f7e6001bf8f25789eacdf90bd267e0004820370ebcab59c46793ab32c11bf330045e276f371e80d8ab7765dcdbdd647d56920bfbf640b641545ba0cb9949e32a0741c2ae0cb539ee72d4c5c67c02d10c28d403fc4993cc03f2fad7feb9c08f4162410643a258ca857a6c00f8e7b3b2775254b4aae5f01dea0eec64f3856610170ed683b97553c48bb7c046bf9a3307febc96b37b69f814e80ee0d4b961461ab9bed711d7313695b8781b2e6777f0cb0b4878de61cd1be2dfe097827f182fb731cd73023243ecad83325e4497c16d8a62f6d1756770992d0772e12a1795a0f337bf50d2070dab297e9fb3295c07853213a4d2f3ce9bcb51f040f8e1df92d1fa823014ff16c467cf0115030165ab7b60af389882f116d2e2665c9ad80d166a82767c504bec628afbe6746cd9a2ceb6ea1d4aaeb16692cabe9e830b078c703d4c3b419b4e7fec744f0251b516dc499c2dea499f0621446ff6fa9892177fd04cce4b8f84474c1bf94b0f2872f16b8d461f1d9375c80b24be7ce7f57d7959c66339b2b1d93af0ad4ea75ce8428cceb38dc163b206bcc0899dfdc72c6b4e08399908de78d1665f1028e489a566d0e2884da3b79ffd72548e03b92214d45269cae1012a3a3fa0d1ea46cd80db0d06fb57be142672896f58a1975cee19f1d198b88bc7a0804dcaf1ace945332704bf7bf07ef16b231a56708648ff40960c938a168b431e5e32e1ff397e3fa2f2143b7aad3a64dfd15ffbfec5fc772e1565259c2261811fa462fd53da8388057d15d5abd8f4c6aa48789b7b9ff74b76a78d9382f7ca7fe2867ac82767ef6a30ad80432cf855b8e3dc8c60f65e84efb6288983e795cfbab6aacaa066a0006beab2ea2876cea698584902d4ff61b1c476d2ec36d325cef39a13b1ed12ec9482b8177187fc07545172989a854652cabd168db816638a767b88d8c610a083ad237b3ae72093794117dbded7f0c3d82171710ac699f24d33e0b88af9f44372aff819d25d2ce46b2c700d6897203824739fe0625ffa49ea5a3811645f7fa3decd36f9b8f9a580004639091b43001d34ea60e1028845685478b21a0d107aa5fd5f9c9bba874e36a5cbbe91269e5081f84bd6a594020f44bf083a786ce430b33645a609c553648e471d518fefefcf71bf034aa446f44e783231202ebd4dd805f0083c0df60eb6a63b1303765258655090c411e2bdc65830b753beab478df50ae9db2a491538c018f06c2a970d337911e4c5841d9f18a09ecc2c11b5561c043f9a43302a6185bd99368ee2bf2ee9b9a87a4a8e1dc2f61511b97260f1f2ac09aab5d9191881b5f5150c371c14f16b031d42ae15503e74b4d120735c3dcfaa49ac1e6e26d5136966db05bb4073645065b0fd74661f78da4d3c2d07a5db777e5dd8aef71bbf8689c83edb6bfcd414f38203fdb6bd1ee16892bb5b9e2c2dd6a536a76842b20669c437f43e2e2756fa3c7ed5a3ab2729abb626e718aeace69c7c0dea2d02e34dab311b35636727362c2bf9f8007501af89b2d623cc6304f3d2247ff0ea2aad75491077c2ceebfcd96ea3a7c1cbc212784227276f270995bda7758d25f8caf24be23e8e9c305c7bccc3cb706bc9868ae649b4791f99bc1d890ce361d1878704e59650d24220d34860da1be9d212204efa82038c02455bca7c9e6a8b56eb8b2775a7aee54748d738cd0948000f3c3632b97c99ffcc2b0cf7cab857692d263542fff588998f28f61235672af61fc0e7998639143481a72db4366521a34b5818ce19aea5fe559a9845fa902686635b9a1d350aca327254648986f760e77ca12b09a7def175735b3835fb0f0c6f8c563659badab5bf9e2dca268aeec50ad3f5cf37845d0015e6e86bebb8c487d80d86fcb8bd5433d380f8cb5a2c8d9599f462733e4a75dc752190eedc41d1947de740bd17a1504d80fc9c2f500dbeb3659b0b11069fe297ff556cc59d9e6bcfbc9d1cb65423f647ba4d3ac3a7781d7878682b07f1426e4) (by decide +kernel)

private def box92 : ℕ × ℕ := (0x60e000005d0000001838000012e4000012e400000000000048a80000000000001d10000,0x64c0000060e000002ff4000025c8000025c800000bfd00004d8000000bfd00002ff4000)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma ok92 : Closed box92.1 box92.2 :=
  closed (t := decode 0x4b761c2ab87e55e2650ff4cbb71731a91dd74049456d00e1d89f3635ea0a54f3a717d58e6f797aad09fedceb0f1112868603773f2c9067668db8b2fdbc5d2e00636e11e23f2580ee772400bb17ae4effda937ef50bd9db5aaa4887ef5ec4fac58338e63d1145bf0e744ba88ba456440225977515251478c4c127da39feac6153000ccdcc251ab2b04f786566b6bb9295215a3c29f2d316eedc22aa59905fc5e341ede60e7f4bf148bd2c3fc1525e5944046a6f140532895611cb0bd655646db39804bc78a7062f5530660a50fcce12f53c488b287548f15998f177a78f46dc639f5d1574afa3f5c5a75390ac36f5b62c84e981f30b43e851e308632d373e76f4525230e12aa3cd1ad6d2546efbe1954e975705ea2395aa7bca1706610c6b90aad5393835238a7a0978d9b1e62bc04870aa49b4aff207f79f107a3f51154b6d7a028f80aa21182063070b73977eb6c56019f009335774e1307424988bc87004746c09175964e4e3e36ea192013df2b626454db7ee7dcf23d2122e35677a1ed71e76db3a59562fb564783ac7c8a8d8d761a5769648269a6197925a490227232ec184852f634e07682c1507d47fac3f1448f08008d7bd40b16214b46ee50fd35a101156ad8ee115cf9a21774fa06c61c76517228463ca3841bfaa18d4045e887bcc40da5059cf31f7c1f31547e65ec664e44e0ca1952d655bc1df0bd0813bcc6736424f46d0c32e2d0f56926087bbe2a6b7f5b1672dc3fef0945fa6ad0755d36e71b39d9ed4251b9719429657ca63429175cf65ef42e0c5ddde14f08079e5cad71017d3dfd04b2eff052964fea46c7ca60aa8a3886de67e55246fb22716bb0a7510db2ed2e3291789e031ec08a828afaf2f03de4cb64d2c30f93541cfc3ab2a630a3f7253f509791ac56c3d4853b452150ce51bb3c958093a8ee4a619843bd646caecdfe32ceb6a128f5063e00f5c6015620e130d8b1400a0d150a328b6a292bb4444ced1c897a7c1fbdfd2b5d98ca0d117a0f14f3f7a64986d6c96b3e9b0927a6d1ed45d740a02ed7a0fba116b3e0217e16f2190a7e81b9dba0ca7942aba38897cfa6b74b5d10f9620261766449adc21ab766f4e245ed7f30d82cafed847796fee0a4d2ba73f591fced2605da8e3b14c71104dc0bab8817e29254b963243553e831956a671861905fa8c276b92d7c61889a16ef956465c5cafb25e4b4759982a90423d58e6b274f6604b508668a48a1e232a0090950ca2ac7e12f5e81f4f638d11548fbdf3305c5b5979ec4971a68b406bb2170f39f5d18f9026a256adc459258c96fbd58beac3dde35244b23dc0254f54551667703b3b5551857b29f317c86f261eebc27e2ce0572bde7f18f4c040ff869babaa3d140153797048069eae529779a7e20f34317addc8cd4f49278d63c2ca85f65fcee18d75b1af76575ae305251708e9e1030fcb1c855b07c405da3063bf5cfe29ba78c26f1e29dfbd32a77e8307ea23a3d0961064728acf5f094d100a5d8c3daca763c81ca4bdb981319aa02f82a0ee540f3548dfc485d539dba95834b957cc8c4555dd533a8c53de1b9cd1bd55a2737e622194abdc6e33e3db27af854501291c9da355a44718f09742dc157a2cd9b6405b87e8276714c52a68b7b9e82a3d4d63279f64e2922ac3ee20f078054d0a131ffca0d6f05e8428c1bfdf5b5929021974d4890b421dfbc0810245b036a5578f8f447f759455a373f1cfb5679a70add9a9151846fef848ce134c75714a151413d5199a0b141a64c6c10bd65fe2eb791b6ee4e8dcf5a39072303acbb5f0a623c2de20a5ecc7c2d686ef457b30ca5d8c8e334ce279ddaf66f5aa07c9c57c323f4187ef27f171865c46d679fda6b2cc198ae549acc72593ecf7e51943e1bb13c8df53d16545f9c01386420ed87127d40ec64ed0ce2eaf199be86c6513daac3725c44a1ae0db197ed2e277cc601c9c265ef326b044e2d357c8bf9185a3cd97056e3ee4dfcdc597821bdd9188a25429878051306ead25c5f7460c227bdf53e4e40df178b57f69cb81cf60304286b697b46b05168557793d578d5e284a13786728888f77aecee4977a605c42e56dbeae75328cb4d7b6037fb374ac7f7f5176e74ee7ff87a1458a93facbed2bae74e3d75389431819a676a7ae29a027558eaed7c2667c96fbfbafd84751cfb436cfca12b43fd8d209a3f539ed2e1ac556ce05fbadd76932062ddecde14d0553e7d397ff6b4a48110e1bdec329e34571d84fda7b89185e1363b5b0e5bc43e7e0d7c31323d22e010732669d3b2f8defcac72cdfbb1ee6e4734a74e7fc0734605f09ab4cee57455250e960d9cb2eb4328e1426b80d8058a87ef5412c50b6e17061a2bdea585db5c9f772595d842e7ce1f4f0197b4c143ca2278c45536be0ec619f49e61cf7750ec477b1c12bdb3ea190fff79168ab9d6a2873a6d6b6cbf6cc92b520fb4876d0e75711f98e29c6332229d73b0c57379c243360b6c3f1288d5253b8cc4050e0dd48e3256a31849cbe0804ae3694933edf2fbebc3b6c8398b43872ae65e1d85b083a56c1ae8d87074b3a93c5e29cfa8315b28cd5bc8d85ca6ba913c413c5b0767b5303fd9d0d78ec6a435520eb123d86f940bec941672503ec51fea5a319b48692645fccda7168b35a9e708b5b7e686d9bb8a78d46d3c926fa677731ed3700d29ca9864b6accb90f8385c0583b70560375647b9f4a802c666b7a99837f3bbc2b94513ecb6a4c38df4b65777329f7e89f099e196f226af8c84cb536fa373a312f134aa165037eebf49f3abc0a805999e9eca576e07e89d19c65d7d44b25bd23cc84b01eb2cf907e77c3edeea763ea3e47803b7d10660280085cfc8b3c1964c9564957026cbdd1cececbb1b6187328152691ce2eb96871a663527a3213ca62c0e7c781d40bc2a47eb00dcf89c78b4f647e8b0a7e928b6c5e5a681276b48f06230c47f9991a1947b38b2336ff76e6d392746ba90f9f2797261baa731518e10b696216432b1712b3f33b8905cc76627fd4704a164fa28c871e4fa2c62b8c5e171045289e53abcf67a57347cbef7a0e37697efa5fed1edd4255563a399279982cb96d078ec543e9544800043c69d372a4d66fa4576d99f3f37010baaf1f4826c7eaccced436f776d4113b8b5e7300782e3482d1f946e61e64a8716086d73c77011cbdb251d0cd96b6238bcc9f43c748907ba7ba3996add1cedeefbd6bc2fe6eca1a84efb2052265b9e5623b40d08eed73e713e8f5936d56772a5f42b9aba007b2756525f18265e9f907a404e587a88e167bcbec112a70f2780fb5a40ce9c7b156353ec4856209a5396c63c46aa269f09619e8d7c1ea8da3fa28b9c8d54d65b95251fdb55e4d5877736d3adb73b12523ba6044ec7cc2f8e4800b0de80e6331f97751758e3dbfde4ebee0c518678005a3b61bda3e1b190a4133584a0ef698d8e093cdc1603ae5d7105aaaea18fc04b700bf5432d6ecd3ade10b92ea9a33582e9ab2a965b5f89ba1503dee7344fc0ee52b1547694afe8cdb7e8c9f2db7037f9326d26e9a239b8728bf7628e4e538664b036e090fe1159a8ad7df64a6de689a0a55b215908a60190f503256a480f4abba47e712ad89c538862dddfbbf9d03dc6aad71175b1c1385b150a44bc2670355bb0ea31aeca23b12028f6fdc6de37276ac474745f960fe7064ad5b986037578bf6894cecf5e3463f76fd2d8212757ee1ddd9eab0263be7e2027bf5611b24ba3c18ec9be6f3795106ab341bc3c07cebe67e86c4755f524213356ba64a26b8e742ab65cc53b41f8e506f8c187b3651aa796d2746423bf1b092fa0a0dbe00f9d54206e6246ff65dcad4ade6f7a56dbdbc74ada7b4353cf004f1782ac76ee4f053568edae87381c192642f6815f91260deee79c156870375f823181246f1b77d4d99cdcfc6c0229ba0c46aa44076f944d2803b83b95050cad97f4dc1ead0ad5ea309f1d6a0e10f73590a280ceb7fff7fb0198a382783cbaeb680ba2e665de66e25ba42afdb286bbe002e4b2a8779aa8c7f76466bf042f0201c16d89fedbfb43871f23b72712614f982d14cd4f7ad00f1e80fdd9ec8565a64dea094356c5b9f9a547f71d6989a3e0f9b9f633798ac45535d7add4073bc05b325c9ed491d67b98c6ebe6878d78295c843b9877b9c0c074ec974ad55e52b1927aa06d2dd1f6b02bcf47a35f72dec5b15bdae204cdb8d346d33ae2f12d8983a26fe49dafe322958bf7ec19279a72f06b92646b1098368e0048fc26cb22ffd0e1f0cc8518805b090f2dbc473b0a451d1e31f28969760b4d420f6a4531e26c1d5f377e56833557832988604e4373865860b8af6bae3c601338a25d568eeaa9a1b7aade1719d73433578235e259a2b5a5d843ab29f8d52050a4b3a2b3fbbd93b1501f11761b2833f4fc7551b84977ec4d5656f1034c039a35ff2ec05434e21715a4ea4b1acf4ae6f1c76ffd1185c917aa35293c07a39b0fc147ee37ba3d809dfc74b6814ba96a59d7076b72d88694ac8b1b5101f35b28fc831c70ec318b7237aa9bf808ce1e316a53839a0cb0299db18f9090dbfe5cfabe1bada327d5bce46088a12e1cf6978929802ffae99205bd8242b3ab47d54a6574314f28a6a8308be40f1482cd312a6bf4e299af01812ddc90f909865b9b4869f487c9c736fa75f36103d2040f073e6f5771ab0502f42d5ac0bbed8e3f11cd6272a06ad0c76f41fb6fa7c19f103bec388be1d328583452799665d79e949f73407ad3daba78ec758f1ea408c31def60a4fa853e3c1e401411ece88cadb607ccc876a4dd25adebffe6ef4e567a42388d838260f166f514c8e17453666291c642b4698828856bf9b24213aecd1915bf70893d0fbdac190138f0073904759743443918297b95803a39b01ede3220fd4e6e31eb1f297005192834dba6b7393f2cf3ba693d5c1337ac668cd240a6233b7da11ad50b2eada8a6a9453351042f92590c8b74409cf91df471e7f43cd21faa59d8dba2a08d5b4be5f94036461a4133f8fb5681fa7c696b25d03e9c6c4a9149186bff18c0abe25fc6f909567ad3b294c71095c7ef5962e99dd49568d802cfebdd3cc0b82aa0b9790a63dbc877ada2d4e8e650665362554e9b6b2490bc1dfe4a43237591ea4ae3e141f95941d4aafb522dc4f217675ffaacbe336915e41ae0fb21f7ba19f6c2a79fe561846ac9fd9dcb6ddc2f85e630f04a661a3a905b) (by decide +kernel)

private def box93 : ℕ × ℕ := (0x60e000005d0000001838000012e4000012e400000bfd000048a80000000000001d10000,0x64c0000060e000002ff4000025c8000025c8000017fa00004d8000000bfd00002ff4000)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma ok93 : Closed box93.1 box93.2 :=
  closed (t := decode 0xd1838f701db51c6160228504c28af36bb2232167f5631303cdd1604c962d439c103ce78f77873dc644d330142cc36b7e3a3d33c94a468f07f003c2a3ab79da69ef7cdcb05ef6df29ec2721594b12c76009ec31b37a726748d27f146cdc2e13606f3b4b435316ef3c26971e4f588fafe74873fa1b60735233e2686de02459fc5513315d5dc385077cdc163f0a83186fbfb30444c0cc0376701f824bfaed278b8159d2e1d06d481e376e08fb6600090d8bf3c9962bf126c2744b436b7eea195172d515f919c770044e785cfc0a81d4e15b8b5be893b3205ac1cf4dc473f39f3ff6610d006eed357e7d1c4db545d8204498fc8d6445aabb0b9d328bca918c517b1ce283e771c9f640d571cb8d3b3625479802fe6c843a46cc4c6b8e6b0309977b6e2c65662ca8f5a876d0ba1845b2ab726c45f542c7e73bcefcbf079afaff002168f82e0644fddf2851aebdb6c5063c8f3d53c8f623818ecce1093a00ae38713538979d8ee9b96fa2e0ef25c53165619e0bb3fbefd35b009593800b2223a759bfe17e0fe8c2a16da6caa2282128d452980fe1fd1204cbb065432e7c852b35c9004778630d29b8801b4b06fc66d7729ec73b600250df3baddaf68c548c56e5a3de72235b9278a28eaf582afe0147a2b027a6f8b47251f5dcb66a8801b4a3fefb2ea6b20271ed2188cff7b43e9e44b5ddf047dfdbde73472e140dfce944d21e3d7f590175e355807ccefba209ce50f25db055f0ebbd35bd75cc9df430bd2d268f53ade56d18bbac128b0378d6100744280cfce) (by decide +kernel)

private def box94 : ℕ × ℕ := (0x60e000005d0000001838000012e4000012e400000000000048a800000bfd00001d10000,0x64c0000060e000002ff4000025c8000025c8000017fa00004d80000017fa00002ff4000)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma ok94 : Closed box94.1 box94.2 :=
  closed (t := decode 0x15e6d8f1f004a4321ca25080bb9f54858fb3b80b266e866634be70a515f1e0a07573fb3404d53cc8b318a2ccdeb4b60b8b59381da7fbaf5401f0d0e524d41b557e5c15599abfeaefaafe75f4af4d22220edbce708df5e10afbde54c4838d70f4f3583955258418cf1ad882d18082b2587d75416cda5db3b8c07a89ab779f7b8eaaf0dcf39625d71fb3c14f822a5482e7284c38c1cd5a445d46c02d1729a6b0265ea1a119e26f82707a9d328730111d0788e29522be61f86beb0ec2d79237afdd2a51857035f268208ae3dea931e621cfb7c009943e16b785aca1f96c75572f4cbc405a763d9d88e0cd60217c8c2e347efd2cf6b587433e13b319df844fb606b5da822f7bf1be721e26ca31c78dd49791011d01683c1885994f66e795f82ed83b100009e842d46146330fa5f5eafc80a) (by decide +kernel)

private def box95 : ℕ × ℕ := (0x60e000005d00000018380000000000000000000017fa000048a80000000000001d10000,0x64c0000060e000003070000025c8000025c800002ff400004d80000017fa00003070000)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma ok95 : Closed box95.1 box95.2 :=
  closed (t := decode 0x40815fd664736b4d3acfe307d11dfb0311f13afeb2ec6a37018feaa462b946d06a3547060a0724b3a0092f9d49f84c702c7309b5f3c84d7db849e3c4d592b76210b7715e363f195cf590a821ce1d3986a16b5b718aade95383a07f94473c8d892fde49d5df0fbbf8592c4aec007d37a24d332504c0757c3a7e8ff17d8c9ca4128d16136b57e27d2dead19f976c6fc4f52e9e0eb1a707243dcc08a5dd47a7944a2ce3476296e8891ef3c39a81b64fcde77ce4ef48b85d1c03f80c1ec10586ea9333db5f5bdbaaface17c501f804eb16b14ce452dcd2feccadd688205aeb05558927a07947591661f0095e615e97d0baf4319eeced11909c783956411b9bebf9c2718f4ff54ca0e77cf7d0eff14a4489c805d32d3c59d7c7cb530ccebe5eacf05a3e4d07118e1039274a567c36f9c7b6be09bfa971420511cb05939f4c34d6217d5e3bd3b10169d05773a68fae8919b2dd167c9674e219012f22b94b941dd8daffb0b9445db50ca2b9790d815a5ff1fa75e5e834d294c08d6fcf3fd711655597cee01988c2d030774bcbc698d21e525741dd1250b87bb5ca1c3a855cf3752005a7d977d318c2d24a6bd8caf6788eded5957d6dd5e8351088ba37571978bc049104d3e0c38cd3c06e5a4822fc67684bd2c42d61a6aba040397fc340f9778ce5373a132c301be01bacb74ea6a482adf369b7f4bed6db4e837207d50d73783b5dca4c2acb343926ba42883bde8e8de136abd17096f60a476e8a865d67dc958b5f701c00b5607f3ce9c2a45a7fcfc4d9483c13da57b2f8770c28cab8c4c638c7899cb663937caf1eb7f1ce65542bace13c37be6842dd61ee12953b5fb419cf14d052d40e18fd5b3c3eda30feeef726097ad986e9b1625b5e002e0f641aa6188f39df5104fe049cc152d76bae90fe01ed7dad5f8930db23f6f423334520fb426a40e5cfb24d8cc64350e72de1110cae19ee5c60b4d94b1cb589c8a1a973dd3afc0185a40742184eb704c14d758aaecad3c8629787beb6cd86952d8a93cbe039ab8bcf5ae60a88f73f462f06501996384fba651c4fb16319e197b5ef6d7af0a672ff2c3482e341aa747ddf9c7135ad7d28023dc1fd3fb408e3adcab22c0a4b6f3557582b980ef42b0baffe45f5d6a569fe2c4d27742b851ac42867143bb9b7e5d0954019170fdabe0335f1c92202549a43da5b0d9aab7fe667fa8a5f406a722909b04d13bc5d829a10b568aa6bb16586e8744a6596c6ecdacc9be83c3dfb876ff881379bf26c91701465260ab13be89eabdf7d012b6b68e50567fd66d54bb5e7f894c3ddc80a1091a70d86704802ce2c0dc15f53d9d23dd28a4b1eefa2b6b4ee63fabb01432ce659d20b730a179842ee420ccdd7539bfa054be59d52c1c7fe77cddfee9ccb79f1a9aa598a8e11014457341a257ec099a5e3e78a6d7c45bb958a09dfdc3cb36b74c55f9f0b82e7ad0eb38ff7594b8b2c3f9bacf6f71254df349c759eab268617245b25cfd94c278fa37376786adec83adf5147531d305a4f473a108d7fb818bbcb4bf7d2c4716a0a4bbeda1119142a75f9026b4caaa41e0e7cd3c5abe3d78e044a90028f1cb0c96d8c8e2d43ef0c5ef054c8735175b30a67e0d0349463f8e3eb8355344f315d4598a82e37ddcda7b0b250ecd9caedd6e58e5d5752d3750c29092a7129a2c65605cfefb71f28dc3e6b60513cdac74fd08e40468818630e680e98da6c1208ee38a2ec9d326be69bf4e20f5f49170f670234d7935c10ed7e570d14b88da6fdd89dda26cd5cbec22a77ab25ffe14746056652b1a181bbf17778dee8ef7919c31f0b89e21ecda3569de89ef3374805506856eaaa1c613d300a9d1508d730d9d42c359eb6add356472cb11d9be58a4abec98cc5d3f489eff1893ff92fcecfd952f367718f1a05b08b00d38153812708f61f712ef225d345ee268a9eb32f3e11bc27c68af979b4904996dccf488272f3a853566f326b9527a10d622d5d6175d059ba7fa78f1b4cea2bc9814b326e862893008e305ecc53a26873fc2a8a7802785055a43eeffda5be96a08d01b4811a509bfe86a96fbf03059c9b223d9f33cce3df9a5d789e8b098571da9def387b339a3cb926ee16aad88c94cc64192bd0dd95f45be2ed9345a91e500550b88711d6893128b29b593e13a1d7ec44bb56ee3b9e52de0595d7a1f05f56686ccc68e11a43b1f3f386bda481c99f61f8ee3dd402a56c45da3e2d61708739e9ab6cfede90facaaaf574fd87676c1d22d021685df1f3cd3e17267610ff06da414cf4d003acb5eab76c04afcb444736824eab263b108d0022f8a3ef13c7e57c53df31fd1ae00c3669051ccc7c98796418b5cfc324b953b39c6fa8e2a3fa78675f0edc02fb5f40e1a282d2c41797c4c1a5359e38150cb29575ef2f8a9a7f65d9603b8477cdb0183c3f0f20de2675d7113356333ba1e935e586c836e303726eeb1452aad6d675bef6a5aa6a6d4d93508991883a229d20c46f8aef7ba93e7433f5172c808985a438f6664a58f46a7e523016a88e436b4198b4592ba15ba25bc2cfd66566a2e0879e0618fccf3f900732485) (by decide +kernel)

private def box96 : ℕ × ℕ := (0x60e000005d0000001838000000000000000000000000000048a8000017fa00001d10000,0x64c0000060e000003070000025c8000025c800002ff400004d8000002ff400003070000)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma ok96 : Closed box96.1 box96.2 :=
  closed (t := decode 0x2daf089fb892be009522afd936ac1594780d9dd6ebd65138468caae6a578eda12d97f8122deac8dc29181682972f4f197ac15935294c800914b4836edfe9542d2044e0eb45b5af7eb02fc3f997dd5d5b226427dc4228c28782fc34c8a2f18989713cf366a4c9ba6a558dada327161505d796665513cef522d8f3dbd18439aa93baef1531dedc0c52c8c4706c45fee1094495f9476122ee66a391b60814868a72aa74d03fdf8b5a2944f09d0d1d6d7921ad1bb0d251fff6d953beaa70d222365faf7ead99485e35707866a3c688a01f16729f64af973d8e80822da68828bbe83f25ff029ee329238bd95ce4e9fa92bdb0c451eb1afaa3eb79c1549f6e307552a3230e179b38e9fe97740725f0350342c8e7ec91854f9c3c525209d1e68814) (by decide +kernel)

private def box97 : ℕ × ℕ := (0x60e000005d0000000000000000000000000000002ff4000048a80000000000001d10000,0x64c0000060e000003070000025c8000025c800005fe800004d8000002ff400003070000)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma ok97 : Closed box97.1 box97.2 :=
  closed (t := decode 0x60a3c2893ca4d9ac009034a38c144757014868557919257fa995ce19b636a4278b16fd5c2c5cce29f8477af1d9a377ada6c5d1eece44a445e805c4eba77a5b2d84ea679491136b93abc5488f08ac32ebf9d5275b96c896c6e8ba76da8c6fc0935fbfe20bdce983f0fb741366fc4bdb5876f8ea80c5c427bc290542723d55a7e9ee3182d7804d1e291b558a16159b42e45302804724f8decbc572f497847d3b0867e1ab7365a6c8d80e7b2008f192e9e385483f8519d33d1e5d979056c6e8a522995329c1a0f2cdcc022378fc0ff94ab15cd905bc47137a3ee81feb3d8cb7925ba4b5d9b528a54443a45224d196ae475a6caa587a4d60941ae427f6b3457bf19b465da30b6db5e80cf86f46dfc892e5e0a7269d2a78f4ea9db58a05dd12c7ead8f9f68da380fa363b14637165ee35c2503ce5f9e57381d5d1c8e00b38929bb70201b77dd87818faab4960f693ed0a344c572b5cc3221568fc4253b23c68fd51be7e5b6c8cf243a773f51248ff7f50f9680a7db67496db86e9ba3c4f8cfb1b010c6798bd26e38ac886118bfc6a3ec46505cefcc) (by decide +kernel)

private def box98 : ℕ × ℕ := (0x60e000005d0000000000000000000000000000000000000048a800002ff400001d10000,0x64c0000060e000003070000025c8000025c800005fe800004d8000005fe800003070000)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma ok98 : Closed box98.1 box98.2 :=
  closed (t := decode 0xda1176b925ade64a614a9e314992fc811) (by decide +kernel)

private def topData : ℕ := 0x6a1ae75f94f99be098c3fbf2a872fced3b44e9b32ea0097ad7467a3db9c6783201e10c859eca26fac5cf789b48f973689c2c07e77a138567b2b8b3950ae221ef77455f0560544230fb61a6a604b4d3df6a659c8b7c46c0cf668eea40ebfc9e32e3cc79570a9178f9e3c02061183141b9135c19a6ce39051c89fc19929a33ef4236a5b6d98cea54b3cf827ff200107f032976df98ddccfb2ee92cf9ed57306384172538cd6ef0ecb3e957b6212a5fcceb0571baeb584c1e44343b5d77c702f9afa074758d9eea9b35c4980041e22a12fdb9ef00a06954ad826dccdddd7a76fa27c5ce7bdbe0437d6587b922967355169e9847155aa8be47357c8537b2cefb4ca67d1dc59ab5d68fedf74dbadbe3e3b

private def boxes : List (ℕ × ℕ) :=
  [box0,box1,box2,box3,box4,box5,box6,box7,box8,box9,box10,box11,box12,box13,box14,box15,box16,box17,box18,box19,box20,box21,box22,box23,box24,box25,box26,box27,box28,box29,box30,box31,box32,box33,box34,box35,box36,box37,box38,box39,box40,box41,box42,box43,box44,box45,box46,box47,box48,box49,box50,box51,box52,box53,box54,box55,box56,box57,box58,box59,box60,box61,box62,box63,box64,box65,box66,box67,box68,box69,box70,box71,box72,box73,box74,box75,box76,box77,box78,box79,box80,box81,box82,box83,box84,box85,box86,box87,box88,box89,box90,box91,box92,box93,box94,box95,box96,box97,box98]

private lemma boxes_closed : AllClosed boxes :=
  ⟨ok0,ok1,ok2,ok3,ok4,ok5,ok6,ok7,ok8,ok9,ok10,ok11,ok12,ok13,ok14,ok15,ok16,ok17,ok18,ok19,ok20,ok21,ok22,ok23,ok24,ok25,ok26,ok27,ok28,ok29,ok30,ok31,ok32,ok33,ok34,ok35,ok36,ok37,ok38,ok39,ok40,ok41,ok42,ok43,ok44,ok45,ok46,ok47,ok48,ok49,ok50,ok51,ok52,ok53,ok54,ok55,ok56,ok57,ok58,ok59,ok60,ok61,ok62,ok63,ok64,ok65,ok66,ok67,ok68,ok69,ok70,ok71,ok72,ok73,ok74,ok75,ok76,ok77,ok78,ok79,ok80,ok81,ok82,ok83,ok84,ok85,ok86,ok87,ok88,ok89,ok90,ok91,ok92,ok93,ok94,ok95,ok96,ok97,ok98,trivial⟩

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
  by_cases hr : r<23
  · have h := hv.geo r
    simp only [sQ9,Fin.sum_univ_seven]
    interval_cases r
    · rw [show geoP 0 = 511 by decide +kernel,show geoN 0 = 0 by decide +kernel,
        show geoA 0 = 406323200 by decide +kernel,show geoB 0 = 0 by decide +kernel]
      simp only [geom,Holds,ev_cat,SM,ev_times,ev_flatFn,Fin.sum_univ_seven,S,A,B,K,evT,evQN,ev_V] at h
      change v (mi 0)+v (mi 1)+v (mi 2)+v (mi 3)+v (mi 4)+v (mi 5)+v (mi 6)+v 7+v 8 ≤ 1 at h
      norm_num [bit,ndiv,nmod,npow]
      linarith only [h]
    · rw [show geoP 1 = 0 by decide +kernel,show geoN 1 = 511 by decide +kernel,
        show geoA 1 = 0 by decide +kernel,show geoB 1 = 406323200 by decide +kernel]
      simp only [geom,Holds,ev_cat,SM,ev_times,ev_flatFn,Fin.sum_univ_seven,S,A,B,K,evT,evQN,ev_V] at h
      change -1*(v (mi 0)+v (mi 1)+v (mi 2)+v (mi 3)+v (mi 4)+v (mi 5)+v (mi 6)+v 7+v 8) ≤ -1 at h
      norm_num [bit,ndiv,nmod,npow]
      linarith only [h]
    · rw [show geoP 2 = 128 by decide +kernel,show geoN 2 = 256 by decide +kernel,
        show geoA 2 = 0 by decide +kernel,show geoB 2 = 0 by decide +kernel]
      simp only [geom,Holds,ev_cat,SM,ev_times,ev_flatFn,Fin.sum_univ_seven,S,A,B,K,evT,evQN,ev_V] at h
      change v 7+-1*v 8 ≤ 0 at h
      norm_num [bit,ndiv,nmod,npow]
      linarith only [h]
    · rw [show geoP 3 = 256 by decide +kernel,show geoN 3 = 21 by decide +kernel,
        show geoA 3 = 0 by decide +kernel,show geoB 3 = 0 by decide +kernel]
      simp only [geom,Holds,ev_cat,SM,ev_times,ev_flatFn,Fin.sum_univ_seven,S,A,B,K,evT,evQN,ev_V] at h
      change v 8+-1*(v (mi 0)+v (mi 2)+v (mi 4)) ≤ 0 at h
      norm_num [bit,ndiv,nmod,npow]
      linarith only [h]
    · rw [show geoP 4 = 0 by decide +kernel,show geoN 4 = 149 by decide +kernel,
        show geoA 4 = 0 by decide +kernel,show geoB 4 = 203161600 by decide +kernel]
      simp only [geom,Holds,ev_cat,SM,ev_times,ev_flatFn,Fin.sum_univ_seven,S,A,B,K,evT,evQN,ev_V] at h
      change -1*(v 7+(v (mi 0)+v (mi 2)+v (mi 4))) ≤ -1/2 at h
      norm_num [bit,ndiv,nmod,npow]
      linarith only [h]
    · rw [show geoP 5 = 21 by decide +kernel,show geoN 5 = 0 by decide +kernel,
        show geoA 5 = 146276352 by decide +kernel,show geoB 5 = 0 by decide +kernel]
      simp only [geom,Holds,ev_cat,SM,ev_times,ev_flatFn,Fin.sum_univ_seven,S,A,B,K,evT,evQN,ev_V] at h
      change (v (mi 0)+v (mi 2)+v (mi 4)) ≤ 9/25 at h
      norm_num [bit,ndiv,nmod,npow]
      linarith only [h]
    · rw [show geoP 6 = 0 by decide +kernel,show geoN 6 = 384 by decide +kernel,
        show geoA 6 = 0 by decide +kernel,show geoB 6 = 203161600 by decide +kernel]
      simp only [geom,Holds,ev_cat,SM,ev_times,ev_flatFn,Fin.sum_univ_seven,S,A,B,K,evT,evQN,ev_V] at h
      change -1*(v 7+v 8) ≤ -1/2 at h
      norm_num [bit,ndiv,nmod,npow]
      linarith only [h]
    · rw [show geoP 7 = 42 by decide +kernel,show geoN 7 = 21 by decide +kernel,
        show geoA 7 = 0 by decide +kernel,show geoB 7 = 0 by decide +kernel]
      simp only [geom,Holds,ev_cat,SM,ev_times,ev_flatFn,Fin.sum_univ_seven,S,A,B,K,evT,evQN,if_pos (by decide : 7<13),ev_V] at h
      change v (mi 1)+v (mi 3)+v (mi 5)+-1*(v (mi 0)+v (mi 2)+v (mi 4)) ≤ 0 at h
      norm_num [bit,ndiv,nmod,npow]
      linarith only [h]
    · rw [show geoP 8 = 64 by decide +kernel,show geoN 8 = 1 by decide +kernel,
        show geoA 8 = 0 by decide +kernel,show geoB 8 = 0 by decide +kernel]
      simp only [geom,Holds,ev_cat,SM,ev_times,ev_flatFn,Fin.sum_univ_seven,S,A,B,K,evT,evQN,if_pos (by decide : 8<13),ev_V] at h
      change v (mi 2)+v (mi 4)+v (mi 6)+-1*(v (mi 0)+v (mi 2)+v (mi 4)) ≤ 0 at h
      norm_num [bit,ndiv,nmod,npow]
      linarith only [h]
    · rw [show geoP 9 = 40 by decide +kernel,show geoN 9 = 20 by decide +kernel,
        show geoA 9 = 0 by decide +kernel,show geoB 9 = 0 by decide +kernel]
      simp only [geom,Holds,ev_cat,SM,ev_times,ev_flatFn,Fin.sum_univ_seven,S,A,B,K,evT,evQN,if_pos (by decide : 9<13),ev_V] at h
      change v (mi 3)+v (mi 5)+v (mi 0)+-1*(v (mi 0)+v (mi 2)+v (mi 4)) ≤ 0 at h
      norm_num [bit,ndiv,nmod,npow]
      linarith only [h]
    · rw [show geoP 10 = 66 by decide +kernel,show geoN 10 = 5 by decide +kernel,
        show geoA 10 = 0 by decide +kernel,show geoB 10 = 0 by decide +kernel]
      simp only [geom,Holds,ev_cat,SM,ev_times,ev_flatFn,Fin.sum_univ_seven,S,A,B,K,evT,evQN,if_pos (by decide : 10<13),ev_V] at h
      change v (mi 4)+v (mi 6)+v (mi 1)+-1*(v (mi 0)+v (mi 2)+v (mi 4)) ≤ 0 at h
      norm_num [bit,ndiv,nmod,npow]
      linarith only [h]
    · rw [show geoP 11 = 32 by decide +kernel,show geoN 11 = 16 by decide +kernel,
        show geoA 11 = 0 by decide +kernel,show geoB 11 = 0 by decide +kernel]
      simp only [geom,Holds,ev_cat,SM,ev_times,ev_flatFn,Fin.sum_univ_seven,S,A,B,K,evT,evQN,if_pos (by decide : 11<13),ev_V] at h
      change v (mi 5)+v (mi 0)+v (mi 2)+-1*(v (mi 0)+v (mi 2)+v (mi 4)) ≤ 0 at h
      norm_num [bit,ndiv,nmod,npow]
      linarith only [h]
    · rw [show geoP 12 = 74 by decide +kernel,show geoN 12 = 21 by decide +kernel,
        show geoA 12 = 0 by decide +kernel,show geoB 12 = 0 by decide +kernel]
      simp only [geom,Holds,ev_cat,SM,ev_times,ev_flatFn,Fin.sum_univ_seven,S,A,B,K,evT,evQN,if_pos (by decide : 12<13),ev_V] at h
      change v (mi 6)+v (mi 1)+v (mi 3)+-1*(v (mi 0)+v (mi 2)+v (mi 4)) ≤ 0 at h
      norm_num [bit,ndiv,nmod,npow]
      linarith only [h]
    · rw [show geoP 13 = 16 by decide +kernel,show geoN 13 = 1 by decide +kernel,
        show geoA 13 = 0 by decide +kernel,show geoB 13 = 0 by decide +kernel]
      simp only [geom,Holds,ev_cat,SM,ev_times,ev_flatFn,Fin.sum_univ_seven,S,A,B,K,evT,evQN,ev_V] at h
      change v (mi 4)+-1*v (mi 0) ≤ 0 at h
      norm_num [bit,ndiv,nmod,npow]
      linarith only [h]
    · rw [show geoP 14 = 322 by decide +kernel,show geoN 14 = 0 by decide +kernel,
        show geoA 14 = 203161600 by decide +kernel,show geoB 14 = 0 by decide +kernel]
      simp only [geom,Holds,ev_cat,SM,ev_times,ev_flatFn,Fin.sum_univ_seven,S,A,B,K,evT,evQN,ev_V] at h
      change v (mi 1)+v (mi 6)+v 8 ≤ 1/2 at h
      norm_num [bit,ndiv,nmod,npow]
      linarith only [h]
    · rw [show geoP 15 = 266 by decide +kernel,show geoN 15 = 0 by decide +kernel,
        show geoA 15 = 203161600 by decide +kernel,show geoB 15 = 0 by decide +kernel]
      simp only [geom,Holds,ev_cat,SM,ev_times,ev_flatFn,Fin.sum_univ_seven,S,A,B,K,evT,evQN,ev_V] at h
      change v (mi 3)+v (mi 1)+v 8 ≤ 1/2 at h
      norm_num [bit,ndiv,nmod,npow]
      linarith only [h]
    · rw [show geoP 16 = 296 by decide +kernel,show geoN 16 = 0 by decide +kernel,
        show geoA 16 = 203161600 by decide +kernel,show geoB 16 = 0 by decide +kernel]
      simp only [geom,Holds,ev_cat,SM,ev_times,ev_flatFn,Fin.sum_univ_seven,S,A,B,K,evT,evQN,ev_V] at h
      change v (mi 5)+v (mi 3)+v 8 ≤ 1/2 at h
      norm_num [bit,ndiv,nmod,npow]
      linarith only [h]
    · rw [show geoP 17 = 407 by decide +kernel,show geoN 17 = 0 by decide +kernel,
        show geoA 17 = 406323200 by decide +kernel,show geoB 17 = 0 by decide +kernel]
      simp only [geom,Holds,ev_cat,SM,ev_times,ev_flatFn,Fin.sum_univ_seven,S,A,B,K,evT,evQN,ev_V] at h
      change v (mi 1)+(v (mi 0)+v (mi 2)+v (mi 4))+v 7+v 8 ≤ 1 at h
      norm_num [bit,ndiv,nmod,npow]
      linarith only [h]
    · rw [show geoP 18 = 413 by decide +kernel,show geoN 18 = 0 by decide +kernel,
        show geoA 18 = 406323200 by decide +kernel,show geoB 18 = 0 by decide +kernel]
      simp only [geom,Holds,ev_cat,SM,ev_times,ev_flatFn,Fin.sum_univ_seven,S,A,B,K,evT,evQN,ev_V] at h
      change v (mi 3)+(v (mi 0)+v (mi 2)+v (mi 4))+v 7+v 8 ≤ 1 at h
      norm_num [bit,ndiv,nmod,npow]
      linarith only [h]
    · rw [show geoP 19 = 437 by decide +kernel,show geoN 19 = 0 by decide +kernel,
        show geoA 19 = 406323200 by decide +kernel,show geoB 19 = 0 by decide +kernel]
      simp only [geom,Holds,ev_cat,SM,ev_times,ev_flatFn,Fin.sum_univ_seven,S,A,B,K,evT,evQN,ev_V] at h
      change v (mi 5)+(v (mi 0)+v (mi 2)+v (mi 4))+v 7+v 8 ≤ 1 at h
      norm_num [bit,ndiv,nmod,npow]
      linarith only [h]
    · rw [show geoP 20 = 469 by decide +kernel,show geoN 20 = 0 by decide +kernel,
        show geoA 20 = 406323200 by decide +kernel,show geoB 20 = 0 by decide +kernel]
      simp only [geom,Holds,ev_cat,SM,ev_times,ev_flatFn,Fin.sum_univ_seven,S,A,B,K,evT,evQN,ev_V] at h
      change v (mi 6)+(v (mi 0)+v (mi 2)+v (mi 4))+v 7+v 8 ≤ 1 at h
      norm_num [bit,ndiv,nmod,npow]
      linarith only [h]
    · rw [show geoP 21 = 32 by decide +kernel,show geoN 21 = 16 by decide +kernel,
        show geoA 21 = 0 by decide +kernel,show geoB 21 = 0 by decide +kernel]
      simp only [geom,Holds,ev_cat,SM,ev_times,ev_flatFn,Fin.sum_univ_seven,S,A,B,K,evT,evQN,ev_V] at h
      change v (mi 5)+-1*v (mi 4) ≤ 0 at h
      norm_num [bit,ndiv,nmod,npow]
      linarith only [h]
    · rw [show geoP 22 = 64 by decide +kernel,show geoN 22 = 1 by decide +kernel,
        show geoA 22 = 0 by decide +kernel,show geoB 22 = 0 by decide +kernel]
      simp only [geom,Holds,ev_cat,SM,ev_times,ev_flatFn,Fin.sum_univ_seven,S,A,B,K,evT,evQN,ev_V] at h
      change v (mi 6)+-1*v (mi 0) ≤ 0 at h
      norm_num [bit,ndiv,nmod,npow]
      linarith only [h]
  · have : geoE r = 0 := by
      have h1 : geoTable<1099511627776^23 := by decide +kernel
      have h2 : 1099511627776^23 ≤ 1099511627776^r := Nat.pow_le_pow_right (by decide) (by omega)
      rw [geoE,nmod,ndiv,npow,Nat.div_eq_of_lt (h1.trans_le h2)]
    simp only [geoP,geoN,geoA,geoB,this]
    exact le_rfl

private lemma facts (hv : Model v) : Facts (scaled v) := by
  have dd : (0:ℚ) ≤ 406323200^2 := by norm_num
  have ddd : (0:ℚ) ≤ 406323200^3 := by norm_num
  refine ⟨?_,geo_scaled hv,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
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
    change scaled v (16+(2*(⟨j,hj⟩ : Fin 7).val+r)) ≤ scaled v (⟨j,hj⟩ : Fin 7).val*max 0
      (203161600-(scaled v (((⟨j,hj⟩ : Fin 7).val+1)%7)+(scaled v (((⟨j,hj⟩ : Fin 7).val+6)%7)+scaled v (8-r))))
    generalize (⟨j,hj⟩ : Fin 7) = j'
    rw [(index _).1,(index _).2.1]
    have e (x y z : ℚ) : max 0 (203161600-(406323200*x+(406323200*y+406323200*z))) =
        406323200*max 0 (1/2-(x+y+z)) := by
      rw [mul_max_of_nonneg _ _ (by norm_num),mul_zero]
      congr 1
      ring
    interval_cases r
    · have h := mul_le_mul_of_nonneg_left (hv.capL j') dd
      simp only [ev_times,ev_cat,evQN,S,B,L,ev_V] at h
      rw [sl',sm,sm,sm,show 8-0 = 8 from rfl,s8,e (v (mi (j'+1))) (v (mi (j'-1))) (v 8)]
      generalize max 0 _ = q at h ⊢
      linarith only [h]
    · have h := mul_le_mul_of_nonneg_left (hv.capR j') dd
      simp only [ev_times,ev_cat,evQN,S,A,R,ev_V] at h
      rw [sr',sm,sm,sm,show 8-1 = 7 from rfl,s7,e (v (mi (j'+1))) (v (mi (j'-1))) (v 7)]
      generalize max 0 _ = q at h ⊢
      linarith only [h]
  · have h := mul_le_mul_of_nonneg_left hv.totalHi dd
    simp only [TOT,ev_cat,EC,EL,ER,ev_flatFn,C,L,R,Z,ev_V] at h
    rw [Q7_eq,Q7_eq,Q7_eq]
    simp only [sc,sl,sr,s30,← Finset.mul_sum]
    linarith only [h]
  · have h := mul_le_mul_of_nonneg_left hv.cycleLo dd
    simp only [EC,A,B,ev_cat,ev_flatFn,C,ev_V] at h
    rw [Q7_eq,s7,s8]
    simp only [sc,← Finset.mul_sum]
    linarith only [h]
  · have h := mul_le_mul_of_nonneg_left hv.zLo dd
    simp only [A,B,Z,ev_cat,ev_V] at h
    rw [s7,s8,s30]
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
private lemma top_closed : Closed 0x60e000005d0000000000000000000000000000000000000043d000000000000009b0000 0x64c0000060e0000060e0000060e000003070000060e000004d80000060e000003070000 :=
  check_sound boxes_closed (decode topData) (by decide +kernel)

private lemma closeModel {v : Point} (hv : Model v) (hb : InMass initial v) : False := by
  have hd : (denom:ℚ) = 406323200 := by norm_num [denom]
  have pos : (0:ℚ)<406323200 := by norm_num
  have hs (i : MId) : scaled v i.val = 406323200*v (Fin.castLE (by decide : 9≤31) i) := by
    simp only [scaled,show i.val<31 by omega,i.isLt,dif_pos,if_pos]
    rfl
  have ends : ∀ i : MId,G 0x60e000005d0000000000000000000000000000000000000043d000000000000009b0000 i.val = initial.l i ∧ G 0x64c0000060e0000060e0000060e000003070000060e000004d80000060e000003070000 i.val = initial.u i := by decide +kernel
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

set_option maxHeartbeats 4000000 in
private lemma bridge (closeModel : ∀ {v : Point}, Model v → InMass initial v → False) : OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H2 := by
  intro a b z s L R
  dsimp only
  intro aLo ab aHi b27 abLo hsum bHi ord s0 s2 sp cover bk kHi top rLo rHi zn za zb totalLo totalHi nn caps hcap hd hp hlin haZ hbZ tA tB cut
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
  have ePL (j : Fin 7) : ev (ST Erdos128H2Certificate.L j) v = L j+L (j+2)+L (j+4) := by
    simp only [ST,ev_cat,el]
  have ePR (j : Fin 7) : ev (ST Erdos128H2Certificate.R j) v = R j+R (j+2)+R (j+4) := by
    simp only [ST,ev_cat,er]
  have eqN (j : Fin 7) : ev (QN j) v = s (j+1)+s (j-1) := by simp only [QN,ev_cat,es]
  have bLo : 1/4 ≤ b := by linarith only [ab,abLo]
  have aLow : 6/25 ≤ a := by linarith only [abLo,bHi]
  change 1/2 ≤ a+(s 0+s 2+s 4) at cover
  have K0 : 1/4 ≤ s 0+s 2+s 4 := by linarith only [cover,aHi]
  have sumS : (∑ j,s j) = s 0+s 1+s 2+s 3+s 4+s 5+s 6 := by
    rw [Fin.sum_univ_seven]
  have mass : a+b+(s 0+s 1+s 2+s 3+s 4+s 5+s 6)=1 := by
    rwa [sumS] at hsum
  let K (j : Fin 7) := s j+s (j+2)+s (j+4)
  let X := ∑ j,L j
  let Y := ∑ j,R j
  let E := ∑ j,s j*s (j+1)
  change z+X ≤ a*b at za
  change z+Y ≤ a*b at zb
  change K 0 < 9/25 at kHi
  let t : ℚ := a+b-1/2
  have hb : 0 < b := by linarith only [aLo,ab]
  have haTight : 6/25 < a := by linarith only [abLo,bHi]
  have hbTight : 1/4 < b := by linarith only [abLo,ab]
  have hs5 : s 5 ≤ s 4 := by
    have h : s 5+s 0+s 2 ≤ s 0+s 2+s 4 := top 5
    linarith only [h]
  have hs6 : s 6 ≤ s 0 := by
    have h : s 2+s 4+s 6 ≤ s 0+s 2+s 4 := top 2
    linarith only [h]
  have ht : 0 ≤ t := by dsimp [t]; linarith only [abLo]
  have htB : t ≤ b := by dsimp [t]; linarith only [aHi]
  have hk : 0 ≤ (1/2:ℚ)-K 0 := by
    linarith only [kHi]
  have triple : (a+b)/50 < (1/2-K 0)*(1/9-z-E) := by
    have ca : (1/50)*a < (1/2-K 0)*(L 0+L (0+2)+L (0+4)) := tA 0 cover
    have cb : (1/50)*b < (1/2-K 0)*(R 0+R (0+2)+R (0+4)) :=
      tB 0 (by change 1/2 ≤ b+(s 0+s 2+s 4); linarith only [cover,ab])
    have hL : L 0+L (0+2)+L (0+4) ≤ X := by
      dsimp [X]
      rw [Fin.sum_univ_seven]
      linarith only [(nn 1).1,(nn 3).1,(nn 5).1,(nn 6).1]
    have hR : R 0+R (0+2)+R (0+4) ≤ Y := by
      dsimp [Y]
      rw [Fin.sum_univ_seven]
      linarith only [(nn 1).2,(nn 3).2,(nn 5).2,(nn 6).2]
    have htotal : X+Y ≤ 1/9-z-E := by
      change z+X+Y+E ≤ 1/9 at totalHi
      linarith only [totalHi]
    have h := mul_le_mul_of_nonneg_left ((add_le_add hL hR).trans htotal) hk
    rw [mul_add] at h
    linarith only [ca,cb,h]
  have cycle : b/50 < b*E+(a*b-z)*t := by
    have hfrac : 0 ≤ t/b := div_nonneg ht hb.le
    have hc := cut 0 (t/b) (fun _ => 1) ⟨le_rfl,by norm_num⟩
      ⟨hfrac,(div_le_one₀ hb).mpr htB⟩ (fun _ => ⟨by norm_num,le_rfl⟩)
    have heq : b*(t/b)+∑ i,s i = 1/2 := by
      rw [show b*(t/b)=t by field_simp [hb.ne']]
      dsimp [t]
      linarith only [hsum]
    have he : 1/50 < Y*(t/b)+E := by
      simpa only [mul_zero,zero_mul,zero_add,mul_one,heq,sub_self,max_self,add_zero] using hc
    have hh := mul_lt_mul_of_pos_left he hb
    rw [mul_add, show b*(Y*(t/b))=Y*t by field_simp [hb.ne']] at hh
    change z+Y ≤ a*b at zb
    have hcap' := mul_le_mul_of_nonneg_right (show Y ≤ a*b-z by linarith only [zb]) ht
    linarith only [hh,hcap']
  have room (j : Fin 7) : t+s j ≤ b := by
    have cv : 1/2 ≤ a+(s 0+s 2+s 4) := cover
    rw [Fin.sum_univ_seven] at hsum
    dsimp [t]
    fin_cases j
    · exact (by linarith only [aHi,s0] : a+b-1/2+s 0 ≤ b)
    · exact (by linarith only [aHi,hbTight,cv,hsum,(sp 3).le,(sp 5).le,(sp 6).le] :
        a+b-1/2+s 1 ≤ b)
    · exact (by linarith only [aHi,s2.2] : a+b-1/2+s 2 ≤ b)
    · exact (by linarith only [aHi,hbTight,cv,hsum,(sp 1).le,(sp 5).le,(sp 6).le] :
        a+b-1/2+s 3 ≤ b)
    · exact (by linarith only [aHi,ord,s0] : a+b-1/2+s 4 ≤ b)
    · exact (by linarith only [aHi,hbTight,cv,hsum,(sp 1).le,(sp 3).le,(sp 6).le] :
        a+b-1/2+s 5 ≤ b)
    · exact (by linarith only [aHi,hbTight,cv,hsum,(sp 1).le,(sp 3).le,(sp 5).le] :
        a+b-1/2+s 6 ≤ b)
  have removed (j : Fin 7) :
      b/50 < b*(E-s j*(s (j-1)+s (j+1)))+(a*b-z)*(t+s j) := by
    classical
    let w : Fin 7 → ℚ := fun i => if i = j then 0 else 1
    let u := t+s j
    have hu : 0 ≤ u := add_nonneg ht (sp j).le
    have hf : 0 ≤ u/b := div_nonneg hu hb.le
    have hw (i : Fin 7) : 0 ≤ w i ∧ w i ≤ 1 := by
      dsimp [w]
      split <;> norm_num
    have mass : (∑ i,s i*w i) = (∑ i,s i)-s j := by
      fin_cases j <;> simp [w,Fin.sum_univ_seven] <;> ring
    have link : (∑ i,R i*w i) = Y-R j := by
      fin_cases j <;> simp [w,Y,Fin.sum_univ_seven] <;> ring
    have edges : (∑ i,s i*s (i+1)*w i*w (i+1)) = E-s j*(s (j-1)+s (j+1)) := by
      fin_cases j <;> simp [E,w,Fin.sum_univ_seven,show (-1 : Fin 7) = 6 by decide] <;> ring
    have hfill : b*(u/b)+(∑ i,s i*w i) = 1/2 := by
      rw [mass,show b*(u/b)=u by field_simp [hb.ne']]
      dsimp [u,t]
      linarith only [hsum]
    have hc := cut 0 (u/b) w ⟨le_rfl,by norm_num⟩ ⟨hf,(div_le_one₀ hb).mpr (room j)⟩ hw
    have he : 1/50 < (Y-R j)*(u/b)+(E-s j*(s (j-1)+s (j+1))) := by
      simpa only [mul_zero,zero_mul,zero_add,link,edges,hfill,sub_self,max_self,add_zero] using hc
    have hh := mul_lt_mul_of_pos_left he hb
    rw [mul_add, show b*((Y-R j)*(u/b))=(Y-R j)*u by field_simp [hb.ne']] at hh
    change z+Y ≤ a*b at zb
    have hcap' := mul_le_mul_of_nonneg_right
      (show Y-R j ≤ a*b-z by linarith only [zb,(nn j).2]) hu
    linarith only [hh,hcap']
  have hgeo (i : Nat) : Holds (geom i) v := by
    by_cases hi : i ≤ 22
    · interval_cases i
      · simp only [geom,Holds,ev_cat,ev_times,em,ea,eb,ek,es,eqN,et,if_pos (by decide : 7<13)]; norm_num
      · simp only [geom,Holds,ev_cat,ev_times,em,ea,eb,ek,es,eqN,et,if_pos (by decide : 7<13)]; norm_num
      · simp only [geom,Holds,ev_cat,ev_times,em,ea,eb,ek,es,eqN,et,if_pos (by decide : 7<13)]; linarith only [ab]
      · simp only [geom,Holds,ev_cat,ev_times,em,ea,eb,ek,es,eqN,et,if_pos (by decide : 7<13)]; linarith only [bk]
      · simp only [geom,Holds,ev_cat,ev_times,em,ea,eb,ek,es,eqN,et,if_pos (by decide : 7<13)]; change -1*(a+(s 0+s 2+s 4)) ≤ -1/2; linarith only [cover]
      · simp only [geom,Holds,ev_cat,ev_times,em,ea,eb,ek,es,eqN,et,if_pos (by decide : 7<13)]; exact kHi.le
      · simp only [geom,Holds,ev_cat,ev_times,em,ea,eb,ek,es,eqN,et,if_pos (by decide : 7<13)]; linarith only [abLo]
      · have ht := top (Fin.ofNat 7 (7-6)); simp only [geom,Holds,ev_cat,ev_times,em,ea,eb,ek,es,eqN,et,if_pos (by decide : 7<13)]; linarith only [ht]
      · have ht := top (Fin.ofNat 7 (8-6)); simp only [geom,Holds,ev_cat,ev_times,em,ea,eb,ek,es,eqN,et,if_pos (by decide : 8<13)]; linarith only [ht]
      · have ht := top (Fin.ofNat 7 (9-6)); simp only [geom,Holds,ev_cat,ev_times,em,ea,eb,ek,es,eqN,et,if_pos (by decide : 9<13)]; linarith only [ht]
      · have ht := top (Fin.ofNat 7 (10-6)); simp only [geom,Holds,ev_cat,ev_times,em,ea,eb,ek,es,eqN,et,if_pos (by decide : 10<13)]; linarith only [ht]
      · have ht := top (Fin.ofNat 7 (11-6)); simp only [geom,Holds,ev_cat,ev_times,em,ea,eb,ek,es,eqN,et,if_pos (by decide : 11<13)]; linarith only [ht]
      · have ht := top (Fin.ofNat 7 (12-6)); simp only [geom,Holds,ev_cat,ev_times,em,ea,eb,ek,es,eqN,et,if_pos (by decide : 12<13)]; linarith only [ht]
      · simp only [geom,Holds,ev_cat,ev_times,em,ea,eb,ek,es,eqN,et,if_pos (by decide : 7<13)]; linarith only [ord]
      · simp only [geom,Holds,ev_cat,ev_times,em,ea,eb,ek,es,eqN,et,if_pos (by decide : 7<13)]; change s 1+s 6+b ≤ 1/2; linarith only [mass,cover,(sp 3).le,(sp 5).le]
      · simp only [geom,Holds,ev_cat,ev_times,em,ea,eb,ek,es,eqN,et,if_pos (by decide : 7<13)]; change s 3+s 1+b ≤ 1/2; linarith only [mass,cover,(sp 5).le,(sp 6).le]
      · simp only [geom,Holds,ev_cat,ev_times,em,ea,eb,ek,es,eqN,et,if_pos (by decide : 7<13)]; change s 5+s 3+b ≤ 1/2; linarith only [mass,cover,(sp 1).le,(sp 6).le]
      · simp only [geom,Holds,ev_cat,ev_times,em,ea,eb,ek,es,eqN,et,if_pos (by decide : 7<13)]; change s 1+(s 0+s 2+s 4)+a+b ≤ 1; linarith only [mass,(sp 3).le,(sp 5).le,(sp 6).le]
      · simp only [geom,Holds,ev_cat,ev_times,em,ea,eb,ek,es,eqN,et,if_pos (by decide : 7<13)]; change s 3+(s 0+s 2+s 4)+a+b ≤ 1; linarith only [mass,(sp 1).le,(sp 5).le,(sp 6).le]
      · simp only [geom,Holds,ev_cat,ev_times,em,ea,eb,ek,es,eqN,et,if_pos (by decide : 7<13)]; change s 5+(s 0+s 2+s 4)+a+b ≤ 1; linarith only [mass,(sp 1).le,(sp 3).le,(sp 6).le]
      · simp only [geom,Holds,ev_cat,ev_times,em,ea,eb,ek,es,eqN,et,if_pos (by decide : 7<13)]; change s 6+(s 0+s 2+s 4)+a+b ≤ 1; linarith only [mass,(sp 1).le,(sp 3).le,(sp 5).le]
      · simp only [geom,Holds,ev_cat,ev_times,es]; linarith only [hs5]
      · simp only [geom,Holds,ev_cat,ev_times,es]; linarith only [hs6]
    · obtain ⟨j,rfl⟩ : ∃ j : ℕ, i=j+23 := ⟨i-23,by omega⟩
      simp [geom,Holds,show ¬ j+23<13 by omega]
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
    · change 0 ≤ z; linarith only [zn,abLo]
  have hv : Model v := by
    refine ⟨hgeo,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,hall,?_,?_,?_,?_⟩
    · intro j; simp only [vc,vs]
    · intro j
      simp only [el,es,ev_cat,eqN,eb]
      rw [show (1/2:ℚ)-(s (j+1)+s (j-1)+b)=1/2-b-(s (j-1)+s (j+1)) by ring]
      exact (hcap j).1
    · intro j
      simp only [er,es,ev_cat,eqN,ea]
      rw [show (1/2:ℚ)-(s (j+1)+s (j-1)+a)=1/2-a-(s (j-1)+s (j+1)) by ring]
      exact (hcap j).2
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
    · simp only [eC,ev_cat,ea,eb]; linarith only [rLo]
    · simpa only [eC] using rHi.le
    · simpa only [eT] using totalLo.le
    · simpa only [eT] using totalHi
    · simp only [ea,eb,ez]; nlinarith only [haZ]
    · simp only [ea,eb,ez]; nlinarith only [hbZ]
    · simp only [ev_cat,ea,eb,ez]; linarith only [zn]
    · simp only [ev_cat,ea,eb,ek,ez,eC]; nlinarith only [triple]
    · intro j
      cases j with
      | none =>
        simp only [omitMass,omitEdges,Option.elim,ev_nil,ev_cat,ev_times,ea,eb,ez,eC,mul_zero,add_zero]
        exact cycle.le
      | some j =>
        simp only [omitMass,omitEdges,Option.elim,ev_cat,ev_times,ea,eb,ez,eC,es,ec,sub_add_cancel]
        change b/50 ≤ b*((∑ i,s i*s (i+1)) + -1*(s j*s (j+1)+s (j-1)*s j))+
          (a*b-z)*(a+b+s j-1/2)
        calc
          b/50 ≤ b*(E-s j*(s (j-1)+s (j+1)))+(a*b-z)*(t+s j) := (removed j).le
          _ = _ := by dsimp only [E,t]; ring
    · intro j hj root
      cases root
      · simp only [Bool.false_eq_true,if_false,ev_cat,ev_times,el,ec,es,eb,sub_add_cancel]
        nlinarith only [(hlin j hj).1]
      · simp only [if_true,ev_cat,ev_times,er,ec,es,ea,sub_add_cancel]
        nlinarith only [(hlin j hj).2]
    · intro j h
      simp only [ev_cat,ea,et] at h
      simp only [ea,et,ePL]
      rcases h with rfl | h
      · exact (tA 0 cover).le
      · exact (tA j h).le
    · intro j h
      simp only [ev_cat,eb,et] at h
      simp only [eb,et,ePR]
      rcases h with rfl | h
      · exact (tB 0 (by change 1/2 ≤ b+(s 0+s 2+s 4); linarith only [ab,cover])).le
      · exact (tB j h).le
    · rw [vz,va,vb]
      have h := Finset.sum_nonneg (s:=Finset.univ) (fun j _ => (nn j).1)
      linarith only [za,h]
    · intro j; simpa only [vl,va,vs] using (caps j).1
    · intro j; simpa only [vr,vb,vs] using (caps j).2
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
      linarith only [cut u z' w ⟨hu0,hu1⟩ ⟨hz0,hz1⟩ hw]
  apply closeModel hv
  intro i
  fin_cases i
  · change ((10158080:ℕ):ℚ)/denom ≤ s 0 ∧ s 0 ≤ ((50790400:ℕ):ℚ)/denom
    norm_num [denom]
    exact ⟨by linarith only [ord,s2.2,K0],s0⟩
  · change ((0:ℕ):ℚ)/denom ≤ s 1 ∧ s 1 ≤ ((101580800:ℕ):ℚ)/denom
    norm_num [denom]
    exact ⟨(sp 1).le,by linarith only [mass,abLo,K0,(sp 3).le,(sp 5).le,(sp 6).le]⟩
  · change ((71106560:ℕ):ℚ)/denom ≤ s 2 ∧ s 2 ≤ ((81264640:ℕ):ℚ)/denom
    norm_num [denom]
    exact ⟨s2.1.le,s2.2⟩
  · change ((0:ℕ):ℚ)/denom ≤ s 3 ∧ s 3 ≤ ((101580800:ℕ):ℚ)/denom
    norm_num [denom]
    exact ⟨(sp 3).le,by linarith only [mass,abLo,K0,(sp 1).le,(sp 5).le,(sp 6).le]⟩
  · change ((0:ℕ):ℚ)/denom ≤ s 4 ∧ s 4 ≤ ((50790400:ℕ):ℚ)/denom
    norm_num [denom]
    exact ⟨(sp 4).le,ord.trans s0⟩
  · change ((0:ℕ):ℚ)/denom ≤ s 5 ∧ s 5 ≤ ((101580800:ℕ):ℚ)/denom
    norm_num [denom]
    exact ⟨(sp 5).le,by linarith only [mass,abLo,K0,(sp 1).le,(sp 3).le,(sp 6).le]⟩
  · change ((0:ℕ):ℚ)/denom ≤ s 6 ∧ s 6 ≤ ((101580800:ℕ):ℚ)/denom
    norm_num [denom]
    exact ⟨(sp 6).le,by linarith only [mass,abLo,K0,(sp 1).le,(sp 3).le,(sp 5).le]⟩
  · change ((97517568:ℕ):ℚ)/denom ≤ a ∧ a ≤ ((101580800:ℕ):ℚ)/denom
    norm_num [denom]
    exact ⟨aLow,aHi⟩
  · change ((101580800:ℕ):ℚ)/denom ≤ b ∧ b ≤ ((105644032:ℕ):ℚ)/denom
    norm_num [denom]
    exact ⟨bLo,bHi⟩

end Erdos128H2Certificate

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H2 :=
  Erdos128H2Certificate.bridge Erdos128H2Certificate.closeModel
