import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1

/-!
The masses lie in a box. A decision tree cuts the box into small boxes. For each small box, a
nonnegative combination of the model inequalities contradicts the bounds of the box. The kernel
checks all combinations with natural-number arithmetic.
-/

open scoped BigOperators

namespace Erdos128S2LowerCertificate

private abbrev Id := Fin 31

private abbrev Point := Id → ℚ

private abbrev Lin := List (Id × ℚ)

private def ev (f : Lin) (x : Point) : ℚ := (f.map fun (i,c) => c*x i).sum

private def times (r : ℚ) (f : Lin) : Lin :=
  if r=0 then [] else f.map fun (i,c) => (i,r*c)

private def V (i : Id) : Lin := [(i,1)]

@[simp] private lemma ev_nil (x : Point) : ev [] x = 0 := rfl

@[simp] private lemma ev_cat (f g : Lin) (x : Point) : ev (f++g) x = ev f x+ev g x := by simp [ev]

@[simp] private lemma ev_times (r : ℚ) (f : Lin) (x : Point) : ev (times r f) x = r*ev f x := by
  by_cases hz : r = 0
  · simp [times,hz]
  · induction f with
    | nil => simp [times,hz]
    | cons hd tl ih =>
      rcases hd with ⟨i,c⟩
      simp only [times, if_neg hz, List.map_cons, ev, List.sum_cons] at ih ⊢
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
structure Model (v : Point) : Prop where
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

structure Box where
  l : Ends
  u : Ends

private def InMass (b : Box) (v : Point) : Prop :=
  ∀ i : MId, (b.l i : ℚ)/denom ≤ v (Fin.castLE (by decide : 9≤31) i) ∧
    v (Fin.castLE (by decide : 9≤31) i) ≤ (b.u i : ℚ)/denom

private def initial : Box := ⟨![denom/20,0,13*denom/100,0,0,0,0,24*denom/100,denom/4],
  ![denom/8,denom/4,27*denom/200,denom/4,denom/8,denom/4,denom/4,denom/4,13*denom/50]⟩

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

private def nodeCode : Code := .f 1782 (.f 814 (.f 388 (.f 189 (.f 90 (.f 44 (.f 22 (.s 537 22 0) (.f 33 (.s 20 11 22) (.f 38 (.f 35 (.f 34 (.s 778 1 33) (.s 812 1 34)) (.s 15 3 35)) (.s 657 6 38)))) (.s 23 46 44)) (.s 7 99 90)) (.f 288 (.s 637 99 189) (.f 335 (.f 311 (.s 531 23 288) (.s 541 24 311)) (.f 360 (.s 533 25 335) (.f 374 (.s 526 14 360) (.f 381 (.s 16 7 374) (.s 39 7 381))))))) (.f 591 (.s 5 203 388) (.f 699 (.s 29 108 591) (.s 30 115 699)))) (.f 1291 (.f 1050 (.f 932 (.s 32 118 814) (.f 989 (.f 960 (.f 946 (.f 939 (.s 524 7 932) (.s 535 7 939)) (.f 953 (.s 545 7 946) (.s 547 7 953))) (.f 974 (.f 967 (.s 747 7 960) (.f 970 (.s 683 3 967) (.f 972 (.s 14 2 970) (.s 520 2 972)))) (.s 539 15 974))) (.s 670 61 989))) (.f 1169 (.s 756 119 1050) (.s 36 122 1169))) (.f 1535 (.s 3 244 1291) (.s 6 247 1535)))) (.f 2848 (.f 2293 (.f 2034 (.f 1908 (.s 33 126 1782) (.f 1971 (.s 543 63 1908) (.f 2002 (.s 612 31 1971) (.s 38 32 2002)))) (.f 2162 (.f 2098 (.s 26 64 2034) (.f 2130 (.s 512 32 2098) (.s 902 32 2130))) (.f 2227 (.f 2194 (.f 2178 (.s 719 16 2162) (.f 2186 (.s 18 8 2178) (.s 567 8 2186))) (.s 22 33 2194)) (.s 8 66 2227)))) (.f 2562 (.f 2426 (.s 31 133 2293) (.f 2493 (.s 25 67 2426) (.s 37 69 2493))) (.s 0 286 2562))) (.f 3455 (.f 3148 (.f 2995 (.s 34 147 2848) (.s 35 153 2995)) (.s 4 307 3148)) (.f 3767 (.f 3609 (.f 3530 (.f 3492 (.f 3472 (.f 3463 (.f 3459 (.f 3457 (.s 522 2 3455) (.s 790 2 3457)) (.f 3461 (.f 3460 (.s 516 1 3459) (.s 693 1 3460)) (.f 3462 (.s 696 1 3461) (.s 706 1 3462)))) (.s 19 9 3463)) (.s 575 20 3472)) (.s 604 38 3492)) (.s 27 79 3530)) (.s 722 158 3609)) (.f 3930 (.s 1 163 3767) (.f 4013 (.s 28 83 3930) (.f 4054 (.f 4033 (.f 4022 (.s 686 9 4013) (.s 17 11 4022)) (.s 21 21 4033)) (.s 24 42 4054)))))))

private def tagCode : Code := .f 1666 (.f 762 (.f 371 (.f 181 (.s 32 181 0) (.s 10 190 181)) (.f 561 (.f 464 (.s 48 93 371) (.s 16 97 464)) (.f 659 (.f 609 (.f 585 (.s 176 24 561) (.f 597 (.s 163 12 585) (.f 603 (.s 256 6 597) (.f 606 (.s 9 3 603) (.s 33 3 606))))) (.s 451 50 609)) (.s 98 103 659)))) (.f 1192 (.f 973 (.f 867 (.f 813 (.s 100 51 762) (.s 226 54 813)) (.s 162 106 867)) (.f 1082 (.s 290 109 973) (.s 418 110 1082))) (.f 1417 (.f 1304 (.f 1247 (.f 1219 (.f 1205 (.f 1198 (.f 1195 (.s 193 3 1192) (.s 771 3 1195)) (.s 160 7 1198)) (.f 1212 (.s 228 7 1205) (.s 16896 7 1212))) (.s 227 28 1219)) (.s 34 57 1247)) (.s 13 113 1304)) (.f 1538 (.f 1475 (.s 354 58 1417) (.s 16384 63 1475)) (.f 1602 (.s 258 64 1538) (.f 1633 (.f 1617 (.f 1609 (.f 1605 (.s 803 3 1602) (.s 321 4 1605)) (.s 353 8 1609)) (.f 1625 (.s 18944 8 1617) (.f 1629 (.s 835 4 1625) (.s 867 4 1629)))) (.s 336 33 1633))))))) (.f 2768 (.f 2188 (.s 20480 522 1666) (.f 2476 (.f 2328 (.f 2258 (.s 66 70 2188) (.f 2292 (.f 2274 (.f 2266 (.f 2262 (.f 2260 (.s 643 2 2258) (.s 19456 2 2260)) (.f 2264 (.f 2263 (.s 0 1 2262) (.s 1 1 2263)) (.f 2265 (.s 65 1 2264) (.s 96 1 2265)))) (.f 2270 (.f 2268 (.f 2267 (.s 128 1 2266) (.s 208 1 2267)) (.f 2269 (.s 225 1 2268) (.s 240 1 2269))) (.f 2272 (.f 2271 (.s 257 1 2270) (.s 260 1 2271)) (.f 2273 (.s 288 1 2272) (.s 289 1 2273))))) (.f 2282 (.f 2278 (.f 2276 (.f 2275 (.s 384 1 2274) (.s 385 1 2275)) (.f 2277 (.s 388 1 2276) (.s 417 1 2277))) (.f 2280 (.f 2279 (.s 675 1 2278) (.s 707 1 2279)) (.f 2281 (.s 739 1 2280) (.s 1024 1 2281)))) (.f 2286 (.f 2284 (.f 2283 (.s 1536 1 2282) (.s 4608 1 2283)) (.f 2285 (.s 5120 1 2284) (.s 17920 1 2285))) (.s 192 6 2286)))) (.s 419 36 2292))) (.f 2402 (.s 322 74 2328) (.f 2439 (.s 195 37 2402) (.s 368 37 2439)))) (.s 17408 292 2476))) (.f 3420 (.f 3082 (.f 2924 (.f 2845 (.f 2806 (.s 387 38 2768) (.s 18432 39 2806)) (.s 2 79 2845)) (.f 3003 (.s 130 79 2924) (.f 3042 (.f 3022 (.s 352 19 3003) (.s 144 20 3022)) (.s 483 40 3042)))) (.f 3245 (.f 3163 (.s 68 81 3082) (.s 194 82 3163)) (.f 3330 (.s 386 85 3245) (.f 3373 (.f 3350 (.s 196 20 3330) (.f 3361 (.s 416 11 3350) (.s 131 12 3361))) (.s 20992 47 3373))))) (.s 19968 676 3420)))

private def maskCode : Code := .f 1720 (.f 815 (.f 394 (.f 197 (.s 171 197 0) (.s 218 197 197)) (.f 597 (.f 493 (.f 443 (.f 418 (.f 406 (.s 148 12 394) (.f 412 (.s 45 6 406) (.s 87 6 412))) (.s 85 25 418)) (.s 165 50 443)) (.f 545 (.s 336 52 493) (.f 570 (.f 557 (.f 551 (.f 548 (.s 29 3 545) (.s 119 3 548)) (.f 554 (.s 127 3 551) (.s 136 3 554))) (.s 250 13 557)) (.f 583 (.f 576 (.f 573 (.s 162 3 570) (.s 173 3 573)) (.s 61 7 576)) (.f 590 (.s 138 7 583) (.s 288 7 590)))))) (.s 299 218 597))) (.f 1251 (.s 21 436 815) (.f 1480 (.s 234 229 1251) (.f 1596 (.f 1538 (.s 161 58 1480) (.f 1566 (.s 63 28 1538) (.f 1581 (.s 200 15 1566) (.s 264 15 1581)))) (.f 1658 (.s 212 62 1596) (.f 1688 (.f 1673 (.s 322 15 1658) (.f 1680 (.f 1676 (.s 187 3 1673) (.s 117 4 1676)) (.s 168 8 1680))) (.f 1704 (.f 1696 (.f 1692 (.s 292 4 1688) (.s 320 4 1692)) (.f 1700 (.f 1698 (.s 93 2 1696) (.s 181 2 1698)) (.f 1702 (.s 246 2 1700) (.s 277 2 1702)))) (.f 1712 (.f 1708 (.f 1706 (.s 301 2 1704) (.s 305 2 1706)) (.f 1710 (.s 309 2 1708) (.s 324 2 1710))) (.f 1716 (.f 1714 (.s 374 2 1712) (.f 1715 (.s 31 1 1714) (.s 43 1 1715))) (.f 1718 (.f 1717 (.s 92 1 1716) (.s 94 1 1717)) (.f 1719 (.s 101 1 1718) (.s 105 1 1719)))))))))))) (.f 2741 (.f 2213 (.f 1964 (.s 330 244 1720) (.s 298 249 1964)) (.f 2468 (.f 2340 (.s 338 127 2213) (.f 2403 (.s 340 63 2340) (.f 2435 (.f 2419 (.f 2411 (.f 2407 (.f 2405 (.f 2404 (.s 118 1 2403) (.s 125 1 2404)) (.f 2406 (.s 130 1 2405) (.s 137 1 2406))) (.f 2409 (.f 2408 (.s 139 1 2407) (.s 141 1 2408)) (.f 2410 (.s 146 1 2409) (.s 147 1 2410)))) (.f 2415 (.f 2413 (.f 2412 (.s 150 1 2411) (.s 153 1 2412)) (.f 2414 (.s 160 1 2413) (.s 163 1 2414))) (.f 2417 (.f 2416 (.s 164 1 2415) (.s 177 1 2416)) (.f 2418 (.s 183 1 2417) (.s 185 1 2418))))) (.f 2427 (.f 2423 (.f 2421 (.f 2420 (.s 186 1 2419) (.s 189 1 2420)) (.f 2422 (.s 196 1 2421) (.s 197 1 2422))) (.f 2425 (.f 2424 (.s 213 1 2423) (.s 216 1 2424)) (.f 2426 (.s 221 1 2425) (.s 226 1 2426)))) (.f 2431 (.f 2429 (.f 2428 (.s 232 1 2427) (.s 233 1 2428)) (.f 2430 (.s 235 1 2429) (.s 242 1 2430))) (.f 2433 (.f 2432 (.s 245 1 2431) (.s 247 1 2432)) (.f 2434 (.s 253 1 2433) (.s 256 1 2434)))))) (.s 342 33 2435)))) (.f 2603 (.s 53 135 2468) (.f 2670 (.f 2636 (.f 2619 (.f 2611 (.f 2607 (.f 2605 (.f 2604 (.s 257 1 2603) (.s 260 1 2604)) (.f 2606 (.s 265 1 2605) (.s 269 1 2606))) (.f 2609 (.f 2608 (.s 274 1 2607) (.s 278 1 2608)) (.f 2610 (.s 291 1 2609) (.s 306 1 2610)))) (.f 2615 (.f 2613 (.f 2612 (.s 308 1 2611) (.s 311 1 2612)) (.f 2614 (.s 313 1 2613) (.s 314 1 2614))) (.f 2617 (.f 2616 (.s 315 1 2615) (.s 325 1 2616)) (.f 2618 (.s 331 1 2617) (.s 344 1 2618))))) (.s 296 17 2619)) (.s 266 34 2636)) (.f 2705 (.f 2687 (.f 2678 (.f 2674 (.f 2672 (.f 2671 (.s 353 1 2670) (.s 354 1 2671)) (.f 2673 (.s 360 1 2672) (.s 361 1 2673))) (.f 2676 (.f 2675 (.s 363 1 2674) (.s 370 1 2675)) (.f 2677 (.s 375 1 2676) (.s 381 1 2677)))) (.s 86 9 2678)) (.s 328 18 2687)) (.s 258 36 2705)))))) (.f 3373 (.f 3050 (.f 2891 (.f 2814 (.f 2777 (.s 293 36 2741) (.s 55 37 2777)) (.s 289 77 2814)) (.s 362 159 2891)) (.f 3209 (.f 3128 (.f 3089 (.s 84 39 3050) (.f 3108 (.f 3098 (.s 145 9 3089) (.s 95 10 3098)) (.s 214 20 3108))) (.s 37 81 3128)) (.f 3290 (.s 170 81 3209) (.s 169 83 3290)))) (.f 3716 (.f 3541 (.s 202 168 3373) (.f 3624 (.f 3581 (.f 3561 (.s 290 20 3541) (.f 3571 (.s 194 10 3561) (.s 378 10 3571))) (.f 3602 (.f 3591 (.f 3586 (.s 23 5 3581) (.s 192 5 3586)) (.s 133 11 3591)) (.s 276 22 3602))) (.f 3670 (.s 208 46 3624) (.f 3692 (.f 3681 (.s 149 11 3670) (.s 273 11 3681)) (.s 261 24 3692))))) (.f 3904 (.s 346 188 3716) (.f 3998 (.s 297 94 3904) (.s 210 98 3998))))))

private def highCode : Code := .f 1747 (.f 805 (.f 387 (.f 192 (.f 96 (.s 45 96 0) (.f 144 (.s 25 48 96) (.f 168 (.s 15 24 144) (.s 17 24 168)))) (.f 289 (.s 22 97 192) (.s 12 98 289))) (.f 593 (.f 488 (.s 50 101 387) (.s 38 105 488)) (.f 698 (.s 39 105 593) (.f 750 (.f 724 (.s 5 26 698) (.s 23 26 724)) (.s 6 55 750))))) (.f 1265 (.f 1031 (.f 917 (.f 861 (.s 58 56 805) (.f 887 (.s 57 26 861) (.s 19 30 887))) (.s 16 114 917)) (.f 1148 (.s 18 117 1031) (.s 28 117 1148))) (.f 1501 (.f 1382 (.f 1322 (.s 53 57 1265) (.s 48 60 1322)) (.s 0 119 1382)) (.f 1623 (.f 1561 (.s 54 60 1501) (.s 37 62 1561)) (.f 1685 (.s 44 62 1623) (.s 47 62 1685)))))) (.f 2819 (.f 2259 (.f 2000 (.f 1872 (.s 24 125 1747) (.s 46 128 1872)) (.f 2128 (.f 2062 (.f 2030 (.f 2015 (.s 3 15 2000) (.f 2017 (.s 63 2 2015) (.s 11 13 2017))) (.s 36 32 2030)) (.s 51 66 2062)) (.s 41 131 2128))) (.f 2533 (.f 2394 (.f 2325 (.f 2291 (.f 2275 (.s 7 16 2259) (.s 60 16 2275)) (.s 9 34 2291)) (.s 43 69 2325)) (.f 2463 (.s 49 69 2394) (.s 35 70 2463))) (.f 2675 (.f 2603 (.f 2567 (.f 2550 (.s 27 17 2533) (.s 59 17 2550)) (.f 2584 (.s 62 17 2567) (.s 55 19 2584))) (.s 33 72 2603)) (.s 26 144 2675)))) (.f 3410 (.f 3108 (.f 2963 (.s 34 144 2819) (.s 20 145 2963)) (.f 3258 (.f 3182 (.s 31 74 3108) (.f 3219 (.s 21 37 3182) (.s 52 39 3219))) (.s 42 152 3258))) (.f 3736 (.f 3570 (.f 3488 (.s 14 78 3410) (.s 30 82 3488)) (.f 3652 (.f 3610 (.s 32 40 3570) (.s 4 42 3610)) (.s 40 84 3652))) (.f 3910 (.f 3821 (.f 3778 (.s 56 42 3736) (.s 61 43 3778)) (.f 3865 (.s 29 44 3821) (.f 3886 (.s 1 21 3865) (.s 13 24 3886)))) (.f 4003 (.s 10 93 3910) (.f 4049 (.s 2 46 4003) (.s 8 47 4049)))))))

private def lowCode : Code := .f 1754 (.f 779 (.f 377 (.s 0 377 0) (.f 576 (.f 476 (.s 22 99 377) (.s 40 100 476)) (.f 677 (.f 626 (.f 601 (.s 27 25 576) (.s 48 25 601)) (.s 24 51 626)) (.s 30 102 677)))) (.s 36 975 779)) (.f 2760 (.f 2216 (.f 1977 (.f 1863 (.f 1807 (.s 34 53 1754) (.s 47 56 1807)) (.f 1920 (.s 16 57 1863) (.s 35 57 1920))) (.f 2092 (.f 2034 (.f 2005 (.f 1991 (.s 3 14 1977) (.f 1998 (.s 13 7 1991) (.s 37 7 1998))) (.s 53 29 2005)) (.s 25 58 2034)) (.f 2153 (.f 2122 (.s 14 30 2092) (.s 7 31 2122)) (.f 2184 (.f 2168 (.s 49 15 2153) (.s 33 16 2168)) (.s 1 32 2184))))) (.f 2477 (.f 2344 (.f 2280 (.s 5 64 2216) (.s 54 64 2280)) (.f 2410 (.f 2377 (.s 15 33 2344) (.s 29 33 2377)) (.s 8 67 2410))) (.f 2617 (.f 2546 (.s 57 69 2477) (.s 32 71 2546)) (.f 2688 (.f 2651 (.f 2634 (.s 52 17 2617) (.f 2641 (.s 58 7 2634) (.s 26 10 2641))) (.s 31 37 2651)) (.s 45 72 2688))))) (.f 3378 (.f 3060 (.f 2907 (.s 10 147 2760) (.s 20 153 2907)) (.f 3215 (.f 3136 (.f 3097 (.s 59 37 3060) (.s 46 39 3097)) (.f 3175 (.f 3155 (.s 51 19 3136) (.s 17 20 3155)) (.s 38 40 3175))) (.f 3296 (.s 55 81 3215) (.f 3336 (.f 3316 (.s 63 20 3296) (.f 3326 (.s 28 10 3316) (.s 56 10 3326))) (.s 12 42 3336))))) (.f 3723 (.f 3546 (.f 3461 (.s 18 83 3378) (.s 60 85 3461)) (.f 3632 (.f 3589 (.s 6 43 3546) (.f 3610 (.s 4 21 3589) (.s 41 22 3610))) (.s 43 91 3632))) (.f 3906 (.f 3814 (.f 3767 (.s 19 44 3723) (.f 3790 (.f 3778 (.s 21 11 3767) (.s 39 12 3778)) (.s 9 24 3790))) (.s 11 92 3814)) (.f 3999 (.s 50 93 3906) (.f 4047 (.f 4023 (.s 42 24 3999) (.f 4035 (.s 44 12 4023) (.f 4041 (.s 23 6 4035) (.f 4042 (.s 2 1 4041) (.s 61 5 4042))))) (.s 62 49 4047)))))))

private def weightCode : Code := .f 1695 (.f 837 (.s 0 837 0) (.f 1240 (.f 1033 (.f 935 (.s 7 98 837) (.s 28 98 935)) (.f 1136 (.f 1084 (.f 1058 (.f 1045 (.f 1039 (.s 63 6 1033) (.f 1042 (.s 69 3 1039) (.s 70 3 1042))) (.s 54 13 1045)) (.s 52 26 1058)) (.s 30 52 1084)) (.s 14 104 1136))) (.f 1461 (.f 1346 (.s 21 106 1240) (.s 6 115 1346)) (.s 3 234 1461)))) (.f 2755 (.f 2214 (.f 1945 (.f 1816 (.f 1754 (.s 37 59 1695) (.f 1783 (.f 1768 (.s 61 14 1754) (.s 60 15 1768)) (.f 1799 (.f 1791 (.s 55 8 1783) (.s 62 8 1791)) (.f 1807 (.f 1803 (.f 1801 (.f 1800 (.s 71 1 1799) (.s 76 1 1800)) (.f 1802 (.s 77 1 1801) (.s 78 1 1802))) (.f 1805 (.f 1804 (.s 79 1 1803) (.s 84 1 1804)) (.f 1806 (.s 85 1 1805) (.s 86 1 1806)))) (.f 1811 (.f 1809 (.f 1808 (.s 87 1 1807) (.s 92 1 1808)) (.f 1810 (.s 93 1 1809) (.s 95 1 1810))) (.s 68 5 1811)))))) (.f 1880 (.s 23 64 1816) (.s 36 65 1880))) (.f 2077 (.s 20 132 1945) (.s 13 137 2077))) (.s 1 541 2214)) (.f 3396 (.f 3067 (.f 2906 (.f 2828 (.f 2791 (.s 31 36 2755) (.s 38 37 2791)) (.s 15 78 2828)) (.s 5 161 2906)) (.f 3229 (.f 3145 (.s 22 78 3067) (.f 3186 (.f 3164 (.s 47 19 3145) (.s 39 22 3164)) (.s 44 43 3186))) (.s 12 167 3229))) (.f 3730 (.s 2 334 3396) (.f 3909 (.f 3816 (.s 29 86 3730) (.f 3860 (.s 45 44 3816) (.f 3884 (.s 53 24 3860) (.s 46 25 3884)))) (.s 4 187 3909)))))

private def shiftCode : Code := .f 1635 (.f 697 (.s 2 697 0) (.f 1111 (.s 5 414 697) (.s 0 524 1111))) (.f 2812 (.f 2223 (.s 4 588 1635) (.f 2506 (.s 6 283 2223) (.f 2638 (.s 7 132 2506) (.f 2720 (.s 8 82 2638) (.f 2764 (.f 2736 (.f 2726 (.f 2722 (.f 2721 (.s 13 1 2720) (.s 14 1 2721)) (.s 12 4 2722)) (.s 11 10 2726)) (.s 10 28 2736)) (.s 9 48 2764)))))) (.f 3402 (.s 1 590 2812) (.s 3 694 3402)))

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

private def box0 : ℕ × ℕ := (0x60e000005d0000000000000000000000000000000000000032600000000000001458000,0x64c0000060e000001838000018380000183800001838000034500000183800003070000)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma ok0 : Closed box0.1 box0.2 :=
  closed (t := decode 0x1a2bab94357ce6e9a26890ee69f88faab69bc75b8c1d6931ecd3a5252338e85f338ff5cbb2be90f71cea88a76bf76d0be1634f8619f106c73ba19c5a3f8f81d4b860c50b770a24d3852bd843e94f7f04d34885487a2323520b71851fef6a373776f8b77c5e4d5e8b57e4ea6f753d18d0ebf32e440370e53ea360b0be0eef710bb66bbe2e9dbac7803b207a5842d03ca761381780782448bd39e9d604c8950e0f199904414f9520c398294ad014beea24e736c7f309c11347fb27725f93551bfb6c099ca915db44c22f232e43729f74c712962ff36f2a1b81406b44770714f9c1209a892a05f2888d99b40156cb00e1778bd870856d2e54f563e963f79a31806ca6114beed30011f771e07e48b709b2f4ce6ce8da521eb4affa75bb959ba7a8e12b1ccbe9489c229064d8a0f4167f93c4d18188eb4032f4c091292ef9d9c38a33164e7c15bd3fa2d527b557e9a4aadfca7ef4131499608663f156d557ff688458a962600b14aa6ede2ce2612114460f147a789f753021b85ca9e3fd152ff2d34e6787f271a2e20bf5a59ad12943955a18cb83e8d1dde0ddb80cf9bc51b8cb8b3275d8402a4b3bc8462af14ec5b6fed193380651de37f8a498086a6a1476d458c3f870e5e819370f18d536ece7f20733b53954d200f50149a4db457300b95229c1f19e901812becbbb754d4192d3e5b8bb5e2e8a03a7f2ec11847ce4dff4c475e7dc518fee53adb17f229fe231762eca10a42a174e00cd8b2c81dffcbc3df090dbec8bbc49fdc6d2c62f6de6ad873df5d301faa4014f116289bc49c49f429be586f5e2b00fcd624116433c707f1b2d405774d329b2514162ef14bef61ab5beaf60deb793a467b44e15222168afd330b83b6e119d7825ba4b717b22355686708c4e7bfec846dc5be4f64c7775dd1eb5a28e371bb63259a425d841fcdd5c5ed63deaba7bdb73c382c9da7a57abec3443049564b02048023ee49a169a907e39e6d6239cf4930d2aec8c71a77e5ae6bfd97882e49fca65d181c799fcb7014ce55fe1c0cc95677b6988be0767174d7f92c608e3f20170805514bb5ae93717bda36e5937d8f6c45a535894571e66f88cc2baa97b860e02a05beb6c6794915fd261f1398cc39c65f32f2298b8d9a58e7d3ceb6c42dbd2e401353c7ff13f44dd1f8725b0e1b4ffa3e8359da9da1d0c6067ff6ac7eb234bd0844efbf7bf18293570e3b3c108df4b1871ecee881737bf34564ff7c69aaece678c83bf878e183ee5f3d8cf945f30b6884e8c75a900b9e996ed18804ba0500ff219446a26694f582e46062898ef3dea31051993efb5829a5ea19acf7475d054668859e48a7596a77011d6d3cfd393f90a17b831191ceee8d3c1027c6c3341d0f1862fb6a738839fbe1427a7ddf0a129ccdf309189dfe911766be80c16bf8480aed4d217730ad34dd934bd18acb81dedb9635effb6f7b2404e4735a211e0aa3bcf609325492ea3210ffe8edd341e25731d54ec383fc2e1b9a9bffc48a88cefd746b78ee8c05eae64308c4ce04d8ea79710e314f20c9183b0ffff81c75fac7ae5566b89e16f101daaf8df64b7e78572b788899d5c53846ac62f4ccaa9740fd229137b0dbb1715350961ec48771c9084bde5ebe9641c373b4c5ef270f516ab3bd936a136825aefb248c8080a79f28a437eacf095df1a63505bce1bc0c59838025ef95b998bed1e0a9787b31a95) (by decide +kernel)

private def box1 : ℕ × ℕ := (0x60e000005d0000001838000000000000000000000000000032600000000000001838000,0x64c0000060e000003070000018380000183800001838000034500000183800002454000)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma ok1 : Closed box1.1 box1.2 :=
  closed (t := decode 0x6047adced05c2158c980a6babcb6b3e43051cc4d22fa1edbd682cb038db0fe72b21175284543f03132783ee5ecf87ee7de74fa67aad430dc44babcd7cf0873feb98d079b30f2dd224eab42bbc80cda51fbe14bdc53ca3e4b9fef9dfd9af268f0fabb7ff452529d1c6807ee1a0e57154bbcb7ca9278da42ec96cd408ab881ac09feb86a9dddb21297a9b7b2542bb9ed8a7a95fc6feae5f9f625a2455caa0b375b5cc99cf7b409c10e9fce1526e62e7222fd146bd7cd129e9089369f908521e86c8f600ad57f4ef8ffcafe488aca881ddad0871e18b8c16c98969bf1a6376bda5c0413f068341b7aa0a7379acf189dc2e7632d04cc68613eeb6db3f2754f6f9e855a86d4460b755e0977ec63a4bd1d29d8a22e35f7353c257907410822ded9fc9dfa49f904049df6e59629561f64577d78cf1e6327c59461555d750ea904320402488c0d86baba6967210b3ab8697a7573793d76f97b07ed0b8d9077534c22ff0cf7900303ffb000e3a25140105552a61a9fd288fcfe9f64d748c6807a0ab94add381ed0023eab0573c2f0bde353d6d676b3c4d4c5d30b33701164f18e62ad8774cbac01a7f159976e32e5a902737d6a92c7ca2c0c95e8fb573858b717c2cb778166cab4d348a9eefeef23b2fc2d9bc2550dbbc7a818f3506e0d2f8a10d11c1f8ab341e8214dd17434f9870a347e3347d2e29297e07585cf158d905bf7b3ea2dc067d560fc0694c2bafa4350535e766e1156529dd7e20fceb31cc3f239d757159637574664331b533b6345cb052d7a058d3796175a0295c425b38306bdceca1afc80ccdda9da899974c46a6a2b55eb860067e98d91) (by decide +kernel)

private def box2 : ℕ × ℕ := (0x60e000005d0000001838000000000000000000000000000032600000000000002454000,0x64c0000060e0000030700000183800001838000018380000345000000c1c00003070000)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma ok2 : Closed box2.1 box2.2 :=
  closed (t := decode 0x42dc726b7f76a89db398dd81f8d3be15f8b3efcd1ac24a986cf9e52f8418b73110fb966fe490ba4b74cf7bc17e0f74247b7c283187e6851b75dd59310009c2b6bbbd2205cfbedefe649f0f05123416f111372ad9b4bfbc0213ba24d62cb9e46bffa94eca0b116f24f6e3e8a4036d062c0e5aa16b0d1ede63b989491d24a40677c97b7eb9b00ec15028e491e798c4a38bdc0ada703d11ef26c48f55d638460fdbb6428f1b95f1d1ba91374ce30843fa2d1b35119aee5f9430ad2fed88f2b682c57bad8618dca2b7e99232d2ea7a029a846b997fb5e24a35e11b5c8c1cbde59822438dccd2e136070ca13937019fdbb2eb14931f5e4ea290cfd8fd3b4eb5c5a4a99e979a650068d313f1de3745cede110c959e143dcccb6986ec113d5d47cd1c51685bbdac5b118314fa491c2fb8b3b6ffc30cd78305aef80784f14e81943090b7a283f238930157e0c917d78faeff81a845d1421afeee6d2cc74437e1c32e78df3e6c78d17694bff6197154af29271880a54dc9ba3c6b5cb71e3ced68461743217436502f824a9cfb5fd88892118d4d0dac43133620113b2013fb5ec7dac5f0805829b0e57dc8d775d73cee3a99a8c63bbab96ae897db9907e8e1480b8f7814b557a4e69ed303113f72f630f0940df4d59528be255cf12c0315325ec3655ceee665776cdf04b3d25c3b3517f2bcc26a777d81e3f64a16a9353d983d0f010670ce9747e9ccf6e511eca88f8554c7ab04a62b53ea924a04c7aa831df98ddf79301b71d24082099f8e1b76601b92863e216334ededdc3b94af7e45de1d0d0c0783b22a5c3e251b290cb031be500b2c1b076ee420cde136882a81e7de89d9453c8aa64a0a9d229ec2c3c70742476bdc520085044d59be930e9b82f83b7aac21bd464964eb92e4990c907272e45343c7f7f4a16434b7bb8343c5e30997c7cfd22e606d6434644d02871b7bea2e2fa470e5588b5f0a9349df62a026ef2c30c5d327f014e5fe1ea40878f0b72700c86babe34a73b117b14c07258e85473dc9155dfe99d6e5432230fbf7b81de7e24c40e84d2863c22c7a7dfac356484b77c366cf8864cd1a90b6d325e1533abe078cd2bd6499d110ab3acd53a2e458271c8353d8fd34a022310e72384053cf4750e8ec534e4a429106b58c2f690fc5186e7052e92b420d35350f47d1baea06f791458352798f7f6161821a2922f8a1cfcbea207aaba7713d79ec880c0af82fd3046c0c34428ef83f6541a54c30d04d3eea3e91271bdb529f4a9980166d6bf467463e67a2c18ff5e10bb61b6b5abd53e69cb4ebd387a6fac98b891807082d6933a7648118261728c52133ae0a58ecd9fafb60d143fd71726ed39114bf75d0687893cd3d921d69058c91d2b163c4e828f5b8e8ec3804ab7334ce076a865d16ce19d28a9b187f40fcfeff3623b5ac20dcee9fe40fb5f578bc6e6d521add18d3d9e095c0e2f4de333ff0966439a5f9b09a53aebbc589729ef639869415843a1a7da3b0b8feacd14881371dc30d5e390f91c772d2ddf1099c279d0c350fc5e949e199e2a01579176780781b7e88b9ffbbb7f8c8a8ab8807a8b76525f424c445c69bc4c8dbd719fea7d1bb5ae538b2cacb96cc7c31189aa3d6079e9f34f86bfeb0f64a9bfccd629fe9d0cda4001d6f6f0342bd5abac45acf90005c0c1738011732b98861e128fe97be1ad8b84842f731cdc15287cb40e734964591e91ff00499db7c9f8e1fab46bae0385fdca262b510ee16c45d7968f25ccc15ba8bcb2a3226b2f6a6b30bbef9162da8a7dc4028b5153b63fe7fa7cacaddf524920d37d5efd0d0b25e51f08b0e82ed7487dd94c776506743d7874cb2e5f573f20e46c86e36bff6b665cdff0c4ac623f99554fa7e0069c9a2ab90a88b704670776984957b642a87c354bd9f643ba6884e92e4da43a77fa7c2971ed0535fefbde18f40afc3d41338a01a603875e4f0aa0a98e78ff9d1fda45a95f975be38bb33778c179251c3dce6b3232ddbce3eabe2c7ddaf761fe1fbf6b56715e865fa6d6febbc67354e1a55cec509a60c1a5bbb5a156b7ecf16dcdf283dddfa0596cf253134085bc706279d19cea25852ba3b6730bd2796e7b60f8958555b7bc013edf492f3a09fe00f7704f243e23420ecc44dbaef4636663494d6116f289a3aed3f5fa0494fab2b25af51e10b76498326ef5081777bca497b2b800c93446acd7200182eba940f5e2948cc91469bd054ccece39ad6de526e6e73f7e7b9cd5e1b11f97713352ad8176a5645dc5f50cc6f4e984ec8e3aac787bd855604aa45da6d870859585076ecb3c3e89782581b9f5cbb5cb1a0d3a88f93d8e071e6dcc2a5b84869ecf9747b08303b930cb39c0cf6fcaa7f24f7d9011ad6ec731bad8b2a9c87698eec8280f5bd235a5bd0bdff2dc23a10c8b771d03ac36bd439205069ba93cfeeeb09de23aa327021248e4c7bfda487740678df407046640350cfa51b573716800facc7b79aa05c1234eea9e55f34138582feb56b177f0c9fddba426221fcc4547651cf1b0a4343312058044710f21c218b09e040c62b20101702ebb9ff7a747c61b7e09866fc602a238ec41fbe73a417a04031a8edeb5d907ce83de571dcc6fdbc55fa19df18ff38ce92bd089b35c247afc250f0e8878b767b5eee6e79104753e6c1299900ac2c53fab0410e4a3e27ab198af8b175a505d9d287a980c130d6c69df6da47b614f570f278560ea6026da1530760911b5e47deb0de34ce40929fe4f4ae41d69d68bd70fcb8e770e3fc846d8e46231136a103b23c8db94473a9d8e0db7081472168843d46c997e8a57d39234df5ab4f535b30a5cb08a28a254dc2bb0d1945ece13f25652d4a7af336dfe02dc466f505616ad5e0f6919eb75a31c19754234f89dcad40b85ee701de2203e8f97c7d5f7791526eea2eb27a9cc4b53613095d6c1123fd9cc6c90997c4b4e76f528fdce12ee5b86ad0f109b039bdb5717765579e4f3bf4e54a29cd659859798a7529f3c4cb006e7bec11f9ffd4b4d47b3315b110fed55dae62cc2175b468a0e0bc0dbf39143f7f4881dfd26423941feab6c44556d3da6054549f1b1c4f102360da4fabd174d6d5b0be4f110b950fc0ce9b10620dc4928b1667f76396c2d659be5f6eb8d9559e28ecc455f8836885f936a42e104fd3c814ce5034e1903bf7a38a4903fbbb5f28b4f213e85c6aecb502d53eec5808b8c42cc6b57ed1c901201f53ff89b48b0527c574c0d30846710b0dc0e80bd2db377e3d03842da818e5a3af705d329f7cf505a2381c6945a1b97733e69f60c3082504e0d7d9f28b509be9176faee58d25ecb06bdeb79123b07444ef89b5401688d7f846a5a2b17aa1b28d6dd67699788ad00ed5d5a66bedab894517d47a9604bdaebce76d47240f54aa24cd91af9b5607e286b2c757ba58f75afdd7867e98748c9e66a356c0850b9a5614c2e02f044380ceb367eb98042c124aec7183aeb09c3755b50dcbd91225affceac3f0360c28137c30654b9818044720fa6de3f5988b10c94dd4f4c9d4ff972518b43767737fd6fec448a00d27ae8da2b3327e4f356a7df1e9d09725ae1c447ca7d2f38407e02442e8bf2fc1edea946679fbd96b55ddcd7ce72b7ac19aa0e69c5707b9dcc4c971766abad8f0dd1bdec927fb70f26008c0207e56977be55d4d70a7711ccd3314f32e791f2d224652667916f6504d447dc24b443ff9d2630993b7628bf79fd3211075eb2e9152a123cd58fce16216293293d6b0b1431273ea80ce53ca560081b0e75bed5d822496f56cb9aed65b92872853feec7385054dfbabc6b37a3d7fe6156f7300dca8c8392ce38c9d4aaf443fdd0c910e1a65e9d99bb5b89842f230a2bba9fa696287ffb4e86c7d670d5f3ec9894b3db4f888291d61c63a8b3c939c6ad71e129a700ad390637e12f8809e4989b5fda64d43fffbb2a6abc32316bd775570cb61904796c1143848bd1b6267bb7a1f904b4ff663506d615bceceb1589ef76916dd14de228c13df590aed2063a73e278d6cd9ee21b069ab7fbeabb8fc16a0091755a7a412bc04a423929c73f828c7f5c28d53d399c9722ccd97d905a22c703b432e47d1b33a8be6a0c18a3ca2e5eb2b6118d3217374d776ea354247e3ec559b1c30f62d112a9c72f58d37d577ca9873cb68571c53df13d33b5be1e89fb2df31b96f959526c25fd17b6bcf832691d35b2b10e80264a5f5ae62e14fecf26a867a794d88b9eefc6b3c7f1914b9b685dcb5d8638aff98e32e3925ecbc55d3b3249e5b1e5fa32e784cb8558a35a4c5e82e58909f70244012a3f67593a0b5dc1752b710d46268fbf365c28eaf520b9dba1c543326a3e83db8fb473ab7a75b92e82a2774efa6d6cdcc37237495b29a35363af051de81ce925c1ffa7c8d880ccb7f956941163e6bba03ef3db2d076c5147ff91ed0e934630f781ddcc0833280c02ac00c9c4390d2c98394be2f52efa4e6f22062b3e4b0c6230b201a9de8efa844b4edb1dcdff4314e151299debad48d561c93ff3ff3a1683813c9166baaf885edbdaa5c240ea6b800b62715360de672c7c2b7399a98c4ba21bbc65a3d9c81320cc7c173ae5d7c6fd91f544d45ad5b3f7dcc14e875b3971c53f5f078847d3f12e16664bd9dc10abbb8e509a67f823c8dcd959c429df38d7670e4e672ee8ce264b6bdaf1d06d89011341c5deae679edfd67bfa659e7402d7b7186dd1a6eec2c53e75aee158ab8bd544673d44af4aeadb2ad8e8f46d89a923b12f127c77c3b5d507fb6730d42fa291f48751c9df23f779def7bdfd7703ec31200ef031b0055d05c1a3150a47c3d861ff1ae412b7eddecddbd6aa9aa5e20a1b16f2c3e6a315af478f41e20f5f4770e8f922c86c3dee6aff04bc1cfbcb26569f50fb3036b9a4c26ae9e2685a973604ee9595fc63cfe9aa1f492af92a38b5fd231b08d952bdde3ba2c95e02cd9f27affb20e5e66a0aac13a4b00cefee92737e232cf359534d30172b871c5244499cccc9e74255b4f8e586b50fb8b48130ea436b330eb86861e3fa31f738871f3a40b15b60644ea06e766616be603063f9240c47aac5f518c0f06e17c3a6c3bf9330562a4300b39b2297fabd0df9304c1c72149bb6e258aacb7c1991af142a99dfb262cceab4bd725db20c756425a05162e4600f03a3a54d3e3fffeb3797cc9a5682c22f1e190aa2e3819a9f3518dbd0029ae12b512f875d6b2174c6ce3c8889438fa407c8d20d0e3e5fe64960eeacb3b7a623655e47cf1c9615ed7cd01210ce996c76ecedbc6e3f48fbf6ab27b2f7618dce6af96241ae20944fac40a75f6e3d017ec70017b9d744d98d03b6905d5be9a2680e0f3e7f4a1243e5133fd5f212fa5198a8edb98981261fd94fdd357d65e973b1f4da02555113a2ce770d8ebe6d4451602cff0723fb79a66f43f728afbbda89a4338b791039b1792cb406f740bb9926df55bc4b09b5c2ba92e1acf5cf20e81e7d018559f5705cb0e60dfdd180ff39e8620cfca33b5d28b5ee5df87e533bc9c211471e2d825ec5c09b2216651e891ce1685a4aebd9ec3af2007b95fe778f1fa7e57dd6e6ad526bc0b3a84a49b067d75d120a5c473ca451bd57b3308a3db471d67f6e424da80eabee358b5b2fba08e6a9b7ffa1618697cd9e510ae2cda9eccd2d7618c09b45f5627a8320d07cf8f05188a116a9c1565b1a22b4eafbf32aaf609745bf290a3a6537ee9404e5ade692d96e00e03205acd82a3fd358eebd9b5063d10526c474724de3267145ec70fa33abba45d171d55bac1ef012a67fafa8bbc5129405c4051ffb1f1e7640b352dd156a76ea65410ac7c425378a7a78d33c7a1196cd0912611bf302417b7386c3d037dc6f0be0e5904eaeec426a1eff9e442ddd0005a6625a930518c43d84906c036aae91d92f871ecccfe6ad8c4bf3ddc81c7e837e9b5b9f1bb912186f3bf108ffc95b647f18797c97c0ca7f36959bef2cdb832eb2c8c3914de3f9a09b799fa59edb2538fa43912deefc9455d76f0c5040bd011570c2c59d9518cb16d474e052b53204c42d04bc1cf7c49ac8b26825d5a253338f0b0ef709e700b13f4b0de06b867df4f094b59e65493c5ea1beb87074bb9e9a62fc025fcfd5e13676f2f9dd85e44247e52c06474e586aadecd5dfa18b4ea66af8793a387ae5342702d7e5c879d19dd4239275a9b7101b5bca4d539f92aab83ef910fb9df1b5cb2853160787b827030dfadc99ba018f3e59c5953b81032daafae7b526) (by decide +kernel)

private def box3 : ℕ × ℕ := (0x60e000005d00000018380000000000000000000000000000326000000c1c00002454000,0x64c0000060e000003070000018380000183800001838000034500000183800003070000)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma ok3 : Closed box3.1 box3.2 :=
  closed (t := decode 0xf02d93f0bef2a20b31b29c44ef78da695beca648b9564731e904f70749b363858e09cf7fd34633070c890b9e95d4be2738c916c1295163f8dc3b997637c018be4ad1da23c4da7e7cfade0ad971b1cd54cfdc3dc8b8c412e15266e9576f23185f33f3a6f7404abcdb4cf50cdb84c10f926aded45793270cd4d2d4fe7098b414397167a870eb40f476a433bac879beb57e00596a184890c30ea5aba4ca8af398648ef37e1dadb6c30af32bc017aece7e842c7fecd56e0637358f0f623284da938b552aeb9f6871aabaa6c1f516651ebc989f06e9b7e6cf2f62b8b06c6c1c4e130d51dc13914262a7b6527a4b2797557be4a027ffac57399d5a96048070e09eac15f75928ee642ab0e32bbb846ac5708054170b4db15d69fdf97ad6f45340ffb094673faf1393963a64a7bd34159975e61ad8c02c8d444ace2961cd33aee95dc6b4ec75b43c2dbaba9f689e165e4aa8125de0000e806e9437ad2fa05075cbde951136e6beaf8653d1f9e9baaeaf284bc588af8304049ccb626e623c19cd37267bd67b41ed9627000a47bbef504569cae2e695a86e33f939bf62095eddf7384f6766d4d82fe922b887e3c574f67105e46c4b13e84f6087fb8a8679d7c6adba94cc0d8d7ee3d089f85741f9848769849fcc29d48d68cdaf5ba430479634649bf7c7c151d9cb07ad751934f555a73bc2a3fc71e43ddd0abedf85730961d26fb23c8002937f7d9e46143618ff8939a9f6394e29d6faf3886c9406a16809b800f6f380c5c1db772fe3bb6df4603c46afc2e3eaaae3de4285e33e1aaffdfdf56344919d2abd343c612bb388b479cdfd9ae81d48c323b1f5641f96b470c932e04dfe3db244c07017eb3e92d4c00dce641b7a69dc3ae7209efc052f3c2601432fe12897c369782be7574c568277f33bd1750f2cd83d6859230f10751b8e56c8573160284d8daddb2abc6bc49505b8cdae979076276f270c0c405b82d9e4a883c502c90f0f62e35bd9f25cf135677dbb0b3e234701a7199890e6d76b7d23ed24a85ce48fb85172c02ccc8b7c38c2068f3ebf20901e79d0504f1949dcfbc93c6551f2c850db2f73cf8ce89ab81c9d3ef8f19f5632ea79aad43abd2934a075497aab34f0798111ec4071bf061c1a3466af8f484f3e14fe4d4a0f5e7e907f3aedbd97be41725e358984324383a13cb4211b890cd15948ef70f2d562c01825c84d6b38f87e2054186524cac6104aa54629c5e1015dc9450ca27daf54fac63ef1e8aaffaf5f60e5fa2397ca86e0387c396c539ad1732216313d30ce7036e0bef74a8e317f0a968a2eb2ac45d256226f0505ffe93073b8b80e1125e0593a7105c8da96a4f6b7ec87173875ccb019c6a2fdb432ad29a87c6a6d7e497a4f07788b1d31d0d03205dd128c27e303d2c0806c1bd6a58e485c350666b84db79bf8ea4d037d4019a39cb40769cf147fc1a79c33cea2a1fe067c60178d8b44191c110894883085c68803950e4545f710a0f9a89cf23411c373307c38ff1bcab160b685500088238833987010ca306c5311bb914ec9547bbac98cbff4db0cffb04d0a2bd0428faf7ddda1b5e56056f45ffefe4856b815d44033e1e18da99b58d4bd580f158e570dac20837053f8694e78ea262d8aa6c02a41212259670add8e5c8b3b06fa19daa2f41c620ce90b43b4bcbec3d033a2f25ba3cc4d6b5ddae18b9d4e0236f9b8e59782b1fefa84b05b776d9be326260de3149e311f2772fafaeb3a52ca6bf738c39a2a4aa8603788610b5fc7cd9ee4bb711979ac79e13bd9501195aed6c91978e1a08b2472497670b6902064ea2c6f5f465707183979c024103a7673a1c8269571ee34372bf53dac984101881128b8724fd13497dd392914b122088176c3dc0ec0ddf4c395792bee4fcc396345cdd0287c69110c1c559f896fb29b9a1790ba9ed3edeeea4e91a6eec563e7babfa89afff45a1cf8980d06621656e365f5d634e596073776519b6cec769bf9affb51e69d4fd1e99769d1aaa4621ebe17676fcae8eb6af5dddaca128f57da15e49ce3bcc1cb1a1549969442fbdde43cc50a77ec98f32dd35b19d3f873b8bf7a2f17fc06285e5c852a816ee295ca6a9e7442576c0cce5c54ba618e25498796dedbcb31fda6dd7679bf94cabfe417e9fa41718996cf1651826251da2b59d02981ce27031cbb05247d52cfba132699854241eac5356902c8290e5af12d498e4b91941e60e25bd5908b56d685f001083f519721f8c8c0371aafaee376171618d5b4208864215d1f3377c1fe730e894f025cf2d75068ae6d26cd3b20f9a7117fbb44e82888b681f970b530ae8133aec0b5a5b30d8e1f06820394bd78b4f38f43574edf481be1700fd37b95b7d9ea5a8e221504af404fbe9df19762b00b3e9c94b5c29c87a834de9d638cb9271483b36c8bda8b6d3b4be63958dfb8b6a8b9ed71788cd93393b4b03920c157dcab867fb7cc4e56212054818a33ea948423f233dad1879d3b94c069ebc18a5411c8c0ea09962fc3ea0f27b741ae2187409e8c71a92001aec749fd70b14480e2be742921eb5305eb5abc75d8a816cac39df1dca151b93a559c0f6458c91a60c5f5b31789aef99d677d32601b952575202a1b9c727654a94bb274289054dd5ae0471c6acdb0980f1e48215a0e9dafde9e6907ebb8b7c0bc23b3e9220d3bea6f40f471fa1a12f16a9ff61b42df2c5891acb6cbcbc3fab07c451eb923a5606439abe5aa410b55af5dde2f3fda2a84c9c587ea7baf213ca32860108fdc361ed8665d8e34b2a6e1ab5a4cac1143c166e0455e038f07ce890b7fa2d99d4ab99da95cc2eaebe1bcb3fa1110d77eee866d4449547ba24e3a5f1e70b4b9054df906a9e68fa78f3318e5b3902d32f9670ba2f1a8ecd731b57017774bf883138a53813fd55008163059b23fb6a3414ce3a26a3d944a9fbd4ce4ffcff719535d6a4d59712169ab75c3cb6c44bb50658f031ea365737e1e7ba19fe31b6c57e12986615c5d4) (by decide +kernel)

private def box4 : ℕ × ℕ := (0x60e000005d0000000000000000000000183800000000000032600000000000001838000,0x64c0000060e000001838000018380000307000001838000034500000183800002454000)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma ok4 : Closed box4.1 box4.2 :=
  closed (t := decode 0x2ade1906d2736e04dc8ba24b13feb9653bec1db89ed2f72907b26c481578d1348b48374266fefcdf0d427ff8e2cf767e2ae5c21eefb33ef73c87d9455eaa81fbcd1b5697c5b11cfa0668a1fdbe3af61f62cc1d8e3520186069d05e9213c99b7b481dc1947c47051b1c6f4194e50657286d3a7d71eeb6437c6e8c8cd73de8f1054cb55fce96edc41603ca86e3f63a8eb70fad08a4b2f34fd747cc7bd2307e2b2f5d215048b9391b84a0dcda67e19ea2244ba22b210aed620bd11e095f8967a60441259e00a392cb4920a9b5cea8b53fe66a9ea471ff3802b67e2fe302109ed8c046a88fc825a3190a244c4e2cbc459d170bb4f4946c68078ebd95425abca3916a4cc4b2fffd6ebebca9a331339b655e6f41344e46158ed24ca9b6c257f233b19006ac83c3c019e117f81713dd0de29528d2e5d3826d668da74d47b226fe3700f4c5f7e62b48a74d0c55c53966e52e1185a8bbf1cc7b406fe50fda4a9e6ec5e16ef5306d50b067a40fe5a2d043e84168cd7d6de3eb85e0a981221299b15a53ba67432293b4a67a768536299f3961749fe35926c8941a07d59229e6cf2ad9b42164e70b70ceaef30cd4204743f3adc9a086eef558721a32dadcc40b62ac6f77087b827819cefeb0cc722b88510e498dcb921b6fad7fbc0f3dff0109750e2e1412154409c85bcf898ff08fee7e4c118d6d4375b144adaee6d0e988b397ecdcec9128010420fe6763ee572bf940d6d05c8d560d19c51f31e82cfa87c047a79176149b85c96322030d7e51105e90131f2dd3248a73b2bcaee3457d3d2236e2f81d3927d479152da7073cc7a7a7bf3b0087ddda24623f1d25eaa38c52302ea81f9eb251525dff3413e01638196f551835d31058d2c676455b2c79596711ca778219909c934cd55fb200a53181bb197b90e8133f34f4dd314b86b909bd3d0da49ebb4c4fc9dbc27f3c38ae50606150f66c6ca6a14c1d967a33a711532b0f7d94e82d77e11ec33a2a29bd68dd5105962e1e1badb242c2e4bace7c83e497facb19f9b5afc12a4354cfd89a3207ddc37d3c5d82ae8a701e0612cadfe90820a379a1356ce8b75c7110350953c220ba64030cff9cf3c36bf752114522bbf7e8890da2f7290a7e44c593d9be24845a849e3c7deffb3a1238826ee0f65c289229efbf8870a7d1d2c9bfdd09de77327a60089cba21f3911566f7bc83b6c7721d57e84e6c37efeb30ae9e488e7d5265e00ba8f01f1b271bbe50147ca44b) (by decide +kernel)

private def box5 : ℕ × ℕ := (0x60e000005d0000000000000000000000183800000000000032600000000000002454000,0x64c0000060e0000018380000183800003070000018380000345000000c1c00003070000)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma ok5 : Closed box5.1 box5.2 :=
  closed (t := decode 0x1b730107509a057e3f4100a384c0559b96ee314917635f8405a39f75ac0feecfc53be7e226a80e18d4639a8b42352fd8b6f810f217e05c1d860d4bc997b2c09c4b06339f8e74d921792eb44bafedf908116098ffdc70d6858485db60f4b08d0cc4f2aeaace5c693e1799e23a3fb3a0fc2043421e5077b7ed9912a0af2d9bad9e35173add3e0825a90fba5847fe48744b0c0aae111474ba4f6f232d913c643bb3c0650f956c9f2cb9d1ab55054a3224f58a2ca2c9bcaf9ed3c565cd62a2c8e942ec21dcf81d8898a054d5f0821dcd6731eaf77828bb1e4e09cfb5ff92ce1e8b9293d506053b01e5568a052153ee6798dfd518832ba5fbe95857dc3aa280137fa141c2c134c52377b291c3169c07ae39ca10f3bafa4f40f4d6a9fb2d0104f3964890adc421fc772f92e3802b2422a9afe0813f294a563ccff3016ccc22839d52b08cddaaf93f6f4cc8f1400842956dcf90d782f99c14cc6c388841f5307a9f1b8dec84d3792ef123623edbd2029e74ed34d4bf4e896e7bf042f6a0416473a0ed522814a595f6ed23dbf40974a2e0a59ed8e3ee53dfef3d8c648f80e85d2a741d6a9b6113f6801ef2695a1a3e4806534c835324d5be3a368c496eaf4ad1f18a9ac9f2bfe2bf83f55838ff708e069e6283499c4ce0891f58f755c13098d2d01a33f807a19845db109b6f9192935dfbf525a191e4807774983f150807a5d30f9a0a0e0515c0d9170fb31e910c7cc69655465da4899a447cbbf0ee563fda51070129e57829ba25cccee1575ff9d4ddfb7100b999da4d1961e0790a2579979c3b19f4f503d1062ca251913626c4a42e9a50bd323af6ef4b87f56aad9c51242b94cffd750ef1c79cbf4963ecf5da1ea3b5ac538e6d393800d735fe9e7f1e77d8fe6ff3f1c9ef8491d9a27946fa3e10622d5e746f1762624516b5b770fdf0b7ec69c56e8653457264d5556a4b27b6a6149e0c6ae65cae1097050d2af2bee02d439602cabed4ac4681f782eff88f803e60d003ec95a268dbe88910f007831bba6eb9fcdca968b84ed83df5620d604278ea1c9393a939ed6c95242ce2bff4e40ac4e4ee6c5407a9a9328d38800563bbca19fdd323e95df4e0f63de71a73ac6ac915a95b36ab7da1072a0f9fca9ef56a85ad4d0571292aa337da9a0c10035e6dfb89867765da4287459b1c9074fdc3bf7a9bf99ec2a53addf2276055d0e112e5f08e6053c85be2743cc94c0b7e8ddf95adc2b765e0dcfcea95b3644573293fad8b9636755785abe84a92ecec09ac509a4f898fa8fb0f083f7718dd6759d4782303bd059f7184e6f1a16e1d72cee7a2cc1ab0654e698be1feb94a7303a5ff3f7d96e146cbc36a8c77a6e8f1c1003cacd519bbb30effee7e877d2c5cfcdac4e53f210044514e331c79c2eb6d38ab1cb34bbc6379d027c5fdb72755dfc91b4012d5de1e515d5485a8b1837dc605eb746cc262d29aba05d7c7dbb556ce2da7d7f79c82fcd106dd4e520fd6fcb626c712101071f294ff57494ee673b9c9676839a61fcbc4bd771100a38674d138eaa7fb4c97cac7569403eaf987067d7e081ec368acc020c7759209e630b0f179742ab71b785f60c09c9ff66f1fa54f957985b56faf1bab21e8689b33cab09276058ceb12a97198f3f921faa626ecd711b9043e864500598fcb6a80f5eeedc79789493ac71ede518b5c12205c1aa264fa6daaaa896e3a4664397c4ad6e16152d822d898b2ab3c330027f7c01decdf9417fbb101ec8ad71c8b282b3f4a6adab282342211724c6275967fe98795a2f168d1d9ea4b3ea9b1967d703bbd060d1b6c3fa6cc71368641cf2ee653b3d9bf149c8de24d7cd55f12a114eaecdadeda1b893eca0280f35047d6583ae68932e98749a87cc91a05a537a307d657c7f47ec5e9ff1263bc41860035751467a70fae25841985bd641b8e438c2145330554aa15d54020546aa92845d979d0933549aa62e606db8d56495006eafef29b9562fd5fc1f1ab12595b9b2a81419cbb95866ea4ec7489cbf35da9eaef036d829fd2152628782dcb1bec4e0ee0485e5e8339d6d2340b354b2fa9fbe7317c2f5a21791da94c7940722b937997be01b817c3a105d8dade4b5343233c8394292e7841655f396551fb13daa631b17bd35f7b6563fce21639e46324ec38c38211f2ce54c7274ccb253b073268342708a57c10f3f1d1397bc2ff5d020b0a0678f8276821b4f9dbd89abdf14eebe2894ffb3cd0682c2445a2cb2e6b750c8be6e0435b525a4f4040edb9d306f218070a3fc9437b0e04537578058f7aec7f77c23830fd38098c144a193e1f9a412dcad28deaf953cbe6e7778502c6a3bf77085a085fe7a75704003c148d4e76768aed81d77dcd5d7e94fa598c085b079f215910c15b7ef3e93920361f7a1fad4b8a52ec8fac573cd8f9ff4df78cc600341cab1c9190419e442128cd0e680179d8d6d191dcd121d2f08f7f170a96fc734941ab873b60c93c6f79c1326edcde8e820c462d5095ae2793b75c8f0c7ff0b4e69d1baca07939483ff7079c2bfec4f0590ecc4f889fec825d6c04ebd2f78a521696aad5ef2291aaece4e5503d19342769408addf70ae63de7accea58396e37c032281965daba2a1125ccaeac1c80a9a37ccc37de78d28ee027b048d51b8056c6c294c1f235036b9b637c0146a7b8febf695020a6e1d2c507e010b3401d30e274cedc5fd97fa034a407a92e430ce1b586d900a3a9dea70d3c37dfee469f8f175ffb9f5bcb0eb8d7cb5f67bebd3e161a28189770e1b3cc4b5a5825ebdb4caef563f34828a42ba591b26075b8f875b64c9fbb33015aeb6b8b36c7e1f33d133570af8d36c36b94f94b2c670b5a1795c3bcd2baee8803666383b0b8da8d3331a421dcbbf9c88efc0cfcd99663b67e774996870eeaee48ff2397d72a255646b8af9ad3906b82ddccfc4b54f218fb75b3dc9b4ad60b25640a942b525982c0579499dfbb45d4c2476f9417f12da48c788126d94761788cfb1a688fcc3930acec11dd91e9f9e08daa59a2b4d827ec9f45a6622d1926467c72a185133d11e79ce551ca313160e3c01efc1c0c4c2b6d85d55033f817f3fc871c56e5886111030cea8158a449c98109ca076f681d55349af84f10aa09a79b84466cb549df1c232ea3d759eb51435346289c4671921d85e4ce6367b7afa2d1e758e6628beced62af4662b36359c6b3022c1c802ad2286f94a69c538b97209b00a3a007cb6e5dd9c740a50a8707aa8741a5675cf118d6cb2f8d1ada8e9f2bf10ca03e7f70e8e89eb566ea8db79c7ca4ee8248069b159a3fc5f43c014e37a1ce3d326dfe740fe9ccd4b0f80502ef26fcf7663bf3093a5d4522633e6fd32c8054116c98942f8fb949551874fc53d1ab26a298e8f7616f47cbf686f07281f62c6834d9746c984285e14fa71b65c04e1178a39fc5d6211e3cc8dc6d6e27657511490113a07272d8dc2abc2f330073c8025302587941dbcc9cb7c460ade20d0659d851e79e0b9bd4d0cd7b52376d5a890a126157d18f3a3cf5e55c4748c87de58914e5350626958964545d87b9df10ca41f73c51abc2eab8a1d3776019196b8d00e9f6b41452832a2a3339778236f0ca4c8486c14f98ee6e212307632963b686681589fe842392afaf6365ab2bbd6839658f62f724f2d5d5a74c53310b6e15ccb24776cd31641c7148146d96dc13fd53f860ee9cae880f415218e154fdbd5a45edc8794076bc6e8b0e63bd6e4f7b498bc0c5987ba08315bbf2ba07661c9d5797638a736f0c329fc9a0a71e6321752cbcd94e0b77cda290e401955cdc2a5ccb2960ade1197f6149f1c7363d2cf3a5689eb8e37f2537146b9b1b66a1d0a877e5a2822bab729ffa76778eebbb95c977fe1cbe84ce26bd15434c7916ce1c2ed87e87953eff9764bd8ddc8e4e2be0c71ad4cd29d03fa5448e1a92ffdfc1ae2c34c7ad14067f2403d3148fa87ab7a982f8d55177ae321f7cb919b6767de2215e41550eced40e29cd67507d864fa0312a3f347a74a4f63a01967936b95cb4e36c834316e3ab98381867b00d535910f7def9a1465344b835e9c6e99e865b5ee5ba9a08da1c4e51cc94a7df7b03f17b6d44d7c744821e44b14779a047d2e85ce8f07f81178b2d27a3cbc359093eed07b5dc7866dafb496d8de04a9f524490f0aacec8cc871728e46a9eadcf8cf5934d8d8922978808465a9984392f26e2b78bfd2cf288d4988aeef4ac2f936b5f345526f7f57210138740fd56c9e162d8321130f4829d1e9de1c01fccb5bb06f3f3dbbd1324bcc70ae47c6fce068cf214fe5459551a62dfbeecbe9bc8d87b98bab991953f1ebe078eeceb37b63d484bc157296f336844f58685462fd2a6a83fdd5cf7014d94869450931bf5454deddad8ee662bf07a20a3b0633e87718d74e68424b548a425a5f5ad1e36c4d45e08bfb7f9c9393e63ccf5e420522a9317f8510611e18b2b43e92622893190e16472b328d95fa4d888ce09733e952e34e77e94125c7c54a55cf86b596db852d073449f61add65f9dc2267fee5e563eef2b866e548fc1d729e80024b139b58b2b44bc321d995eac8aaa628345276f270293691e28f292bfca911ca7cd48b770982a873123d938cc4bdfda05ba35adfed517ad72e6d05bd6dc50d3d39b578778b4fcb4f2415aaffed28f44848c29776d6a416b0d3be1f9d7388222b831d6daaa483cf7215ea1daf113c61fcf691694c0ca67fd173834c464579c905c5fa47674363347280d18e298b66a790051460ef79b3207022abda014c3b1b089d61d21dbaad7101b4dfbe059eb226fdd87ba50b51c41cb3f6f3b4545580aceb04e90167eae3db90dc38c9d14ae2ca68d22c153f2aa814394ec3e8995a9c5f7b78f97c3b7ae0ff6505cfc1719fbca304f6f9912e8139af5a76c0dcc6e2a1faa14f27cc0ea88a341dbdc250333bc2276370d91f7e3a9115947c2055094dd504de792a4f98977efc607fa64677584698ba4e3327205873bbd9375ab5e5ece49753c6966d9e98f54789f96462b671752a29192066b77ae0f54511bdc9b1dbbfa1fd9a42c08bfbf6379a02aea8ee0e42d23c746f859b8666aca2fd5c1515a5a662941699cc06b58f86bec9df6618c4f98e4ee280c600dd6e537) (by decide +kernel)

private def box6 : ℕ × ℕ := (0x60e000005d00000000000000000000001838000000000000326000000c1c00002454000,0x64c0000060e000001838000018380000307000001838000034500000183800003070000)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma ok6 : Closed box6.1 box6.2 :=
  closed (t := decode 0x1dc2ef50274a8370010f1c2079927f95124b80c1f5b536f160764e823b39b14e2ab91caac32e07d114fddd2eb06ddee1d02f9ea0fd6fcb8bdde5ed07e8bba1dcc5933a739e5bcc519c545d6c04b9baec897050467b12f7395c3fe2b852f9517b124c8e6b56f1aff3937441109b044aec02653e255d03c20de08b27a2b35f3571c3beb725ef6f9893b604cb99652875a58eaa95e0aa9c8b3bfe5c28e574fcff53ae9192a9b60a23a910823fa5ecaa01ab035cad31d7adc9d6261a1b66d6c5a5e420bc7ef1daa9b116c580cd8e892f3b1595d1a7093dafe7f4235cf9f18ff38629574ae5196e2016cf30a88b9ffbdec72a82ae9318fde918bb934692929e643c0bf19dc7bc383678bd24f22af3c7d76a94149be8297ce789c919beba7b5987c5661a2ed153f8fffefdec1ef3833c0e2a3d96171710d9f86c1de6ab7fdd58aa2dd72a988d30022ea8c17da0b9f254ed638a4056811832838512560bf4478f3dc12b9c5a03176bcbbffcc3e383c367160ed8ba7fa2b3fa965e35a9b5334320dec8739a5b097aff29727753dd7769b8895ca5db44421f0fdd385da9fcf2670df9172c7c4ec55718170aaba7cf66f915c305e14e09c22f9b40c241577cb85ac3444756f8f559d9b4c92dc1017dedbb4fdc1c1546199f977e2f4bc9d4c22b55c56df8d7e0ce914a37f7ac0ec3213c11ebdeab49a836d9eb11ddc0d41a364877e4d7de83b95b084b07d986f2a4d77b6c7421d5d7d811a019354862d27df6f6e8125b2e4764f942a7674c4d7d39286a186cbd935163463700cae92daa9520e4dad331da19758a6eb35673b7e72c41d5530ac7f0da18592fe70288228ee69872c703460cd5718125828cbf8d038e9f9977d7a3bbdebbe8b7b8c83ebb5ee44f74b862a3bb1186f7d79f0d5dd4bc2ce135094cd23c99b0149c6dd1b569ce070b01cb3299ef593ec47cc50bc9fac54eea6cc801bcaff13f8353037aa2895e8368390f43dbf0af7546e16208d7d0cf2b32ccdb3432410bd9de560bf0a81483cbe1e00a1d18e47ef8100dd316fe8de3ff993bc9ca07307e5220fcc82da268cca9518f7be45950384706352431ff6752dc900a79851caa7ee92557b16cd4c48f575c63e54d710c731a049e3192d9c7dc140a4f04153cdc0b61c04034acc2cc60fa7a030a54836273ac8f33963f7f71fa7a22cef4098a82e3d8c2fa03f26782ca737c297fc40d7a350b6523c931562c70b38b91608ade7314a3668b1c9b2a824d14a0c11a80df168fa71cb119f5cc47ceeb67902684c0cbc55c603f61ca6b38f6a02d55aea540d95c9b0624c2cee6034cb6101a71d465a00ba6f6d07c66303247a4b2a89f9b61fa9832ab237622f7e4297635425fe03157d39cf317d4947948e772e3d02a1b73681d8e246c41cd5e9f02e9f3dd31a2eb7297bd6e162b20a52288d2fd1d1e75aa84060ef71989e190de57a613bb8be9fc24e79a6cdfa32ad013ff99e52599b795c788dfee2c1c1a52a9aee2c65bffb713a02bae9145745828565458a8edce5def5eccf809d1ab2c479360355db8b394d87a5d61562500cf2baf4124d21aee48e75931a821051dc28c806fe646ca1d8f9400ad8bf44ff991d8eda3ac296296a19d73c670a304dba632e0d3af0da39df48c14d36aafb3da737a28260ab2115b17f54c00dcedb664487c16a0241fadd6d788be1ddc0cb84cdb1c6adae50a7c9bd02ae1dc3c917549377e4bdabf2de534f2e96d3bcd0bb67bea526bbdf52c05dd480d1eaa813138e022056abcc69ef6da0eee649bbbb3becea76ee7220ae8a90618d2f8293822ca9d6caea37672adea24cee0e4561c14936f99f99e6cd85c3a4411d8dec6f81dfc0f89ae4419ec576d4fa49f0aeec25cf59fb9c5b04409d6f8d0451f353577d416b1f47545084a31c9ae603bd061ad5974d7a6f1a4785b0230014c48424727612e385f1180dc0eef6fbc1ec66c380a5d9dee0d02267242adf8755167b6c4c8632f38ee9e76c866fecd0cc6aa1e757cd4cf8e43303ff1ca7f4d68f2a06d143e6041d6866dfe757d8f826badfb11fc31be8d47dade9ae0a15b292cd61d01a125cd323bac942bc7310164a81d5a079b9bcb44c1e768c7391e04b2941de2b378b6935e5dfea7d6b1af34a9cde3313c2678fe0143bcd309722a4c445ba413a87c5c9e81579c4821359ba22dafd35e3dbf352ca836edbf68c64f2b018d944d4514abc66e7bba24e2369ed3a477b13c4a036999623b613adb5b73cd4439cc2ee44b9b759d8fcbe43da8ccefbb8965c6c0473b096429f9fbf12342cf4290b1afbdf3150f2f1de19882e3c2b4fa8245c58b81e06119981c38d7abc5f12196def53f91bc91b51e14b3bb6be899223c1fc4d2420d962ecd5d4bf383a718d545ad6e98718253fc66194819800c0f2fd9b57b7b6811070e86f56a79414155c321ebef029ebad5f612bb839de545c74b24c763a37f3399abd166baf2b844f3c6e8b14306cfaf860fdfefcc5c10a139eaee31961cb5212a0d4946e1d078c843c240f06392c310557c8bb05fa44b5afeb5da794512fc74b558b1f2d07e833a34eaf99a9c01c11e5059ee086df04d574cb264310c3a81cc5db54beb40f09fc46e562abc226b7764b53ac0c94261b242a4aef4780d4d19095152e5dc3e15b63717f1bf17fe78f4b2ac58abc8f3dfd3aebae6506fa689878fea1dc5994484fef5f538e26a8010870068f12645960769d345be68100bfacf7aa8f379075824ff8898ce1097845fd96fc398daad565840b47f6996b1fbbcdbffa668b6c4aba6e73cdae4ce9ac4bee8911a1d8c1a1ae78d1362036c654089958becb02b661058f5b99a24a0a1ce6df7c9fd6c01ba8d08224f27d8c26a63f0575a8b799df73cdb32f638b3e3c05717d4e7757b4803d1807ffee2002d74cb36e5ad0bddda7c748e1d874fdd3e2373d136453216fd9d3a896c7c7425bb4d65f5) (by decide +kernel)

private def box7 : ℕ × ℕ := (0x60e000005d0000001838000000000000183800000000000032600000000000001838000,0x64c0000060e000003070000018380000307000001838000034500000183800002454000)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma ok7 : Closed box7.1 box7.2 :=
  closed (t := decode 0x23f1e2d7b01c01d243c29ad9108e8e6984893cdfaa7f659649d53c3bff42b2b3b6f18e30901d4fe8f019a059ffa3514f410da08cb37d0719188ab7dcf54e51b1a3d03287aa3bd467f8b882173ebcf03d890d0baf24b5e8c63c8d64f0f22d222aa4a87937b9556c2813d06d46e4451ba88cb10bb1a6a33f363b1c22e73be5c385807305fc29805f12abf88008358a4b72a4c817a21cba5985e2bc5ecb6a9f094a26206e0f47f7d63567759760d40eb6686708d3defe2d3581c7e0039c59bb8531f5eed484a9a5cf4288b893238bc4cc9e8959de9a7198e15b754d0b24d2bc4383e95d89fe1b40eb0777af1a8d530e18ba7846be65f2a246a341618bb31fc770af1e521edea22890494250264086c77fa12928f5b444010cf08024e6570eaa909172f2479b13a354f52330b4b12bde5f29aee6af8a84a71a08fced7bf61851ab5afb1a4e16f926e4796ccff3d12787ec765aad9780fcab453f8e3a85693a886b50076b78f4b30acf97bfa808523cf17946a77c1e28a9da6fb052b6deb8f0f0eb41ce181b46532f6ab997a045d9d17ca9a94a302f198da5a8037b601128bdb58bb585252f08528f9220f9e339025ab6109db89ea1c1ed6af33d060e1fa12b0387b0c245a625e42bf5b100c9ac53d84bd63b2fe6162af175c5d6570cb7e2fa86cf5fdd65a235f10cdb574287420e2627b17a90c511e6201c079f49272b569926dc3a6c2a0ca51a43368469538610a84f8ee55d1d4d2c24c1508dded362157f858a4931e409e2ba55e2141eb9e18b0c2bbe4b5ad0ee90c8394e59accea944f69941904e1654575d51624ee4fc9b56e20fd8e8d65580dc9de8539ae3a48f92602bd6acedb5bb2809d45a00a2bdf73ec732961cf311b9c70021d9bd5ca9b4d37fd2c1924759d96a335030c50cc3f6ccae26f3f9841e6986d0eb62febf114be3208b277b0d2a158b34311b26a906709146b855a7bccecfd5563d9993bd5bc4893d89ca22a61d9a7bd93ab7080eb90ef2e2a70cf2cdf22bfa02f47b508f605e3b6827f696b76d411881daa93e9075a32bab290b5334faab3a0b2d5a5af54aaa93736826f0aed2c75882eb3f2a7223fc2c275f6b13ba7ab3a938d64800f101358861871a8fc7524153baaceca6465befb3c12da98e9844613e13e897a7448e3269853dd946d51af74c1116073ce83f6b87d5749a5a14156ceafb02ef2419fa2b1d6dc8ecdff16bfc6bca7aa9d700f2507b6f04ac2dde2906c59b84f6d4bf42e7a6027162db52cb7e78261cc89bb60a9c94b176227e20f125f9aeac2ad53c5f3dc7e70ec238f24dbb5ceab8b7261b6f92bf44871c969f6792888ab6c24af1d58015789e451dfe043a5ea2fb1b399d0ecbb632dbd4cc81d8966974abdd8e10b9a39d7d54e9329bfdf42ca54bb37e860a8b97df17bf8ca8f058271d3d4c92db9e977dfa8d4753e2e9db0b9ca493884b9209caa497c43452f91636e7eac3fb1b22cab92b0d97578cdd7f35ffb48c89b8dc8794c5b660f7ac6245547279b6fd90738434e7c5093c78484f73a339f031e3369f548bb3eb847026d4e21524f12bd656db5d97a75c50357b1c3d4abdcbee4f151373e431cc7c0a2537b3d3a051585396a0c50fa5f5947036d01466bd83100f6f893ddc31de54dfcc95d7cbd637105afbace8007c98cb85c7dd68f60a98ecc40759b13115f181fd94878edc24f51de6217cfcf98e2a8d605125b21b496baeee6f82bc9293cb45be22f338aba43b981c5244d8d8609439ad4899f28fa40e02e39a8340888d66c77c598dca4173f1a2d9a742cf03298ecc3d2d49b38f3e3afdfb5448cace527a3fcfb6dfce6925b3afd84c0f1a05b229e6db7fc89bff796e6b957a972c85f7bde325e1fed7f1ab379d2b50091cfee13bf282855903ee35efd0a654ce47f786e675530bbca15989e01ce3c37ce55a0b2d462ffb6a03ed8afb2975e9d549230116c2fad9c11e00acda9374fba272201eaa1dd23a47fe449ffa0c68844834faa85e779b0c078e153a9027eeb2a5e779e522af265827ff247aa60f316c57ef33460f0c38e96748aad1a918fa5cc309de96411c5de8ea058da0e181bab2e33774b9f9427892b79241bedd4a0909ae8104c06411d6fd635d26f7ba84be24f479aaca0968ea2fc771c93cd6fc25d41f7a3a6e7847ab517a3be5e2fb46fb3f6147547f1383a5e57585f4e519e2c6395611db0f54a33f03c0dada81e8d09960a822d3e9e549539e52bb8aabf2237fb19174643dcd03fd36a240540e9c552dbaf9fbbb3397babab4065b4e98ffa71b0e937eebc46c4a03b51fa1a7b301ac23fde43b4ba970abd289ecc67e8b48b19a39ebfd4a71ca2f33dc0874cdaf1dba80e49474538628d95093e739f5ef7097933dc19bd8a05fe900ada158f37972eefbe787f15cb05301128aa66daa0a291d8a5d24c76aaaee9aa46d42e61c2275dca787b06a24016bf5b1b85c9f8d876d11a76d1f226271ff5d8b222b5250c49570c9db764f13e2ca845fa72e4a583d13d8caffd64c9442dd02f63a47a4fea092f310e2fc4c17d0d2bbfa6241ee649210ebcb5d8def0c0590f587a1592cbb09f48269465cf2608a2c3dec24610b481f98223818367cfca3bbcb0d69f115d53393533e2c1a917b3c52f183ad12c261eb7c1101fab13a999e180e073a2058bd431d0d014b896192236f717001c2c6ff7df155d77b32b8b6d3cfe15d16e895ed648cbe601d6e0deef8da60ef75d0db2d47f6fd3423ab5ddc75c7f3b285d9f4813da12b8a641a69cccb8c096bc276c01748ddf574f26cc1405cdd5af1e2047ad080dd7b44118a661fabf976b65c846e16cc7ce575ff73ca87a2554442e25d8b6d2682e00f05561c7c7a64ef4b7a7c4463675178c82cfbc4cd45a74c2b2b8d66e11ea8743d115948d9bc81f28a780a52fcad75c6d630e04c7119132b18ee33b7fd7b87546a40bbf4a478b39b1cda5e46dfb77ad3ed7aa58932d398723b0e9011ec9961cc7410c4b36bcef55141069f968c9f5cc78bba3b19744d348599a027888c3af62e82d797fda60a6dae08721451666bcb0a1368b8d60091b1c1f668eb4367ad30448c0bc3827bec9944252c596ba748731f5d0d151751b72f54c47ba7e967fdcd485c8772dfc2a8b6a6e3aafcd8746b0901023b4f2181fe0cabe30346eac08e6c59dd18700c58583d5c6ed89e1d350f65c70222290ab70dca61412d908bd148fe6f2366a11e01c5d61e25236a17f2ab52a5a0fe877b6847547a2ce0eb92828de027f67996e2e4ea60f962658a1e49f4f7145c6d2cbd890d7364dc3a9b28a0a34348c57fc0e4157bc05d13443a6cc55762f9cb61386045f876ecca525edee2aeb919315c5689299f704c2982a885c0612e412a248a7ff3aac3a6519bf24cead9d41f1497469fa76d19fbfb1118c68237f950725bd0e081c0d6270bfaee496cbc951acb6d2416a448f8e6dbc2b4eedd2bc3ebdf77b6bb7bc57ed6a0ed42b6bb98761a5184491a030cac682085bb973fbb6a872f462af05a07e9ddf9020fa8406d2d2f664eb3bb2b16ce5d1dc4e12de6f9af7ae58863e73c98bbd6922dfebd0e91bf0ec5f5866b9e524051d087ac22230a76dcfd96083d0b64cf0ed6c5d39e111b8ea23aae5f4b688010393f3a1dc74800d7adef223681fa3ee1128862bedff941191dd3cb274517aa0e2256c6e2a36a3449c3423f8d4cad58a9422c0956d1af785c559c9a3a420b5e6ddb6cc661c7e2e95dfe4e2f08af7989d8977705d3bf458550362315c28e847bf995a68f95017659a32d7d145e48a8bfda43c60714ac728bdfa8a31e4d00f15c7978b68f17d0b7b9d31e42aeb89e6429f8b1fc6cd922f6a2a4f4764730103cdb740ceb1e5c471dffe0d75cba1f5334c8f820e8bb4207fe5c0f7120e95ca7e090261febab64892b63eae8bc0eb2a43f7ba67a25125a7ca5a0be41029fc430f1e9455bc6405a8a801396b655b3f6e91b969a5f4a8b4f476973fef6ef15d224448bbc68a46f4a80464e2add33e50c18e7c92449dc0182401a94210b1333637e0833247a0f9d02f6f0f20b5a52468944e7dfd7042d947a936f1e92f29fc2da472e0e8cd99ee9c91e26445ee8fba037429a6ee3cfd6ac00b8f38c124790a2381effede5c6261a96b24418fd418) (by decide +kernel)

private def box8 : ℕ × ℕ := (0x60e000005d0000001838000000000000183800000000000032600000000000002454000,0x64c0000060e00000307000000c1c0000245400000c1c0000345000000c1c00003070000)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma ok8 : Closed box8.1 box8.2 :=
  closed (t := decode 0xa2cd58316d5244bfd46c84b24a5ec24cb2b7ffb1f0ceff1c2378be5eb5447c4500634204d75b396f54ad12392fe97e096d5dbe5eb40203fa536ee6a69c6c630b2eeacd22fc5315c43570fd5cac88a88384361c1154bb3f76f913afc3f7aa5ca7560f22e6aa41c1c0d758603fa707957ec9887c22215427b0661344be68fa637d7157635846a20f5bfaeeec5dfcaca7729cd09c9e831677fea67da3a1625d509390edb0eb5fc8ee4ef2fe68bccce4ca54599fe10f0f7eacb991f4297621c4b0db2b4bfc730c7bc1ed6018e1bb1d87f63e96e3f4271a1a662f93ce88a300c06ef9f33f9ba5702c763c8861297cdd9b42629fa1a0abcffad4baeffc15a64aa3c4baf52a5537f598e5e7dc751a08b53939b84a84d8d58d034b93c74d5d769785e8abdd0940f0ee1efc2e7560b7b58f44f4605c01d58b66df4e01bc2d9a89f580da57a95ce8ed6ad1fff76f9b6f11e86c48140f452b455f0cefb3e1c92504469071368405b60837dda974579512ffedd138762dc8beac4d3706bd21ffb2193f82c04a10a10259833ff6aaebbfbe8928307e9b2788b295288318baa9861660b42c08252dce3304a8bc0dc64c5dd33743870ed27118e89d141341e4a228acba323f7b95b7703a8baf27737627116774b7bd9bae1a6a3a530e7ad5722e6986ab3bb06b5eb3d0aba974099cf48e81b40abad8f8bf0eb37882f4066139d87ea8f8328ba9988de614678e06e8e53dd15c0613ce143f4a82f423255e7fe3a41c0f5aca5d5290c1538cbeccbd27519ed990abf61ff8d8fba5cc411adb395e1cb377b1305aae4c79c5294030069f7809733853da70249b9aa49591d35138e8434f2d9b91be7a25f727a03fc66e71c4cbb0b9f2cb875fba25dd79b5dfd6d7545d610b70442274d7ccc32d497032c8f5613d09b786739e3ead44bada35a7c438ac06b26323ba987d0d038f00a290a734a42012ec01b8e08f98791296c00b5678bd6138519ea59c0b771eabd28cd060113ca7ed6ef583038d585fdbf18165f07693729fa2ef122398f1f67aa0e1175af71bfdd977e2fa8183a2ad779ee43535cc059b3bcafd4d78ce3d6fb2c39c3d9d3bf4020354a55b75486cf554d3ed004364db8c119c8d5240185547be0b7e2761c5a6b8853d7c461285ae8fcc2539144ae9ca1a2867f0650c7370483fe32dee8b5938ae12c01cc1d107054303c4b0311b8b70124ae328beea7ebcd33c042dd1124b7ffe815f7e73d9d5d8f593d4bbed1c45a7a4bd002cb3a88759473242d25be3e97ad497f062087b15ae6d0a7fa24951f475c5709cb69533245e197c541972aad19315bce7ddfad51b47c180f2a151c9495b37510b089db6abc9846ae677302a7c908d770255bab2cadae0c1bff55f1d02b5bd0489c9e824d9b45a61170564961744eec89b756b822cbde6db5b779a2f38b65ded4022e6baef42ee042c0a58c744e183a7d52cb443d99ed8e4eb31be2f3f0d16d8cd1352aec7624bcb14fb9f7a410a79f00ad1e1b552efcb6d40c1149638fb32f4c5b11c83a4b042344d7e8d9de78989f1760a49d2d3593fa6d09beec1e3e02e522e96575d5dc12dad14a19e776a649b28d72c7ddd6ea045379b9f4bd8228a673d21d7418c600d2083e56102d951ec5ac0bfae1c2c810c500bb730171646b92fa3ac05c4331d627fd2e457a19ef751cfee458bc50bc59c1c347e288b457d2a825567ecf02447922a840500d7bb3a84fec7d40eb1bef03798f5dd1dd5599940707b600c6ea3d21bf8a02537841b5416f722c9f83fbe318539b58e0a9c78cd7eb42048bcb26d589580d6a2278caa8c162559ed2408d936b6347a48fc3b7e82550db6494a7687a1d1a13a583ee7cbdd127c021c294d5adbbd12519ea75e9d34d898a099687b5e3a297fef7dbc434b42550e375f8047680eb942ba07d8fd1c23b466c8ae43cfb1516c58fec57462a38f69b0582120b588a298afe00c10c052366d308e57f07af3634b10f7fda7a559f09c859a869299652345151e893015c579b8a6e95f68d918c5cd6e7fb7622fb137c08ace7824673897f69634429e1658f1628addb8b5608d826e386f6ad6c6aa217a3cd51acbc39a5a9dc0e118ea8ae679cd3fa253632c194ae4c8a3417fedd2dcecad217abed0d22fa311b6cc5e1b55ce0f3151eec18e809bfcc8ad3e96d11c64aa5606515b84553ce82cface6785e5fb71fcc786bf4830a9cc198893c39972b1d27e3bae14efbbb13641285bf54a7fea05b808a88331a17860a361ecbc0803d31d8b125aee8e81e5d2a5bda207aa138a6370eaed69dedd9936c9bd6a70e303532e6dad88e5ea54f0ee5cdf2b739303ce4bb822f7a2b5c8e685a31bed3436abbc4c064c0e1966ce86a2547ede8a75ce7f57e3422464cef8c6f4fc3aa166ec6c1568f1ab40abbbfb37ee6ddd0208c1698e1e4e7d77483a301e6fa9c469edf5877aae3cd9b7bd9ec04b41cfce212ea5487ae6b4486fec8c48278c50242e7dabadf1a2e7cb6ed0a594753b2f60654131d180b4848a0b80ab055faae4f9e027ba716475fcb0f5881ca5b2b638772bc1c759703c14852ea5440918ebe4a10fc0720bc46d374cb13570e3c2d1fa200f5bd5ff34b1265a2743e6e730f988afb3c4e872a5dcdf8f5c9e020ea1c1d918800f0950b1546e6db948b1680def53b748306bd1b82dcc62bba70a5cb3af8a4512f1dfd6977b5a7e05aaeec8cdeb2416bba617b40867882e6f3715342e53a286fa6b8d777f30c13554254dfd511ac3aef09e8de2635ffa21537f400d76404bbbea7661a8eaafd41f4832e7f7bf4bc84aea13ec99826803fef8fa231deb3214761d614d14c85d9bf9eeefe8a3552253926e9e90e1d2e8f5e3ba056bf6faa6d9d945d2df8da21ebbf18b8398c4aa59b1866dadff383232d5aa0fd03099e6a32163fa1b575a5d0c5e04f00ecd0d1ff78e9d6f7d912a22cee09ecb68784211808a513f2284de2af7e48dfd38c28adb4b05f0f1a51058352c309cd4515c853ae50c410b0f18086e83858d8fabeb1ee4b7c72484971e8841a316796913d3ee2d93f12f3d8e999570f53c270eb0d5d50aea35355f8431ab8fc3154d36cb2b18fcc9549e7feed379e0123e01a77d4c6824b0ba2243eb7be506f7eb6eb6c1102344b643f857c92d9babfd4f0bd3a3b42affcd568526b5316cb301a3a69c63d6881e4dcc278f0c416ed30f477a2d3c020ed022d41e112477926e089ef3e231f1dc39ab308454ae333ce2bf8eb7a4038bc755a279dc64c047b2179b9bc10d803669d626e6b12094231eacbf8966e0a18520d0ddc4ebe38b8203daa6c9797398afc830676e7830ce717958698f8174b375b2235dad8821e24b829bf84cf0f51a55d5312b26d9b7e6aae20cae1b88f73250a9ce69cbc2192ea8b726f2c0e265d483ce0baa97795f02cff35d1ec2208a7f476693beab694524221d2300539a343b79546ef38fdad7253ae52bb184ba3d191e11fa4c75fbe882b2d55c5d575c71f3d2de8051379cc9753bd7edd4281b9d6292d1207db13cd65c7f667b3cd795bc2ecdd5f4610d9378138d76f96d10273590cc0f8ca44f8faf23e81ffc2e163e5dd3438c408db92f1b717a0d47095be2bdd4b0275ca8fab96eee5de77d4c46c0826bd7ecf0b1ebe84de1fa7764e63b1f1c2b1395324ea43005a83e95c26b45cc5aff7ee78f9b5d364a1eb8536289df174e779245376a819a436d9eaab0455128ac73490546a855de648bdef4059e8049b8ebf8b585fe014d1d960ba88a025320b897c5e043b1c65f5879182d6418a1a20d14e285e6d8e418e6170187fa1e1810303555a7ec72788a30dbab9acd9094d79a73584094537836114b39d0e95205afd3f0161f4057b6adb57f166041e00193f30fcf18d695cf70e7583e336593642ffe60553be738df932c8cb1d3e487e35212c22833e31c245114dd75d588952bb40e23e5cb988bde5078ada86cd89de2d727444fe95d12b1e8f1d0e8048cb5625a45881d1ee850778872065ca771728e2caa8fa93f65eee3143eb93ef9fdd57fdd2df61ad24291b3e58728a12779585ca54cd3203f5f699f10286da27ce668062f8a623677ad2e7f430a2f1797cf11bbc73cfc59c7eab62236d8d94ed3d2bab6171f7ac7dcecdc33c0d1a0b580f54a97575743304b59ddff90d3e3c9c2c9d3522ebe625a0df845f85cbb38ff419764e6765baf6ca0263522151b67439648c767fa5c1766799f29fb15562d5f303016719301c9b2cf9912ca0bca5a8d7f0f8245f972e30780da5da47b05834ff9d93474749031ca13931c4be336b381aa85a49eff365a4d56e460ced7c7fe6abeeaff82bdf865fab00997357416d5e934dd24fee2f0b06c61da9f9bbe9e1a7dde88c7e408dd4edfd1b83696a53328c180e2236f267009b7d5a67e4376efedd7d5b71427ff51d061320db9c3ab626) (by decide +kernel)

private def box9 : ℕ × ℕ := (0x60e000005d000000183800000c1c0000183800000000000032600000000000002454000,0x64c0000060e000002454000018380000245400000c1c0000345000000c1c00003070000)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma ok9 : Closed box9.1 box9.2 :=
  closed (t := decode 0xd64b2db88d6f33dcdd3f60138d43e999c05125231bce9223216596c573e205890cb1890c978166c77ea37b1043bc6dcfb38e337f3b074ad6070577b49bc3da4e6d5b9ac6f169886209b0beb800e401681b28e36851f8e5f28ac5c7963d5318d2a63e908aba66cd34b01dd69d8669fe96fb0ff1b1c7679a25f75d59e6621f654e3b9385d12bf8f441505d8b24c6a4e20784451e3e09998db4257ae3522a164da264c78a24f92f4cb8a076995b1566186923837b84fafee115c5ad9bd434f0714be0e8e83e0d5fb3d56d5b22f4f5fb40b5b5813644a2b7545d22c3cc23f9adefe2342fdb68c0eca603279198e0671dbdf6d8216c52c52538def8a49daa321c3a7915513bdb21abd0b60656137a23c9e22628e9e244a6fdad1d5b92bd0005fd29baa59757c67296826062737b06518408b9c31a1398c3174977040e201e37a0c9de38fb9777f426ca7a8f5c38bde3d3d15f32d3dd573fb63e5a22a6a5fc462d180539a2036f3c13a0565a861f7088310aeb25f741cfe831c91667fde57ce8a783628c0f4060f28789c33da5dca39ca76ec125e33c448f4cb6330c35c97156f56b364f3ea02e2a1444c74064039776381dc9132820a47652ddd93be8411d329dfd321e3c698a15434372c01d53098ac1592ec548d3817967f9392a9cfee7b0561e68de47d0da8a9fbfb9ae74e780544f4fa9f040c869f9ac1ec46257ece74541944b8f19791239eb6aeb7bf3f5764a59c8ddeb8bc31dcded742706645b3adba6852fd4336f51a73e7ce634eb303a4417b7faa79f4d9adccedd3c9d6b42d8a368b590e2b75c295bb671d9e3dbf26c75b32821c642c9775866d71d1b9bcfaaca85ff3764eb1962d96ecee7ec73f7f64dcc43d70421065357c2f26fea670d7e8a5f8f405c2150b7161f7bee9ee154a61c70d395ff59d2e80e0c9606d684f6c65a0c0bfb0a6ab6c1562fb1ca42b11b4676ca32c5071b95c13364b488f0e3428542162a2a141007c1a371c5b2a7328904839865f81766812548894519b4581c46c1e21cd36f444782968e5db6e5c78bc65d77f765927d95a1b3490678927958abcfacd4ed3a738bdec1b58926174deae42f973533dda6fd80ea83d432789e6b4aca1fe39be0033cb6f285dcba42545a0842418967dd1cdc7d7f6d86696993c285ce21005fa8724188ab31cfe68cca9a13bb09a0376e77015860b10004446bd9c1709c5fd9738b647960478ca3d169f584c3e9da6a29f02360442d670ecd47b1679ccf481f425cd2e63052e6e44ed7f10b3aea52a0486a1c5f63ce5b937cd269331e0bd6a67fb55f58e08f0a19a2b707fa0b24657a6c43f81f9020696f64b9f730c799a240ab916fded7fcea5092652a7d21ad03c1cb5cddbb2073463a4be5962217edd4c4fc69dd68d3448857d1534f8e1afa2c1a38cd23034cd9900d393c77722806e47842ec14e6d9f3b96692b6e891fcfe8ca8b7198131f02d0f2db23fc9bb5282aecc7047913c1e1504b23195bd63921d0d13d9683df6f936c8111bd2e40d0d3c9a32a5c14a429ad8f26eeee082c0d10ed43a2d7d3efd4f1330c83aa5792a9ff81dc6ce28dce5c69e4a4d1108223ada7c56f87ed1480f729b9301fb60094466b04a3b3309b94009dd8ba90e787b2642114aa9107a2a102cd6f0037256109a566f276219d79f76c94d038fe45a860cc48e4a8ebd8e86ad80d36b31c1eb74e8050674b49b8ba62cfdbb31bd117369e305afd97e3424f927836985e26b10f37557603016653dd484ec9ab359fa77e9f02e6aaede42504e9736b801017fb6fc2f60399f141e3f0666e307f46f782ecbafdc56375bc50b67d85be12cda5021871046fbf22e63a1fe14b34ef37d437979949b3a03c1a7caea02f4d8894b4148a9b5faf015b090cd997134f45e62c3c1639b6521e4ed40efb47f3aa57685c38e52532df1aa86a9a7a2b81d284bf1d5a5c4b1bc31f9805ec830e726c43e1487b108bcf3cfecba5e6ab4c5658bcf54c8d7cf44ba807a2c0629a069af1bddc99ef02d3d78ef45a5fb1b6a706c533a9ce2b412cc1db56d38b57beb8c76396d0fd86c3c8d3824748e764c5402dc4b0d3f85b54b1427de4ef6db1b756e590dfa845d66e6bcf58c2073e59fc919dba50b63e79ab73e72c8e871ce832eda4dee1f55c0e96ed3ff09cc7af9cc067a47c984a5595c4643b85697766816f548d3aa8f95230feefec9a5d087c435bafa4c38e9e9b04614dbd32003a9f14d24579d3e0272e1d7dbc202e84e16f5d0d961858b05679233763bfbda928b7de55d387e0eae633d851416114b501d56acec38df399e3d35f60305aa11c78b06ff5c8b7f583cedddc08950e1351720986f37c7a2fdd90192f4bce070e47b4fe90314fcb790dc3dffb9947217c3fd6a00888fb2d97b1549d619d99b16f8505fabdff46cb0b9006029597eb3c9c5bb1f0f6fba6aa6d3d09fd6cedc1e7ee93ef173ec311870e8bde4c8db061514dc17559fc210325090bcd559396f4d18f41f1b3f9cbaa8ccd83c325c2d229add492e9c83c5973719a42086dd557a4c9bec0f3c1e171da83c0b73399dc75d138e7c4daaf7837de1140a69417a054c4c1ddbd996772196f7df6cfd9bade76a038d287ac238b6fa75efea2c65059461fcfed7d46e128af71bed167ee8f6e31831328144c7b54d3adbc4df908927cafc5c3b56420c637f8ccecae07cce4ec586fd132e6306f960bab82089aa3e4f53f7292bc1711c761d75ca383005d4c06f07400b784f8af77e47a72cf5888f45ce0944321be32e96ccc163271c793615b800d1c045132121753cf1a5f3def1726de35d7f3d6a99b04df348d1d08aa705f919a472cdf4542783a2255183fbfd0534d8ec0f46d42dfdc0c6bfe7ca35d4036eace342d957c11d5710bc55af72cbd350de9eb87e910a06e702310cedc19f3431c3106bea5c9713e91d8e18973629070f245c8f1b3d9392b5f3de9c89704793973292687c03b21264442fbced93d2cd35ea9b118c90ac21e32617d2c8604995ee8c359f9e6f8633b64339d3ba270d07b8580eb0c34907817083c856598fb0d6afdce1066335a45967b8342d259da98b8a18fac5c3c56886c84e4b15566f835ae710627e1b349655ee8ea30a0cf6ab7dec0141a788eeadd6713794f77a0a731ea167577a5b4d204c6303e66d668a51d4c1e43fb739a41720a8d121319ecb89aafd09aa9ad7662107682f6e779aeff36bc1242014693f3c8d45852dccbfcf99a7433244b49a11b723150bd01b0c118ff2637d00466bc0b29a2a039667d7341b010f1ccb2f568bd7d1d6c792648ce5d0993d563221d70a920b0b67b09797a2ac3599c8a5206ec9391b1313a2bac93428f64ddf5d3ff4014223e20cfb6ab72595b56331e06cc54ac002f4aae3d944205b79abff21134c78b71651ead90f128212ccc3157b79c2fa068d52b58a77b3dae0022e0e7fcc006ce394c5cbca4d6e6e312779c53eed2229ea200cd22c2fe3d746c9e8bd39397c023a17db287376fb49d6c2b7f8e6e8c8bf9f44fc7a68f6d9883c1c17f4c559283e461baa0b16290955c3945c25ba4a6e4611d3b1843770bb3cd0fb9b76ba973c3b1fa7c0c19f5eebb9a7ff817b6269a9f88d8bca1cfffff02ab6021c3900c256ffa3a5c0550b173fab4d5df83af83eac7e5a7059b4723031625dd04ca75433eca2b7a9147b02704cd12b0b9da24377cf2576b0023ba9864eb330dede8a5aa5c62694a704d5f8b2d60d1647b2ddcf59a2f06ef5fb93fedd120e6d6aeb97527339e5d3f8e8daa6d4a91492527ecbc65b29895b68a5505b67340853fcb8b75acc91ea7d7934b42d32876a8e69577c397031b14c03e5c2dd864a0511dc85be199ed6b92186e8d078795df8c964ca82d1f152f85df424370083281338b412b259bad76d3d6943ea1d7b735feb03c667a1101b5efa73c5244d33bfe47a3639eb1e5cd1de66538076fa7cb21485576af913a3970b0b8792594f8438f0ef5fd57c4bc7eef9c2ba503cb707708e4df87383e234d14ced407cd030d739bb20e83ce355d3a00142650add6a62f719ae24beec12120e81b0bc1ebcfc2604439b5c5730ba08507fa25740b69a67d37c543cf4d36baa03832bda6fb4a5c18cff290d286011d8f2bce1968f19660b3b163d2a290a3873813c90ef915ab9803cae3bff26119754890f0f10628d51dd4962a67a7a9925316aa3711160e0271279da4f3bfc0d4a00bbe10274b8a9f5ee75f96294556f345f29d64dfc4dc2d82b20e72c4eeee5a004d03fc559acc8e39872a903844f0a00969daa9bb92be7af547b59f02ba214271d9f3833783c3e2b5ee83bd7e17daaa04dbd30e54f4796d6fd63f63e9fca8ca760d0011d396a395c2dec3b2c91981d2db3dc148bd83fe34f81290d96540b1aa65a14ff76fe4d2550dfe4077af20cd732ca255c674cb0f35d34f3325348b5094692633bcdb09e5f0cbcbb319278d470742feb55fe2df0efb1016d798c6aa8a53f9f84dfcbb075f52e05bbd6a9cf4ebb6ce78f016cfbd16668a8e10e90355be7d6e4fbf8924adcfb42ea703e2c96c3ed3075a832012465cc39ee1b56caea2829153db7d6183e8a9c1341f8190df76ce4e6320c8b515d77c17ee6b18e9457063352d9d6aff9ec550e55bd4a14b493820526ab864e49b68b920d6b3bc97fa6dc63fa95a1a1f48f491c914e3ad81ecf9e15888c7dcee1938ce24d12e84768d8b0f6c1829ab2909ce6e1f52af09c033bf37cb5079449377e8a851610947250fc87df1ec173352c93c9db827a90ebb9eafdf3401c6fc0bcb65803bf62ec353499d0fec15f653c1dc332b4fa4c848121c6659d26e8dd78388c8cfd70ea6d13c024cb9a34e94f052bf3137f63decc625506ad59acd34ddce2c070b86a4b2b15814cc671a755fd79dfe0f351ad34472817db78ccedf6ebefbb5251754cb0523db30bae9a7f3ca286dbe4daf4df45cef36a7944adfbca49fe5c8bd388174192b861e9a74da4eaac15248291389c5e1446f2a499676dc0a2158367d21797763b879db3053c3f83d987786f5d9ddfd35872701e8bf390c5d7510cf88e068d1fef7d9324138a3329cc0299fa31b52def2f5c82806d12de1536e1f47395715fe3a84e8a6abfeb81519a5c3c8a875caad0146544ad15e09ec672d586028fa24d6378b68031e1bc64d954bc373cebcf1fb4c934486723b7699e0eeb902b1634a2e2662c5e2f7b503a819d272e199dba08ca343bbd96da63c5ef7ae39c9f30803239488b310e8d50d04e961e737e0c802380d6592477cc67406e2de1a85dae5d5adc4bc28ffb0d534b29038b11dba390790606f2dc6c490bea2a3fbb42cff8d3a5ce9835a4073ecadb18dc79ae0821f37a0b7aa866da52aa29aebcbe4418616e40d7009ae4352ab87366035ffb95dfb0394078534aa7a17e4ed2d82d786670b0fb69b4a2858999b4014ebd715051ccc4d781f2b8f2518e43544b3bc1c92ea2d6a11e53278c1690723c48eafd98bd0bafe86e306415a15faf6851d08dc997f20347eb19cfaccf8617ad0f0a2d21b4c36e70025aea678aceb6c6d2bb9e05842c52d19e794be597897b6b64b98872d0d7e55495045f6e8dbd9cb809e8babc3037b8766bc42595b6fa90eec1edd761f5d0f6f53cf5457cece8d373c45ed440063f9dd6daabb5fe92f25b9efa05866d35f35661d46dc6cadd557667c92cecc29479a938d063bf889160a5684405f16ec68f272e49ccb269e0002bce74d13b2c021349dd3bf7569981a6abc0a35e45e7bd970324bc08f7cc0e2e655e7c611b7492d8ef7e60f65a548643e0d29268a3b4d4972b00355c91b6b81add3284fa028d34d60580322f3533ab4d78da9c5338534eb76670f3e54b4a0b5531702655a461347b7aae4ae8de937eab824f8e176f56cfcee3c7f68e028873ebe34823d3dd7c185772a2592a4960af07ab909205921dbacf5430dfe5d51fd1de111e542692735ace0aebedad02bd926e28fa8bf623201cbb9afec2827454ee156a4cbe085b9610ff23e699e6ead35f8b4ae215eadca7314f9ed1167a751fa63d449679e8d4ab4a8cb7b92f769957abf7ab0857569c55b7dead435ab969ca8cbd9d8cdc4899fa9f9b653253af44044a5f24d7e57c87e9966b90eeacca0efd8eb3b6dca23882aa8c2a83a44011640d6cc11f7e5fe8178f519b3115635b978cf4086ecf7d4b7e4b98d85b268724dd6fd19a13d4cc4801122bf45c73fcb66f5fe0c4349823d9cc2dd19e7740bf27dc23a34336a3de177d84799a430a6013144f11e20f337901b3089a1b0164dd9a4d528640cfa1fc6e08489e7435d03f3f6d566ac96f80fb8022c9f8c0a364565628cf4301618ff91fac17f448b87044b934b6b8567a9b5853870a10c27daebe8a91243924a238888a7329d9740f6c6eab5451c714be9abf5de1320028bcccdd4ca66d1a4be4b8cb41e96548690ca945382c74e51653f04b0211755b4a5f2da79716e18a8246780abb3b2c9258a3c9be6e231f3582dfa7c2d67dd46a3af8889c998d30c7f247feed8ca73940a7a2095d5ca83ff22de16c7b87f4d6a803ffda8d3f6e4e2bb28ca2eac49e86a10606e852a8cfdc43c4e7484592387072e52958ad5df4960da45e9755b911fb2913c3c4fbc3bd80582efb692069957ef9a0ef55129cf6be1c1b87499d7059407b7898f484c53fc1c649c62e3749f34b8c5cf26dd6951cffc26ea02b8c31b21aaa1abea9a9b48e7d2e10218f9f947248458b28ea9ea0c680dd6c4b7d8fa22acd82b63d792f1c6b79ceec92d148e34c204aeb906c7770efa0c49030abba1270756709bfeafa28aaca5e1119cb4fe45a1441811ba3f1bbb21b05950ea71b9a47a595687feca285138aac2cdaf0386e979b81b22612facff035c1fa28108c3eb88f327a4bb46bdf43c0eaff44d101bf758ed016b5db256fe83c0abc37d262649a1fee5fc51518201149e83003e9a1c26da04e04e383cd338f7d2340ce9adf34018be2028d9820b02e1158257e63b8a2f53f49060d5b8bc9540658c0c53c44f16dacd4b9b55b01534d1a17ccc350461e116bd71949c9544a69c88dbb1fde0c970e3ba091fe6e6d960732e2c043ebd213f49a26eb64f72421aaf9be1decd9fd15b6f8e65f34c88baf1ce8815c9b89346363f6dabcee23ac84e65cc2a3716ac0fafff7f26de63e8fd5ce454197af75a38ec3fa7601d490ae9b4387deff3985a713eeda34618edbefb9dca6b4a8c4e88c406ae4c9e261980ca880b5f83aea00a2b8aa324728baee31de24e052f732dc9b889588872d68041397dbabb79904bbff1f0e1c067971645bb65d861afd9067c5ba0b21b6eafad37d4e310f19d958cbd5fbb06f29d70f9604df41283c847306e8354e4e5b7074a8a1cb4e0703885ab314787d1c44a3330b720d1a5efda43bf465cf96296743a6f7d8ce7f6adfdfa88e6db0a) (by decide +kernel)

private def box10 : ℕ × ℕ := (0x60e000005d000000245400000c1c0000183800000000000032600000000000002454000,0x64c0000060e000003070000018380000245400000c1c0000345000000c1c00003070000)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma ok10 : Closed box10.1 box10.2 :=
  closed (t := decode 0x622d9a74a58b784947d4029af17d52acccdd8b73040156f8be824f4193a20706ad56a156ba13af6cf64b356c585a2eaeb64a3b41e53ec703061ef21b8a082be44128440aa2f52dcb3b735922fe70c6391988ad5d0bf3d668642abb542d832e7b9f86eff319fcab7bf2accd4119c4fc87bdaac32022c0b130fba8aedc83bb2b70d584aa36c4608d23ad64f5ddf6aa089b7f8cf77df82481abe58e5b761b44ab64ecdeb9a082ac2f299e59812a764fbc191a713203022820d03b8eec90f8552a611601c9d63d76c17d09106bceff0f7cf68b9f907001c22b0f8bdc5849a78c789fc08b6faa843632ed12c81a3125b0c517ac32ed7ef56d8ad3fc90bceed34b3d001d193946bf703f5e84efdacbd24df709fe9d423f87225f1ee7d7a5d01154f8a9baba2ba12204e2cc93b5be6fa89f07df4a71a3d8aa26d8480515640abdac723e6547c0c6b0a2de544fa5a0ec79a84fdfb58f4b8a7c77b260c4ee556717e3f740e6b62ed6858f7628eb734393974d124cb301a0d5fec6e6c026aebf252dd291172fcfb8ce3419d785c5c3e136c88999e50f500dd1d34241356aed0ea2033f81ee556eaba57f362c4b4e7f0992ff0cffffc825343b807e8ccc3995a8d181131aa298955afeed1d03e9999174ac838c451e26808cf7da03900229d93d1bdfceb05e6e95b9ff9cbffe20acabe8353cb4d00e7213e9ef55e34874db938821189be5f2250d7cb0fa9b3a247357f88061ac0518b61ae6578eed813640c002a1510dae56161f38da4dce30ee130af2d86c90cc2b11e0cd992637e62c9bba8e247ed39690b84c65613b34758aab42b4feed796e6e3f0d4baf98237eb9393e15d7e867bd5997fbc403920de906d89958a8b096e8b286c6932a18c2f283a8bdc80f77cfa943ed5171619f181159ebe7ae436db4fd5d766453f618f6c0f0ca87ece43a59a1007556651048631566a930ed429a146310ebd7444b9cff72e5d89142bb1acb88a2a7619b3e2260ccdc12458fe15db8f1b359ea1354b43f162eb62246862f6fd0e7b7f2323c0f84bc2f8dc55336de6c5e22ca45dbbf314351c74fff154eea40f1bd294b604d5a20d366e49465fafa1cd638a4ff415368249384c1b91fc4c241748c1e32b4d2e5fde13fa0cf5b32f8c75c7ecf4add1d0af4279f4ed2e6c0e05c17abdea699af45033b8a949176e78ee64bf469936e6fdd30eb50e0890c4c64aefeaa13fd9de3125271a0f083796ca8568b8c4e7fc2558c248d767feff0a37391d85b89e4679158eb0a5c2eeef451009afc32cfd65273d3b7863d08a7092b5afe8ab72942df3085efb6ed9422c8997d356a93b65ce2b3f4aaaae19fb33cb6a5e672965ca6c13f6bcc9a73ad1d280c2b1e3fef05e7389cd11735577b9d2606a6e9a7121c9703c17591b0337a729d41ba8cba1ff962e201b50e83d79c21a09f77b49b238b6a97e3e8252091ed1f0d5e139de86186f5f01201a3b4da70f542af9906aa69368c71a02b9406c557fb919c44fbee0b94566a83a54ca53d47b2b032ad154f61f28d6e3e156f84c9970346d3216d7cb61085cbc85c4cf9445f2a55b92d2e3ec8f102c126e6913c119a77b580c696097328303033f3630e2a0557591f639f590bf31d27dba5eb7107a2ab328e88c81b2adc70b69269bde38035b7684da10434db49c425175be7fd313ee21d22efd418b3e056a6c333efb5da9b92e5d814663b31f7759be78cfc41dc4ad0cbb830ade6cce6f12dd100a18d8ae343662fb85bf735cfa95639e6c3f846818c4402a97230e16bb1a48cfb3b5a059d1b694b8629bfe60d933f2f59a29cf7911e51eab9620adf66b2c328232a42e429f109b46d240f40578938ff91e31b50b71e9cde8e5063ff4aa800861282a2c8d0e031e7d3a1640b77d0a2c8f2350f077ed6e40477e0557666f9299889ca9de227d22a6b877ced8a3e8cb89386ec60f1bb0e6918b09b65d0a1a5f9880e85ee7d7994c728d355d498681ecb055367688944ebe8b833ca6f2923b99d25e87bc2aafe20457c4807f07ed05bc9aad81845114f3cd3de1a285a0985ef2ef08b5a812135df758ef55d1275f70c6717e1fa8536cf687d74535ed40e95c781dfc421e8f1b5d02777d16cce3fdc0fb137fb522787d32ec68a4af2afe7164daceda27ee3b5f5a6dc13cb063b6642a1f65de0fdef0f38598d0b98728e995cc06ab4f80065cf56d6745f14234b6a3a55e614693d44f6ebc21866d8b6680bae906b2fd396aa066ecb06246837f640c3c7886e0b5ad58f5faf1c60c54abaa3afc8f1852f672b0831bebed8474036ae3167460c18640ac9442f2d73ffcabed1b9603de16997a3214af13187f8d30df8661932178d08c8ceef83f7be75d06c084b14ea00d75458220423b1523bcd52256c4269402ed91f93cb7ad538212a50481cd64ac8837eb4280c0b8dc5461604152084e539ac06e3bac04b496c197418c47c57bf545a7c98398b97c7d47b82eb82c542456d479d1e817b5d7102d79fe0647e7bf236428089996580524d72f28dfd1bc2604aac0b9e64b78ffe0ef86c1a1fd1af921d08255f6758d842b8762f0153aa60432524fb06ed97899ae9b3a2a9e332b321e0763aeaede322d9aae9b9e1065b84272a47e5491423dc7d4b147900f04cc82b25db039010706a6d5b8051de5af5ea4b22f25d516b0b8e21c74db0fd969d2f6d370fb088a895d10a2025fe4446eadc1bf233f15e8f97713f32c6355983aa0e50f3bcf8aacea860d875da47083dd10c8c8f291af2725a4d6d6b7aea2d1b946ec9c483424a80783329c5e72ee8ed4b22277589a22d9c66b528f0690adc6e71e59b1d2a1c3126461107294e6e081228d52b49927d9766a38f3859bbe2b1d6edd456ddb0b97692ff3b77ab81374879f0482789d078e46a8d0beb5bec4f82ebf1bca08b2b2457206ac14f0dab358a9d2572a4e04d1c1090ea2accebe439e02da85f6f293163c901668f626df8e70f67f419523bd0b6224ed5dd291dd312e04dc034584c61655cc115833d6c4df7e8e4b5f192ab3ae6df4f53475c6a743f5394ca3deafa25b7832b092c59533c126cba2b57a769e4a4b49849c1e5b727c9494ab1c72f157e888c79b11fb9973df9f81bc52b86b53aefdd2d6fb006e13698ddc222811c83883f4af8b3a2cdd24e4971dcee37e39bbe07d6aaf6a88ec945e6a2085caba29d808414525217b44f1dcd4b29d2204c017d487ede5c9552b82415f62d29f248f7b64ee2da27a9080dbccb0d868027dc1b6986766ff9dd060ff8f89adedfd11f82f78318dd00fbd155c9149fcd4feae0f94cba396787e309438f6e939be0008a446e73db093ff4dd03ba552b42007b981989ba8f34fdf2d503bd2e2a16e1d93683f0329e431a508ec28b9a36c2ba1e6fc315b461cd64aeb0b60b1e5b64daf594dad13b8920a66a6854fc71f3e35ef03c2e15ff2524ad12b4a697135613485cb806731abf8638608ba5e290cc6e2f11227e5c10b5318c8cf1db5804fc533d23564c6777dbcc0fe15cbc5aed5905a34addf59bc0145163a7d79468a9953fd6d80fe2b242aad45ee9d13e6575e91846aa827a51e77e7c2aba68bbaecc5809395204c0fe428f76620cb6f067511f45aa4cfbd9b06fe51029fa020029e2e79f4a066afc7cb02e5b406b87c31606393820a7606493c2a543fb2bce6ad4c097018d8145ebe376641bcb4f884f528bf62fa7a92ce735d0f060d7c475bfa34c17f97da3b75ba0f5fca39e4fd2f630079ff2e28d94f5fd6e0b762b5281c5701b08650db04620b04fee1bb131c32cf018d5bd3631e8854fd529d655c8c5c8fccd377f9e5980dc37ca5e4c8a3f65a8cceb2757bdc8f3092be5a9085b6e7cae80ecb70ccd0c6e53b72a252a56bc1643310c99ac939e35a7317727ac98e59f23cf010e4897084a4889dea5b066d0c2943a17246308bd05e530ff8bca9e474870a32ff27103457b783a412c8b53dc2b5ebe71313c4e783ba607321682e5803b451869e230b256c5b8d63498be3a90fde198ff056571024ed7f3bc7b079b2b2414e6d4f6b06585f8193f8b3dcd43ded4adcb292e1daea40ea4f32dfcaa7c285e951065cc2e9f3c5816200f163ceb48cb8f4123cfe07ce5c08743b0722f10706c3ca574e852a86a333d3216536d4bce4946e16e30e39f8e0a411c067bc66afaf1c2f9a63d540b0394a8625ad31dd42f99f1c57c8167d0830e49fc6f53ed1edd8f813f481dfc7429dbbdddbbfa8c32ec089a3d836ee55538bd371800e1ab6348108e70a7867780465f3a14fd91e91ca604079c29edf7cc251a71840ea99782686761dc2c2fd6f263ade559010cbd37dffaa8eb1f53dcd2018cbebd819844783b0931cbb2fe371fce6c21db007559b9d67189675637fa204c93a47793058e52ce50b2e96e71c443cfdd1ccb795b725de1d6093482f1c6325b421d8b0fb8ab3de0819388f57b5b5db1f02ce5151df86ef6e1e13f3cdb02c5776256db08ed196ad6575160cafad0f359283f6add7f86fff6f7d7d3ef00972b269a7edabc2a8e937f507a785563a50fb31c55f2d10b04ea7a31b72399539c228dfa8bbf07391c1dcfba92ef25467b55cfa2a36022741e33248dce55c074e2605d9e2051d953bfde12d6e1d771d715b98b3f9024e9c580d49a55df82b33bf2536bba37c476f029602387e03325478c86762a9477130e830eb8090448dc9ad0ea0da90493326fd1e470de5311f51ebd3b140903f6104dcb1bc2f6475f09475826de46325e5c116f2f08a96b893d6f20319e803b4c486f0e2a2bf4251be5f6a7789a7d67d5fe71a0cbaf6b2c8deac4a00d0dbcdc51bfca43ea5c831aa08d8b88c4d7f840c9ce70a7bb96b9c0f46ea5bf1c2f68137ef0512d1b40ced7e67aa0bb2eed87560212198c79a97eee0995a76f3b57607427a60227cb701a39353184e7bd340d4f398c2d6c655ff42184b954e550f6025390d470244e1fbd9be0d3c2ca8b8d729068ae6f63312b841afeb1d39a7acd01a88a1e) (by decide +kernel)

private def box11 : ℕ × ℕ := (0x60e000005d0000001838000000000000245400000000000032600000000000002454000,0x64c0000060e00000307000000c1c0000307000000c1c0000345000000c1c00003070000)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma ok11 : Closed box11.1 box11.2 :=
  closed (t := decode 0x46a8e0179966cd03af73e352892bf5b8f34c7152b94e88db8aeaaeb18d01034eab0a0c979f35e2fbdd5ca605b57d1bf802b5fea05f4c47a1d2375166aaa21124b76b59094f557543df38064e46358e9bb0e3ac695252a31470e16ca29c1c698f68e949c9acbb8d8b39cfe22add1cdd406cde8a38c9c0cf52bdbf043f3a465604c65e9f1938f821f722a45ccc68070fea6e84ba3a7861e804618f086371767996e8f357702d546a5c91699fe44f7e90ef6ceb1512de7d900aa878f1cd26855acf1184cf448b76ca2e88717a554f558fefb8d226b937cc8aa19022ae3270751ed3ab051449671f00b02cb5b7c2fd6c45a4db94bfdc69c1968a772000db196ca81b7bacb03f385e89a16d7ed66b9eafc65a0a4e805c76f2eaa40fdf00b6a98d3f33f3fc12b770d384e59f2872ea8064fcaebd4ab05e4ef5f687582ad50807b06cc417c51ff57c5337a8ab3333d374aab0c4060e18dd637fb281da9807ef065f30b798698d70ca612be9ca36edaec726e3f71bcab79961bd3af43772cbd9546c2a1b7f6b16883d3b58c71b4362c145cc8bfb5405d70a611f00009746a7bc79823cc5364be4b60560c3ca09da8124f3140cbe078851a45972d9e923080ac26d4d994de32054a5d4e3f5114c34f4eca9e995a1007af58c48681e2d4f7e4f41aa84556c71cc9595d5437a89bd964a3772228e5c0acf5ae32abd3b2c6ef039a5b5d249f811f4ce7d8d6d6297fe3584199b0fe9008718b515e6b12ccbc287710ab36a8985c089d7b4531b91e6521f6e34d4e14cb84e902f7101941922c79e05ef70b5a4c60186eea2de0c8565cb852559d366c09dfc6da63eca03da2df4ae6abc58d16b4b8eff589271ed61a0610fe3dea41d00111ea078bebbbe85b50097fe857a9830ac3e7dbf68c772255055f58e558c6f36cd95d1c94dfbc92fd18446ac5f512ab313fdd572e3902fc4b4c28f55c78cd2f22818c35ec8ee9f5decdf2105025fa0ad5df9c19d78062c5c24663cd9591d7f43ac183ceb27b75112c0f4f4df415febe4f103814c52b2af3e44b670c7c6c148b9fd47ad0f736bbe71f5aea6622c4ceee95e014fe9f21192b0500b55aac2bd05b104036339aa2dc26b142a3d9eba0894d21dc55a870c0e3ca511a81792ec302e8ee966f7a38f83ca6ed1966e883cf8b331c1c1d1b3d3475a6b45f648f82f1618b417c390d5042e7d715ead6ca274d32dee63ddf9d3dfd4442dc485e81114a67d980662f1e183a7628ef0ba57f0da772e86bc25d33cd0fe7b1cbf0f7b4d87064fe6f5b180f5fb80c4f42652946e3c63bb6a2010c92c8f94769fada742ec06f195c8f358dd0e1a71079611328245fed94685f1d249e5baad959bc4aa5786bf7d913e9a5d991fe66fa4c74cb0a64c6a8ea9a22e7581a5d2effb09ad091a33b8fbb9cd35b9fda6c0810d30abb40d0b59644f6bfec229a8d8125318cd327ddc612b91f6eb6e0c44b90405b4a5c6ba381a1d2563889213820af35e7709a09d9365036974d88ac5a6d9ad497719761852e8d36cf38d1af24d5468495fe82ac761eb1fc34684e3f03190cb152d2cf722e174788a9e81cc035fa87815ec50b37c5cbae4b6b530dc09e2e950e4dec6c373d0d3888df7ff254d161340652513284e223f7f31e134b98f0c9b375f4e6128abfd82ca27bcdd63596804905ee3ca3549b4f477111318cee1a211da58499a372aff9a15ec480cb4bf23c12e40438b28096c4a6089eba9a34e5eacb92acb7cb06d06e212c1e096054b5abc35287f24e6fe824155f5d761bc2957e19ed9228cbe7ab5f9b45876171dba570f630b9ad8147c881e76d993f2eef9c657398675ee64bf7f794ba652ac89337344d7282610127e822e614190e1e1058c6113db6848aae74b446f60d5aa921e387b2730eea1d5401a792ee737a54cafedcd4797aaf1bb9801be38fb9705f4caff6fbbe8a49e61aadabbe3ddd204e0be7cd709adaf4e7a39c9dfbdf0ca6a18965d3e487805092d4405fce021769356268c027339aa13af845de818ab67d29cd8160b06f864b2fe56ec995c485d2ab6d06fd89f6d77122f0d4634afce8728a4105b716b404f0082d9e272189ed0cd3c39d4b8a8e1c8d508fd3979c760bb1af952d80335405470247623e8ef606abc802ffe064a0d04d143490f19ccdc49a025a8e12bd0c4c176c78774c5367b39c382edff7153115b759db77c22cbfb71ef5f0bf3260919fdb3e04d43553bf7328df222f4a8d9add5f79e6c515ee56476353a4e602a32269bc333bbf864c4a1b78c3b29572c69d7a48f7b34018e92c890e5a8de78baf1e355850f4c6629d663411aacc6629a6052d6e0860eb289ae3c29d9fc2d903270fd3edb5704cde42d910cb7a8e732f6b2f7500c05411aa840255fe0fb53140ca0ff0b3128f5fba23194ca517000696eb09a1f931dd67f47039ed0297a258506847020e90b9897cb21a16465c0fb5c586e5cd2155a8e439652fd11e8423075c8fff6edce5dd8e6cbd8ff77361d3844909403cc1753c0ee649d74a5f083bb76de10ac5159df808a711946140a27d31155cde22894bebdfe337bd107b398715bcdf46ca98e4e91bb4feb1f05c231af8bcdf4abaec5bc60da7b4c39129a8a490e89ea483b148c4f93cc64b3d108b6a7919cde2bc80c4fe7cc718721885771089f0b5f61e64d85d13482aa6816c8799acbbce0989ee5c316d5e37c8e7049a9c4c389d1f6782a2eddf6b94eff6e8d5e571a3d10a6198621bc257020243e17df0c3e8736fc7d447fa7489ab0efb3e8cf827b7b41b0f602df4803ee25fbf91a63d4c3c04c099a6b441ff320bf4b595f40fd8db27ddf6fdb0063fb5797a903e1aefbe6bfb50b938da999a59551c37a06dbdcb3b718cb82bee21c602f2b05b9436f8a22ed08aad7d6130992ca82cedf07fb4daa7d0e560a6e5fa3547b8f7f940bf6df7b579150133e983a13900a4ffe6a6c3cf8b4a14100015f41ef58680b05c1ba4f505fd4e6ab694303742857833d7833d91cde5c162bcf71cd12884bf068834f5baf1f8cb87ac765d957406c17a39d1525e45b7c700d50aa532328aa96fc3fc1af6afcea4ada2184bc222be9d5e71000d7e3b5f539d1b9487b6b70d545915b2c7411325e04ea28698aed88f4d665ccaaf683cf077a98d2bc5e5e4ebe12654130a3930d3a96a9979693dd258417d55e47b93ea1d792f6cd75d43f5437366f4826ae7341ee5427f620da5145cc2faad0cba9511e06c09eb3d0b4c8840f794d8d9408b08b8c8db800f78eeeafc3f4fedeb94a08823d2b9dd6d46219d5ee3d83dc7a7473e0c0b3e5a5fa4ab1b8aaed5408a8a7cb166f45b2c960c682a1df236feacc59ec7dc1aac347401c8d8869885948315765bb9fe5972185c3ab61e02f23a86768b3c13a19b57679179e8dacc8e6b10ec77378825c07ff3209c5073d2afe24487ba6b545c9f4cdab61c4186309bd2d08d009f20588f5a53f119e86ee1653045efc8cd9755a28a6f08c22fae1e007359610d72e952696021bc0b17f9debed79aa9270f4d1cde0c5d6bf8514b6391237469545f1e916d6650bf70f7d9bcc8bc9785b516a658b4ebf66e0b7814729568aa3a596720b0796025763cf00d0d8d3e6f0111d481a07fc40321b7f8832a96693d6ba9c2ac703154c0a6aedc14b0c4f05623f70d581702f81303dcd1ffd1e20087507585963352447fbab5c073b9b0a47fe84c8bd7557774151865f35f69d10b03cc195adf323115845d7f9b8c73f24365c6112c509aa89d965d53da42e6c8cacac1ba17b54b803f252491660fcdbf4134e673fd395ad44b4e0969cc8b5229bf913d9cc19c5375df3408589d6ae0acd6763a93b08d96cd) (by decide +kernel)

private def box12 : ℕ × ℕ := (0x60e000005d000000183800000c1c0000245400000000000032600000000000002454000,0x64c0000060e000002454000018380000307000000c1c0000345000000c1c00003070000)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma ok12 : Closed box12.1 box12.2 :=
  closed (t := decode 0x10f721351f214027c801bd66018dc2438447439f905cfc23580fc3994146d7cc9ea9334d431da4b67d2cd36c165d836d3f9ab0ef31bef124c0a5a835b5887429d037e4eef3709b7a9ce11b6ac621940510957022a0f3f1d56efac19447e3335074863dad27f02ee1ea8a4d58aa7b3fae34cfe77b95b3c2f2d9dda94830e30e964313ac22cb17fc5d2e548d47237b4d5de617e8e5a10bc49b0696cd4d6486b7396e84b4538da3b7ccd3cdc23db7b2e3cd209a773e2649ff177d6f968c94395c57e2a01c9b221ee172671b5e4392a5937ab79be9a82d9a8fdcefc3d275f30ae3264b549cd566b23426e1ac5361ae5456dc68d73a92e81cbef9a0e9ce5069c0999b89e0e97fe615e129bc7dff7a4002bbc207b2be9ba5f724a312665c5eca0782766f169e37e051d7d59aadbd608ff964a46c2fb46430d78e68d00240b9ba8f31a3a04877e3b3cda8eb095f2d44fea016b2b15a619be90ea06f4fcafa6bed5ebb0280ac50b9be0ca1c2607287ac426411d3e9ce07ef7771ac4804bc89e0f872a204bd91c52d6af189295de889af41a9440b8ca8f265a6831f265bda1b4b3ab1d31cf606ad521ec87055d44cec62d5b2273f80dd969b3db03d5b5e9ff2d1c5f6d1c2ae8ed7e165edcdf8d2b4f66c7d9d8e2a29bdefadd5c7050a696667220452efbb25a25940a3312f2a7ab0121ddab43e8cded593304cb92ed101f340a493c58d054d82a2247bc11b3d3ce5417688fac4e2673a86e30b12fb073d27eb08e6b6353473c89100d0a260495ac5489b467c219759623bfe4cdc8683163dde8d131419990dc387dd75da01f8ced73fbb6ffd83b35e0a6eb3e18817e852b3b423aa64439bb835b7383659cfdc47004a14c9199497643283306d388918a6d6ebcd55e90a3fe37a852860acb3d117c967064445e3105028a9c8cf18c15a9e8813bbc3625650b7faee2e26e54cb6088f36c552f717b79435aa36c1ed3ca6a4459f4dd60cd0c48f4356cc8b0f6563b3d3b103b5d4426a037b131ecf4207a7c5aa14d00bada86215307d524ad04a3e6ead32e9b3641d87b90048e421be9c344e74d3a883afe4ae46fcd7c8b25be7bec7dce57d2a39f84353f275b5a552943a5bc9a2ce8c97b021d897d780ba00e5e8aca54d87f171e69c1bcabab7eaf18d8d4e986eac4805c08dba26981c6d3df8cd95f10d232624691c75bc1d531523bf6c597e9ff6697441924ae555182682ef6a0a99c98f5a55543497106d67d3ae66e8bc070be3732f8603f553be589c893e729022bbe862e5bfadba4ab852bb988f4ed1bd0f8b602764c78768612149da0cc2468bb2b2887f13c5c0e0976684f01b97da58742e7f2f220499f0f1be26621fc3f4e3b1397a1d956b69e3022de66c74bd7f739f2d2d49ba681cc07928056db649ef152e6c847f3c3b61a02f3e129957f7892a2652ed60c1d8c619ea3e6f1a1d558151a870f5820d798942471700146c80662d1a5d019da72f87847cd6beab6492d2a7b240d48fdb0806ea732612199d015cd57100deef72bfaa0d84b7a2a9b143ca6b2933670896b7dee462126d1aaa6659d1e8acaa2503c142a799227ba2f105f0bf96c75c9af128079420ed62bcbef20e0ca18e70fb5e1b8d9d0d99d364d85da92fcb26e2ce2a825d2345e82175b43eab7b21bd547771e10a5639d107c1335df3cf7629a5145ff5ad0e485e6a1dbdefda933173d9ae1afec8ade00cb62983012d5e375a46c08af981606c9a3ede05a44cf833bc6365fcaef3e467c2d81a282bac709d329b4e4ccfde1ae6278b4a000705a70865ca07e678673e9b75727a40980b923993b25bba5a950ca1a90c457f79339c61c96af34b29a0a9e80971db368cc396875e47b416f00c9ff57d1ca0ab9c42bbc5ba41c1630dcf93cb302b01fe8caf6c8f068f65a2012f359621c59af50a8e31de663fd8532dd75d68d6760be6ce6c9c5531cc738b5ae79390912b31fa254de886d5ce29d202d81b1c5899efdfa0d4c29528b96bdf94c43c4df7f77d7cdc2ffa1d586ca2269663b928152662b31a21ce71733db5685f73d6a3552b85555be6d2fff7a05fa32f295995cc36057ce72d7cd12eb9912e5599c34a4389a42651f1e9d3e6bd02b26c322ff560e451ee4c42237ff20728dbbf9c20485d484ec67f9c84cba2699bd1ff52acf23d381e01fd74131a45dd135a8a00b215002d5dfb39e97f67bd576dd090a3098cc79f75072230d5df27e239c8124eddafebf61042ccedbeaf553df662392ae25a9240eb8900e8ac7bf65fa798ef2dca62bb9c16df76d2262a0048e3c433769161eca233a94cbebf44567724e32270106f3504144ce191b8af4963002dca9fb1c4a95f1f2618aae2bac2dd0cd3fda0e71c3ffb307eac83bb3d339ad9417b7ddcc3240cd54043b30b4b50c1d3d4c4e339622abc596d763b9200d68691e1510f56e2ba546cc1b78cc5340fe800800f75a2a845afe2b1616e15f82b4098740cbd264e87dde921fde0fcbb4e20f77432d46287abb8b038e95c6bf2595b0a3658aa105f11b80cae6f0efaae39cbf12f404c8d6c016e097f33141d5e16d206dc1fa9f128922e4521472731ab4d5d8d56d7134bbb527462e785a2569e4b76b547de675295c88de50046c0d1dd45576f8d93abb240a0f12007a8257931e3a12cf619b8bf627b87b6b2ae76c051dbc8527511136c69957fa3b6e3f87a973d7c3e80e2bbb0c79b3bdab0c73f1f94dae5e179bb1d51c8a20401315b80f45be09c2dd82a4c3615b35fe42ac6ac795fcc107b5db36c8e0456f0ed8173768f9d9c171cfcfc63aae7d224b4b692cd8d1ca024dfb35da7e8e5668ca6189620313418381128f58f8cb7f2d21df8293d2d96f3ebf41b13c40d2f79545ce6ce38238a85c9f76a8f903ec784c48870c4125d8f43d5b7cd7bc4ce5e087f2376b3eed4ac06d763a7a89ceb98c1a24e95482fab2d1cc80b0b1449418bdaa875081bd2457f6ccf1efd34293d74b08d8344d5a5d30b38d5752e485258898275cbfc1b67ca780eaf49372bab35db1337a688fc034a1211d1fae3b1c33ff74a6ba964c649b053173f1736bb5d0c949f14b3f71dabc42b31c0fb91708471018b43f1f7b950d2b0612dc8cf3ed2eacfd50eb4c89319c7f1eaf94dacba6865a128d9cfa98367f2f8ed76697f8b119c21881845a6653e79fc40fc1b59fec834678164ebdc4f577ad8f55a2f7554cd05547485459c6951ae1a292514d7a4237b00bf7362ac965432f90a7b6b4fdc7f4c3bb1de6cdcf0bcb5499d2355ac8c8ba0693c9687a73f4c2b375277fbd2bb5b427aa0b5a34e7a8312d62f8d3928043f019d97c7105abd4640ba716874c87677fbea86aa7a76a24ef4a8c6928582611335e6310015f0618b3aa1de5dfff21b0964a4855a0a0de3a78a82ca26183ecf905fd677d6f02220fdfcd6a25dc2692253fa94118515a5e43f27a70c13469af5c14dcfb191854f86e2e7590dffec7c168e1d2d8dfaac0867079c7bf8db413c6e2f4966eb2048aaf04586fd0109dc3fba3d3a36bfe0b3b85384265c19731fcae9124d63d060d6e7db748a55e8a5b5c75bb14776e7d4d0df4b8cfec43c37380ec927dd2889b4225dfaad68e8fc8255b74a3dd963d015526edd06834cf3144a58ea4384ccf77afec9185102fe87f4b5ca7e94bd0ab23ca3d1cdad13de4417c2e1d9bdd98ce23832a98e41271e4790dadcc9924c8256b0eaf581d9f0ce140906dda2e9decb51b27323980901e9fd6009d6e68ecc88c83f1a1bc30548509f2db3d2badad4c26dae5b6a5a260fd7ecdd6febd594bed99dde17c5011d24343320b2a5acc6b88efcf0a671a51d6bcef607e94c1a176f0bbd58cc20fb9fd228d2d88030a74d47b86f61390afeb42bc613e8621851ad1621a259ce17216ee04fce1a2387a331eb2e35459f2ad815dbfebd3ee05ca949026dc2c6dbaa54852d34014c50154e5c659b38d214fc41eb7dabbfd6327274628a3f0ad85dccf577c5d81c834b85f7d9299c791d2aad23f789f2061f68fa0112ad13692f521c12641b38ad80fa15954fa7f16eb107bc3fa6078e77ac3e117e3ed916cd3765c65c1f7738e351fcfc44f1933ae2e553d02a6b8a095efad598081477d3ffb71db52edf15395fdb255df443a95e40927100ccd7c4c43d0a16756e8f30e23125b5b142687b1e1ae49e156e2fa95889b1898d1be64a788243aa7b357cd9a175d4c9a427d66da46b91a518e3edcbc9b94677e864c3c06576c031f13a5ae4484b2fa5ccac3266631029ac8c01ad99b6bb5728fddbf5baf205ffab170509fb4e9e5cb4153b6856e5264596aa121917c298b8674c179c5288667386363fd13e43961deda7d99a068d58aa97b85289ce99a31ab4ce3f19121dd5ce804becd5334eb5651e41097c98bd61eda0274e07eb7e71c91698bca22411180dd389bb6b1fed91451f8e06ff6612ec24286940b988830208b0e4b5d872250ac5a1b99518327917c2926cc77cbabd368a531917e001dbf561b38dbea1e4aaa254c3891f02b7bea5ad04e82db3070e38efee6fe194ee07eb0c36614fa771b02c76d91121f3f8271b520c9d68f3edc512abff58ed49227eeb42bcdd037a09de679e59ac82d620df51d2f6b8ad609ee411e3e00900ce9d1be2142e486c7326cd1488bce14393237fd58bed68f2214c1ba7bb262d73f41ca21145fa29ce1c436087b4b6111bf142d05cb48a1b092821b32fd6ef8544c480d6ea69f58c149b0469d1f1db40ccb600b7ae4ca8e9ede54d4e376d9cf902c422d94f89adbe457838e38890d5d386a32cfbfbea466561885f42aa7793e7b533ddae18647371b628b4d71db7bce64bea0049c8752f41d07ce865856c8effa766f9fefb942bc754dc1e1b668942bc3cc3d9c2324e2d4ac35bac0f40ffa6a12a76ddd3032db05b92d7db8aac97f10df4f4ec3cb00f038734772248383c6d7d4cfb3759adffd2a3f9451eca1e69331ee9ca43e645a16a5b1aa440482dce7ba1c2dc27c5ef89158ecd69cc4594fbd7f788147518dbfed1c55f09482634f85fe47e9cfae149e724981b71086a70a3e778e54319f83d29d8892cda2d9849f8afa646bebd5e0570910e5bbdd687f1cf75b73835a0c4b961516380085d03091230af609112bf898715f9c8cf608cee6b9d71f35df1852451f7a37a061cd29623ee1dca7482af97d402d6f0cb4d6ddd063c5a1ab4b5ebc923f930d9fb96ee8140b6b8ed4531c3d9b8d80fdddc77902cb0f6e11f7ef25ce3f7be6372cdacb48d695291cc994ca1fea65333517c09d3b978048b8706e2eca94eeb83ba462c01ecede1afe05cf99871ca82149204154a913258a076a4218de11bece95b23525ba0ab3df97c2803895d358cc30591a1f5e02779f8835eb94e901553aa2a54d6d1fc63c71557cfb962208552f488dec95800b615ae9ce477c1309f6e421ea49711e4eec0677dc0bf03764b888a92f4207d6a36b6837a3ad9927931140463ee3c8153dd18cabe243de2ecc175e06f76c0d4dabc18554d7fb6b3d8ad46979762acda1115bf4a0fa84892c5a76a13e6aaebff3269abd4156f42a49fa25f75fe28256af0301983ae9cd3f400270417e31805919566fcb5dfe7dc239db5529191d0ad3b93ef0753d01e6d69094d059eb2037b50bd459a78035cd5d7bc3b0eb5d660ceb0774e43afb9d748f5428051a352cdd7e6fbbe97019212f0893c01c2b47b5ad41687fa77c5b148801333e1c0431f49517aa452c58999a012c6003bd5abb9d078f2c175ccbadb88d9501b9a2fb82aaa922b559fd80dde45ecf7cc7fd1b8df7aea45468837c981307a011c00eed38522fb76de47ba3bad4dc35db571d4f78814766a1f024c33db8d3cc0dbb161b5bacc11bd72d8faf77052430f922724a5c1126763d84878bac563910f3ddf9ce7ad19d00740a2ffe5475b01cd1363c71cc9e5ebcef657499379dbadbec07046bb140387ad9c2210b3c2d0d91f9a61633000ebb20d2b7caa99978258c2cb3ecc0a9054a4fe57d5930f467b71c70ba2e30fd2a5027f844fb6850c16990d65e25b251143c9ab4c7a6f2795e9ed22a28f030a1626081905a5049cf90bfb74f494e9a8a5059f0d42d68e1a4532873416859be33859770a0fb193e418e8c7ff6208e90386357e0c12dcd2281b28b583e2c176e6c889172897b60f74f0989126426f25a47d8a498c2533f05362a8d64366b79711e9947b94ece9f7174d21e4eb64edfd11b277510302454dc5de176a71b31a60d3e1a6ebb4c905b56cf1579e4b29fb1674a32b1b79a99c4b71fa633b50f9fc80faa85d9c347fc89f7e9798fbcaa3ded3721f31777166c472db4e7ee73c663b763bb3fa99d4410b5b3a6864ee82aa7f93d7bfc0d3b481436faf67c25b4955ad21d4a1aa871cb4602ee9a3ffa87df04eb25e07a939c2da2c434b5c20b187078d4e0c5dc974923bff480a7e83b38044a2c02e047079bf8b4532cfbcea646a5ba2d2474212c4a8ec7f90dcf2636339afb7d140d414064cb69322d77fdbad629667181d815bdf4d8d5538fcad08fe0be6c7f6d6da79969ade66150c826c6b799e2730adea09214e3aeb610bd07bb34b374386226dc5a13b9f130285a71fdf89b1ee20f7df3a5c0bc77403b3574835c3a5731bdc79ce060553e959ffa120377955872c21035b9a559cb4384d1c6d0fd55dfee3b9f2f7a0bf0900d789d09ed6f10c0138c6ec707d8879e313aa99da5e6eac8fb167ad236b70055df8feea0dd9d04cd54b7e0fe80fbc6c34e9e4f04df212fb684d44bb18e1c9b1cf7fd96a8f6c5a1be14b01ed8af05d6d0c36247681c49c5ae2d3ee1169b11a0b930f6ce793f2c095b54a1d21cb0f4cbd0c248cffd1a4766a241899063a2ef4d6ed6a274baad9a51a3dbe0591bcbd37238e68f77eb26f4efae46395645604f7e61253f217243f73181c446e34b77dfb93d4378afe449bfc5b34a65aefdaa6d8bd4eebdf9a28af5a8d5eaffe1a3a24cb4fa320d8fae37f0c3a0c248db2cf541a2dcb0076dca7b8316881b89edcb484cb6b1fb232f911babd05e2ed03b4fe1b5999c095d96bd3eb181a6e857a03e40c0e37aba20a7276472c1003b0c) (by decide +kernel)

private def box13 : ℕ × ℕ := (0x60e000005d000000245400000c1c0000245400000000000032600000000000002454000,0x64c0000060e000003070000018380000307000000c1c0000345000000c1c00003070000)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma ok13 : Closed box13.1 box13.2 :=
  closed (t := decode 0x6173941d3c6d8da8304e6900e3d1b1ff5e919e8d9bc25cec50358bd313b7fc37df3d062a171588e4f1f097bb2fb51b9e93f64d0b8bf0f84bf17092536990d9173727d75535c558f3b721c2aac79653ae0787fad1d71ffac5ec309496c36eeef7c99b12b727707e65ee3bcb0adb52e08dd819feae5866c38c4f6ff7e8dcc7af66cccbc7cb1799dfe5f6f5cec51c56493d58a56a1587235c83f4e5b2e2a2af3c65768abf246ed1451f5421c00e7c48b54b874e24f1154ba6300ed4d42a51a274e387c6933bed7a102e88e646a08209f7cc2c20a81988fa5b5080174765f2df15dce6e30b087850213b077f12e5d1b750da5e77775b3925b2ef65ec34cf20169b39ee33dcb25a627495aadc1a1c50523b1e626aac9e515ac14aa102af1780a09bfaf8bd9b1b00ecf7d3c789f02798a4fa71057291cc3d7583cbf189a1a980ea0bfb1a23a95102e491cc8295e31079676f1ec7177dfe74bcea985f803d7f68997367c90638953765d76344e591b1188b46a6e1f5f9c6ae4c233c3350a2fc2f570c3f9419b623c66428fb05c954f67e7e71239ef30ab068d78eb1b82c5f952b1570c29a36253fecc0202da4d8248fa84cc9d5c1d99893c806fe6003465b62de06ec1a3f226013213b524f8809cfa2b096c964be1d7b678b8e9ef648e76566c0d414b5b401e68671413dc19662dc9ac1199d24f1ddcf72b4b13523ac87939df1278928198e3f45eea658c3841d3b607d61621ae76a14405ecbf5faf1556ad47484e021ae1e8039d9c7a1c26023c7342dfcdc7230cef183c93b8e48c1d2454b22d2cf6c6e0647a4eac1c142fd6b6dcaecab9cea5001eec36d814c000aa310b3eec10af053f9d10ddb60e506ed1ec6ee655bf0b472b04b78d3f8f0a1f82a64a03245d795bdf9602232365044b626dafede0ef582521f43ea40d4ed89b17ed15a4e22981868763fa84cfceda4ead20c19093e441d990bf6ae1d0231f218d2f94581f0fdcd64ee487ccf9c2304f7591f4f7b8f8c6d7a5d2bb1dddc54e0c3473d779527766cd9bae0403afb8b8365883f1deabf3f004a914577b2b2ded05a2b377541b2a30efa0419cd1f6fca9a9fd3800f4c9885197fb331b6e1493f33281e862ec9db5e19cfd7e664736589a0fa0f372b9b34e9acffde868910ae9504fe461655e5a09e6c77589701a041654b4805dd5441066bd993bd00c8be1632bfd73b914457b046f72ce4d7bb26a14384aef83f3fd54b50367507cc9281c2d9fca7c3963181a8f032cd8d059a3424c2f3a2ee5b08d4bb9ddc1fd505a1621e488a515bf8980351a778b7bcfa9bd31b2cc7fbb8ba8dbc344754e418477b0cb7da236e5fcd2b04f3586f0980dd1e2f0716fa3ed04a980115ce39074555ce867c225eaf17d1444f9bffe70b74abd8c2a0f753e37a613fa9718ba88102569c0c5ad73372fe2613c4e7451adfb406bc3faedcf18c93ff262aa6dd0fc568fb609260661fbdcfb87b28ef21f325f58fce4af21912b38e2013745e2c0466f43e645c63977b0fd3842a16d0ca1625eb947ac093af7c9f4b31fb1622cc3bbbfbb0e0c02a58f3a1883f3d11a2f02c83a8616e3c807d93de4f387b72bcc8ec1ff5192a1071b0be9e424c34652dfa7fb13ff490fc0991ad3c881cdc9ddb86c80ea9e8e25d02ce3858cf6b8a48be19af4cd13297770521921157af9c51fbcf6b89870c7c3786d716e4f450c269c7dd295c2acf0fd4eff11db5a7b947b2759bfd9ee98068a8eacd76619701d6d2f8bff55ea6d12c807f9d5f9e142031ede59c6d60f0df4dbb7ce2ad91e708011a72fd433ee5a26dc774bb2ddb3add2e95c452cea5aaccbd09e50b50644ac16539834bbbfe33f26615ec4bbaa4050b60da6045c14cea0883fb6fef1554a4bec0e5945d8e5c30273b826daffb8bd73e470f999f3e728f5e3debd5e9f4cb33328cd625486b6bd8ecaa09feb7b418ca1813eb44f43ffe8eb816b6f0ce189041cea3c4f5762721eb00d59c9024c9ab74acf3c39fe151a674e4756316c6d171ffcdf0eef07b454e42a7974309e4e11c3d3cd6ecaa198e84547b6eda9b17) (by decide +kernel)

private def box14 : ℕ × ℕ := (0x60e000005d0000001838000000000000183800000c1c000032600000000000002454000,0x64c0000060e0000030700000183800003070000018380000345000000c1c00003070000)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma ok14 : Closed box14.1 box14.2 :=
  closed (t := decode 0x5c89bb5f3fce3cf7c3527c0e33207163f6ec355a364c135f484e0ca36b3737a9bc1ba535e7f07dfda14d56c465b1d71e06ab7ec5221716f03bdf175b7db480c95a381d5020910f41f0a167206857ac548c9b580a6d8a78af685b121a005b31c0e593264cdd35eca5ac18301d60cb60f2ef7555e6b549c602e1bcdab979a334721278096faa0065fe56cabe8659636f5390f836ee80aeaaaa04559e90397d6fcc3f4052f252144d39a525100a6afca33870b49116a683f8b7c63fe69ce02190bca38e26cf67cdef6b895e9631309565eaa43d430360ae485c39a411b90a6d98b9532de0e41c0926458aee3dc64fb5b6ee4b0eb49d8a208487a01460dfc7c4e5854e7e2d5c1e679637c13cb33d808f4918f10af930fbff810a4c4d2435cdfe18e443554cbe1be2879aaa1672252004abe64ae04f3be33855ca989b8e3822178e0a6d2f9d39c7e3d7c1bbaa6d87c1e195ba187479ecbdb481f1da73d522841cf674863d806ae7df297002dca96f31f8c302d365ea8583d8e1eda53e03c62b74db8974fa0a5ca1d8f8336eef2991829c7940f1a6058238a54f323c128030197d707248ba1851b5ec43fe80f346ca992648033a9985349cfd762068097903b2a3664ff61d21593d28bed74dd3328861eea9b4731f099b801d04ce9de6e78fea600bc197a6d9f6123e03450ef20c779c1b1723b061386527aa931fb613dd22fca3f233859d5dcae33ec1a216b0dc60178f121de2e2ccaaf61897a1c4465572c235fc2c9212d9baf7790810221c2711bfb1546133aa16ae45172ca52ffeb61276cdd9216549238de89318aafec7476c526fa4065d21bdb4efb7a7170f593c63e56e9743895784ae33de99ee74fb9115b693a806df8e4050b412e322f0dfee6bfa005c705822563ced22544517544a7db2790b4bf9c4ebed3217deb207e4027fc61adbf4b5c97c32b02e52f80dd7f2f7796ca45de841fc99adbce46aec046530d23aa241ada76c4861eb5b460a46263199e67695771ac9147ff92ca710fcb9ba5f85d4bc8c8024f3e1aa685c6569211342ff4598eba3d8e765daeeb059c8c6b9ce8e46cd59e67974a615719e2f2a5347f9fc4f9f64869a318d4fa84f3417aba9e6aa0626c7b4cd5fbc50a34bb63e5cecc9ffcadf2c55ad9612434c19629dbae40c9bc5570f06081da413cda7d0c949b98b5436c1890a258e06d8364240c32cfc6fb03a3e02ddb69803cfe45c63ab8d24cdd5c9333458a5c9719a4015618c8c8902f1dd1342950443058b798c89c21ca855b5895ea9b28affecd741a20d74d44cd9935074afc198c78ddf1f02cf99c4b6919be6aff0e52261e9013598404b3514e2dccf6922c9ac97641f259acbb90e530482741a6107d85ddd3d1b9bc642e339ac32a041110a15e2254472a6e1a0220b6ba87502ee09183c1f9d6a5cb7025f433170af2b0fe48da93f779b379fd613a9da76cea07da7113143cb70316b6bbbd318d422cd91c8491f9f4daa5c0d315f58402a48b86014b9d7191b9e07efec3caef4576f2ff3bc97d70dab0c2813a775b9f96a965bbc9361903472369e69106edac07ce41016341114151dd4b3db5d6e1a691b21859180839aba6f750345a236a3e9b2ee284e52bb057d39e39b5fd501cf0984311c7f7376673a9f08a5c33c8149817a1fbc947aea89be596bb7f5a895f091b6ee39a2b510ced0728a9539eefc17585197cecca55e523b2e0f199a3cdb9c36d070bb7ad74b094dce472e695e32416691e8715bd76a762eb182a1367405fb5f71a204a42360e214e56228fb72237963c314f8b9d62e3891a816c70e7f1b9761c20da4f06a44b09af2220768ca4ed23c54a58b18c1af5b523a2aad5cf6c1113549058399c35e58f8cc79719cc869a21122386c3c4285d5b25ea8889fd207d6f8ecc872436d1fc6dfafc59f69a9364f67826eb6f1fb26e069d9f18b03508410a02a2c1ea800724456c02fbccc78d95792fe350f53eed8c76d144746bb0434079408641af49316037aad1eceb4cd18130af0088a5a9f3b011aca16c724735fc2c7b9f7179ea228feef5f27f8693d09c0061dd1df94e2d8c9c514e36b5691f1306108c9586dcd721de7f6688618ec8231b6f7c8225fcd57e4bd8b17e02eeb7c5ab20a4401de0bf89b9a310b6977639b518ff9795fdb8e7220c4c6e20f39ed8ffc1977199ef16bdbff11569360c8078dd22068163e53faa956785bf1e4be5d39df5a78ed6a745592e8c292e202b5a615a9dca73dbaee4181b02eb2390b8ce6968d949d9285150fa81a19e3f689e3b58de6a7661a7e38bb22a37885128c6b5a3e62b23af64cb51f62f195d7d19899bd8ea51db4c8ff59ececd974627b686b4bb6dce4b269bfbb23179edfc32f7c23bb6648aadb82c0bbab2b8e11f537f66de9159421eef6affbad1f32a031b2584bb3561a2cf3005c442fbcbfbc65a9db3edf4d4b935644f072ab6326279444c26d6b6987f33b4e344a1a60494c54678a69288d4d6d5bf2b6dcaa1099dd231d0a3c48584de131f9770dc10bb89608908f144d9a6ca7a6b929aced65f44b49776e9eacad35634190812940e129b3ef1d0c3cf22b2072258d04cfdb7839edd493eb95584bc1fb11f2f21dbb476dda3f4257e612eecc324db8748cac2d8d0caa1ac6974daddbac46bec65f9bfa4c1ccd9ad28882508364b0b7c83d4b277cffde9bd25d86636072b22a79521eb7c954c95a66eff19d0d270b8561d8971e6e4410a520fd704dd949d1d5067f410cba3733624c3791da7ed5e316368eb40789546ab2a5d81554fa1cfed2ad526a77ae5936fb446eda2f86c61d8cf6419ae43392a68a49588c75efa4af7b617df05faafeb541d8dac8bc2a721dcf6a3f29f44d5bb9caf34594237a93f50aeb8188d5ad0c8e820bd51fd348a095ad6e3856ba398c6046e85c079649e0877195c0d41bcd33b572e778e9d934aac7a9bcf48e4f12e38715020496fd2bdbe551ebe7b47309ef0e1afbc82d524a85a14e21409efe6763bb0b73750a74e7314095a087d5bab509063c7ea02d17be092511148aa38fbedf903deb4832f6dc067403599574ad760f0048c2e83eda9bdcb94f5ad6fb1007d1184513be5090b6a63d358e3825880cd26c92da63fd58e15a82e6039f7b8b264533956df7e6b384bad9deb3192a6bddb09a7e4b1880179753401080a4494e5e6f1e54d1b5387fed821d46dc06bf558884b7352a44878653447d9fcfda8307fb8b81d94ec90e4dcf0ecdb318111036af33cc92e2708a88281ddee48685afc8b76c0ec7e6f3ea9f1bbc05afc0e9a99b85d00d3a4680d4f56d3ef8a94842b9dc1423007f8bf997cfcca003ee41d1735324071d52e5dec3d56d33de6b84cd3cbea9aa012f6a0adc801b73a060d173c241659340b9e11045f6c062c003a9b362432bab9dac4830bb978f16981364ab2c5932403e3efef7e84d5cae528ab8c8ae559c2b6c48aeb7c92a89509eef151d138d0d2af1e30f419c7f1293d2bbbbf34cf3ba382e4b38d272d14680e097f2640fdb972eafd2b228aa7c31b04eadf95e34a71cac40be1ffcb7986dab4dc223873855e81037b2d9fcf407ac8750b809661e2daf33d35628320c7340fc194a6a34097cc282eee2eb91cb65b26bf3ad51c608f79afea0e1ce2ec7314da5f86eb50bc921ed749c4b3ee982807460bbad6988b01ebf174cc980f7e996523107c7c709330030b25dd6f987cb5b77fb03469f2533b4efa2aa41a88c970b6bbde652e4a85bdf800f40cd8ef90af68d438d6e12b902c89f029066b94d0066e0986a54a90b118590b66a223cedadef8359eb31fc7f4979aa0feec906b721a02ad04d48eb635d9d7d7050469dcb1ddc3d54a61d4a0c7ac1eb9a4d1bf878076ce399ea4d176c9d1bf315e204484a95ecd23067a35dd003c70829517abb4d5b53050f0cc4b003cd057b58a6abea065b11f3675ee7b17cc171dd90becc845f1dd83f233d7145c2a7fdd10f41adb7b8dfb5f63deca5be522739e8493d8211ca702b57cd695fb9f930fb02ecf364736c92647a5529e3a295ef004463cc77a4688d0adf90d0f1c0b7b71bd14656ea29863d1204782b52600ad66e4aed097faba4f16f0419c9cd19845fa4bb8acc8540e4995b35f5837b99276066bb7acff54484f08b99b89527060704b12b38856c0eed132bda66370d0ad49e91d5257f55591cc7f96411ab365358fd74b023058799d921241ff849b5900209623caec738aa3db9cfba423b9daee428abb3ef16c1ddf213a5da3c61c6223d99a611388c3134bdbc5c2b628fb109e5e9831122713ed52b3d386889bd57ae3e3502b6d1a53d3c9bea7caf8730f4003aa63881dcd7872a0f772a638777bd155aa522d5c50f76ab31f0e5e5fd22df494b740a5e137229106b6521f046314ef91ed2ad3e76709a277149dfd60e5a6ed1e078f5baee62b360e2c70d7e1c144fa23c7a6ef72f8abce8b1e07dc0a3f9be830943fc4915b5ed12e2a57e4df5347829fe47ef24132177ab51beb79c67cc05aeaceed984197fcd5c071891a8286e5eede29966fac451352440e1048c70e2ded1b022ba8dabe82132ac2f365d0cb5da64d4be5d0bda4b54018f8cb8578367d60c02a97d1ab9ae1c4a23d3aef2426921b6d56a6b35ad2650f25a781e38bb1e242aee8e2b1deadca06fbc0468fa6b2b284abbbcdd11052ff61e5479cbadb746fdf173c9a2f322fdd8525902e77604c96e72b7919d120511e1e30bd7437cec429411068eb89bb755d0b277f70263bcc9cbc6416aa258b9c1757c98daf165ea60cc3ad59ce327084dca1d293b1cb0919af84e1c1d269871afc25b8ac05e02d25d5894ab8842ca957b848718bf0203cf81f309e3578cbfa87316dd35a7ff86a3745894c36610bc86c564a7e066b06063a920b790dc3b0f8867d83dcfd1907aec14eaaa89ec21c149778b751328e3b7f526dd7d4b7cfdfe46f1ff597211c96c9e6880e1c74962cfde3a21b667ed92e4ca022c2b6956e06cb66fadf9584cc6ac32fa10d4f8464a174c497da84f1897833a2e8d7162598de32481d8f8f566bc7903dad0bdd4a258ba4bdec1e143e069480c4f74fbac6a45d928b575700deab15428c38d913c670869698dfd2526e3c0ddb4cca1063fae06a863efa5da2b06fd1f9c6d6bda087be54e08b8ed4f016472c662df880f721b8856ebc1c9bbcfcc220e2b0f889189f572e7f93db744cf04169e911e6757dc3dc45d57eb5135ba4ee2d63ca57b127fe4d91b654e778b02d0de0862b582a5b3492e4fb86d3496620b326d6fcd2f542229fe1ee243d5c648f2624fcb04e46c6dd797d82c145974cec31c238bc844d58e1e488dbaaae1bd94c742d0a7ff6b9cc620766d331fd308c331c921b2ba794aa696e05e58204af34384aa1ad6366ab9f4d66eab9debab38768d7447193b43e5c475dcb63a34e9251d7c4066e07216e07afcf953cb11ca54272eb124900e31b6105fbb6e92490a59a45d3c7e763265f5b53335d4cdf06f296d26eef2d8ba3e899c98bf855711cf2b97ae5c13072542059e0c408af14cf4c2a415213070686affc48c7796b8645c9250dd4cf56587c49bc7b705c8aff546d8d4e7cdb6a7fbf5c3e37325787ecd3cb5bc25fe11f065d0fd50be3bdba80c8e68365f7aa1586728bf7aa3fb42f4b0f0150a957a724235c27c5a668489de602cc36d448acf4da922085cf174ade753223122b7dae1e16a64c7d875831bd7089be88103cba17bc131f4c2cfb54b5abaad315b51d9d0255acf0eef196f9f45a78cf1b6c4f34a1c4f00aaa29fc6f15ed3cb4a12dfd603586d9a43e175421654687050f59c167ad6b4aebe6af5abbdb17f336327f6c9b772438075cc013d276589bd93a6dff7a525853ea68b5857768ac1c589985522ab0725c81d3177b2ef57d2dbc0aab58fee7fd499d702bcf59702e7ba5d098738bf8763c33aa20f6f985ab9038c26ef9d71aa31a964fb7a3d735e891a427925adb2e37e93f252c22ac640c6df24d55e7e3587bccc4653ad99d626f6359e4c50df0cdff8e9bf05cf6452524178c6935e50405af94d7da2cdb29591c5999856843f197cdef559ebb514ddeec40386722af19df74273c6cbbb0bbddd95a4c2f49db591951e9052276cb32c1b0c722f3868aa31143284ea8a77b5d69e6b469cedf198bb3f0b47f6a40b8ff6fc7a18975eaa9510e7cd538f10fcd709afaae69b93782cc0810ffd2e00808384c2b90d6c92a87179f520463154c96a06e39286baf732dd0311bd8c70191f4e1c99b25b4933eff340e608a993f28ded0116f0596c937f19ed0694da3741ac4ddd8c3a48fd4ab89908e6951b8f0812c6d3ce51912d120575f0a4c8f5eb4e925c73bc8d1b9c61d4e345e67997afb3cfe5327ef4e3a730fa9300524aeae812dce8f7e22a8bdcffd748615767db98d4fb9451700443e234f9c9ce5ca1c0ade2dfd95af332775aba0ca5e9cfe0ab2fd751da726b7d38cc704aba882a2bbf09d0fcfb218a348c2fc22af6d1fab5234b840b4ba1fafcfdb22e63dfedc6973ad285b2c2a3327e39509b9c932513c09aa226588aa86360ae7d10576a2c2e31f1ccc8047b4584e36a92f69515ee84486a839ac168360925e88f68f8251d5e87fae5678e0fd938bbea6d13eb2e79aeebb4d50b207e2f700d9f47d22ba6a45f8267827bbe29b7d755c38650b1108c42ccadfe95be0c17b589402f548d32172338d99ac8d00ee1eb9c0aee34b01f399b705566db32984f97934ca95c687fafd835387fa89c1b07712a07fe9f443746eb77f51f23b6f8cb8eea61b86388ad3f4491c0cf67d215dfe16b95893fdf9c9f) (by decide +kernel)

private def box15 : ℕ × ℕ := (0x60e000005d00000018380000000000001838000000000000326000000c1c00002454000,0x64c0000060e000003070000018380000307000001838000034500000183800003070000)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma ok15 : Closed box15.1 box15.2 :=
  closed (t := decode 0x38b3cef0e68c6d346b602604103f8c293a25c43d678d61fbc3624d7bbd9f48d39e566d2a18ee11a05057572d44b78029880a9773499a6a364b5349194d4139dcf85ebfa114cca106bde59d6f02f1ace056e04d6ee0e2a1e0d6c9108bbb1070ce3c57d8bc698b98f9eed3e85c959f918e2d86d219a8df3b3b7bca619201d16b98a369cfe2ad7d6c86e83a966e0875ceaea7e49f7d1a79fc3d6745274ace12cdb66a873f2400b8745c151b5c8376148683385088b00b2d406bacf91f8566786d01354cd2b934e5fdd6c10918f20c90027dd1dcbe149459d426972bb70cb564b3d42546420c2bb510fe8ac0f7cb588dfb312b9ef87cab5eaeb5f58de0438f477ba799a54296da536c85fdbbfc6c98f9666624bc364a7010bc926eb6410f6a6c9cdc6fc8bb7ecdf3a726e5de7933b7379abd9387fc68276fe85f1f8c716944e3aef4765ed6320d1ade6e94ce18c30eacf043ba76603013950abbd800d09c6503989d6a485767043274b19334a991ecb5fde85c52ba9518eb4a5921c6188c63a061b03b85d27ffb0cedba7c2b3e5a34e17e15761ca3b90efc28e6a2258cdfa7c3bd2a06f534bd92e26d43875feb71a3722e5dba75fe1a7096038452e2725e4a6fa803773a87df998ce44e9d099416129b40bd5addba6c1deb4f8e05d286990ac7ebcd3b553842a4c740bdbd06415f4277e703e5b4364dc5d6c5cce565fcf9fcef5647d81f3c31fb5e5939f68dd351bc87909b4bdef92cbcda049cbda852378a96724e8c254e70d4377e578bb5004fa035f2fff505d8d0eca4b0eed4a5ab024df0be433994ed3d82418e111c49beef8dc5ca45eb8b939640697f5d6ae70502ad5de3dfce55d588417ba02cb087d92df1ff9498363ecf5bfa7065ed7c9ff06353c940f18cad1d84e02209ef68a0796def9be6065aae15a9e0bb11d46d79e6ae18809f87623eb3d27d87e823a703137adf84046a5da395c9f4d6f430945d6743128db0c06f69065bce3431f0b6b73cb2d0f4d9922d1ad340ba4f7ad66c04b309aaf4c71dc2359c9b587d9919ad7b439eb03860e896bf6e33903e14770aee2823f46bf2a545907c31c45a793beb3e33a440755538a831bfc858cd68ec55b45bcfa4f2957849085d6dc0c883518210eb5d4116aff6f3493178c80aa2fa16adca99a277859f3a71a6a9b5527a331b577dfe03d6c68a556f9ba29c8aba085b414e796de938a47ca61754c9c6c9f258fd5ca686a99365025e3569847fe6afd684b1bb2af679070935dc8d2e90e02c7b28d2abdb5d0656e69b692bdd4195fabec31a4a7e4ab4eecfb56d1aca63fb8009c6959b00100b761669d6eb3e578b79fc1cd3c6495817b57cdb710c8f226b9aea2ae5d36f5f1eb608fbcf5c39f70631482da7687c5194a6eaf7346cc1f75702b764eaff524428b2184441627b802952192ca214f824b83388dcda917921237cda21e8701680bb6ea981b691005ade01525cce8841e65e2126b1b72bfb8a973e36d806001cce064eae9bc7fc4c710293466533458787696c630734d2d0f48a1693f81b43def5fa25c4f56ebadaaf152ca80406d0effea86c7c6efc2238efb6fd7b19790585ea9a4fae56ffdd173f5a57c6c43149cc7bd6a56cfae2074384d5cfd14458e76f30b48b3b055d660409352ccaf35b3df472fb435c2d52bf2b98a5819b09ef4f00cf8bd012a34090afb2eb5fc1238336b4260820aaab673c8d2d8795879775abe27bd8c819a47e57b2b788289e23d9f38c2d35d87c5172e92c1a4b5a9f92cfc0855335598c8af1db73b761cd9c48ae73b66a649b0eb29ed93ceae573431e10a9cbde45fccfeea23e25d287c20abd6e97640ebdcf54eddfbb2998a12ec1d9c606a20c820ba16b43f037089f2586cb311d60a51d551bce1397fdffc4ff079c99ab896c408a8cb81d080199c819021e426e84a38b59e110ab29dc2d3b7a8833a889c73367c5725394132f93d909f4bf094cabc43f4a8600f716947fea632de1e4f1ebe9fafc773cf8f49b51187db3c833cd76aab09966be31fa7b68cd30fe253fe3cdc91e912439024eda0644488832371bb04dffa572d1e93ea28ae7103aa27cd04d6c3c6d54681fb4d9312339458dfc85bf4846a1af2d5f64a487fefaa9da9d69c8af0cecb734854b725c393a507a44aad93527f71757bcb241d08592b6f7d9f008ed597e669a1cfa5c5ed6fb01afe2403b6e5574b697d4f784cbee8bce2c8adfa104a15a55ef5974d421c332494cd38251ba736e12be1d13e4cf543d161aae754302cd47a705ad0f728cbe618674e23c159f5b403c9d3343ab31bab8430a474c9025833d86d5869443c959d6e64a2ba3e0e02990dcded28f3ff124ba6e1c162667b49e557126d73b0b7001b48f8a0915a8758ea03e57f977b36de76d6a2165beb31a40dcdff0df3c341c9c94fd9a4ce7c6f533110c3806a261cc844e27233e0da2ec4c759bdaf12be47acbc83e1df7a6965ae16dd0a2e95d43aa25e7005a65388c85936cbc3fd9935f58bf0b13fde216c873e620b75d592e27df8c6b64ea8c059885a3d89a6fd4c6b1e738fbc57f16e875b1274e8cd40bfc4bd38d9e6a299277704829985aa82d66c638fa676eafcb93fe7a09ddcf1b6fac88db72ac577a62371aba2fb9d1c2634980120b874a9ab250fc49e3c6ecf47874629b9ce043240088cae9c3bd00bf6bd38f6c33149ea8dc1ac20df0040eacbfabd1512200415e635f742b327665a3d8ce43fcb0e3823e95287a964e0344e4aa8aabcb62914a9f3561167101a69aad73a0eeb09d004c476cbdd1146ea1dd9302fcbcc7506ae8dd5aadd382efe0b18e315c1189e90b46eb940bd1b7b3d91ee102cbb2025dacbed7e026bfa38de22c861898838184d484e9ac7ead13dfdbf3ced00a747d3cdbc36437b8e63826ca50b075d312d40e4bb7087de783b70958ad396d0c50680060278e904c630e4162f59ec332cdbe59f42c897cd38ff60ec5b90a9f5a28f72baa42ce5c5290a36e1a39b65afa22f68162b9254011b5f60e36b3619caa75da232c23f3a1197fad6e9265d43e7e3d2237672d8fef092ba0c79e057f84fbe2f8862d3e0479855153f92a0f51973d9dd809685f0f5d1556454d55973fb64781b61de0e99d21819fdbf38d7d830be7256d52379c5630d97703952e631201b1eae0d2d9c10ee42d9d4d10f9a35094bc5228822ef530706188e0812aadc303aa3d87c6d1c6d6051eb80cce709289b7637657ec5f6fedfa31f220c00b91c9f134cb6a599c5b4f80cf8b07f4b1dd483d10adaecb8e5f3862394cc4af28825d4d1e8c0f97102bb6dd753821e746294cad1536da732e981a606c24c2735c32032f726e8459e16ebe4167473979c2809553ee1811f7cd5edd6d4c30067e16cdcbad18fb7d2f1eae75aa0fdf061f23f41c505f072ffa75ffbfed00d03907eeac3e2d6d2345c5250a3d3566c15bc45d684439dacccc55b3a09956b77908dc849b167897b10b67e405cf4594a5947e87c36094834d3158f02a0112855af5d1adc208f6302de701f6adb5188be14a714221a5130db169aee8eb228a8f9dd68131b494eb2fef37ed8fc0ab5c0c6e33bbe0739490c1eb3acc91054ade55411a52e30641adadb0a10bf916754fc3f1966af13f7a6a04d470ae3f4934b758bc07631966875436f17806321a74eba765400b8cb406b61d0d3cc111fa00c3b80a84070af404cf1616190848da46e7a0ec25ecf4611daed2f6f4e801f7d5011374b4f74f12550d1017b465a429dd2ef762578cc4bae311f0cd20d737360306fd10d2fbb998b608ee6cfdf74610e61ad35020c9dfa81c6b5c5740e2994aadebf83f574176f018130aad9ce3f6036990fdf2144f51fad30a0aefd7af5baff70d306e082d9e364d635317895f5a0e002154cab81cedc10343f1c3d1260b2896a7a2e83d25a58fbd7b80710929e75ee4e9cc246d90d837a30e1c4a3d7b25b25874ee033d93e524a2755d5fc4a771be8b07821780d7f9aff64811553a968ee53563850eae8dafc6aead3d35407ed5b56d96bc1a2d727d26fb51d89682e5ca548f143c109ddeee3cb0346af664f7d5ff935e2b7de067215e5ec64908a4ed0dd41613fb165445d3ba9572b6bb454561a7bb6004676692b33aabe286850a950cbe879f225e036ad0266904089875a990cce321c9824d39f53e63b0028b2718a5e75f6e7a59075cb5d38e479a1188cb4b8b8e48402e4ffb76b63d5335cf0a3ce71444ce5ea51141f6f8041df40acb370de239fb10984bffc7de69062f814f5d288db184311e248798fc29a3c9f635d5950b6186010fb08b7e76f210e849b295e089b546d729fdc28936decc5847f2e07fb434e3efdd0f76b74042c6b84d3e8b118d4b83fc1b42b6cc01d9c640c45614fa168fdd79506b35a10e46fe15e41a515eb2d877e4095deebf7df47c0b3596170b92667facbd4624e7cdfec979e5d12f0bbc25eb2f2ae3c3650d15d9583e841bbb943c8bb8ca5b9910e66f582e0518b657ef344f5057aca59cdd20410e530416bff1b126d9239bdea6dbeb40db9bbee264da0e4e69b4988c4ed8b450c1683782f308be318bdfb0d0ff2bf15883a34c8b5d81f764c36cf959a258c2af4ee1e8d9943261bf2d0eee79242eb850c9aa2084d9bbae1b969c2dcde6573117a3d46ea4b911603ae0fb3548210e66e8b6625859317a44ab7eef3dcadc3ef13bda6bdcb1845469265fdbbd44df93adad99970e6553b11a5707ca0a5784da5ad859c20e37dc54c33fa4a7dd761071a1fe8a1c2d3a67d4c99a97b57a1f5c918ad8b677e9c5a2b8f38d34fc6874a9bfebdbdfed781f08273bad93b5f96281e4fa9088e9d84633c36d869db58ed1041dd4757366bf7e68785c7748f56b30ecf481524503b77a40b48f94fb391b6e9e721cd180f465b262c50b3bf964e753fe14b1ffe2c8f0656b0198be76273bc89c1c4af5e5eab7f8a519d67c680a00aabdc35a15e115e674c06b8465737b0f9e20494712d9ad9c8108e21240697619a3520cd7749b30b647390996073daf47e47fa9ac186e1e5736363add3f2042b3ba1ccafc0c97c5092734776635e08b29d134106b68ca64d9641cfbb7368fe6b99f2cb20e4111c435420a578ac556688c9d8a76265d6ff3ca7d51462acd9c5bd16ba68632c6f105b2f03daa60a8a89c2110354cf3e213429d2dd3818c65899883560cf95162ec1e9ab06bd70cf8106e03eb5365f31caf924783647cae1ca1813354fc2da9ad57504780daf81d5214a1c18cb0c8845030885c601c9e71313d0937bd9e8c1b554bec637ec5e6b3fd9992e412079de4a3b4aa876b7a85189a00333c66db6dc63d92726bf2b6870443c2151ff61d1d541e9dbb98d6526a1d9e049b9cef58320abc1c8c8d40400e8c1a36a18a3b64cd06404c69b0a08640f0bf8f31f86370cf0bfac0692424aa65f67960c3777d3e2459e5185aa64a27a02ed3f1167ee2fb51c541a954d90b129ad8aa14e93321f34748ba4675c1dbf15116575d0dc907b8c2f239dc7d7f3d966383ff5aba3d9fff158d98cdb4c41b22da6f613b30788effc8d5a4f966aec752eb8c9e6d09ebec3e698271a56eb2def8e736321deac5d917979eff552a74cb7d0960bf955f1b0aed66dfaefe02bb23c61ea348048710ed60101526db3b2290e58d012a7e9e2045da88e3733f16548fcbdba7304c0478ee19afc6fb8ec51095dbfe88cad1c4a4cc70e785c6d790c1a2d8549d488a726219165cda99deef3a640f1cb45f61b9424f9589f2b97a821f63de8081684be7ca301e1d6339eeef82ac6109905a722a80896259a597ce4f9e93ce71e42e98692abd71e8e257ee5276f7bff27bf50806ea5679f4968d4aa0f7da1054f7d99c2df2cdac6401b04c329769f0515fbd3add31e3bd3b419a6c379397f043e639a47d7933363d103d65f0ad36ea2d35db08dda6fe189e45ace5fb4c2f8bc6399fe747d0daa08c7abf527a8f627ce2b96ffb11bf34ff993bc82560583084fa863bbda98f5f0c4e166020055f47beb34bd19fb7f9648d3b2af0792f0ed83479327c2f90e8735360a2ba270cfb50d46f4c926fe46debef4957d9d6265f79c32166013616092ea7718685e306a2f06f654c7f9087b5a7cb1aa9d6ed518f572c3e80b180a1f686df7fb21ef62c069d71a869d9f8a4d84d484fe3cfa42f69b2e458e7a6a1ccdd547d7b545f1) (by decide +kernel)

private def box16 : ℕ × ℕ := (0x60e000005d0000000000000018380000183800000000000032600000000000001838000,0x64c0000060e000001838000030700000307000001838000034500000183800002454000)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma ok16 : Closed box16.1 box16.2 :=
  closed (t := decode 0x117f115db5f05733f60adf414538783cd27c7f7a38e507f217102bb8ee812fabdb6451ca82cfbdaaf43f83e6078e954de0f4faf3e9df97570800cd330dd4124562a0aa5239a5d6b95ff5a9d9b5e5686fcb1ab29e88b549bbef34c43410a61b24ae71c1160dba4edc43f178958ac459cfe479754e66b92765258cd1d4664bc44ef9f1fbb709a9db711087afc83530829fd4fb3879af35d58b2d11367561ec1fe04e43cde1542bd421d5105296e829b1129944343e057d578a41f9fdb9ebea1e2b373d2c834c371971de621d49013697a57a62bc7cd12a9c585a0fe807b41275042c1364ba23188c557280b29e413ea5ee8544f7cc7450ac4c9acb5a42fcbf7e6104d9487c2ceef2f0c0a2f83784a9a42bb7285502091a521831d4ff81300c4efc5f68ef8cef888b0fca69867b814f5658994d4afe636309c2b0186dfe60de5719be95e04633db6b785bceada102af7e980fa2dc96561b12afa2da3a1886ff18e0b36a5d6ce26e9d7c847f4a7d49f71263f49f8e9326e80639a178c94acaa9f615ddedcf9d107f3b4a4a26247b9d4e248868d7e77bd340570a2729196a776ef71edcdce69bd55bec45fe82b1f27976d29e7583e8889c90b0b4b5fca5d20c5bc85336cacfa7cb8c65e90aed9902f3ef5ed8068c51d96912c7f4f9d0d0b81e949d09e8a0336fe681a245c994ba03bbc08615c91d91672a8e1328d03aba6d3eab0f1cb9db16d671969942c3bea76c8082281543b9a26b43f740a8c9a83091ebc013fd0cc4ef721af421bb294b006664f6ec39c23be89469ac991e2953d038f054dccfff30eaf58534ad7f7ad4a7cddff591575916baeb29f31096d74d45a7e2b0f0056e2e7d626a83311568947f48d333676833e927be751151ac998171bc39e6e0725aef61ae831f9b759d4ffec191a8a21056d498d3394e88cfaa85e0078655f571fb1d2f06aa61bcfb79aa878663d5ed76fe8bae3f666a7bd23bee39a2f6974c7a992cc00f4ba5ba9dfc7bc970fce05b867064fe8b3e00e0759e62aaa2356e472077910095c1dbdbf0a014388639edc802b4dceeaa6eb9836c511f7c1f05e2b61de31da39c1e896cd911febc577bd387fe75f08c6e38d8eb922a01bcc5a5fb86534e42e015592bb5ae49fe99d62693eb86996b02ed763fa5878ccbecc18fbee4ba5eb5b7d462d8dc8c3758e5286eb923231226c1659dc674825e96d72542e0cd9231128692fadf0f7bb427376158e00fb0f1bb3dde0e8f85fbe62f1edf480b6cae85dc60e172cc70416104ff08b0e1f5d9e91fd0b3b0fbe94fcdf624cb29f1806472201ce502e108123235459b2efed0c01e05679638361eb5106dfd87e30ffc3ff2d6741314c8ebaa6365405fe8665037b10d12e17e6a06e4cacd09c8fc834e08e1e75af486f912debed36203073ccfdf5000711c4000f97c07e3bd427eb097e94def2d5514aeff3b9f6e17701f25080b83fb587bd322eae1ef43fa77358f7861fd9a0baf17ef92197c67743db6fd45cab1a0e9aedc31799ed09e4572f5dfd20d5cf8d5bdff79387ca0f58ba97fc3a0179b2a7c4dc47f58489dddff8bc9c1dd49a359fd37cb9fd43314a941cae76d3140d83cc22d9412af5ac2e5dfed2afb1ad6d46c4d5a0c6972c4feb40cc8520763239d2b56c709044c46209d6d18a8d6b83ec72cac858b923ec689ca846431f50da0069e5ed96d0c9e7dcd956d17d7e18e07a18d7517481fa372d88444167dbcc4b8b9f12fc137615de4556236a365067d0555a6bb67c4f14ee28a1defa8c02fbc9e5def11abd2b6e84626d7eef17d2bc3ccde4d39738752a1f41115a77ea7d8a6507635de515de655eaec2bd43808b1b6c8ecb5d61bb4fd7826fb0242a1336c185e1acab044ccaa5e784a0551673053e28c52e52a6033d5626f55a109826257fb2b0873316859584c9cf6d27da157da6f0223ae7679ea23bbcbb84c8eb91fb32e6fa6dfbde63dec178aa30a4ad922bad78ebe8f39de3682c3af909a689ff4217033da971ee02b627711941a58317e5c0c003c79408ef0e1d3e98933b493f1caa9f112ce8ebc3bff7cd385f5fc5c767864def2bf9f479b36b0ab414def05913e095417c116016713423595fc760845e07f0cd25049fe456df1804724e57fb9fdc5820066c18603193702786fd2b264ac6c1d9fd1747afe05e0c861379f1c3c944b1f62c63d39a7e0cae35f1a3d76e07f4867d1a9e95a1f72b7e3b74811365f36ee06299990bd697640071bc8f27abb90af95d15fe414294a269f8c72e1fc8edf9c01f7476dda9ec341230db10932b14c4706e17aa8e38b82fd7c32d70dc6034922475797214d61271038f5c4e7275e088642275544ff84f3c380a365310f97eb78e50e26913ea872e8048eff7fd2c418cc5b3d19fb71a1700ae2f1bf5f64828cfefc12b3ec8dec8e6116986f183e0f1703c3d01deb0a95fc539a35a9e15a31947620be6ca3a4cd8592189e14b65f98d3e3da7a4d982e5f44631dff67389a9c8b97d2c0859b6adeb77434d1962ef48630f554e4bcb0bf054e86dd3b198d553307b292fd25c9a85d37f618bbb252b9dc86876798d9e1fe7d26c94bd277da1eeaf1be26b911dbd975c054d9f154b4c906cc82d5d35dbe9d8e4e0859e75d854496ef65c54ed3506d94ee8562b91f50c9d7b2129279b803f1509dc4d23b85f42c246580bffee5636f3bd818576652afbac81943dcb7426e1a3027867ade694c11dbb6966fa32db9c2b9eb42bcedd2485fc34c386f13ec0628c1556187be104cdd98caaf405714be10490097de36c89977f8bbb6aeab1dc18e28c35f30264ebd8607fd6117873526f3fc9ca47163279dc0173c07b2659ca4b152603816556ce66ca966a9310ab4850fcda8b66587d7bd0614025b914f4eb1c78599219857366fab5e7752fcc72c2aabf9d14964020c9679af870c03b9a59bd75ac73ccba8fd6ad2677bdd6387c25f7841ea34e7902a92ef0a6f00a597ddb17a3909ed5be7314bda29b43d5d6445bb2bb5e7634a2fe1a8627fa57bae87d3a5ab2c9960f3e18f8076778b72e48e2690934ad2a450dc6403eba5b3990d37813128ee697e795e5014ae04fe6eb8ae0718613c0e0120599c7eaaff4d5daac400fb7a469ded5f4eab18e308833f73b696e2e6f46cd37e91a32071f26eb1a5788f212454ad97dcdb842adb791cb04f9a8f78946e0e9293d51760695f10e7ed5de3a305af5a789918539a08f1400734c441f9fb171f9263e243beb121fa4764b776e6fbfaf07ae9d0f8876cf7b014923c3ad23720965057618504fc21de6e98949070412f6e4b9b3a7d4fb568ac72d86b2c24f491c9600a07463369fa1093e88373301c08ea7fd1e7b86c73da2021994c64268e849a21e62a7ad31db13120867d2f47feea5204ef3135c6193ea6af2cefa33dd36decd3baaa41b10f407b9d090d319bd64efb65476720d5f09990e1cd080bd6f7962f2a75e6f0d68896c3f19cef28050b4b9230ae8ed324961ef865443f7ebb356e648484e772a6b077b49667c5881f60cbecb29439c6d1ec5aa598e7758e9b5d40a0e67720e59f868ec5a7578e7bc92777b0e9b20718f86b3f30a6e6ea1bf85ca17a51a1685c3ac446aa07e05941b59323ae089c1ef3ac9bddc821aaab5c8f9afb5564a40547b13dada473fe679648260021659987658936bedfdc2bca11b27130d2a9414e418f9576ab58c0b0c32b7e6b624fedb582f55a715e209a496ab2ff13b1a7253991eea7f2acc90bee80a452abe702a0dd48453172a292db557015c7dfac3558fb2f78eb7e4b588ad8ffe3a4c712e364fe2f7d021dc01d34a1d76455e3eff805a8ece0226731dbd9ee80626a2b3b77d82e73862a7be402b1806808d7b93b0e11c8c148d8320a5981a6d948307c155444831a363a915979b4a880a9b4002882fae4071a55de3f668279d3b89f6438fc2a1afe53b566c214f07717e739161376247d41ce848913166d7125d8eb5346f5a1e98c3ee612ec63365a286f295641eea33b608851d0e3094caa680a6279bec8fd9b3dfbb104f07d38b6eb2088dc0df922de30417cb4e1d86ac7be3eb84acebee49e59b4ff6382db72e2268fa3cdd1d252119d4d9f5a010e867866346a) (by decide +kernel)

private def box17 : ℕ × ℕ := (0x60e000005d0000000000000018380000183800000000000032600000000000002454000,0x64c0000060e000001838000030700000245400000c1c0000345000000c1c00003070000)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma ok17 : Closed box17.1 box17.2 :=
  closed (t := decode 0x268be0d579a7767817227415c148f081d4f616f9a0f15ed99ff94e000a01fbe876af010a30c1e393219f427761c49eefd342b56fe4fafe2f5ce1a056ac9a1267215031a06ecc01541abcdb039767d29dc270dc1a8b42c58394f05ac64d856f6bf853d20e1c2062fe3c157d062c897df120a5abcd29d99afdb90affaf901983a9c967ff9dc9ee235acc36e271c04aba4916c90dbd1604b0893e65452181c916f9557c544c0a3b1343a75818605250ca09847d4ed8bdec97cf1bfb41bdb29ee2638c6fce0f9a340bf0e0be710d26e7499a9fca6bdd3224ceb1b32332deb86d41ad86046b97b9d4b4fc3a44a785732cc45a9e0757db1460e23409c0f3c98cdb02f0676077c25cef7e193975089991248b77c82aa3596ce70b1b0bbd56097129dd277316be035927442bac60bfcdfdd75ad47394debf4a614720e888138830f6f494837298a858b506c32e7a8f4041cc980de04c6f924084c4680e30054872394fa235de26e8b99adcd54999c86cb84e0ff064b1f17d8ba5238b2c8d3a6fa1e12d7e6a1b9d06265ecbe5d38fdb56254c850a8dbb7d119e7bc5398f08448fb7573ca0628654bcd38bee6800f5ecc3f53e448d229527a83acf1ed54e78156c8d84dd0651a9b1bfce60403bc91ca2ba732665a7186cc44f8b227219fc39d6deb879b0eff6e2f8808a1adf9becf04f700f049e4775e722af02c2058809f943bd327c8a950ac1b393b0ea77944171e1be3576de1a02bc065b0be963d72322e6edc9ad9021b01598640e02b4253ee071af3a6c3494eee88dee31e7d64a6ffeec1e0485391ed869cb1c4084ee221a191b1bb6c3b2aa6c8adfb1c13a1cf1c3c46c6d84d41bd7e774ebccdf64ddf5e6353eea02e966be8e21c76b573943637b1b90d16579991dcbacd90ce081fddd346baadfca5fc340f310a0f51251f012ef4617d118ad8fead4927091455273904cf076135b0a473c95dd3f401bcdd0f217be5558301fb474d1a5f2ae1cf62a23f90c9962158d56c539ce18ad05bc3e5a890c3960afb76ed2cffaa7acc6c79d59ac0a457e7b5e664e1dc81a84df4e795b19a431d40e10a07d573e9e366a440d874aa498478b86ebbd06a8f399df83205ef04ad9d9dad8bb9093ae9872a213bd171d6d663b3eda3df650dbe12b7d24029ec89fbc5bb1ef2c165221c35a5811813943439fdd313083a7a971415bcb3cf71b7e57681cd4a40d4cc8dccc7a68bb01d8f4233621429731f057553dd5e107a2d0145a9ec999cc7b37b94e072ae1707111e3fad5bbda70921f391ad8ea2a70ecce7ee51c8e78b11d5b966c9a72e0809e4b9bfa52fb3ed8993c510eddd51340977a5368e07169220b36f913b4f4ea016e3d55bdbdcece5c44ebc5bf56b5d01aff1a17ee914f0162b32d9d660ecdc42cec8dd04fd147adc5ece986e53018ee8da749857f0fbe0c7f21e4f3d22882b53d97a9be185c34583a7312d3b7faad55ce9dcc9ae90330bd5c08942eb45be2df7694df86ecf1a4fa3dad780f2e571fe48e549d317c55a8b7d64d6e9e3651e3a7637a0c72df7b7d2001900b5bccaba269fda390d3a61055d7bcf42284657bca7fbb088baa1fc4685a9b96faf225e9ba3d26a1b3b722f5369d3da86b9b783d785f2d853bfc7fcd848be5e0956b3ff4a436912343d303e5e73f65098d420e57a02615a5e8605347d5288b2b364018fdc4afdc6d3b893fac6d928f62585538bdac1776e66ae70fd8086af2c7ab8cc18dcdd9f3bdb492d9269f3481ed05ed1ed5675d4b805351b72c95974fe1b3c94998d330305d6ad8209398333ae06c297c799d8fed452801c24764c96557d62694fab07f4d508fb40b3136abe81d1fc726aaa945a6cded3dab7b22d0324368d533b3432985ae908a227b3aebd562e4e6f8a677aadee9b9e01a2ec8dd5afea4e47eada1f69727c12a9a583d09aec95c0c1413ebade2dd22e85f2e457e1c046c06b0ac322e870b917a4d2d8508d009e6c5040395706a8bc53337810a6188368a8220252050c0c0aaf09014682396d81916eaf069fd182735ba84777ebffbbcf93614a594d2273c47f243ffc6df42c13c038b095c3c9917714d483a92ad7df08bc5521ac2ee51923b5d7925b9e50eb823556742d73c62ade9e07800dadba6ff1af98a3b809872bb3609c816a5d7de8989d5f1094add90680e45da0daea25b8c183ecdbd4793ad7d477d2e02c1def66c3873e88e686e3f05fbb440f2aee9d68936219a6e6ba42567576444896ad3e120bc0882d3fd9c12a52970f4e5b0a4e2b48ead38908d52450db7244c35ae14e67d8836263b9805282e0007870a9ac182371437867110c32f578d19ea00ddbd5452bd12d236cdb86ede797ac6841b3a59e3c62549c44e9c5fe799b08fda427196b911b4133b6b237024fa04612d2f7f4fdff6ef164e0d1ff57b13170b6fd75593f22255f787a25c38e1dc072d92b85788a6c647d4204d47c8254e122cbc7dd183d667829ecca2ec7c53b87db6f27b625351625a1994bd08a4bae8e4bf3caf7071c2061cfc689583d88c9031dfeb280037c62fe8de8d8ab3eea69d6d9816ecb72ae1151f6a978e1392fc68bc560bb29450202e117429d069798335b135b1a69fed9b01965b249df4dae0ea414dfa59c8af0de25a6e68763a14a6af1abb9c6ff3c8bc617e3b7fc410b90f31417c729b9272d82f19ac93560d8bf7b6879bf53740a5aba2c1096c48a5b3dcb8ae86d0dfa991523b624ba8ed01fe6a5b32a763aac1ff6546acca13ba826790d700a199a341fea924c1e9e1da10abf38b06dd3a92019b7a4de2279c6313d9ddd2c365142554569009642da1d81669a244292852886f6896489ef08766fee2737ecc2e537533e525330d37784d3896a48e8c93825a6091ff1de4988e87504b64a80135434940b048bb769b68bd3b28d4fc18b111111f5a1662dde280b736ad114372535f1ea8d818c78044b6214d8a8f038290584d6d0d7bef9291f5e6f7eefd99fd8c39d4c671c3dc81b67a7e83755058e797e634f51e09c39337be801e71b2cc1abe07312a7b583b41d21a4e8441cb316be588cdd0f394a2291950094f6bce0e33d1e168678890a6d95e2af94165ba60d0a8ddef6fe501ef8fa8945c95539d9dc4b8b44b5347f02a20483e1f80fef35e2c62c68430c2d09144cddedc9e1b388ce1a5787954d755ba43d27f460a0dd1e795c708c4268eed4fc9ee637d2cf6a18569869c8f393488e99ee6c86c17242e11618dbe2e6bc5548fe624125597af2f2fac2982d51f760509108d5aa621cd7fcce517ebc6e57cf35782462b95da541d515295d954ba62b00ac7e0ff988e395fa62652e5b3649236cbaf864ced5dc8b1ccbe22ffec039b73a9821e39ea4538c7358c3ba6e09101d1834f7796225b265739c64018cdd605ec55c9b977e2e573c8008641b7608b8767f9a224a9a82c19a164bc4939a3ece17e92978bbc0806541b3091822945ab8f0554dbef087c1d22e9594353ed6201d563e1fba66de14a674913a0e44d57549b8a49311888f732c7b607202137805d5dfe592c3a988c602ed349a68e61e172d38cfd708067d276a299ce0f1eb0aa7f9167dd7fe296653cf18dbf105065971987708a3cab521c8d4e42f5be561813c6f44074024ee6704061e6ce3d15a4cd4dbe482e6d0b5f2edb8c8acece2664374d18f81d30de9498046b587858959cf32b21ebf4f66c56c8923b07937c597951d9ae4f4f3e963e98a56bc846f3c0c829fb2d3866bf8af1f6cb196cc44e5b89a353da75b477385321d55aa753f819f089fee08367a1f3e3d4bfc508461c68fd9e6f4272b4f1788d751096a702ae464208033d052eade04d1b5a3b9415e2e78bada9041e6fc0784a75840137fca079508977ac7469f0bff857f9ba544f2b9ca109a5cd5446a67cb4166dc1c2fe671a575325ad0846e08dfab5a7c61d7f7837cd0edd6028065a0007f62709f65f893753bf40be5265108eff8c158fc086019321b2e8066ed126025010a343c191f5f65069b750c58bdaf0cb807faad91dd8a5f0ca62ff292c3b8efb14ed3ca1c436d798d2b48586da872e08d2f17aba9e47d37c58833880a29396174d0627a9904155f25ceac1ec4a3c468f6d16938ab661e66e4183cda23ec4bc0e8fdc79de9d2c643e7b1de92a2371f4493722628ba2a3b8953120cfd3dae76b7ec2340548400c434484eba70b154e55c28b28a74b7658e92f6083cbe765d4af82bfac58e12ba8cfba1604e4b08f9aa4fcb42cc97fd1ba18c16dbd0e79b68340e9c508340198d41ad7bf320727c57c60d8267c8c96ea834fb691b551be35c97976a8ac85f74f0bc1241d58d52ce63d5a8c0bf09628fb579cc8517c7f3a93d5751be4995ddb739a525c1d565cd2587f5f3a8995ad71d1aa861ea8479809d51e7cc5dd242648b0694d95be0bfc352bfcfbfd4d909c487efeffd04bcde336728db6c36c18c30e50d8809b11cd3f4bcae43a00e009a877e22de7434b0d1c6a2ab77b927461a92cecb52b69066bcc203897c587a5481f213a0e98724563d77a5073c535de36d4e2b48529080bdd83fdd972096b991dcac0ebc5dc40c32285158b4896d1c099dc3cbf1800c33da677275f0235a9f29c5285a9ae7e3e4b2e89777e664726cd29c64b5607db2721549486ad495c75c13ac0323a1c9cf173fae511dfe93e0e2e7055a439810524b6256f15c2ea1f877575fc21e36c47dd96fb4168407747ea23fa965c7d3c5a7060df6e1ca4d20cbabc52d7faa412c963247e599731151ae20b30db95d9c48104ef33d6e016e56e6c8b2d7b6d75d84c3d5dd315e69fe8ea7f3db49834169bc87e8037e1af9bd40e1563fa10879aa4c4dbff093091272a88729f59ffe2724bf788785ef60a1d90021c56d6c917328adf6abe96cf339de181d399041e091aadd1a291385b3e9c5c83977ae3e6478bcae4ecd7a9863475c6069c23de8c9e96dcceed65a49998f412f99af4cbbbed30733ff2ce896853101f685f5b5a1bc7a93fd955654417758229146c2285268598d176e00e896c8417da39e64873ac472dad943099c5d930ce7af8205a01fd0070e457ced005ff41bd39107b0a92cadedb34f41141b1fae189fec25bebdb7c768015d82e2cdbbea1fd85ff323c727cd3583cd922f8ca9bbfd2aaffb96661f3fa9459ef761fae6374d6338be926dbad22d62fa2003e562d06337c7c123b4aa4b5fdf65db5669d09bc08ebf9c289db6c50ce0305636d8b35afbd169362f3ac8cc0a066a92d69752edf6f49989f37b08d7b3771348c54a2e57a76b42ce7727c0ed4ed74387d80c653be1c0c6a12e3ff44587ca11c57c1d6b1be324a593177a206a7043dafa14394e30e634be86d86313b24a0745b7ac844da8b7c56474ffbb250b55ecb2e4392148b154bcee2aa2932703ab19c4acfb0c06da65045e66f3878f7c9af55294a12e0bcca22705826ef1f75d87c4f9c2313d4f87fa423573e2a134f2c906e2c857a4de9bb9a9b000e563de69cfbd8b15e9a19fe7b07cafc865824d48abe6348316454e03610089faa0d65c263d96fb66f6ce93c8938e324d71ed61ce0c918b6c8de1f4b40d39a641f25a697b92d50626d62eb97d761a4552855986b28735a0f9dcd838fe7d2bc165c2f360592471e536501b11174d85824b694714576c6b86da5528254014881895259875ae6bf123d95aa6aac497b90fbfbb8e90cb1319f2e288901f78cd5539600cb5c71ccb6e19c5abe9ace812300ea179335217a857fd3bea195313116423f3cce9fb0dbef8c8d1b9d2a12b9dfac5f2ca962a3c241ba4c2d66c2def24f3119caa84bc4b8080efca56690cd7c4621497802c1ed1771946415e8e1982d599497ef0f1f269432191619ca3dd4814879d6803e94547e6effcd6b25c941258866135bf96058ca74550899eb5ff0c60264d88944d3cc0f05ea8c164e0970ef881a601289b28b4e573e0d0ef70a308d178bbe40b1b908ef3cbc6252616a763dfdc568a11f9409973f0af3c9e7a1593b4ae7c89275b7a650f438489e2b24a3efb258d7dad2dc9031be761ea9e10bba1cf666bdf742e4f43335b8fe503b7e351e1919e30c08f84a140d082263e5ae2ef99902c28372bd4955415d671a124feee8bf30902fac5179942a756309e91c1fdd397d9418f8ca88cdf3529433bbbc480e58facfabeeac1c9000a17d6f597deaa175125bc80a9f25ed81a133435ffd78b65176612bb71b00cbc9d7f9e6be4198f7b4032be4ed7f382ec0d05bb6fbd4b866f3ec267d6017ab593d03b6a7d25e893f8e73dcabf5448682360500fc00b4191e6c7dbb8aaa0e3a88642ca72424a8139f0dfec64cd2108138d2c8fbc1cab19df7e8e9a9c1830e1d53eca9846bfa87e6d10ede829adcb0742f40afffd455014e081bfbef492a9f728ff4a932e348f6e81e1e59cc46edf54452b7eb2a124ab583631b303e11ef89d70a9af3902f79d66d77f93136475aaa65da4da10084bcb7f5c3885a2c5782205e9be36cabf4dc8b960ffd238a2f7366a4db772cad35214480a011890005c03e0f3f21acaf0ed99488f4d45953eff6fafab56c94a7ce55e44253ec592ab8c834c04cbe96fc3764896c133c61b4696972a559c7a4924ae4d2708661e55cf5c1369e67c22585993951dd986cdc7a1d548ce04d5ac6dfc93fa0a4dde0241668010090fafe8acf561ca5e688dc8870d6a805ce349f5b3f43c0ded01501cb9f14755d6b9d08002a58b31b7408546c529825a0c85ceafb3b497ae1cc5558abc5c743a3abefa2a251c2b649a289326cfaff92e61b8b53d375d29db5fd054ea7bb1ca2bc9fbb1806f6ebeb48922b6685562c5a2f274005b8af10e2bbceb60cbc176399622e540a8ab82a8cb1daff60c7598e63549960c27487c48b80317a47ef3ba4f799356e99e35cfa066d1a32ebf074da2ecba84715efc0e7ac456c26b258c4eadcb33557525febf3d0bcd8f1c84c0145b4cbe8a74282af4b9f0273538520296713674341049af4d404c472d0bc292f3038d170f02a37fa8ee3862f2d9fd90b9fd34a589d6f7c2df69006ab2347c7ddbf1dee2a178c266eddb0da012d90a42c9a0be50572c6e2573563424dd8e71c42d2e5cf22728169c2570b4c8aeae0493a8c389d32671c2e70) (by decide +kernel)

private def box18 : ℕ × ℕ := (0x60e000005d0000000000000018380000245400000000000032600000000000002454000,0x64c0000060e000000c1c000024540000307000000c1c0000345000000c1c00003070000)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma ok18 : Closed box18.1 box18.2 :=
  closed (t := decode 0xfd22d52dd534c214d9343484aff3b72beb2b7d56116173fcdbaf7dba9a1f6f116b237949109a4414fb5316327d844f04fd1f75d915bad2fdaa09e75b56cd69d0b0630bceb2d0ceb75868a937231eccf8449c58156d7c05fb9eda888c1ed7c58b013d5c9cb4202f0b0d63d6107b1e33662f26b97e1f8d9f559c15b30e646110344da628f465784a6e878e45dd0792408226dfb8d0a238085bdfbd2106103442d315d1ee17f720a8ef2f61324c6ee84230d1dfc83fd78ee0dddef59c2be6ad5aaf5951be43353b9665f3f77460ce509c0a103034b052bf79215054fd0ee4eff20c4bb5601769c25fe6661bd6862f8b7626b2746abd9771a97351e47291261138cd87c05fa103fc0bb26bb328ce09c06ea2cb40f8f942a4c9a7794f5ef4c34e4c167cd91320e18845297e6d9fefa5332acd9e11130ebc619784b1fcf805be625ad9df74d2a7b7cf837657888042fc61c730ec78be387f9d96917d953a803dade90198b293a34e7da96ca063b31139638eb8cabd7cf7c2316979897e7de72dbced148e62ab1ad95e7a5e6380fd42caa5d06a38bbd6f8475fccd294262e6fb6b2a1974ef1660da41dc5015b777bf72e1ea95af47131de6f5dda9c16bda11901f7f5b083e44891d38e3669ff8ad25fd61281506ae470ed54e713ab20f6a5e983c783d1d4e71f11a66ec3aff5b9378fd7b01d806298be22d216ba739c540ca67a0b7a9c89d371d9af6e805867d688e6d837b8abc4618a135a524c112dc5d02e8e48ef290d6121690ea637b2e2c19efd252433a0c444db3ea14d5613b3f799527201929a8ab984ab5c52cf2c98b821692d52b38e5df801ea0ddb07fd4cebf2e131b7a0087929f2d13733b3adca17b2d39e0c9a2a0b90a7ca90c9ac937feb8fae083eb60c7559057430b6e5e922a8efd390ce3d65fa11a03e56db992e5909d5e34df93c187f3ab143874e21a1e678fdd3b49d537ad084c3be611a839000ebcb8d3237a8fb5b9f7c6f8f05d0ba9a62d3229666a74ba4246ff7dcd793c0745f0bc6215a296c2cb36996bb4e4b478aa6fa101b23beb3b8f648cc7223c2743cc3c0ce79dd3e10ae39be52716266c69697525f947a3726d4bd5e70ec2603c6f5dfc1ae113ca0be8a28b9a884b7152d0560daad04812afb203a6bd0c6c0bfa653225c5291cb1235e779338eabed7f489ddc695b396c173d579a8109d5095af8afcac5127386b5d0114c38e2e469de7e8c92ed238e63a9b8f381e503a6617954d2acb75fe4a7290ab6d99e20d9641e11641c7cafffa7936502441b72dcacde236b8f832d1a8e80b8c11450f99d90139a52dfbae838d1f317fce438fddec57240b34dd60e7497797657043f4984a9ee9c35e9d845e0c7fc0b0c788a8e8d39e009ce95b1d4b0db31a3ea0bcf4e06dee2e34a5812b2b872f42c4e94e808f70947766f82b0a7470a0f55cae8f7e741340fbc7caf08d772889260c508f29a1b95a596643f1cf835a059d3a4d164d3a7b) (by decide +kernel)

private def box19 : ℕ × ℕ := (0x60e000005d0000000c1c000018380000245400000000000032600000000000002454000,0x64c0000060e000001838000024540000307000000c1c0000345000000c1c00003070000)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma ok19 : Closed box19.1 box19.2 :=
  closed (t := decode 0x2861da604f4c9b8c0385241eb57538f33c490ed9b7baa736e7359c4ce6c0fa9ae701aa8aeed9170c6f4dffacd36cdd0e605d87864258215c49ee3f01cc1b7c059ed51b03ecb424803c8884fba533ce7e9acc99a2260e49efb3dc0a749443bbf835ba582e790aa846c47663f6af27078ce315f5ee98d23b6a08e18a9648a0ad623b22eedc5bea7fcf50d9670c289b5df75985c51c010d27c435e56857fdb2c72246a86f36c93de3abca7043ace4c1d20b52768a541e45bb9cb9160a4db3b84c04bbdab7cc15365c055977dc01aad6f817972919fc871d6e53ed108d8c10fdbc28469132d747a84ff8836da815c78e497df45ca90ae5239f42177a173eb188dcd1b2211d067e005cb3f492d2e48f9a654c821d5034c0c0e6785bd1005d1c9415fd073bf5b28e256a7b9e7dd0ba2c9ab1f4aaeb3ece1b496d88f053a9ac65c673321edee9a785d24f19b8bb7abd593ea3bd84643c181f8c02f4c72e195dd9848ad56cf86ac4de58d66bbe2784c70d21b5cf220c6d4bb30c9abe600b975c8e385449b860905b6f7d2c9e910c4c274a676f77ec7a74454c4f59b078a16d652cd1f1a47f6d97011ea73f76c948cbaa1ce11e005e1516a3419b10bf2a7b8bbd5257407b6e835ed4c77ab2561e6c42884f4bd1bd7479b3b8367f53d89d71e5d492320974e4c7969c5aff162632507922ccca83edfada20aa1a3ac400c0768eb3e1b8dd83b3ba12f3b20e9ce4ed81f17f34635883017aee8181860ed8f1d3093718f425775dadb872fd68fe01b382475d8ad5f448d0dd51ee18f5afaa2f742b9d24ec9bc29869ab3876de307ee143c6c4ed3a05d5bd873f895f18b11a5601ba0f14b30e682dc007cf2f6adddcdbb7bade08f3d0430ff6900ff614996e601d3c6b9546f296930b69e2f4978b88a5f7f7ca6cc30dbdcb4344223a7354273ac394715a75100bead1d237fe5d76bca77c966af35948aa2ebd720d63fc04c0a500474ec14c69d238c2eee29e91e295ded25cf3de354e812c43858308d248f6ad8cf7951341db0af7ef447fddab3474cf86bc65fc48a4aea7039fbe1134074db8321472929b5ddf171c78d032b91a66e5bc710f29cef7f743f586a4d5b21d66d1d7ce4695325a3f25f898d6cf4906f45db2abb768a6b69d073bb1171d8c0bdc9e891dca264b5e3acaca33202164b3dc20079267515c98fe9e2414b776794ccbbaea6293785ac16a000b81dc74b91e8c81098004c6c17ddf4f67b463643e433dc5207aa203ac14f6e3d5b5986576f70b10da289feaf3c986178f9cb2a99ff884a7770b550e64edb9db236864d36dcd6757f99966d98664ab18f0c600e1ad602c8da3faa81713665305095e4711222936e3cc735c6231d5274505710f97ec3395473aea7862eca0629f22e66f7e936b98ae7b9c75831af048a1944ea75e3783e2da4239bd5710b5b33947ee65864f244f6f24b18fc7c8f028f4252bb60a37ae74d0a5240fcb797160020cd035d39abef7c615ae96952d1bba18e3e66f9a200774a3e8a1d558ae6305a4d9f55e1742834ec8c1727716fc9a42298de581234ce9031529bda57466ac59de90f2446ee4c3016bf5d11a0b9c9baf7ed3caa84635109826a8983eeeeb52fb5262db0de654c020b60ad31a4bb6e46e28f4bb9f1f0808fd0da18d409bc8fa1281cb0c67afad6ba146106947a923e1e34c9bf20507152fef2c2fe93b441c0a60bdb03bf3ce9c8bfcf36546c9d098ff55f24084e3ce0be03f7a637e62897dfe992b6e01a818cc3e3ccd30c7dc8566bb30b90f28b44831e147124d00609e057b5d19786a8ea139b771a499b0d5f6edeab1bc5cc9a3b9605bd04e480c6ed8a86330d646cd23daf6982ddacc0e793a6c7327ceafd3633c7c85a3634e428c99f2bb227115a8530aa48d825121f64e99ec41529d8f3ce562f0960049ea02a045dfc0dfd190306dd94f4079e586cf9018838d68c66aedee0a1a265685905c1b80deaf98b55d38e640c49f19a5d4789839bc606f20cdc5d28e7fcf6d7ef84704f942fb247820f05941ac888578ffd678cd4d6ee8c6cf2660f63372d73eb18b315fb72cb91a2db4b42bbc08cb63bc77270139eebabc9c25fa38d342bafe5b3f09472580997e337a219ef149807e52054e5105958b2e9f3f1f4b67a3698bc39d9dcecb3b424adf906b69df271a7dffcf8e52d95643575d681fbca919eb3485e43b21fa66a5540127ed8d8ceb11be9838010927697642a07002ea2e72ae8781b6f3d81548a3b61a4ebb25d53086773e40b14b80e3fbc62a7b937ce3d8ffa2df57d8ea1373c6fdd06decdd602779a33630c136ab75fa818bcca9bb6c9d85f4a8752a410eaab92993f24d47f777be149c7830dbd0bbe33b92cd28e06e547b230c71f2559b3cec7cdaa3c729cdf7b7a41114496ba1cd82f9dfdfe62555de10fe8a7d99fa4b092823c8d34162a8ed06bc8d5ac5d4b33a25a60e9c8600e8010dd18bdd5bb20563aacdc504fe36a0c281c63e439d5d1c8fec331e8a563b3ce795934439be778ad6dc7c3fbad4597a707d522e152721cdf654d912a0bc683853c383353d8f2bb2dc538eeb3ce89880ebfabd48469cbb0a0cc4d39a14aa8207b8b47fcdd362271faa69eabcff3ff6a4360fde5780d71e8284f08fbd26be0bf4e6f8a01a32b01b1baec59ba02a1adc6c7c2d6c71c9205538062b6187c2b7c5f66626f3be37fa58c857c23ee5f3958bd9b81d62a5681005c73b10f6cf9e444d7d65c8fc4d295e71269f2d805065f90c6934ca1bcb611ccb3bbe86200f3140ce4b572d0b661e012191727eeef22a7cb8612c97c3e2d3052f15a8eedf8ffd0b5fb5941c99bfe06195532e3566263c2ce43c7d7c077cf0f4bd47785451758846cc241510c5d306cef5a18b125c3ec3222df6c7310d0e90743d726a6708d7d267deaa206286f510d1f4b834bae26dfb029ed83299e4f2c6eaea95e275312c9c075d7bc30b3ee98fbb0111411fa6e91ccb7f4edb53ded1f2264beba20821d0275d7c782eec918f014bbfeb763157992a831d0db1977f8024aa1a2c2d4e56ab96eb7322c5ee785df4bc7247ae2a7e4e58799f0fd8333b5da267b2d95173bde2eee817026fce1c2c986c0eb5ce521bf89f496069ffb4b5d03025d89028db99be422ff4f3e0459d819c407a9b48c403e35663ad8763bb13f013bc018efa11e157bdc5fbf5a8e24a81dceeba0a21bd04f370c8226dc56c821b59f3f0b36567ece858387edef55ee30d32329485831ed6dd979bc5ddd6d6250ab7610f1e0e5119e3f129adf8dd86949453ac326c6989cd7da45330d39938bc0db16e04d598b0fc854b9e89e718e07a55989ef5af68aa6d39e256fd707ef0a056da59ccd42c2d4b817c65b7c8b0df47e21feeba4b8069d195d19a04e02022c463648284e88f429c483dd564aeb99fea773724cc6e537d797524b77198e26714525b337763aab7f5af7c00c0ac96e58a7966f36adb1dc696503700c3406d36566bc2d85f63b41e34efe4f2049c8a73e9fbc26ecf57fa5d6cfc3d478b97600574b09bbf03cf56aa0923c41a83992342ec442c3a5260712a720546514808d277ca25892f8b9a5a90fe2f7fd845e66d2cb0bbf6565de88ab12ce5b26be083ad163c0a974037868d60e296f4f5b572d4721bc298f0f7225d41c7e36d76f5d053084e3fc82bdc61ffad98675ace4e372e1a309357e99df6b4f87b1b8c913d6053c779dd1d4caef206c22ed0e5c3e76bf84db0fd7b5ae8d7f7ba18103eaa1bf575ef30b075d012fe1074a2fe57a1f9807a65089cf1da49470c3601a6423cc77f4959e0dd7649044b1a450284b847a8a811c2583919bff87336801527daeeca457d8843965a4681a7f1fbecebd5b83f8cc1c2d657f36c15d9b3772034fb7f4712c6a4315fddb74bb5326acf88db94f5d809432ee3e8ec7bdf08bf8d4b67033f50a8c2c4a2788250c5b390dc669517c0ebdd161434a7786ba702c2ff923ad4c5578497dcc8c73464f6bb9f37694deabb2ac08c6070d102f97f3cf84b7234ef1f72bb7a1f921624b8f7bdd4c10889e86e5e73640833375990f5ca7b55b3a90214c74bbdfeb7530163c9a58805885aae33de5c895674975864894848ffdfacf4228c790a2ef67d162db8fea4bf7da452d9d90d59baf1c8e66116135e569f1451cd08755f2c93211844a1b5e7eb0a90527cf330ef9638edf7d1db63df2d3177b7ea45e634b62647ce5b8758893633a67fe770c153d2891217479111eb060362e3002c4e886d1172d28d9108387761f0f399597915786a0fddb93b51bac7e5c1f8a0c6fcacf82db33ed3676a26f7602c0d2b57816144b75aff076624430e3ffcb7014d6232fbbc6f7f39b56a2943c6438125ed75fe05842db1d65495bd93523982684d6bc9a711a256803dcba019934859b79be9e33a645ac9704f5a5a26ec0bfb9df11e5949cce15cb1a13a2253ea67a7a7ac9cb4353004be948a38ea39edf8134e7c66e15c2477b9796dde01446d731cad9d05f81a9bf8f9a243dd74fd0a3e23c2c48690a6ba3205ac8ea224b39bb1f5ab74e9f930a5b366bfb53913efebd5ed9a55d6d0eab827ec1eeb1f764fc052e0bb46ca9817b18b90b077f6b38a091759fbae749861682a38751429ea56270131c84ec55788f000458a502ca289612d997a8433d0d27b75d29d1100f91176074cc1d659e4e5a18aa9fa982dfa397a222b65ae7faaba84e3d6b12b7f6082e588eacc00a266e3bf4237a6038112fe99a039c1d6575210e71f841f1f0238952c00e0d15d57036efe459f9c41e4a95f063a924ac53df24227c9875760fd27ac17b737f1af21d4483b72531a6720530d50c63fe6fa8f4728af812424a6910dfd79a3b628b2c7e7a59eecec1ee5af05964dce952c940136ccb5fd8f475d92145ba8e26ee476f431c2da67f80b786d1582310ff291275364b572fb2acc70c5ede57f0c2efe4d0d865f5ee35aea33c31f012679557527dbb47650dce40e14a420e877c367ca2bbf82838eb838b52f40bf9d33352c9445fa6a9f7bd3f4273bec2bb4c48867292311ca753e8bbfc979dd67e22554896f35dc74904d9306767acc559b2a922c1f93a42d7a0a574ae9e354abcb8eda2a20c89f4d7085a82c37b68a2c8375acfcd6a8a3e9564ecf68d5c5a531eb66ed015d28f7d400b2bd2960a9c6c45e7e9b71efb03b5b74e79f1a920760cc2d85d978eb2efcab46d7cf6633c55e1ccc0faa8fd2ed9c637a8e2818c9f2b0785dc77e8124b1e50dba68a92171add48c67b255aa73a0c63d2c3c8cde29e4d5a8c461f5af061f22e654a610a69e47e162a70f41747daadddf01fdc13e39286b824ab14842ffbdfec5b84865473f597f416cde083c26a242ce960cbb03415a1b29083b254305fa5b04365f659c44e27e26e943cca92d05a95698a8b7758ae24728788568cc3362a1c032ca5737d91fd1e485b3d1a08c3c713e6b057ce917a8132fa21df64bf8f66d10bf79f7c593cafda03225bf410a187b94a914fbb59dd5117df3938a48574aa711b68f938d1f7738ff86c4b230d8e23266edb92045f4bc20fa9ff5307d1c021a4743562158b1b6f96b01e32558b1033b7545518fafe15d1e9ed997ab0f395cba984dad414149090d8807ef67b20e8e93efda55f7ae77c079e140fae2d3cc2c4fa48c89a3ed293072c2feb64afc2e546b19edb7091304e338c47fd2b91008dc5a7cf07a13e3c621c17fc1d2cef89a3505dcafe9e1c3cc57b81eaf72eab24f1be2b74dd03d3d8a2103e68dc6a5682fe72afbdedb723dc4246d889eabccc9e2054475ec215228ecb9a48de106617aae0a000e3fad30744142328d12c2e32f93fa3decf87291184258374ca7d29ba0783eb90574ae64c058528ee6ec8be63938d8066449ac229a2cb08254aa23886d7b618d3ee234cb825ec420d738871e8c00d497c548a3832fc5607f83437b8d14cbc41d284af090e5673d613177b45f33ada9a3827bbfffe6eba7db0141d28a0b4e060717b3db6d805d1bea2b3db395ba937822624734d9ad81b09787907928b6c919c093c84f02ff4f8ef1499c82d965935ab8b0612f0a7380e6e814c34baac9c036b24d58f03c22d66a9cd6a4dff0ec77805bd8266fe04371671d44abf05abc21473c1c32e2e0bfaca8373dccb8a74072b97317c593f71c99526ae28e5a0fd5a875ab1cc3d2c160e61b4914621d4dd33f44592b737792973be9383bf187dda65eb4e25b333384a491c184ae8e3d44b1b319832d6f450443069d15fa10192a38c5c62c48783e3b19911d6c6e6f3ab62a44653d28a4141a6d85255612d29767393017273ec4a6cded44b3a27da1651440cd677daf2c9ff77ad1f36e5a465fa5c2fe6a74a2e015b627b5a6f9f44677209eccbc5f5dc56ef4853e8cfad0e933eeb9874bf6e3bf0be7f00863ac7164e6e4aef3685bc25429d529427cf2c00f6e517a60165a2584cf4d0783d3ba25be7953ca2675e0df23096ab5da8cde0c47fe0b4e097fe1f651ff66b34776bd34a0b5cf4964d10c152d549d67c78a156a6cc9f6b65bbcc464e883a0e47c9ffaf1fb9ce1f96cfafaea58d3ef86dbff12a1b29ee75a439d161f466a20f52fed8fe92850ce4577df9ff3dd2efeaef26759ca13ead21c6afaec733d38d9de7f2ef9f65ffeee05c4e9f0d13df96d0f1477f0abef1c73a94c5add120c970842022bfc48446a0aefe3a22a0f8262b9cacefe2badec0e70f0bbbffe4ecbe7c74c33e8c8d75dbf33b9e4c59d20be678e95ca183e4f463431ae191ecee6209a5e9712d89ccd47d0c9bf29df629327c0f2962b9acd59418f56f3fa90f503fd077e97105596cbf2863794f597cffb51f52bd649c4286db020cc0603c1c27900a76dba27b5bdf4d83172a66d6c9e0495b2925e8f4c7e9b3ac6cc04a30862c9890831ebeb9cbbca95ee26b5131b6c828c3abb89b632371602e18a33b0bef861f0824e6b1c8479e28b45a6401ebf6bdee99dd4cd6467473941bb0af902c8787a85de293be956a67fecbc76376c722428d0bf51c045b860838a178e3ba10933e74812e7cacc7f0209ef9f86c2cd394b41f7d6619bb7abf354d9d3f4de86c510b045cecc070a8bf2b31e70e1f258d4b85a388bdecdb63e78c2441216af0a3ffeef44cb7e1759488775743e170b1d07c55563ee35c8aae43b6d0addc18d74eda519cfe8aa7e281f9ae155a91d5e2cc313dc48477ec1f20737e5ba2a2660dfdaff5a3833b394e59b0003348ef460dd9da06327127b10f129a47008ec44c1b402be7e2489131abf5aae1eb37a55105f2e56d9b6480bcca30bcd7a765cd3e0fd5ee05134285d415e40544642811bdfaadd7d287d048e67042ba98246e9a88d8b1ad433ea8ad27fb113fffb17656d012ab318d07dd24238d4b07494420ec7687527d9c0f4271a57232e02b3b0a6f32fbd85f619fba4287e19ae64463ba2ae5fc17193763e29dbabf0235613a6256f3471071426e9ec935b12bf71f14865e037481e996651d94770b62e3b9f47f99da9847d2f78e647ea6f00a669425dea99612de2de75245fdc4e5d6f045c6b1fb66c271d9ab37b1eec58f6b9b6711ee07eb618f05b82d1a9fd429dacff375637ec2c5be73225c0f4552637fd6efad66dd0d0cf8c2be6c6cf2b4c4436908b4635bbd5c66532c3699b3ddfd311577fcc7e30e7bd8be9d45b0f1db037b799e94cf78629efccdaa34e088a07694061e334d6f146694349b3e4abaea87bc530a077b6b7f75fffe3b1b2b1480aa905a24a0d) (by decide +kernel)

private def box20 : ℕ × ℕ := (0x60e000005d0000000000000024540000245400000000000032600000000000002454000,0x64c0000060e000001838000030700000307000000c1c0000345000000c1c00003070000)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma ok20 : Closed box20.1 box20.2 :=
  closed (t := decode 0xcda5c217c984a9469fd5a197ef6c1d4dcfa35535342cfc09b76a56f7f8c68347586474fa155c488b1ac7d7678e088e811a02001f392317de6aa129b38a59af9f6a454c2bf5fe30291457744786151fc9ae927b4fa5508620a522741314b403c314e159accd3d3d9f84a878b5df17963e1bbaedf51058589791a7f34be804f3fc1e64d4b9ad4c6fbd62ebfd26ba8ef0ec8a86a7d562a403ef73714ea856cd71a8e673e34c431f79bdde8efe2c35241480b5c43bf9cd9d768bd449d17bfd51faf2d9e8bbcbcdbdf6a26917f26641e5586da53beb7412f9dac2a6ae27cba8afd5c4b0a00f81a3efddac6dd72be3dfb02cbfa43d37d44c75db83773ba4651581c7acecbf98a8627e1c620037c7848ef9ae62ecccb12563976447b396e110cbe74f399e28f1b3665aebd54ac88000227f90e6252cfab753fd8575051e9d3710ba540a542b5f01fc79204742320bc24375f7d7cf47c0beb0391922afda4c01a7f02cbc10f28fb2bf9106a2c5c014b401f359e8efe5b8bcbb64e4bc59efce397ab9831d9855926179da1b88fbb5e1f118ba3ca7a2496c3b02a7ce80ea4f3c6b3f0601b9ed2595cd9592816384d0d71e298aaba194914273ad044b9624352b5e95e94be9ebbe5e7b4686a06b6f4e2322e53dd02ead9dfdbec694a4e787eb4b78502a3770d7cb8f73a08fefa26c4a1464cbe70326f9080e59c5b079c53281be15c0681821db24cbdf9ca11bffb0e36d1b41def0afb93e28a2516bcab15b15cc85f8ae552247c665a71dcbe3dfc63fa96f42e354c3027ae91697d950f682cc372675c46744c3db406aba5da95c5fc5df86b061633f40e3f413d4739981774b7914f8fdfd1ff0526a33e3b177b960ebb83419c17227eef7073dcd72a4659c17707edd0fe0fb3dae25ce1d4556eb78a5eea57ad2689b4014b7d0c5b3f2a659889e2124122b6d39ef96965952062c58359cf82107fb6c323941cd80865d1e121472a549fbad53a826e62d12057cdffd45893896c2550bdb45d3e166bf314e046b36f23d38939be7c2c38e24f200140912ddbbc70b8013a304984b8369a08db3c958c137885d4eacb2048c08e9f891cc70715a529c1bf5ade7bfa119b0d409992f48640ec1c69fb08a82fec6631930a5bed5649ca3401b041a04096c69581cf9dab391f99ab7d4c6add3c71785ffd540882307ff465a350a45832a8ee77cd1bab0cddfd0c237f2d32c9198926ffbdd66528d43fa998bd50f3505e8baa17d3f0f26c27741b8401af303620548dba189c593b7a21df4d40f05136a754d97f5ad58ec8c797dc25130239b9943a0aecd7224d251bacdd138c3d4bf540543b9493403f5c85aab388c4b84525df23f93ea431b1aef69b92ed91b0b1bf0be5d648c141dfa85ba9a169d9693c6b10e8e20c6ee4e12a082dfbd785ef4bb151fc425177c08594893ade27e3a12a3654a8cdb0231d49a5124b30144d9536ffeec828c74717c8cf64efbc489c3e46ca64656ae0b909ccbc2bfb7c73b005c96d00ddc9a2eb80c6524aeae257c9b05a584ed4bc494a7421b56f028cbd9a16bb2bbb94c84896bb983feeafbbcbe8d4aa84b842fb154e83dec6c3592368b8abd362fc5b560c02c0917c335e1bca3ee0d7dedb6ece264cbb8128a0d8ac0f1c68cef8c08053415389891ade0fbb8a6fb007413d80705309baef981c502a9ef1d940c779b17736961de69a8f8edf8d01c84602afb1a1bb01f2f210145bddea7f3c6694f11060a3630cbcb0dee29e3bc3e7561f698dc9c1309d0f7d9c5116773d7d8596d89e0b0633b91c6113b07c5418ef8e767f61205fc1708a63c478c3c90d3b99c4da66c2a4c8af2f08b9e3648cb550ba5ea48e43f7eb1868b94b34848e4761afc35257683c5eecc3d13f2b6dd07f5d67c8b95c715dc266e71806a5920bd54c84cf02d5eb997d128d5b473e820e5537ef2ddd7c29059a4f35e33611de1d7a34fe1106b75ec8636a3eb650f4ebebcb3f437d105b383c9d4bbce1cd72a175beb0f6128d91dfb5583d298d05f6ed6d3804b39218f85832b53499085e07a31cb59ab30b98b3fbb3861efc1b42556aa0a316da4145600253048f7d317896ddf01de3b3b9054d1a5ddd2a5576b63bf87b01ae589ae76edb67ace8d478a3b22a76f4a4fc755f12a1d95d91afc19ad835c74994be3d4e2680348899d224730e09aca0436717edb401206022db149170d77e9e18d23f0779d8ab48a88b06b74f0b7b6a1cdbe969ba3a7c4d4866890cbcd7d976ed5cb343bc0e69b2d9adb94a79316339be3456233c3fb0a94d3d3f52c7f1a20d91bec4b6658bae017d2a5f08d0f5a0117d1c5ec040262689c99a60ca98ee9a6f672c7c6b01c4f8a50db57e9373dd336dba9654303e0a3db70245244c90455b3229642cdc11d1662978b4f179c1af803392c3cc2f1a8cd5ea446746faee83810893d9532bec35029644ea94ab5b2facb14c5874d4076a2c391dca8a4bc1f76c11f0f65e8783a28a773b9e6db2d5b5542b9c2e2eefc9c345b3caebffcb92a7714358678f9d10769505fe9dcdfe9287c202a74cfa2342ff74808bcd74ac9f3070516507419f665b43c994980a1c2b5fac550a70d1ff10b0d411befcdac0782634ddfd863e5c5bd1a60f5d4be46304f32c5d02c7775174ce57d4b992d5ee744bd8f38c61e6378f90397bf15310c91fc9719faa466cfa0b3bae9cb01280d7b3818a981d9d797f0c2a9079fc5b4baf1f83cf6f914114546977446d94002914a476940a4f1c0f5772767113ff085821c021e08c05f9f99f49e5a72dc3786aabcd75614170a29deac6426be87590012cca9f02e83e84fefd2be68749e0a84b2d2f17894f72a1d2113d37cac77931bc98319efe1c35e2a9d3f31154c488dd7e739dbf910e1506706ca9a534f67b5cca570a3f84c6ccce04c4414c40eab2f509b0b14cacb6dc304dbfe961e1b2eba5192be9eedaf4dafd41f348ec5fdff65de81413ff312f9e38ef5177901d25fae812518c1cc325605b107b530c472b3634f59dae7446c34da5495b8bdc7e04f229bc58397023ec1c9f58a10f94309df75506db18d733472cf48c29ba58237e11c62de42664568067108adc93569c35aa9db875419c72816885281e80ba4d353de6ec5f6ac44132d1c58a7b27119be82d0392d148c66cca755e27b4c56f5fbd0d75dca99a79afa7c44d05ae5863360128ae422b03446dd04d851fa64b6fa37cad4dd53af298452c09b77038088e91563c2abea5321556bf409cfd7860d9f12539ada8308df5ddaf56c0c55e0b6341a4a30544741dfb51579c8ef0a98ae5a1ccc787bd02a95e7516f456d68f7428e25b1810337475125c84c727ccd05f8c09d7a6a5c77f3d6fd7f78eee84f8cc0c6dc8678f1b2717c9336b3cb995b5e52b2bdf9c07ee41978b17f31d05ca076ac78b1bbbabb5b2757efcd56bfb41e3bae393d1bdbbd9442f75dc52b438fe6991ccb66ab280072c66e464f17ec6f797568f5d94eeda5f2af9a56105a0497f564595d74936a2bf059dc99e6d316762f) (by decide +kernel)

private def box21 : ℕ × ℕ := (0x60e000005d0000000000000018380000183800000c1c000032600000000000002454000,0x64c0000060e0000018380000307000002454000018380000345000000c1c00003070000)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma ok21 : Closed box21.1 box21.2 :=
  closed (t := decode 0x15a71d011946a584f14f3d4b6578994880c54d1dda85dcd616c2d7f2db033f2b6ebd144fe1761e1f0cead232dc9749f9e2f30e0597b4936e155926a2ac260846ffeb046944c5aa09e49ac96ae318289d130b5182f656607a11035ddf4fad51a0b3ecf776ddadbb3b0c3dc6bbca9c53f8dfcfb1a6627946b031f4476643bdc5df9751bdcf8b6c35a3d55913af34e2328292370c2286150d19dec2bf47ee2ffb3b3906d091898c00d554112eaeed2d7324738e7230a4cc5e15681fe69336de172a782e195c7680cfa4a004edcb760cf487b42de42ebbfa9f728e457612fee245729e54fa38efbda066af7c6c7f35a159ebed661f74a90e5f2f2cacc787bae19a41184fb3ceb99371c092feb5ca8cefbdedc3590ed246eb5dcd66f02772dddb277efb50a920e12b3f13575255db00bc836d677038a74b028a70b5364f1b002dbba34fac072b0e7733ec3231d8a799ab68c09e0053b89d3c6c0b866f09611a9de407369fe6d70eddd4f230e0c9b987fbf045f2edc9b9e0b233ff827f00d772b99670c16adc65837c93bc4572b8bf76b576985d5e63c22325a8837d64abc8ac87a3f781ba232a0504d088d2a0debb89e60c750599953c308f3bb263df388552e056b78e7416d1d01a5d3f0ffb658886e5b40c8c87d8e6bd47607dfb8299011a743e81e118ea807f1e33a125fe1b89859fa5a608a3896a5898f496b9c4345211ee5d9b4672f568aac73ae378f8424b7b4417ff03c77d8fbd811eade184c6d4f7feeb54815821fb7012650be1e2a7e7d256881c8653db15b9be975491d2fc5e911c705a729004caa0f08d0712c685b7fd44bd99ffa791b245a8dd12cdbcdc34aaf5282b033705cb206d5b33a9c833a2b4399b2745e9a30c42425b2f2b95fd9a5b57c138f0472dc9e175bed09e10b4d32c7bb8056aaf4043a4d1312c0f29b6ef6abddc3ad0acf25cdb95957b0fa8a4c16f134124bf7b494f614543cb23b280dccd9fba24c73d756049aff66e3029cc29722e5a9fa1140fad0b4317eaee148fc98e876534be3184620496007999e04f0721bb389fcf2218ab8e971da97fbc509b602763a9435f5fbf85081627448c5fe533c595c5caf98e97283c6f5742dd49ae477fb68cf9e75c74934504177e187f75d9d422e5e11c50d29ae9058632bd3f8641563ea40aa60d078f0963c899fcf1610f18958c0aaa4933296727b844bbed0d95657768bf7673b1592a3763d0f905c93f0a9dffdb84f0b9b5e286650cd2b112b615b6c7c90839339eda6552fba4dfaffbcb50ff5aef8205c2a42de9f7ec173166f70c950454fecd1de0ec52e7a6f8372a3d64bc1680fbc8a88d786bb2eb0ff2f0a14934705961edb21a52e3b26b554c5d9d6ae93fd93616f634f5fa79c94a3cb4ef0ee3ba4d0c376c5f503bebeec9a89ddf75b660fe6e64d0bdbc828f2d04316eb20992f4a055392cb5e43771fc560f1442104e4c46b389dbeb125597d01fd50255680c8c30db9be18090c27dcdf6e1fc83773a3bfb1fe768f41a523ec0e0c5ca5e9d85172f40dd086c1c0755dfaa01c9fb5434291462fa736ad2e7578873de647fd8625e17256d2b9cf3a31814e1b31ba5adceb993588398c46191be98cc2fc124128ec0e4d34d9dc44635545d2792042d2d1441ba346aa6510da6bbe3a3f8ea3b84aba6edbaabcef24534e1f51fb79837023a07d402f126ed6bcfc60ce5babcc0f9b9317f516c438e920d7c695151d5349ac7ce887b718a45426c78a0b81c61ea424ab2fbde5560075051b7fad412c79ae8aba2fcfb09a1f839aec077ddce756eebbcb58c9730f96d8f3e8591a198502b860114d7a3eabdaa266c96c503dd5fe3947eff1b2d4dc4f85ced6ff945e3448183cd8708b812a5ba1b3456f96919e94d4d35b0a79a7ea80e5e43b5043e83495fc3081dd23248deced3dba2b1c4025e8823294a11cd6865cabeddc669b5f46649e810964c8e7cb8af4b60b0a7780b1b66d8951fa8db2b3ffec0ee725decfc04482af1b3a0b2d58df824e42acd4937ac995def53ce49753b5ec20f5a841e248a9ac30eb25058d6c47fe4daa91236bc5d4d7d954e299b9d5cb519d504fdf0161421a0d471fc1800c7939a04308f1f0c994f55638fda9f2040de1c1c9068270b48d9db0eaa458b25cd291fdcc7da94679c10047e437d7e506bbb1301a4c3988ac470fca2d6f73fd495abd9262f1d137d953b032b0c92fe56814b3f27a7c43c1c976ab46c59ebb63f91f3ae67d442975bbb7f203dbfff2fef5844d7117ab17ee4fa5990dd766107b68fa868b197e68af4c075fc8adc7ae5e6afa00e5f78889186bec464ccc9aee5eda46af8a27303854a4e26a6dc83c8f1072c753bd6c9806e281a64b4a56efb2f90ffd9894f77f32dfa490fbf88f0b92fdcd37597eb0d831d07ec105e57b9ef52b1b4af803da57d09d9417c4e6816c44aebcfe0d3c498366a18c1e6137aa2840f930006c178c3065b77b306406581b6cb17b8e6c86ea88920807c0efa38cccb597fbb2cb686bed0ab2e14fd017f9a54d4623954a3e4b7c1bdcd3109f11a2b11783c656b15da88b79c0743e2c7dabc944822408d719f39a6bfaa2211fd8ab35ba40643da85967154a304e7c352c2dc0dea30064d6243bddf1e89b92ba3d9597e020d6eb28125386ef31e74d79c97b3361e9be851d82abe6af7883e4c4f58f0ddf48ca75c0bd35e1074e20bc834187f81fea5e62df5614360231850113d0271f4babf657d213607e7935d46ba008ca64ddfd3df0e26220e1e213a9ccf96b26927d47e5741a57b86d14df01f1b0cb16c380afdc76f831aa377a8507e1612f39319b1770f6543404f2c47a40c869b5d71f9bc8681d7d15038e08c443b27efdf1c45d07f22ac69c23ac1aea82209f079c2adcb4d6b801d2eb58869bf941a36c3681a21a8750f6d14f5530ca9907110f82142a8e66a3fe46a6487e97ad5c49edcc2e850a37359d9e2141c2c2fabf50c7b05d7d223930b37e3d54cb754430c5ba681915be77cc8e6f699b0985a79288fbbe1af56f92ca885e54bc8475c93cfc44c1bb2d7d1d34bdd9eb9d7482d7e0602f54d38bfbabd4741410c16f5cf1ad1ac1870e6e6ca3b9ccabc1188f92b14bff5c44d0b80d3fd2dccbeb99c0b11dcd201a9e6d73cee4b817e05e99ea498716f2cb6a29e9ae2a7fd579e647b330ff50993e861eb5dc039d50895710cddfc3a28e936c7a2fd5cc0e163de77752733a59804bb8d5281a43837274da96333d963cbed0687af08eac5c4da432f8f8a923a35a15cbef4413bf610c4f91aee594162d47c791881fd410aec05270a95db5c4f07ea6b7abc82e08b1144561648d2fc80be25e91403b3f6d83e9bb41aa874d423c0db15ca22875be3ede0c87300fbd7ab89a7d206e3b7f3e48fc3fe1ebd8713382756af25e13e1ad4407ce8d65b2224f4795431f7dc675ae98a266a056dc10646ccf37c0083fdbc5d9221e720de05fd98a797b3af70c85a20241600023c47f64322ad0758af995012e3e6116295fd9b2f10d9ce872039cd58edb249f6f593da3d06162bc5e9813402544a88a862e0860fd6496b616f95db4e495e06ae950c0eb9697affb832c55f0e55b25bb2cf17c714ecd2149e36f938609cd300b7e07d1500cb517b5e23dfab7427192b6e781b5a45e0c40354cadae81d413324942169cda7de72eb54bfd1a10a97911d7bf523b77212b88152ff1691dbf04e05f5b79377470cea0ca4fb1247917099d8e0bdf7ae2fe097ce26e1b7363733de5ff06346a77e2815f1fd5abdb9c260f0eb0bfae6022f1a320062a9b58e0ab59a78d99bffc49a2faf2c9d6f61601cf753c2001d24ae510329486b931d04405650c15863b59370c32a8f093a89e835d3f888df5bab6b1214d115ba8260ca0238252c114fe1436cf1da5ed4b3428fee702e177d62d43cf3e3bcf2884df5ff0f96d3cbb4643940e2627b308eea11f2a812a6d6077752e16056ce99c8c3f65a331865b2f01b47042af67e3c137f4d73dd59d4a1242fa206e5f6e48f4720f973ca27e0557abd74788f00298064b9fa25378523d027f80af505a4d816be5450d8d2da5d41fddb782ad39cbf3eae7e855bf3b94b625cf2b0927b58f0db56aa82f4bce5572bce75db3e3abdebf598c640c400ff5b261ab594f36029716a5e9e988f940275a51a877a997df11a91854d32135c2380513232dceccfde71a2d1668a75ea25520608b3186ee8e464a64a58fde89721326cda37426da7960ba49c014ab1feb2ad5895b9e484faa6bcb88d88cbaf7423cb85dbf2ec2f0e203962ea5acaece4b8f8462f6dd5844c0b2b76dc0e03105c3d8c558b43ebd946ed19cad469b3d00a3951b1aa308745920c4bfab39113d852071770cdcbdadb65b13b4073b0a489cea1786d89f5c5c814510fb2fbcbe7aa0c9ab5fd651baec443c44ef25f2f66c335febe81a8f2117aa3e08c5c798acac318167f1ce4b51a3e0d59d23afd373da228629a2f61e5e0af96647fe4a8a6fe3d5e4256b9c9efeca1a52622d5db271e4c633fca8077951c05a7425d837de7c3d5f52b0cf6c049437cfaee0bbf75fbc7c40678b0b49dd17a51bd30f28e893cc39301c55d3bd6d8008ca93cbd29777668b1491c2646c40d8ad7457c89a728378d065c43bcfb8fb456e19cb88e5190ca169d9abf2fe0fe414a82ef40daadc095a519af4b7ae1b39a7a87d590616a4f4db4159603f9f6197c8a3386e0e238c5d780978bc5293cbbbf28b139c669651b9f27a7d654bcbf03aac6bd1545c94a099ca1584593c52d62b29abd1376938c2d23ac3c0bc307c183c8ac503d06c77c19ce010148e81bbeb010e5adca1ea996f3e7337f7505c3fa2371b737312aa8f3e7abff57d538028d6aacdf70e2db306f332919562c073f12b99d845e2a326449cffdf53ba785f306f61718d83c415f3bc3664f7b686594c01b96970ec00b58a93f1935458a0d69a923563f965ac1eea9cdf160d83861f33b9fb22c1e020cb4e00351ce41fb1455729f3e6e3e9d22acecdb2e39a06ad4bbaca46f8fd685c0207e7e5623f98d10726976ee072e25831667f60ce9fc9390a300a3b2deef2dd7ed8e475534246ae9608c3a664d61161b97b4ad06aaa0a8b7ec870835463a249ad77ff9633a87fd81334910f98d8aae58bf187120418d0ed40f3d39617aa6b2f8082c99fddd55d5a9a0dfb98e2ec2b8f3700c0b895bffdfdd647ab466787d353118046dcb9d516dfb4e793c7a0ace26131b34692c0818182e4a7fba97fe6b26eb1bb44fc28a02cf979b85a459079bc1904b30cfd3f732923cfd5c820e137421bdbca2664ad3c777470bcbce113374f06a98abf50a2888f56d4fd57e059c844fbd587b09b713913b5caa510b22004afbea8dc447318407315e6adf3b6401feb56d1fd96b21c47a33708154722a1c32dc252cf96b3f31e1042f2cf490956113027f622d49378a9d3f4906d62672bb8e813d09e0fddfe3fe3cf4b77f5ea98f2338e0d2ce1b3827b7c2f422a9305a0c271064d4cb0757ec8bbd00173c8abf29bfe9b7bfa9eef853cfe7b0dff230ab06bafda6ed2603e0e19bac4077ae23bf98538f5ae553346de22b8cfb8363fe4ed0aaf5055d2949008da582bb582a365763dd88cd638eea7d95360b6a9868f7f71ae0d6d850b8a7f80ebaf84343c6dab7763d7fcce461f46be4e2616e0efaebf98232c45c6e2d971e7bfefd9d72b3188ca2957029dcc9393b36b68f364b83d37dd30b71e34d7cfa74c356b6214a4c4eb710cde4ea2d14aad2d1b42291b88a8684123a09989b6f86e045c591af03ddd02293be8eeaa0fe9c7b7e2978a96b34a05596c05506855586d1b78944e0372e37638dd9df06b93aaca5748bf960c3ad42cbfc9acddf85a38fc25a3963accb5a5a1ffe9cb2ba6a28a8cf9a2dd70f7d449ec8afef0ab03d144524e804e0e222253b531006a70dad63dcf2a924cfc551eea628624af1e753c9aef3d0375427e6a016c09eec1b0483a317029518e43af20511b029d8aac1e8ca689c224c7f01c7854c07629c710373e6202aba2672792117f5ff311d65b6b439ab4ab8280b8a6567c042af6ad69b5480671bea789ca2500da3f4f4681ae62fb12382ea5867b5a10fc6cca943e842d3c6d5f700046258e59154125dbdc1f68c7cc89362bd79f468e3c1d956a94ca1c94f83285a65da15712acd4f059ee7ec2c110597ac3a197e3ccdb2cdc1930b6f067fa6e778272499afce3c8ca25040b8495f47f66d23d92fa084a6dab05c772ba1d008f5f530a250b1ac2a111075cb5329e9b36b5582998c901bd7f1be69f38eb58ef96daa0d80b8b7689dec0db2af5e09cea5301ab0591cea61752d222683081ee4e1b93bacf3cbc17a887290fc1ee4105b8780e93068fbf59f34beb5888ba044ebb183754a95908bc2b857c1de6934e3af4df127a989242f0eba4a8e5180bdf11c551228ecafd40d7aea67928d952a7a69f3f5a73a1aa813509b408527e073686a3337f8bc91e1c69a6b40ec8cbf4d3e90ebff66b3ab03048d2fd8ec97c66fbca2f7064deabf588265da39f0bfd8feb804facbcf19122ae4289cc82d535821fac20ebde3c7dda25c5aa6515ba81f15f1fe22127ebcbe51118942b848f8156472b8cb140f0d644cfeb3b0f442495adb2dadbbb0002c65a4a5d81475990cf76e3533c63bcc00f5640d6c30e3f974c6f6db5d99f3add3f8d1d57013564ac6ee52dcc8daa015559f48b4ab0cf23cc9746ff8cb82f805e962ddc259e66cd1b7287ad1fe73f0d582ef0066e1a5bd1ad49532dbdd96fcfc34ec5088a208dfa5626f02de72037c6c23d4308aafe33bb7eb5ba200a85a7ce39ba1a561a908b661038bf2e215bb10ecbc8ac16b70002a68db897f1c2b768c96f9a7ee0d86296e83153836ecae980708c47b786baee49bee440c3b213d097a09dcec1d80ea09a77e453aaf23229af406181dee062e1f46182eae58c59c430a37aea6bbffacefc408de7981861027baa1ceba15f28d162ecf0c3aba4cb19b8a4d2467e955cf39bcb22af07ec3d873a2265de63224056ff3d5ce666207a0ff69d71372194422d3b77ab7ecc2174c9d6b948d52d554c450f0eff98142f211e02a370b865447c50823dd88afcfc22529315c9166b396eb2878d4cb0284828ff597bebfdd2708293f50cfd2fd281f1738326296c7da7b87da93762ae543532626923fcda0f35e54806749182de4e22a706ca74a9a9f766bba6b3b53688722b2e7dff165dcd2542f029e509f324ce178cc11e5893d97f0e3d6012901454fd3da84a8544c036314c811f3c5f82aa6ada2b0f24375c08527fac69e5d0ad64f8068d70c6fb65f8194a20cdeb1d3782fa6aaea71968f1db16fb69f71e70173c060a3cba7b6539cbceb3e3c7ffab2a5a05c79bbacbc417aec946ccfee9a3812a5e13b7d3e76e5fe46ad10d534649c66ec33af6925c46ae7d4ba4cafd46315715e277fa1fe918f03a6a2e7015b98788fb2bcebe93c5ca123e7e4877431adfa921b15e842ff506f3b8b1dad6b73f1cb862a2043d956772f76e4c776ec5f9ce2bb03cc79b619cc6e263e264ec0247620db8768eced6fe4d59aad33fdd6932d7ad8f47985b2519810b3b7f70c8dfc1619ad685b671570a7c8c516951cc7d1c441696a439390413211b6bddf98f5f4cb1f3731992baa4bf2056c717fea1656da9c66ae6b7d80d46e8cea64e347fce06132f72b3af2612231bad35e79e80120f15ad708471c0c9c370bd34623d32f5fff1f5d20851cfb641ec4cedcea6bacc1bc695c39e5ed85d900cb0bce404873a8470a526a10b00181f3a389e764f9b89ba90a006dcbaf77f03ca7e3e3100476c78d0017b80bd66b20a7a69908ed858cc377f742a60693838ab5376ae6d484c30a4f33d0c7837cb94563c4d76a7d9a2570fe3e946d05b729c5036ad893e435f0fe12c1607ddda1595b9265c419b134e20977c821dd74224f2d9e3930b7897ee923756011fb5b3a8343fbff45f46e7e12d4af6065f357e8acfa9de36acde0db485e7aa9dcd45b25b2ff921665c3f43c407fabccacda4324771a335d9fc1e88c49c8af7996b57bd26a5c958284832c054a0173d250980831028d22c313ab059ec5f00bd49629349ab367296eae1d23f9589abae241f78b0b30f8848491a7d9b6cd0787847581858ba676f5041ca5a323db354f23a60320d0d508faaf1d3af7df37ce80) (by decide +kernel)

private def box22 : ℕ × ℕ := (0x60e000005d0000000000000018380000245400000c1c000032600000000000002454000,0x64c0000060e0000018380000307000003070000018380000345000000c1c00003070000)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma ok22 : Closed box22.1 box22.2 :=
  closed (t := decode 0x1a0d327037bdb01e0bbe1642b31d8f187bdab68b10e069ddc6a2b5baaaaac9b7e4fe8887c8fcc17878d6cbdc83fad5c2689e49ca57d96273a5e3addfade42686a942cb7caae7f25aeab11930f6f2680684f7da21f6d8eb6a05538fc077791249fad14d64c591d238ba7969e77b336f54876316cef7b623981fee71c9f489d612a197b7f748ecfd76554605fc77c3438ffc03dfbc091613566cffb70db0e7561b6b11fdfb6889372919d51684dd783f21b65d442355af6c860b7120100e983548cfeb452c1da151c02df9ee7b29cbe4bef3de7ce6c646c64975e900ca1d37c87656e49885c5d59f9a4ff34885a8990b904f7fd4804e95a1c1830a596309e50c84dcadd77a284e70c8485dc3edf5a67f628ea0d0a976e2b2949389c3002a2f25e5a82c05537833f864f80cd8600be2e6e2bd41679979dddb2cf20caf5ed0b116e072bb3d56692823c3e1d54a3ebd2cc7b2078fec887247fb6cb353584e41aa5707bee9b0218db65a26297aab6c5a036c3df7705beda5dd153045b52411d2ca0576f4018fda8a1484ca484e07b83b16af1ee8f8bd6cbdb9c142e40e088eb32749283b4b1e8382d1efaee41069473f53d3edf459df712a87c7b48c49d2313fe1b9b5fbec92b5fb90142d76256d83407e72cb930836f8ca26da8e14a06fff6a8c5653f133429fa71a44c88992be6eafe238e7f8d2edc6a6df29ea01fd6ebfe1f64889d6a454bf51d3805650a058724006009cb16987b6ec1b1885e72f355b65337d4b136b0d9ca1ed68e4af50e57c6bd411fbef898e499347410ed51dec494d9f7d7e39fcad794ab403f679af2361352a75eb7ea7afd014c323389118547cdaefeb10d1d4689ae8341f401fe9bc655d2a9a1c73e3754ee00144e179f9c1d737082033bf3e8db50d3597d2600e4b3f40c62bcf0f741c4923f7baab692ab5b695e5c1af22e6376beac7d9238aebc094c8e62097aadac70f160d0e1bc6686c47cef8b3547c2ac05fc71757a4726c3393b20f1032acb47a42cae907d98e952404b3f8449b7d4d9b5afb999f70fdd6c62cc6b261a6bcd50c7e6d9dc1b5ec3f35b99ceade1d9c6d4c2adb539ada9d46218dac3d6aa5ea8213d2ca8108a6d00117cbadeb22f89ba565e337605a826999b91880d12e140f5462584d85d6227f13f7f90c96846ad8a18e2ddc9cf33f7d9c625cf043c6bfa4b0c8a94fbc48c4df8f3027c1762803dabdafefe2b466a59188d168d1aded799c8524490189bd7b7f2f041add4a585a8a5e866f52a02c2112bb1365ee30e0486724654ebe999d6fd28e64514b88498bb4bfb789824a283de129c889dffca454789add57fff472febafe83c70ce235b12eec1d0e4a6cac5b37058b0234356b278517400a631c18b6807b0a940d219aea078c02d36831cbd1153e5910e1198aa52579ad3ab42c4d3f7b0ebda6a63262134f4990d653db151691e086c46d0294ae000ca8844f858a4cc8a4584f70c0cf5ebf152a020048fae96ca6024289c42e8895e0b85828c35c641d855fa9392f1bf5862127b401ebe9b113cc4061eaa509bde6586cff44e5592c9734ae2ae99c306ecf4bdac86e7b62c59acf0ef4f95afb014bd83a0e358e3a4f18815598ef5c586da01b77a1743c981c492ccc1f0241a3f016bc5123c27af2ef260c89d6889d8dcb4595ba56fe196fe30d30951a7d79dfd201a110ad4611b0e092c54d32f6f40f78b49c4bf117fd5b9c8b37657b46e4968b607097c54dc6e1c2a2bb4e7e52b7fafa884544f3f6a35a980e3306901ff968101b17f5fcdc8052d81391a114c5e3253e276370fff7f4fcbfa4706f13993e6fd252c3bdd4772e83b636e93ad79872cf69ff336a3d81d544127e7847062b4a89a3b4fb5c2c9df3c97bc712ce6ed708a0fb1d46b8f62d0192f551f6147e8c33aad7c8881d86da89cc1254b29a22e51f63c047e641808cf0b13d1f4d3fca306ff7c8c14328c4b1e4e032141c7) (by decide +kernel)

private def box23 : ℕ × ℕ := (0x60e000005d00000000000000183800001838000000000000326000000c1c00002454000,0x64c0000060e000001838000030700000307000001838000034500000183800003070000)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma ok23 : Closed box23.1 box23.2 :=
  closed (t := decode 0x5f418c7025cbf24d3aaaff794567ce5e37112ac17e7ef170246d883427fbf5cd49024737eb672492f3a9d6ec6ec038bc5c67df79c073bb243c3e37a049b0ee082ceac0c0fd1f146c4c0de6f88eeab0c99e6243f1de8f8921b1fc1a69545b5ae37fb935dca90c8fe1bc3d52b7cf4cc8c4f4326af86cc0502bb96a21dd17d24bc1da6f16190916f9d9a8ec6561e22415a0353fcb7ff16302856891364303873446ec451a81063b3dc2232a369d8e0c64e186d6b486648ed3066208a5d658de53ed4dcb1842a305a1bff0c1397978f9365b7ff83721fa68bc88453c587e19869fa96f2aec2d7a5312ec68831f28d35f899e0ee0b24d80bb308df1a4a33b5fc11342edce648bf9f0fc210d02aea6e8d5121bf6b7b980603a1772a17519d1665adf4cb43ccc1a4da5bd017bf94854a7a30f963dc5184eadb063935b79583e61e570b2bb1663c9841afcf3502eb84866525f45478372c4c23917c948893cfd9ba523285f850d6d644ab21663ceca2b82466b065621ed60c2d005a47335e063c4cc2ab64f591c0b97a8a0ee19ea497e2bb888742b8eafd89605f53dc27ff9f3bcb5c3c29c0dc2b1408a918e7fa8ad2088d70254989f06fba9b58d0053721a38be4b3acff0685473b209b0ba7c2a04009a7095f4714b05dd555edb6d5b3de713686a5c445f6f5f66b9c50446132eca288aea94184a39e1b34a8e385883811d30c067884a56a3abc5e44d9d142dc9b7f4f744c433bc03f8dc8c3086a85de6ac8e081e94c6b04e718e8ccfa5e7bee1e767c0283e5c216f0d6f3dbf49abdc297bdc0af98deed9901f400c6442095a3f0524868dc2dcb5c1a9eab2bcab5e04fcdecb5e5ccf9454945853d8f90b20a7e21695eee8863c8d2be08fd2fa9e8c713ea96d7b1fe29987a248cad8bfb18525111ba7fe55c3a9e5be898198b9144b9037931e7028400dcdedd73648bb339623f34f5606a8c48b488820ef4bc830eab35b884ff4f07598d5ccf444e6bf36836a09c798f91b242b410066286511ff8be9d1e67208e2ae1719e8bbc73195f1d23952458c4237f1933e230054d489feeb335ad3e2c8b7977831ccf352c31bb404b68ee004b541e4d73c8c9891de2fc999e72a685fc3f75f0500496890503c63d6c618c3d8d1890c25f88a0d87804432d955886dd4434fbdc03ac0142d62a5e6253db58c0d18baf1916a47971b268024b5c0fae4994f55e8437c2df046281a9cc6cfc8f1b30edaf06ff87c09d4eb4a15e857f48681fa2e00c1d230dfa81603492040f5193d3f684be3e4a2c1b5305a2f75e9914be11a0c31d898028fd61e8f2f9a1e9dc5136db2fbed462338f6533ad4b5baa3119ebb105be35f888589b6456ce143b127ad3fb044d2b7e4cf648f48891ef688eadf25f51300728f08f845469332a01fa2eac692e2006646c5832e67aa381c4f6af421c09fc2bb577486b1cfa3ab056913eaeff88eef14fe7459e6583578dd490ade60ac8b17ed65824222dd90eacbffb3a798552b46e226526069f7932196c6e3247c996d988e7077c7efe9ebee79363254023c6bdce535eb844600a476977390f1dbf42eb950b652d371c123f283c5509e5559b5ff33faa30edc9499fd823a975f967b7dd2a68a26e6187e402c74e85a6abda1b57a25f85833d9892e5e7da49189bd85de20d02cf454dd5a31686fc0c1827d64ccac5d3d706961ba1357e0f16033179cd07154c5ea613e94e408bfcf359bfa591c7427c0f6b8ce41b59fb405cfc6250b2604b364e3199865632ec9368208db67e56435d2818ee0fcdde92401bba794d6d389a3cb1e7cb49780a62ee1741c80032aede79d45ab75d73bdd3d664ae5886879ba5b41390255723179cbe22973b014e58995e9b4eb80ab86e4150149e667b037ddaa138d93d4a9f85503aa1132732b54f4d0f6f21611edbee05a3290608a960d4af9668355aa048ebbc8949f5b5c9cd5e84dcae5696f028551dd472447b5d442a08c758f9f849b29e717b7cda4577184c7c2245ab41b3dcd2a4e057eaebf8f208f05c3894ca02bb38e84dbc8cb0e7729a087e8b8d84c269c34d1a4e708664281a31585bd4438c769c435edeb281f93fdfd55bac3b48ee229bba439fdf91666d991daa069aa913f1ab1ac8e76b2656a9a29da809ebabb8d0e2addc40691af40b30754eb0da22322fd1f3c1a499e8d3a5c8d0cb96846ecb87cba5dabb2ec20d2e476512cfcce8e4223a269cee8b149463f97662ba8f45ce68744253e5591d0037a3cab00b6b7d2ced8d5f56142b719a061fe7fe80268ea45f9ee8bd0dc5f316c60d1f7b31368e1e8e5a185ea5a6d3100ff18d5094e4d611d2f3bd5b076153de6f8093bfff1d8516ec912cf6abca07a5d9b84bb3ee599fe970cba1c7ffb70af942510135272c13a00f445353b91563dd6ba7c3afca1683fff8bd362885d1d59b606aa01ca34ef66fd68455912996d459bf0b938c1a917ea9f718cd5a33ba230eadc793965511b8dae3016003896f68f7620fb7e42ae1cd5383b074e3ea950e55732bea34d73e6d916a43f89bae2975f1005f90985e1ddc3c218e3899437182693cb63ca28efb40f020615cc7233fcadfc8af761d2cda95a60bffa525aa3470337811bb7304f9fcdb081f8e2272cd2c745968de02fb15337dd9697c1795ecc794489b5cc7c6894b25c8477b8c195d3b289fe565a4eb99080b27f44bd11f02f7dbb10079f0ee96c1735b952eab48a70654d32dc6f74a13328c9ad82069a7dd244baca5784a9177a6d23dcf102c14439c3175660c0d76fbf751e38a1a7e72d9cd02e304c40ccc334fb1cc09ffb8bbfe61548f5b70cb7c0e3b77b5b0217f8e3408bee8dc782728c6add856ce9bbcce2913e520fc77ad960c76569188cb206de7cdca2cbf11a77a93fa854945448699f559f4b82d91f397da0a08e30952a3219bfc6bd9d75e047184cc5825c6453c525ff227aedeadf42533464e0564bb3b73c3e9b1502ea7bd085ccb32b41e0d0b61e24f9a51f8f5fb427326b91c8954eb62e32611fc78203e89ce4331e3e508e59b9dd05c931ae0d1be98ce4ffab6df956c98c735733928fc7f2e7f73d3e92eb22375cc662bf43dbfa37a47d733af79b9ffcfab4df9a17cb67e00f8f65683b6a3aba934d6c14fe9fb155057150a39037a9b539c91b309dd921b6dfd84b91622f3378127417ae1c872e5e8e4b4986cfcf14ad9451a0588206af2aa66337d3924142017cb0232e158dd31b91f9265bb45267ad7f6f094a3bf159d27b61e4552ea33a1433b661c785488343ed9fd3b7bd2f1c4b5d88a29b169f95dae77563c71c855a37fa9e8ec8068ab1f848cb9a4bb10f6cfe81ed794595263f9fa0d5da00a907b0efe0d7845e3b4508f778bcd759c63fcc94b4150d60076bb448a7dd021039245ceec38144f6629be981adc9c26e1e4488eabf4881aa98c729aef01fb4ca02b5604d10f7809ff0bedeaf521af6a185608414ae98b0e5919d290f99321c3e07cd0e4edd1eae67620d7e7f3d1405748c464fbc00d47ff772b786216f4b38debd36d218959309614613c7d7641aadd54144bb7d95f68600ed9b3a77e07ca2714960b5e43f304d619a3bd2315229cd5c11882096e4d7b500cb0b1b406100ecaeb07990a8d44ae90096ca56604b7e0f222efd46f0123139ccb1f355592f08184d0be801ebde1ec0ae4e09e23164609f4d704fd637109ac43b5365531a5d957db3838c7309f6b661c0094c714a3bd9f25451c6acc08c7db8792507439bf0b2b6820d1e274199fe1a54c38763438b9a4afe5a53ee1b7ae2d6cb5ea3101990094a670eed30e232f547d70eb0fa37a0e8012c5716639e9810d31f28e0ff22b44455a947638285160fefc395290cbdc42dad141f6088214844c3089307f306cf98b03a9f3bffdbbde368dc775d94ae79bdee41910c35931111c0c2b01c670751e38a4880d8a281cf7d13eb5e7) (by decide +kernel)

private def box24 : ℕ × ℕ := (0x60e000005d0000001838000018380000183800000000000032600000000000001838000,0x64c0000060e000003070000030700000307000001838000034500000183800002454000)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma ok24 : Closed box24.1 box24.2 :=
  closed (t := decode 0x14d115a2c4a9b03825b0d723c7c69689707b6b868ba0ad552aaf6cd16486634431ef0627be09861c29e6a4d0c0b9100ce859a5f2428015254dc918ed34c3b98f2d144991c402b5f6c5d1defc848bbcab3117d19d503df548546b4cd77820f53ea071900ea94e7fb16d0a5ba38eaaf5453b5821f7df40704f15ee1e455cec38bdb06a2fbd619724e0c5e57f2a5819b52d70b94c0ea1b32c75cc3adea38fe18970addcda9ae88a0fbdc4b4086314bf924a124eb2cc29fff01c635a38c22fe673c388e0c87c38c8c5247573bfdd1954e1fd85ef248749cf024915440813edac8c2c625053487906b4c49ef4744c8179e4a26c3acba67cca32dbc7ea74e63d48d10518945159d8246dcbe16ba90df7cbac2c48eaa02496745a70dcc1816d2f49f118ba64e5f87d04fc80383ba8b2a9c252be0efbac70e2a61a116fd3e2942f363bcd83126e8219a4b204d621f0edf3890c2ed997a18c6ea5dd9ec3a1f267485e47ee133d7fab5dd7c9e07a3d883ce1661af142c7dc05895df105aee27ae4375f5c73791f64e87768c4453ace0ef9b570321eed3b2ad8ea72b399499e1b3345f3427417d45dad3a09b05b9d649a65fc21d6797c70183e55355c0797bc8d417bee088784d830d19717b067f451d8d0c1db74c29442a24cbcd7e61552fc0fdf16a70c74a78bdbad4307d7b4a3431bf9a0500078dcb8720a0fa19e9f75b6bd2aa3d186df117549312fb288f69e6f4d279c434321fbac6de014dce4f6c0f69c73d9e0de5c217b2cda0e153caa695ac4b2652aef96b47f601ed43d7c1c1661e071412cc32c3f8b3aa92316f6c3d8d3eed165e95a59ed28db99eeb19aedcd404109423dcc3745e63c18de91852eb17532eda975a4fc90cf9d4b4a76e5a0b81771626ae449594e2dd880fab07802c7927127679bce2db267f78e21f9e3d2bb47bfa4a88a4574a4149d3d25eb8a39895c22d61503fee4b87cf0ca8127391f1b9637a9a9d0d49289bc9ec4940d35b0c2723a6cb4b831fa80e8192faf5f83f83fd7937dd021a474ee79408098db79c5fc85c50b9a71df2cf2f7a82afed04b13a5f79d1c30dac5e201333b79561adb2e69deb55a2f0d0ce81fca44287dd514d6a9b13ce4763e75329c948afbb751fcb1a8cb56bfe479df7674a0b1527bd965f84670bcff35ee7f96d69dc637dda4d4f2a93c7090b8974f47535f02405a22e0e57fb9f706fb3e8cc80eb70a1bad31eb0b36ffa01919fe7aed00e2ac21ff9c5ec3abd17a421ea5328fb13495e2b23854e90a4ee2ec4c57f7136b8fed0159e9cb200d9b3f16ceae72959d533a3ea5e87f35ea0ac3815d1760fa493b46d00d15255c33073ccb1af4abc30fd96b9a8467c37c66c180c7f34a605beb4a6092de061698078d9c2209b6246565dcfd24d61f95d511cd48dd371be2a10df390f5911fd6a19514f71b371f6762adb7f95dcc771dfb95a6ebb84e991943e6b6397a8d99d2b082695ec370c4740b1b7cdde9f067127e9c31e0453fdf8fe610782a401909cb847f6aab7d6536c13d96ab4f3728623305d12e757a0f1bd207772c2c14c16714c8cf6c1dcba0924f4ae148ab75ed27d4fb47286a3cc4dd53d9c6fad1307e1bb704c36fc363d003b32d0d6fe8d60fe7903c1b73648a2b431c9dd09d6b57f2b8a06e39d0e6e4b6f3bb31a1d73fc9bdc55fc2c118425637cdf294b3602f3f2b7fb78a87c4d5f524dd0c544b4933cb1b5623b2714c91e30f0c19efcc3a57cd914ed2222518845c340e991edbc8298d32ebfd521811f6f0158bfecdadeaa9db7a1efb2ea3096aaac741161dd26d3a08d041dd7e7e9c6adb7744b899624076bc08b66339edf3b6be7c2281bf541fde294f065840aef399f19ef72fc359ad3425b552b1ed3ba1951b5970a1512343938a222e279fcefec9f9303b853a9dab9cb755f79116a73130197b4e623535ff75beaa2a016a00c0baa7690bfe18ff21e7e45fd97b95b88eecadae35a69a71f88ea01baf79580b434b734d39acd3c64c966d90170333f59f9d8dd57b56f3e28480983a80e849ef6ad5d7f902825fde588f3114333ab109ae5837d2f0bbb3c2be7cb4154e3084c55cc46f1939d8cdd0279b6e9d7482aa1d458a0eceb2ee2e4f663d327d488b9931ed4ae94a4e0382359bad2dd2dad13c495f0d58f8c01bc427c3b9c9c593384f3894ff09eb8ae8f4bb41acee205b981ae80e092c1169b09fc4258e57927b529cd198dcbc2bca7bdea8a8c82cf5f6eb7e32857fde330273930652c697227e43d14623d0fd0d0f8f4d1e5c3a2f4a1b933f60dff85ecafa51aa15f5133a3c58b5b82936188a056f3a926721a09e52676fb27d23d3c1b14fd7b409cac165354cf9f3488133034414ebf23437ac62d33ca1d4dce208c2474e302d70fa4231eb0ad8299969fe860e02bb7fe24e4b9abf2ea634940d26fc79bfe1dbc47b1ef3e6aaba20452df57e2c1d9c11b026936fb02cc5fcf467986137d7301d37a9b3cb156a13df) (by decide +kernel)

private def box25 : ℕ × ℕ := (0x60e000005d0000001838000018380000183800000000000032600000000000002454000,0x64c0000060e000003070000030700000245400000c1c0000345000000c1c00003070000)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma ok25 : Closed box25.1 box25.2 :=
  closed (t := decode 0x31d21e4ac2060119c5f837dfa27fdda46f99c1e65e742c339c5761940a7ac29da700713ae1bfa9f329db05e2067dd9fe48272ad6a4081516e64851a60603b8128faafb561030113854b14421d1264608f5fe18aaf66482d4729c4daef852d0ba4e6fa2cc6e6c5b369f5f56ad50f3b74ae64788ff64c590df3646961ce79febcf55834078ee3072d92b19d3fcfeb6abd9f609ad09482cada86678388d54079d1c5dea554193c524b614ba444233ef9a7fd41099bb107b5e883d124257003777f49c4f7cb8e75b0393a58be4a952c2534915d481553ec21ea904002966511a33a690c3db7495464b1d9aa0935125722fd2fe78d8967ecc93cb6469de1e3435ee9fc038b1f58f5de33c012e5482befc7eb9f917671ac0055424d7893a8165663cce34f613799b4da0c094c9a7c4a777ab60bbb5de8670aac621f6fa8996675e75756cc72390e889c04a812894bf28d7a3f1e391617d9200dac76f6dd32c407a1dd44c0de5ab59bc160f5c5be5945d69c4534c8a0e8e99fabaed1356b8f96afd2d7db0d4b71342c4b841dac3d7508d41739db83494e897abe05b364adef79be0d0b0812b2269a5a425b349b1f0dd98bf033fa02404f69ee20262b0583a06bdd8fab6e212331666c02179ee4cee10da362ce3dfb73c89173fadc072af1dffc99d358848cfa146d0912f2e0b9fc3e0f60bbb89c304d98630f0828b27b1bf12de8eedd87d859c550c7436ee4d8716076af62cac0ac8fa6827c1f9fde10453ce6a92d065ea839aeda422a688d8c1d1a8a213f1cc731f155937c7110fbafc001ae2d3a44943d245f29c6fed17547b36173ba5a49fdfa7213c9d6dc5ccf56464628c43f2e211b091e069947cad6a36a0504a2a4be7e9a050f1e5200581ec25dcee5c6cb6636e8db7466400dbbaaa4c53482f49b42beab0bfd985e677a9e4e81f9f5a467ac86decf064f7912da0926dbb7f873ae07efa3adb9f80ca339880fba94e5e6a0230db7bf5b0eb9ccc41d959c37cde77ba9aa591d54224b24d9eb67907c79b1ac9fa7521398e3b28e80463182d2425ef596febccecd213988fda880bbb6670b82fb5911fc0027403c3e928fcab008b3f8c325211de92319a2445aac592d90b42194c659a2da7bfe3afe17d1e7eced95a922f04ea8b1ea7ce78dbaedae959c3f549821c14f35eeca516bd381cd3e3008cdc0a4d2f7cbe20306a81bd6c1cbb5ad379a3a3e36379890429b5684b76a3dde16e75a90d6f8eaa0a8a5aab8873934ec023df4470753fc6b5dfdb1f20514502e4770bf0f83e4b9f37f966dde06e0035f59356dca0ebb56558b136b64d27d61f3aad15892acdd27a3b5c388afc4191d3bf1a0cf61028c43adfd3ab04f84083c1bfc139ba813e3523ea49845ae1b3881bef449f8f9390de8dcd155ad1a4e596b302fef6bd73a8ac491f6b96b4fb6a747772085dc3f3f9cc427b269053720b93ec23d6b4613784e4f53d52594757dfbb2628991ca87b06299d0cb3a39487d7f5a02b3b05d7758f9fd95b6c123949053d1e41b8cb46a4cbe63b5ca93ccc67c8e7956c900e8d07380c406b039fe05bda98d4a810c34818ffe2fdfb075dac890b1bc37f4864c0e93ff3e0ca00f8741b6c13c6d0a838253b58a0a26b7283969f58f920138e379ae961207ee656b8096e2e9dc9eaf835246b9b1376c78c7997e69b8fd2a7d21193020e7ec81ce48b1ddfb9b4795e1ab96fa7f18e63e721883c84b6062617f9a0f6cd4b3d191cec45fcc4bd692142b15d66c62f9e76463193339a96ef923c344108bf09853543781b6bff688fb03e3b830518c2da033a43d2a8ac75f98a5ecb133fc460a37f24dba5b2abe0410c3487e0ea08fe313b91db9b4aae951382f57380a773012dcca34ed03669bda9ecc63e11cd7128a6d849eae5610d7962de40ed6ade4b10a6e699dcd06085cf8c1a2418baeb7abb4f35801bf06f83c5cbd5e55ce419c981c41a713f182f009f7578288536ea5a0215b31dd86aef9204bb61a023234c6acb1b47f1234509b4d3132a054b0a84149c1adc97dd312f38652edf7a20915ece76c0a337f0a7e334d8c248b00b9a04f739110cbdf74d84fc1a6a496dd75667d76c426ea48156a7e497b08d0bb923f05308e3bcb9e259763191337ba95dff8ccc17e985ba40723d889ef6e7f3c19eba6a0e54ab64ac2bc0ca00af07729df4bd65dec06715cc531cdcc63da5dfd40c43cab05ca4dd56850e52b790279d96940b9e6a06346017b57172ea8446a791db185ff03478f92179b8f19cc606f9e3a50563cadae8f5921cc1f0d07513d9a76f5bf9c223af11589c5e11b8c81795ca02a5d79af7d9d0a763876f43f41c59fef49b6961469e6215e9771761492dc10081405dba5ad33c1f9e7277070abea6b895b5d16be8cad3c150c8a3b11a57b43419d6a9b8a94b087dc25e311648c62789197cf1ff934dbdf0627aa7473dc6488c2d118d324f4a8738c1efc1c8b654c6af022d28275ecacd1386c66a3fef17a5471dee546ec1f9e4c1f452162f9d58c7edbc05f3f04809e6d2b2cbd12c8a4c64a2772e52be497c6210618e3d0f877120f81b1ef848abee0b529f0302d2eeee0a43e79ae0139a1c1001aa4f23a2348a87736e49bb1423d40d8330e22634484e2373bcb8688b3a28dc3a5584631cce59302a7bd2067024abab63e495fd4d3c5d82ef1e47d72b119c17234603772d955b821768ab28f65a07bc3fd91ba035fd79f14f945ed6381068ad8a3441ec742bc5d7d3d605f09a5fbf7c03b443e53d3e7f35d1d55f67bd64a9b5f7f4abcfbfa277531793bace9e89b7e8f7874243817dbcf81b381bb5e411348f6e389b2d410a51f630213e4391a3f31bf470c4afc0832756ea2525c53b20a1dc745fc6fe504734b45584e633af621482671382d0765b9183a765be3dff7d7ca6bcadfa75aec08062d5f73c9608ff708e9dccc45e306f358c326c647b81afcf7b5b050f13581280c10e08dda6509c30b352a3d3284b30040bad49ff7d0efdeacc814b60384104e5ae9cd1257983bff422bc3dfcd8ecc10658df8668ee70db76d04cc123fd51ddb51c4d4bf88dd338e1a0c203f5113ce076233726186c3438d3aad891546cd31ec2cbde0e4e853dd7510d37a3c4cf5ec59bec11063a0d00cdd3e2887c225a878cf956b4b93079d422527ada5a6bc6364175a7ea1d52af414e3ac1ff93008ff82c2d8f319a60b49d446fcfca06664fb21f13b9e367ad1b71cc112c639c5909de82071b19c18165a4643c6324a29ee2bed4e4261ca1dd1bf7ba13b7d97d6bc26ec70740f1480b417ab09f67a5b239969501355594a38087797161623da1eb82e5db43425029f9dae75327400ac93298b018c4513b9c3800c410d6c95529692ceb63a96aa1b7078451f83118b050d6506d70f001d1bf1c866041a1f7306f41339707be108352c385fcbe3e6459fc8db006e3f31f6f212eb6397bfc5731ea0400f9bb522254348349710cfde42da0543f2f151f64f36c093e2517e80a37ebd30c96713995d3a58aa6e0db4d80717fe3519c1d90446085f021562b1bd67960cd93325d9d059b18b14ae82eb683800445aca1679ee469a5f5f832e9db9285e930a7f8e4854b9f2f18a368b28dfdd13c27b88c640f0e99f107b016a49b25a202bab44d85eeb87d9c74073d2a8ca64f1be756dbff0841409dca294d6449e8490b878bce6bdcac39459c2c3303c1d723802e382dfa99737854fb5bc5bd7af2513148d116ba5b6732a365ce8f49609aca8553d20de2093bc77833046176438cb204a85b27a40d54732b73c2450ea847243d6a93868698aca08ab48615c7a130b84d24fc466816992cf49043af64cfd9168d84db8cdafde2901b2015967df40affb50bd422bf0d31b460fa723dfb2e11aeea854484513658ee7fbafb6665d0a2c10246e4d3f171adfb8504a2d9ef58d7ae20355db7269a89ead4ab62c8d4219ea5518d7556c81e74baa9905e2c0cac5c51920bff953f50900028bf50ded53a92ac7ba697d77884a9db8dab8a699f0ab4efb4ef6fba146c512f27f6336287400195ba4109a51c062f820b8a10d2789d95ee3b8dd2b8550c8f3f0e8177843146ca8e2ac3dbf24923a5ecc7100d6182866eb19ef564723da5f8f48b07505102d8cb421e285f8da8d587d881a25882af9c1ac8384e79f5eb2fd465b48e017e46b851effce7396a7cca9cbb97020f4c2d9feb5a20c8b7e11c3cf5ce867920b6bf15fd290e4396281730d07cc7f04801f79bd8d932b4a7c4a28317001075bab65b48262d127200fb42674506860c282587699bbea32dde34edbfe0a0f2eb86fef4455685ee51be2e506ed9969219aa7c8ac814a5f767f68c56ba953830b677d5435c87b6c4e19f74dd3c1e6cfa710ccbcf8589806e347ec5cf8f05356968e7dc87ffe792cbe12ea560aba13c368849e6bf692c8c399c9c0432b3db93a894bf3f8d57eaaeb6e2a388537d08d9120d82d8cbe1300eaa346fe8f8f1741a40188b4832d9eee36896f319a806cb43ea2f55d11e68e94760b77bf55318a6142f970afe74061129c6d63cc799a27652902984e3d718c1a7d58d9d29cdc8cb5c219c8218dd4c5d31676f30dd5be37b59fcb8e969879f7d48b8ae0e7723d8c9034119d1c7480c966e82b9bc2e1c237a3131e73a13183210a261736a28cb1152bf24b92f873d05c6a98449e2f48500e9302038398476d76de7bcb415e336c88879c8315ee33265f92cb1d90c02c986c2c838fa4766e477081169731a930596c9050dcaeaa2eea6afe62a9c6ef5dba6dc3fc16079523427ed5ccab6232f963f00ddc9d6349aa8a9f6a14fe1c8cce5c8a20b16150fd67d6c82622282deaa907efc5433ecd0e0247ddaf4fc41c54a4459859bb0ec081f25b296a505a8a813c491ff7d99c4f846389df495661fbbe3932f84943c3bb663b4339e71aa2f2643fd4d65d93f4ff4e385fdde5010b3da373c1d9c73908cf68acee6dc3f3d8b369986b63204f77dd767375cf26905a2adf980ec8afa484a4edccc2258fbb5df40ff07ef9c418cf05cdba4fe2ffac098de5a4414c2bf3b515c949b74be5ab6d942b7a97b383a786cf8f4cedccab98b516edf79846de874bc5973bcc858311acd76905e0fa006cfadc5026a509916ff998603b867fcc5109bd1b8d0f9e34d7dba5c3fdf6b2dd99978d00fd7ef1f31de233ace4995e61356a3fb8897be67bd8218a5c2c130fb30262a6f97c7c2e24df1ce7b01c57abc2beaae657d5dbf7a13178324c4d3f25e38f5e28586d2401a6293bdeb0292de94490c5e9eae98ee9d45125f296cf869b1d7d3d4a76eb209c6cd1f108ce38) (by decide +kernel)

private def box26 : ℕ × ℕ := (0x60e000005d0000001838000018380000245400000000000032600000000000002454000,0x64c0000060e000003070000030700000307000000c1c0000345000000c1c00003070000)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma ok26 : Closed box26.1 box26.2 :=
  closed (t := decode 0x569595d76120247308e5b06e05b5cca3062ba1120c84c58fbe30055ebabbd16616784e5f8f915bbc0c611fb046aac12daf84e110cc3b9634aa9fb69b423b6110b1448d085a7a00c36b12bd1b1f2e0eacfb387e6f7968770d4460ef1425c8ce48fad37ce472f7bfa0853666700678f94e2934a70382ff3dd6d408cbc254947915f90a92e43a8edb87b394da5bf2acd4b824f9e1d4241c035dca5378ea96e90c78f9823e75fe244b2b0ba2fc71e1403402a991ea9cccff7778b1a31b95ef78bdd7ca6e8e16d018f58e9d1eb37f9e745e3bc93184ed31029153628d510a6e314e227a8d8f57fac0df09546d422775ceb4351ba66a2cd1ca26fca1ae6b075de6cfa9d8034912b9d5abaa60aff7c0d00430c7dfdf0f18af797a28954a5d80d0ba41885c436791bede8d99e22df56663ea9606b285649c1a66a475f1766cff725cf2bec4f1b80d348daa7e529d14bc856fa71c71ba44b5aa19d437193be580fb3acab10f4cb9a87d7630ddfd38e9d4247df7fcdd09cede61199c81c69c11f14e92aa65d6a3bafc98d2d0d2f1ff06baab4eead0c4a86e29ac3ca75d42cece2658ddaae0044790ce65b9c48d8a1fcf59798825267557631db7cc5af4c525773746b0a775a7cd0b682de867074b159d1ff19c1bab1fffce09e273c967c936201cb2ae7ecff023b79549c72c98d94e78dac9f4fd66df8796f1d683aa32a84511c5d73417d7eaaaa99ad5227a46db539c5d7b53bb8d02348dff28aad8030826bd8c2ba23707acae6f415a2bab02a8f1723f1f6dcc54ec2d451bb73a580cfa73904a12501166cb4d362009b66b8ea5450139ac9a01d8a8a7fee7e034a6ddd0f6c58b714f8d1aa5c7c1b1361f27d71f3177acbcec17b1c7bb7222b498d6076938338c4fb0a5d97e7e769ea5fa914dbb15f29cd720a42bd8ec666702402d9612dfca1548c8ea0fa2fdb6e128abefbfc9f89fc9c8510bd33591b2bbdc18e616107477ede4c7d48ff35d7788ad03e35ca2501dd2c24df715f18a20ab0ff6f5a2b11bb61b3ff2eb51b5000f9adfd81e982412b82ec602712935c7c7175e8e32de580da477f2ba5ac4ba79dd347f7ed63773c3d39c3c3fcc21c56234509f892779073174a2e3704617c9ed034043e08a1d6e9e9613fee8a92a9c89cb60ed11945bc4fef32bd8a230fdb7b2ab9e3657e877bdc9c8eb2492517c40aee878d0661477e0a4b1102499ea4138dfb1b0dd67d7011ca1d577ac7322eddd2dbd60fbb5288ac3495e7d6fe04c83debac7af444fe3cb413cafc90e41d23b4894e7efccc854fdf9f8186ae69b4671046bfcf42b8b6e71ea633a6adc48b862c2f37b0a64fc9b92e57879a24ca252aff3622305e70a4075dd103487e52a71e48bd828d6808a9ac739d3f1a090872b5e25843191097be3fdf32ab666d3bd0d94019e6e746d26e88edf07608ac1b19c30e0b8846817908556b4cba0d149883ba35a1e690a0e14546f163cc16a115e940d5f2667ba0097d90f5c655687acc21e4517cb3e16ca5f890e9a1931c4ae3a21015968b1a2de61e42b452b0763200c0043f331941bf7f94e5fd4a8a7dd6dd94e2fe96fe60f95008bf9433e810755f3b843bfb8898d9ad34a0540af1dd73fc557acb8d48d883bce6852d940e5bd8d777b240335881f8d8c5ffa32ce5f84821756c0e6cbab5502f1e38bdbc86011809ce9f9bcd509f1599e3e32c7e6b85e7b6042153e10756e507f32faf2a804a79035fdae0ac6f89ad9e863756c824e8c8ed92b35e35b9de3d5e775ca8f1fa14db02bb415583de43c03c68746aecca15d7128f9dd825e90256223a1840d49507863bbe11b19de5a897e136801f2a0d40c665077c8ab30a11d3905a0e678922d7ab70dd52106c70646eb44182b6cf66a23798bae603fbe05c929942bb36a60c800a5dc0096c850bfea12892d601ed2344ff0d392819167dddbcb0016679f0e369d87b6edbdf9d335c1a24d2b16f8c273411ef25798922543cc97e2fd45297189d174470a81af1caa83cae2c86186203ee4a4e4f1c922fdaf921f2c31459b8f06384dcf77ce1d66027bce3b568885eb21d1a877fb0a7dc69080de53d817b5a1994c19db53e736486e70772cb8dee38306d3e367481a834503c84fddc5d7292a3cf1984a0f2941cb17a677ef0c3aeada133d812163cbef0a4b07cfe7a9dd51a8bca777dbf0e49397858a5766c345419b05d971fdac98e0b1c6280ddfa4430f6df046a001cf06c3bb6777ad299ac8e7d7d079a7777ff3924de9585e3553cb5db9f320d3fc71c3fdef4a596f1b24145a6c22bfcf8ed2d1ac7b0ed552ef8d71f86aa75862477f77f2da51a4abb577317f4f658d7026290fcea1d2ae31641cefc1ea70fb9ec2927d52a0176f9070e090acde2ce6a0f7dbca37fd0368210ff4533d51ab655bf810afae6ada39a2076dafa74275196b407eca8c8f0e47bc194d6548b3cdf6bb7c1714f45816b59ecdceea9c33bbb798ffa0e4612f25e82408bf9a699a23eac56858607ff1c0aa36f22e8f9c69c0753d7f638b789ba2fd6742d48933403c56d3bbfe3ed01d73c9d97b2eeec5f0e81cfe259e9fade2c3ed71d1f11d258c90da24540a1653bc88e83e154eab275c307e4f973625c511b53058737e4fda6a5ad43f4195de9d4403c425b791313d37bf3ee1d76a8ecda949068016fd2fd79dd1b6c7c2f4217940c549232d0c4edb8c878818d6cacb09a773d0464a34d84c49904defce785c704e221e54d03740eaf443295440aeb5ce6631c8a84ba95702db3080eabe64318be742d9013c51737ea5110c3b6870e6f7b53340cd6f691e173be758b91726b019355b89b504ecbac4b5d7cb0c4f6f841c7cadc945aeafb14b387361d50418fa0c94ef161d3a1c47e36dcb3179b5c3aac65d5c8e1403493e9368edf2dc714bec3713ca1ea6adbc4493406848c103694c15076dba52ae8c6dd834dee6310ad4b418dc29ebbb82e71b3e93e1f405d5fd4521e) (by decide +kernel)

private def box27 : ℕ × ℕ := (0x60e000005d0000001838000018380000183800000c1c000032600000000000002454000,0x64c0000060e0000030700000307000003070000018380000345000000c1c00003070000)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma ok27 : Closed box27.1 box27.2 :=
  closed (t := decode 0x823148f07dc0bcdc471dfe808e9c0639f778cbdf0173b12a0d992dfb793dfcb77178b5cd8f8fe64b16cef0211061f367e680cb2f3f91ef73f9495c219709cf9267c614d7e72e5e569d35ca7b7d53b8dbd941e62d66fc05cc2f0041e9381e0695aad3af7c78062d87d074fe9e96f7e40e9c94f2775cb020009c5027b03c9710df8939dd2ac447bb3d3641fd3d4b592b287b77e76173fc558bf96f354a9b76f699ecb2b3494f19e7bc4627141d5d8085c1077062cbb783a88f0b63be25b78201901f513e21817fc11e16ad1bbc46ee0174d2607753824dd572c98b4147da20ba3808184de015ae58bb00936d9fa1ae73c86d104f2425323cf44573e8069c0644528288e678effe9ed264089e845a5b63bf37b2fa0f0f9ead64526992b5e7d40efa308237afff3ae4d2bf8419eee951048f737332f7eb0015cf8e13b3c10c0e817ebdad5c911b6c0aa29c15e96b44a7f6dfa3144839d4d5faf87d88d3b104a0f2f05310ebd127be144139e926bcf6d1f7d90f87bd54ea8dfe7cb5cc47dc6c441622de2bec96cd5e23ca14f59db43223ae8c2c08088849711674383341ed57ca8497d617dc8fe6f5b3f96b1bf4a278ac09735a79438d884d3d8a94a0f3625ebea19950be5f9ed312e334b7a8742cef42057a14f62f5d984fb768f50464ad6252374059793cb9890abd820acb3dde677cce40a27cfa12c65e0bd59b9b4fc1be59972b0f7e279bfbb7067193b69ddb8cb17b5d005c7c2d8eace1e45cad23b6cd816552a6b228dd2149540b1138ad85def7424b883fd90a2b7cf0b20196f10b4abe51e62dd30fa8a5d5767bd54baf2d97bd2f71008c2f49d0f0cecce1eeadd9914566c44013cb598cd0095ced136a42f26fde2a7124210ff937d6c09abed2cf68c642bebe84d875ebf50add8ad6ba821a385bd9310a3f76c61431627a9924c6809af550e61163a7ba4390a8f82b11d54384ced26d041813a584a2915ca70cba8d2ba30936410a5b33e1be7cd9ef377e69fbb69f7cc41e224a88ac07f33fb12a6d5c) (by decide +kernel)

private def box28 : ℕ × ℕ := (0x60e000005d00000018380000183800001838000000000000326000000c1c00002454000,0x64c0000060e000003070000030700000307000001838000034500000183800003070000)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma ok28 : Closed box28.1 box28.2 :=
  closed (t := decode 0x106d976603d19e0c533cc726dc5123e6b7d4523af7c74ee091572e57466dc047f1b6856d0df855baa72bfa625923243c962476c1e42795b3615a95beb2f2d202cb89bd1b1093e821053dddf19626d26063e9933d7aac7f3a8e6ad8fa22f4c9dd2e66c945dd87d2d122b6c1836d3766b0b3758f0af8c458edcd9f1b1329416e900645e5ca7b8c8ba2b6e3d7a7f28dfb4e6ca3ded9a0a387a22cf05c2d199bf2f706bb2e3d19e7f7f163e974199067ac0176a3ab8dd2263e60d8532dd304bd5a112d6485ee4feb2f8b2b1c2e81aa3349ec926764d09118221a6e051f66303cf197d9f9301c9e670f14acccc7a9462fa516aab01227a35d711805236208222f704c21edbdedf6fa1841cf3a2bdd70e01102df3de85e3ffeca958660a1d632f8432040bb58213d10547be085479332e27d8366842b9f9398150908ebbb374e716f43356f792cba810f9fb7ca231f786fa98d7fcb232af6be44ab815b68b3effb422bcce4c45e9e05592) (by decide +kernel)

private def box29 : ℕ × ℕ := (0x60e000005d0000000000000000000000000000001838000032600000000000001458000,0x64c0000060e000001838000018380000183800003070000034500000183800003070000)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma ok29 : Closed box29.1 box29.2 :=
  closed (t := decode 0x753b4341f081ff442337464bc68a3f1b70445f125d31415ed1360d099339f9fa0c43f7adc1a7418ec6a1d139397d88e37b9784c72b18af65723ed63fc535b1a680faa0feca73e7d55012148fe2902287342f1ac1d16d79bde7cc2909015c640fcf07da665925e63d5765346c9e8ac827f2e49a020a7099f993c94658c9507a359bf299ae32e1513304939ee4a86f1a9044aaf80e857358088d3d31940eba5bc6bdec08bf1975b6f6aee9be6072dedae0621a9047d49173650bab4134faf85e7414bdab4994811769f89a82f22f136ce3d08d0b2c79cb35870503e5574fcc4b13012a5b21567a384b8dc9a38b684b2a66c5198ae39c72bb2c2cdb8449a6e1660b38ef9d6ebc6cad005ed5e28930e9006e3efd8e63080cc3200bc2f1608562b4143184c26360983bcb8ebd5bc1e8ed021959d04d8aebc690934d88761764529ada1ecb8e447c075d38a62e65e5e3aeb3c53718aa5e96cae578b7d1ec837f11d75b34507ed2e15db4eff0d3696b236f60aa9e2ca0a74a0269948579dc0095b0e1d1768cfc3002f0747545786cf92aae5d559981a29c6cae5c6042316148dea412f8a6ca8b311098abe7af3c03a67fca926e562a4060b3f7d9a0aa8c352be117df5ee2a5c405f9a80cf8078a1ca0b2938f7f36440ce99fcf7519e888ece07486758530adf635868712f34fe76156df42a8363879a54125831e07e38ab95971884861872182cc505d551a035d6c94a30f36a8afe55862d0ce3dc7cf7281a451164d10aaf2fea8baa5e4a1a5f8ea414ca6f68532a0dbf460970f76eabb29305b631d718ceddc5a9c282dbc88ce662ee96f68fe45e19eb7533d1b8b917a59abea055bf60ff84d7450aa8a0167b366acd72ad4229c96518aeb301c5beb514342fbe389fa61cb992ba77a604d70ea6b6b41cd7776ae11250292b94764bbf0cbd79602baa33fc61300f2eec1ca55b9b1aa16a5338c597bb8bf28b3b51ae0cc654bd579dd3021955b2f9be07ce96e1921f89cbc971e14dc82ce60ad07f9c39425cf99c2cbf656625e14b5b7137aca1b11339b422953659a3f5d4dcfaf1f0550c28a46580b04ef43dfa6a2d4b07f2f54fb657e79e4177e89858762e92ba301bb07d41e2c94fb7753db440a8f4dcfcc81ea9e6e8e2bd0709e89032066fb2e783f120aab9ede618e0e0f79b59f7033bf8c7c8e9acf6945e875ae02a48b3c2c005a9e9dee16ce58bcad3c0b8b4f714c22f30671284b3499c87aecfa01e1d1072edb8d79bced0e04d8dae737d844d906bcd8889f6f4292b2c0dabd28c616eb95181d4e211514cdbc4ad69dff8d1e0c8af77309ef9c5c0fdb7e53c2560603f52138ddde29ee5ee8518a311e0bfedb60640c02339dc0bded98d290539ea289dd00a46a2812456b75c08e8590836d7989d68cb0ee4d730bb643b2f4d4babb9fae797243bc149300d447279b1b1adfe7d599b2f025a58943bc66ee262f8e92bf682a8372bac106ea858211fea1aea66ffc1f4b625e685bc82ed36e9090d8d730e67ed354e4d8d3aff030ced23790892c5b7700a09d8bafc5d0610dc7a08e51c848e73261b8662cf6a92f02375e8d6576040900b88948cd7c6737291b28af79c04570e1a163290e4c72c6ae5108dc3e38507274217791eb359782d369db79d250f2ec7659027b9e409bd4786aea051e39cb3b5963899f2607661a23b734fed4e23d3a8829e2d18dfce7e9707a01c665c8e94fa1ee702c785bd05073fee2bc28f42161d3c23499d35b832fe3c56b753b6114f0db7673d7a6fe7b99b3799664767dd5f86ab69fd4cd1903d8fe5081b7b621b8d7bf32b63fa59cdac5df71d243dcec54ec79ebbb2b878cb0e8ca013f37bac65b1b7b5cd90e79ebd22560bcc5d0c465bc9ba35213131bb5f85ffbab6ce5d1ed02340ba4ef24e9a0320201bf95210b0990b34d602a583339e496b842f52f00edb1253f54b011b1aec8a1eeb6e531b63fd3336c9e4dc01c5966127ee26c95ea407ce6b5b86208e615ea4f573c14f080dbb747a23d346558720cfdbfb2998b9cb0fbbdc962a2639a97a96373cb2e37f2a81f3b2d812cc3fdbeba915c03e903b60498c901c77581d1dc1e71917dbab5e773bce17e1e23e16e94a7ba86f6048076a76ab28c64d910f470da1960f605411ab1ba15a0e6d4048575b0cffd6729a575ba65b4a27bd7243fa047181aa71ea6e7e9a8ff2347a8ce06826d88d2f9b0af8256b8cc073a1d59039a020fbeb10e7eab6945cdcc01467f98d338d212ff48b2bb2a8fab0afef2a58cefe45826d098dd06c828212e4097ec42cfecad82402922b38a0717f90be784e33668241230e5fa4ec5b6c94c512b83b59833d1ce89a0dd6d5da9031fe753082b418258c5cd58e7bbcfa515f15768df6099922d6761d9a319deafebed52550416c18305a33bfa28d9508a2f4ed4cb0e129f1c6f4be9ea2768fd9e6e83be9e158f54bbf9e31d9b50d9468d39b79e79aa2f84f475ec0542a4c5bbe6834f8f9e3449110831e41fa007d4bba3f5512a2fb6327d71d75bd3511c8f1905bc62fc5e8c900406507c06bd8313a3f86c2d47eb1740fcddb4b03e69ef5b53289da9f4218fcff9edda23cc81405a94ba336febde7ebfd28622c9ac2988c89cf7766dfd0e6e2ee24a2d61a295a4b52d74a74dcd26fcb8173ce2510f418a781106a33897878a7b355b11d167ac408bf2bcf748f6d536536042650c16b07d08b746dd53b90a32c6e2525d2eb7fcc9dd0a356961a357e3d8ed39d42f8aac2183ed29491e300abbe7f5df30ee1e29e28d98fdad0e813e2f0a1bb30d52474d9d3038668874f5230d012eb1d2cabd6d0da5f684412f027ff09ec33b97d7668d5bc11083ebf2ce740c446c6e0f8a5f1669b9352bf684957ed4354278c3e501b3c54d24f2944a7099e6634f1c0953470d1c360ed46e751c74fe8ab47aa240015e3ec72c8e457d3af380dce32852ddfd73bf4a7cbd4fedd0c12be3fd681fe89cec739196bf812483b45508707ca1497f289537af9b225e4240d7c911cba0ee9e2073e664698ae4de38f4c1e6f31420bc80dc1fb5b3e6e0af435e252a53dab46d87f5e1f52271bdfc46deac56e768ccca817e87e13fa6d0b9551ffa2a3f63652e29259fe1ed59a9d367382f11444ebadbfe86aea4acb38955446e112f17c23a50ed62d250b84d3c3750c52d11fb32c30521b9f2041511793fab046f29b29546685cda2e911fca6d4980c8a27bbaee8a4f3ca89f9e0cc1cc48dee80a80cc27acbdc1fad1d984ce93980eb92156c86522ea6f6793b5ada4bebaf1eb83f84e1e87d48314c5a81f87dd0a90178e203d6ecfb1b924e193225449a9c9abb0835484ff2f54644b8c7af46daebd50f38f0ec682302dc20995a390f014bf6ed32023c1a1eb1c32d3caf840e20747855e6d1dd28a27029e706d029ad1aaae268c8c521443a681cb11ddc3decbb94895bf821deffaa733601313a7a7ceb45832e6c41650ae7aefd318da26c0e810d6c1ab0bed26599f8c7133590bf9a1c97e3d2bcc63554d8cef865f6a50c2876f73b6388cee323dcdefb390500e230cffbf4043d505b1017e05ff3756d1c140c4fbc3b852f343907e017ce379e6d06e20858d43a3e7280245ecd8ebd136a5143b9754bb7419df3576cff3d8118d46638014bd94490e39946532849a7435defeddcf7fdbb9f7de0e4479d3d2835a3515ba086484af41e7e7ea61fff7de5d4932ccd83df12519157b0429e5a8c3dca915c5ca6f6e9deebe514f37dbbf492fa2850defe8c17dcd6b4a1ed33ebf7f423d4b7ff43c872b2c7b3f66d1a94a4991c6e0ef1f7be469bd84311a9501cbb67a51b730df9c07791b26a1355bf0c40cf0033787d59bd338939f1dece3e42e1989180bd1154746486dd1c8fa274cca57ee6f6aa678cabb9c0bcc4c0b20c5fc500a28581c9242309bdd7f3e3fed6aec8bef8f372c4c7f4480e06d686a7b8dd0264b0bd61a9bc77834bf3f06dc4b4ff5737e2752263a5a1853794433745a76e8bc50c1b1485fa0ca473c5957a984573a81dff798a350d575f5955c9fb933232782c18faa18438ea6e86d2f58ad13d89d7b11cf7f4b0a1558dac150a7a12942276f184d4af3c4519a8c77568f12a56d3958106dc52462132935cd120bafaa38462219ffcaf5944c30895c0d63181f92839c9b483130f2c5c95e6b8add8629ef3df8cde037b2200e5c1d4ff781870783282560604ab94ac78c8c66a64d5f1ac5aac9fe9f17aee0e1fa4cfa190d535ab4382fd0a11fa8f062eb163ee8b2da64a21978198251944a543770d2c20957a500ea228f46135fb10e8c519ef6be7e540ff4bd6776415e92e04b631fdb196ea7510a35a10ade555901fc7ea3c643d8f9bf79e91b412545f198a5b825e5ee3ca256f878551beb7abb68320ce7cb6b7327e9ac1d82a273dcc533ac7b3e7e3632c504d224326819b9932601648851ac472f2ef7ea4eb41b06c5e30e8c01eae3905e7b3506c1a6306880f5ce59e0e6ca3b14e36b93f19fdb47cc7fefab0c062ee61508b32b8f22d9f5b092fb98095cdda903451bb1700a71a994df6ac108427eb3a6d514bdee41430a2ca7d) (by decide +kernel)

private def box30 : ℕ × ℕ := (0x60e000005d0000001838000000000000000000001838000032600000000000001458000,0x64c0000060e000003070000018380000183800003070000034500000183800003070000)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma ok30 : Closed box30.1 box30.2 :=
  closed (t := decode 0xcfe43a3ed1cc0fe42c7b3472ad5f7826107c1d041468713e5c5393ea84cec60badb02a953b4fe1da79fcccdd7ae830dab03d02a4b8c4db18d12e43889aa633046431b567a119a6fcc309f54d534289cd06a31c187b9bdb48bbe04d849ca77f35f7e8c3b62abd00b15eb24e080849a4756dbd69bc0fd7735ec031c56305d5e8e3c668eb799dae00541dac8cda3cab1bdfdb4e46330db48d45a49c18a797afcf0bfaed5e05deca2b06f55604c988826306f3d49882f0954df995a82f88012fce1bccc301939ef9b1e0fc15f42f518ad980275f1d7c173884c06a10ca24ec094f47d04fb7bbca172cb99048107a1cac558144a68b3d75e2f5113079c02691cad7991fddd68d74ca75f8ff77a191c8bed47497119cabca6af305ebae96793a4f06b86da92c4b9efa4c2a40b1310408f603bc99aa1a18754811463f87303ad7c9505c179c0bf289dacc6e97e3e69c204195fdb1415b589d3ff27e9444f2bf89d6c07b41db530c1a1f964119d1059fdb3b4acc1f1d7f83ff5fe53a2be631e62c799a586ca4812843aef405b819933f8408e6e63b3626b65b56f0c55544627ea655380e8d7c675fa6d2f3e5661483929e98f3d385002350bced32fc20bd8819a400229fa57574dc72752178334c8610b4d0f3c487c43aa65e1982d2b519f49876851fa95b259b89a9d5f24dd929ac16a89608a68a5748b44713ddae1b7e7c16ee7253bcc4aa3a1ec0fcff44a3435dd1bb27b776bbde205ce1371b7410562a31e54ac46d0485eafe65a5133a4c772d4d1c3c0ae631f1e3f3f37f5351711e6348b5aa2d3eda3d0921fc202bf61073a884f9cb59bf852093ea8097f2ed596156ffa712d28b4eff2b55dd1bfe38a8e80c1a12422ed6bf5d9420b5657e32fd2dbc9ee51f5169d478e2c77bd8ee081732c89b28568f5a30ab58aeedcd657f208c566946f91b213acf3dcdc1d8267773ab57c6a740c417eff9a595fdccec358ec069b0f39c04140a2fdc9ec83eb13340dff1938a40c3aad04b48c1e236ec0cd42b651a8e64e700fec2196159204ed70eb836d45daac2d3c231b101356c3bb11224fe03ce04738b29ff86e2c7274ecb55d1592273349764b2ef40583a748068be62d28b430e6dba41195411055887abe1429fd51ab72fefb53364c6093a8d5dc79ed34a1fdc58f1a1515f3634d871ca671b0f5ec31c87262c590693d476fa2757e24e66896d7c00ddda842984d2d3fcdcb18e73ca0c4df133712cf79ecd9b17c16f799d2afce52e76c9c54c14878eff00d33229831146e3fdc487128df6f32a609ecc3a3624a55baf36547fde913639569133045039ba3be090d123e4519550948a0ec99540614d3d9f4703df224f805592abc7baf2bd44cb39fc099f7152c3f33f31d628c776cb9567af2ed207c1849f5c86dae1fb1e922416c311bf6fc307fc2e8a2cc34fd9b26cc611d889371781e5ad90530b4e67e27be8255ab66d54581433ff5c11e48a1cdb78590196a6d25af4d9518f3d7b75aae0382823b438d768e1cbe5cf93756d42045c09fa2a8dc643708ff7537892f367b7f630920a8d0c13d329543d3064d51a5452de58c4eddd7eebe47493e94fb68af845b583229fd01b7763a3d2d80a060774f77264c145aa4925fdd5d0e3ebff36c1064eb81e59dca6b19b8bd1b3eaf4e3af816b7943189a5558582bf316bb71113c5e42c05ac5de723d8c4f1ea35ee16fcea849c56cecc36440422d59ad8a011840c1cc0950ff9f129829e2741893a2f8b3d59f7a8f51c872993a0b761ccbb5061c9a049b14c7d09476316e264dc650d0d9b94dc936384a7f40d0ebcb997b04e1e37e21092464bbe79e2d6a100604ce27adb0f72661b5bce5dd0f22092142be08d6a805b15bfc2ac651f9ea5cf0cfc4302340af035d8014d52058319efd80a122754e0241d6618363fe61c7a1db89afa2cd74555c8e66955c97917558457c55d1d8b9530f497e39dd19d5f06c8a3cc3a760807e50a0ac77a21b76522c54e485feb1c3af83e2a22f8ddba99c1e4c93206c4edbf44c0d5a06a1a268ccf2c19ea45cc089c6606332418577fedaa70d14885c0410b601576ba739ef8f28d9c66900e19a4b8ae9e741751f266a5ad403cada86725f527150c1ed0128046d4241bb69f015b505e93603937f7887abdc1d6eb330bea269a8b11a87a1abd0ced4e00b25bb2961b3247ab74b8e69ec787e6d35b5cd6a13344f1e0597a0ea9a852ca35a41e55a248927f7fdd9e05f86d772db8dae972df5eab1bf6fdafa641749e5b26fea89fb231a8f8201aae951bdfa0dbde146ed9005397ea67951ae0dd4a47da467dcb1436828726f8afb5dc737a60130985b89e65e5372e3ede125025cef1003c549c3cdf3b931e2e2f73fbe8bd77a986140125b58e7c098f14a4af346fa8e0581b0754c0daee07372c9053ba96e2d9360434896e0357b06ff1eea5e3e569c40c6dabf544e79556ff888f1cbbd15baa84f843f4f8146704b5ee81600f0b77c6200d4b79e76f75d4ab1d5022f3499d085bb3e11d10a67c6afe85eaad7721dc98a9e034349117cbe9fcaac01ae3d192e8d9a223f2bf1d25fc95b1bb88e9e8d9faff1705568947cf96cdaa4f1135590cb8ac4cc8c035bb589abb50bd1569a93fc72f2a7d8de3055d292bb2076f551a0826520fac8d1f5c5d16e938852dedab75f3ae782591ab695e44ac7c21b3ffde865ee60a5581d1262c18581c5aa98be3fcfb327ce1e1717fb0140c96154258e7fb70ef27cc49cebd8049efa6c0a18fad2bb3e540e8cb4118aa80a5825a8589e511edd617381b5c0259cbab8ea0bcb06dd5df34598860e4b765b0122fa439a9af476135c81989d263cb0d162ce10a45721ed5b5c4b7c080ff04d5d2079c492820c3dd19abdffa1d355e306b891505da252832c9e0b4614b09231a5703c6f5cc30e95e07db9991a32ebf520414466301d3293fd39b6909a89185fdbb73e325898f6603eaff30164bcc46d0069c80c2e5e951cac58f12f4c1c307337cde6c51b2ff824a25d65e8e9185a50089f1f3759ba9cc0ce7422ded8edaa6b7be768e3dd4bfe4248ba40d012fb665e5271715fe98789985d74726d0b4428b4a0e2788fbc7176baf01d84a64e6e01dded1c743d9d83b5b364358fb938ee9dc1315dc8182da3eaadc81bbe51b7ed8a6c126619b9d3ed4285dc15f31b87e35c8bdea5d2be56b3ad12491c2155e1398e44ad7c574b92ee3f92e26d221f0d6608a868de18a2812ed90107fcd8a485be2666f381c77c634162d46b36409091c20089790d214d6a7a216d11cd72aa8941c7931251fa3897968ccd9d6fca4e4340590e224bd5f6587daf9b85e05ad098c0f591ccc6fa45b8d4a9f899a638e8c071b6fce16dc7bf12e2f52cac2b4ac1ffa204b1d9e57d75df0c572119b8eb5280117d0c728ff7fb4d490163758477427fc13ffca1f563f626dfa906e971a9f30c2e76163a420a20e6726cc1800b19800c6a4aa6a2bb4c5a5ffd1457341447d7aebc401e4528378ff930436285f38f1ce13ab77f8d591c92f79febef42ce85fbe97f63676f8ee4634c4cd285e271c3c13cd6658d16751d3f94e266b8b013e1e708b0919dfb647deada61a8c479957d609f34591370cecae8d2207e2b6634b71ba50783b0ae100c25e7a08f436efc57d4a828adc1628e9ebc9ffd1779cd76851bb93d5d04070b28020334be9b86454087676092274a62305dccd78cb7b6a3daf495e3ac616c0a2727911c5c9dd6cdba582eb378603d902b9b2d4f8e79a17665cbaf00877453d45bb4583f37fb3094aeed1ba2245c149f7d8197f85e375954310b56b19994d0e139a40892e39c23b7413c2c95befc4132b4a1cbd9aecb262966437eab1cf51586048d323cbbde0563618b1bf4fb8a4508d50b2ad9729ed53ab536a0a3ffd270934d24d1ee3a7f99bbeb52c139914a043cf5273647ac16dcc5b3752d2f5fb4aa090778b0e405ee2bdaa73d090898d04fb49db929f3c3ba1ccc43d30b6f0dfcfab97cae82904fa344eec7674da41e8eb408d20f92850349896dc12e2744e84e919a6293c4c38ccda623647059eef619af3f7c28e3ca5549865f0edacebabe6a9b5d7f0c43de4b6457b59711475a6486af8b7154b81b2ff1fd1a94f7d5a3376527823e7d4040f66524bb1e6d0bdf37c57d14cc5d0b7e2c2759b121598d7b441d9b84b86c7f2ebf2dd1bc3e106cf336cb16e08ab9975ba97672b9404b1518d8b14413a3c008ade7d42fb602960c1fc5f2b5df1a91c7f1364ffb0e403a8be6c6a91957976ba4c83151301b3d75e08561a796612bece12f9f0da24ab82db2e6bd45f5067211fb833f69d6ca7f91c4dd150151ded80aaffc9cf7ea99baee1405ef2e62d520842b3b1ecf9ca6c169c1b1b4448ecd0a9d9e1a38a23e4d2ad10715652510e6c26bcf36ecba2f099d70cb54f3f65cf9b1b464d9fccaf87f84db7e6aadfe2d5ec3f5828d4d128611a8142bd60a90c11db21825ae2cccc4ade2e29e0a35bd8171de8c9c8ee878fc6ca2b9dfb1cf8d4b84f755cd4afc4d2fed1c5244cbbb596f8d102addb886aaab4b5cd46a7b20bd4edf9f2e036c5a6265e43588a5480a38a9ebe9a54f54b0b7ef898efb5ec219ed4e0a855e1cef781ca667da352388c4d1eb2180483f0b90a55ea467797bd6db9fe737f2ea9da5c51b59fb1620be6baf54a366a88c56da99200369ea08b8a7b3dc43c8ed74f651fc44d035bcde554e572aca6408efda247c2be4d358d89c2dfeb4f300d16f7cb9bf8fe7359bc4006d20e156bec71d2f07ffdc74e156e17283f71e17e62fc153e2b44ba2760d063466ba75615334e57a92e101658d6431347fa7187c730f3ba992b0b298511b712fe0f03cc49bd719f7d6b8cd520afbf87c067ca697ed31c6d76afb72a5844d784c69dff46f5b175487e5fbef7f5d6e693fbc8295cfcff5825cea705cb00333905c62f7d69b0e3e70cb8f95fbe8f9105ee55c6419a05721e19bb6f7096c5d442bbbcc308b57e13c8ac68b850c36a577f2433b50ca1588667ba2527db57bfcb7027c8073943e4683f382526bc3af3190170aa7570f323af4e97ecc4a5f7a18f30ed5711df6d059f8bd473fcfb4c218f74a1948995299c2f551c87502c4a6fb28c59f11dd52ebfcb498d8c8cd9d02f6cb63f598920e6768f712201286f8926cb2807ee635fc3497b0c950ebdf0b0a595d312bb6f5795debee925a813463c14e59733cc62809fff378b8a7a0d8268f84af3546ee9ebaed2ae4a2e3035ce2205128a3b57b123280eac329b0bc97d9a41b66e5bc36508889119dda8dcbb09e0e35d0a7262d5476e9febcc9797880d1ae0876484ca7a2fe2a31e7b2ec6f02872c210d855c866a5df444d325a53c9890c7fa9bd3ff5c39432f95f3fce23f76d1c6aac58804b6b6772a996f5afd57fdf8236dced91ce84a89192d898fec1f4e71737aa638c6adc161d30488f011e07838e030a15809c42528aaa4e27238e6c33ea17d44006bb7b864fd71ebb80079820cce29a98ca3b6e72cf62d320ff76fc2ce957fa030735732bb0cffec65a1b53aac2560e3ecc2031da5b31ddb117cacf2b113b5fea7d529c4028) (by decide +kernel)

private def box31 : ℕ × ℕ := (0x60e000005d0000000000000000000000183800001838000032600000000000001838000,0x64c0000060e000001838000018380000307000003070000034500000183800003070000)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma ok31 : Closed box31.1 box31.2 :=
  closed (t := decode 0xc238319a7bf3f94260c78533057bea49cbd072d1e048e68585ca5962a45a1b1cb4c26a9a6bedeb45a1e680800a163c62602bcae3069ecce7f7c0dc09fac1442f19dc5ee2d06e11779cdf7c278b5bcf7c057a979d44a2f6d3031b0ae3d16b449a7177868f19a66f0db1bcd09c9a9fcfa37f51bf5172e6cc20f8403345b50dd58197b3b4f10288e091876ec621811d4943cfe46f5787efdaa3b729c60f986c915b485b0010b4ecff493d7b3f0446b1d33c859ccd0b63d6695a77c5c5f35682bf079dc33ff238b51d0bdbe71e401abc3c2e337cdaf3d5db8b228479f8ce429dc44c3d488e56b450f0e4c3398c8b5b6182a769770599327619fa5f935d442826eed7735fb3efc55eb7626e9cdd2fd69822f257dd1b285090ec65789de600f4c405445f2419b3c05eaf38bea900a1ef48c7d5a40bddb85867c59387ad2d6d2b348a9e42fc0555fbf3843d601da60f11df74e0f37566332ff3769222838ccb4cba3df6fb87f6d0d66f1d7f95a75da484d219ed982392ade8a345e59daf6e25c45f516f65934d0627dc2014c28f98d0d2ec555211543784faece0eb9e8b54cb1dcfc920c2d6ffc113573f0191d492b15f7fb5ead81836b10de9fdceb07d47e8152486de7be42f9eca76c626590eec3dce974c108bd7e66a49e7c7ed2c10ac98b415664b704f9406dd29574bb68c6853fb3eab28ca936c9ce34a053750e74509775b711bd49c286e450ab983ec9deca9d2e9c754848d83270dda912888b6defdf28d45eddfbc24885b3f3a928e34d2762dcdf3e43b800821912eb5b3d79882ea43dcb41fe20d7d8329c456be0e4fc519f5abaf9a0a91c1a2c473990b9da410034cbdce4f6b2c58d04de657ed0064f01fc491f0dcf7a9985effbda3b6cfc71f03f36262118f3a4f000a00b28e149604233264bb932b3d05f0cfaf8de696e68f60f92cef957113ac13750dd7767024986035982d3b36a5d62d7edd2ec664f4310a30ce1142ab89d8a1654851bcc4a5bd6eac2364d0364e545a95c2afee3c10b205fb5a8b278bba9fbb9f06cb4fab18ea306df444d906d2d39175248267bb13d4bf8e5648616704814b71b3a0b14b639b3d4409b7167912bf77ef10bc3b3bb2d5b208f115f772b68ca378c384aabac18c26a6010094d8cbc8dfc89bdb84c5608da583e6a6d89dbbc76b844cde5fb0b3d7fb99d4985ce700ea97488a0d90d13e73eb4e53b72c97b41a07b0710a336bc83d3c048e31da517caad9ba004d598836cd7e4b869e836119f44e82abba0afec39a72a2e322c94724d0d0409a1b61ad0653c234aa7e97c428075dea5c336ee7934e1dd71a52f81286b10dc25ad46eebba1346422fc0066fe333cd948448aa07a6aa0405122f7dbf95f1089bc13457d20580b240088f13271d357cc1807b942c1d0d07f4ba7dfac1368babb45d87143bbde8e2ddf7bdf80c0868c914812df3f9b6c497c8db5e6c2327d389e821669ba81021b05cd3cf055d643848ca747c4c8cc72d9a35ad8874496b1372762991859002f63c75fbc284cf9839446e72a2025aef63e5473c72b744b2fad1df9079bf77e95c18c05788d2f2145ecf24854fc93124128b7c45d091ae26cebacf5812113626daf1b280f670b3ace00894078567be4f01b175963bbc25b3ff787ab4288be4a351f99075c941ec840030ea603d667c7faa7833ae332eb4630044eb33c1a10e02a25373d20ffd230b6274d0bcfb1b05bbf420774c524ecdd9d6ce69f1cb1d175685606f6af8c98fb8aabac125104b9a56a8961fc0ffa8ef2b79e7dc3130a13c0c931099dbb890669f5f1dea13f0e519023cb0b09ef092d464b19e00eacde8fc7f3b06709dc91297b38e6372dbf40b93e2b4598f741e21121ede1855c53c96d8208f79332290b3574caffe10220de897638fa8a814c73c71a13f65a3bac8589476733eca7c8d502b607ff220d4bfc5da2a985f2f05668bede95f0a5ac78ee1fc810658729153782af6d65714a6b540d3d1e24ee3e44ff0f3cfe9719ab1645fdc030d8044937ec28fba291ff2cb1ca65304124db372b035ee612ba503223c2622401506eb065c5362c75916955a12478f734f97b85a4db58434612d47485c04922691f9db4cd223668c952a9a9e5e0dd50c4b98cd67c3b7125c2eccc98d4849e43186f878946efbaefc7df1aad4c602f846896a364692a59eab9c243d51a77ee1bd54f049c53819ff67aa29d2d26aae1ee4b4c9f21421c01ac4620dc1474d1a9ba9d7fb025909a0bc59b65d81025d2c8ce9f0bdbf8a369ff6c6de61c5546bf280285d817726b9cc1750c739af905a789b77991637a75078abebe109116558b214ac46e4321cb8fe71eae6e834c94ff3380cdba92b94b1a7aeb37de4f8670cf4f727576d89d1526d1f2a107ceaccee1220028ae4e5217e40d3e76ac113d3f8cc9a8bd3cadfe88bb8374a00d9aff4e85f5be0774d19b996741604011c337480151cd7469b5afab8553a410d71e36816aedb92c486930e081cf9899c62fc886e98f831b22be0cd4ebe4f6ec4776cdb98b7fe3a80495d25a683d4a3ec18f3b548ae6b7ffa0b8cf02d1d7c689ad5aaa23a94ea8fdbe3d7789b19bf45b1eebd629449f4c558af75ce1210955cb646533880a113ff891c89b91260cd3bc16de5a4f1576527a2d686500ee75412ca9166e3a11986c7c14951f9d4857abbdb794cb73b013c6d33e1659a56bd588475ac29446cf8ca20e3b417a0feae7bad4ca21609d29ee6a849fa8aa47435b28566058d6aaa889b82b331111497dff056e9f9f6899cf4ed69c2431c5cfeead795755666ba94db9c0d04143c173b9b756c6b6ba7964d9d040af962d521ae57ae00370e174f3e59aa4c6ddcc7d9c1ec9c5556524d75f5d04e261d6e4b35e523c62e21c2beb48b7b6dc637ed596b5ca05767381fa8deee50f58f729bc46cff9d04d4402927dcdca5c7f04c2929a54974dad585a5fc51fc6172fc6cc47d2e44b419b87a02af6d996b1172033d330123b0383a26a6e8b1d295b2044e6ed63d3d4a67f84cd11f01f6e0931d7c0fa6c26e9cd032c7d3d2c9c81ce0b70d5060a591b160c81d46c93507dcc23dda9daffb6c845ff2717cb8734fa0402756df1cedd06593cb2b8d0ae3e3627efd96bf0700f0e66151d67d784b3b561eb52b0f852ef5ea478f9cdc6ece13924de1447e41cacd20e0ca55a8f965483f663a88912a91bc91eb48b471646cbe2f4eec270d6b2055bb45e0577ac87aa7c04d749f0e8fdb486bd88b1aadee7d647bf269ff094a2d8f42efdd6cbd42f0a1b0f5b84babf2d41cfc27945be45758b2d746d08268055589c95e760b517146c32cf8a1dc4fb3ed0798d41468e840a0ec2930cdc8110a2ace51bb82a1e15589cd63be9e6d8e5ca79f9c529f015737dfd9b953425fa179b30cf43d749a19d4a24d9d2def17f1cad44142036c604ef2e31453798ce2ce5e5cc2bbe17a65b3ce8a45896a7aacfc9e1bacfe2a17ddcad032ffb8af5672c159ef779e968954f272470984c84a1e47dc66770af23f40dd4b3838385e572423d426e73f8c25acf32760080b53fc84681fe66360795ebd556f451b3fbcf6d1053aa3783f118a59d518e606a2eb06f40d1ab8288bce5480e408e07d82077f89013de9588ba6ce09e1d691d9cb0e43a691e7327460776ec5b5e5870fb11aca165316f6b0d6382ce3b870340da6ccf8be2f1df966259c7cd9fd664e20ae01e69707cdd0adb98d1fa2918946e295ed8de6272604b86bc4aa74b50da727350d21eba5904adb3c022b4f22ac827e59d3bc5665a7f1f4e2cf275344ad1948b8fb9a588676403265b96426a08081db81290730b39bf29bb060fc3244dafd9077cbf1343f32a2591116995bfa1fb1a5cb858eb1e959d825432d6bd18d6ebeba55ccf76c729b3b63f719b15600fdfa7dff666bbbac255479b654dcdec6ac63bbf3354d19828825a5ecc5b9815bf9a746f3269c725239cc39e6a302ec51b0141edec762274915b8e6b8fad25ab01da9b37ba55f0b4f7ee88ca5ea043d6d2df927f170c676e2cdcd7af309af752bdcaa8b4460d9858f2a9d1754e203d5df3554b333136b274d86fb62bc1d641d67dd847e62b1946662e5602d9259d103fba5ce9339717d0358895dc3b3d36c934aba7a3679b4ddbef7242d67869b6e3e0acff2df3b3f944417ef7dfd291102f38aee518c8adc242c68ba7043b6cfcc2f441a350760d41fb057d7d8643bde1c6488b6d354b6ce67fe875b57125431e570e4ef7c202d3d0e9cc678851e98330e2baa6fa7bc2be5c86ebf5feebbb3264ff072f08807a8979f0008bc10ad56aeaf4a3b2f0aade8cbf2ee5c7521ed601600f5bf8e55fe00303ea6d6dbd983de9b671800d6e1c040e12521309909e8e5694dc76c443b476874059cc17f02cb6e0d5b44900429de416cd026088cdb662ec6d93878424fe986dd8db78cf9391fc02927a573796cdc42809bb8049ffc877fa570c25f696ce9e6f55d807c382f9a3fcaf91f871182ecd33b417678bb2dde96c937f01d6433f7ba1aea7b0e9de532b81749d44396613ece9b64f03ab186842c6f8f38b01a6ffc9ed421e3a616e2d81efb96187d192e85cc99dc691360f3f30fec04b3a8fa6d975dc6f4052b12c5850905987411f75de0794d18aded06169c2a863caad30a649258625c52491d1d69e14b7e20013a3e6730860c780591bbc8e3aa9ef6fc690e4d547386237db8e517f97a4bff89a086a3e61a1585f0274433c7b01f77c5ccdfdf1db57e96c0c5a220655fede7627218db1e4fefe6534eb90785c02b77c00bedcf7fcbb3756ef96ccaa312a9fd82de09eff70dc7a44025a7edf4af3a4b0bbab56dde5d6f852d1601d2e56c956bd4e44a045f49e6bde9ff63f2998f2e80986315082c152beef0796eeef4c5ee2a664333ed8e3acf77b5216681df50323f788746e2dda9ec5944b363bbc3d5eec821175f5e20f8dfd9f89714c7744283e7ec5ab8cc13a17013daaae4b0c524778c985fb5ccd9e94e3b1b259d806f2bda90ecfe7308331c4c93a88eb7bf8bb4e83826d3c6d065143c95234607b867c5cb46d9b201d2c48cb2eaed57ee07bc53f2392d51c3713e7dd9dbc349a5f4f55c5e3ec8945b5328d6e32e7cb1c14da9cc627a75a555ff4bab495a616ec5a0d2c06a0d0ec30896947206f0efd3d43123a3d9eb2ff63ea913b11978833dcce288b40f1c2bdb0b581803765250b0bf28dff670207d22105705568ecd6fb96fd2e21812fec9c9bf0c3af14cb3ab1e867a57293a20cca62e6d65e7aa7c6baa2d8c6c5808f944dfbb6c5c09f1e92633c43f63a1f80e5c1a91f2432d2065be88c6ea296cb40e39e37812a47) (by decide +kernel)

private def box32 : ℕ × ℕ := (0x60e000005d0000001838000000000000183800001838000032600000000000001838000,0x64c0000060e000003070000018380000307000003070000034500000183800003070000)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma ok32 : Closed box32.1 box32.2 :=
  closed (t := decode 0x934680dd3f2f902bc421c2b7e0a778f5b3a0b09365d39d6125101264d4b42e19691f7990fcd9a60fc0121ede1a89532a791bfc17a6bc75c7dfbf347b3f5d375b80e295bb8a8c68924adbc46af7db74ba26cc36efc987a55b5db85454f4a704337f882518ac8a89cb64c683121a3cb6341705e47659fd53c245bf123a15531b1b9b950d87d9910562e2dee1f810d779fb881340ac66f2f00976d38c8bfa0ef475ec97a657c66a1ce6135bf805772df55e620dd990df3a8cd24cb08bbd121a2c971a77f2ecf75364f635ff3abd599791c1b9455511261929463542469cee9fe3ffa9843ff1813a365a6d040b765f4d8a8194146774c6bb0a91d84af49e39b743d24206dee4940b41b68e70ce01813fcc46e12a3d432b951440c06fd248c95996ba5a5dd84aea9efe552eec146af72bf9febc93fb8a990617ea62ab8328662405645259b4ec13d4388091c71a02098d277c63dd01bd759f1191bda63beac645410a3723cc8624788b45819163458ae27b7d60f78ce46b4925ba4b8a07d2ad08a97627fa1d1130240a97f10744c56dc16ff5ae99734831c179ebcce7c567b75b4825b061ba1380746344e567378f900ea72b0f5427917f8ef47e6e71e28705c283c6322486e1c5f6a45a006486f88509fc2dad11bcc404a3fd4504866de8796a7c97e50040ebc10b02ffd594c4f34d9cb1a452e6569cb85acc57676847bb8f227e2a3ffb7d722ebb08c419d8b09c57bdd02d5242f0942ca5303658b4353a56da7230923fe7a2a100f7a6d9e5d58ca8abfc0822164775742202aa4355d42c63e1db1848eb998f7b7951ccc8290ce1e559da37216e6d4ad50cd2c1cfb617cabd80fe9c90f0d5ba94b3e641ddfc709dc0c91e3760c4f1baf110427ee909afb6377a179ec585c76359ce9723dc507557ea64003480d030f31089816580f8492be0ec7a767d45a7037b91f7a17ec22c722f1772c5b8093f39ecb799703d8696ab5b3cfa93679f8f542dd7abb5f4c5592d559161a3d0724ec922a1d8b6538cb656b23bbe89d1186dfe5c6e9ef42f29401f90b9815df92707cdd50b098aaeb77aa3d24f6df752ae8b04171fb375012aa5a4f59dfca673ce33b8dc2cbba2daf152f67b7ea341cb2f50fb8c14d6eeb22253fd0a30ddb13b78af99afa9694ac7f032a8a8e92666b627d5855df5c486db9f9e1e91db073acf424f6841cbf1e2e9641b7df73ccfc924e9d64913d404f54d7d6342d6f411f828d579d8cb6c3ff438aec816bf0d73da50c930c8656d37733c84c00ebc22aedd2f020c888bfb3257f2b908b075f6991a7b9754670c3b1c23983171ab3c59b189d5ea829d22770db1fe27b8b70a2a6da3fe344afe1725456d149a8b3a7813a409c58bce5963a201adcaafb23cdc3e0faf59bb5addd4e39cb0a5796547ec4865c3b17acffa15a99fc68eec311ad3710c21f3c237bc91eb35f12b262ce54713d84b14d7ea67bd36f4db894bae8398d9b359a244299c20454e5ec18fa7c12b8fc1b655c50c872c97ff97a08ab857dce5c1e5800a858a0ca800fd87294f271a8e38ace1aa6f38b27ccc3e6a9d18835871effcaed9ac158c1f3fd04447d38f7564e8c5e838a16b6f6a7906b7cc91fdd1a100340c48e3b1ca05747f922b6222392d7b43822049e07621c6150877e84302a6bbc4f193e8abcf24142572e68f69511f1f7a668eeadaab83ccf91249f27992be2d0ef64c3460aba547e31d49d8cf31539ac4a4a634ad66a04be72526864254d7737aa6192b23c4bb6b6de1371a76a9bc32631bd269293189767e2dfad2d0cbd826609acbbc99e3ab5093071137808959bfbea2b7ee372810e5be263db07c13cd9c1568c1f2b8ca6fce5feb9dc9210f1bf2b7cc8a63e962c8c25143facc929e67a4373f191601385ce3b5077c0dfb006c931b99460412a4e553eeec2a79c6105d31da4b9c753fdf57596c54a5dac36d6a6ca2bf386cfc67fa3c37d40508eb7dcf66d5b1bddbe5134ba610b406c2699d84409690b01d9f17f5dd8a61026bb3b8e6efd577ef04818494e46d29b5841d9a7f58c51dfb5423d881647cd1077fd6c8e2b51cff3755901d130b8c7fceec10fcbb83f0979b24b078457d28a03c7897abca18d41bd00b7fa13a3fb47103e1fe4e4220bfeefcdcd54d9b2ffc8554ee6bdb6351aaab491253b20aa50627b812ad8afffd52df27408501fc0612bedf9e2034f91d734e882787e16b8bed88d4f814be69f0556c8ca657a98af701b8ea9eb52895fcbd05a2994881e104fe433c6c6d6d9025529494858008f1f3f3e5e3adcf77709598289a26ba649bd472335d3940717efb2c1a372dcd83edde8a735f34fb6f6b42d4c26bd70f784e372c18e934854af5ee3fae88db68152a8a190a4d36f6f83b4722696f2105a5f) (by decide +kernel)

private def box33 : ℕ × ℕ := (0x60e000005d0000000000000018380000183800001838000032600000000000001838000,0x64c0000060e000003070000030700000307000003070000034500000183800003070000)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma ok33 : Closed box33.1 box33.2 :=
  closed (t := decode 0x1a410d6fa9204855e789b2bf12fdf186037713ce27ab5e75c640d375e1590d8154b722700e6e9bbe3e767c8249d2f2a596ad227008407f6d0d6d7de54b646fd0c11220774bf8e74de44aeb0607d3a4a099bba543478d306fdc06d30e937432917d964038e5d1ecc781ac98cb251c882b89525446b2501724222d4cb582a60b1478815b1aec9a345be428d786a6471b362803e53b923e8e59bd5180fbe2c265f4826178b202bd47b97f1440b375fb6571c0ec50c270e77abd5e2188d828228b08d0f31c86d0ac824007b64156de22b100f325b3b94b2b53f42ed9f9c05648a230a047626ee7f24434f3e67cfdec6f6da43f7fed18985ceab23dfca081f3696d2177f1f1fe12d86e4a33030dc938f268b8007677ae98089b43494bf407590fc6036ea2ed60ae19ebc7b7dd38368c91cc61031746f738479ff282f048ba8023da30d8dfaeb32b7f1b54cfd8401aac0c912961613a3ed13884501408782629eac81c0f1bbd91baf5f33ad6abe3362c07c95e2a42646ad54f9f36632f71c0e24fe4ffd9d26785369eb29528fb65fc12bcf321c99d9783d3a7a482368f371a1b0ae96acb6be42e2d0d63784158ce9cd9ef5a2e3e5842e9f2a7bb5de61dfce8a0287b41fc93f9c096657a539701282f9d2f31031e7b90732648028db7c31ed53e806e96670f2d272d2640aa12d96b2a9772cd956d0a358e611f525490f4ad021ef979e834ffc172fb954e91b1305a1f7b8a34681ab2359148658728ff1ca489c3245e8a4c7e45871934e7ad90b3eb609a5e107f8316d5e77d3dbed1f651261a191da29f0b409a8585325716b6d4f25f476bf1765440a2ef8b97118101763387c7767d6e54c95dbdf1c3d4c91092068b393d59741843c210faa83da7a416639d8a3d2c5963d4bfac77fd2760fe77d1237c84dda7782fa336f1b8bf802945bca6ec9579315d05822ae69b17fb519de09e95fe6584c8acf30979f1d3275e2b511573ede6436463c2271de75df132d5af39685a6c30899a4650f954e41beb2e272f41244fdee8b1753ac918935248c60d26e3da845f773066d14e51d1b9b651bf630d41326d81f5aabbc9d63529f0c0d98b438a251b41d4015ca8464c1bbba61e99451d6dca50879e9dd806a47d7200b45a0af580c21b249318aa4ef098af8a39b90d447bbd37f71b9fb265b6089acf25b00a687830f3965cb1ce372e73193b883741fa1e3b0c2b7c0c6d36a3ec45d7095eee3d0301582f4b824a80d041d5c024aafd7afdb50d0fd7554ce67b963246c3cce091dab75463bbe7819f6bbc3a14f5265531a03ce4df6086e6bd6ecbf94d7f744b1c3f5e25f75f6b4df98871498298192eda438d88f6fb778ffd094c4a3ccfe4062b3decab22f1ebd8a9118360797107609bf2326a8680a6e6fc03200e1ce5163044e3d9279db2bbf5ccc6311217ce6a3f9e98f767a27f058b24254fd61c3f4244d60878905e81c11eed502420fc32a938b0ca68288fd4fa8bd6c79eeaf491cddba04ab213052126eab761138513629e7f3fc9b4c5cf0a554694020d92f1772640e06f7dd1779303b1ee45b588213af7253f77a6007d789a67530b2d32733d77f22d22a7bb644ad9f3218211462409747b25e5b4d3280a2432fee7573c857bff3cae23542a19be0f21a1be27f0e4807490ac671e4f19695eb6ba3c6894c51f54151df54ed88f1d7cb52639446e9256115ac8822bbca3eb16bfc1ea868aac88a23f71ab6a1333844f67f638b2ab893cc9363d4866b2ee47ce8a868f37c95fc521cb4cc479c81ca366282cc2ad380451f40371a8536bb46170f6e3b55e57a0e40a934eebc36ed720d76bcc5c639e06879c9569c034e50f838601ab83ef27af2c4d7f5568d67e4abda8316756ea427c785a7f9d5d836d2939ba31915a2f844979c15dfc95af4b658bf8519410747d6df54705e153a67f4187c1c76393937fdfc31b8f25588e9653365834ea3a242b39255149244b33e32210654fff33915b04aa858e5abea32b405872188cfde912cfe4aa7021a35f14c6aedbcc97f9136c003458112bf5005673f5896ff96e464c530c62c1a8918c813e3a47c5d3729be41bd974790d1f3e627c5dc5c1347583482cadf799115d649d5c37c8eba9fbbdab88eefa4386f333a09ab0b5351e88552ad837687c07e473156c029cdc404b2e1118d85e1f0090c1e07e23ec00c0f6f90b15feddbe6fd01807347ad02be406f5b2f8f5a8dd8c6656caae6950068a579333dadcc54e5329ad02d13664b59094423b22b1bfec8be30d620d2b6cba8fea7848cf724776fee1d52c0c72c1b5c30b1aa3bbcd88a143ce586b4a2d1f78937754d0f3a47b39b76c4935ade6e658a7bfec65d94a17cf6afb9e65247e09b7b2edd7c6b56edd79f7406caa52236e622fcddcf9d17e7d6eb74491ad7a584beb80f7d6a60435062143d90111e053103d97390d0e8e5fc032a2503ca113fb1c0804a6632f3fefb13b6c263b07be9f2bda878662a55930aa5141b82557b7c6d5a6034b1df8703c187ca7765be3c054024907b7f5cc94255e73d6a6f231ba309970295462f4d15baaa7427bb1428116690b98aeb067eacf977db9aa8d5bd1a687ba1df2a290aac37992c19610b9a12b7338a27b962ef360c4314b826667765ce9664b49d53d6334b265a9ce8feba19ba30f92ecb8cf6678841f5a93cffae9493f3047d29d4a1054697a7da627ac6127491f39de9ba2f976edd8e3b0a79a86836d36017f5ea1d8a79968c1a6f66468de85767784a17170b44692f693d1f2025620675426e6c4c7a08c71478a3d7af4850652220762a8002967de735fa94d0eb675fcbd2af6f867e3374938ab091186604b52ac894248b810cc746bfcab21e8666cd50b8d66d0148efefece5bf890c4551f996911714b5ed7be564984e4b646ef4312df04bb8c98817e304836e07a39f91358589b449d5e1dd45238e284bdbd0905739bb2f62424a6e3a7a59b3ff425892232af92b619446c2f0bd7a835f61a4236d327defd253f86e5e62012f8b866c30903a6ed73b062c4262cfe06390de91652c082a583c5747f2c7ae3269818359ee4093d91c575b4f614ae140df7cf4705b3a3bd2d5026983bd7efeb0f13cb1fffc671c45c81bd1f66f2164c83a2f41ffb71229384f6dbbd92c5586529ae8b5b04c6e9d8ecddad68a135d6850ba183e51895fe2c8ddccf5f5f5747441c1002470df385266aef967bb1ee8a114903697d04488a23a80750bd3a0aa8f5d9eef86935fd4ec0b0575cb7c6dd4cf511c4388354fed66271d1a1e9e1bfa16fb109a3fd6a5573eafc11f69ca52d37ff2f9a667cca577078497fd0247ff208d3ce63b6eed47ff4b58a721ac77ab797d199a695c0c7ff34d60dc3ec6bde74eb7845fd915b2a9f1b76a4f2ee8efa57ae98494a67773dcbc4ddefb3d601a861fe43b87576881f63e44ae8c8ba79c243daa3c7f068c7ab49b602e40e216bc28a42fe79650808bb0b0d4325ff66c21589faf136c9777e0fe4b74455895143c5afa85836e0eb856b37d85bc05f16d1e7d41a0c3e67d2e82fa3f48dae5cff5e0a4ded233e1a4f783befca5921c523d22de8a82d5177bb700509adec64dbde4590a59c0de939cd7ff0d6f60e7512713c646904b42c209764fc5805347fcb0909a43dd94dcf582dacd004b5fdb18a66e63ff25eed62745ffb9b713395e383ca6acad6acaccfb901f0c4fd45e9a8bd2ebd37ab773da0b09fe560f4a981fac3b3366de56693586489f1693c02082116d88bb2430d4c858b7568f23c2d553c52fdf473cc803184d6be08ce5a8a5afc197f0221c69db3c83dfabc623503a04d32890a803bf6fbaa035ae28af70cc89aeade7c05343a03ea82e70ceb9f10599e5115d68e8f79ab0f45996e6192c49967e41bc0ff5d573df7f7052b8b82c9df946d70b8c77aa25e12dcf6c0692bd6b85ad15950a246eafd28bd789e41cb40f0442151306e8ddaeb2f784b7e8f4da22c7473b989e5bdffaa60d43e2f9556022ee193ed08a512c9f89e8861a181a33d524eb7d75f3a1e742c2709e93698c443bda4325585eb2af121e77458dfc59ca9ca0156c73df0f27582f66c924001de73202fb08e988875dbea44823737a963921d3b53271a2df918a80e39dc06cb47060c974e2c1c5b72a29484a9252d405f44f4f3468ccc336d9b348f49273aad7f34100ce5d34361e9bf5ce09cd79235ee54b505a01221b0d6ab) (by decide +kernel)

private def box34 : ℕ × ℕ := (0x60e000005d0000000000000000000000000000000000000032600000183800001360000,0x64c0000060e000003070000030700000183800001838000034500000307000003070000)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma ok34 : Closed box34.1 box34.2 :=
  closed (t := decode 0x1a7e73c257b038cf0f871d8a82b85184254a8091fdac30a3a011e2d32deefd49279ae261739e11d1fd13d07520606019cd0e1c6a81c8e378433d489a7dcfc0d289fea3a5211e4f0da17352cc1e82388f8b4cd325de389ba2daf72f6e1493960f9685435daa69c37290f8fffb4d088cf7ac7a76d011cb7694b5873c84c6130a9d70f3b47d6afa0669340cb12898d3052ad2650738c5e0effd068f8e5f0d4f7554f699e4a47d138a583db1f8994bee421f927a89446f64da25896020f89949735816189c0c4d6bc4bebcc837666d8f844c3269e3b08da3332cbbdb862f9a2ac8f064c058e5acbce5c1d79b48177a950ba10b0a2b2148c1ebe2bd4ddd78e9208fbd79174bce2f23d93e98289abbe3292dd657eeee11ca83ebfedb283702d355d1fd6193ad533a3052f17d18c8a00fda1413197bc43262606237948c53fe7cd52bc98941efd7b9a2a3bfdb0190d4f081a86908280a4d9af9da00a6c4609658bf36e72d5410ffc1f88cd273c7a992c1e37f66b758862b4d36448c51597451367a62310dac7408a5826ecdf255c14af038477b299dba4f1666672d4099430e72e95e0406a60d39a6a308764889c94bbcc6e26db4e240ba1f272e5c3afc69696012c3ea076003de253eeffd97f038b949b3ab7a34a532534e5009be06f8f94030f5b13b540208d2f20d7c9a3d79a03cb96de2b236413d2a2ba93a47c9268ade2875db109766752336a84d3e713ef070e7cf604fcfec746b32b8f319ec9f7a568d7c75618edbec4e17536a462485d9f37a45daacd7f15986601aa6181ce05e701507ab8699a2e6cdc024925738a1f59d5833517de342c19943d5219dd310d96db679bb5e36cb25f8306107609df2dec796124d59042f76254b99e499da483a48a46a0fa9967425e60fa34b670c1b2fbf6c92a475e9963387c8da5774273f27a28e85760c7255fe75e161b44ebdedd4406cd8baed34c0b97447844d30b88d70860fcd23d2210a14425895fcc2a911e2fa0518a7ea53823e4feb88bdea12e1aafcba09cc6eacab517f73455dfcc23f444dae67ab6125c4d53346edc05d802b2520f48e6fc3ea76322ab209d10194e7dbcdf3528b3e6352ca8108c0f2dcfdee2d51f71cce988137daebc26479f1051f8169797a1ad837e03fbf9c73c8b5b931aef0050f7d6c327cb811ecb87235d16818e7b392ce621aeee472e21228983ea265aa69e5bc417b80165d47c15b93cb0473b5306dfe3569b8987a53a1c030015c3927fd29632f545b862aff0aaaca2d7cb90af3aa3c1d682c4c2f4605d92b0488be119a72f83c96667a1e7431bd9cd344be60cab7aa871da0506406b224ac75ea8292cd13630d5687041a6c273972d1409dd8378cbc079554f9069f17d31912a7203de548f9449f8dccab17bb5939076a9e92746d0b121bb14cfe471cb0ef8cc098988205ee4e8f77c3d8757bb2d3441e37d68fce67333babd1ffb69ef2a282ad0160580722ce012d1430506fc0dea9dec7b398f3a08bd45ae5695b6a6dd38ce09168abe1b31e902fb6c626c3bb6e192b40fd2a6a94635ae90b68f53eb8d3692d25b98c623ee16f0488fd435143e55f424fa4f7680ac1b29cd11f7b7ff83cbeb81c2746154f5a76c6302f2440da5f0daf4042bb733546d7c7fa5ac4c65c3592465712d5014433879aecbcf012c55c9651137e3d8da22526e3f500d8b356a9a957d7dbb3bbfeadd4d249584581398e47407c277db83eb7c3f661ab0313050f71eebd7d54d871f432f6014a73e4e5a6d4f87e39a06a4134711e946823b459773b8c766a3e89b8338e4ac719715c965cdfeb59f4df7144f01f7725cddd038e7cb94737a7021a1ee018d46e297ff07f8762374fc06d9bc02c1fb8332cad19372680511d0f8031c5dc7d15752fde8745402d7e0dc452327d0a24389d3b3715af6ed74d6ec00d9b9b9f8b1793bee1512bbd93dd922a6cdbb7825357a3982850b40f1d080bd635b519582b455c70d849caf0798c2c93f915284ce8294e94bd6ccf2d77c3ceb7b1c400ed88c4514132f79ab8f0db715f7c35e110a5547adbf0ab683c372f09628cc8c440d2c912fca43341a4db8d0bb3978778fb002879baa28bb5301a0ea9a314c172adaa0702acc1bb6541d2e0b59f4867cc1fb04bd9f38fa0a6952fb133679031eb8ee2fc8862b989014e36a60cf33034b4f65d8f83ae7bc4e22222ce68310e9202076c726aaec4e97fa388a5e7bd310973510a7fcd654ee291698ebc0385634d3f4f919b86e0985f192ba9db85146d537bb4646b575b8420d3187bb4ed51eb684c029fe79cc1247f43b7ca7da9d1da5c03cf57156078c83c2d1f6a23525509d3f37594aed7b4c4ff3654df2c7b5169c13e74d0b29793bc1f5084c93d9ef76ac7c69842d9e8f48b935cc64b97054a54537e319efe89961f7621ef3b2aa5c9f228c4a7fbab2b35031af94cfbc5770d371e054e614689392a833ec229e025e4e7e2bb5e9f556d3b06141d77fd1feefc5fd29bbfe0b80248217f373d8ef414eedb9bd74d5bd323d5528ce2d6a57f5458b1e87c3e56f8104601170f795e8d7566f33e2da49a223f6940ef959b5f2c97934577e2ed88d46ae48a53cb34464f6da4ca6f161d4cc79524be73c0acf3481113d44d754c630f7abdde788f4d1bd42edc2345d52a35007b5d22f14e6a619ba2ce95a273028620349355309da2bc98fab69cee647bade59f6c84f02e27109b726f90707c21940f1a4046b6a42ab6ee1d38969e84a394851d5a5f52cee0b7d02d8eee5bf807dac23b0f980a8246c3b12bccf0f7d068ae25cce4640307ec636a83df3fa4d5c8d81e2b6616a2099beb41037683b2e9eeb40fdb31109e5f473d1e50c532dd79579e2d3e230d2e4059dfb758d3c12cb6c8011523b39e44bdce88e) (by decide +kernel)

private def box35 : ℕ × ℕ := (0x60e000005d0000000000000000000000183800000000000032600000183800001360000,0x64c0000060e000003070000030700000307000001838000034500000307000003070000)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma ok35 : Closed box35.1 box35.2 :=
  closed (t := decode 0x116226e41fedea43034b962ecd465ed6612bb198357f5aa7d2016c30b7a44ba60ac476d675c25b80ad5561cb572b21e360893522c527f24d3c5fbcfe4f33090cb37ec0767848501370506dc6261cca618a52ec4262d53ed10623f050ecb83ea47ecf44b3ad2377b95b45a5a0202eac88cf78e6a313857d0e02dd836c2fbd6e4026373cb562f22f8e856c61e4c365ffba2e4303a153cfc91f36a887dfe9749f1678050207ee0dd88eb68646a9a3e632dcbe6ebcc637a59d4dd9abdc26a1efcecb57fc22d58435669437227db7aee3de46aad28bbad8b655e84ac518f5c5a3fe8f752e1fce12b2cd3a46a37f170cf8d86daf80d256c8af25cd30709be17a8ea51cd3c0840f460ba5a29980f506b2edad417a37d49c7dd80df343591736812e87ea6d533a4e75e2823c2f78cd06c5303e165253575bd3f54d62c52884aa62738786d20c1f6c5292cf48eb41bd3273aa985aa2e3fba8b217ef67e679086efba28249499a30e1eb555b9a17d9902763d0932b52eded22fdd86bc92b4ffb2117e0ee4f214a13fee81043f45912818ee7e0ded391530edfb2f7e77315815be41a6aa921a208fa7d3996871743bcd954e4b2d0c8cfd0a32e256bbb237959780ed504a8a60a5eda68a113f741486999bc0b84ebec24442250c0ba5d80d09d682c2360e69de43f9240d18ee30f8fc9d9103ef0b1d457b44c8246d7e78c119e398c114de5539e034023d4f5d48d22b47e87c2494a5a66f5bcbc18444be76377ae3800eeefb92c4bde29ce68d63c225bfe1ea4a0114d1553e4ec50cf0f68f370508ad1b402651ff633a9009b585ff2f892fc008fc59f5ac4ecc8b59bdba034270814f5568f7abad5d22daf85763fbad8aff9c4714d223d6f4a7ef2225057046c9b6e18bee25fe83a2b68c4174bc33e1f455f693e15b372cb03e96e631ccbaf693f0423c049b33aad10fa1cfe06c4c98970c8d0fcecfa9f4b83df5eeb98eefbfe55fda386f9c427e7cb0bd5ee48a5b332904e78cd150e2fb628f88d63d78605ebdb6662367487521703fcba61095712c8afd7af5e6c04a82b24e3d12a67d2483e78abab30f6a64bf978205ff0140c09fdfc928399fa47781a8181fad81c3786dbc0c6ef60e525e9b0ac2e6c48c9362236d7f0509d9c184d1129dedeeead3ebb4a557f62dec289a4af9a7bcd271f8c31ca3d80aa9dda702de1306298a2e8de25bcc41897ce0001988d044464f396ebc267047e7680658e3ef791af9f83ad0236065d4da48b96889c38574d5e34b5b224990240d0e3353891758e97f836cf7d977f2aef77646aa4f7ed9144c81b0befc546984966e4f17a5d9f2591cdcafe0fc15d6af12012da1d8975a08aa7143ae3ed4b989f2cc8c1382930157e861ffe6e5bf0cdb5c8bd86f7c1918ffaa6b3c2a85b786d27254e326ebd8f3eaf053b84fbca84e5141772ce0f9e0115520863e8eb3adc5c742a971ba7e0c9a4f87bfa08e3453deaf903ff645a41f73ad48d0de033425810d7d26077d06456c7bcdd29fa0635f42cb8de1964fa65f50abe4ded92c99520aed0b13a31dfef1d1897c9b91fc9581f987ebc007bf68093afa41d7e014810d484a930f1db19cee6d96f6d892196022cdb7c4496c1d362b35422543cfb88765eb07722ae898d59a717f59b40543125845409cd63b0b36dff0d335281f26770ccc9a321a78d8f1d452e7396aa9eb79f6b8a81be583bf4cb512a2ab5eeb7f59f0ce717039ec5344199dec8e0b455607c690c5e734a7336eb291949bec4a9e006439fb8076098c49422affb3b4e30ad99485fa58aa2e4635353fe07f9eb2ba0967b1d3bda928bdf7387707a3f3437a25e7cfa230fb0292c7a9bd7ec9d00d90507329b666c43cc97df14dd14202bb95949d095bc043c496b8937a72f75b507744aac9b1736d0b89ff5132640abce426b94b0c86d3fae4cd00d94296ed3722f04c373b84393922074362658148e89ab80c08b0c27426491db310b75d99ce20cbb464a808ef46e6212bee74d7525d61f6d9d4862b2f779826ea515d366b9aeac52cb98d38f271cb3b8938fd01992427a6a0cde07768a2ccbc1edd4ff6de4bd2c7fd2adb6a642904e265643bf632067ceb3902a895ca73e93e6726aa868b02dab8397dc577b153533eb332999a5dd14f9ef271cecf2e819256419be3ff72c4891be2f6c79be548cdc33670d427647a5d720f53b6aece1ebea0f7aa55193249a510b6252cdf5fbc9792dc1a645c1eb9eb105f7da4cdfdeb85e1383917ff4eddc0cde73acfd35ce072ada305738fb3ab69e232f513005a4782029b1274e68cf1c3fc784d2cefba57b1ef7d42a67f14d46e51aefcc3ee966af47a41ce4daedde323b89daea6cb553780dc43dd61271c229da1f3c0b47e5ef8dca950293dab7b7682f53ff1dc68d3f6b91818869caccdb8b5b6735e48d0e444ea2df9c1b96bff010574d7d2d2679b58256aed84100cb8877ea8a94826465373a1a0cb45ec7e3fa669c79d2d4f63956a8fab0c2e577e7a86eb76beae33c1cb106305bb977b17528ee850c85ea56fd7c5764d73ce13b3f9fb88f87f5a3014ea3f023d28ac9509297498b8b0b04e6d485b04258c4d6c3665cb73ac19d82ee47703d0d9b6456fe952b70000363ba1fe9261eb554d7bf5c5e170a596b088a715e05e4868beb7653f4022c4b70b6281f9585408ce5f10fc47cace2973b951a59328c5d6f77025c8efb47f9665ca29194cc1566c81f02d8b59bf7542faf888594469fb336d84d221cd92b53f591ca8456812dbb1d39e158b2048e69d7686ad435479fb586aca600cf993bfc87cabf8b50e60cce0a3baf427d92e85a38c8a6a495e2dbc9e9e4beb8dbf22d42f18b216912ff45a1ba384358a59769bc2330864f3bb5800e3a431feb9071e9ecee21a325e5f6ca963eee5370abdf9fa9d78631d6e418a214c9a55ba9047a4e78bc416c6a541da14ecff28955fe66cba04d3fd4be49348d922942b7ac0420a3d2186a654e087f22a1da8d45115177875f4c78b3fa67030abfbbc9d4703f58ffed2a70d5a55ac555ee568be7fd60bd7d6e32005f679a21bbaa6e36fd5e06513b24f3118ef0008e1e5167fa424ff0f943724063258c117fb9382e2555cba5c3907a2f00c11d4858e88631c5a464ee32d91212bcbd725275e8303d3348abe8a30a113dcb9bb17077122a84dac31c9583de3e8ad1e48d493fc73a039045082093164860bafba1323c29559213632981dee0594cf7d1b8094688e1a4702e98352701e14bdf28af19857a63ffdc0cea38076fed52a845b6792c5a02caf938b025a0697b204fa8f3b134fc5ec144d83be4d5a8f0416a6fea4d40e359966875f51e129a4a83cd7ce5d1efd894630fd2e405e910f6eb811bfb7aeb9c9d4499185764b3d6818cd09fd0b767c3778dd41b578404dd6832e19a64ac1b771e0ece4e63eff8c1bdccae4ab2aa5c1fd2130835ff8df8467239a72f189e6e456e3e8453cc2983f15faf15a2e54007e3d9e296e31634d008c42c3c2373ed5cf77714ea08d2ee4342b06876109b63af75832a4524fa4894d9ed129a6ff335f5a3968a6a68ce892d0e5901e468ffddf655b13f0227f86e0970f81061980ca2e5b081dbf6b94ac300b8164576ce38ee5c13a2f843a65c496a7a74736b6ac32ec4c15b26e44852615493de7b5d0fa964d49e6a4e4297fdd37108e5082daa9a0fa20d2e3b5371826c71eb5a3af88d9999d5651aa08c7de8256da7ce4b5b04c23a10a79a1a3f2668c7d3672a489d3e5b23b329fcff7fc900c09e641b92f25ac3046c1ce70e34f70abc20e04a41ea10afd19b50ce3b876cd99e3aa988088b2d250babe835a6f09c0f9dfe2dd684360d6349e74c1e4d81f181290adcea8c25a85a7eabc24bff8b469f2757c41282d1cc0fd7b66d349f6a58b1d72cd771cb6a737272f6a04f52bc3e544ec5e452333d397693d9eedf53abe23c359ff3fd634508241f749f0982540957b2b0eba67d95fc82bd2810ea0cbf3fb83a7e8e37ff1cc5f671875c141b111d9ef707aefea7ee9092b289e7bb03d544e7c71666c98d2ec2eb14ea82b9db6f40f245df4c3ade8b62b94077a8d2cc3cf42ddec677ff38afbe439e1cf701e97a1342461d87da1e8d74240e7cd48aea51770a3fc2b8f029a1ba2202184827fb75854b84d488616edfb398ff12c01ac7fa87d38690d258570c7ec2f60038ccdb63d12f19d2b2453bae37f6182a8c19353db0e65293f98a40fa2b0052ab3700268b0700e6e3f7be53a4d162c9bd1d93634efb2379670f649c48bfe93e4e7c991704842f7eb7cbbb1889f3372546611b1a9f91a4742892fe105dcbfee383a4eba482aa62620f9408d6d5797670f962ebb4b3973ede99283deac52f19522dfa4c235892bd4d634cd22f5e96c1ffd5a0dd27d3e473f8f8c1885f3f981991a4a09d19ab84ae407c5df663b5532e8a3cd48ec2665deceef5d8d015223b81ccf7129513df6a13fcbd6422754e07604d5378420f3b1e8efe851fd934c95b6d00161c1bc4888b5cef122ee5ef0bb90bbbd202935a1bdeb06d70a1b8f217eb1741f3148bdf492084a40b9bed2aef72148df3d9003b253b29b80ff5119e184db24257540bade690161dcda07443b44443e1954cafa46078ea20a3ffc57f885fa5aea60fd29fabfa960e53205bd1a06c7e1ed92b273b692e1771eb4cf9d473181f9c494e4a14f04aa34fa58f976c532b74f4ec5f492073c2168f0bf476bc72e2efcddd2b5c483d142323ef035e14a6abec1f10dcd37d3881df3428194549e925cc7c26b861c15df3526da72a7b61aecf11f568476e3554d543c65b1087f51664f68847422a95df4ed721b3ba8cc4093cc9086bcebbc423ada273af8d11e2b352853c6) (by decide +kernel)

private def box36 : ℕ × ℕ := (0x60e000005d0000000000000000000000000000001838000032600000183800001360000,0x64c0000060e000003070000030700000307000003070000034500000307000003070000)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma ok36 : Closed box36.1 box36.2 :=
  closed (t := decode 0x5dc51f073364cb6fc7aa956d48406288d396cf412d5f253aa10b059f26e0d80c27872b9c34ab90c970b026c27c0315cebd9dbc42236b18e49e8960e321bd9b9f78612e600b74a8eba17425b59ca1ce7be17c5adae1ebe6ae93492effb67b517dfa91a29f3874abbfed188d2a65f7f435486f88b1be2aafd19423f4532fece7d73601eda8e0809b037c03a1488ac211c2b49d6e152dd91513a7ba3c6f8f5eea4574f85f41650906ddc7a0b8a2a0020a4b04d9d2f6b34e89fe1bf2f3e825f97a5e515b34b53bb09d94adc31d3b1c1dbcc92e7fb9b55f8818380ed9a7abb9b67b02b88a0f1a4b968f23cb678261537f816e364f36824f1680868e21c71cd2b2700f87b31edf8c805dda0846615994bd71c252d234696fe93fd2a997b9945dcb253d8ea81d16b1703419962fdedc588a006f0d81728b318890cfe431e6dd6e73872e07233e9efd8748b1aef4390e8b9f57bf816c8ba4056ee0466913c0cdff2a9ae12ab5c500c64cc2acc95a51c4b4e60a4914763470056a719dd065d623a22b45f035972adc12fe4b62bd7d4bca444c31928f36e009f0b0c23430ac4f32827b960cb9d57849dd757708e4d9d13d32f9a620226beb6a69a56120014dcc51518360597f794d078cd696452e36a43b242b220bd485c06dc8e9b716224afd8affedf5a43eedc196a9a0238225c1daf87a71710751df459e69cf1) (by decide +kernel)

private def box37 : ℕ × ℕ := (0x60e000005d0000000000000000000000000000003070000032600000000000001360000,0x64c0000060e0000030700000307000003070000060e0000034500000307000003070000)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma ok37 : Closed box37.1 box37.2 :=
  closed (t := decode 0x21cf5ba30d1af9205c3894200853d595b1cd26d14a4542dcad87a743b58726fd2e64dd80ac3aa7753835f85c37c7ffff76aeb77bfadec71a2c03087e2381f687d4aa92d4e273bd404facb5b38af5b5dbf6fb32af7ac1fece8ba3ec59f1f2f2d45cda4e9a86a54a3e05be2b3c5e86a816572dfd978b9e9e3ee0be417cefec75ffb7896007f1506bd8c38de92338fd812b4fdff14bde04309252cc3b1ab75b8728e158a5dd8ef03979e0d7d728d66e45b8ce74e38a1208a201a727bd638696ecc44c1ab2f918eb6f2922915e7c2b871e92fb576cd130c27bb742897e42a3d7dd3b53689c19c0617029118ab096371571dabde185a5bf05020ce4a97574fda02eb03c8c3a94e0a0173fb815e0a91a47d13df5d519cc7abf8849e058f4269407125d03add842f9f8c3bc2aa29be768c7ea07f791231cb6355cc0c14f6a582975e7b8d0d197bdcec344d163a779110efdecaea052a2ee04bad96b8f0941b93ee29bdbe7bb1e0548c8808f95dcfedf2871c49e218f5c2ff25ff8841a3b250444a22d1f6de639b462995498def9f1717ee555031e219dc004292bd8068990df78bd96718ab2a37e77bd3ba0d53e5a1aed27d106034c745ee7c26bb291367404d8238bd7d7f5fa8b64c9cf58285c5e90db8912322f95674374ba310b3a88d4a40a55c5f99afae6bae8b3844e0c321df5cbd28584605fc3012458d7dd89156a4b9c5574ce0a3beeb6c3f265917996a23a7b71cea5e14b755d5c6d7d33c7ed26852aefa7734e550bbc4391a141b8be8b537b38aa3aae235a763c7c559865b6a326f88be295017ef288f8e2194e3f16b4266153b7062186c8c2dd049cc89399fb307cd0d9d330f1211b22f0883efffe2fe5ff5a3d6472a2ecada39065edff65b7e7c60c792d426e92efda8911b3cabb9475b8495e1cc095eb7eec27a0d0afc8bb3f9187a7f15d6344ba15622297adc625f8da68756049f9d8ab1f908c14e67405e85d42c3ee168342cd676ad158580da6e1c9e0da51baf6ad70da8a8085faca640d8d8e54be739ab2e7e4c269b32d8e87f7d32e1cc63291b8e7124c689af3819d92ef7c68a40c149ad189047f4175ee460b0703f2d812740d62a6abd3fd906d141f359a9377b5b150948a724dc0e032933436f37b7bdfa5e0825e53eda4fcb888fa47652cbc2317fd7e001bce2ef6f31101bad45aec685ffdd3a2dad91e92f67cbf1b5bd6a91b15d3963bda3e813d5af81a7d5c3977b2a25cdfb544a56eb6afbcbe9d02d6039e8bfa4104014e554cdd3f6a9c7ddf2aa7539787c011d6c391af4c281542b3b96cd985406b9e977ad330a835783a46a3b8ac13e7e629c420c063b20e93a019007194a0cd3695e5c691b26a53ccea6605639b375eeddffe68d582ff68b08c7951cd90df1284e2a5d046a7568d01d637eebcd83cd94fb1b3f5162ccd8bb3cb67645dbcce542aa1018939c18e6d643fc3f1be5e2074960afbf57c90567092120ffbfdfa9ab2ed4ca1f94304509e6eb21a4c08ad62be84e69d03e9adfb307217c8d3d84869043a4b4f2d2038556dcd5bee39005080732fdbda4ddcf8e0c5d39089d751797d7aaea353fb5f9b2f82f964e6449a057313f49e769c2682914cb2df22111c3e5e612b7e559f3c2a781d22902ed5fb182209a8fc997c90a4b43805006cbba1ad7a602f9aa90230143c16e5be8c474e722a6794332c6bb48ee990be944f1a471fe938c4ba303006d2360c86372db43dcbe07f6c53054f4f24993efd9ceed817faaf60651afddb4d4a3c63c4ad9f03cca544c3ab52f3a9a48c0aec51bed5a7ea1ede0ebd08fda56dc2c4a248e119553163c004fbef123c90b46e4bae8d00b8b2014fc4f863747a808c9e743e5eb5b01b196bbda54ff7511e3bab936b47dec1173cc743748b46577d86e16b1090009a065c84073e4b5c55c0059082f393426e734cdfab435c5a0698ff90f2c9580cca91fa1e9120f982fd1aec19a11e1614dacd6a91e315c8cc09987fcbff6fa7b60f78606bb3bd4965d03fbb88d2b07ef529a4eee2dfb2da720d9c709a72fd1415a1a852c415d042e1eb6a1ac462701400cb7be51a1fe852c202610ae78c643e309dac00c6fb39a380d52d91673245b451560ad9515ca7424029195c6b0b637ec108ed61eec57d56a6d03d40d6634eb7e6784532a01eb80b421bca2abfb76433dfd89e7e5c82ac61e08a11bb8c2dab597e5d8b94062aa9b6e26079cfdf47) (by decide +kernel)

private def box38 : ℕ × ℕ := (0x60e000005d0000000000000000000000000000000000000032600000307000001360000,0x64c0000060e0000030700000307000003070000060e000003450000060e000003070000)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma ok38 : Closed box38.1 box38.2 :=
  closed (t := decode 0x1872ad1d38018a64362c4c0ff09f1e28b310bd21beed4d30618343c8234116d7e3f4175a50b15a62b5fab796582e71f44a801a60ee72ebd0cea6cfb822b631a01eb435f4c1ebed08ad27f4d26260ae131a65104377116c7f19172b997916474a77eb0c47c608b49076b25d3a76e53740fbded116d7f36596925aa95cb1a44fdaecb3658a5055d11e30498489d70fb854d98d2550ee5247e3f0f65d969e80792d1d7a1b09dea3427c1892e01d9d2b94eb957be73babece053aa2ba2bc88bf1e56dc986dde14e2890d5a9e9774cd8501137f0709ae972742f8767e8d0379b490535cac0ed0ea2f0a1ed0b56c4e30646d1fad665cbab8974006ef94e74bae4694f41af8c6ecbe3753141c89f384534f4e1f0eb0df019dec77cca707e68d7beac30471c4ac522df01784b1fcaa1fd40a58c8a347924642168b5c64a940d59a0e85f4bb69e02fcec76c948a24552e20c76e9fb65fbbb86215d2812d5e623fd408cd20d9d6da799852dfd9fcee2cafcb800e2248acf4b9b033109fb30624051bc3d03ffd8e00879b45ab350cc2424dd5a2321c1cab312ef0e187b1ec13cc) (by decide +kernel)

private def topData : ℕ := 0x7e83d029caa165342e4359db6312adc0d7886e39f9cdbf6d1f109dfd7775bf06d2faac86e5f3fea3ec278b8f3106c34928d54873f3e493244b26ad111434414ac296e18fa467835f4369f00e6331fe8ea45eaab8941998ba89bdc4beda7c2a9b00ef59c8af54f7d8418

private def boxes : List (ℕ × ℕ) :=
  [box0,box1,box2,box3,box4,box5,box6,box7,box8,box9,box10,box11,box12,box13,box14,box15,box16,box17,box18,box19,box20,box21,box22,box23,box24,box25,box26,box27,box28,box29,box30,box31,box32,box33,box34,box35,box36,box37,box38]

private lemma boxes_closed : AllClosed boxes :=
  ⟨ok0,ok1,ok2,ok3,ok4,ok5,ok6,ok7,ok8,ok9,ok10,ok11,ok12,ok13,ok14,ok15,ok16,ok17,ok18,ok19,ok20,ok21,ok22,ok23,ok24,ok25,ok26,ok27,ok28,ok29,ok30,ok31,ok32,ok33,ok34,ok35,ok36,ok37,ok38,trivial⟩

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
private lemma top_closed : Closed 0x60e000005d0000000000000000000000000000000000000032600000000000001360000 0x64c0000060e0000060e0000060e000003070000060e000003450000060e000003070000 :=
  check_sound boxes_closed (decode topData) (by decide +kernel)

private lemma closeModel {v : Point} (hv : Model v) (hb : InMass initial v) : False := by
  have hd : (denom:ℚ) = 406323200 := by norm_num [denom]
  have pos : (0:ℚ)<406323200 := by norm_num
  have hs (i : MId) : scaled v i.val = 406323200*v (Fin.castLE (by decide : 9≤31) i) := by
    simp only [scaled,show i.val<31 by omega,i.isLt,dif_pos,if_pos]
    rfl
  have ends : ∀ i : MId,G 0x60e000005d0000000000000000000000000000000000000032600000000000001360000 i.val = initial.l i ∧ G 0x64c0000060e0000060e0000060e000003070000060e000003450000060e000003070000 i.val = initial.u i := by decide +kernel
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
private lemma fromMass (closeModel : ∀ {v : Point}, Model v → InMass initial v → False) :
  ∀ (a b z : ℚ) (s L R : Fin 7 → ℚ),
  let S := ∑ j,s j
  let E := ∑ j,s j*s (j+1)
  let K (j : Fin 7) := s j+s (j+2)+s (j+4)
  let Q (j : Fin 7) := s (j-1)+s (j+1)
  let X := ∑ j,L j
  let Y := ∑ j,R j
  6/25 < a → a ≤ b → a ≤ 1/4 → 1/2 < a+b → a+b+S=1 →
  b ≤ 13/50 → s 4 ≤ s 0 → s 0 ≤ 1/8 → 13/100 < s 2 ∧ s 2 ≤ 27/200 →
  (∀ j,0<s j) → 1/2 ≤ a+K 0 → b<K 0 → K 0<9/25 → (∀ j,K j ≤ K 0) →
  1/50 < E+(9/50)*(a+b-1/2) → E<11/250 →
  1/50+(2/25)*(a+b-1/2)<z → z+X ≤ a*b → z+Y ≤ a*b →
  197/2000<z+X+Y+E → z+X+Y+E ≤ 1/9 →
  (∀ j,0 ≤ L j ∧ 0 ≤ R j) →
  (∀ j,L j ≤ a*s j ∧ R j ≤ b*s j) →
  (∀ j,L j ≤ s j*max 0 (1/2-b-Q j) ∧ R j ≤ s j*max 0 (1/2-a-Q j)) →
  (∀ j,L j+R j+s j*Q j ≤ (69/200)*s j) →
  (∀ j,L (j+1)+R (j+1) ≤ s (j+1)*(1/2-K j) ∧
       L (j+3)+R (j+3) ≤ s (j+3)*(1/2-K j)) →
  (∀ j : Fin 7,j=0∨j=2∨j=4 →
    L j ≤ s j*(1/2-b-Q j) ∧ R j ≤ s j*(1/2-a-Q j)) →
  (1/50)*a < z*(1/2-b) → (1/50)*b < z*(1/2-a) →
  (∀ j, 1/2 ≤ a+K j → (1/50)*a < (1/2-K j)*(L j+L (j+2)+L (j+4))) →
  (∀ j, 1/2 ≤ b+K j → (1/50)*b < (1/2-K j)*(R j+R (j+2)+R (j+4))) →
  (∀ u v : ℚ, ∀ w : Fin 7 → ℚ, (0 ≤ u ∧ u ≤ 1) → (0 ≤ v ∧ v ≤ 1) →
    (∀ j,0 ≤ w j ∧ w j ≤ 1) →
    1/50<z*u*v+(∑ j,L j*w j)*u+(∑ j,R j*w j)*v+∑ j,s j*s (j+1)*w j*w (j+1) +
    (69/200)*max 0 (1/2-(a*u+b*v+∑ j,s j*w j))) →
  1/4 < b → 1/20 < s 0 → s 5 ≤ s 4 → s 6 ≤ s 0 →
  (a+b)/50 < (1/2-K 0)*(1/9-z-E) →
  b/50 < b*E+(a*b-z)*(a+b-1/2) →
  (∀ j, b/50 < b*(E-s j*Q j)+(a*b-z)*(a+b-1/2+s j)) →
  False := by
  intro a b z s L R
  dsimp only
  intro aLo ab aHi abLo hsum bHi ord s0 s2 sp cover bk kHi top rLo rHi zn za zb totalLo totalHi nn
    caps hcap hd hp _ haZ hbZ tA tB cut bLo s0Lo s5 s6 _ _ _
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
  have el (j : Fin 7) : ev (Erdos128S2LowerCertificate.L j) v = L j := by simpa only [Erdos128S2LowerCertificate.L,ev_V] using vl j
  have er (j : Fin 7) : ev (Erdos128S2LowerCertificate.R j) v = R j := by simpa only [Erdos128S2LowerCertificate.R,ev_V] using vr j
  have ec (j : Fin 7) : ev (C j) v = s j*s (j+1) := by simpa only [C,ev_V] using vc j
  have et (j : Fin 7) : ev (T j) v = s j+s (j+2)+s (j+4) := by simp only [T,ev_cat,es]
  have ek : ev K v = s 0+s 2+s 4 := et 0
  have em : ev SM v = 1 := by
    simp only [SM,ev_cat,ev_flatFn,es,ea,eb]
    linarith only [hsum]
  have eL : ev EL v = ∑ j,L j := by simp only [EL,ev_flatFn,el]
  have eR : ev ER v = ∑ j,R j := by simp only [ER,ev_flatFn,er]
  have eC : ev EC v = ∑ j,s j*s (j+1) := by simp only [EC,ev_flatFn,ec]
  have eT : ev TOT v = z+(∑ j,L j)+(∑ j,R j)+(∑ j,s j*s (j+1)) := by
    simp only [TOT,ev_cat,eC,eL,eR,ez]
    ring
  have ePL (j : Fin 7) : ev (ST Erdos128S2LowerCertificate.L j) v = L j+L (j+2)+L (j+4) := by
    simp only [ST,ev_cat,el]
  have ePR (j : Fin 7) : ev (ST Erdos128S2LowerCertificate.R j) v = R j+R (j+2)+R (j+4) := by
    simp only [ST,ev_cat,er]
  have eqN (j : Fin 7) : ev (QN j) v = s (j+1)+s (j-1) := by simp only [QN,ev_cat,es]
  change 1/2 ≤ a+(s 0+s 2+s 4) at cover
  have K0 : 1/4 ≤ s 0+s 2+s 4 := by linarith only [cover,aHi]
  have sumS : (∑ j,s j) = s 0+s 1+s 2+s 3+s 4+s 5+s 6 := by
    rw [Fin.sum_univ_seven]
  have mass : a+b+(s 0+s 1+s 2+s 3+s 4+s 5+s 6)=1 := by
    rwa [sumS] at hsum
  have hgeo (i : Nat) : Holds (geom i) v := by
    by_cases hi : i ≤ 22
    · interval_cases i
      · simp only [geom,Holds,ev_cat,ev_times,em,ea,eb,ek,es,eqN,et,if_pos (by decide : 7<13)]; norm_num
      · simp only [geom,Holds,ev_cat,ev_times,em,ea,eb,ek,es,eqN,et,if_pos (by decide : 7<13)]; norm_num
      · simp only [geom,Holds,ev_cat,ev_times,em,ea,eb,ek,es,eqN,et,if_pos (by decide : 7<13)]; linarith only [ab]
      · change b < s 0+s 2+s 4 at bk
        simp only [geom,Holds,ev_cat,ev_times,eb,ek]; linarith only [bk]
      · simp only [geom,Holds,ev_cat,ev_times,em,ea,eb,ek,es,eqN,et,if_pos (by decide : 7<13)]; linarith only [cover]
      · simp only [geom,Holds,ev_cat,ev_times,em,ea,eb,ek,es,eqN,et,if_pos (by decide : 7<13)]; exact kHi.le
      · simp only [geom,Holds,ev_cat,ev_times,em,ea,eb,ek,es,eqN,et,if_pos (by decide : 7<13)]; linarith only [abLo]
      · have ht := top (Fin.ofNat 7 (7-6)); simp only [geom,Holds,ev_cat,ev_times,em,ea,eb,ek,es,eqN,et,if_pos (by decide : 7<13)]; change _ ≤ s 0+s 2+s 4 at ht; linarith only [ht]
      · have ht := top (Fin.ofNat 7 (8-6)); simp only [geom,Holds,ev_cat,ev_times,em,ea,eb,ek,es,eqN,et,if_pos (by decide : 8<13)]; change _ ≤ s 0+s 2+s 4 at ht; linarith only [ht]
      · have ht := top (Fin.ofNat 7 (9-6)); simp only [geom,Holds,ev_cat,ev_times,em,ea,eb,ek,es,eqN,et,if_pos (by decide : 9<13)]; change _ ≤ s 0+s 2+s 4 at ht; linarith only [ht]
      · have ht := top (Fin.ofNat 7 (10-6)); simp only [geom,Holds,ev_cat,ev_times,em,ea,eb,ek,es,eqN,et,if_pos (by decide : 10<13)]; change _ ≤ s 0+s 2+s 4 at ht; linarith only [ht]
      · have ht := top (Fin.ofNat 7 (11-6)); simp only [geom,Holds,ev_cat,ev_times,em,ea,eb,ek,es,eqN,et,if_pos (by decide : 11<13)]; change _ ≤ s 0+s 2+s 4 at ht; linarith only [ht]
      · have ht := top (Fin.ofNat 7 (12-6)); simp only [geom,Holds,ev_cat,ev_times,em,ea,eb,ek,es,eqN,et,if_pos (by decide : 12<13)]; change _ ≤ s 0+s 2+s 4 at ht; linarith only [ht]
      · simp only [geom,Holds,ev_cat,ev_times,em,ea,eb,ek,es,eqN,et,if_pos (by decide : 7<13)]; linarith only [ord]
      · simp only [geom,Holds,ev_cat,ev_times,em,ea,eb,ek,es,eqN,et,if_pos (by decide : 7<13)]; change s 1+s 6+b ≤ 1/2; linarith only [mass,cover,(sp 3).le,(sp 5).le]
      · simp only [geom,Holds,ev_cat,ev_times,em,ea,eb,ek,es,eqN,et,if_pos (by decide : 7<13)]; change s 3+s 1+b ≤ 1/2; linarith only [mass,cover,(sp 5).le,(sp 6).le]
      · simp only [geom,Holds,ev_cat,ev_times,em,ea,eb,ek,es,eqN,et,if_pos (by decide : 7<13)]; change s 5+s 3+b ≤ 1/2; linarith only [mass,cover,(sp 1).le,(sp 6).le]
      · simp only [geom,Holds,ev_cat,ev_times,em,ea,eb,ek,es,eqN,et,if_pos (by decide : 7<13)]; linarith only [mass,(sp 3).le,(sp 5).le,(sp 6).le]
      · simp only [geom,Holds,ev_cat,ev_times,em,ea,eb,ek,es,eqN,et,if_pos (by decide : 7<13)]; linarith only [mass,(sp 1).le,(sp 5).le,(sp 6).le]
      · simp only [geom,Holds,ev_cat,ev_times,em,ea,eb,ek,es,eqN,et,if_pos (by decide : 7<13)]; linarith only [mass,(sp 1).le,(sp 3).le,(sp 6).le]
      · simp only [geom,Holds,ev_cat,ev_times,em,ea,eb,ek,es,eqN,et,if_pos (by decide : 7<13)]; linarith only [mass,(sp 1).le,(sp 3).le,(sp 5).le]
      · simp only [geom,Holds,ev_cat,ev_times,em,ea,eb,ek,es,eqN,et,if_pos (by decide : 7<13)]; linarith only [s5]
      · simp only [geom,Holds,ev_cat,ev_times,em,ea,eb,ek,es,eqN,et,if_pos (by decide : 7<13)]; linarith only [s6]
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
    refine ⟨hgeo,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,hall,?_,?_,?_,?_⟩
    · intro j; simp only [vc,vs]
    · intro j
      simp only [el,es,ev_cat,eqN,eb]
      have heq : (1/2:ℚ)-(s (j+1)+s (j-1)+b) = 1/2-b-(s (j-1)+s (j+1)) := by ring
      rw [heq]
      exact (hcap j).1
    · intro j
      simp only [er,es,ev_cat,eqN,ea]
      have heq : (1/2:ℚ)-(s (j+1)+s (j-1)+a) = 1/2-a-(s (j-1)+s (j+1)) := by ring
      rw [heq]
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
  · change (initial.l 0:ℚ)/denom ≤ s 0 ∧ s 0 ≤ (initial.u 0:ℚ)/denom
    have lo : (initial.l 0:ℚ)/denom = 1/20 := by decide +kernel
    have hi : (initial.u 0:ℚ)/denom = 1/8 := by decide +kernel
    rw [lo,hi]
    exact ⟨s0Lo.le,s0⟩
  · change (initial.l 1:ℚ)/denom ≤ s 1 ∧ s 1 ≤ (initial.u 1:ℚ)/denom
    have lo : (initial.l 1:ℚ)/denom = 0 := by decide +kernel
    have hi : (initial.u 1:ℚ)/denom = 1/4 := by decide +kernel
    rw [lo,hi]
    exact ⟨(sp 1).le,by linarith only [mass,abLo,K0,(sp 3).le,(sp 5).le,(sp 6).le]⟩
  · change (initial.l 2:ℚ)/denom ≤ s 2 ∧ s 2 ≤ (initial.u 2:ℚ)/denom
    have lo : (initial.l 2:ℚ)/denom = 13/100 := by decide +kernel
    have hi : (initial.u 2:ℚ)/denom = 27/200 := by decide +kernel
    rw [lo,hi]
    exact ⟨s2.1.le,s2.2⟩
  · change (initial.l 3:ℚ)/denom ≤ s 3 ∧ s 3 ≤ (initial.u 3:ℚ)/denom
    have lo : (initial.l 3:ℚ)/denom = 0 := by decide +kernel
    have hi : (initial.u 3:ℚ)/denom = 1/4 := by decide +kernel
    rw [lo,hi]
    exact ⟨(sp 3).le,by linarith only [mass,abLo,K0,(sp 1).le,(sp 5).le,(sp 6).le]⟩
  · change (initial.l 4:ℚ)/denom ≤ s 4 ∧ s 4 ≤ (initial.u 4:ℚ)/denom
    have lo : (initial.l 4:ℚ)/denom = 0 := by decide +kernel
    have hi : (initial.u 4:ℚ)/denom = 1/8 := by decide +kernel
    rw [lo,hi]
    exact ⟨(sp 4).le,ord.trans s0⟩
  · change (initial.l 5:ℚ)/denom ≤ s 5 ∧ s 5 ≤ (initial.u 5:ℚ)/denom
    have lo : (initial.l 5:ℚ)/denom = 0 := by decide +kernel
    have hi : (initial.u 5:ℚ)/denom = 1/4 := by decide +kernel
    rw [lo,hi]
    exact ⟨(sp 5).le,by linarith only [s5,ord,s0]⟩
  · change (initial.l 6:ℚ)/denom ≤ s 6 ∧ s 6 ≤ (initial.u 6:ℚ)/denom
    have lo : (initial.l 6:ℚ)/denom = 0 := by decide +kernel
    have hi : (initial.u 6:ℚ)/denom = 1/4 := by decide +kernel
    rw [lo,hi]
    exact ⟨(sp 6).le,by linarith only [s6,s0]⟩
  · change (initial.l 7:ℚ)/denom ≤ a ∧ a ≤ (initial.u 7:ℚ)/denom
    have lo : (initial.l 7:ℚ)/denom = 6/25 := by decide +kernel
    have hi : (initial.u 7:ℚ)/denom = 1/4 := by decide +kernel
    rw [lo,hi]
    exact ⟨aLo.le,aHi⟩
  · change (initial.l 8:ℚ)/denom ≤ b ∧ b ≤ (initial.u 8:ℚ)/denom
    have lo : (initial.l 8:ℚ)/denom = 1/4 := by decide +kernel
    have hi : (initial.u 8:ℚ)/denom = 13/50 := by decide +kernel
    rw [lo,hi]
    exact ⟨bLo.le,bHi⟩

end Erdos128S2LowerCertificate

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := Erdos128S2LowerCertificate.fromMass Erdos128S2LowerCertificate.closeModel
