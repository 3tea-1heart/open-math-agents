import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1

/-!
# Proof of `Erdos19.erdos_19.R1.H1.R1.H3.R1.H2.R1.H1.R1.H1.R1.H4.R1.H4.R1.H4.R1.H2.R1.H1.R1.H3.R1.H3.R1.H1.R1.H1`

Closes `|L_3| = 12`, `Δ_3 = 4`, `[6,6,6,6,6,3,3]` `7`-coloring with `n_0 ≤ 3` and `|P| ≤ 5`
via `close_of_k7_exact_sched` over `10448` canonical `5`-slot tuples (`10400` zero-hit + `48` Q-neighbor hit cases).
-/

namespace E19H1R1H1

open Finset E19BatchAEngine E19H1Closers1
open scoped Classical

private inductive WTree
  | L (v : ℕ)
  | N (k : ℕ) (lo hi : WTree)

open WTree

private def nl (k a b : ℕ) : WTree := N k (L a) (L b)

private def WTree.get : WTree → ℕ → ℕ
  | L v, _ => v
  | N k lo hi, x => if Nat.blt x k then lo.get x else hi.get x

private def bitAt (x i : ℕ) : Bool :=
  Nat.beq ((x / 2 ^ i) % 2) 1

private def pop7 (x : ℕ) : ℕ :=
  (if bitAt x 0 then 1 else 0) + (if bitAt x 1 then 1 else 0) +
  (if bitAt x 2 then 1 else 0) + (if bitAt x 3 then 1 else 0) +
  (if bitAt x 4 then 1 else 0) + (if bitAt x 5 then 1 else 0) +
  (if bitAt x 6 then 1 else 0)

private def fut7 (x t : ℕ) : ℕ :=
  (if Nat.blt t 1 && bitAt x 1 then 1 else 0) +
  (if Nat.blt t 2 && bitAt x 2 then 1 else 0) +
  (if Nat.blt t 3 && bitAt x 3 then 1 else 0) +
  (if Nat.blt t 4 && bitAt x 4 then 1 else 0) +
  (if Nat.blt t 5 && bitAt x 5 then 1 else 0) +
  (if Nat.blt t 6 && bitAt x 6 then 1 else 0)

private def stateDeg (k : ℕ) : ℕ :=
  match k with | 0 => 3 | 1 => 0 | 2 => 1 | 3 => 1 | 4 => 1 | 5 => 1 | 6 => 1 | 7 => 1 | 8 => 1 | 9 => 2 | 10 => 2 | 11 => 2 | 12 => 2 | 13 => 2 | 14 => 2 | 15 => 2 | 16 => 2 | 17 => 2 | 18 => 2 | 19 => 2 | 20 => 2 | 21 => 2 | 22 => 2 | 23 => 2 | 24 => 2 | 25 => 2 | 26 => 2 | 27 => 2 | 28 => 2 | 29 => 2 | _ => 3

private def stateU (k : ℕ) : ℕ :=
  match k with | 0 => 0 | 1 => 0 | 2 => 1 | 3 => 2 | 4 => 4 | 5 => 8 | 6 => 16 | 7 => 32 | 8 => 64 | 9 => 3 | 10 => 5 | 11 => 9 | 12 => 17 | 13 => 33 | 14 => 65 | 15 => 6 | 16 => 10 | 17 => 18 | 18 => 34 | 19 => 66 | 20 => 12 | 21 => 20 | 22 => 36 | 23 => 68 | 24 => 24 | 25 => 40 | 26 => 72 | 27 => 48 | 28 => 80 | 29 => 96 | _ => 0

private def uToK (u : ℕ) : ℕ :=
  match u with | 0 => 1 | 1 => 2 | 2 => 3 | 4 => 4 | 8 => 5 | 16 => 6 | 32 => 7 | 64 => 8 | 3 => 9 | 5 => 10 | 9 => 11 | 17 => 12 | 33 => 13 | 65 => 14 | 6 => 15 | 10 => 16 | 18 => 17 | 34 => 18 | 66 => 19 | 12 => 20 | 20 => 21 | 36 => 22 | 68 => 23 | 24 => 24 | 40 => 25 | 72 => 26 | 48 => 27 | 80 => 28 | 96 => 29 | _ => 0

private def perm20 (pid t : ℕ) : ℕ :=
  match pid with
  | 0 => match t with | 0 => 2 | 1 => 3 | 2 => 4 | 3 => 0 | 4 => 1 | 5 => 5 | 6 => 6 | _ => 0
  | 1 => match t with | 0 => 1 | 1 => 3 | 2 => 4 | 3 => 0 | 4 => 2 | 5 => 5 | 6 => 6 | _ => 0
  | 2 => match t with | 0 => 1 | 1 => 2 | 2 => 4 | 3 => 0 | 4 => 3 | 5 => 5 | 6 => 6 | _ => 0
  | 3 => match t with | 0 => 1 | 1 => 2 | 2 => 3 | 3 => 0 | 4 => 4 | 5 => 5 | 6 => 6 | _ => 0
  | 4 => match t with | 0 => 0 | 1 => 3 | 2 => 4 | 3 => 1 | 4 => 2 | 5 => 5 | 6 => 6 | _ => 0
  | 5 => match t with | 0 => 0 | 1 => 2 | 2 => 4 | 3 => 1 | 4 => 3 | 5 => 5 | 6 => 6 | _ => 0
  | 6 => match t with | 0 => 0 | 1 => 2 | 2 => 3 | 3 => 1 | 4 => 4 | 5 => 5 | 6 => 6 | _ => 0
  | 7 => match t with | 0 => 0 | 1 => 1 | 2 => 4 | 3 => 2 | 4 => 3 | 5 => 5 | 6 => 6 | _ => 0
  | 8 => match t with | 0 => 0 | 1 => 1 | 2 => 3 | 3 => 2 | 4 => 4 | 5 => 5 | 6 => 6 | _ => 0
  | 9 => match t with | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3 | 4 => 4 | 5 => 5 | 6 => 6 | _ => 0
  | 10 => match t with | 0 => 2 | 1 => 3 | 2 => 4 | 3 => 0 | 4 => 1 | 5 => 6 | 6 => 5 | _ => 0
  | 11 => match t with | 0 => 1 | 1 => 3 | 2 => 4 | 3 => 0 | 4 => 2 | 5 => 6 | 6 => 5 | _ => 0
  | 12 => match t with | 0 => 1 | 1 => 2 | 2 => 4 | 3 => 0 | 4 => 3 | 5 => 6 | 6 => 5 | _ => 0
  | 13 => match t with | 0 => 1 | 1 => 2 | 2 => 3 | 3 => 0 | 4 => 4 | 5 => 6 | 6 => 5 | _ => 0
  | 14 => match t with | 0 => 0 | 1 => 3 | 2 => 4 | 3 => 1 | 4 => 2 | 5 => 6 | 6 => 5 | _ => 0
  | 15 => match t with | 0 => 0 | 1 => 2 | 2 => 4 | 3 => 1 | 4 => 3 | 5 => 6 | 6 => 5 | _ => 0
  | 16 => match t with | 0 => 0 | 1 => 2 | 2 => 3 | 3 => 1 | 4 => 4 | 5 => 6 | 6 => 5 | _ => 0
  | 17 => match t with | 0 => 0 | 1 => 1 | 2 => 4 | 3 => 2 | 4 => 3 | 5 => 6 | 6 => 5 | _ => 0
  | 18 => match t with | 0 => 0 | 1 => 1 | 2 => 3 | 3 => 2 | 4 => 4 | 5 => 6 | 6 => 5 | _ => 0
  | 19 => match t with | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3 | 4 => 4 | 5 => 6 | 6 => 5 | _ => 0
  | _ => t

private def validProf (p n0 n1 n2 : ℕ) : Bool :=
  Nat.ble 2 p && Nat.ble p 5 && Nat.ble n0 3 &&
  Nat.beq (n0 + n1 + n2) p &&
  Nat.ble (3 * (13 - p) + 1 + n1 + 2 * n2) 36 &&
  Nat.ble 36 (4 * (13 - p) + n1 + 2 * n2)

private def qPairs6 (m : ℕ) : ℕ :=
  match m with | 0 => 6 | 1 => 4 | 2 => 2 | 3 => 1 | _ => 0

private def qPairs3 (m : ℕ) : ℕ :=
  match m with | 0 => 3 | 1 => 1 | _ => 0

private def qTri6 (m : ℕ) : ℕ :=
  if Nat.beq m 0 then 2 else if Nat.beq m 1 then 1 else 0

private def qTri3 (m : ℕ) : ℕ :=
  if Nat.beq m 0 then 1 else 0

private def idx5 (k0 k1 k2 k3 k4 : ℕ) : ℕ :=
  (((k0 * 30 + k1) * 30 + k2) * 30 + k3) * 30 + k4

private def cntBit5 (u0 u1 u2 u3 u4 c : ℕ) : ℕ :=
  (if bitAt u0 c then 1 else 0) + (if bitAt u1 c then 1 else 0) +
  (if bitAt u2 c then 1 else 0) + (if bitAt u3 c then 1 else 0) +
  (if bitAt u4 c then 1 else 0)

private def cntBoth5 (u0 u1 u2 u3 u4 c d : ℕ) : ℕ :=
  (if bitAt u0 c && bitAt u0 d then 1 else 0) +
  (if bitAt u1 c && bitAt u1 d then 1 else 0) +
  (if bitAt u2 c && bitAt u2 d then 1 else 0) +
  (if bitAt u3 c && bitAt u3 d then 1 else 0) +
  (if bitAt u4 c && bitAt u4 d then 1 else 0)

private def isValid5 (k0 k1 k2 k3 k4 : ℕ) : Bool :=
  let d0 := stateDeg k0; let d1 := stateDeg k1; let d2 := stateDeg k2
  let d3 := stateDeg k3; let d4 := stateDeg k4
  let u0 := stateU k0; let u1 := stateU k1; let u2 := stateU k2
  let u3 := stateU k3; let u4 := stateU k4
  let p := (if Nat.ble d0 2 then 1 else 0) + (if Nat.ble d1 2 then 1 else 0) +
           (if Nat.ble d2 2 then 1 else 0) + (if Nat.ble d3 2 then 1 else 0) +
           (if Nat.ble d4 2 then 1 else 0)
  let n0 := (if Nat.beq d0 0 then 1 else 0) + (if Nat.beq d1 0 then 1 else 0) +
            (if Nat.beq d2 0 then 1 else 0) + (if Nat.beq d3 0 then 1 else 0) +
            (if Nat.beq d4 0 then 1 else 0)
  let n1 := (if Nat.beq d0 1 then 1 else 0) + (if Nat.beq d1 1 then 1 else 0) +
            (if Nat.beq d2 1 then 1 else 0) + (if Nat.beq d3 1 then 1 else 0) +
            (if Nat.beq d4 1 then 1 else 0)
  let n2 := (if Nat.beq d0 2 then 1 else 0) + (if Nat.beq d1 2 then 1 else 0) +
            (if Nat.beq d2 2 then 1 else 0) + (if Nat.beq d3 2 then 1 else 0) +
            (if Nat.beq d4 2 then 1 else 0)
  if !validProf p n0 n1 n2 then false else
  let w0 := cntBit5 u0 u1 u2 u3 u4 0; let w1 := cntBit5 u0 u1 u2 u3 u4 1
  let w2 := cntBit5 u0 u1 u2 u3 u4 2; let w3 := cntBit5 u0 u1 u2 u3 u4 3
  let w4 := cntBit5 u0 u1 u2 u3 u4 4; let w5 := cntBit5 u0 u1 u2 u3 u4 5
  let w6 := cntBit5 u0 u1 u2 u3 u4 6
  if !(Nat.ble w0 w1 && Nat.ble w1 w2 && Nat.ble w2 w3 && Nat.ble w3 w4 &&
       Nat.ble w5 w6 && Nat.ble w6 3) then false else
  if !(Nat.ble (cntBoth5 u0 u1 u2 u3 u4 5 6) 1) then false else
  if !(Nat.ble (cntBoth5 u0 u1 u2 u3 u4 0 5) 2 && Nat.ble (cntBoth5 u0 u1 u2 u3 u4 1 5) 2 &&
       Nat.ble (cntBoth5 u0 u1 u2 u3 u4 2 5) 2 && Nat.ble (cntBoth5 u0 u1 u2 u3 u4 3 5) 2 &&
       Nat.ble (cntBoth5 u0 u1 u2 u3 u4 4 5) 2 && Nat.ble (cntBoth5 u0 u1 u2 u3 u4 0 6) 2 &&
       Nat.ble (cntBoth5 u0 u1 u2 u3 u4 1 6) 2 && Nat.ble (cntBoth5 u0 u1 u2 u3 u4 2 6) 2 &&
       Nat.ble (cntBoth5 u0 u1 u2 u3 u4 3 6) 2 && Nat.ble (cntBoth5 u0 u1 u2 u3 u4 4 6) 2) then false else
  let q := 13 - p
  let qp := qPairs6 w0 + qPairs6 w1 + qPairs6 w2 + qPairs6 w3 + qPairs6 w4 + qPairs3 w5 + qPairs3 w6
  let qtri := qTri6 w0 + qTri6 w1 + qTri6 w2 + qTri6 w3 + qTri6 w4 + qTri3 w5 + qTri3 w6
  Nat.ble (2 * qp) (q * (q - 1)) && Nat.ble (3 * qtri) (q * ((q - 1) / 2))

private def non0Code (key : ℕ) : ℕ :=
  match key with
  | 27959 => 20
  | 195548 => 33
  | 196448 => 17
  | 196469 => 25
  | 838649 => 20
  | 4218548 => 18
  | 5027609 => 20
  | 5028548 => 18
  | 5028569 => 34
  | 5029469 => 20
  | 5866464 => 32
  | 5883269 => 11
  | 5885069 => 12
  | 5893464 => 16
  | 5893949 => 24
  | 5909369 => 11
  | 5910239 => 11
  | 5911169 => 12
  | 6288269 => 10
  | 6314369 => 10
  | 6315239 => 10
  | 6371069 => 11
  | 6397169 => 11
  | 6425069 => 12
  | 6719339 => 11
  | 6721139 => 12
  | 7097369 => 10
  | 7098239 => 10
  | 7124339 => 10
  | 7180169 => 11
  | 7207139 => 11
  | 7234169 => 12
  | 15198269 => 9
  | 15224369 => 9
  | 15225239 => 9
  | 16007369 => 9
  | 16008239 => 9
  | 16034339 => 9
  | 18521069 => 10
  | 18547169 => 10
  | 19330169 => 10
  | 19357139 => 10
  | 20951069 => 11
  | 20977169 => 11
  | 21005069 => 11
  | 21787139 => 11
  | 21814169 => 11
  | 22625069 => 12
  | _ => 0

private def dSc5 (s : ℕ) : ℕ :=
  match s with
  | 0 => 4096
  | 1 => 585
  | 2 => 584
  | 3 => 576
  | 4 => 512
  | _ => 0

private def stairOk5Fast (b0 b1 b2 b3 b4 : Bool) (s0 s1 s2 s3 s4 : ℕ) : Bool :=
  let v := (if b0 then dSc5 s0 else 0) + (if b1 then dSc5 s1 else 0) +
           (if b2 then dSc5 s2 else 0) + (if b3 then dSc5 s3 else 0) +
           (if b4 then dSc5 s4 else 0)
  Nat.blt v 4096 && Nat.ble (v % 8) 1 && Nat.ble ((v / 8) % 8) 2 &&
  Nat.ble ((v / 64) % 8) 3 && Nat.ble (v / 512) 4

private def checkSlot (d u a pid isVs : ℕ) : Bool :=
  if Nat.ble d 2 then
    let need := 7 - 2 * d - isVs
    Nat.beq (pop7 a) need &&
    (!(bitAt a 0 && bitAt u (perm20 pid 0))) &&
    (!(bitAt a 1 && bitAt u (perm20 pid 1))) &&
    (!(bitAt a 2 && bitAt u (perm20 pid 2))) &&
    (!(bitAt a 3 && bitAt u (perm20 pid 3))) &&
    (!(bitAt a 4 && bitAt u (perm20 pid 4))) &&
    (!(bitAt a 5 && bitAt u (perm20 pid 5))) &&
    (!(bitAt a 6 && bitAt u (perm20 pid 6)))
  else
    Nat.beq a 0

private def checkRound5 (a0 a1 a2 a3 a4 vs pid t : ℕ) (bon : ℕ → ℕ → ℕ) : Bool :=
  let c := perm20 pid t
  let base := if Nat.ble 5 t then 3 else 0
  stairOk5Fast
    (bitAt a0 t) (bitAt a1 t) (bitAt a2 t) (bitAt a3 t) (bitAt a4 t)
    (base + (if Nat.beq vs 0 then 1 else 0) + fut7 a0 t + bon 0 c)
    (base + (if Nat.beq vs 1 then 1 else 0) + fut7 a1 t + bon 1 c)
    (base + (if Nat.beq vs 2 then 1 else 0) + fut7 a2 t + bon 2 c)
    (base + (if Nat.beq vs 3 then 1 else 0) + fut7 a3 t + bon 3 c)
    (base + (if Nat.beq vs 4 then 1 else 0) + fut7 a4 t + bon 4 c)

private def checkSched5 (k0 k1 k2 k3 k4 w : ℕ) (bon : ℕ → ℕ → ℕ) : Bool :=
  let a0 := w % 128; let r1 := w / 128
  let a1 := r1 % 128; let r2 := r1 / 128
  let a2 := r2 % 128; let r3 := r2 / 128
  let a3 := r3 % 128; let r4 := r3 / 128
  let a4 := r4 % 128; let r5 := r4 / 128
  let vs := r5 % 5
  let pid := r5 / 5
  let d0 := stateDeg k0; let d1 := stateDeg k1; let d2 := stateDeg k2
  let d3 := stateDeg k3; let d4 := stateDeg k4
  let u0 := stateU k0; let u1 := stateU k1; let u2 := stateU k2
  let u3 := stateU k3; let u4 := stateU k4
  let dVs := match vs with | 0 => d0 | 1 => d1 | 2 => d2 | 3 => d3 | _ => d4
  Nat.blt pid 20 && Nat.ble dVs 2 &&
  checkSlot d0 u0 a0 pid (if Nat.beq vs 0 then 1 else 0) &&
  checkSlot d1 u1 a1 pid (if Nat.beq vs 1 then 1 else 0) &&
  checkSlot d2 u2 a2 pid (if Nat.beq vs 2 then 1 else 0) &&
  checkSlot d3 u3 a3 pid (if Nat.beq vs 3 then 1 else 0) &&
  checkSlot d4 u4 a4 pid (if Nat.beq vs 4 then 1 else 0) &&
  checkRound5 a0 a1 a2 a3 a4 vs pid 0 bon &&
  checkRound5 a0 a1 a2 a3 a4 vs pid 1 bon &&
  checkRound5 a0 a1 a2 a3 a4 vs pid 2 bon &&
  checkRound5 a0 a1 a2 a3 a4 vs pid 3 bon &&
  checkRound5 a0 a1 a2 a3 a4 vs pid 4 bon &&
  checkRound5 a0 a1 a2 a3 a4 vs pid 5 bon &&
  checkRound5 a0 a1 a2 a3 a4 vs pid 6 bon

set_option maxRecDepth 200000 in
private def wTree0_0 : WTree := N 150956 (N 56900 (N 29330 (N 5608 (N 3080 (N 1138 (N 954 (N 186 (N 54 (N 36 (L 0x1fffc00000) (nl 38 0x1fafc00000 0x1befc00000)) (N 59 (nl 58 0x1f0fc00000 0x1b8fc00000) (nl 156 0x218fe00000 0x1faf000000))) (N 248 (N 188 (L 0x1faf000000) (nl 218 0x1bef000000 0x1beb800000)) (N 936 (nl 931 0x1be7800000 0x17ffff8000) (nl 938 0x17afff8000 0x13efff8000)))) (N 1086 (N 1044 (N 958 (L 0x170fff8000) (nl 959 0x138fff8000 0x20cfffc000)) (N 1071 (nl 1056 0x170f9f8000 0x17af9f8000) (nl 1078 0x170f9f8000 0x138f9f8000))) (N 1106 (N 1100 (nl 1088 0x17af5f8000 0x13ef5f8000) (nl 1104 0x170f5f8000 0x170f5f8000)) (N 1109 (nl 1108 0x138f5f8000 0x138f5f8000) (nl 1118 0x20cf5fc000 0x12fbdf8000))))) (N 1649 (N 1401 (N 1167 (N 1148 (L 0x12abdf8000) (nl 1164 0x12f7df8000 0x1707df8000)) (N 1169 (nl 1168 0x14a7df8000 0x12a7df8000) (nl 1374 0x20c7dfc000 0x170d1f8000))) (N 1556 (N 1528 (nl 1430 0x170d1f8000 0x170d1f8000) (nl 1554 0x138e1f8000 0x170e1f8000)) (N 1644 (nl 1614 0x138e1f8000 0x17071f8000) (nl 1648 0x170e1f8000 0x138e1f8000)))) (N 2274 (N 1708 (N 1678 (L 0x20ce1fc000) (nl 1707 0x12ab1f8000 0x14a71f8000)) (N 1768 (nl 1738 0x12a71f8000 0x12ab1f8000) (nl 1769 0x12a71f8000 0x20c71fc000))) (N 2871 (N 2330 (nl 2301 0x170d1d0000 0x170d1d0000) (nl 2844 0x170d1d0000 0x170f9b0000)) (N 3024 (nl 2900 0x170f9b0000 0x170f5b0000) (nl 3051 0x170e1b0000 0x170e1b0000)))))) (N 4703 (N 3976 (N 3778 (N 3356 (N 3328 (L 0x170e1b0000) (nl 3354 0x138e1b0000 0x170e1b0000)) (N 3756 (nl 3414 0x138e1b0000 0x17071b0000) (nl 3767 0x17af9e0000 0x168f9e0000))) (N 3806 (N 3796 (L 0x138f9e0000) (nl 3804 0x168f5e0000 0x170f5e0000)) (N 3894 (nl 3864 0x138f5e0000 0x1707de0000) (nl 3947 0x170c9e0000 0x168e1e0000)))) (N 4349 (N 4136 (N 4108 (L 0x168e1e0000) (nl 4134 0x138d1e0000 0x170d1e0000)) (N 4344 (nl 4194 0x138d1e0000 0x17059e0000) (nl 4348 0x170e1e0000 0x138e1e0000))) (N 4686 (N 4407 (nl 4378 0x20ce1f0000 0x12ab1e0000) (nl 4408 0x14a71e0000 0x12a71e0000)) (N 4695 (nl 4688 0x17af5e0000 0x13ef5e0000) (nl 4701 0x168f5e0000 0x170f5e0000))))) (N 5154 (N 4768 (N 4709 (N 4704 (L 0x138f5e0000) (nl 4708 0x170f5e0000 0x138f5e0000)) (N 4761 (nl 4738 0x20cf5f0000 0x12abde0000) (nl 4767 0x1707de0000 0x14a7de0000))) (N 4978 (N 4817 (nl 4791 0x12a7de0000 0x170c9e0000) (nl 4875 0x168e1e0000 0x168e1e0000)) (N 5033 (nl 5031 0x138d1e0000 0x170d1e0000) (nl 5091 0x138d1e0000 0x17059e0000)))) (N 5338 (N 5188 (N 5158 (L 0x170e1e0000) (nl 5159 0x138e1e0000 0x20ce1f0000)) (N 5218 (nl 5217 0x12ab1e0000 0x14a71e0000) (nl 5248 0x12a71e0000 0x138e1e0000))) (N 5588 (N 5369 (nl 5368 0x12ab1e0000 0x12a71e0000) (nl 5586 0x20c71f0000 0x17af5e0000)) (N 5604 (nl 5600 0x13ef5e0000 0x170f5e0000) (nl 5606 0x170f5e0000 0x138f5e0000))))))) (N 7701 (N 6115 (N 5716 (N 5664 (N 5636 (N 5609 (L 0x138f5e0000) (nl 5618 0x20cf5e8000 0x12fbde0000)) (N 5648 (nl 5638 0x12cbde0000 0x12abde0000) (nl 5660 0x12f7de0000 0x1707de0000))) (N 5667 (N 5665 (L 0x1707de0000) (nl 5666 0x14c7de0000 0x12c7de0000)) (N 5669 (nl 5668 0x14a7de0000 0x12a7de0000) (nl 5690 0x20c7de8000 0x170c9e0000)))) (N 5990 (N 5876 (N 5745 (L 0x168e1e0000) (nl 5874 0x168e1e0000 0x170d1e0000)) (N 5903 (nl 5901 0x138d1e0000 0x170d1e0000) (nl 5930 0x138d1e0000 0x170d1e0000))) (N 6054 (N 6028 (nl 6024 0x17059e0000 0x170e1e0000) (nl 6029 0x138e1e0000 0x20ce1e8000)) (N 6086 (nl 6056 0x170e1e0000 0x138e1e0000) (nl 6114 0x12cb1e0000 0x17071e0000))))) (N 6568 (N 6207 (N 6146 (N 6116 (L 0x14c71e0000) (nl 6144 0x12c71e0000 0x170e1e0000)) (N 6149 (nl 6148 0x138e1e0000 0x138e1e0000) (nl 6178 0x20ce1e8000 0x12ab1e0000))) (N 6268 (N 6209 (nl 6208 0x14a71e0000 0x12a71e0000) (nl 6238 0x20c71e8000 0x12ab1e0000)) (N 6548 (nl 6269 0x12a71e0000 0x20c71e8000) (nl 6564 0x12f7d70000 0x1687d70000)))) (N 7168 (N 6956 (N 6569 (L 0x12a7d70000) (nl 6928 0x2065f78000 0x138d170000)) (N 7048 (nl 7014 0x138d170000 0x1687170000) (nl 7108 0x138d170000 0x12a7170000))) (N 7467 (N 7448 (nl 7169 0x12a7170000 0x2065578000) (nl 7464 0x12f7cf0000 0x1687cf0000)) (N 7469 (nl 7468 0x14a7cf0000 0x12a7cf0000) (nl 7674 0x2065ef8000 0x170d0f0000)))))) (N 28100 (N 8008 (N 7884 (N 7828 (N 7730 (L 0x170d0f0000) (nl 7827 0x170d0f0000 0x158d0f0000)) (N 7855 (nl 7854 0x138d0f0000 0x168e0f0000) (nl 7856 0x158d0f0000 0x138d0f0000))) (N 7948 (N 7944 (nl 7914 0x168b0f0000 0x16870f0000) (nl 7947 0x168e0f0000 0x158d0f0000)) (N 7978 (nl 7949 0x138d0f0000 0x20ce0f8000) (nl 8007 0x12ab0f0000 0x14a70f0000)))) (N 27954 (N 8068 (N 8038 (L 0x12a70f0000) (nl 8039 0x12ab0f0000 0x20694f8000)) (N 27936 (nl 8069 0x12a70f0000 0x20654f8000) (nl 27938 0xebfffff00 0xaffffff00))) (N 28071 (N 28044 (nl 27958 0xe8fffff00 0xaafffff00) (nl 28056 0xe8f9fff00 0xebf9fff00)) (N 28086 (nl 28078 0xe8f9fff00 0xaaf9fff00) (nl 28088 0xebf5fff00 0xbed7fff00))))) (N 28528 (N 28148 (N 28108 (N 28104 (L 0xe8f5fff00) (nl 28106 0xe8f5fff00 0xacf5fff00)) (N 28118 (nl 28109 0xaaf5fff00 0x206d7fff80) (nl 28138 0xafbdfff00 0xaabdfff00))) (N 28169 (N 28167 (nl 28164 0xaf7dfff00 0xe87dfff00) (nl 28168 0xca7dfff00 0xaa7dfff00)) (N 28401 (nl 28374 0x2065ffff80 0xf0d1fff00) (nl 28430 0xf0d1fff00 0xf0d1fff00)))) (N 28678 (N 28614 (N 28554 (L 0xb8d1fff00) (nl 28556 0xe8e1fff00 0xb8d1fff00)) (N 28648 (nl 28644 0xe871fff00 0xe8e1fff00) (nl 28649 0xb8d1fff00 0x206d1fff80))) (N 28768 (N 28708 (nl 28707 0xaab1fff00 0xca71fff00) (nl 28738 0xaa71fff00 0xaab1fff00)) (N 29274 (nl 28769 0xaa71fff00 0x20655fff80) (nl 29301 0xf0d1dbf00 0xf0d1dbf00)))))))) (N 34464 (N 32369 (N 31407 (N 30796 (N 30328 (N 29900 (N 29844 (L 0xf0d1dbf00) (nl 29871 0xf0f9bbf00 0xf0f9bbf00)) (N 30051 (nl 30024 0xf0f5bbf00 0xf0e1bbf00) (nl 30080 0xf0e1bbf00 0xf0e1bbf00))) (N 30414 (N 30354 (L 0xb8e1bbf00) (nl 30356 0xf0e1bbf00 0xb8e1bbf00)) (N 30767 (nl 30756 0xf071bbf00 0xebf9f3f00) (nl 30778 0xe8f9f3f00 0xaaf9f3f00)))) (N 31108 (N 30864 (N 30804 (L 0xe8f5f3f00) (nl 30806 0xe8f5f3f00 0xacf5f3f00)) (N 30947 (nl 30894 0xe87df3f00 0xf0c9f3f00) (nl 30976 0xe8e1f3f00 0xe8e1f3f00))) (N 31344 (N 31136 (nl 31134 0xb8d1f3f00 0xf0d1f3f00) (nl 31194 0xb8d1f3f00 0xf059f3f00)) (N 31349 (nl 31348 0xe8e1f3f00 0xb8d1f3f00) (nl 31378 0x206d1f3f80 0xaab1f3f00))))) (N 31817 (N 31704 (N 31688 (N 31408 (L 0xca71f3f00) (nl 31686 0xaa71f3f00 0xebf5f3f00)) (N 31701 (nl 31695 0xbed7f3f00 0xe8f5f3f00) (nl 31703 0xe8f5f3f00 0xacf5f3f00))) (N 31761 (N 31709 (nl 31708 0xe8f5f3f00 0xaaf5f3f00) (nl 31738 0x206d7f3f80 0xaabdf3f00)) (N 31768 (nl 31767 0xe87df3f00 0xca7df3f00) (nl 31791 0xaa7df3f00 0xf0c9f3f00)))) (N 32158 (N 32031 (N 31875 (L 0xe8e1f3f00) (nl 31978 0xe8e1f3f00 0xb8d1f3f00)) (N 32091 (nl 32033 0xf0d1f3f00 0xb8d1f3f00) (nl 32154 0xf059f3f00 0xe8e1f3f00))) (N 32218 (N 32188 (nl 32159 0xb8d1f3f00 0x206d1f3f80) (nl 32217 0xaab1f3f00 0xca71f3f00)) (N 32338 (nl 32248 0xaa71f3f00 0xb8d1f3f00) (nl 32368 0xaab1f3f00 0xaa71f3f00)))))) (N 33029 (N 32666 (N 32609 (N 32600 (N 32586 (L 0x20655f3f80) (nl 32588 0xebf5ebf00 0xbed7ebf00)) (N 32606 (nl 32604 0xe8f5ebf00 0xe8f5ebf00) (nl 32608 0xacf5ebf00 0xaaf5ebf00))) (N 32648 (N 32636 (nl 32618 0x206d7ebf80 0xafbdebf00) (nl 32638 0xacbdebf00 0xaabdebf00)) (N 32664 (nl 32660 0xaf7debf00 0xe87debf00) (nl 32665 0xe87debf00 0xcc7debf00)))) (N 32874 (N 32669 (N 32667 (L 0xac7debf00) (nl 32668 0xca7debf00 0xaa7debf00)) (N 32716 (nl 32690 0x2067daff80 0xf0c9ebf00) (nl 32745 0xe8e1ebf00 0xe8e1ebf00))) (N 32930 (N 32901 (nl 32876 0xf0d1ebf00 0xb8d1ebf00) (nl 32903 0xf0d1ebf00 0xb8d1ebf00)) (N 33024 (nl 32990 0xf0d1ebf00 0xf059ebf00) (nl 33028 0xe8e1ebf00 0xb8d1ebf00))))) (N 33238 (N 33144 (N 33086 (N 33054 (L 0x206d1ebf80) (nl 33056 0xe8e1ebf00 0xb8d1ebf00)) (N 33115 (nl 33114 0xacb1ebf00 0xe871ebf00) (nl 33116 0xcc71ebf00 0xac71ebf00))) (N 33178 (N 33148 (nl 33146 0xe8e1ebf00 0xb8d1ebf00) (nl 33149 0xb8d1ebf00 0x206d1ebf80)) (N 33208 (nl 33207 0xaab1ebf00 0xca71ebf00) (nl 33209 0xaa71ebf00 0x20659ebf80)))) (N 33928 (N 33548 (N 33268 (L 0xaab1ebf00) (nl 33269 0xaa71ebf00 0x20655ebf80)) (N 33568 (nl 33564 0x12f6f3bf80 0xf05f7bf00) (nl 33569 0xa35f7bf00 0x2065f7bf80))) (N 34108 (N 34014 (nl 33956 0xaae17bf00 0xace17bf00) (nl 34048 0xf0597bf00 0xaae17bf00)) (N 34169 (nl 34168 0xa3597bf00 0xa3557bf00) (nl 34448 0x206557bf80 0x12f6ebbf80))))))) (N 42928 (N 36508 (N 34944 (N 34827 (N 34469 (N 34467 (L 0xf05efbf00) (nl 34468 0xc35efbf00 0xa35efbf00)) (N 34701 (nl 34674 0x2065efbf80 0xf0d0fbf00) (nl 34730 0xf0d0fbf00 0xf0d0fbf00))) (N 34855 (N 34828 (L 0xcae0fbf00) (nl 34854 0xaae0fbf00 0xe8e0fbf00)) (N 34884 (nl 34856 0xcce0fbf00 0xace0fbf00) (nl 34914 0xf098fbf00 0xf058fbf00)))) (N 35038 (N 34949 (N 34947 (L 0xe8e0fbf00) (nl 34948 0xcae0fbf00 0xaae0fbf00)) (N 35007 (nl 34978 0x206d0fbf80 0xa398fbf00) (nl 35008 0xc358fbf00 0xa358fbf00))) (N 35728 (N 35068 (nl 35039 0xa394fbf00 0x20694fbf80) (nl 35069 0xa354fbf00 0x20654fbf80)) (N 35756 (nl 35754 0xb8e193f00 0xf0e193f00) (nl 35814 0xb8e193f00 0xf07193f00))))) (N 40101 (N 37491 (N 36594 (N 36534 (L 0xb8d1c3f00) (nl 36536 0xf0d1c3f00 0xb8d1c3f00)) (N 37431 (nl 37378 0xf059c3f00 0xb8d1c3f00) (nl 37433 0xf0d1c3f00 0xb8d1c3f00))) (N 38303 (N 38276 (nl 38274 0xf059c3f00 0xf0d1c3f00) (nl 38301 0xb8d1c3f00 0xf0d1c3f00)) (N 38390 (nl 38330 0xb8d1c3f00 0xf0d1c3f00) (nl 40074 0xf059c3f00 0xf0d0d3f00)))) (N 41308 (N 41248 (N 40130 (L 0xf0d0d3f00) (nl 41244 0xf0d0d3f00 0xf0e1a3f00)) (N 41278 (nl 41249 0xb8e1a3f00 0x20ce1a3f80) (nl 41307 0xaaa9a3f00 0xca69a3f00))) (N 42088 (N 42058 (nl 42054 0xaa69a3f00 0xf0e1a3f00) (nl 42059 0xb8e1a3f00 0x20ce1a3f80)) (N 42118 (nl 42117 0xaaa9a3f00 0xca69a3f00) (nl 42924 0xaa69a3f00 0xf0e1a3f00)))))) (N 46709 (N 44756 (N 43016 (N 42956 (N 42929 (L 0xb8e1a3f00) (nl 42954 0x20ce1a3f80 0xf0e1a3f00)) (N 43014 (nl 42986 0xb8e1a3f00 0xaca9a3f00) (nl 43015 0xf071a3f00 0xcc69a3f00))) (N 44727 (N 43856 (nl 43828 0xac69a3f00 0xb8e133f00) (nl 43914 0xb8e133f00 0xf07133f00)) (N 44754 (nl 44728 0xd8e0b3f00 0xb8e0b3f00) (nl 44755 0xf0e0b3f00 0xd8e0b3f00)))) (N 45869 (N 45654 (N 44784 (L 0xb8e0b3f00) (nl 44814 0xf0b0b3f00 0xf070b3f00)) (N 45838 (nl 45748 0xe8e1c3f00 0xb8d1c3f00) (nl 45868 0xaab1c3f00 0xaa71c3f00))) (N 46649 (N 46646 (nl 46644 0x20c65a3f80 0xe8e1c3f00) (nl 46648 0xb8d1c3f00 0xb8d1c3f00)) (N 46707 (nl 46678 0x20cd1c3f80 0xaab1c3f00) (nl 46708 0xca71c3f00 0xaa71c3f00))))) (N 49408 (N 48478 (N 48444 (N 47548 (L 0x20c69a3f80) (nl 47608 0xaae163f00 0xa35963f00)) (N 48448 (nl 48447 0xe8e0e3f00 0xcae0e3f00) (nl 48449 0xaae0e3f00 0x20cd0d3f80))) (N 49348 (N 48508 (nl 48507 0xa398e3f00 0xc358e3f00) (nl 49344 0xa358e3f00 0xe8e1c3f00)) (N 49378 (nl 49349 0xb8d1c3f00 0x20cd1c3f80) (nl 49407 0xaab1c3f00 0xca71c3f00)))) (N 51239 (N 49469 (N 49438 (L 0xaa71c3f00) (nl 49468 0xaab1c3f00 0xaa71c3f00)) (N 50369 (nl 50368 0x20c65a3f80 0xa35563f00) (nl 51238 0x2065563f80 0xa394e3f00))) (N 52169 (N 51269 (nl 51268 0x20694e3f80 0xa354e3f00) (nl 52168 0x20654e3f80 0xa35563f00)) (N 56844 (nl 53069 0x2065563f80 0x20654e3f80) (nl 56871 0xf0f9bba00 0xf0f9bba00))))))))) (N 115494 (N 90748 (N 84791 (N 68307 (N 59033 (N 58108 (N 57356 (N 57328 (L 0xf0f5bba00) (nl 57354 0xb8e1bba00 0xf0e1bba00)) (N 57767 (nl 57414 0xb8e1bba00 0xf071bba00) (nl 57796 0xe8f9f3a00 0xe8f5f3a00))) (N 58194 (N 58134 (L 0xb8d1f3a00) (nl 58136 0xf0d1f3a00 0xb8d1f3a00)) (N 58978 (nl 58695 0xf059f3a00 0xe8f5f3a00) (nl 59031 0xb8d1f3a00 0xf0d1f3a00)))) (N 59990 (N 59876 (N 59091 (L 0xb8d1f3a00) (nl 59874 0xf059f3a00 0xf0d1eba00)) (N 59903 (nl 59901 0xb8d1eba00 0xf0d1eba00) (nl 59930 0xb8d1eba00 0xf0d1eba00))) (N 68244 (N 61701 (nl 61674 0xf059eba00 0xf0d0fba00) (nl 61730 0xf0d0fba00 0xf0d0fba00)) (N 68249 (nl 68248 0xf0e1a3a00 0xb8e1a3a00) (nl 68278 0x20ce1a3b00 0xaaa9a3a00))))) (N 70015 (N 69118 (N 69058 (N 68308 (L 0xca69a3a00) (nl 69054 0xaa69a3a00 0xf0e1a3a00)) (N 69088 (nl 69059 0xb8e1a3a00 0x20ce1a3b00) (nl 69117 0xaaa9a3a00 0xca69a3a00))) (N 69954 (N 69928 (nl 69924 0xaa69a3a00 0xf0e1a3a00) (nl 69929 0xb8e1a3a00 0x20ce1a3b00)) (N 69986 (nl 69956 0xf0e1a3a00 0xb8e1a3a00) (nl 70014 0xaca9a3a00 0xf071a3a00)))) (N 71754 (N 70856 (N 70016 (L 0xcc69a3a00) (nl 70828 0xac69a3a00 0xb8e133a00)) (N 71727 (nl 70914 0xb8e133a00 0xf07133a00) (nl 71728 0xd8e0b3a00 0xb8e0b3a00))) (N 71814 (N 71756 (nl 71755 0xf0e0b3a00 0xd8e0b3a00) (nl 71784 0xb8e0b3a00 0xf0b0b3a00)) (N 84762 (nl 84756 0xf070b3a00 0xebf9f3300) (nl 84778 0xe2f9f3600 0xaaf9f3300)))))) (N 86660 (N 85690 (N 85044 (N 84864 (N 84804 (L 0xe4f5f3600) (nl 84806 0xe8f5f3300 0xacf5f3300)) (N 84984 (nl 84958 0xe87df3300 0xb8c9f3600) (nl 84986 0xe8e1f3600 0xb8c5f3600))) (N 85349 (N 85344 (L 0xe869f3600) (nl 85348 0xe8e1f3600 0xb2d1f3600)) (N 85407 (nl 85378 0x20ce1f3700 0xaaa9f3600) (nl 85408 0xca69f3600 0xaa69f3600)))) (N 85941 (N 85761 (N 85701 (L 0xe4f5f3600) (nl 85703 0xe8f5f3300 0xacf5f3300)) (N 85881 (nl 85828 0xe87df3300 0xb8c9f3600) (nl 85883 0xe8e1f3600 0xb8c5f3600))) (N 86188 (N 86158 (nl 86154 0xe869f3600 0xe8e1f3600) (nl 86159 0xb2d1f3600 0x20ce1f3700)) (N 86218 (nl 86217 0xaaa9f3600 0xca69f3600) (nl 86600 0xaa69f3600 0xe8f5eb300))))) (N 87116 (N 87024 (N 86751 (N 86724 (L 0xe87deb300) (nl 86726 0xe8e1eb600 0xb8c9eb600)) (N 86780 (nl 86753 0xe8e1eb600 0xb8c9eb600) (nl 86840 0xe8e1eb600 0xe869eb600))) (N 87056 (N 87029 (nl 87028 0xe8e1eb600 0xb2d1eb600) (nl 87054 0x20ce1eb700 0xe8e1eb600)) (N 87114 (nl 87086 0xb4d1eb600 0xaca9eb600) (nl 87115 0xe869eb600 0xcc69eb600)))) (N 88827 (N 88014 (N 87928 (L 0xac69eb600) (nl 87956 0xaae17b600 0xace17b600)) (N 88551 (nl 88524 0xf0597b600 0xe8e0fb600) (nl 88580 0xe8e0fb600 0xe8e0fb600))) (N 88856 (N 88854 (nl 88828 0xcae0fb600 0xaae0fb600) (nl 88855 0xe8e0fb600 0xcce0fb600)) (N 88914 (nl 88884 0xace0fb600 0xf098fb600) (nl 90744 0xf058fb600 0xe8e1c3600))))))) (N 112708 (N 94314 (N 92454 (N 91559 (N 90807 (N 90749 (L 0xb8d1c3600) (nl 90778 0x20ce1c3700 0xaab1c3600)) (N 91554 (nl 90808 0xca71c3600 0xaa71c3600) (nl 91558 0xe8e1c3600 0xb8d1c3600))) (N 91618 (N 91588 (L 0x20ce1c3700) (nl 91617 0xaab1c3600 0xca71c3600)) (N 92428 (nl 92424 0xaa71c3600 0xe8e1c3600) (nl 92429 0xb8d1c3600 0x20ce1c3700)))) (N 93356 (N 92514 (N 92456 (L 0xe8e1c3600) (nl 92486 0xb8d1c3600 0xacb1c3600)) (N 92516 (nl 92515 0xe871c3600 0xcc71c3600) (nl 93328 0xac71c3600 0xaae153600))) (N 94254 (N 94227 (nl 93414 0xace153600 0xf05953600) (nl 94228 0xcae0d3600 0xaae0d3600)) (N 94256 (nl 94255 0xe8e0d3600 0xcce0d3600) (nl 94284 0xace0d3600 0xf098d3600))))) (N 101608 (N 100646 (N 99838 (N 99654 (L 0xf058d3600) (nl 99748 0xe8e1c3600 0xb8d1c3600)) (N 99869 (nl 99868 0xaab1c3600 0xaa71c3600) (nl 100644 0x20c65c3700 0xe8e1c3600))) (N 100707 (N 100649 (nl 100648 0xb8d1c3600 0xb8d1c3600) (nl 100678 0x20ce1c3700 0xaab1c3600)) (N 100709 (nl 100708 0xca71c3600 0xaa71c3600) (nl 101548 0x20c69c3700 0xaae163600)))) (N 102508 (N 102448 (N 102444 (L 0xa35963600) (nl 102447 0xe8e0e3600 0xcae0e3600)) (N 102478 (nl 102449 0xaae0e3600 0x20ce0d3700) (nl 102507 0xa398e3600 0xc358e3600))) (N 112689 (N 112686 (nl 112344 0xa358e3600 0xe8e1f3c00) (nl 112688 0xebf5f3c00 0xbed7f3c00)) (N 112699 (nl 112697 0xe4f5f3c00 0xe8f5f3c00) (nl 112704 0xacf5f3c00 0xe8f5f3c00)))))) (N 113696 (N 113098 (N 112877 (N 112757 (N 112709 (L 0xaaf5f3c00) (nl 112738 0x206d7f3e00 0xaabdf3c00)) (N 112768 (nl 112767 0xe87df3c00 0xca7df3c00) (nl 112798 0xaa7df3c00 0xb8c9f3c00))) (N 113038 (N 112937 (nl 112879 0xe8e1f3c00 0xace1f3c00) (nl 113034 0xe869f3c00 0xf0d1f3c00)) (N 113068 (nl 113039 0xb8d1f3c00 0x20cc5f3e00) (nl 113097 0xb899f3c00 0xd859f3c00)))) (N 113604 (N 113338 (N 113154 (L 0xb859f3c00) (nl 113248 0xe8e1f3c00 0xb8d1f3c00)) (N 113369 (nl 113368 0xaab1f3c00 0xaa71f3c00) (nl 113596 0x20655f3e00 0xe8f5ebc00))) (N 113664 (N 113636 (nl 113606 0xe8f5ebc00 0xacf5ebc00) (nl 113656 0xacbdebc00 0xe87debc00)) (N 113666 (nl 113665 0xe87debc00 0xcc7debc00) (nl 113694 0xac7debc00 0xf0c9ebc00))))) (N 114144 (N 113909 (N 113776 (N 113747 (L 0xb8c9ebc00) (nl 113749 0xe8e1ebc00 0xace1ebc00)) (N 113904 (nl 113836 0xe8e1ebc00 0xe869ebc00) (nl 113908 0xf0d1ebc00 0xb8d1ebc00))) (N 113994 (N 113936 (nl 113934 0x20cc9ebe00 0xf0d1ebc00) (nl 113966 0xb8d1ebc00 0xb899ebc00)) (N 113996 (nl 113995 0xf059ebc00 0xd859ebc00) (nl 114024 0xb859ebc00 0xe8e1ebc00)))) (N 114209 (N 114149 (N 114146 (L 0xe8e1ebc00) (nl 114148 0xb8d1ebc00 0xb8d1ebc00)) (N 114207 (nl 114178 0x206d1ebe00 0xaab1ebc00) (nl 114208 0xca71ebc00 0xaa71ebc00))) (N 114894 (N 114808 (nl 114564 0x20659ebe00 0xf05f7bc00) (nl 114836 0xaac97bc00 0xacc57bc00)) (N 115108 (nl 115048 0xf0597bc00 0xaae17bc00) (nl 115464 0xa3597bc00 0xf05efbc00)))))))) (N 140668 (N 124078 (N 119304 (N 115978 (N 115736 (N 115707 (N 115547 (L 0xf0c8fbc00) (nl 115576 0xe8e0fbc00 0xe8e0fbc00)) (N 115734 (nl 115708 0xcac8fbc00 0xaac8fbc00) (nl 115735 0xf0d0fbc00 0xccc4fbc00))) (N 115944 (N 115764 (L 0xacc4fbc00) (nl 115794 0xf098fbc00 0xf058fbc00)) (N 115948 (nl 115947 0xe8e0fbc00 0xcae0fbc00) (nl 115949 0xaae0fbc00 0x206d0fbe00)))) (N 116907 (N 116844 (N 116007 (L 0xa398fbc00) (nl 116008 0xc358fbc00 0xa358fbc00)) (N 116849 (nl 116848 0xf0e193c00 0xb8e193c00) (nl 116878 0x20ce193e00 0xaab193c00))) (N 118439 (N 118434 (nl 116908 0xca7193c00 0xaa7193c00) (nl 118438 0xf0d1c3c00 0xb8d1c3c00)) (N 118497 (nl 118468 0x20cd1c3e00 0xb899c3c00) (nl 118498 0xd859c3c00 0xb859c3c00))))) (N 121135 (N 119395 (N 119334 (N 119308 (L 0xf0d1c3c00) (nl 119309 0xb8d1c3c00 0x20cd1c3e00)) (N 119366 (nl 119336 0xf0d1c3c00 0xb8d1c3c00) (nl 119394 0xb899c3c00 0xf059c3c00))) (N 120294 (N 120208 (nl 119396 0xd859c3c00 0xb859c3c00) (nl 120236 0xaad153c00 0xacd153c00)) (N 121108 (nl 121107 0xf05953c00 0xcad0d3c00) (nl 121134 0xaad0d3c00 0xf0d0d3c00)))) (N 123238 (N 121194 (N 121136 (L 0xccd0d3c00) (nl 121164 0xacd0d3c00 0xf098d3c00)) (N 123054 (nl 122244 0xf058d3c00 0xf0e1a3c00) (nl 123148 0xf0e1a3c00 0xb8e1a3c00))) (N 124044 (N 123269 (nl 123268 0xaaa5a3c00 0xaa65a3c00) (nl 123924 0x20c65a3e00 0xf0e1a3c00)) (N 124048 (nl 124046 0xf0e1a3c00 0xb8e1a3c00) (nl 124049 0xb8e1a3c00 0x20ce1a3e00)))))) (N 132268 (N 127646 (N 125847 (N 124109 (N 124107 (L 0xaaa9a3c00) (nl 124108 0xca69a3c00 0xaa69a3c00)) (N 125008 (nl 124948 0x20c69a3e00 0xb8e133c00) (nl 125844 0xaa711bc00 0xf0e0b3c00))) (N 125907 (N 125849 (nl 125848 0xd8e0b3c00 0xb8e0b3c00) (nl 125878 0x206e0b3e00 0xaab09bc00)) (N 126748 (nl 125908 0xca709bc00 0xaa709bc00) (nl 127644 0xb8d1c3c00 0xe8e1c3c00)))) (N 130408 (N 130348 (N 129444 (L 0xb8d1c3c00) (nl 130344 0xe8e0e3c00 0xe8e1c3c00)) (N 130378 (nl 130349 0xb8d1c3c00 0x20cd1c3e00) (nl 130407 0xaab1c3c00 0xca71c3c00))) (N 131368 (N 130468 (nl 130438 0xaa71c3c00 0xaab1c3c00) (nl 130469 0xaa71c3c00 0x20c65a3e00)) (N 132238 (nl 131369 0xa35563c00 0x2065563e00) (nl 132239 0xa394e3c00 0x20694e3e00))))) (N 140603 (N 140158 (N 139701 (N 132269 (L 0xa354e3c00) (nl 139686 0x20654e3e00 0xebf5f3c00)) (N 140031 (nl 139708 0xe8f5f3c00 0xaaf5f3c00) (nl 140151 0xf0d1f3c00 0xe8e1f3c00))) (N 140588 (N 140368 (nl 140338 0xb8d1f3c00 0xaab1f3c00) (nl 140586 0xaa71f3c00 0xebf5ebc00)) (N 140600 (nl 140595 0xbed7ebc00 0xe8f5ebc00) (nl 140601 0xe8f5ebc00 0xe8f5ebc00)))) (N 140638 (N 140608 (N 140604 (L 0xacf5ebc00) (nl 140606 0xe8f5ebc00 0xacf5ebc00)) (N 140618 (nl 140609 0xaaf5ebc00 0x206d7ebe00) (nl 140633 0xafbdebc00 0xacbdebc00))) (N 140662 (N 140655 (nl 140648 0xaabdebc00 0xaf7debc00) (nl 140661 0xe87debc00 0xe87debc00)) (N 140664 (nl 140663 0xcc7debc00 0xac7debc00) (nl 140667 0xe87debc00 0xca7debc00))))))) (N 142733 (N 141119 (N 140933 (N 140835 (N 140693 (N 140669 (L 0xaa7debc00) (nl 140691 0x2067dafe00 0xf0c9ebc00)) (N 140719 (nl 140717 0xb8c9ebc00 0xe8e1ebc00) (nl 140775 0xace1ebc00 0xe8e1ebc00))) (N 140879 (N 140874 (L 0xe869ebc00) (nl 140878 0xf0d1ebc00 0xb8d1ebc00)) (N 140930 (nl 140901 0x20cc9ebe00 0xf0d1ebc00) (nl 140931 0xf0d1ebc00 0xf0d1ebc00)))) (N 141054 (N 140992 (N 140963 (L 0xb8d1ebc00) (nl 140991 0xb899ebc00 0xf059ebc00)) (N 141021 (nl 140993 0xd859ebc00 0xb859ebc00) (nl 141028 0xe8e1ebc00 0xb8d1ebc00))) (N 141088 (N 141058 (nl 141056 0xe8e1ebc00 0xb8d1ebc00) (nl 141059 0xb8d1ebc00 0x206d1ebe00)) (N 141117 (nl 141114 0xaab1ebc00 0xe871ebc00) (nl 141118 0xca71ebc00 0xaa71ebc00))))) (N 141958 (N 141238 (N 141149 (N 141144 (L 0x20659ebe00) (nl 141148 0xe8e1ebc00 0xb8d1ebc00)) (N 141207 (nl 141178 0x206d1ebe00 0xaab1ebc00) (nl 141208 0xca71ebc00 0xaa71ebc00))) (N 141568 (N 141269 (nl 141268 0xaab1ebc00 0xaa71ebc00) (nl 141561 0x20655ebe00 0xf05f7bc00)) (N 141833 (nl 141778 0xa35f7bc00 0xaac97bc00) (nl 141891 0xacc57bc00 0xf0597bc00)))) (N 142468 (N 142168 (N 142018 (L 0xaae17bc00) (nl 142048 0xa3597bc00 0xaae17bc00)) (N 142461 (nl 142169 0xa3557bc00 0x206557be00) (nl 142467 0xf05efbc00 0xc35efbc00))) (N 142677 (N 142517 (nl 142491 0xa35efbc00 0xf0c8fbc00) (nl 142575 0xe8e0fbc00 0xe8e0fbc00)) (N 142731 (nl 142678 0xcac8fbc00 0xaac8fbc00) (nl 142732 0xf0d0fbc00 0xccc4fbc00)))))) (N 146278 (N 143069 (N 142888 (N 142854 (N 142761 (L 0xacc4fbc00) (nl 142791 0xf098fbc00 0xf058fbc00)) (N 142858 (nl 142857 0xe8e0fbc00 0xcae0fbc00) (nl 142859 0xaae0fbc00 0x206d0fbe00))) (N 142948 (N 142918 (nl 142917 0xa398fbc00 0xc358fbc00) (nl 142947 0xa358fbc00 0xcae0fbc00)) (N 143039 (nl 143038 0xaae0fbc00 0xa394fbc00) (nl 143068 0x20694fbe00 0xa354fbc00)))) (N 144534 (N 143759 (N 143754 (L 0x20654fbe00) (nl 143758 0xf0e193c00 0xb8e193c00)) (N 143817 (nl 143788 0x20ce193e00 0xaab193c00) (nl 143818 0xca7193c00 0xaa7193c00))) (N 144597 (N 144539 (nl 144538 0xf0d1c3c00 0xb8d1c3c00) (nl 144568 0x20cd1c3e00 0xb899c3c00)) (N 145431 (nl 144598 0xd859c3c00 0xb859c3c00) (nl 146274 0xf0d1c3c00 0xf0d1c3c00))))) (N 148131 (N 146391 (N 146330 (N 146279 (L 0xb8d1c3c00) (nl 146301 0x20cd1c3e00 0xf0d1c3c00)) (N 146333 (nl 146331 0xf0d1c3c00 0xf0d1c3c00) (nl 146363 0xb8d1c3c00 0xb899c3c00))) (N 147233 (N 146393 (nl 146392 0xf059c3c00 0xd859c3c00) (nl 147178 0xb859c3c00 0xaad153c00)) (N 148077 (nl 147291 0xacd153c00 0xf05953c00) (nl 148078 0xcad0d3c00 0xaad0d3c00)))) (N 149338 (N 148161 (N 148132 (L 0xf0d0d3c00) (nl 148133 0xccd0d3c00 0xacd0d3c00)) (N 149154 (nl 148191 0xf098d3c00 0xf058d3c00) (nl 149248 0xf0e1a3c00 0xb8e1a3c00))) (N 150058 (N 149369 (nl 149368 0xaaa5a3c00 0xaa65a3c00) (nl 150051 0x20c65a3e00 0xf0e1a3c00)) (N 150928 (nl 150921 0xb8e1a3c00 0xf0e1a3c00) (nl 150954 0xb8e1a3c00 0xf0e1a3c00)))))))))) (N 231955 (N 177920 (N 169108 (N 167636 (N 154738 (N 152788 (N 151019 (N 150988 (N 150958 (L 0xb8e1a3c00) (nl 150959 0xb8e1a3c00 0x20ce1a3e00)) (N 151017 (nl 151014 0xaaa9a3c00 0xf071a3c00) (nl 151018 0xca69a3c00 0xaa69a3c00))) (N 152754 (N 151858 (L 0x20c69a3e00) (nl 151918 0xb8e133c00 0xaa711bc00)) (N 152758 (nl 152757 0xf0e0b3c00 0xd8e0b3c00) (nl 152759 0xb8e0b3c00 0x206e0b3e00)))) (N 154556 (N 153658 (N 152817 (L 0xaab09bc00) (nl 152818 0xca709bc00 0xaa709bc00)) (N 153868 (nl 153838 0xb8d1c3c00 0xaab1c3c00) (nl 154554 0xaa71c3c00 0xe8e1c3c00))) (N 154649 (N 154644 (nl 154614 0xb8d1c3c00 0xe871c3c00) (nl 154648 0xe8e1c3c00 0xb8d1c3c00)) (N 154707 (nl 154678 0x20cd1c3e00 0xaab1c3c00) (nl 154708 0xca71c3c00 0xaa71c3c00))))) (N 157469 (N 156448 (N 155548 (N 154768 (L 0xaab1c3c00) (nl 154769 0xaa71c3c00 0x20c65a3e00)) (N 155669 (nl 155668 0xaae163c00 0xa35563c00) (nl 156447 0x2065563e00 0xcae0e3c00))) (N 156569 (N 156539 (nl 156538 0xaae0e3c00 0xa394e3c00) (nl 156568 0x20694e3e00 0xa354e3c00)) (N 157438 (nl 157348 0x20654e3e00 0xb8d1c3c00) (nl 157468 0xaab1c3c00 0xaa71c3c00)))) (N 167586 (N 159268 (N 158368 (L 0x20c65a3e00) (nl 159238 0xa35563c00 0xa394e3c00)) (N 160169 (nl 160168 0xa354e3c00 0xa35563c00) (nl 161069 0x2065563e00 0x20654e3e00))) (N 167606 (N 167600 (nl 167588 0xebf5ebc00 0xbed7ebc00) (nl 167604 0xe8f5ebc00 0xe8f5ebc00)) (N 167609 (nl 167608 0xacf5ebc00 0xaaf5ebc00) (nl 167618 0x206d7ebd00 0xafbdebc00)))))) (N 168115 (N 167876 (N 167667 (N 167660 (N 167638 (L 0xacbdebc00) (nl 167648 0xaabdebc00 0xaf7debc00)) (N 167665 (nl 167664 0xe87debc00 0xe87debc00) (nl 167666 0xcc7debc00 0xac7debc00))) (N 167690 (N 167668 (L 0xca7debc00) (nl 167669 0xaa7debc00 0x2067dafd00)) (N 167745 (nl 167716 0xf0c9ebc00 0xe8e1ebc00) (nl 167874 0xe8e1ebc00 0xf0d1ebc00)))) (N 168024 (N 167903 (N 167900 (L 0xb8d1ebc00) (nl 167901 0xf0d1ebc00 0xf0d1ebc00)) (N 167990 (nl 167930 0xb8d1ebc00 0xf0d1ebc00) (nl 168020 0xf059ebc00 0xe8e1ebc00))) (N 168054 (N 168028 (nl 168026 0xe8e1ebc00 0xb8d1ebc00) (nl 168029 0xb8d1ebc00 0x206d1ebd00)) (N 168086 (nl 168056 0xe8e1ebc00 0xb8d1ebc00) (nl 168114 0xacb1ebc00 0xe871ebc00))))) (N 168548 (N 168178 (N 168146 (N 168116 (L 0xcc71ebc00) (nl 168144 0xac71ebc00 0xe8e1ebc00)) (N 168149 (nl 168148 0xb8d1ebc00 0xb8d1ebc00) (nl 168176 0x206d1ebd00 0xacb1ebc00))) (N 168209 (N 168207 (nl 168206 0xaab1ebc00 0xac71ebc00) (nl 168208 0xca71ebc00 0xaa71ebc00)) (N 168268 (nl 168238 0x20659ebd00 0xaab1ebc00) (nl 168269 0xaa71ebc00 0x20655ebd00)))) (N 168803 (N 168566 (N 168560 (L 0x12f6f3bd00) (nl 168564 0xf05f7bc00 0xf05f7bc00)) (N 168569 (nl 168568 0xa55f7bc00 0xa35f7bc00) (nl 168776 0x2065f7bd00 0xacc97bc00))) (N 169014 (N 168928 (nl 168890 0xacc97bc00 0xf0597bc00) (nl 168956 0xaae17bc00 0xace17bc00)) (N 169046 (nl 169016 0xf0597bc00 0xa5597bc00) (nl 169048 0xace17bc00 0xaae17bc00))))))) (N 170816 (N 169855 (N 169545 (N 169465 (N 169169 (N 169109 (L 0xa3597bc00) (nl 169168 0x206597bd00 0xa3557bc00)) (N 169460 (nl 169448 0x206557bd00 0x12f6ebbd00) (nl 169464 0xf05efbc00 0xf05efbc00))) (N 169468 (N 169466 (L 0xc55efbc00) (nl 169467 0xa55efbc00 0xc35efbc00)) (N 169490 (nl 169469 0xa35efbc00 0x2065efbd00) (nl 169516 0xf0c8fbc00 0xe8e0fbc00)))) (N 169730 (N 169676 (N 169674 (L 0xe8e0fbc00) (nl 169675 0xf0d0fbc00 0xccc8fbc00)) (N 169702 (nl 169701 0xacc8fbc00 0xf0d0fbc00) (nl 169703 0xccc8fbc00 0xacc8fbc00))) (N 169827 (N 169790 (nl 169760 0xf0d0fbc00 0xf098fbc00) (nl 169824 0xf058fbc00 0xe8e0fbc00)) (N 169829 (nl 169828 0xcae0fbc00 0xaae0fbc00) (nl 169854 0x206d0fbd00 0xe8e0fbc00))))) (N 170007 (N 169944 (N 169886 (N 169856 (L 0xcce0fbc00) (nl 169884 0xace0fbc00 0xf098fbc00)) (N 169915 (nl 169914 0xa598fbc00 0xf058fbc00) (nl 169916 0xc558fbc00 0xa558fbc00))) (N 169948 (N 169946 (nl 169945 0xe8e0fbc00 0xcce0fbc00) (nl 169947 0xace0fbc00 0xcae0fbc00)) (N 169978 (nl 169949 0xaae0fbc00 0x206d0fbd00) (nl 169979 0xa398fbc00 0x20698fbd00)))) (N 170724 (N 170038 (N 170008 (L 0xc358fbc00) (nl 170009 0xa358fbc00 0x20658fbd00)) (N 170068 (nl 170039 0xa394fbc00 0x20694fbd00) (nl 170069 0xa354fbc00 0x20654fbd00))) (N 170756 (N 170729 (nl 170728 0xf0e193c00 0xb8e193c00) (nl 170754 0x20ce193d00 0xf0e193c00)) (N 170814 (nl 170786 0xb8e193c00 0xacb193c00) (nl 170815 0xf07193c00 0xcc7193c00)))))) (N 174290 (N 172431 (N 171594 (N 171509 (N 171504 (L 0xac7193c00) (nl 171508 0xf0d1c3c00 0xb8d1c3c00)) (N 171536 (nl 171534 0x20cd1c3d00 0xf0d1c3c00) (nl 171566 0xb8d1c3c00 0xb899c3c00))) (N 172378 (N 171596 (nl 171595 0xf059c3c00 0xd859c3c00) (nl 172374 0xb859c3c00 0xf0d1c3c00)) (N 172401 (nl 172379 0xb8d1c3c00 0x20cd1c3d00) (nl 172430 0xf0d1c3c00 0xf0d1c3c00)))) (N 173276 (N 172491 (N 172433 (L 0xf0d1c3c00) (nl 172463 0xb8d1c3c00 0xb899c3c00)) (N 172493 (nl 172492 0xf059c3c00 0xd859c3c00) (nl 173274 0xb859c3c00 0xf0d1c3c00))) (N 173330 (N 173301 (nl 173300 0xb8d1c3c00 0xf0d1c3c00) (nl 173303 0xf0d1c3c00 0xb8d1c3c00)) (N 174176 (nl 173390 0xf0d1c3c00 0xf059c3c00) (nl 174203 0xacd153c00 0xacd153c00))))) (N 176278 (N 175130 (N 175076 (N 175074 (L 0xf05953c00) (nl 175075 0xf0d0d3c00 0xccd0d3c00)) (N 175102 (nl 175101 0xacd0d3c00 0xf0d0d3c00) (nl 175103 0xccd0d3c00 0xacd0d3c00))) (N 176244 (N 175190 (nl 175160 0xf0d0d3c00 0xf098d3c00) (nl 176124 0xf058d3c00 0xf0e1a3c00)) (N 176248 (nl 176246 0xf0e1a3c00 0xb8e1a3c00) (nl 176249 0xb8e1a3c00 0x20ce1a3d00)))) (N 177056 (N 176309 (N 176307 (L 0xaaa9a3c00) (nl 176308 0xca69a3c00 0xaa69a3c00)) (N 177028 (nl 177021 0x20c69a3d00 0xf0e1a3c00) (nl 177054 0xb8e1a3c00 0xf0e1a3c00))) (N 177114 (N 177059 (nl 177058 0xb8e1a3c00 0xb8e1a3c00) (nl 177088 0x20ce1a3d00 0xaaa9a3c00)) (N 177118 (nl 177117 0xf071a3c00 0xca69a3c00) (nl 177119 0xaa69a3c00 0x20c69a3d00)))))))) (N 200276 (N 183449 (N 180656 (N 178916 (N 177986 (N 177928 (N 177924 (L 0xf0e1a3c00) (nl 177926 0xf0e1a3c00 0xb8e1a3c00)) (N 177954 (nl 177929 0xb8e1a3c00 0x20ce1a3d00) (nl 177956 0xf0e1a3c00 0xb8e1a3c00))) (N 178016 (N 178014 (L 0xaca9a3c00) (nl 178015 0xf071a3c00 0xcc69a3c00)) (N 178856 (nl 178828 0xac69a3c00 0xb8e133c00) (nl 178914 0xb8e133c00 0xf07133c00)))) (N 179756 (N 179728 (N 179724 (L 0xac711bc00) (nl 179727 0xf0e0b3c00 0xd8e0b3c00)) (N 179754 (nl 179729 0xb8e0b3c00 0x206e0b3d00) (nl 179755 0xf0e0b3c00 0xd8e0b3c00))) (N 179815 (N 179786 (nl 179784 0xb8e0b3c00 0xf0b0b3c00) (nl 179814 0xacb09bc00 0xf070b3c00)) (N 180628 (nl 179816 0xcc709bc00 0xac709bc00) (nl 180654 0xb8d1c3c00 0xe8e1c3c00))))) (N 181676 (N 180808 (N 180748 (N 180714 (L 0xb8d1c3c00) (nl 180744 0xe871c3c00 0xe8e1c3c00)) (N 180778 (nl 180749 0xb8d1c3c00 0x20cd1c3d00) (nl 180807 0xaab1c3c00 0xca71c3c00))) (N 181644 (N 180868 (nl 180838 0xaa71c3c00 0xaab1c3c00) (nl 180869 0xaa71c3c00 0x20c65a3d00)) (N 181648 (nl 181646 0xe8e1c3c00 0xb8d1c3c00) (nl 181649 0xb8d1c3c00 0x20cd1c3d00)))) (N 182548 (N 181707 (N 181678 (L 0xacb1c3c00) (nl 181706 0xaab1c3c00 0xac71c3c00)) (N 181709 (nl 181708 0xca71c3c00 0xaa71c3c00) (nl 182546 0x20c69a3d00 0xace163c00))) (N 183445 (N 182609 (nl 182608 0xaae163c00 0xa35963c00) (nl 183444 0x2065963d00 0xe8e0e3c00)) (N 183447 (nl 183446 0xcce0e3c00 0xace0e3c00) (nl 183448 0xcae0e3c00 0xaae0e3c00)))))) (N 196108 (N 184468 (N 184346 (N 183507 (N 183478 (L 0x20cd0d3d00) (nl 183479 0xa398e3c00 0x20698e3d00)) (N 183509 (nl 183508 0xc358e3c00 0xa358e3c00) (nl 184344 0x20658e3d00 0xe8e1c3c00))) (N 184407 (N 184349 (nl 184348 0xb8d1c3c00 0xb8d1c3c00) (nl 184378 0x20cd1c3d00 0xaab1c3c00)) (N 184409 (nl 184408 0xca71c3c00 0xaa71c3c00) (nl 184438 0x20c69a3d00 0xaab1c3c00)))) (N 186238 (N 185368 (N 184469 (L 0xaa71c3c00) (nl 185308 0x20c65a3d00 0xa35963c00)) (N 186207 (nl 185369 0xa35563c00 0x2065563d00) (nl 186208 0xc358e3c00 0xa358e3c00))) (N 187168 (N 186268 (nl 186239 0xa394e3c00 0x20694e3d00) (nl 186269 0xa354e3c00 0x20654e3d00)) (N 188069 (nl 187169 0xa35563c00 0x2065563d00) (nl 195568 0x20654e3d00 0xa35f7ae00))))) (N 196978 (N 196730 (N 196467 (N 196168 (L 0xa3597ae00) (nl 196464 0xa3557ae00 0xe15efae00)) (N 196674 (nl 196468 0xc35efae00 0xa35efae00) (nl 196701 0xe8c8fae00 0xe8c8fae00))) (N 196914 (N 196854 (nl 196828 0xe8c4fae00 0xaac8fae00) (nl 196856 0xe1d0fae00 0xacc4fae00)) (N 196948 (nl 196944 0xe158fae00 0xe1d0fae00) (nl 196949 0xaac2fae00 0x206e0bef00)))) (N 197756 (N 197038 (N 197007 (L 0xa398fae00) (nl 197008 0xc358fae00 0xa358fae00)) (N 197069 (nl 197068 0xa394fae00 0xa354fae00) (nl 197728 0x20646bef00 0xb8d192e00))) (N 198594 (N 198508 (nl 197814 0xb8d192e00 0xe87192e00) (nl 198536 0xb8d192e00 0xb8d192e00)) (N 199433 (nl 199378 0xe859c2e00 0xb8d192e00) (nl 199491 0xb8d192e00 0xe859c2e00))))))) (N 223978 (N 210478 (N 206728 (N 203308 (N 202074 (N 200303 (L 0xb8d18ae00) (nl 200390 0xb8d18ae00 0xe859c2e00)) (N 202130 (nl 202101 0xe8d0d2e00 0xe8d0d2e00) (nl 203248 0xe8d0d2e00 0xb2d1a2e00))) (N 204928 (N 204058 (L 0xaa69a2e00) (nl 204118 0xb2d1a2e00 0xaa69a2e00)) (N 205014 (nl 204956 0xb2d1a2e00 0xb4d1a2e00) (nl 205016 0xe869a2e00 0xac69a2e00)))) (N 208646 (N 206814 (N 206754 (L 0xb2d0b2e00) (nl 206756 0xe8e0b2e00 0xb4d0b2e00)) (N 207868 (nl 207748 0xe868b2e00 0xb2d1a2e00) (nl 207869 0xaa65a2e00 0x20655c2f00))) (N 209608 (N 208708 (nl 208648 0xb4d1a2e00 0xb2d1a2e00) (nl 208709 0xaa69a2e00 0x20659c2f00)) (N 210448 (nl 210444 0xa35962e00 0xe8d0d2e00) (nl 210449 0xaad0d2e00 0x206e0b2f00))))) (N 223674 (N 212368 (N 211348 (N 210507 (L 0xa398e2e00) (nl 210508 0xc358e2e00 0xa358e2e00)) (N 211468 (nl 211408 0xb2d1a2e00 0xaa69a2e00) (nl 211469 0xaa65a2e00 0x20655c2f00))) (N 214168 (N 213268 (nl 213238 0xa35562e00 0xa394e2e00) (nl 213269 0xa354e2e00 0x20646b2f00)) (N 223464 (nl 215069 0xa35562e00 0x20546aaf00) (nl 223467 0xe15ef9e00 0xc35ef9e00)))) (N 223856 (N 223827 (N 223701 (L 0xe8c8f9e00) (nl 223730 0xe8c8f9e00 0xe8c4f9e00)) (N 223854 (nl 223828 0xcac8f9e00 0xaac8f9e00) (nl 223855 0xe1d0f9e00 0xccc4f9e00))) (N 223947 (N 223914 (nl 223884 0xacc4f9e00 0xe198f9e00) (nl 223944 0xe158f9e00 0xe1d0f9e00)) (N 223949 (nl 223948 0xcac2f9e00 0xaac2f9e00) (nl 223977 0x206e0bdf00 0xc398f9e00)))))) (N 227302 (N 225535 (N 224754 (N 224038 (N 224007 (L 0xa398f9e00) (nl 224037 0xc358f9e00 0xc394f9e00)) (N 224727 (nl 224039 0xa394f9e00 0x20686bdf00) (nl 224728 0xd8d191e00 0xb8d191e00))) (N 224814 (N 224756 (nl 224755 0xe8e191e00 0xd8d191e00) (nl 224784 0xb8d191e00 0xe8b191e00)) (N 225508 (nl 225507 0xe87191e00 0xd8d191e00) (nl 225534 0xb8d191e00 0xe8d1c1e00)))) (N 226432 (N 225594 (N 225536 (L 0xd8d191e00) (nl 225564 0xb8d191e00 0xe899c1e00)) (N 226378 (nl 226377 0xe859c1e00 0xd8d191e00) (nl 226431 0xb8d191e00 0xe8d1c1e00))) (N 227274 (N 226461 (nl 226433 0xd8d191e00 0xb8d191e00) (nl 226491 0xe899c1e00 0xe859c1e00)) (N 227276 (nl 227275 0xe8d1c1e00 0xd8d189e00) (nl 227301 0xb8d189e00 0xe8d1c1e00))))) (N 230278 (N 228230 (N 227360 (N 227303 (L 0xd8d189e00) (nl 227330 0xb8d189e00 0xe8d1c1e00)) (N 228174 (nl 227390 0xe899c1e00 0xe859c1e00) (nl 228201 0xe8d151e00 0xe8d151e00))) (N 230244 (N 229101 (nl 229074 0xe8d151e00 0xe8d0d1e00) (nl 229130 0xe8d0d1e00 0xe8d0d1e00)) (N 230248 (nl 230247 0xe8e1a1e00 0xd2d1a1e00) (nl 230249 0xb2d1a1e00 0x20ce191f00)))) (N 231088 (N 231054 (N 230307 (L 0xaaa9a1e00) (nl 230308 0xca69a1e00 0xaa69a1e00)) (N 231058 (nl 231057 0xe8e1a1e00 0xd2d1a1e00) (nl 231059 0xb2d1a1e00 0x20ce191f00))) (N 231927 (N 231118 (nl 231117 0xaaa9a1e00 0xca69a1e00) (nl 231924 0xaa69a1e00 0xe8e1a1e00)) (N 231929 (nl 231928 0xd2d1a1e00 0xb2d1a1e00) (nl 231954 0x20ce189f00 0xe8e1a1e00))))))))) (N 419244 (N 311369 (N 238469 (N 235648 (N 233755 (N 232828 (N 231986 (N 231956 (L 0xd4d1a1e00) (nl 231984 0xb4d1a1e00 0xe8a9a1e00)) (N 232015 (nl 232014 0xaca9a1e00 0xe869a1e00) (nl 232016 0xcc69a1e00 0xac69a1e00))) (N 232914 (N 232854 (L 0xb2d131e00) (nl 232856 0xe8e131e00 0xb4d131e00)) (N 233728 (nl 233727 0xe86931e00 0xd2d0b1e00) (nl 233754 0xb2d0b1e00 0xe8e0b1e00)))) (N 234838 (N 233814 (N 233756 (L 0xd4d0b1e00) (nl 233784 0xb4d0b1e00 0xe8a8b1e00)) (N 234747 (nl 234654 0xe868b1e00 0xe8d1c1e00) (nl 234748 0xd2d1a1e00 0xb2d1a1e00))) (N 235644 (N 234868 (nl 234839 0xaaa5a1e00 0x20695c1f00) (nl 234869 0xaa65a1e00 0x20655c1f00)) (N 235646 (nl 235645 0xe8d1c1e00 0xd4d1a1e00) (nl 235647 0xb4d1a1e00 0xd2d1a1e00))))) (N 237448 (N 236544 (N 235679 (N 235649 (L 0xb2d1a1e00) (nl 235678 0x206d1c1f00 0xaaa9a1e00)) (N 235708 (nl 235707 0x20699c1f00 0xca69a1e00) (nl 235709 0xaa69a1e00 0x20659c1f00))) (N 236607 (N 236549 (nl 236548 0xe8d151e00 0xaad151e00) (nl 236578 0x206e131f00 0xa39961e00)) (N 237444 (nl 236608 0xc35961e00 0xa35961e00) (nl 237447 0xe8d0d1e00 0xcad0d1e00)))) (N 238348 (N 237478 (N 237449 (L 0xaad0d1e00) (nl 237477 0x206e0b1f00 0xc398e1e00)) (N 238344 (nl 237507 0xa398e1e00 0xc358e1e00) (nl 238347 0xe8d1c1e00 0xd2d1a1e00))) (N 238408 (N 238378 (nl 238349 0xb2d1a1e00 0x206d1c1f00) (nl 238407 0xaaa9a1e00 0xca69a1e00)) (N 238439 (nl 238438 0xaa69a1e00 0xaaa5a1e00) (nl 238468 0x20695c1f00 0xaa65a1e00)))))) (N 264507 (N 262644 (N 241138 (N 239369 (N 239338 (L 0x20655c1f00) (nl 239368 0xa39561e00 0xa35561e00)) (N 240238 (nl 240237 0x2064731f00 0xc394e1e00) (nl 240239 0xa394e1e00 0x20686b1f00))) (N 261748 (N 241169 (nl 241168 0xa39561e00 0xa35561e00) (nl 261654 0x2054729f00 0xe8e1c3000)) (N 261868 (nl 261838 0xb8d1c3000 0xaab1c3000) (nl 261869 0xaa71c3000 0x20c71c3200)))) (N 262709 (N 262649 (N 262646 (L 0xe8e1c3000) (nl 262648 0xb8d1c3000 0xb8d1c3000)) (N 262707 (nl 262678 0x20ce1c3200 0xaab1c3000) (nl 262708 0xca71c3000 0xaa71c3000))) (N 264447 (N 263608 (nl 263548 0x20c71c3200 0xaae163000) (nl 264444 0xa35963000 0xe8e0e3000)) (N 264449 (nl 264448 0xcae0e3000 0xaae0e3000) (nl 264478 0x20ce0e3200 0xa398e3000))))) (N 286108 (N 285269 (N 285054 (N 264508 (L 0xc358e3000) (nl 284244 0xa358e3000 0xf0e1a3000)) (N 285238 (nl 285148 0xf0e1a3000 0xb8e1a3000) (nl 285268 0xaaa5a3000 0xaa65a3000))) (N 286048 (N 286044 (nl 285924 0x20c65a3800 0xf0e1a3000) (nl 286046 0xf0e1a3000 0xb8e1a3000)) (N 286078 (nl 286049 0xb8e1a3000 0x20ce1a3800) (nl 286107 0xaaa9a3000 0xca69a3000)))) (N 287849 (N 287008 (N 286109 (L 0xaa69a3000) (nl 286948 0x20c69a3800 0xb8e133000)) (N 287847 (nl 287844 0xaa711b000 0xf0e0b3000) (nl 287848 0xd8e0b3000 0xb8e0b3000))) (N 311154 (N 287907 (nl 287878 0x206e0b3800 0xaab09b000) (nl 287908 0xca709b000 0xaa709b000)) (N 311338 (nl 311248 0xf0e1a3000 0xb8e1a3000) (nl 311368 0xaaa5a3000 0xaa65a3000))))))) (N 341727 (N 338307 (N 313858 (N 312958 (N 312921 (N 312051 (L 0x20c65a3800) (nl 312058 0xf0e1a3000 0xb8e1a3000)) (N 312954 (nl 312928 0xf0e1a3000 0xb8e1a3000) (nl 312956 0xf0e1a3000 0xb8e1a3000))) (N 313014 (N 312959 (L 0xb8e1a3000) (nl 312988 0x20ce1a3800 0xaaa9a3000)) (N 313018 (nl 313017 0xf071a3000 0xca69a3000) (nl 313019 0xaa69a3000 0x20c69a3800)))) (N 314817 (N 314757 (N 313918 (L 0xb8e133000) (nl 314754 0xaa711b000 0xf0e0b3000)) (N 314759 (nl 314758 0xd8e0b3000 0xb8e0b3000) (nl 314788 0x206e0b3800 0xaab09b000))) (N 338246 (N 338124 (nl 314818 0xca709b000 0xaa709b000) (nl 338244 0xf0e1a3000 0xf0e1a3000)) (N 338249 (nl 338248 0xb8e1a3000 0xb8e1a3000) (nl 338278 0x20ce1a3800 0xaaa9a3000))))) (N 339924 (N 339058 (N 339021 (N 338308 (L 0xca69a3000) (nl 338309 0xaa69a3000 0x20c69a3800)) (N 339054 (nl 339028 0xf0e1a3000 0xb8e1a3000) (nl 339056 0xf0e1a3000 0xb8e1a3000))) (N 339117 (N 339088 (nl 339059 0xb8e1a3000 0x20ce1a3800) (nl 339114 0xaaa9a3000 0xf071a3000)) (N 339119 (nl 339118 0xca69a3000 0xaa69a3000) (nl 339920 0x20c69a3800 0xf0e1a3000)))) (N 340014 (N 339929 (N 339926 (L 0xf0e1a3000) (nl 339928 0xb8e1a3000 0xb8e1a3000)) (N 339956 (nl 339954 0x20ce1a3800 0xf0e1a3000) (nl 339986 0xb8e1a3000 0xaca9a3000))) (N 340856 (N 340016 (nl 340015 0xf071a3000 0xcc69a3000) (nl 340828 0xac69a3000 0xb8e133000)) (N 340916 (nl 340914 0xb8e133000 0xf07133000) (nl 341724 0xac711b000 0xf0e0b3000)))))) (N 393054 (N 366928 (N 341786 (N 341754 (N 341728 (L 0xd8e0b3000) (nl 341729 0xb8e0b3000 0x206e0b3800)) (N 341756 (nl 341755 0xf0e0b3000 0xd8e0b3000) (nl 341784 0xb8e0b3000 0xf0b0b3000))) (N 365248 (N 341815 (nl 341814 0xacb09b000 0xf070b3000) (nl 341816 0xcc709b000 0xac709b000)) (N 366058 (nl 365308 0xb8e1a2200 0xaa69a2800) (nl 366118 0xb8e1a2200 0xaa69a2800)))) (N 368814 (N 367016 (N 366956 (L 0xb8e1a2200) (nl 367014 0xb8e1a2200 0xf071a2200)) (N 368754 (nl 368728 0xac69a2800 0xb8e0b2200) (nl 368756 0xf0e0b2200 0xb8e0b2200))) (N 392249 (N 392247 (nl 392244 0xf070b2200 0xf0e1a1200) (nl 392248 0xd8e1a1200 0xb8e1a1200)) (N 392307 (nl 392278 0x20ce1a1a00 0xaaa9a1800) (nl 392308 0xca69a1800 0xaa69a1800))))) (N 393986 (N 393924 (N 393059 (N 393057 (L 0xf0e1a1200) (nl 393058 0xd8e1a1200 0xb8e1a1200)) (N 393117 (nl 393088 0x20ce1a1a00 0xaaa9a1800) (nl 393118 0xca69a1800 0xaa69a1800))) (N 393954 (N 393928 (nl 393927 0xf0e1a1200 0xd8e1a1200) (nl 393929 0xb8e1a1200 0x20ce1a1a00)) (N 393956 (nl 393955 0xf0e1a1200 0xd8e1a1200) (nl 393984 0xb8e1a1200 0xf0b1a1200)))) (N 394914 (N 394016 (N 394014 (L 0xaca9a1800) (nl 394015 0xf071a1200 0xcc69a1800)) (N 394854 (nl 394828 0xac69a1800 0xb8e131200) (nl 394856 0xf0e131200 0xb8e131200))) (N 395755 (N 395728 (nl 395727 0xf07131200 0xd8e0b1200) (nl 395754 0xb8e0b1200 0xf0e0b1200)) (N 395784 (nl 395756 0xd8e0b1200 0xb8e0b1200) (nl 395814 0xf0b0b1200 0xf070b1200)))))))) (N 533544 (N 477838 (N 451614 (N 427468 (N 427344 (N 423748 (N 420054 (L 0xf0e1a3000) (nl 420924 0xf0e1a3000 0xf0e1a3000)) (N 424646 (nl 424644 0xb8d1c3000 0xe8e1c3000) (nl 426444 0xb8d1c3000 0xe8e0e3000))) (N 427378 (N 427348 (L 0xe8e1c3000) (nl 427349 0xb8d1c3000 0x20ce1c3400)) (N 427408 (nl 427407 0xaab1c3000 0xca71c3000) (nl 427438 0xaa71c3000 0xaab1c3000)))) (N 429269 (N 428369 (N 427469 (L 0xaa71c3000) (nl 428368 0x20c65c3400 0xa35563000)) (N 429239 (nl 429238 0x2065553400 0xa394e3000) (nl 429268 0x20694d3400 0xa354e3000))) (N 450838 (N 447921 (nl 447051 0x20654d3400 0xf0e1a3000) (nl 450658 0xf0e1a3000 0xb8d1c3000)) (N 451554 (nl 450868 0xaab1c3000 0xaa71c3000) (nl 451556 0xe8e1c3000 0xb8d1c3000))))) (N 453538 (N 451738 (N 451649 (N 451644 (L 0xe871c3000) (nl 451648 0xe8e1c3000 0xb8d1c3000)) (N 451707 (nl 451678 0x20ce1c3400 0xaab1c3000) (nl 451708 0xca71c3000 0xaa71c3000))) (N 452668 (N 451769 (nl 451768 0xaab1c3000 0xaa71c3000) (nl 452548 0x20c65c3400 0xaae163000)) (N 453447 (nl 452669 0xa35563000 0x2065553400) (nl 453448 0xcae0e3000 0xaae0e3000)))) (N 477656 (N 453569 (N 453539 (L 0xa394e3000) (nl 453568 0x20694d3400 0xa354e3000)) (N 477628 (nl 474920 0x20654d3400 0xf0e1a3000) (nl 477654 0xb8d1c3000 0xe8e1c3000))) (N 477749 (N 477744 (nl 477714 0xb8d1c3000 0xe871c3000) (nl 477748 0xe8e1c3000 0xb8d1c3000)) (N 477807 (nl 477778 0x20ce1c3400 0xaab1c3000) (nl 477808 0xca71c3000 0xaa71c3000)))))) (N 504869 (N 479608 (N 478676 (N 478644 (N 477868 (L 0xaab1c3000) (nl 477869 0xaa71c3000 0x20c65c3400)) (N 478648 (nl 478646 0xe8e1c3000 0xb8d1c3000) (nl 478649 0xb8d1c3000 0x20ce1c3400))) (N 478708 (N 478706 (nl 478678 0xacb1c3000 0xaab1c3000) (nl 478707 0xac71c3000 0xca71c3000)) (N 479546 (nl 478709 0xaa71c3000 0x20c69c3400) (nl 479548 0xace163000 0xaae163000)))) (N 480449 (N 480445 (N 479609 (L 0xa35963000) (nl 480444 0x2065353400 0xe8e0e3000)) (N 480447 (nl 480446 0xcce0e3000 0xace0e3000) (nl 480448 0xcae0e3000 0xaae0e3000))) (N 480508 (N 480479 (nl 480478 0x20ce0d3400 0xa398e3000) (nl 480507 0x20692d3400 0xc358e3000)) (N 504748 (nl 480509 0xa358e3000 0x20652d3400) (nl 504868 0xb8d1c2200 0xaa71c2200))))) (N 531838 (N 507448 (N 505708 (N 505646 (L 0x20671c2600) (nl 505648 0xb8d1c2200 0xb8d1c2200)) (N 506608 (nl 505709 0xaa71c2200 0x20671c2600) (nl 507444 0xa35962200 0xe8e0e2200))) (N 507508 (N 507478 (nl 507449 0xaae0e2200 0x206e0e2600) (nl 507507 0xa398e2200 0xc358e2200)) (N 531747 (nl 531654 0xa358e2200 0xe8e1c1400) (nl 531748 0xd8d1c1200 0xb8d1c1200)))) (N 532647 (N 531869 (N 531839 (L 0xaab1c1200) (nl 531868 0x206b1c1600 0xaa71c1200)) (N 532645 (nl 532644 0x20671c1600 0xe8e1c1400) (nl 532646 0xd8d1c1200 0xb8d1c1200))) (N 532679 (N 532649 (nl 532648 0xd8d1c1200 0xb8d1c1200) (nl 532678 0x206e1c1600 0xaab1c1200)) (N 532708 (nl 532707 0x206b1c1600 0xca71c1200) (nl 532709 0xaa71c1200 0x20671c1600))))))) (N 591239 (N 564238 (N 558868 (N 534447 (N 533578 (N 533548 (L 0xe8e161200) (nl 533549 0xaae161200 0x206e161600)) (N 533608 (nl 533607 0xa39961200 0xc35961200) (nl 534444 0xa35961200 0xe8e0e1200))) (N 534477 (N 534448 (L 0xcae0e1200) (nl 534449 0xaae0e1200 0x206e0e1600)) (N 534507 (nl 534478 0xc398e1200 0xa398e1200) (nl 558838 0xc358e1200 0xaab1c3000)))) (N 560548 (N 559649 (N 559644 (L 0xaa71c3000) (nl 559648 0xe8e1c3000 0xb8d1c3000)) (N 559707 (nl 559678 0x20cd1c3800 0xaab1c3000) (nl 559708 0xca71c3000 0xaa71c3000))) (N 562438 (N 561448 (nl 561447 0xaae163000 0xcae0e3000) (nl 562348 0xaae0e3000 0xb8d1c3000)) (N 562469 (nl 562468 0xaab1c3000 0xaa71c3000) (nl 563368 0x20c65a3800 0xa35563000))))) (N 589348 (N 586676 (N 565169 (N 564268 (L 0xa394e3000) (nl 565168 0xa354e3000 0xa35563000)) (N 586644 (nl 566069 0x2065563800 0x20654e3800) (nl 586646 0xe8e1c3000 0xb8d1c3000))) (N 588445 (N 587546 (nl 586706 0xacb1c3000 0xac71c3000) (nl 588444 0xace163000 0xe8e0e3000)) (N 589344 (nl 588446 0xcce0e3000 0xace0e3000) (nl 589346 0xe8e1c3000 0xb8d1c3000)))) (N 589468 (N 589407 (N 589349 (L 0xb8d1c3000) (nl 589378 0x20cd1c3800 0xaab1c3000)) (N 589409 (nl 589408 0xca71c3000 0xaa71c3000) (nl 589438 0x20c69a3800 0xaab1c3000))) (N 590369 (N 590308 (nl 589469 0xaa71c3000 0x20c65a3800) (nl 590368 0xa35963000 0xa35563000)) (N 591208 (nl 591207 0x2065563800 0xc358e3000) (nl 591238 0xa358e3000 0xa394e3000)))))) (N 670344 (N 643348 (N 616469 (N 615444 (N 591268 (L 0x20694e3800) (nl 591269 0xa354e3000 0x20654e3800)) (N 616408 (nl 616348 0xe8e0d2400 0xb2d1c2400) (nl 616468 0xaa69c2400 0xaa65c2400))) (N 618269 (N 618238 (nl 617368 0x20655c2c00 0xa35562800) (nl 618268 0xa394e2800 0xa354e2800)) (N 643344 (nl 642444 0x20646b2c00 0xe8e0d1400) (nl 643347 0xe8e1c1400 0xd2d1c1400)))) (N 643468 (N 643407 (N 643349 (L 0xb2d1c1400) (nl 643378 0x20cd1c1a00 0xaaa9c1400)) (N 643438 (nl 643408 0xca69c1400 0xaa69c1400) (nl 643439 0xaaa5c1400 0x20695c1c00))) (N 644369 (N 644338 (nl 643469 0xaa65c1400 0x20655c1c00) (nl 644368 0xa39561800 0xa35561800)) (N 645238 (nl 645237 0x2064731c00 0xc394e1800) (nl 645239 0xa394e1800 0x20686b1c00))))) (N 673168 (N 670468 (N 670378 (N 670348 (L 0xe8e1c3000) (nl 670349 0xb8d1c3000 0x20cd1c3800)) (N 670408 (nl 670407 0xaab1c3000 0xca71c3000) (nl 670438 0xaa71c3000 0xaab1c3000))) (N 672238 (N 671368 (nl 670469 0xaa71c3000 0x20c65a3800) (nl 671369 0xa35563000 0x2065563800)) (N 672268 (nl 672239 0xa394e3000 0x20694e3800) (nl 672269 0xa354e3000 0x20654e3800)))) (N 701069 (N 698368 (N 673169 (L 0xa35563000) (nl 674069 0x2065563800 0x20654e3800)) (N 699268 (nl 699238 0xa35562800 0xa394e2800) (nl 700168 0xa354e2800 0xa35562800))) (N 727168 (N 726238 (nl 726237 0x20546aac00 0xc394e1800) (nl 727138 0xa394e1800 0xa39561800)) (N 754168 (nl 727169 0xa35561800 0x2054729c00) (nl 755069 0xa35562800 0x20546aac00))))))))))
set_option maxRecDepth 200000 in
private def wTree0_1 : WTree := N 979467 (N 922767 (N 858507 (N 843178 (N 841738 (N 840767 (N 839274 (N 838614 (N 838528 (N 838401 (L 0x29c9ffffe) (nl 838430 0x2ac9ffffe 0x2cc5ffffe)) (N 838554 (L 0x2ac9ffffe) (nl 838556 0x29c5ffffe 0x2cc5ffffe))) (N 838678 (N 838644 (L 0x6159ffffe) (nl 838648 0x29c3ffffe 0x2ac3ffffe)) (N 838707 (L 0x2399ffffe) (nl 838738 0x4359ffffe 0x2395ffffe)))) (N 840024 (N 839844 (N 839301 (L 0x29d1dbffe) (nl 839330 0x2ad1dbffe 0x2cd1dbffe)) (N 839871 (L 0x29edbbffe) (nl 839900 0x2aebbbffe 0x2ce7bbffe))) (N 840328 (N 840051 (L 0x38c9bbffe) (nl 840080 0x38c9bbffe 0x38c5bbffe)) (N 840356 (nl 840354 0x32d1bbffe 0x31d1bbffe) (nl 840414 0x34d1bbffe 0x6869bbffe))))) (N 841194 (N 840894 (N 840804 (N 840778 (L 0x23dbf3ffe) (nl 840796 0x23dbf3ffe 0x25d7f3ffe)) (N 840806 (L 0x29d7dbffe) (nl 840864 0x25d7f3ffe 0x617dbbffe))) (N 841108 (N 840947 (L 0x29c9f3ffe) (nl 840976 0x2ac9f3ffe 0x2cc5f3ffe)) (N 841134 (L 0x2ac9f3ffe) (nl 841136 0x29c5f3ffe 0x2cc5f3ffe)))) (N 841408 (N 841349 (N 841344 (L 0x684df3ffe) (nl 841348 0x29c3f3ffe 0x2ac3f3ffe)) (N 841378 (L 0x486539ffff) (nl 841407 0x2399f3ffe 0x4359f3ffe))) (N 841703 (N 841695 (L 0x2359f3ffe) (nl 841701 0x26d7f3ffe 0x2ad7d7ffe)) (N 841708 (nl 841704 0x26d7f3ffe 0x29d7d7ffe) (nl 841709 0x23d7f3ffe 0x18835f9ffff)))))) (N 842660 (N 842159 (N 841978 (N 841791 (N 841761 (L 0x23bdb7ffe) (nl 841767 0x627db7ffe 0x437db7ffe)) (N 841817 (L 0x2ac9f3ffe) (nl 841875 0x2ac9f3ffe 0x2cc5f3ffe))) (N 842091 (N 842031 (L 0x2ac9f3ffe) (nl 842033 0x2ac5f3ffe 0x2cc5f3ffe)) (N 842154 (L 0x684df3ffe) (nl 842158 0x29c5f3ffe 0x2ac5f3ffe)))) (N 842368 (N 842218 (N 842188 (L 0x48647b7fff) (nl 842217 0x2399f3ffe 0x4359f3ffe)) (N 842248 (L 0x2359f3ffe) (nl 842338 0x2ac3f3ffe 0x2395f3ffe))) (N 842606 (N 842369 (L 0x2355f3ffe) (nl 842600 0x20647b7fff 0x2cd7cfffe)) (N 842636 (nl 842609 0x25d7ebffe 0x9835f9ffff) (nl 842638 0x25bdafffe 0x23bdafffe))))) (N 843024 (N 842745 (N 842667 (N 842664 (L 0x647dafffe) (nl 842665 0x617dafffe 0x457dafffe)) (N 842690 (L 0x437dafffe) (nl 842716 0x2cc9ebffe 0x2cc9ebffe))) (N 842901 (N 842874 (L 0x2cc9ebffe) (nl 842876 0x29c9ebffe 0x2cc9ebffe)) (N 842930 (nl 842903 0x2ac9ebffe 0x2cc9ebffe) (nl 842990 0x2cc5ebffe 0x684debffe)))) (N 843114 (N 843054 (N 843028 (L 0x29c9ebffe) (nl 843029 0x2ac9ebffe 0x4834baffff)) (N 843056 (L 0x29c5ebffe) (nl 843086 0x2cc5ebffe 0x2599ebffe))) (N 843144 (N 843115 (L 0x6159ebffe) (nl 843116 0x4559ebffe 0x2559ebffe)) (N 843148 (nl 843146 0x29c3ebffe 0x2cc3ebffe) (nl 843149 0x2ac3ebffe 0x70647affff))))))) (N 851244 (N 844948 (N 844168 (N 843564 (N 843209 (N 843207 (L 0x2399ebffe) (nl 843208 0x4359ebffe 0x2359ebffe)) (N 843238 (L 0x2034baffff) (nl 843269 0x2395ebffe 0x20647affff))) (N 844014 (N 843928 (L 0x615f7bffe) (nl 843956 0x2ac97bffe 0x2cc57bffe)) (N 844048 (L 0x61597bffe) (nl 844108 0x2ac37bffe 0x23597bffe)))) (N 844854 (N 844730 (N 844674 (L 0x23557bffe) (nl 844701 0x68c8fbffe 0x68c8fbffe)) (N 844827 (L 0x68c4fbffe) (nl 844828 0x4ac8fbffe 0x2ac8fbffe))) (N 844884 (N 844855 (L 0x61d0fbffe) (nl 844856 0x4cc4fbffe 0x2cc4fbffe)) (N 844944 (nl 844914 0x6198fbffe 0x6158fbffe) (nl 844947 0x61d0fbffe 0x4ac2fbffe))))) (N 847378 (N 845754 (N 845007 (N 844949 (L 0x2ac2fbffe) (nl 844978 0x206c2bffff 0x2398fbffe)) (N 845038 (L 0x4358fbffe) (nl 845728 0x2394fbffe 0x38d193ffe))) (N 846508 (N 845756 (L 0x38d193ffe) (nl 845814 0x38d193ffe 0x687193ffe)) (N 846536 (nl 846534 0x38d193ffe 0x38d193ffe) (nl 846594 0x38d193ffe 0x6859c3ffe)))) (N 848301 (N 847491 (N 847431 (L 0x38d193ffe) (nl 847433 0x38d193ffe 0x38d193ffe)) (N 848274 (L 0x6859c3ffe) (nl 848276 0x38d18bffe 0x38d18bffe))) (N 848390 (N 848303 (L 0x38d18bffe) (nl 848330 0x38d18bffe 0x38d18bffe)) (N 850101 (nl 850074 0x6859c3ffe 0x68d0d3ffe) (nl 850130 0x68d0d3ffe 0x68d0d3ffe)))))) (N 854728 (N 852924 (N 852054 (N 851278 (N 851248 (L 0x38d193ffe) (nl 851249 0x32d1a3ffe 0x2065393fff)) (N 851307 (L 0x2aa9a3ffe) (nl 851308 0x4a69a3ffe 0x2a69a3ffe))) (N 852088 (N 852058 (L 0x38d193ffe) (nl 852059 0x32d1a3ffe 0x2065593fff)) (N 852117 (L 0x2aa9a3ffe) (nl 852118 0x4a69a3ffe 0x2a69a3ffe)))) (N 853014 (N 852954 (N 852928 (L 0x38d18bffe) (nl 852929 0x32d1a3ffe 0x206598bfff)) (N 852956 (L 0x38d18bffe) (nl 852986 0x34d1a3ffe 0x2ca9a3ffe))) (N 853828 (N 853015 (L 0x6869a3ffe) (nl 853016 0x4c69a3ffe 0x2c69a3ffe)) (N 853914 (nl 853856 0x32d133ffe 0x34d133ffe) (nl 854727 0x686933ffe 0x52d0b3ffe))))) (N 856648 (N 855654 (N 854756 (N 854754 (L 0x32d0b3ffe) (nl 854755 0x68e0b3ffe 0x54d0b3ffe)) (N 854784 (L 0x34d0b3ffe) (nl 854814 0x68a8b3ffe 0x6868b3ffe))) (N 855868 (N 855748 (L 0x31d1a3ffe) (nl 855838 0x32d1a3ffe 0x2aa5a3ffe)) (N 856644 (nl 855869 0x2a65a3ffe 0x2065593fff) (nl 856646 0x31d1a3ffe 0x34d1a3ffe)))) (N 857548 (N 856707 (N 856649 (L 0x32d1a3ffe) (nl 856678 0x206538bfff 0x2aa9a3ffe)) (N 856708 (L 0x4a69a3ffe) (nl 856709 0x2a69a3ffe 0x206598bfff))) (N 858447 (N 857608 (L 0x2ad153ffe) (nl 858444 0x235963ffe 0x68d0d3ffe)) (N 858449 (nl 858448 0x4ad0d3ffe 0x2ad0d3ffe) (nl 858478 0x206c2b3fff 0x2398e3ffe)))))))) (N 895883 (N 878278 (N 867356 (N 860369 (N 859407 (N 859348 (N 858508 (L 0x4358e3ffe) (nl 859344 0x2358e3ffe 0x31d1a3ffe)) (N 859349 (L 0x32d1a3ffe) (nl 859378 0x2065387fff 0x2aa9a3ffe))) (N 859468 (N 859408 (L 0x4a69a3ffe) (nl 859438 0x2a69a3ffe 0x2aa5a3ffe)) (N 859469 (L 0x2a65a3ffe) (nl 860368 0x2065587fff 0x235563ffe)))) (N 862169 (N 861268 (N 861238 (L 0x2064733fff) (nl 861239 0x2394e3ffe 0x20686b3fff)) (N 861269 (L 0x2354e3ffe) (nl 862168 0x20646b3fff 0x235563ffe))) (N 866871 (N 863069 (L 0x205472bfff) (nl 866844 0x20546abfff 0x29f9bbb7e)) (N 867328 (nl 866900 0x2af9bbb7e 0x2cf5bbb7e) (nl 867354 0x32d1bbb7e 0x31d1bbb7e))))) (N 869091 (N 868136 (N 867796 (N 867414 (L 0x34d1bbb7e) (nl 867767 0x6869bbb7e 0x2adbf3b7e)) (N 868108 (L 0x2cd7f3b7e) (nl 868134 0x2ad1f3b7e 0x29d1f3b7e))) (N 868978 (N 868194 (L 0x2cd1f3b7e) (nl 868695 0x6859f3b7e 0x2cd7f3b7e)) (N 869031 (L 0x2ad1f3b7e) (nl 869033 0x2ad1f3b7e 0x2cd1f3b7e)))) (N 869990 (N 869901 (N 869874 (L 0x6859f3b7e) (nl 869876 0x29d1ebb7e 0x2cd1ebb7e)) (N 869903 (L 0x2ad1ebb7e) (nl 869930 0x2cd1ebb7e 0x2cd1ebb7e))) (N 871730 (N 871674 (L 0x6859ebb7e) (nl 871701 0x68c8fbb7e 0x68c8fbb7e)) (N 878248 (nl 878244 0x68c4fbb7e 0x38d193b7e) (nl 878249 0x32d1a3b7e 0x20653a3b7f)))))) (N 881756 (N 879954 (N 879088 (N 879054 (N 878307 (L 0x2aa9a3b7e) (nl 878308 0x4a69a3b7e 0x2a69a3b7e)) (N 879058 (L 0x38d193b7e) (nl 879059 0x32d1a3b7e 0x20655a3b7f))) (N 879924 (N 879117 (L 0x2aa9a3b7e) (nl 879118 0x4a69a3b7e 0x2a69a3b7e)) (N 879928 (L 0x38d18bb7e) (nl 879929 0x32d1a3b7e 0x20659a3b7f)))) (N 880828 (N 880014 (N 879956 (L 0x38d18bb7e) (nl 879986 0x34d1a3b7e 0x2ca9a3b7e)) (N 880015 (L 0x6869a3b7e) (nl 880016 0x4c69a3b7e 0x2c69a3b7e))) (N 881727 (N 880856 (L 0x32d133b7e) (nl 880914 0x34d133b7e 0x686933b7e)) (N 881754 (nl 881728 0x52d0b3b7e 0x32d0b3b7e) (nl 881755 0x68e0b3b7e 0x54d0b3b7e))))) (N 895044 (N 894791 (N 894756 (N 881784 (L 0x34d0b3b7e) (nl 881814 0x68a8b3b7e 0x6868b3b7e)) (N 894762 (L 0x3bdbf33fe) (nl 894778 0x23f9f377e 0x23f9f377e))) (N 894864 (N 894804 (L 0x25f5f377e) (nl 894806 0x29e7f377e 0x25f5f377e)) (N 894984 (nl 894958 0x617df377e 0x38c9f377e) (nl 894986 0x38c5f377e 0x38c5f377e)))) (N 895408 (N 895349 (N 895344 (L 0x6869f377e) (nl 895348 0x31d1f377e 0x32d1f377e)) (N 895378 (L 0x20653db77f) (nl 895407 0x2aa9f377e 0x4a69f377e))) (N 895703 (N 895690 (L 0x2a69f377e) (nl 895701 0x26f5f377e 0x2ae7f377e)) (N 895828 (nl 895761 0x26f5f377e 0x627df377e) (nl 895881 0x38c9f377e 0x38c5f377e))))))) (N 902428 (N 897928 (N 896751 (N 896217 (N 896158 (N 895941 (L 0x38c5f377e) (nl 896154 0x6869f377e 0x31d1f377e)) (N 896159 (L 0x32d1f377e) (nl 896188 0x20655d777f 0x2aa9f377e))) (N 896660 (N 896218 (L 0x4a69f377e) (nl 896600 0x2a69f377e 0x2ce7eb77e)) (N 896724 (L 0x647deb77e) (nl 896726 0x38c9eb77e 0x38c9eb77e)))) (N 897029 (N 896840 (N 896753 (L 0x38c9eb77e) (nl 896780 0x38c9eb77e 0x38c5eb77e)) (N 897024 (L 0x6869eb77e) (nl 897028 0x31d1eb77e 0x32d1eb77e))) (N 897086 (N 897054 (L 0x20659cf77f) (nl 897056 0x31d1eb77e 0x34d1eb77e)) (N 897115 (nl 897114 0x2ca9eb77e 0x6869eb77e) (nl 897116 0x4c69eb77e 0x2c69eb77e))))) (N 900744 (N 898827 (N 898524 (N 897956 (L 0x23e17b77e) (nl 898014 0x25e17b77e 0x704d7b77e)) (N 898551 (L 0x61e0fb77e) (nl 898580 0x62e0fb77e 0x64e0fb77e))) (N 898855 (N 898828 (L 0x43e0fb77e) (nl 898854 0x23e0fb77e 0x61e0fb77e)) (N 898884 (nl 898856 0x45e0fb77e 0x25e0fb77e) (nl 898914 0x708cfb77e 0x704cfb77e)))) (N 901554 (N 900778 (N 900748 (L 0x31d1c377e) (nl 900749 0x32d1c377e 0x206719377f)) (N 900807 (L 0x2aa9c377e) (nl 900808 0x4a69c377e 0x2a69c377e))) (N 901588 (N 901558 (L 0x31d1c377e) (nl 901559 0x32d1c377e 0x206719377f)) (N 901618 (nl 901617 0x2aa9c377e 0x4a69c377e) (nl 902424 0x2a69c377e 0x31d1c377e)))))) (N 910648 (N 904228 (N 902515 (N 902456 (N 902429 (L 0x32d1c377e) (nl 902454 0x206718b77f 0x31d1c377e)) (N 902486 (L 0x34d1c377e) (nl 902514 0x2ca9c377e 0x6869c377e))) (N 903356 (N 902516 (L 0x4c69c377e) (nl 903328 0x2c69c377e 0x2ae15377e)) (N 903414 (L 0x2ce15377e) (nl 904227 0x70595377e 0x4ae0d377e)))) (N 909654 (N 904256 (N 904254 (L 0x2ae0d377e) (nl 904255 0x68e0d377e 0x4ce0d377e)) (N 904284 (L 0x2ce0d377e) (nl 904314 0x7098d377e 0x7058d377e))) (N 909868 (N 909748 (L 0x31d1c377e) (nl 909838 0x32d1c377e 0x2aa5c377e)) (N 910644 (nl 909869 0x2a65c377e 0x20665a377f) (nl 910646 0x31d1c377e 0x34d1c377e))))) (N 912507 (N 911548 (N 910707 (N 910649 (L 0x32d1c377e) (nl 910678 0x20663a377f 0x2aa9c377e)) (N 910708 (L 0x4a69c377e) (nl 910709 0x2a69c377e 0x20669a377f))) (N 912447 (N 911608 (L 0x2ae15377e) (nl 912444 0x23595377e 0x68e0d377e)) (N 912449 (nl 912448 0x4ae0d377e 0x2ae0d377e) (nl 912478 0x206d0d377f 0x2398d377e)))) (N 922697 (N 922686 (N 912508 (L 0x4358d377e) (nl 922344 0x2358d377e 0x29c3f3e7e)) (N 922688 (L 0x2bbd7f33fe) (nl 922689 0x37d7b7e7e 0x26d7f3e7e))) (N 922708 (N 922699 (L 0x23d7f3e7e) (nl 922704 0x26d7f3e7e 0x29d7d7e7e)) (N 922738 (nl 922709 0x23d7f3e7e 0x48677b73ff) (nl 922757 0x23bdb7e7e 0x627db7e7e))))))))) (N 951144 (N 931136 (N 924808 (N 923694 (N 923154 (N 923034 (N 922877 (N 922768 (L 0x437db7e7e) (nl 922798 0x237db7e7e 0x2ac9f3e7e)) (N 922879 (L 0x2ac5f3e7e) (nl 922937 0x2cc5f3e7e 0x684df3e7e))) (N 923068 (N 923038 (L 0x29c5f3e7e) (nl 923039 0x2ac5f3e7e 0x20647b7e7f)) (N 923097 (L 0x2a8df3e7e) (nl 923098 0x4a4df3e7e 0x2a4df3e7e)))) (N 923604 (N 923368 (N 923248 (L 0x29c5f3e7e) (nl 923338 0x2ac3f3e7e 0x2395f3e7e)) (N 923369 (L 0x2355f3e7e) (nl 923596 0x20647b7e7f 0x25d7ebe7e))) (N 923656 (N 923606 (L 0x29d7cfe7e) (nl 923636 0x25d7ebe7e 0x25bdafe7e)) (N 923665 (nl 923664 0x647dafe7e 0x617dafe7e) (nl 923666 0x457dafe7e 0x257dafe7e))))) (N 923994 (N 923904 (N 923749 (N 923696 (L 0x29c9ebe7e) (nl 923747 0x2cc9ebe7e 0x2ac9ebe7e)) (N 923776 (L 0x2cc9ebe7e) (nl 923836 0x2cc5ebe7e 0x684debe7e))) (N 923934 (N 923908 (L 0x29c9ebe7e) (nl 923909 0x2ac9ebe7e 0x2034bafe7f)) (N 923936 (L 0x29c5ebe7e) (nl 923966 0x2cc5ebe7e 0x2c8debe7e)))) (N 924148 (N 924024 (N 923995 (L 0x684debe7e) (nl 923996 0x4c4debe7e 0x2c4debe7e)) (N 924144 (L 0x29c9ebe7e) (nl 924146 0x29c3ebe7e 0x2cc3ebe7e))) (N 924207 (N 924149 (L 0x2ac3ebe7e) (nl 924178 0x20653afb7f 0x2399ebe7e)) (N 924209 (nl 924208 0x4359ebe7e 0x2359ebe7e) (nl 924564 0x2034bafe7f 0x615f7be7e)))))) (N 926849 (N 925735 (N 925494 (N 925048 (N 924836 (L 0x2ac97be7e) (nl 924894 0x2cc57be7e 0x684d7be7e)) (N 925108 (L 0x2ac37be7e) (nl 925464 0x23597be7e 0x615efbe7e))) (N 925707 (N 925547 (L 0x68c8fbe7e) (nl 925576 0x68c8fbe7e 0x68c4fbe7e)) (N 925708 (L 0x4ac8fbe7e) (nl 925734 0x2ac8fbe7e 0x68c4fbe7e)))) (N 925948 (N 925794 (N 925736 (L 0x4cc4fbe7e) (nl 925764 0x2cc4fbe7e 0x688cfbe7e)) (N 925944 (L 0x684cfbe7e) (nl 925947 0x61d0fbe7e 0x4ac2fbe7e))) (N 926007 (N 925949 (L 0x2ac2fbe7e) (nl 925978 0x206c2fb77f 0x2398fbe7e)) (N 926844 (nl 926008 0x4358fbe7e 0x2358fbe7e) (nl 926848 0x38d193e7e 0x38d193e7e))))) (N 929334 (N 928439 (N 926908 (N 926878 (L 0x2065393e7f) (nl 926907 0x2ab193e7e 0x4a7193e7e)) (N 928434 (L 0x2a7193e7e) (nl 928438 0x38d193e7e 0x38d193e7e))) (N 928498 (N 928468 (L 0x2065593e7f) (nl 928497 0x389993e7e 0x585993e7e)) (N 929308 (nl 929304 0x385993e7e 0x38d18be7e) (nl 929309 0x38d18be7e 0x206598be7f)))) (N 930208 (N 929394 (N 929336 (L 0x38d18be7e) (nl 929366 0x38d18be7e 0x38998be7e)) (N 929395 (L 0x6859c3e7e) (nl 929396 0x58598be7e 0x38598be7e))) (N 931107 (N 930236 (L 0x2ad153e7e) (nl 930294 0x2cd153e7e 0x685953e7e)) (N 931134 (nl 931108 0x4ad0d3e7e 0x2ad0d3e7e) (nl 931135 0x68d0d3e7e 0x4cd0d3e7e))))))) (N 950158 (N 935907 (N 934048 (N 933238 (N 932244 (N 931164 (L 0x2cd0d3e7e) (nl 931194 0x6898d3e7e 0x6858d3e7e)) (N 933054 (L 0x38d193e7e) (nl 933148 0x38d193e7e 0x32d1a3e7e))) (N 933924 (N 933268 (L 0x2aa5a3e7e) (nl 933269 0x2a65a3e7e 0x2065593e7f)) (N 934044 (L 0x38d18be7e) (nl 934046 0x38d18be7e 0x34d1a3e7e)))) (N 934948 (N 934107 (N 934049 (L 0x32d1a3e7e) (nl 934078 0x206538be7f 0x2aa9a3e7e)) (N 934108 (L 0x4a69a3e7e) (nl 934109 0x2a69a3e7e 0x206598be7f))) (N 935847 (N 935008 (L 0x32d133e7e) (nl 935844 0x2a711be7e 0x68e0b3e7e)) (N 935849 (nl 935848 0x52d0b3e7e 0x32d0b3e7e) (nl 935878 0x203d09be7f 0x2ab09be7e))))) (N 940468 (N 940344 (N 937644 (N 935908 (L 0x4a709be7e) (nl 936748 0x2a709be7e 0x32d1a3e7e)) (N 937646 (L 0x31d1a3e7e) (nl 939444 0x34d1a3e7e 0x68d0d3e7e))) (N 940378 (N 940348 (L 0x31d1a3e7e) (nl 940349 0x32d1a3e7e 0x2065387e7f)) (N 940408 (nl 940407 0x2aa9a3e7e 0x4a69a3e7e) (nl 940438 0x2a69a3e7e 0x2aa5a3e7e)))) (N 942268 (N 941369 (N 940469 (L 0x2a65a3e7e) (nl 941368 0x2065587e7f 0x235563e7e)) (N 942238 (L 0x2064733e7f) (nl 942239 0x2394e3e7e 0x20686b3e7f))) (N 949701 (N 942269 (L 0x2354e3e7e) (nl 949686 0x20646b3e7f 0x53bf59f77e)) (N 950031 (nl 949708 0x2ad7d7e7e 0x23d7f3e7e) (nl 950151 0x2ac5f3e7e 0x2ac5f3e7e)))))) (N 950717 (N 950618 (N 950601 (N 950588 (N 950338 (L 0x2ac5f3e7e) (nl 950368 0x2395f3e7e 0x2355f3e7e)) (N 950595 (L 0x37d7afe7e) (nl 950600 0x26d7ebe7e 0x2cd7cfe7e))) (N 950606 (N 950603 (L 0x2ad7cfe7e) (nl 950604 0x26d7ebe7e 0x29d7cfe7e)) (N 950608 (L 0x25d7ebe7e) (nl 950609 0x23d7ebe7e 0x70577af3ff)))) (N 950663 (N 950655 (N 950633 (L 0x2fafafe7e) (nl 950638 0x26bdafe7e 0x23bdafe7e)) (N 950661 (L 0x647dafe7e) (nl 950662 0x627dafe7e 0x467dafe7e))) (N 950668 (N 950664 (L 0x267dafe7e) (nl 950667 0x617dafe7e 0x437dafe7e)) (N 950691 (nl 950669 0x237dafe7e 0x2066faf6ff) (nl 950693 0x2ac9ebe7e 0x2cc9ebe7e))))) (N 950992 (N 950879 (N 950835 (N 950719 (L 0x2ac9ebe7e) (nl 950775 0x2cc9ebe7e 0x2cc5ebe7e)) (N 950874 (L 0x684debe7e) (nl 950878 0x29c9ebe7e 0x2ac9ebe7e))) (N 950931 (N 950901 (L 0x2034dafe7f) (nl 950930 0x2ac9ebe7e 0x2cc5ebe7e)) (N 950963 (nl 950933 0x2ac5ebe7e 0x2cc5ebe7e) (nl 950991 0x2c8debe7e 0x684debe7e)))) (N 951058 (N 951028 (N 950993 (L 0x4c4debe7e) (nl 951021 0x2c4debe7e 0x2ac9ebe7e)) (N 951054 (L 0x2ac9ebe7e) (nl 951056 0x29c5ebe7e 0x2cc5ebe7e))) (N 951114 (N 951059 (L 0x2ac5ebe7e) (nl 951088 0x20655afaff 0x2399ebe7e)) (N 951118 (nl 951117 0x6159ebe7e 0x4359ebe7e) (nl 951119 0x2359ebe7e 0x2034dafe7f)))))))) (N 962788 (N 954538 (N 952678 (N 951833 (N 951238 (N 951178 (N 951148 (L 0x29c3ebe7e) (nl 951149 0x2ac3ebe7e 0x20653afaff)) (N 951207 (L 0x2399ebe7e) (nl 951208 0x4359ebe7e 0x2359ebe7e))) (N 951561 (N 951268 (L 0x2395ebe7e) (nl 951269 0x2355ebe7e 0x20647afe7f)) (N 951568 (L 0x625f7be7e) (nl 951778 0x235f7be7e 0x2ac97be7e)))) (N 952169 (N 952018 (N 951891 (L 0x2cc57be7e) (nl 951958 0x684d7be7e 0x2ac57be7e)) (N 952048 (L 0x23597be7e) (nl 952168 0x2ac37be7e 0x23557be7e))) (N 952491 (N 952461 (L 0x206477b6ff) (nl 952467 0x625efbe7e 0x435efbe7e)) (N 952575 (nl 952517 0x68c8fbe7e 0x68c8fbe7e) (nl 952677 0x68c4fbe7e 0x4ac8fbe7e))))) (N 952947 (N 952854 (N 952733 (N 952731 (L 0x2ac8fbe7e) (nl 952732 0x68c4fbe7e 0x4cc4fbe7e)) (N 952761 (L 0x2cc4fbe7e) (nl 952791 0x688cfbe7e 0x684cfbe7e))) (N 952859 (N 952857 (L 0x61d0fbe7e) (nl 952858 0x4ac4fbe7e 0x2ac4fbe7e)) (N 952917 (nl 952888 0x206c4fb6ff 0x2398fbe7e) (nl 952918 0x4358fbe7e 0x2358fbe7e)))) (N 953754 (N 953039 (N 952948 (L 0x4ac2fbe7e) (nl 953038 0x2ac2fbe7e 0x2394fbe7e)) (N 953068 (L 0x20686fb6ff) (nl 953069 0x2354fbe7e 0x20646fb6ff))) (N 953788 (N 953758 (L 0x38d193e7e) (nl 953759 0x38d193e7e 0x2065593e7f)) (N 953818 (nl 953817 0x2ab193e7e 0x4a7193e7e) (nl 954534 0x2a7193e7e 0x38d193e7e)))))) (N 958161 (N 956333 (N 956274 (N 954597 (N 954539 (L 0x38d193e7e) (nl 954568 0x2065593e7f 0x389993e7e)) (N 954598 (L 0x585993e7e) (nl 955431 0x385993e7e 0x38d193e7e))) (N 956301 (N 956278 (L 0x38d18be7e) (nl 956279 0x38d18be7e 0x206598be7f)) (N 956330 (L 0x38d18be7e) (nl 956331 0x38d18be7e 0x38d18be7e)))) (N 957233 (N 956392 (N 956363 (L 0x38d18be7e) (nl 956391 0x38998be7e 0x6859c3e7e)) (N 956393 (L 0x58598be7e) (nl 957178 0x38598be7e 0x2ad153e7e))) (N 958078 (N 957291 (L 0x2cd153e7e) (nl 958077 0x685953e7e 0x4ad0d3e7e)) (N 958132 (nl 958131 0x2ad0d3e7e 0x68d0d3e7e) (nl 958133 0x4cd0d3e7e 0x2cd0d3e7e))))) (N 960958 (N 959369 (N 959248 (N 958191 (L 0x6898d3e7e) (nl 959154 0x6858d3e7e 0x38d193e7e)) (N 959338 (L 0x32d1a3e7e) (nl 959368 0x2aa5a3e7e 0x2a65a3e7e))) (N 960921 (N 960051 (L 0x2065593e7f) (nl 960058 0x38d193e7e 0x32d1a3e7e)) (N 960954 (nl 960928 0x38d18be7e 0x32d1a3e7e) (nl 960956 0x38d18be7e 0x34d1a3e7e)))) (N 961019 (N 961014 (N 960959 (L 0x32d1a3e7e) (nl 960988 0x205558be7f 0x2aa9a3e7e)) (N 961017 (L 0x6869a3e7e) (nl 961018 0x4a69a3e7e 0x2a69a3e7e))) (N 962754 (N 961858 (L 0x206598be7f) (nl 961918 0x32d133e7e 0x2a711be7e)) (N 962758 (nl 962757 0x68e0b3e7e 0x52d0b3e7e) (nl 962759 0x32d0b3e7e 0x203d09be7f))))))) (N 977745 (N 966568 (N 964678 (N 964554 (N 963658 (N 962817 (L 0x2ab09be7e) (nl 962818 0x4a709be7e 0x2a709be7e)) (N 963838 (L 0x32d1a3e7e) (nl 963868 0x2aa5a3e7e 0x2a65a3e7e))) (N 964644 (N 964556 (L 0x31d1a3e7e) (nl 964614 0x34d1a3e7e 0x6869a3e7e)) (N 964648 (L 0x31d1a3e7e) (nl 964649 0x32d1a3e7e 0x206538be7f)))) (N 965548 (N 964738 (N 964707 (L 0x2aa9a3e7e) (nl 964708 0x4a69a3e7e 0x2a69a3e7e)) (N 964768 (L 0x2aa5a3e7e) (nl 964769 0x2a65a3e7e 0x205558be7f))) (N 966447 (N 965668 (L 0x2ad153e7e) (nl 965669 0x235563e7e 0x2064733e7f)) (N 966538 (nl 966448 0x4ad0d3e7e 0x2ad0d3e7e) (nl 966539 0x2394e3e7e 0x20686b3e7f))))) (N 977606 (N 968368 (N 967438 (N 966569 (L 0x2354e3e7e) (nl 967348 0x20646b3e7f 0x32d1a3e7e)) (N 967468 (L 0x2aa5a3e7e) (nl 967469 0x2a65a3e7e 0x2065587e7f))) (N 970168 (N 969238 (L 0x235563e7e) (nl 969268 0x2394e3e7e 0x2354e3e7e)) (N 971069 (nl 970169 0x235563e7e 0x205472be7f) (nl 977600 0x20546abe7f 0x2cd7cfd7e)))) (N 977664 (N 977636 (N 977609 (L 0x25d7ebd7e) (nl 977618 0x9925f9f77f 0x2fafafd7e)) (N 977638 (L 0x25bdafd7e) (nl 977660 0x23bdafd7e 0x647dafd7e))) (N 977667 (N 977665 (L 0x617dafd7e) (nl 977666 0x457dafd7e 0x257dafd7e)) (N 977690 (nl 977669 0x437dafd7e 0x2056faf5ff) (nl 977716 0x2cc9ebd7e 0x2cc9ebd7e)))))) (N 978206 (N 978029 (N 977930 (N 977900 (N 977874 (L 0x2cc9ebd7e) (nl 977876 0x29c9ebd7e 0x2cc9ebd7e)) (N 977901 (L 0x2cc9ebd7e) (nl 977903 0x2ac9ebd7e 0x2cc9ebd7e))) (N 978024 (N 977990 (L 0x2cc5ebd7e) (nl 978020 0x684debd7e 0x2cc9ebd7e)) (N 978026 (L 0x29c9ebd7e) (nl 978028 0x2cc9ebd7e 0x2ac9ebd7e)))) (N 978116 (N 978086 (N 978054 (L 0x20659af9ff) (nl 978056 0x29c5ebd7e 0x2cc5ebd7e)) (N 978114 (L 0x2599ebd7e) (nl 978115 0x6159ebd7e 0x4559ebd7e))) (N 978148 (N 978144 (L 0x2559ebd7e) (nl 978146 0x29c3ebd7e 0x2cc3ebd7e)) (N 978176 (nl 978149 0x2ac3ebd7e 0x20653af9ff) (nl 978178 0x2599ebd7e 0x2399ebd7e))))) (N 978928 (N 978560 (N 978209 (N 978207 (L 0x2559ebd7e) (nl 978208 0x4359ebd7e 0x2359ebd7e)) (N 978238 (L 0x2034bafd7f) (nl 978269 0x2395ebd7e 0x20647afd7f))) (N 978568 (N 978564 (L 0x645f7bd7e) (nl 978566 0x615f7bd7e 0x255f7bd7e)) (N 978803 (nl 978776 0x235f7bd7e 0x2cc97bd7e) (nl 978890 0x2cc97bd7e 0x684d7bd7e)))) (N 979108 (N 979016 (N 978956 (L 0x2ac97bd7e) (nl 979014 0x2cc57bd7e 0x61597bd7e)) (N 979046 (L 0x25597bd7e) (nl 979048 0x2cc37bd7e 0x2ac37bd7e))) (N 979169 (N 979109 (L 0x23597bd7e) (nl 979168 0x2034b7b5ff 0x23557bd7e)) (N 979464 (nl 979460 0x206477b5ff 0x645efbd7e) (nl 979465 0x615efbd7e 0x455efbd7e)))))))))) (N 1071654 (N 1006856 (N 987059 (N 981509 (N 979944 (N 979790 (N 979676 (N 979545 (N 979490 (L 0x435efbd7e) (nl 979516 0x68c8fbd7e 0x68c8fbd7e)) (N 979674 (L 0x68c8fbd7e) (nl 979675 0x68c8fbd7e 0x4cc8fbd7e))) (N 979703 (N 979701 (L 0x2cc8fbd7e) (nl 979702 0x68c8fbd7e 0x4cc8fbd7e)) (N 979730 (L 0x2cc8fbd7e) (nl 979760 0x68c4fbd7e 0x688cfbd7e)))) (N 979855 (N 979828 (N 979824 (L 0x684cfbd7e) (nl 979827 0x61d0fbd7e 0x4ac8fbd7e)) (N 979829 (L 0x2ac8fbd7e) (nl 979854 0x206c8fb5ff 0x61d0fbd7e))) (N 979886 (N 979856 (L 0x4cc4fbd7e) (nl 979884 0x2cc4fbd7e 0x6198fbd7e)) (N 979915 (nl 979914 0x2598fbd7e 0x6158fbd7e) (nl 979916 0x4558fbd7e 0x2558fbd7e))))) (N 980039 (N 979978 (N 979947 (N 979945 (L 0x61d0fbd7e) (nl 979946 0x4cc2fbd7e 0x2cc2fbd7e)) (N 979948 (L 0x4ac2fbd7e) (nl 979949 0x2ac2fbd7e 0x206c2fb5ff))) (N 980008 (N 979979 (L 0x2398fbd7e) (nl 980007 0x2038afb5ff 0x4358fbd7e)) (N 980009 (L 0x2358fbd7e) (nl 980038 0x2034afb5ff 0x2394fbd7e)))) (N 980756 (N 980728 (N 980069 (L 0x20686fb5ff) (nl 980724 0x20646fb5ff 0x38d193d7e)) (N 980729 (L 0x38d193d7e) (nl 980754 0x206598bd7f 0x38d193d7e))) (N 980815 (N 980786 (L 0x38d193d7e) (nl 980814 0x2cb193d7e 0x687193d7e)) (N 981504 (nl 980816 0x4c7193d7e 0x2c7193d7e) (nl 981508 0x38d193d7e 0x38d193d7e)))))) (N 984176 (N 982431 (N 981596 (N 981566 (N 981534 (L 0x2065393d7f) (nl 981536 0x38d193d7e 0x38d193d7e)) (N 981594 (L 0x389993d7e) (nl 981595 0x6859c3d7e 0x585993d7e))) (N 982379 (N 982374 (L 0x385993d7e) (nl 982378 0x38d193d7e 0x38d193d7e)) (N 982401 (L 0x2065593d7f) (nl 982430 0x38d193d7e 0x38d193d7e)))) (N 983274 (N 982491 (N 982433 (L 0x38d193d7e) (nl 982463 0x38d193d7e 0x389993d7e)) (N 982492 (L 0x6859c3d7e) (nl 982493 0x585993d7e 0x385993d7e))) (N 983301 (N 983276 (L 0x38d18bd7e) (nl 983300 0x38d18bd7e 0x38d18bd7e)) (N 983330 (nl 983303 0x38d18bd7e 0x38d18bd7e) (nl 983390 0x38d18bd7e 0x6859c3d7e))))) (N 986244 (N 985101 (N 985074 (N 984203 (L 0x2cd153d7e) (nl 984290 0x2cd153d7e 0x685953d7e)) (N 985075 (L 0x68d0d3d7e) (nl 985076 0x4cd0d3d7e 0x2cd0d3d7e))) (N 985130 (N 985102 (L 0x68d0d3d7e) (nl 985103 0x4cd0d3d7e 0x2cd0d3d7e)) (N 985190 (nl 985160 0x68d0d3d7e 0x6898d3d7e) (nl 986124 0x6858d3d7e 0x38d193d7e)))) (N 986308 (N 986249 (N 986246 (L 0x38d193d7e) (nl 986248 0x34d1a3d7e 0x32d1a3d7e)) (N 986278 (L 0x2065393d7f) (nl 986307 0x2aa9a3d7e 0x4a69a3d7e))) (N 987028 (N 986309 (L 0x2a69a3d7e) (nl 987021 0x2065393d7f 0x38d193d7e)) (N 987056 (nl 987054 0x32d1a3d7e 0x38d193d7e) (nl 987058 0x34d1a3d7e 0x32d1a3d7e))))))) (N 991678 (N 989754 (N 987956 (N 987920 (N 987117 (N 987088 (L 0x2065593d7f) (nl 987114 0x2aa9a3d7e 0x6869a3d7e)) (N 987118 (L 0x4a69a3d7e) (nl 987119 0x2a69a3d7e 0x2065593d7f))) (N 987928 (N 987924 (L 0x38d18bd7e) (nl 987926 0x38d18bd7e 0x34d1a3d7e)) (N 987929 (L 0x32d1a3d7e) (nl 987954 0x206598bd7f 0x38d18bd7e)))) (N 988856 (N 988015 (N 987986 (L 0x34d1a3d7e) (nl 988014 0x2ca9a3d7e 0x6869a3d7e)) (N 988016 (L 0x4c69a3d7e) (nl 988828 0x2c69a3d7e 0x32d133d7e))) (N 989724 (N 988914 (L 0x34d133d7e) (nl 988916 0x686933d7e 0x2c711bd7e)) (N 989728 (nl 989727 0x68e0b3d7e 0x52d0b3d7e) (nl 989729 0x32d0b3d7e 0x203d09bd7f))))) (N 990748 (N 989815 (N 989784 (N 989755 (L 0x68e0b3d7e) (nl 989756 0x54d0b3d7e 0x34d0b3d7e)) (N 989786 (L 0x68a8b3d7e) (nl 989814 0x2cb09bd7e 0x6868b3d7e))) (N 990654 (N 989816 (L 0x4c709bd7e) (nl 990628 0x2c709bd7e 0x32d1a3d7e)) (N 990714 (nl 990656 0x31d1a3d7e 0x34d1a3d7e) (nl 990744 0x6869a3d7e 0x31d1a3d7e)))) (N 990868 (N 990807 (N 990749 (L 0x32d1a3d7e) (nl 990778 0x2065393d7f 0x2aa9a3d7e)) (N 990808 (L 0x4a69a3d7e) (nl 990838 0x2a69a3d7e 0x2aa5a3d7e))) (N 991646 (N 990869 (L 0x2a65a3d7e) (nl 991644 0x2065593d7f 0x31d1a3d7e)) (N 991649 (nl 991648 0x34d1a3d7e 0x32d1a3d7e) (nl 991676 0x206538bd7f 0x2ca9a3d7e)))))) (N 994407 (N 993447 (N 992548 (N 991708 (N 991706 (L 0x2aa9a3d7e) (nl 991707 0x2c69a3d7e 0x4a69a3d7e)) (N 991709 (L 0x2a69a3d7e) (nl 992546 0x206598bd7f 0x2cd153d7e))) (N 993444 (N 992608 (L 0x2ad153d7e) (nl 992609 0x235963d7e 0x2034b33d7f)) (N 993445 (L 0x68d0d3d7e) (nl 993446 0x4cd0d3d7e 0x2cd0d3d7e)))) (N 993508 (N 993478 (N 993448 (L 0x4ad0d3d7e) (nl 993449 0x2ad0d3d7e 0x206c2b3d7f)) (N 993479 (L 0x2398e3d7e) (nl 993507 0x2038ab3d7f 0x4358e3d7e))) (N 994346 (N 993509 (L 0x2358e3d7e) (nl 994344 0x2034ab3d7f 0x31d1a3d7e)) (N 994349 (nl 994348 0x34d1a3d7e 0x32d1a3d7e) (nl 994378 0x2065387d7f 0x2aa9a3d7e))))) (N 996268 (N 995308 (N 994438 (N 994408 (L 0x4a69a3d7e) (nl 994409 0x2a69a3d7e 0x2065987d7f)) (N 994468 (L 0x2aa5a3d7e) (nl 994469 0x2a65a3d7e 0x2065587d7f))) (N 996207 (N 995368 (L 0x235963d7e) (nl 995369 0x235563d7e 0x2064733d7f)) (N 996238 (nl 996208 0x4358e3d7e 0x2358e3d7e) (nl 996239 0x2394e3d7e 0x20686b3d7f)))) (N 1006168 (N 997169 (N 996269 (L 0x2354e3d7e) (nl 997168 0x20646b3d7f 0x235563d7e)) (N 998069 (L 0x205472bd7f) (nl 1006108 0x20546abd7f 0x234b3ef7e))) (N 1006701 (N 1006464 (L 0x7a34d3ef7e) (nl 1006674 0xe15ede77f 0x70c8bef7e)) (N 1006828 (nl 1006730 0x70c8bef7e 0x70c4bef7e) (nl 1006854 0x23e0bef7e 0x61e0bef7e)))))))) (N 1037275 (N 1021348 (N 1013248 (N 1007814 (N 1007007 (N 1006948 (N 1006914 (L 0x25e0bef7e) (nl 1006944 0x704cbef7e 0x61e0bef7e)) (N 1006949 (L 0x23e0bef7e) (nl 1006978 0x206c2bef7f 0x238abef7e))) (N 1007068 (N 1007008 (L 0x434abef7e) (nl 1007038 0x234abef7e 0x7a38cbef7e)) (N 1007728 (L 0x7a34cbef7e) (nl 1007756 0x2ae192f7e 0x2ce192f7e)))) (N 1009491 (N 1008594 (N 1008508 (L 0x705992f7e) (nl 1008536 0x2ac9c2f7e 0x2cc5c2f7e)) (N 1009378 (L 0x684dc2f7e) (nl 1009433 0x2ac9c2f7e 0x2cc5c2f7e))) (N 1010390 (N 1010276 (L 0x684dc2f7e) (nl 1010303 0x2cc9c2f7e 0x2cc9c2f7e)) (N 1012101 (nl 1012074 0x684dc2f7e 0x70d09af7e) (nl 1012130 0x70d09af7e 0x70d09af7e))))) (N 1017868 (N 1015014 (N 1014118 (N 1013308 (L 0x2ae192f7e) (nl 1014058 0x235992f7e 0x2ae192f7e)) (N 1014928 (L 0x235992f7e) (nl 1014956 0x2ae18af7e 0x2ce18af7e))) (N 1016754 (N 1015016 (L 0x70598af7e) (nl 1016728 0x25598af7e 0x2ae09af7e)) (N 1016814 (nl 1016756 0x68e09af7e 0x2ce09af7e) (nl 1017748 0x70589af7e 0x2ac3c2f7e)))) (N 1019608 (N 1018648 (N 1017869 (L 0x2355c2f7e) (nl 1018646 0x2065592f7f 0x2cc3c2f7e)) (N 1018708 (L 0x2ac3c2f7e) (nl 1018709 0x2359c2f7e 0x206598af7f))) (N 1020449 (N 1020444 (L 0x234b32f7e) (nl 1020448 0x61e0b2f7e 0x23e0b2f7e)) (N 1020507 (nl 1020478 0x206c2b2f7f 0x238ab2f7e) (nl 1020508 0x434ab2f7e 0x234ab2f7e)))))) (N 1033978 (N 1033730 (N 1023268 (N 1021469 (N 1021408 (L 0x2ac3c2f7e) (nl 1021468 0x2359c2f7e 0x2355c2f7e)) (N 1022368 (L 0x2065586f7f) (nl 1023238 0x523531af7e 0x523929af7e))) (N 1025069 (N 1023269 (L 0x523529af7e) (nl 1024168 0x20646b2f7f 0x7a34d32f7e)) (N 1033674 (L 0x20546aaf7f) (nl 1033701 0x70c8bdf7e 0x70c8bdf7e)))) (N 1033884 (N 1033854 (N 1033827 (L 0x70c4bdf7e) (nl 1033828 0x43e0bdf7e 0x23e0bdf7e)) (N 1033855 (L 0x61e0bdf7e) (nl 1033856 0x45e0bdf7e 0x25e0bdf7e))) (N 1033947 (N 1033914 (L 0x708cbdf7e) (nl 1033944 0x704cbdf7e 0x61e0bdf7e)) (N 1033949 (nl 1033948 0x43e0bdf7e 0x23e0bdf7e) (nl 1033977 0x206c2bdf7f 0x438abdf7e))))) (N 1035534 (N 1034754 (N 1034038 (N 1034007 (L 0x238abdf7e) (nl 1034037 0x434abdf7e 0x7c38cbdf7e)) (N 1034727 (L 0x7a38cbdf7e) (nl 1034728 0x4ae191f7e 0x2ae191f7e))) (N 1034784 (N 1034755 (L 0x68e191f7e) (nl 1034756 0x4ce191f7e 0x2ce191f7e)) (N 1035507 (nl 1034814 0x709991f7e 0x705991f7e) (nl 1035508 0x4ac9c1f7e 0x2ac9c1f7e)))) (N 1036378 (N 1035564 (N 1035535 (L 0x68c5c1f7e) (nl 1035536 0x4cc5c1f7e 0x2cc5c1f7e)) (N 1035594 (L 0x688dc1f7e) (nl 1036377 0x684dc1f7e 0x4ac9c1f7e))) (N 1036433 (N 1036431 (L 0x2ac9c1f7e) (nl 1036432 0x68c5c1f7e 0x4cc5c1f7e)) (N 1036491 (nl 1036461 0x2cc5c1f7e 0x688dc1f7e) (nl 1037274 0x684dc1f7e 0x68c9c1f7e))))))) (N 1044654 (N 1041088 (N 1039101 (N 1037360 (N 1037302 (N 1037276 (L 0x4cc9c1f7e) (nl 1037301 0x2cc9c1f7e 0x68c9c1f7e)) (N 1037303 (L 0x4cc9c1f7e) (nl 1037330 0x2cc9c1f7e 0x68c5c1f7e))) (N 1038201 (N 1037390 (L 0x688dc1f7e) (nl 1038174 0x684dc1f7e 0x70d119f7e)) (N 1038230 (L 0x70d119f7e) (nl 1039074 0x70d119f7e 0x70d099f7e)))) (N 1040278 (N 1040247 (N 1039130 (L 0x70d099f7e) (nl 1040244 0x70d099f7e 0x68e191f7e)) (N 1040248 (L 0x4ae191f7e) (nl 1040249 0x2ae191f7e 0x206d191f7f))) (N 1041054 (N 1040307 (L 0x239991f7e) (nl 1040308 0x435991f7e 0x235991f7e)) (N 1041058 (nl 1041057 0x68e191f7e 0x4ae191f7e) (nl 1041059 0x2ae191f7e 0x206d191f7f))))) (N 1042015 (N 1041929 (N 1041924 (N 1041117 (L 0x239991f7e) (nl 1041118 0x435991f7e 0x235991f7e)) (N 1041927 (L 0x68e189f7e) (nl 1041928 0x4ae189f7e 0x2ae189f7e))) (N 1041956 (N 1041954 (L 0x206d189f7f) (nl 1041955 0x68e189f7e 0x4ce189f7e)) (N 1041986 (nl 1041984 0x2ce189f7e 0x709989f7e) (nl 1042014 0x259989f7e 0x705989f7e)))) (N 1043727 (N 1042854 (N 1042016 (L 0x455989f7e) (nl 1042828 0x255989f7e 0x2ae119f7e)) (N 1042856 (L 0x68e119f7e) (nl 1042914 0x2ce119f7e 0x705919f7e))) (N 1043755 (N 1043728 (L 0x4ae099f7e) (nl 1043754 0x2ae099f7e 0x68e099f7e)) (N 1043784 (nl 1043756 0x4ce099f7e 0x2ce099f7e) (nl 1043814 0x709899f7e 0x705899f7e)))))) (N 1047447 (N 1045649 (N 1044869 (N 1044838 (N 1044747 (L 0x61d1c1f7e) (nl 1044748 0x4ac3c1f7e 0x2ac3c1f7e)) (N 1044839 (L 0x2395c1f7e) (nl 1044868 0x2069591f7f 0x2355c1f7e))) (N 1045646 (N 1045644 (L 0x2065591f7f) (nl 1045645 0x61d1c1f7e 0x4cc3c1f7e)) (N 1045647 (L 0x2cc3c1f7e) (nl 1045648 0x4ac3c1f7e 0x2ac3c1f7e)))) (N 1046544 (N 1045707 (N 1045678 (L 0x206c3a1f7f) (nl 1045679 0x2399c1f7e 0x2069989f7f)) (N 1045708 (L 0x4359c1f7e) (nl 1045709 0x2359c1f7e 0x2065989f7f))) (N 1046578 (N 1046548 (L 0x61e131f7e) (nl 1046549 0x23e131f7e 0x206c331f7f)) (N 1046608 (nl 1046607 0x238b31f7e 0x434b31f7e) (nl 1047444 0x234b31f7e 0x61e0b1f7e))))) (N 1048438 (N 1048344 (N 1047477 (N 1047448 (L 0x43e0b1f7e) (nl 1047449 0x23e0b1f7e 0x206c2b1f7f)) (N 1047478 (L 0x438ab1f7e) (nl 1047507 0x238ab1f7e 0x434ab1f7e))) (N 1048349 (N 1048347 (L 0x61d1c1f7e) (nl 1048348 0x4ac3c1f7e 0x2ac3c1f7e)) (N 1048407 (nl 1048378 0x206c3a1f7f 0x2399c1f7e) (nl 1048408 0x4359c1f7e 0x2359c1f7e)))) (N 1049369 (N 1048469 (N 1048439 (L 0x2395c1f7e) (nl 1048468 0x2069585f7f 0x2355c1f7e)) (N 1049338 (L 0x2065585f7f) (nl 1049368 0x5239319f7e 0x5235319f7e))) (N 1050239 (N 1050237 (L 0x2064731f7f) (nl 1050238 0x5439299f7e 0x5239299f7e)) (N 1051168 (nl 1051138 0x20686b1f7f 0x7a38d31f7e) (nl 1051169 0x7a34d31f7e 0x2054729f7f))))))))) (N 1261707 (N 1150014 (N 1121369 (N 1095238 (N 1072709 (N 1072646 (N 1071868 (N 1071748 (L 0x38d1c327e) (nl 1071838 0x38d1c327e 0x2ab1c327e)) (N 1071869 (L 0x2a71c327e) (nl 1072644 0x20c65a327f 0x38d1c327e))) (N 1072678 (N 1072648 (L 0x38d1c327e) (nl 1072649 0x38d1c327e 0x20671a327f)) (N 1072707 (L 0x2ab1c327e) (nl 1072708 0x4a71c327e 0x2a71c327e)))) (N 1074449 (N 1074444 (N 1073548 (L 0x20a69a327f) (nl 1073608 0x2ae16327e 0x23596327e)) (N 1074447 (L 0x68e0e327e) (nl 1074448 0x4ae0e327e 0x2ae0e327e))) (N 1074508 (N 1074478 (L 0x20ad0d327f) (nl 1074507 0x2398e327e 0x4358e327e)) (N 1095054 (nl 1094244 0x2358e327e 0x38d19387e) (nl 1095148 0x38d19387e 0x32d1a387e))))) (N 1096948 (N 1096048 (N 1095924 (N 1095268 (L 0x2aa5a387e) (nl 1095269 0x2a65a387e 0x20c65a327f)) (N 1096044 (L 0x38d18b87e) (nl 1096046 0x38d18b87e 0x34d1a387e))) (N 1096107 (N 1096049 (L 0x32d1a387e) (nl 1096078 0x20c718b27f 0x2aa9a387e)) (N 1096108 (L 0x4a69a387e) (nl 1096109 0x2a69a387e 0x20a69a327f)))) (N 1097878 (N 1097847 (N 1097008 (L 0x32d13387e) (nl 1097844 0x2a711b87e 0x68e0b387e)) (N 1097848 (L 0x52d0b387e) (nl 1097849 0x32d0b387e 0x206d0b387f))) (N 1121154 (N 1097907 (L 0x2ab09b87e) (nl 1097908 0x4a709b87e 0x2a709b87e)) (N 1121338 (nl 1121248 0x38d19387e 0x32d1a387e) (nl 1121368 0x2aa5a387e 0x2a65a387e)))))) (N 1148246 (N 1123018 (N 1122956 (N 1122921 (N 1122051 (L 0x20c65a327f) (nl 1122058 0x38d19387e 0x32d1a387e)) (N 1122928 (L 0x38d18b87e) (nl 1122954 0x32d1a387e 0x38d18b87e))) (N 1122988 (N 1122958 (L 0x34d1a387e) (nl 1122959 0x32d1a387e 0x20c718b27f)) (N 1123014 (L 0x2aa9a387e) (nl 1123017 0x6869a387e 0x4a69a387e)))) (N 1124758 (N 1123918 (N 1123019 (L 0x2a69a387e) (nl 1123858 0x20a69a327f 0x32d13387e)) (N 1124754 (L 0x2a711b87e) (nl 1124757 0x68e0b387e 0x52d0b387e))) (N 1124817 (N 1124759 (L 0x32d0b387e) (nl 1124788 0x206d0b387f 0x2ab09b87e)) (N 1148124 (nl 1124818 0x4a709b87e 0x2a709b87e) (nl 1148244 0x38d19387e 0x38d19387e))))) (N 1149088 (N 1148309 (N 1148278 (N 1148248 (L 0x34d1a387e) (nl 1148249 0x32d1a387e 0x20c719317f)) (N 1148307 (L 0x2aa9a387e) (nl 1148308 0x4a69a387e 0x2a69a387e))) (N 1149054 (N 1149021 (L 0x20c69a317f) (nl 1149028 0x38d19387e 0x32d1a387e)) (N 1149058 (nl 1149056 0x38d19387e 0x34d1a387e) (nl 1149059 0x32d1a387e 0x20c719317f)))) (N 1149924 (N 1149118 (N 1149114 (L 0x2aa9a387e) (nl 1149117 0x6869a387e 0x4a69a387e)) (N 1149119 (L 0x2a69a387e) (nl 1149920 0x20c69a317f 0x38d18b87e))) (N 1149929 (N 1149926 (L 0x38d18b87e) (nl 1149928 0x34d1a387e 0x32d1a387e)) (N 1149956 (nl 1149954 0x20c718b17f 0x38d18b87e) (nl 1149986 0x34d1a387e 0x2ca9a387e))))))) (N 1203956 (N 1177014 (N 1151755 (N 1150916 (N 1150828 (N 1150015 (L 0x6869a387e) (nl 1150016 0x4c69a387e 0x2c69a387e)) (N 1150856 (L 0x32d13387e) (nl 1150914 0x34d13387e 0x68693387e))) (N 1151728 (N 1151724 (L 0x2c711b87e) (nl 1151727 0x68e0b387e 0x52d0b387e)) (N 1151729 (L 0x32d0b387e) (nl 1151754 0x206d0b387f 0x68e0b387e)))) (N 1151816 (N 1151786 (N 1151756 (L 0x54d0b387e) (nl 1151784 0x34d0b387e 0x68a8b387e)) (N 1151814 (L 0x2cb09b87e) (nl 1151815 0x6868b387e 0x4c709b87e))) (N 1176058 (N 1175248 (L 0x2c709b87e) (nl 1175308 0x2ae1a2a7e 0x2359a2a7e)) (N 1176928 (nl 1176118 0x2ae1a2a7e 0x2359a2a7e) (nl 1176956 0x2ae1a2a7e 0x2ce1a2a7e))))) (N 1203054 (N 1202244 (N 1178754 (N 1177016 (L 0x7059a2a7e) (nl 1178728 0x2559a297e 0x2ae09aa7e)) (N 1178756 (L 0x68e0b2a7e) (nl 1178814 0x2ce09a97e 0x70589a97e))) (N 1202249 (N 1202247 (L 0x68e1a1a7e) (nl 1202248 0x4ae1a1a7e 0x2ae1a1a7e)) (N 1202307 (nl 1202278 0x20ad191a7f 0x2399a1a7e) (nl 1202308 0x4359a1a7e 0x2359a1a7e)))) (N 1203118 (N 1203059 (N 1203057 (L 0x68e1a1a7e) (nl 1203058 0x4ae1a1a7e 0x2ae1a1a7e)) (N 1203088 (L 0x20ad191a7f) (nl 1203117 0x2399a1a7e 0x4359a1a7e))) (N 1203928 (N 1203924 (L 0x2359a1a7e) (nl 1203927 0x68e1a1a7e 0x4ae1a1a7e)) (N 1203954 (nl 1203929 0x2ae1a1a7e 0x20cd189a7f) (nl 1203955 0x68e1a1a7e 0x4ce1a1a7e)))))) (N 1237348 (N 1205754 (N 1204828 (N 1204014 (N 1203984 (L 0x2ce1a1a7e) (nl 1203986 0x7099a1a7e 0x2599a197e)) (N 1204015 (L 0x7059a1a7e) (nl 1204016 0x4559a197e 0x2559a197e))) (N 1204914 (N 1204854 (L 0x2ae119a7e) (nl 1204856 0x68e131a7e 0x2ce11997e)) (N 1205727 (L 0x70591997e) (nl 1205728 0x4ae099a7e 0x2ae099a7e)))) (N 1230054 (N 1205784 (N 1205755 (L 0x68e0b1a7e) (nl 1205756 0x4ce09997e 0x2ce09997e)) (N 1205814 (L 0x70989997e) (nl 1229244 0x70589997e 0x38e19347e))) (N 1234644 (N 1230924 (L 0x38e19347e) (nl 1233748 0x38e18b47e 0x32d1c347e)) (N 1236444 (nl 1234646 0x38d1c327e 0x34d1c347e) (nl 1237344 0x68e0d347e 0x38d1c327e))))) (N 1239269 (N 1237468 (N 1237407 (N 1237349 (L 0x32d1c347e) (nl 1237378 0x20671a327f 0x2aa9c347e)) (N 1237408 (L 0x4a69c347e) (nl 1237438 0x2a69c347e 0x2aa5c347e))) (N 1238369 (N 1237469 (L 0x2a65c347e) (nl 1238368 0x20c65a327f 0x23555347e)) (N 1239239 (nl 1239238 0x206555347f 0x2394d347e) (nl 1239268 0x20694d347f 0x2354d347e)))) (N 1261554 (N 1260658 (N 1257051 (L 0x20654d347f) (nl 1257921 0x38e19347e 0x38e18b47e)) (N 1260838 (L 0x32d1c347e) (nl 1260868 0x2aa5c347e 0x2a65c347e))) (N 1261644 (N 1261556 (L 0x38d1c327e) (nl 1261614 0x34d1c347e 0x6869c347e)) (N 1261649 (nl 1261648 0x38d1c327e 0x32d1c347e) (nl 1261678 0x20671a327f 0x2aa9c347e)))))))) (N 1369649 (N 1290508 (N 1287838 (N 1263568 (N 1262668 (N 1261768 (N 1261708 (L 0x4a69c347e) (nl 1261738 0x2a69c347e 0x2aa5c347e)) (N 1261769 (L 0x2a65c347e) (nl 1262548 0x20c65a327f 0x2ae15347e))) (N 1263448 (N 1262669 (L 0x23555347e) (nl 1263447 0x206555347f 0x4ae0d347e)) (N 1263538 (L 0x2ae0d347e) (nl 1263539 0x2394d347e 0x20694d347f)))) (N 1287714 (N 1287628 (N 1263569 (L 0x2354d347e) (nl 1284920 0x20654d347f 0x38e18b47e)) (N 1287654 (L 0x32d1c347e) (nl 1287656 0x38d1c317e 0x34d1c347e))) (N 1287749 (N 1287744 (L 0x6869c347e) (nl 1287748 0x38d1c317e 0x32d1c347e)) (N 1287807 (nl 1287778 0x20671a317f 0x2aa9c347e) (nl 1287808 0x4a69c347e 0x2a69c347e))))) (N 1289546 (N 1288649 (N 1288644 (N 1287868 (L 0x2aa5c347e) (nl 1287869 0x2a65c347e 0x20c65a317f)) (N 1288646 (L 0x38d1c317e) (nl 1288648 0x34d1c347e 0x32d1c347e))) (N 1288706 (N 1288676 (L 0x20671a317f) (nl 1288678 0x2ca9c347e 0x2aa9c347e)) (N 1288708 (nl 1288707 0x2c69c347e 0x4a69c347e) (nl 1288709 0x2a69c347e 0x20c69a317f)))) (N 1290446 (N 1289609 (N 1289548 (L 0x2ce15347e) (nl 1289608 0x2ae15347e 0x23595347e)) (N 1290444 (L 0x206535347f) (nl 1290445 0x68e0d347e 0x4ce0d347e))) (N 1290449 (N 1290447 (L 0x2ce0d347e) (nl 1290448 0x4ae0d347e 0x2ae0d347e)) (N 1290479 (nl 1290478 0x20cd0d317f 0x2398d347e) (nl 1290507 0x20692d347f 0x4358d347e)))))) (N 1342646 (N 1317449 (N 1315648 (N 1314868 (N 1290509 (L 0x2358d347e) (nl 1314748 0x20652d347f 0x32d1c267e)) (N 1314869 (L 0x2a71c237e) (nl 1315646 0x20665a267f 0x34d1c267e))) (N 1316608 (N 1315708 (L 0x32d1c267e) (nl 1315709 0x2a71c237e 0x20669a257f)) (N 1317444 (L 0x23596237e) (nl 1317448 0x68e0d267e 0x2ae0e237e)))) (N 1341748 (N 1317508 (N 1317478 (L 0x206d0d257f) (nl 1317507 0x2398e237e 0x4358e237e)) (N 1341654 (L 0x2358e237e) (nl 1341747 0x68e1c167e 0x52d1c167e))) (N 1341868 (N 1341838 (L 0x32d1c167e) (nl 1341839 0x2ab1c137e 0x206a5a167f)) (N 1342644 (nl 1341869 0x2a71c137e 0x20665a167f) (nl 1342645 0x68e1c167e 0x54d1c167e))))) (N 1343607 (N 1342707 (N 1342649 (N 1342647 (L 0x34d1c167e) (nl 1342648 0x52d1c167e 0x32d1c167e)) (N 1342678 (L 0x206d1c167f) (nl 1342679 0x2ab1c137e 0x206a9a157f))) (N 1343544 (N 1342708 (L 0x4a71c137e) (nl 1342709 0x2a71c137e 0x20669a157f)) (N 1343549 (nl 1343548 0x68e15167e 0x2ae16137e) (nl 1343578 0x206d15157f 0x23996137e)))) (N 1344477 (N 1344447 (N 1343608 (L 0x43596137e) (nl 1344444 0x23596137e 0x68e0d167e)) (N 1344448 (L 0x4ae0e137e) (nl 1344449 0x2ae0e137e 0x206d0d157f))) (N 1368838 (N 1344478 (L 0x4398e137e) (nl 1344507 0x2398e137e 0x4358e137e)) (N 1369644 (nl 1368868 0x2aa5a387e 0x2a65a387e) (nl 1369648 0x31d1a387e 0x32d1a387e))))))) (N 1428238 (N 1399344 (N 1374238 (N 1371448 (N 1369708 (N 1369678 (L 0x20663a347f) (nl 1369707 0x2aa9a387e 0x4a69a387e)) (N 1370548 (L 0x2a69a387e) (nl 1371447 0x2ad15387e 0x4ad0d387e))) (N 1372468 (N 1372348 (L 0x2ad0d387e) (nl 1372438 0x32d1a387e 0x2aa5a387e)) (N 1372469 (L 0x2a65a387e) (nl 1373368 0x20665a347f 0x23556387e)))) (N 1396646 (N 1375169 (N 1374268 (L 0x2394e387e) (nl 1375168 0x2354e387e 0x23556387e)) (N 1376069 (L 0x205554b47f) (nl 1396644 0x20554cb47f 0x31d1a387e))) (N 1397546 (N 1396676 (L 0x34d1a387e) (nl 1396706 0x2ca9a387e 0x2c69a387e)) (N 1398445 (nl 1398444 0x2cd15387e 0x68d0d387e) (nl 1398446 0x4cd0d387e 0x2cd0d387e))))) (N 1400369 (N 1399408 (N 1399349 (N 1399346 (L 0x31d1a387e) (nl 1399348 0x34d1a387e 0x32d1a387e)) (N 1399378 (L 0x20663a347f) (nl 1399407 0x2aa9a387e 0x4a69a387e))) (N 1399468 (N 1399409 (L 0x2a69a387e) (nl 1399438 0x20669a347f 0x2aa5a387e)) (N 1400308 (nl 1399469 0x2a65a387e 0x20665a347f) (nl 1400368 0x23596387e 0x23556387e)))) (N 1401269 (N 1401238 (N 1401207 (L 0x206555347f) (nl 1401208 0x4358e387e 0x2358e387e)) (N 1401239 (L 0x2394e387e) (nl 1401268 0x20694d347f 0x2354e387e))) (N 1426408 (N 1425444 (L 0x20654d347f) (nl 1426348 0x68e0b2a7e 0x2ad1c2a7e)) (N 1426469 (nl 1426468 0x2359c2c7e 0x2355c2c7e) (nl 1427368 0x20655a2a7f 0x2a3536237e)))))) (N 1480407 (N 1453439 (N 1453348 (N 1452444 (N 1428268 (L 0x2a392e237e) (nl 1428269 0x2a352e237e 0x20646b2c7f)) (N 1453344 (L 0x68e0b1a7e) (nl 1453347 0x68d1c1a7e 0x4ad1c1a7e))) (N 1453407 (N 1453349 (L 0x2ad1c1a7e) (nl 1453378 0x206d1a1a7f 0x2399c1c7e)) (N 1453408 (L 0x4359c1c7e) (nl 1453438 0x2359c1c7e 0x2395c1c7e)))) (N 1455237 (N 1454338 (N 1453468 (L 0x20695a1a7f) (nl 1453469 0x2355c1c7e 0x20655a1a7f)) (N 1454368 (L 0x2a3936137e) (nl 1454369 0x2a3536137e 0x2064731c7f))) (N 1480344 (N 1455238 (L 0x2c392e137e) (nl 1455239 0x2a392e137e 0x20686b1c7f)) (N 1480349 (nl 1480348 0x31d1a387e 0x32d1a387e) (nl 1480378 0x20663a347f 0x2aa9a387e))))) (N 1484069 (N 1481369 (N 1480468 (N 1480408 (L 0x4a69a387e) (nl 1480438 0x2a69a387e 0x2aa5a387e)) (N 1480469 (L 0x2a65a387e) (nl 1481368 0x20665a347f 0x23556387e))) (N 1482268 (N 1482238 (L 0x206555347f) (nl 1482239 0x2394e387e 0x20694d347f)) (N 1483168 (nl 1482269 0x2354e387e 0x20654d347f) (nl 1483169 0x23556387e 0x205554b47f)))) (N 1536237 (N 1509268 (N 1508368 (L 0x20554cb47f) (nl 1509238 0x529710e37e 0x529b08e37e)) (N 1510168 (L 0x529708e37e) (nl 1511069 0x523536237e 0x20546aac7f))) (N 1537168 (N 1536238 (L 0x549b08d37e) (nl 1537138 0x529b08d37e 0x523936137e)) (N 1564168 (nl 1537169 0x523536137e 0x2054729c7f) (nl 1565069 0xa3534a47f 0x20546aac7f))))))))))
set_option maxRecDepth 200000 in
private def wTree0_2 : WTree := N 2570843 (N 1852856 (N 1762791 (N 1733097 (N 1708828 (N 1706188 (N 1705378 (N 1704864 (N 1704804 (nl 1704778 0x3bdbf33f4 0x23f9f3774) (nl 1704806 0x29e7f3774 0x25f5f3774)) (N 1705348 (nl 1705344 0x617df3774 0x31d1f3774) (nl 1705349 0x32d1f3774 0x20653f3776))) (N 1705703 (N 1705408 (nl 1705407 0x2aa9f3774 0x4a69f3774) (nl 1705701 0x2a69f3774 0x2ae7f3774)) (N 1706154 (nl 1705761 0x26f5f3774 0x627df3774) (N 1706158 (L 0x31d1f3774) (nl 1706159 0x32d1f3774 0x20655f3776))))) (N 1707056 (N 1706660 (N 1706218 (nl 1706217 0x2aa9f3774 0x4a69f3774) (nl 1706600 0x2a69f3774 0x2ce7eb774)) (N 1707028 (nl 1707024 0x647deb774 0x31d1eb774) (N 1707029 (L 0x32d1eb774) (nl 1707054 0x20359eb776 0x31d1eb774)))) (N 1707116 (N 1707114 (nl 1707086 0x34d1eb774 0x2ca9eb774) (nl 1707115 0x6869eb774 0x4c69eb774)) (N 1707956 (nl 1707928 0x2c69eb774 0x23e17b774) (N 1708014 (L 0x25e17b774) (nl 1708827 0x704d7b774 0x43e0fb774)))))) (N 1720708 (N 1719838 (N 1708884 (N 1708855 (nl 1708854 0x23e0fb774 0x61e0fb774) (nl 1708856 0x45e0fb774 0x25e0fb774)) (N 1719654 (nl 1708914 0x708cfb774 0x704cfb774) (nl 1719748 0x31d1c3774 0x32d1c3774))) (N 1720646 (N 1719869 (nl 1719868 0x2aa5c3774 0x2a65c3774) (nl 1720644 0x20665a3776 0x31d1c3774)) (N 1720649 (nl 1720648 0x34d1c3774 0x32d1c3774) (N 1720678 (L 0x20663a3776) (nl 1720707 0x2aa9c3774 0x4a69c3774))))) (N 1722507 (N 1722444 (N 1721548 (nl 1720709 0x2a69c3774 0x20663a3776) (nl 1721608 0x2ae153774 0x235953774)) (N 1722448 (nl 1722447 0x68e0d3774 0x4ae0d3774) (N 1722449 (L 0x2ae0d3774) (nl 1722478 0x206d0cb776 0x2398d3774)))) (N 1732757 (N 1732697 (nl 1722508 0x4358d3774 0x2358d3774) (nl 1732699 0x23d7f3e74 0x26d7f3e74)) (N 1733038 (nl 1733034 0x627db7e74 0x29c5f3e74) (N 1733039 (L 0x2ac5f3e74) (nl 1733068 0x20655b7e76 0x2a8df3e74))))))) (N 1744107 (N 1735708 (N 1733936 (N 1733904 (N 1733596 (nl 1733098 0x4a4df3e74 0x2a4df3e74) (nl 1733656 0x25d7ebe74 0x647dafe74)) (N 1733909 (nl 1733908 0x29c9ebe74 0x2ac9ebe74) (nl 1733934 0x20659afe76 0x29c5ebe74))) (N 1733996 (N 1733994 (nl 1733966 0x2cc5ebe74 0x2c8debe74) (nl 1733995 0x684debe74 0x4c4debe74)) (N 1734836 (nl 1734808 0x2c4debe74 0x2ac97be74) (N 1734894 (L 0x2cc57be74) (nl 1735707 0x684d7be74 0x4ac8fbe74))))) (N 1743238 (N 1735764 (N 1735735 (nl 1735734 0x2ac8fbe74 0x68c4fbe74) (nl 1735736 0x4cc4fbe74 0x2cc4fbe74)) (N 1742244 (nl 1735794 0x688cfbe74 0x684cfbe74) (N 1743054 (L 0x38d193e74) (nl 1743148 0x38d193e74 0x32d1a3e74)))) (N 1744044 (N 1743269 (nl 1743268 0x2aa5a3e74 0x2a65a3e74) (nl 1743924 0x20655a3e76 0x38d18be74)) (N 1744048 (nl 1744046 0x38d18be74 0x34d1a3e74) (N 1744049 (L 0x32d1a3e74) (nl 1744078 0x20653a3e76 0x2aa9a3e74)))))) (N 1760879 (N 1745849 (N 1745008 (N 1744109 (nl 1744108 0x4a69a3e74 0x2a69a3e74) (nl 1744948 0x20659a3e76 0x32d133e74)) (N 1745847 (nl 1745844 0x2a711be74 0x68e0b3e74) (nl 1745848 0x52d0b3e74 0x32d0b3e74))) (N 1760031 (N 1745907 (nl 1745878 0x206d0b3e76 0x2ab09be74) (nl 1745908 0x4a709be74 0x2a709be74)) (N 1760655 (nl 1760595 0x2ac5f3e74 0x26d7ebe74) (N 1760874 (L 0x647dafe74) (nl 1760878 0x29c9ebe74 0x2ac9ebe74))))) (N 1761778 (N 1760933 (N 1760930 (nl 1760901 0x20659afe76 0x2ac9ebe74) (nl 1760931 0x2cc5ebe74 0x2ac5ebe74)) (N 1760991 (nl 1760963 0x2cc5ebe74 0x2c8debe74) (N 1760992 (L 0x684debe74) (nl 1760993 0x4c4debe74 0x2c4debe74)))) (N 1762678 (N 1761891 (nl 1761833 0x2ac97be74 0x2cc57be74) (nl 1762677 0x684d7be74 0x4ac8fbe74)) (N 1762732 (nl 1762731 0x2ac8fbe74 0x68c4fbe74) (N 1762733 (L 0x4cc4fbe74) (nl 1762761 0x2cc4fbe74 0x688cfbe74)))))))) (N 1797928 (N 1788776 (N 1771018 (N 1770921 (N 1769368 (N 1769248 (nl 1769154 0x684cfbe74 0x38d193e74) (nl 1769338 0x32d1a3e74 0x2aa5a3e74)) (N 1770051 (nl 1769369 0x2a65a3e74 0x20655a3e76) (nl 1770058 0x38d193e74 0x32d1a3e74))) (N 1770958 (N 1770954 (nl 1770928 0x38d18be74 0x32d1a3e74) (nl 1770956 0x38d18be74 0x34d1a3e74)) (N 1770988 (nl 1770959 0x32d1a3e74 0x20655a3e76) (N 1771014 (L 0x2aa9a3e74) (nl 1771017 0x6869a3e74 0x4a69a3e74))))) (N 1772817 (N 1772754 (N 1771858 (nl 1771019 0x2a69a3e74 0x20659a3e76) (nl 1771918 0x32d133e74 0x2a711be74)) (N 1772758 (nl 1772757 0x68e0b3e74 0x52d0b3e74) (N 1772759 (L 0x32d0b3e74) (nl 1772788 0x206d0b3e76 0x2ab09be74)))) (N 1787900 (N 1787874 (nl 1772818 0x4a709be74 0x2a709be74) (nl 1787876 0x29c9ebd74 0x2cc9ebd74)) (N 1787903 (nl 1787901 0x2cc9ebd74 0x2ac9ebd74) (N 1787930 (L 0x2cc9ebd74) (nl 1787990 0x2cc5ebd74 0x684debd74)))))) (N 1796278 (N 1789703 (N 1789675 (N 1788890 (nl 1788803 0x2cc97bd74 0x2cc97bd74) (nl 1789674 0x684d7bd74 0x68c8fbd74)) (N 1789701 (nl 1789676 0x4cc8fbd74 0x2cc8fbd74) (nl 1789702 0x68c8fbd74 0x4cc8fbd74))) (N 1796124 (N 1789760 (nl 1789730 0x2cc8fbd74 0x68c4fbd74) (nl 1789790 0x688cfbd74 0x684cfbd74)) (N 1796246 (nl 1796244 0x38d193d74 0x38d193d74) (N 1796248 (L 0x34d1a3d74) (nl 1796249 0x32d1a3d74 0x20653a3d76))))) (N 1797059 (N 1797021 (N 1796308 (nl 1796307 0x2aa9a3d74 0x4a69a3d74) (nl 1796309 0x2a69a3d74 0x20659a3d76)) (N 1797054 (nl 1797028 0x38d193d74 0x32d1a3d74) (N 1797056 (L 0x38d193d74) (nl 1797058 0x34d1a3d74 0x32d1a3d74)))) (N 1797118 (N 1797114 (nl 1797088 0x20655a3d76 0x2aa9a3d74) (nl 1797117 0x6869a3d74 0x4a69a3d74)) (N 1797920 (nl 1797119 0x2a69a3d74 0x20659a3d76) (N 1797924 (L 0x38d18bd74) (nl 1797926 0x38d18bd74 0x34d1a3d74))))))) (N 1826728 (N 1799755 (N 1798828 (N 1797986 (N 1797954 (nl 1797929 0x32d1a3d74 0x20659a3d76) (nl 1797956 0x38d18bd74 0x34d1a3d74)) (N 1798015 (nl 1798014 0x2ca9a3d74 0x6869a3d74) (nl 1798016 0x4c69a3d74 0x2c69a3d74))) (N 1799724 (N 1798914 (nl 1798856 0x32d133d74 0x34d133d74) (nl 1798916 0x686933d74 0x2c711bd74)) (N 1799728 (nl 1799727 0x68e0b3d74 0x52d0b3d74) (N 1799729 (L 0x32d0b3d74) (nl 1799754 0x206d0b3d76 0x68e0b3d74))))) (N 1816730 (N 1799814 (N 1799784 (nl 1799756 0x54d0b3d74 0x34d0b3d74) (nl 1799786 0x68a8b3d74 0x2cb09bd74)) (N 1799816 (nl 1799815 0x6868b3d74 0x4c709bd74) (N 1816674 (L 0x2c709bd74) (nl 1816701 0x70c8bef74 0x70c8bef74)))) (N 1824118 (N 1823308 (nl 1823248 0x70c4bef74 0x2ae192f74) (nl 1824058 0x235992f74 0x2ae192f74)) (N 1824956 (nl 1824928 0x235992f74 0x2ae18af74) (N 1825014 (L 0x2ce18af74) (nl 1825016 0x70598af74 0x25598af74)))))) (N 1851059 (N 1850247 (N 1843674 (N 1826756 (nl 1826754 0x2ae09af74 0x68e09af74) (nl 1826814 0x2ce09af74 0x70589af74)) (N 1843730 (nl 1843701 0x70c8bdf74 0x70c8bdf74) (nl 1850244 0x70c4bdf74 0x68e191f74))) (N 1850307 (N 1850249 (nl 1850248 0x4ae191f74 0x2ae191f74) (nl 1850278 0x206d189f76 0x239991f74)) (N 1851054 (nl 1850308 0x435991f74 0x235991f74) (N 1851057 (L 0x68e191f74) (nl 1851058 0x4ae191f74 0x2ae191f74))))) (N 1851955 (N 1851924 (N 1851117 (nl 1851088 0x206d185f76 0x239991f74) (nl 1851118 0x435991f74 0x235991f74)) (N 1851928 (nl 1851927 0x68e189f74 0x4ae189f74) (N 1851929 (L 0x2ae189f74) (nl 1851954 0x206d189f76 0x68e189f74)))) (N 1852014 (N 1851984 (nl 1851956 0x4ce189f74 0x2ce189f74) (nl 1851986 0x709989f74 0x259989f74)) (N 1852016 (nl 1852015 0x705989f74 0x455989f74) (N 1852828 (L 0x255989f74) (nl 1852854 0x2ae119f74 0x68e119f74))))))))) (N 2154507 (N 2097869 (N 2070868 (N 2047348 (N 1853814 (N 1853754 (N 1853727 (nl 1852914 0x2ce119f74 0x705919f74) (nl 1853728 0x4ae099f74 0x2ae099f74)) (N 1853756 (nl 1853755 0x68e099f74 0x4ce099f74) (nl 1853784 0x2ce099f74 0x709899f74))) (N 2043748 (N 2040054 (nl 2039244 0x705899f74 0x38e193474) (nl 2040924 0x38e193474 0x38e18b474)) (N 2044646 (nl 2044644 0x32d1c3474 0x38d1c3274) (N 2046444 (L 0x34d1c3474) (nl 2047344 0x68e0d3474 0x38d1c3274))))) (N 2048369 (N 2047408 (N 2047378 (nl 2047349 0x32d1c3474 0x20671a3276) (nl 2047407 0x2aa9c3474 0x4a69c3474)) (N 2047468 (nl 2047438 0x2a69c3474 0x2aa5c3474) (N 2047469 (L 0x2a65c3474) (nl 2048368 0x20c65a3276 0x235553474)))) (N 2049269 (N 2049239 (nl 2049238 0x2065553476 0x2394d3474) (nl 2049268 0x20694d3476 0x2354d3474)) (N 2067921 (nl 2067051 0x20654d3476 0x38e193474) (N 2070658 (L 0x38e18b474) (nl 2070838 0x32d1c3474 0x2aa5c3474)))))) (N 2073448 (N 2071707 (N 2071644 (N 2071556 (nl 2071554 0x2a65c3474 0x38d1c3274) (nl 2071614 0x34d1c3474 0x6869c3474)) (N 2071649 (nl 2071648 0x38d1c3274 0x32d1c3474) (nl 2071678 0x20671a3276 0x2aa9c3474))) (N 2071769 (N 2071738 (nl 2071708 0x4a69c3474 0x2a69c3474) (nl 2071768 0x2aa5c3474 0x2a65c3474)) (N 2072668 (nl 2072548 0x20c65a3276 0x2ae153474) (N 2072669 (L 0x235553474) (nl 2073447 0x2065553476 0x4ae0d3474))))) (N 2097714 (N 2073569 (N 2073539 (nl 2073538 0x2ae0d3474 0x2394d3474) (nl 2073568 0x20694d3476 0x2354d3474)) (N 2097628 (nl 2094920 0x20654d3476 0x38e18b474) (N 2097654 (L 0x32d1c3474) (nl 2097656 0x38d1c3174 0x34d1c3474)))) (N 2097778 (N 2097748 (nl 2097744 0x6869c3474 0x38d1c3174) (nl 2097749 0x32d1c3474 0x20671a3176)) (N 2097808 (nl 2097807 0x2aa9c3474 0x4a69c3474) (N 2097838 (L 0x2a69c3474) (nl 2097868 0x2aa5c3474 0x2a65c3474))))))) (N 2127448 (N 2100446 (N 2098707 (N 2098649 (N 2098646 (nl 2098644 0x20c65a3176 0x38d1c3174) (nl 2098648 0x34d1c3474 0x32d1c3474)) (N 2098678 (nl 2098676 0x20671a3176 0x2ca9c3474) (nl 2098706 0x2aa9c3474 0x2c69c3474))) (N 2099548 (N 2098709 (nl 2098708 0x4a69c3474 0x2a69c3474) (nl 2099546 0x20c69a3176 0x2ce153474)) (N 2099609 (nl 2099608 0x2ae153474 0x235953474) (N 2100444 (L 0x2065353476) (nl 2100445 0x68e0d3474 0x4ce0d3474))))) (N 2124748 (N 2100478 (N 2100448 (nl 2100447 0x2ce0d3474 0x4ae0d3474) (nl 2100449 0x2ae0d3474 0x20cd0d3176)) (N 2100507 (nl 2100479 0x2398d3474 0x20692d3476) (N 2100508 (L 0x4358d3474) (nl 2100509 0x2358d3474 0x20652d3476)))) (N 2125648 (N 2124869 (nl 2124868 0x32d1c2674 0x2a71c2374) (nl 2125646 0x20665a2676 0x34d1c2674)) (N 2125709 (nl 2125708 0x32d1c2674 0x2a71c2374) (N 2126608 (L 0x20669a2576) (nl 2127444 0x235962374 0x68e0d2674)))))) (N 2152649 (N 2151838 (N 2127508 (N 2127478 (nl 2127449 0x2ae0e2374 0x206d0d2576) (nl 2127507 0x2398e2374 0x4358e2374)) (N 2151747 (nl 2151654 0x2358e2374 0x68e1c1674) (nl 2151748 0x52d1c1674 0x32d1c1674))) (N 2152644 (N 2151868 (nl 2151839 0x2ab1c1374 0x206a5a1676) (nl 2151869 0x2a71c1374 0x20665a1676)) (N 2152646 (nl 2152645 0x68e1c1674 0x54d1c1674) (N 2152647 (L 0x34d1c1674) (nl 2152648 0x52d1c1674 0x32d1c1674))))) (N 2153578 (N 2152708 (N 2152679 (nl 2152678 0x206d1c1676 0x2ab1c1374) (nl 2152707 0x206a9a1576 0x4a71c1374)) (N 2153544 (nl 2152709 0x2a71c1374 0x20669a1576) (N 2153548 (L 0x68e151674) (nl 2153549 0x2ae161374 0x206d151576)))) (N 2154447 (N 2153608 (nl 2153607 0x239961374 0x435961374) (nl 2154444 0x235961374 0x68e0d1674)) (N 2154449 (nl 2154448 0x4ae0e1374 0x2ae0e1374) (N 2154477 (L 0x206d0d1576) (nl 2154478 0x4398e1374 0x2398e1374)))))))) (N 2546007 (N 2543759 (N 2542918 (N 2542708 (N 2542688 (N 2542344 (nl 2529654 0x4358e1374 0x31d1c376c) (nl 2542686 0x29c3f3e66 0x2bbd7f33f8)) (N 2542694 (nl 2542692 0x37d7b7e66 0x23d7f3e66) (nl 2542704 0x26d7f3e66 0x29d7d7e66))) (N 2542767 (N 2542738 (nl 2542709 0x23d7f3e66 0x20677b7e67) (nl 2542752 0x23bdb7e66 0x627db7e66)) (N 2542884 (nl 2542768 0x437db7e66 0x237db7e66) (N 2542888 (L 0x29c5f3e66) (nl 2542889 0x2ac5f3e66 0x20647f3e6e))))) (N 2543604 (N 2543248 (N 2542948 (nl 2542947 0x2a8df3e66 0x4a4df3e66) (nl 2543154 0x2a4df3e66 0x29c5f3e66)) (N 2543368 (nl 2543338 0x2ac3f3e66 0x2395f3e66) (N 2543369 (L 0x2355f3e66) (nl 2543591 0x20647f3e6e 0x25d7ebe66)))) (N 2543664 (N 2543636 (nl 2543606 0x29d7cfe66 0x25d7ebe66) (nl 2543651 0x25bdafe66 0x647dafe66)) (N 2543666 (nl 2543665 0x617dafe66 0x457dafe66) (N 2543754 (L 0x257dafe66) (nl 2543758 0x29c9ebe66 0x2ac9ebe66)))))) (N 2544658 (N 2544144 (N 2543844 (N 2543786 (nl 2543784 0x2034bebe6e 0x29c5ebe66) (nl 2543816 0x2cc5ebe66 0x2c8debe66)) (N 2543846 (nl 2543845 0x684debe66 0x4c4debe66) (nl 2544024 0x2c4debe66 0x29c9ebe66))) (N 2544178 (N 2544148 (nl 2544146 0x29c3ebe66 0x2cc3ebe66) (nl 2544149 0x2ac3ebe66 0x20653cfe6e)) (N 2544208 (nl 2544207 0x2399ebe66 0x4359ebe66) (N 2544209 (L 0x2359ebe66) (nl 2544564 0x2034bebe6e 0x615f7be66))))) (N 2545585 (N 2545108 (N 2544744 (nl 2544686 0x2ac97be66 0x2cc57be66) (nl 2545048 0x684d7be66 0x2ac37be66)) (N 2545557 (nl 2545464 0x23597be66 0x615efbe66) (N 2545558 (L 0x4ac8fbe66) (nl 2545584 0x2ac8fbe66 0x68c4fbe66)))) (N 2545944 (N 2545614 (nl 2545586 0x4cc4fbe66 0x2cc4fbe66) (nl 2545644 0x688cfbe66 0x684cfbe66)) (N 2545948 (nl 2545947 0x61d0fbe66 0x4ac2fbe66) (N 2545949 (L 0x2ac2fbe66) (nl 2545978 0x206c2fbe6e 0x2398fbe66))))))) (N 2560349 (N 2550448 (N 2549424 (N 2548648 (N 2547744 (nl 2546008 0x4358fbe66 0x2358fbe66) (nl 2548554 0x38d193e66 0x38d193e66)) (N 2548768 (nl 2548738 0x32d193e6c 0x2aa593e6c) (nl 2548769 0x2a6593e6c 0x20c6593e6e))) (N 2549549 (N 2549546 (nl 2549544 0x38d18be66 0x38d18be66) (nl 2549548 0x34d18be6c 0x32d18be6c)) (N 2549607 (nl 2549578 0x206718be6e 0x2aa98be6c) (N 2549608 (L 0x4a698be6c) (nl 2549609 0x2a698be6c 0x20c698be6e))))) (N 2552244 (N 2551348 (N 2551344 (nl 2550508 0x2ad153e66 0x235953e6c) (nl 2551347 0x68d0d3e66 0x4ad0d3e66)) (N 2551378 (nl 2551349 0x2ad0d3e66 0x206d0d3e6e) (N 2551407 (L 0x2398d3e6c) (nl 2551408 0x4358d3e6c 0x2358d3e6c)))) (N 2557644 (N 2553924 (nl 2553054 0x38d193e66 0x38d193e66) (nl 2556748 0x38d18be66 0x32d1a3e66)) (N 2559444 (nl 2557646 0x31d1a3e66 0x34d1a3e66) (N 2560344 (L 0x68d0d3e66) (nl 2560348 0x31d1a3e66 0x32d1a3e66)))))) (N 2570600 (N 2562238 (N 2560438 (N 2560407 (nl 2560378 0x20663a3e6e 0x2aa9a3e66) (nl 2560408 0x4a69a3e66 0x2a69a3e66)) (N 2560469 (nl 2560468 0x2aa5a3e66 0x2a65a3e66) (N 2561368 (L 0x20665a3e6e) (nl 2561369 0x235553e6c 0x2065553e6e)))) (N 2569701 (N 2562268 (nl 2562239 0x2394d3e6c 0x20694d3e6e) (nl 2562269 0x2354d3e6c 0x20654d3e6e)) (N 2570151 (nl 2569881 0x2ad7d7e66 0x2ac5f3e66) (N 2570158 (L 0x2ac5f3e66) (nl 2570590 0x2ac5f3e66 0x26d7ebe66))))) (N 2570728 (N 2570650 (N 2570603 (nl 2570601 0x2cd7cfe66 0x2ad7cfe66) (nl 2570633 0x26d7ebe66 0x26bdafe66)) (N 2570662 (nl 2570661 0x647dafe66 0x627dafe66) (N 2570663 (L 0x467dafe66) (nl 2570724 0x267dafe66 0x29c9ebe66)))) (N 2570781 (N 2570751 (nl 2570729 0x2ac9ebe66 0x2034debe6e) (nl 2570780 0x2ac9ebe66 0x2cc5ebe66)) (N 2570813 (nl 2570783 0x2ac5ebe66 0x2cc5ebe66) (N 2570841 (L 0x2c8debe66) (nl 2570842 0x684debe66 0x4c4debe66)))))))))) (N 2656617 (N 2601748 (N 2584648 (N 2574838 (N 2572018 (N 2571114 (N 2571056 (N 2571028 (nl 2571021 0x2c4debe66 0x2ac9ebe66) (nl 2571054 0x2ac9ebe66 0x29c5ebe66)) (N 2571059 (nl 2571058 0x2cc5ebe66 0x2ac5ebe66) (nl 2571088 0x20655cfe6e 0x2399ebe66))) (N 2571561 (N 2571118 (nl 2571117 0x6159ebe66 0x4359ebe66) (nl 2571119 0x2359ebe66 0x2034debe6e)) (N 2571683 (nl 2571628 0x625f7be66 0x2ac97be66) (N 2571741 (L 0x2cc57be66) (nl 2571958 0x684d7be66 0x2ac57be66))))) (N 2572854 (N 2572581 (N 2572527 (nl 2572461 0x23597be66 0x625efbe66) (nl 2572528 0x4ac8fbe66 0x2ac8fbe66)) (N 2572583 (nl 2572582 0x68c4fbe66 0x4cc4fbe66) (N 2572611 (L 0x2cc4fbe66) (nl 2572641 0x688cfbe66 0x684cfbe66)))) (N 2572888 (N 2572858 (nl 2572857 0x61d0fbe66 0x4ac4fbe66) (nl 2572859 0x2ac4fbe66 0x206c4fbe6e)) (N 2572918 (nl 2572917 0x2398fbe66 0x4358fbe66) (N 2574654 (L 0x2358fbe66) (nl 2574748 0x38d193e66 0x32d193e6c)))))) (N 2577418 (N 2576456 (N 2575558 (N 2574869 (nl 2574868 0x2aa593e6c 0x2a6593e6c) (nl 2575551 0x20c6593e6e 0x38d193e66)) (N 2576428 (nl 2576421 0x32d193e6c 0x38d18be66) (nl 2576454 0x32d18be6c 0x38d18be66))) (N 2576514 (N 2576459 (nl 2576458 0x34d18be6c 0x32d18be6c) (nl 2576488 0x206718be6e 0x2aa98be6c)) (N 2576518 (nl 2576517 0x68698be6c 0x4a698be6c) (N 2576519 (L 0x2a698be6c) (nl 2577358 0x20c698be6e 0x2ad153e66))))) (N 2580051 (N 2578259 (N 2578257 (nl 2578254 0x235953e6c 0x68d0d3e66) (nl 2578258 0x4ad0d3e66 0x2ad0d3e66)) (N 2578317 (nl 2578288 0x206d0d3e6e 0x2398d3e6c) (N 2578318 (L 0x4358d3e6c) (nl 2579154 0x2358d3e6c 0x38d193e66)))) (N 2583868 (N 2583658 (nl 2580921 0x38d193e66 0x38d18be66) (nl 2583838 0x32d1a3e66 0x2aa5a3e66)) (N 2584556 (nl 2584554 0x2a65a3e66 0x31d1a3e66) (N 2584614 (L 0x34d1a3e66) (nl 2584644 0x6869a3e66 0x31d1a3e66))))))) (N 2598115 (N 2597600 (N 2585548 (N 2584708 (N 2584678 (nl 2584649 0x32d1a3e66 0x20663a3e6e) (nl 2584707 0x2aa9a3e66 0x4a69a3e66)) (N 2584768 (nl 2584738 0x2a69a3e66 0x2aa5a3e66) (nl 2584769 0x2a65a3e66 0x20665a3e6e))) (N 2586448 (N 2585669 (nl 2585668 0x2ad153e66 0x235553e6c) (nl 2586447 0x2065553e6e 0x4ad0d3e66)) (N 2586539 (nl 2586538 0x2ad0d3e66 0x2394d3e6c) (N 2586568 (L 0x20694d3e6e) (nl 2586569 0x2354d3e6c 0x20654d3e6e))))) (N 2598020 (N 2597750 (N 2597724 (nl 2597660 0x2cd7cfd66 0x647dafd66) (nl 2597726 0x29c9ebd66 0x2cc9ebd66)) (N 2597753 (nl 2597751 0x2cc9ebd66 0x2ac9ebd66) (N 2597780 (L 0x2cc9ebd66) (nl 2597840 0x2cc5ebd66 0x684debd66)))) (N 2598029 (N 2598026 (nl 2598024 0x2cc9ebd66 0x29c9ebd66) (nl 2598028 0x2cc9ebd66 0x2ac9ebd66)) (N 2598056 (nl 2598054 0x20659cfd6e 0x29c5ebd66) (N 2598086 (L 0x2cc5ebd66) (nl 2598114 0x2599ebd66 0x6159ebd66)))))) (N 2599580 (N 2599014 (N 2598653 (N 2598560 (nl 2598116 0x4559ebd66 0x2559ebd66) (nl 2598626 0x645f6fd66 0x29c97bd66)) (N 2598928 (nl 2598740 0x2ac97bd66 0x684d7bd66) (nl 2598956 0x2ac97bd66 0x2cc57bd66))) (N 2599525 (N 2599460 (nl 2599016 0x61597bd66 0x25557bd66) (nl 2599524 0x645eefd66 0x68c8fbd66)) (N 2599551 (nl 2599526 0x49c8fbd66 0x29c8fbd66) (N 2599552 (L 0x68c8fbd66) (nl 2599553 0x4ac8fbd66 0x2ac8fbd66))))) (N 2599856 (N 2599827 (N 2599640 (nl 2599610 0x68c4fbd66 0x688cfbd66) (nl 2599824 0x684cfbd66 0x61d0fbd66)) (N 2599829 (nl 2599828 0x4ac8fbd66 0x2ac8fbd66) (N 2599854 (L 0x203c8fbd6e) (nl 2599855 0x61d0fbd66 0x4cc4fbd66)))) (N 2599915 (N 2599886 (nl 2599884 0x2cc4fbd66 0x6198fbd66) (nl 2599914 0x2594fbd66 0x6158fbd66)) (N 2601624 (nl 2599916 0x4554fbd66 0x2554fbd66) (N 2601744 (L 0x38d193d66) (nl 2601746 0x38d193d66 0x34d193d6c)))))))) (N 2612546 (N 2605229 (N 2603420 (N 2602554 (N 2601808 (N 2601778 (nl 2601749 0x32d193d6c 0x2067193d6e) (nl 2601807 0x2aa993d6c 0x4a6993d6c)) (N 2602521 (nl 2601809 0x2a6993d6c 0x20a6993d6e) (nl 2602528 0x38d193d66 0x32d193d6c))) (N 2602588 (N 2602558 (nl 2602556 0x38d193d66 0x34d193d6c) (nl 2602559 0x32d193d6c 0x2067193d6e)) (N 2602617 (nl 2602614 0x2aa993d6c 0x686993d6c) (N 2602618 (L 0x4a6993d6c) (nl 2602619 0x2a6993d6c 0x20a6993d6e))))) (N 2603515 (N 2603429 (N 2603426 (nl 2603424 0x38d18bd66 0x38d18bd66) (nl 2603428 0x34d18bd6c 0x32d18bd6c)) (N 2603456 (nl 2603454 0x206718bd6e 0x38d18bd66) (N 2603486 (L 0x34d18bd6c) (nl 2603514 0x2ca98bd6c 0x68698bd6c)))) (N 2604414 (N 2604328 (nl 2603516 0x4c698bd6c 0x2c698bd6c) (nl 2604356 0x2ad153d66 0x2cd153d66)) (N 2605224 (nl 2604416 0x685953d66 0x25594bd6c) (N 2605227 (L 0x68d0d3d66) (nl 2605228 0x4ad0d3d66 0x2ad0d3d66)))))) (N 2610748 (N 2605316 (N 2605284 (N 2605255 (nl 2605254 0x206d0d3d6e 0x68d0d3d66) (nl 2605256 0x4cd0d3d66 0x2cd0d3d66)) (N 2605314 (nl 2605286 0x6898d3d66 0x2598cbd6c) (nl 2605315 0x6858d3d66 0x4558cbd6c))) (N 2610628 (N 2607021 (nl 2606124 0x2558cbd6c 0x38d193d66) (nl 2607920 0x38d193d66 0x38d18bd66)) (N 2610656 (nl 2610654 0x32d1a3d66 0x31d1a3d66) (N 2610714 (L 0x34d1a3d66) (nl 2610744 0x6869a3d66 0x31d1a3d66))))) (N 2611646 (N 2610808 (N 2610778 (nl 2610749 0x32d1a3d66 0x20663a3d6e) (nl 2610807 0x2aa9a3d66 0x4a69a3d66)) (N 2610868 (nl 2610838 0x2a69a3d66 0x2aa5a3d66) (N 2610869 (L 0x2a65a3d66) (nl 2611644 0x20665a3d6e 0x31d1a3d66)))) (N 2611678 (N 2611649 (nl 2611648 0x34d1a3d66 0x32d1a3d66) (nl 2611676 0x20663a3d6e 0x2ca9a3d66)) (N 2611707 (nl 2611706 0x2aa9a3d66 0x2c69a3d66) (N 2611708 (L 0x4a69a3d66) (nl 2611709 0x2a69a3d66 0x20669a3d6e))))))) (N 2637868 (N 2626580 (N 2613448 (N 2613444 (N 2612608 (nl 2612548 0x2cd153d66 0x2ad153d66) (nl 2612609 0x235953d6c 0x2065353d6e)) (N 2613446 (nl 2613445 0x68d0d3d66 0x4cd0d3d66) (nl 2613447 0x2cd0d3d66 0x4ad0d3d66))) (N 2613507 (N 2613478 (nl 2613449 0x2ad0d3d66 0x206d0d3d6e) (nl 2613479 0x2398d3d6c 0x20692d3d6e)) (N 2613509 (nl 2613508 0x4358d3d6c 0x2358d3d6c) (N 2626524 (L 0x20652d3d6e) (nl 2626551 0x61e0bef6c 0x62e0bef6c))))) (N 2630428 (N 2626914 (N 2626854 (nl 2626828 0x64e0bef6c 0x23e0bef6c) (nl 2626856 0x61e0bef6c 0x25e0bef6c)) (N 2628808 (nl 2628748 0x704cbef6c 0x2ac3c2f6c) (N 2629558 (L 0x2359c2f6c) (nl 2629618 0x2ac5c2f6c 0x2359c2f6c)))) (N 2632228 (N 2630514 (nl 2630456 0x2ac9c2f6c 0x2cc5c2f6c) (nl 2630516 0x6159c2f6c 0x2559c2f6c)) (N 2632256 (nl 2632254 0x2ae09af6c 0x68e09af6c) (N 2632314 (L 0x2ce09af6c) (nl 2637748 0x70589af6c 0x2ac3c2f6c)))))) (N 2653828 (N 2640448 (N 2638708 (N 2638646 (nl 2637869 0x2355c2f6c 0x20647c2f6e) (nl 2638648 0x2cc3c2f6c 0x2ac3c2f6c)) (N 2639608 (nl 2638709 0x2359c2f6c 0x2034bc2f6e) (nl 2640444 0x234b32f6c 0x61e0b2f6c))) (N 2640508 (N 2640478 (nl 2640449 0x23e0b2f6c 0x203e09af6e) (nl 2640507 0x238ab2f6c 0x434ab2f6c)) (N 2653551 (nl 2653524 0x234ab2f6c 0x61e0bdf6c) (N 2653580 (L 0x62e0bdf6c) (nl 2653827 0x64e0bdf6c 0x43e0bdf6c))))) (N 2655749 (N 2653884 (N 2653855 (nl 2653854 0x23e0bdf6c 0x61e0bdf6c) (nl 2653856 0x45e0bdf6c 0x25e0bdf6c)) (N 2655744 (nl 2653914 0x708cbdf6c 0x704cbdf6c) (N 2655747 (L 0x61d1c1f6c) (nl 2655748 0x4ac3c1f6c 0x2ac3c1f6c)))) (N 2656554 (N 2655807 (nl 2655778 0x206c3c1f6e 0x2399c1f6c) (nl 2655808 0x4359c1f6c 0x2359c1f6c)) (N 2656558 (nl 2656557 0x61d1c1f6c 0x4ac5c1f6c) (N 2656559 (L 0x2ac5c1f6c) (nl 2656588 0x206c5c1f6e 0x2399c1f6c))))))))) (N 2775448 (N 2722438 (N 2665647 (N 2658414 (N 2657456 (N 2657428 (N 2657424 (nl 2656618 0x4359c1f6c 0x2359c1f6c) (nl 2657427 0x61d1c1f6c 0x4ac9c1f6c)) (N 2657454 (nl 2657429 0x2ac9c1f6c 0x203c9c1f6e) (nl 2657455 0x61d1c1f6c 0x4cc5c1f6c))) (N 2657515 (N 2657486 (nl 2657484 0x2cc5c1f6c 0x6199c1f6c) (nl 2657514 0x2599c1f6c 0x6159c1f6c)) (N 2658328 (nl 2657516 0x4559c1f6c 0x2559c1f6c) (N 2658354 (L 0x2ae119f6c) (nl 2658356 0x68e119f6c 0x2ce119f6c))))) (N 2664747 (N 2659255 (N 2659228 (nl 2659227 0x705919f6c 0x4ae099f6c) (nl 2659254 0x2ae099f6c 0x68e099f6c)) (N 2659284 (nl 2659256 0x4ce099f6c 0x2ce099f6c) (N 2659314 (L 0x709899f6c) (nl 2664654 0x705899f6c 0x61d1c1f6c)))) (N 2664868 (N 2664838 (nl 2664748 0x4ac3c1f6c 0x2ac3c1f6c) (nl 2664839 0x2395c1f6c 0x20687c1f6e)) (N 2665644 (nl 2664869 0x2355c1f6c 0x20647c1f6e) (N 2665645 (L 0x61d1c1f6c) (nl 2665646 0x4cc3c1f6c 0x2cc3c1f6c)))))) (N 2667449 (N 2666544 (N 2665679 (N 2665649 (nl 2665648 0x4ac3c1f6c 0x2ac3c1f6c) (nl 2665678 0x206c3c1f6e 0x2399c1f6c)) (N 2665708 (nl 2665707 0x2038bc1f6e 0x4359c1f6c) (nl 2665709 0x2359c1f6c 0x2034bc1f6e))) (N 2666607 (N 2666549 (nl 2666548 0x61e131f6c 0x23e131f6c) (nl 2666578 0x203e119f6e 0x238b31f6c)) (N 2667444 (nl 2666608 0x434b31f6c 0x234b31f6c) (N 2667447 (L 0x61e0b1f6c) (nl 2667448 0x43e0b1f6c 0x23e0b1f6c))))) (N 2719644 (N 2691654 (N 2667478 (nl 2667477 0x203e099f6e 0x438ab1f6c) (nl 2667507 0x238ab1f6c 0x434ab1f6c)) (N 2715054 (nl 2714244 0x38d1c326c 0x38d19386c) (N 2715924 (L 0x38d19386c) (nl 2718748 0x38d18b86c 0x32d1a386c)))) (N 2722348 (N 2721444 (nl 2719646 0x31d1a386c 0x34d1a386c) (nl 2722344 0x68d0d386c 0x31d1a386c)) (N 2722378 (nl 2722349 0x32d1a386c 0x20663a386e) (N 2722407 (L 0x2aa9a386c) (nl 2722408 0x4a69a386c 0x2a69a386c))))))) (N 2748569 (N 2746614 (N 2724269 (N 2723369 (N 2722469 (nl 2722468 0x2aa5a386c 0x2a65a386c) (nl 2723368 0x20665a386e 0x23556386c)) (N 2724239 (nl 2724238 0x206555386e 0x2394e386c) (nl 2724268 0x20694d386e 0x2354e386c))) (N 2745658 (N 2742051 (nl 2741154 0x20654d386e 0x38d19386c) (nl 2742921 0x38d19386c 0x38d18b86c)) (N 2745868 (nl 2745838 0x32d1a386c 0x2aa5a386c) (N 2746554 (L 0x2a65a386c) (nl 2746556 0x31d1a386c 0x34d1a386c))))) (N 2746769 (N 2746678 (N 2746648 (nl 2746644 0x6869a386c 0x31d1a386c) (nl 2746649 0x32d1a386c 0x20663a386e)) (N 2746708 (nl 2746707 0x2aa9a386c 0x4a69a386c) (N 2746738 (L 0x2a69a386c) (nl 2746768 0x2aa5a386c 0x2a65a386c)))) (N 2748447 (N 2747668 (nl 2747548 0x20665a386e 0x2ad15386c) (nl 2747669 0x23556386c 0x206555386e)) (N 2748538 (nl 2748448 0x4ad0d386c 0x2ad0d386c) (N 2748539 (L 0x2394e386c) (nl 2748568 0x20694d386e 0x2354e386c)))))) (N 2773644 (N 2772744 (N 2772628 (N 2769021 (nl 2768124 0x20654d386e 0x38d19386c) (nl 2769920 0x38d19386c 0x38d18b86c)) (N 2772656 (nl 2772654 0x32d1a386c 0x31d1a386c) (nl 2772714 0x34d1a386c 0x6869a386c))) (N 2772807 (N 2772749 (nl 2772748 0x31d1a386c 0x32d1a386c) (nl 2772778 0x20663a386e 0x2aa9a386c)) (N 2772838 (nl 2772808 0x4a69a386c 0x2a69a386c) (N 2772868 (L 0x2aa5a386c) (nl 2772869 0x2a65a386c 0x20665a386e))))) (N 2773709 (N 2773676 (N 2773648 (nl 2773646 0x31d1a386c 0x34d1a386c) (nl 2773649 0x32d1a386c 0x20663a386e)) (N 2773706 (nl 2773678 0x2ca9a386c 0x2aa9a386c) (N 2773707 (L 0x2c69a386c) (nl 2773708 0x4a69a386c 0x2a69a386c)))) (N 2774609 (N 2774548 (nl 2774546 0x20669a386e 0x2cd15386c) (nl 2774608 0x2ad15386c 0x23596386c)) (N 2775445 (nl 2775444 0x206535386e 0x68d0d386c) (N 2775446 (L 0x4cd0d386c) (nl 2775447 0x2cd0d386c 0x4ad0d386c)))))))) (N 2989678 (N 2827679 (N 2802449 (N 2799868 (N 2775507 (N 2775478 (nl 2775449 0x2ad0d386c 0x206d0d386e) (nl 2775479 0x2398e386c 0x20692d386e)) (N 2775509 (nl 2775508 0x4358e386c 0x2358e386c) (nl 2799748 0x20652d386e 0x2ad1c2a6c))) (N 2800708 (N 2800646 (nl 2799869 0x2355c2a6c 0x20655c2a6e) (nl 2800648 0x2cd1c2a6c 0x2ad1c2a6c)) (N 2801608 (nl 2800709 0x2359c2a6c 0x20659c296e) (N 2802444 (L 0x234b3296c) (nl 2802448 0x68e0b2a6c 0x23e0b2a6c))))) (N 2826868 (N 2826654 (N 2802507 (nl 2802478 0x206e0b296e 0x238ab296c) (nl 2802508 0x434ab296c 0x234ab296c)) (N 2826748 (nl 2826747 0x68d1c1a6c 0x4ad1c1a6c) (N 2826838 (L 0x2ad1c1a6c) (nl 2826839 0x2395c1a6c 0x20695c1a6e)))) (N 2827646 (N 2827644 (nl 2826869 0x2355c1a6c 0x20655c1a6e) (nl 2827645 0x68d1c1a6c 0x4cd1c1a6c)) (N 2827648 (nl 2827647 0x2cd1c1a6c 0x4ad1c1a6c) (N 2827649 (L 0x2ad1c1a6c) (nl 2827678 0x206d1c1a6e 0x2399c1a6c)))))) (N 2853748 (N 2828607 (N 2828544 (N 2827708 (nl 2827707 0x20699c196e 0x4359c1a6c) (nl 2827709 0x2359c1a6c 0x20659c196e)) (N 2828549 (nl 2828548 0x68e131a6c 0x23e131a6c) (nl 2828578 0x206e13196e 0x238b3196c))) (N 2829448 (N 2829444 (nl 2828608 0x434b3196c 0x234b3196c) (nl 2829447 0x68e0b1a6c 0x43e0b1a6c)) (N 2829477 (nl 2829449 0x23e0b1a6c 0x206e0b196e) (N 2829478 (L 0x438ab196c) (nl 2829507 0x238ab196c 0x434ab196c))))) (N 2907654 (N 2880658 (N 2854646 (nl 2854644 0x32d1c346c 0x38d1c326c) (nl 2856444 0x34d1c346c 0x68e0d346c)) (N 2881556 (nl 2881554 0x32d1c346c 0x38d1c326c) (N 2881614 (L 0x34d1c346c) (nl 2907628 0x6869c346c 0x32d1c346c)))) (N 2988838 (N 2907714 (nl 2907656 0x38d1c316c 0x34d1c346c) (nl 2961654 0x6869c346c 0x68e1c166c)) (N 2989644 (nl 2988868 0x2aa5a386c 0x2a65a386c) (N 2989648 (L 0x31d1a386c) (nl 2989649 0x32d1a386c 0x20663a386e))))))) (N 3020308 (N 3016646 (N 2992468 (N 2991447 (N 2989708 (nl 2989707 0x2aa9a386c 0x4a69a386c) (nl 2990548 0x2a69a386c 0x2ad15386c)) (N 2992348 (nl 2991448 0x4ad0d386c 0x2ad0d386c) (nl 2992438 0x32d1a386c 0x2aa5a386c))) (N 2994268 (N 2993368 (nl 2992469 0x2a65a386c 0x20665a386e) (nl 2994238 0x23556386c 0x2394e386c)) (N 2995169 (nl 2995168 0x2354e386c 0x23556386c) (N 2996069 (L 0x205554b86e) (nl 3016644 0x20554cb86e 0x31d1a386c))))) (N 3019348 (N 3018444 (N 3016706 (nl 3016676 0x34d1a386c 0x2ca9a386c) (nl 3017546 0x2c69a386c 0x2cd15386c)) (N 3018446 (nl 3018445 0x68d0d386c 0x4cd0d386c) (N 3019344 (L 0x2cd0d386c) (nl 3019346 0x31d1a386c 0x34d1a386c)))) (N 3019408 (N 3019378 (nl 3019349 0x32d1a386c 0x20663a386e) (nl 3019407 0x2aa9a386c 0x4a69a386c)) (N 3019438 (nl 3019409 0x2a69a386c 0x20669a386e) (N 3019468 (L 0x2aa5a386c) (nl 3019469 0x2a65a386c 0x20665a386e)))))) (N 3072444 (N 3045444 (N 3021208 (N 3020369 (nl 3020368 0x23596386c 0x23556386c) (nl 3021207 0x206555386e 0x4358e386c)) (N 3021239 (nl 3021238 0x2358e386c 0x2394e386c) (N 3021268 (L 0x20694d386e) (nl 3021269 0x2354e386c 0x20654d386e)))) (N 3046469 (N 3046408 (nl 3046348 0x68e0b2a6c 0x2ad1c2a6c) (nl 3046468 0x2359c2c6c 0x2355c2c6c)) (N 3048238 (nl 3047368 0x20655c2a6e 0x2a35362378) (N 3048268 (L 0x2a392e2378) (nl 3048269 0x2a352e2378 0x20646a6a6e))))) (N 3073439 (N 3073349 (N 3073347 (nl 3073344 0x68e0b1a6c 0x68d1c1a6c) (nl 3073348 0x4ad1c1a6c 0x2ad1c1a6c)) (N 3073407 (nl 3073378 0x206d1c1a6e 0x2399c1c6c) (N 3073408 (L 0x4359c1c6c) (nl 3073438 0x2359c1c6c 0x2395c1c6c)))) (N 3074368 (N 3073469 (nl 3073468 0x20695c1a6e 0x2355c1c6c) (nl 3074338 0x20655c1a6e 0x2a39361378)) (N 3075237 (nl 3074369 0x2a35361378 0x2064725a6e) (N 3075238 (L 0x2c392e1378) (nl 3075239 0x2a392e1378 0x20686a5a6e))))))))))
set_option maxRecDepth 200000 in
private def wTree0_3 : WTree := N 4206568 (N 3463949 (N 3408564 (N 3383039 (N 3380809 (N 3380368 (N 3370344 (N 3356844 (N 3353904 (N 3353034 (L 0x29d7d7e78) (nl 3353248 0x29c5f3e78 0x2ac3f3e78)) (N 3354146 (nl 3354144 0x29c9ebe78 0x29c3ebe78) (nl 3355944 0x2cc3ebe78 0x61d0fbe78))) (N 3363148 (N 3359304 (nl 3358434 0x38d193e78 0x38d193e78) (nl 3362934 0x38d18be78 0x38c5a3e78)) (N 3364046 (nl 3364044 0x32d1a3e78 0x38d18be78) (nl 3365844 0x34d1a3e78 0x68e0b3e78)))) (N 3379697 (N 3370378 (N 3370348 (L 0x31d1a3e78) (nl 3370349 0x32d1a3e78 0x2065387e7c)) (N 3370408 (nl 3370407 0x2aa9a3e78 0x4a69a3e78) (nl 3379686 0x2a69a3e78 0x53bf59f778))) (N 3380031 (N 3379708 (nl 3379701 0x23d7f3e78 0x2ad7d7e78) (nl 3379877 0x23d7f3e78 0x2ac5f3e78)) (N 3380158 (nl 3380038 0x2ac5f3e78 0x2ac5f3e78) (nl 3380338 0x2ac5f3e78 0x2395f3e78))))) (N 3380648 (N 3380600 (N 3380589 (N 3380586 (L 0x2355f3e78) (nl 3380588 0x53bd7eb3f8 0x37d7afe78)) (N 3380597 (nl 3380596 0x26d7ebe78 0x25d7ebe78) (nl 3380599 0x23d7ebe78 0x26d7ebe78))) (N 3380609 (N 3380606 (nl 3380604 0x2cd7cfe78 0x29d7cfe78) (nl 3380608 0x25d7ebe78 0x23d7ebe78)) (N 3380629 (nl 3380618 0x48577afe67 0x2fafafe78) (nl 3380638 0x26bdafe78 0x23bdafe78)))) (N 3380669 (N 3380659 (N 3380657 (nl 3380649 0x2f6fafe78 0x647dafe78) (nl 3380658 0x627dafe78 0x467dafe78)) (N 3380667 (nl 3380664 0x267dafe78 0x617dafe78) (nl 3380668 0x437dafe78 0x237dafe78))) (N 3380747 (N 3380698 (nl 3380694 0x2066faf6fc 0x29c9ebe78) (nl 3380699 0x2ac9ebe78 0x2034dafe7c)) (N 3380777 (nl 3380776 0x2ac9ebe78 0x2cc5ebe78) (nl 3380779 0x2ac5ebe78 0x2cc5ebe78)))))) (N 3381557 (N 3380998 (N 3380930 (N 3380839 (N 3380837 (L 0x2c8debe78) (nl 3380838 0x684debe78 0x4c4debe78)) (N 3380901 (nl 3380874 0x2c4debe78 0x29c9ebe78) (nl 3380908 0x2ac9ebe78 0x2ac9ebe78))) (N 3380939 (N 3380936 (nl 3380934 0x2cc5ebe78 0x29c5ebe78) (nl 3380938 0x2cc5ebe78 0x2ac5ebe78)) (N 3380994 (nl 3380968 0x20647afe7c 0x2a8debe78) (nl 3380997 0x684debe78 0x4a4debe78)))) (N 3381148 (N 3381054 (N 3380999 (L 0x2a4debe78) (nl 3381028 0x2034dafe7c 0x2ac9ebe78)) (N 3381114 (nl 3381056 0x29c5ebe78 0x2cc5ebe78) (nl 3381144 0x6159ebe78 0x29c3ebe78))) (N 3381208 (N 3381178 (nl 3381149 0x2ac3ebe78 0x20653afafc) (nl 3381207 0x2399ebe78 0x4359ebe78)) (N 3381268 (nl 3381238 0x2359ebe78 0x2395ebe78) (nl 3381269 0x2355ebe78 0x20647afe7c))))) (N 3382577 (N 3382048 (N 3381679 (N 3381568 (L 0x625f7be78) (nl 3381598 0x235f7be78 0x2ac97be78)) (N 3381838 (nl 3381737 0x2cc57be78 0x684d7be78) (nl 3381898 0x2ac57be78 0x2a4d7be78))) (N 3382467 (N 3382169 (nl 3382168 0x2ac37be78 0x23557be78) (nl 3382457 0x206477b6fc 0x625efbe78)) (N 3382497 (nl 3382468 0x435efbe78 0x235efbe78) (nl 3382498 0x4ac8fbe78 0x2ac8fbe78)))) (N 3382739 (N 3382637 (N 3382579 (nl 3382578 0x68c4fbe78 0x4cc4fbe78) (nl 3382607 0x2cc4fbe78 0x688cfbe78)) (N 3382737 (nl 3382734 0x684cfbe78 0x68c4fbe78) (nl 3382738 0x4ac4fbe78 0x2ac4fbe78))) (N 3382854 (N 3382797 (nl 3382768 0x206c4fb6fc 0x2a8cfbe78) (nl 3382798 0x4a4cfbe78 0x2a4cfbe78)) (N 3382948 (nl 3382947 0x61d0fbe78 0x4ac2fbe78) (nl 3383038 0x2ac2fbe78 0x2394fbe78))))))) (N 3392968 (N 3388168 (N 3386334 (N 3383969 (N 3383754 (N 3383068 (L 0x20686fb6fc) (nl 3383069 0x2354fbe78 0x20646fb6fc)) (N 3383938 (nl 3383848 0x38d193e78 0x38d193e78) (nl 3383968 0x2ab193e78 0x2a7193e78))) (N 3386274 (N 3385431 (nl 3384534 0x2065593e7c 0x38d193e78) (nl 3385438 0x38d193e78 0x38d193e78)) (N 3386308 (nl 3386301 0x38d18be78 0x38d18be78) (nl 3386330 0x38d18be78 0x38d18be78)))) (N 3386398 (N 3386339 (N 3386336 (L 0x38d18be78) (nl 3386338 0x38d18be78 0x38d18be78)) (N 3386394 (nl 3386368 0x205558be7c 0x38998be78) (nl 3386397 0x6859c3e78 0x58598be78))) (N 3388134 (N 3387238 (nl 3386399 0x38598be78 0x206598be7c) (nl 3387298 0x2ad153e78 0x2a4d53e78)) (N 3388138 (nl 3388137 0x68d0d3e78 0x4ad0d3e78) (nl 3388139 0x2ad0d3e78 0x20cc49be7c))))) (N 3391048 (N 3390238 (N 3389034 (N 3388197 (L 0x2a8cd3e78) (nl 3388198 0x4a4cd3e78 0x2a4cd3e78)) (N 3389931 (nl 3389248 0x38c5a3e78 0x32d1a3e78) (nl 3390058 0x38c5a3e78 0x32d1a3e78))) (N 3390954 (N 3390830 (nl 3390268 0x2aa5a3e78 0x2a65a3e78) (nl 3390928 0x38c5a3e78 0x32d1a3e78)) (N 3391014 (nl 3390956 0x38d18be78 0x34d1a3e78) (nl 3391044 0x6869a3e78 0x38d18be78)))) (N 3391948 (N 3391108 (N 3391078 (nl 3391049 0x32d1a3e78 0x206538be7c) (nl 3391107 0x2aa9a3e78 0x4a69a3e78)) (N 3391168 (nl 3391138 0x2a69a3e78 0x2aa5a3e78) (nl 3391169 0x2a65a3e78 0x205558be7c))) (N 3392847 (N 3392069 (nl 3392068 0x32d133e78 0x2a711be78) (nl 3392754 0x203531be7c 0x68e0b3e78)) (N 3392938 (nl 3392848 0x52d0b3e78 0x32d0b3e78) (nl 3392939 0x2ab09be78 0x203929be7c)))))) (N 3407694 (N 3397468 (N 3394678 (N 3393868 (N 3392969 (L 0x2a709be78) (nl 3393838 0x203529be7c 0x2aa5a3e78)) (N 3394648 (nl 3394644 0x2a65a3e78 0x31d1a3e78) (nl 3394649 0x32d1a3e78 0x206538be7c))) (N 3396447 (N 3394708 (nl 3394707 0x2aa9a3e78 0x4a69a3e78) (nl 3395548 0x2a69a3e78 0x2ad153e78)) (N 3397348 (nl 3396448 0x4ad0d3e78 0x2ad0d3e78) (nl 3397438 0x32d1a3e78 0x2aa5a3e78)))) (N 3407596 (N 3399268 (N 3398368 (nl 3397469 0x2a65a3e78 0x2065587e7c) (nl 3399238 0x235563e78 0x2394e3e78)) (N 3400169 (nl 3400168 0x2354e3e78 0x235563e78) (nl 3401069 0x205472be7c 0x20546abe7c))) (N 3407656 (N 3407606 (nl 3407604 0x25d7ebd78 0x29d7cfd78) (nl 3407636 0x25d7ebd78 0x25bdafd78)) (N 3407665 (nl 3407664 0x647dafd78 0x617dafd78) (nl 3407666 0x457dafd78 0x257dafd78))))) (N 3407994 (N 3407900 (N 3407747 (N 3407696 (L 0x29c9ebd78) (nl 3407746 0x2cc9ebd78 0x2cc9ebd78)) (N 3407776 (nl 3407749 0x2ac9ebd78 0x2cc9ebd78) (nl 3407836 0x2cc5ebd78 0x684debd78))) (N 3407909 (N 3407906 (nl 3407904 0x2cc9ebd78 0x29c9ebd78) (nl 3407908 0x2cc9ebd78 0x2ac9ebd78)) (N 3407936 (nl 3407934 0x2034bafd7c 0x29c5ebd78) (nl 3407966 0x2cc5ebd78 0x2c8debd78)))) (N 3408149 (N 3408026 (N 3407996 (nl 3407995 0x684debd78 0x4c4debd78) (nl 3408024 0x2c4debd78 0x29c9ebd78)) (N 3408146 (nl 3408144 0x2cc9ebd78 0x29c3ebd78) (nl 3408148 0x2cc3ebd78 0x2ac3ebd78))) (N 3408207 (N 3408178 (nl 3408176 0x20653af9fc 0x2599ebd78) (nl 3408206 0x2399ebd78 0x2559ebd78)) (N 3408209 (nl 3408208 0x4359ebd78 0x2359ebd78) (nl 3408556 0x2034bafd7c 0x645f7bd78)))))))) (N 3418049 (N 3412401 (N 3409734 (N 3409465 (N 3408894 (N 3408649 (N 3408566 (L 0x615f7bd78) (nl 3408596 0x255f7bd78 0x2cc97bd78)) (N 3408808 (nl 3408736 0x2cc97bd78 0x684d7bd78) (nl 3408836 0x2ac97bd78 0x2cc57bd78))) (N 3409108 (N 3409046 (nl 3408896 0x684d7bd78 0x2c4d7bd78) (nl 3409048 0x2cc37bd78 0x2ac37bd78)) (N 3409456 (nl 3409109 0x23597bd78 0x2034b7b5fc) (nl 3409464 0x645efbd78 0x615efbd78)))) (N 3409549 (N 3409495 (N 3409466 (L 0x455efbd78) (nl 3409494 0x255efbd78 0x68c8fbd78)) (N 3409547 (nl 3409496 0x4cc8fbd78 0x2cc8fbd78) (nl 3409548 0x68c8fbd78 0x4cc8fbd78))) (N 3409704 (N 3409606 (nl 3409576 0x2cc8fbd78 0x68c4fbd78) (nl 3409636 0x688cfbd78 0x684cfbd78)) (N 3409708 (nl 3409707 0x68c8fbd78 0x4ac8fbd78) (nl 3409709 0x2ac8fbd78 0x206c8fb5fc))))) (N 3409978 (N 3409796 (N 3409764 (N 3409735 (L 0x68c4fbd78) (nl 3409736 0x4cc4fbd78 0x2cc4fbd78)) (N 3409794 (nl 3409766 0x688cfbd78 0x2c8cfbd78) (nl 3409795 0x684cfbd78 0x4c4cfbd78))) (N 3409946 (N 3409944 (nl 3409824 0x2c4cfbd78 0x61d0fbd78) (nl 3409945 0x61d0fbd78 0x4cc2fbd78)) (N 3409948 (nl 3409947 0x2cc2fbd78 0x4ac2fbd78) (nl 3409949 0x2ac2fbd78 0x206c2fb5fc)))) (N 3410848 (N 3410009 (N 3410007 (nl 3409979 0x2398fbd78 0x2038afb5fc) (nl 3410008 0x4358fbd78 0x2358fbd78)) (N 3410844 (nl 3410724 0x2034afb5fc 0x38d193d78) (nl 3410846 0x38d193d78 0x38d193d78))) (N 3410908 (N 3410878 (nl 3410849 0x38d193d78 0x2065393d7c) (nl 3410907 0x2ab193d78 0x4a7193d78)) (N 3411504 (nl 3410909 0x2a7193d78 0x206598bd7c) (nl 3412374 0x38d193d78 0x38d193d78)))))) (N 3415134 (N 3413308 (N 3412468 (N 3412434 (N 3412408 (L 0x38d193d78) (nl 3412430 0x38d193d78 0x38d193d78)) (N 3412438 (nl 3412436 0x38d193d78 0x38d193d78) (nl 3412439 0x38d193d78 0x2065593d7c))) (N 3412499 (N 3412497 (nl 3412494 0x389993d78 0x6859c3d78) (nl 3412498 0x585993d78 0x385993d78)) (N 3413304 (nl 3413300 0x2065593d7c 0x38d18bd78) (nl 3413306 0x38d18bd78 0x38d18bd78)))) (N 3414208 (N 3413366 (N 3413334 (nl 3413309 0x38d18bd78 0x206598bd7c) (nl 3413336 0x38d18bd78 0x38d18bd78)) (N 3413395 (nl 3413394 0x38998bd78 0x6859c3d78) (nl 3413396 0x58598bd78 0x38598bd78))) (N 3415104 (N 3414294 (nl 3414236 0x2ad153d78 0x2cd153d78) (nl 3414296 0x685953d78 0x2c4d4bd78)) (N 3415108 (nl 3415107 0x68d0d3d78 0x4ad0d3d78) (nl 3415109 0x2ad0d3d78 0x20ac89bd7c))))) (N 3417056 (N 3415196 (N 3415164 (N 3415135 (L 0x68d0d3d78) (nl 3415136 0x4cd0d3d78 0x2cd0d3d78)) (N 3415194 (nl 3415166 0x6898d3d78 0x2c8ccbd78) (nl 3415195 0x6858d3d78 0x4c4ccbd78))) (N 3416901 (N 3416244 (nl 3416004 0x2c4ccbd78 0x38c9a3d78) (nl 3416246 0x38d193d78 0x34d1a3d78)) (N 3417028 (nl 3416930 0x38c9a3d78 0x38c5a3d78) (nl 3417054 0x32d1a3d78 0x38d193d78)))) (N 3417238 (N 3417149 (N 3417144 (nl 3417114 0x34d1a3d78 0x6869a3d78) (nl 3417148 0x38d193d78 0x32d1a3d78)) (N 3417207 (nl 3417178 0x2065393d7c 0x2aa9a3d78) (nl 3417208 0x4a69a3d78 0x2a69a3d78))) (N 3417926 (N 3417269 (nl 3417268 0x2aa5a3d78 0x2a65a3d78) (nl 3417924 0x2065593d7c 0x38d18bd78)) (N 3418046 (nl 3418044 0x34d1a3d78 0x38d18bd78) (nl 3418048 0x34d1a3d78 0x32d1a3d78))))))) (N 3436576 (N 3421646 (N 3419847 (N 3418946 (N 3418106 (N 3418076 (L 0x206538bd7c) (nl 3418078 0x2ca9a3d78 0x2aa9a3d78)) (N 3418108 (nl 3418107 0x2c69a3d78 0x4a69a3d78) (nl 3418109 0x2a69a3d78 0x206598bd7c))) (N 3419724 (N 3419008 (nl 3418948 0x34d133d78 0x32d133d78) (nl 3419009 0x2a711bd78 0x203591bd7c)) (N 3419845 (nl 3419844 0x68e0b3d78 0x68e0b3d78) (nl 3419846 0x54d0b3d78 0x34d0b3d78)))) (N 3419909 (N 3419878 (N 3419848 (L 0x52d0b3d78) (nl 3419849 0x32d0b3d78 0x203d09bd7c)) (N 3419907 (nl 3419879 0x2ab09bd78 0x203989bd7c) (nl 3419908 0x4a709bd78 0x2a709bd78))) (N 3420778 (N 3420748 (nl 3420744 0x203589bd7c 0x31d1a3d78) (nl 3420749 0x32d1a3d78 0x2065393d7c)) (N 3420808 (nl 3420807 0x2aa9a3d78 0x4a69a3d78) (nl 3421644 0x2a69a3d78 0x31d1a3d78))))) (N 3424438 (N 3424344 (N 3422546 (N 3421676 (L 0x34d1a3d78) (nl 3421706 0x2ca9a3d78 0x2c69a3d78)) (N 3423445 (nl 3423444 0x2cd153d78 0x68d0d3d78) (nl 3423446 0x4cd0d3d78 0x2cd0d3d78))) (N 3424378 (N 3424348 (nl 3424346 0x31d1a3d78 0x34d1a3d78) (nl 3424349 0x32d1a3d78 0x2065387d7c)) (N 3424408 (nl 3424407 0x2aa9a3d78 0x4a69a3d78) (nl 3424409 0x2a69a3d78 0x2065987d7c)))) (N 3426238 (N 3425368 (N 3424469 (nl 3424468 0x2aa5a3d78 0x2a65a3d78) (nl 3425308 0x2065587d7c 0x235963d78)) (N 3426207 (nl 3425369 0x235563d78 0x2064733d7c) (nl 3426208 0x4358e3d78 0x2358e3d78))) (N 3436108 (N 3426268 (nl 3426239 0x2394e3d78 0x20686b3d7c) (nl 3426269 0x2354e3d78 0x20646b3d7c)) (N 3436494 (nl 3436464 0x234b3ef78 0xe15ede77c) (nl 3436547 0x70c8bef78 0x62e0bef78)))))) (N 3446844 (N 3440308 (N 3436949 (N 3436736 (N 3436708 (L 0x64e0bef78) (nl 3436734 0x23c8bef78 0x70c4bef78)) (N 3436944 (nl 3436794 0x25c4bef78 0x704cbef78) (nl 3436948 0x61e0bef78 0x23e0bef78))) (N 3437848 (N 3437007 (nl 3436978 0x206c2bef7c 0x238abef78) (nl 3437008 0x434abef78 0x234abef78)) (N 3439438 (nl 3437908 0x2ae192f78 0x235992f78) (nl 3439498 0x2ac5c2f78 0x2a4dc2f78)))) (N 3444148 (N 3442108 (N 3440394 (nl 3440336 0x2ac9c2f78 0x2cc5c2f78) (nl 3440396 0x684dc2f78 0x2c4dc2f78)) (N 3442136 (nl 3442134 0x2ac89af78 0x70d09af78) (nl 3442194 0x2cc49af78 0x70589af78))) (N 3445048 (N 3444269 (nl 3444268 0x2ae192f78 0x235592f78) (nl 3445046 0x2065592f7c 0x2ce18af78)) (N 3445109 (nl 3445108 0x2ae18af78 0x23598af78) (nl 3446008 0x206598af7c 0x23591af78))))) (N 3453268 (N 3448646 (N 3446878 (N 3446848 (L 0x68e09af78) (nl 3446849 0x2ae09af78 0x203d09af7c)) (N 3446908 (nl 3446907 0x23989af78 0x43589af78) (nl 3447748 0x23589af78 0x2ac3c2f78))) (N 3451468 (N 3451348 (nl 3450444 0x2cc3c2f78 0x61e0b2f78) (nl 3451408 0x2ac3c2f78 0x2359c2f78)) (N 3452368 (nl 3451469 0x2355c2f78 0x2065586f7c) (nl 3453238 0x523531af78 0x523929af78)))) (N 3463734 (N 3463547 (N 3463464 (nl 3453269 0x523529af78 0x20646b2f7c) (nl 3463494 0x5c35edd77c 0x70c8bdf78)) (N 3463707 (nl 3463576 0x62e0bdf78 0x64e0bdf78) (nl 3463708 0x43c8bdf78 0x23c8bdf78))) (N 3463794 (N 3463736 (nl 3463735 0x70c4bdf78 0x45c4bdf78) (nl 3463764 0x25c4bdf78 0x708cbdf78)) (N 3463947 (nl 3463944 0x704cbdf78 0x61e0bdf78) (nl 3463948 0x43e0bdf78 0x23e0bdf78))))))))) (N 3635877 (N 3526044 (N 3472944 (N 3468208 (N 3466468 (N 3464849 (N 3464007 (N 3463977 (L 0x206c2bdf7c) (nl 3463978 0x438abdf78 0x238abdf78)) (N 3464847 (nl 3464844 0x434abdf78 0x68e191f78) (nl 3464848 0x4ae191f78 0x2ae191f78))) (N 3466434 (N 3464907 (nl 3464878 0x206d191f7c 0x239991f78) (nl 3464908 0x435991f78 0x235991f78)) (N 3466438 (nl 3466437 0x68c5c1f78 0x4ac5c1f78) (nl 3466439 0x2ac5c1f78 0x20cc591f7c)))) (N 3467334 (N 3467304 (N 3466497 (L 0x2a8dc1f78) (nl 3466498 0x4a4dc1f78 0x2a4dc1f78)) (N 3467308 (nl 3467307 0x68c9c1f78 0x4ac9c1f78) (nl 3467309 0x2ac9c1f78 0x20cc989f7c))) (N 3467366 (N 3467336 (nl 3467335 0x68c5c1f78 0x4cc5c1f78) (nl 3467364 0x2cc5c1f78 0x688dc1f78)) (N 3467395 (nl 3467394 0x2c8dc1f78 0x684dc1f78) (nl 3467396 0x4c4dc1f78 0x2c4dc1f78))))) (N 3471238 (N 3469135 (N 3468294 (N 3468234 (L 0x2ac919f78) (nl 3468236 0x70d119f78 0x2cc519f78)) (N 3469108 (nl 3469107 0x705919f78 0x4ac899f78) (nl 3469134 0x2ac899f78 0x70d099f78))) (N 3470244 (N 3469164 (nl 3469136 0x4cc499f78 0x2cc499f78) (nl 3469194 0x709899f78 0x705899f78)) (N 3471147 (nl 3471054 0x68e191f78 0x68e191f78) (nl 3471148 0x4ae191f78 0x2ae191f78)))) (N 3472047 (N 3471924 (N 3471268 (nl 3471239 0x239591f78 0x2069591f7c) (nl 3471269 0x235591f78 0x2065591f7c)) (N 3472045 (nl 3472044 0x68e189f78 0x68e189f78) (nl 3472046 0x4ce189f78 0x2ce189f78))) (N 3472079 (N 3472049 (nl 3472048 0x4ae189f78 0x2ae189f78) (nl 3472078 0x206d189f7c 0x239989f78)) (N 3472108 (nl 3472107 0x2069989f7c 0x435989f78) (nl 3472109 0x235989f78 0x2065989f7c)))))) (N 3478469 (N 3475644 (N 3473847 (N 3472978 (N 3472948 (L 0x68e119f78) (nl 3472949 0x2ae119f78 0x203d119f7c)) (N 3473008 (nl 3473007 0x239919f78 0x435919f78) (nl 3473844 0x235919f78 0x68e099f78))) (N 3473878 (N 3473849 (nl 3473848 0x4ae099f78 0x2ae099f78) (nl 3473877 0x203d099f7c 0x439899f78)) (N 3474747 (nl 3473907 0x239899f78 0x435899f78) (nl 3474748 0x4ac3c1f78 0x2ac3c1f78)))) (N 3478348 (N 3476544 (N 3475645 (L 0x61d1c1f78) (nl 3475646 0x4cc3c1f78 0x2cc3c1f78)) (N 3478344 (nl 3477444 0x61e131f78 0x61e0b1f78) (nl 3478347 0x61d1c1f78 0x4ac3c1f78))) (N 3478408 (N 3478378 (nl 3478349 0x2ac3c1f78 0x206c3a1f7c) (nl 3478407 0x2399c1f78 0x4359c1f78)) (N 3478439 (nl 3478438 0x2359c1f78 0x2395c1f78) (nl 3478468 0x2069585f7c 0x2355c1f78))))) (N 3505348 (N 3497244 (N 3479369 (N 3479338 (L 0x2065585f7c) (nl 3479368 0x5239319f78 0x5235319f78)) (N 3480238 (nl 3480237 0x2064731f7c 0x5439299f78) (nl 3480239 0x5239299f78 0x20686b1f7c))) (N 3502644 (N 3498924 (nl 3498054 0x38e1a3278 0x38e1a3278) (nl 3501748 0x38e1a3278 0x38d1c3278)) (N 3504444 (nl 3502646 0x38d1c3278 0x38d1c3278) (nl 3505344 0x68e0e3278 0x38d1c3278)))) (N 3506368 (N 3505408 (N 3505378 (nl 3505349 0x38d1c3278 0x20671a327c) (nl 3505407 0x2ab1c3278 0x4a71c3278)) (N 3505468 (nl 3505438 0x2a71c3278 0x2ab1c3278) (nl 3505469 0x2a71c3278 0x20c65a327c))) (N 3507268 (N 3507238 (nl 3506369 0x235563278 0x206556327c) (nl 3507239 0x2394e3278 0x20694e327c)) (N 3524934 (nl 3507269 0x2354e3278 0x20654e327c) (nl 3525148 0x38c5a3878 0x32d1a3878))))))) (N 3580108 (N 3554939 (N 3553048 (N 3552238 (N 3551034 (N 3526046 (L 0x38d18b878) (nl 3527844 0x34d1a3878 0x68e0b3878)) (N 3551931 (nl 3551248 0x38c5a3878 0x32d1a3878) (nl 3552058 0x38c5a3878 0x32d1a3878))) (N 3552954 (N 3552830 (nl 3552268 0x2aa5a3878 0x2a65a3878) (nl 3552928 0x38c5a3878 0x32d1a3878)) (N 3553014 (nl 3552956 0x38d18b878 0x34d1a3878) (nl 3553044 0x6869a3878 0x38d18b878)))) (N 3553169 (N 3553107 (N 3553049 (L 0x32d1a3878) (nl 3553078 0x20c718b27c 0x2aa9a3878)) (N 3553138 (nl 3553108 0x4a69a3878 0x2a69a3878) (nl 3553168 0x2aa5a3878 0x2a65a3878))) (N 3554754 (N 3554068 (nl 3553948 0x20c65a327c 0x32d133878) (nl 3554069 0x2a711b878 0x206712b27c)) (N 3554848 (nl 3554847 0x68e0b3878 0x52d0b3878) (nl 3554938 0x32d0b3878 0x2ab09b878))))) (N 3579178 (N 3578930 (N 3578004 (N 3554968 (L 0x206b0ab27c) (nl 3554969 0x2a709b878 0x20670ab27c)) (N 3578246 (nl 3578244 0x38c9a3878 0x38d193878) (nl 3578901 0x34d1a3878 0x38c9a3878))) (N 3579114 (N 3579054 (nl 3579028 0x38c5a3878 0x32d1a3878) (nl 3579056 0x38d193878 0x34d1a3878)) (N 3579148 (nl 3579144 0x6869a3878 0x38d193878) (nl 3579149 0x32d1a3878 0x20c719317c)))) (N 3580044 (N 3579268 (N 3579208 (nl 3579207 0x2aa9a3878 0x4a69a3878) (nl 3579238 0x2a69a3878 0x2aa5a3878)) (N 3579924 (nl 3579269 0x2a65a3878 0x20c65a317c) (nl 3579926 0x38d18b878 0x34d1a3878))) (N 3580076 (N 3580048 (nl 3580046 0x38d18b878 0x34d1a3878) (nl 3580049 0x32d1a3878 0x20c718b17c)) (N 3580106 (nl 3580078 0x2ca9a3878 0x2aa9a3878) (nl 3580107 0x2c69a3878 0x4a69a3878)))))) (N 3608908 (N 3581907 (N 3581844 (N 3580948 (N 3580109 (L 0x2a69a3878) (nl 3580946 0x20c69a317c 0x34d133878)) (N 3581009 (nl 3581008 0x32d133878 0x2a711b878) (nl 3581724 0x206713317c 0x68e0b3878))) (N 3581848 (N 3581846 (nl 3581845 0x68e0b3878 0x54d0b3878) (nl 3581847 0x34d0b3878 0x52d0b3878)) (N 3581878 (nl 3581849 0x32d0b3878 0x206d0b387c) (nl 3581879 0x2ab09b878 0x206b0b317c)))) (N 3607108 (N 3606268 (N 3581909 (nl 3581908 0x4a709b878 0x2a709b878) (nl 3606148 0x20670b317c 0x2ae1a2a78)) (N 3607046 (nl 3606269 0x2355a2a78 0x20655a2a7c) (nl 3607048 0x2ce1a2a78 0x2ae1a2a78))) (N 3608848 (N 3608008 (nl 3607109 0x2359a2a78 0x20659a297c) (nl 3608844 0x235916978 0x68e0b2a78)) (N 3608878 (nl 3608849 0x2ae09aa78 0x206d0aaa7c) (nl 3608907 0x239896978 0x435896978))))) (N 3634049 (N 3633268 (N 3633147 (N 3632244 (L 0x235896978) (nl 3633054 0x68e1a1a78 0x68e1a1a78)) (N 3633238 (nl 3633148 0x4ae1a1a78 0x2ae1a1a78) (nl 3633239 0x2395a1a78 0x20695a1a7c))) (N 3634045 (N 3633924 (nl 3633269 0x2355a1a78 0x20655a1a7c) (nl 3634044 0x68e1a1a78 0x68e1a1a78)) (N 3634047 (nl 3634046 0x4ce1a1a78 0x2ce1a1a78) (nl 3634048 0x4ae1a1a78 0x2ae1a1a78)))) (N 3634949 (N 3634108 (N 3634079 (nl 3634078 0x20cd189a7c 0x2399a1a78) (nl 3634107 0x20699a197c 0x4359a1a78)) (N 3634944 (nl 3634109 0x2359a1a78 0x20659a197c) (nl 3634948 0x68e131a78 0x2ae119a78))) (N 3635844 (N 3635007 (nl 3634978 0x206d129a7c 0x239915978) (nl 3635008 0x435915978 0x235915978)) (N 3635848 (nl 3635847 0x68e0b1a78 0x4ae099a78) (nl 3635849 0x2ae099a78 0x206d0a9a7c)))))))) (N 3829349 (N 3721378 (N 3694348 (N 3687954 (N 3667344 (N 3660148 (N 3635878 (L 0x439895978) (nl 3635907 0x239895978 0x435895978)) (N 3661046 (nl 3661044 0x32e1a3478 0x38e18b478) (nl 3662844 0x34e1a3478 0x70e0b3478))) (N 3667407 (N 3667349 (nl 3667348 0x38d1c3278 0x32d1c3478) (nl 3667378 0x20671a327c 0x2aa9c3478)) (N 3687058 (nl 3667408 0x4a69c3478 0x2a69c3478) (nl 3687928 0x32e1a3478 0x32e1a3478)))) (N 3691648 (N 3689754 (N 3687956 (L 0x38e18b478) (nl 3688014 0x34e1a3478 0x7069a3478)) (N 3690868 (nl 3690838 0x70e0b3478 0x2aa5c3478) (nl 3691644 0x2a65c3478 0x38d1c3278))) (N 3691708 (N 3691678 (nl 3691649 0x32d1c3478 0x20671a327c) (nl 3691707 0x2aa9c3478 0x4a69c3478)) (N 3693447 (nl 3692548 0x2a69c3478 0x2ae153478) (nl 3693448 0x4ae0d3478 0x2ae0d3478))))) (N 3717749 (N 3697168 (N 3694469 (N 3694438 (L 0x32d1c3478) (nl 3694468 0x2aa5c3478 0x2a65c3478)) (N 3696238 (nl 3695368 0x20c65a327c 0x235553478) (nl 3696268 0x2394d3478 0x2354d3478))) (N 3714926 (N 3698069 (nl 3697169 0x23534b478 0x205554b47c) (nl 3714924 0x20554cb47c 0x38e18b478)) (N 3717744 (nl 3716724 0x34e1a3478 0x70e0b3478) (nl 3717748 0x38d1c3178 0x32d1c3478)))) (N 3719546 (N 3718644 (N 3717807 (nl 3717778 0x20671a317c 0x2aa9c3478) (nl 3717808 0x4a69c3478 0x2a69c3478)) (N 3718676 (nl 3718646 0x38d1c3178 0x34d1c3478) (nl 3718706 0x2ca9c3478 0x2c69c3478))) (N 3721344 (N 3720445 (nl 3720444 0x2ce153478 0x68e0d3478) (nl 3720446 0x4ce0d3478 0x2ce0d3478)) (N 3721348 (nl 3721346 0x38d1c3178 0x34d1c3478) (nl 3721349 0x32d1c3478 0x20671a317c)))))) (N 3772646 (N 3723269 (N 3722308 (N 3721409 (N 3721407 (L 0x2aa9c3478) (nl 3721408 0x4a69c3478 0x2a69c3478)) (N 3721468 (nl 3721438 0x20c69a317c 0x2aa5c3478) (nl 3721469 0x2a65c3478 0x20c65a317c))) (N 3723208 (N 3722369 (nl 3722368 0x235953478 0x235553478) (nl 3723207 0x206555347c 0x4358d3478)) (N 3723239 (nl 3723238 0x2358d3478 0x2394d3478) (nl 3723268 0x20694d347c 0x2354d3478)))) (N 3749368 (N 3748348 (N 3745646 (nl 3744748 0x20654d347c 0x32d1c2678) (nl 3747444 0x34d1c2678 0x68e0d2678)) (N 3748468 (nl 3748408 0x32d1c2678 0x2a71c2378) (nl 3748469 0x2a71c2378 0x20665a267c))) (N 3771747 (N 3750268 (nl 3750238 0x235362378 0x2392e2378) (nl 3750269 0x2352e2378 0x20352e237c)) (N 3772644 (nl 3771748 0x52d1c1678 0x32d1c1678) (nl 3772645 0x68e1c1678 0x54d1c1678))))) (N 3776368 (N 3775378 (N 3775344 (N 3773544 (L 0x34d1c1678) (nl 3774444 0x68e151678 0x68e0d1678)) (N 3775348 (nl 3775347 0x68e1c1678 0x52d1c1678) (nl 3775349 0x32d1c1678 0x206d1c167c))) (N 3775439 (N 3775408 (nl 3775407 0x2ab1c1378 0x4a71c1378) (nl 3775438 0x2a71c1378 0x2ab1c1378)) (N 3775469 (nl 3775468 0x206a5a167c 0x2a71c1378) (nl 3776338 0x20665a167c 0x239361378)))) (N 3802468 (N 3777239 (N 3777237 (nl 3776369 0x235361378 0x203536137c) (nl 3777238 0x4392e1378 0x2392e1378)) (N 3802348 (nl 3799644 0x20392e137c 0x31d1a3878) (nl 3802438 0x32d1a3878 0x2aa5a3878))) (N 3804268 (N 3803368 (nl 3802469 0x2a65a3878 0x20665a347c) (nl 3804238 0x235563878 0x2394e3878)) (N 3829346 (nl 3829344 0x2354e3878 0x31d1a3878) (nl 3829348 0x34d1a3878 0x32d1a3878))))))) (N 4190878 (N 3912268 (N 3883407 (N 3831208 (N 3829408 (N 3829378 (L 0x20663a347c) (nl 3829407 0x2aa9a3878 0x4a69a3878)) (N 3830308 (nl 3829409 0x2a69a3878 0x20669a347c) (nl 3831207 0x235963878 0x4358e3878))) (N 3883347 (N 3856408 (nl 3856348 0x2358e3878 0x2ad1c2a78) (nl 3883344 0x2359c2c78 0x68d1c1a78)) (N 3883349 (nl 3883348 0x4ad1c1a78 0x2ad1c1a78) (nl 3883378 0x206d1a1a7c 0x2399c1c78)))) (N 3910408 (N 3910348 (N 3883408 (L 0x4359c1c78) (nl 3910344 0x2359c1c78 0x31d1a3878)) (N 3910378 (nl 3910349 0x32d1a3878 0x20663a347c) (nl 3910407 0x2aa9a3878 0x4a69a3878))) (N 3911368 (N 3910468 (nl 3910438 0x2a69a3878 0x2aa5a3878) (nl 3910469 0x2a65a3878 0x20665a347c)) (N 3912238 (nl 3911369 0x235563878 0x206555347c) (nl 3912239 0x2394e3878 0x20694d347c))))) (N 4190586 (N 3939268 (N 3913169 (N 3912269 (L 0x2354e3878) (nl 3913168 0x20654d347c 0x235563878)) (N 3938368 (nl 3914069 0x205554b47c 0x20554cb47c) (nl 3939238 0x529710e378 0x529b08e378))) (N 3966238 (N 3941069 (nl 3940168 0x529708e378 0x5235362378) (nl 3966237 0x20546aac7c 0x549b08d378)) (N 3967168 (nl 3967138 0x529b08d378 0x5239361378) (nl 3967169 0x5235361378 0x2054729c7c)))) (N 4190638 (N 4190603 (N 4190595 (nl 4190588 0x53bd7e73e6 0x37d7afe78) (nl 4190601 0x26d7ebe78 0x2ad7cfe78)) (N 4190608 (nl 4190604 0x26d7ebe78 0x29d7cfe78) (nl 4190609 0x23d7ebe78 0x70577eb3ee))) (N 4190691 (N 4190667 (nl 4190661 0x23bdafe78 0x627dafe78) (nl 4190668 0x437dafe78 0x237dafe78)) (N 4190775 (nl 4190717 0x2ac9ebe78 0x2ac9ebe78) (nl 4190871 0x2cc5ebe78 0x2ac9ebe78)))))) (N 4196333 (N 4191269 (N 4191058 (N 4190991 (N 4190931 (L 0x2ac9ebe78) (nl 4190933 0x2ac5ebe78 0x2cc5ebe78)) (N 4191053 (nl 4191051 0x684debe78 0x2ac5ebe78) (nl 4191054 0x2cc5ebe78 0x29c5ebe78))) (N 4191118 (N 4191088 (nl 4191059 0x2ac5ebe78 0x20655afafc) (nl 4191117 0x2399ebe78 0x4359ebe78)) (N 4191238 (nl 4191148 0x2359ebe78 0x2ac3ebe78) (nl 4191268 0x2395ebe78 0x2355ebe78)))) (N 4193068 (N 4192851 (N 4192168 (nl 4191958 0x20647afe7c 0x2ac57be78) (nl 4192731 0x23557be78 0x68c4fbe78)) (N 4192858 (nl 4192857 0x62d0fbe78 0x4ac4fbe78) (nl 4193038 0x2ac4fbe78 0x2394fbe78))) (N 4194538 (N 4193758 (nl 4193751 0x2354fbe78 0x38d193e78) (nl 4194531 0x38d193e78 0x38d193e78)) (N 4196278 (nl 4196271 0x38d193e78 0x38d18be78) (nl 4196331 0x38d18be78 0x38d18be78))))) (N 4201858 (N 4200951 (N 4199031 (N 4196391 (L 0x38d18be78) (nl 4198131 0x6859c3e78 0x68d0d3e78)) (N 4199338 (nl 4199158 0x38c5a3e78 0x32d1a3e78) (nl 4199368 0x2aa5a3e78 0x2a65a3e78))) (N 4200959 (N 4200954 (nl 4200953 0x38d18be78 0x34d1a3e78) (nl 4200958 0x38d18be78 0x32d1a3e78)) (N 4201017 (nl 4200988 0x205558be7c 0x2aa9a3e78) (nl 4201018 0x4a69a3e78 0x2a69a3e78)))) (N 4204617 (N 4204554 (N 4202757 (nl 4202751 0x32d133e78 0x68e0b3e78) (nl 4202758 0x52d0b3e78 0x32d0b3e78)) (N 4204559 (nl 4204558 0x31d1a3e78 0x32d1a3e78) (nl 4204588 0x205558be7c 0x2aa9a3e78))) (N 4204768 (N 4204648 (nl 4204618 0x4a69a3e78 0x2a69a3e78) (nl 4204738 0x32d1a3e78 0x2aa5a3e78)) (N 4205668 (nl 4204769 0x2a65a3e78 0x205558be7c) (nl 4206538 0x235563e78 0x2394e3e78)))))))))) (N 4280338 (N 4227058 (N 4219635 (N 4218056 (N 4217669 (N 4217618 (N 4217595 (N 4210168 (N 4207438 (L 0x2354e3e78) (nl 4207468 0x2aa5a3e78 0x2a65a3e78)) (N 4211069 (nl 4210169 0x235563e78 0x205472be7c) (nl 4217588 0x20546abe7c 0x37d7afd78))) (N 4217604 (N 4217601 (nl 4217600 0x26d7ebd78 0x2cd7cfd78) (nl 4217603 0x2ad7cfd78 0x26d7ebd78)) (N 4217608 (nl 4217606 0x29d7cfd78 0x25d7ebd78) (nl 4217609 0x23d7ebd78 0x70577afd67)))) (N 4217661 (N 4217638 (N 4217633 (L 0x2fafafd78) (nl 4217636 0x26bdafd78 0x25bdafd78)) (N 4217655 (nl 4217648 0x23bdafd78 0x2f6fafd78) (nl 4217660 0x647dafd78 0x647dafd78))) (N 4217665 (N 4217663 (nl 4217662 0x627dafd78 0x467dafd78) (nl 4217664 0x267dafd78 0x617dafd78)) (N 4217667 (nl 4217666 0x457dafd78 0x257dafd78) (nl 4217668 0x437dafd78 0x237dafd78))))) (N 4217901 (N 4217745 (N 4217693 (N 4217690 (L 0x2056faf5fc) (nl 4217691 0x2cc9ebd78 0x2ac9ebd78)) (N 4217717 (nl 4217716 0x2cc9ebd78 0x2cc9ebd78) (nl 4217719 0x2ac9ebd78 0x2cc9ebd78))) (N 4217874 (N 4217835 (nl 4217775 0x2cc9ebd78 0x2cc5ebd78) (nl 4217870 0x684debd78 0x2cc9ebd78)) (N 4217878 (nl 4217876 0x29c9ebd78 0x2cc9ebd78) (nl 4217879 0x2ac9ebd78 0x2034dafd7c)))) (N 4217992 (N 4217933 (N 4217930 (nl 4217903 0x2ac9ebd78 0x2cc9ebd78) (nl 4217931 0x2cc5ebd78 0x2ac5ebd78)) (N 4217990 (nl 4217963 0x2cc5ebd78 0x2c8debd78) (nl 4217991 0x684debd78 0x684debd78))) (N 4218024 (N 4218021 (nl 4217993 0x4c4debd78 0x2c4debd78) (nl 4218023 0x2ac9ebd78 0x2cc9ebd78)) (N 4218029 (nl 4218028 0x29c9ebd78 0x2ac9ebd78) (nl 4218054 0x20659af9fc 0x29c5ebd78)))))) (N 4218735 (N 4218178 (N 4218116 (N 4218086 (N 4218058 (L 0x2cc5ebd78) (nl 4218059 0x2ac5ebd78 0x20555af9fc)) (N 4218114 (nl 4218088 0x2599ebd78 0x2399ebd78) (nl 4218115 0x6159ebd78 0x4559ebd78))) (N 4218144 (N 4218118 (nl 4218117 0x2559ebd78 0x4359ebd78) (nl 4218119 0x2359ebd78 0x2034dafd7c)) (N 4218148 (nl 4218146 0x29c3ebd78 0x2cc3ebd78) (nl 4218149 0x2ac3ebd78 0x20653af9fc)))) (N 4218555 (N 4218209 (N 4218207 (L 0x2399ebd78) (nl 4218208 0x4359ebd78 0x2359ebd78)) (N 4218268 (nl 4218238 0x2034bafd7c 0x2395ebd78) (nl 4218269 0x2355ebd78 0x20647afd7c))) (N 4218568 (N 4218563 (nl 4218561 0x645f7bd78 0x625f7bd78) (nl 4218564 0x265f7bd78 0x615f7bd78)) (N 4218593 (nl 4218569 0x235f7bd78 0x7035f5fcee) (nl 4218619 0x2cc97bd78 0x2cc97bd78))))) (N 4219455 (N 4218958 (N 4218891 (N 4218778 (L 0x684d7bd78) (nl 4218833 0x2ac97bd78 0x2cc57bd78)) (N 4218928 (nl 4218893 0x684d7bd78 0x2c4d7bd78) (nl 4218956 0x2ac97bd78 0x2cc57bd78))) (N 4219048 (N 4219018 (nl 4219014 0x2ac57bd78 0x61597bd78) (nl 4219019 0x23597bd78 0x2034d7b5fc)) (N 4219168 (nl 4219108 0x2ac37bd78 0x23597bd78) (nl 4219169 0x23557bd78 0x206477b5fc)))) (N 4219491 (N 4219464 (N 4219462 (nl 4219461 0x645efbd78 0x625efbd78) (nl 4219463 0x465efbd78 0x265efbd78)) (N 4219468 (nl 4219467 0x615efbd78 0x435efbd78) (nl 4219469 0x235efbd78 0x7035edfcee))) (N 4219518 (N 4219493 (nl 4219492 0x68c8fbd78 0x4cc8fbd78) (nl 4219517 0x2cc8fbd78 0x68c8fbd78)) (N 4219575 (nl 4219519 0x4cc8fbd78 0x2cc8fbd78) (nl 4219605 0x68c4fbd78 0x688cfbd78))))))) (N 4221568 (N 4219919 (N 4219821 (N 4219731 (N 4219678 (N 4219674 (L 0x684cfbd78) (nl 4219677 0x68c8fbd78 0x4ac8fbd78)) (N 4219701 (nl 4219679 0x2ac8fbd78 0x206c8fb5fc) (nl 4219730 0x68c8fbd78 0x68c4fbd78))) (N 4219763 (N 4219733 (nl 4219732 0x68c4fbd78 0x4cc4fbd78) (nl 4219761 0x2cc4fbd78 0x688cfbd78)) (N 4219792 (nl 4219791 0x2c8cfbd78 0x684cfbd78) (nl 4219793 0x4c4cfbd78 0x2c4cfbd78)))) (N 4219858 (N 4219854 (N 4219827 (L 0x62d0fbd78) (nl 4219828 0x4ac8fbd78 0x2ac8fbd78)) (N 4219856 (nl 4219855 0x61d0fbd78 0x4cc4fbd78) (nl 4219857 0x2cc4fbd78 0x4ac4fbd78))) (N 4219889 (N 4219884 (nl 4219859 0x2ac4fbd78 0x206c4fb5fc) (nl 4219888 0x6198fbd78 0x2398fbd78)) (N 4219917 (nl 4219914 0x2038cfb5fc 0x6158fbd78) (nl 4219918 0x4358fbd78 0x2358fbd78))))) (N 4220756 (N 4220008 (N 4219948 (N 4219944 (L 0x2034cfb5fc) (nl 4219947 0x61d0fbd78 0x4ac2fbd78)) (N 4219978 (nl 4219949 0x2ac2fbd78 0x206c2fb5fc) (nl 4220007 0x2398fbd78 0x4358fbd78))) (N 4220069 (N 4220039 (nl 4220038 0x2358fbd78 0x2394fbd78) (nl 4220068 0x20686fb5fc 0x2354fbd78)) (N 4220728 (nl 4220721 0x20646fb5fc 0x38d193d78) (nl 4220754 0x38d193d78 0x38d193d78)))) (N 4221474 (N 4220814 (N 4220759 (nl 4220758 0x38d193d78 0x38d193d78) (nl 4220788 0x2065593d7c 0x2ab193d78)) (N 4220818 (nl 4220817 0x687193d78 0x4a7193d78) (nl 4220819 0x2a7193d78 0x206598bd7c))) (N 4221534 (N 4221508 (nl 4221501 0x38d193d78 0x38d193d78) (nl 4221530 0x38d193d78 0x38d193d78)) (N 4221538 (nl 4221536 0x38d193d78 0x38d193d78) (nl 4221539 0x38d193d78 0x2065593d7c)))))) (N 4225078 (N 4223301 (N 4222431 (N 4221598 (N 4221594 (L 0x389993d78) (nl 4221597 0x6859c3d78 0x585993d78)) (N 4222371 (nl 4221599 0x385993d78 0x2065593d7c) (nl 4222378 0x38d193d78 0x38d193d78))) (N 4223274 (N 4222491 (nl 4222433 0x38d193d78 0x38d193d78) (nl 4223270 0x6859c3d78 0x38d18bd78)) (N 4223278 (nl 4223276 0x38d18bd78 0x38d18bd78) (nl 4223279 0x38d18bd78 0x206598bd7c)))) (N 4223392 (N 4223333 (N 4223330 (nl 4223303 0x38d18bd78 0x38d18bd78) (nl 4223331 0x38d18bd78 0x38d18bd78)) (N 4223390 (nl 4223363 0x38d18bd78 0x38998bd78) (nl 4223391 0x6859c3d78 0x6859c3d78))) (N 4224291 (N 4224178 (nl 4223393 0x58598bd78 0x38598bd78) (nl 4224233 0x2ad153d78 0x2cd153d78)) (N 4225074 (nl 4224293 0x685953d78 0x2c4d4bd78) (nl 4225077 0x68d0d3d78 0x4ad0d3d78))))) (N 4226128 (N 4225161 (N 4225130 (N 4225079 (L 0x2ad0d3d78) (nl 4225101 0x20ac89bd7c 0x68d0d3d78)) (N 4225132 (nl 4225131 0x68d0d3d78 0x68d0d3d78) (nl 4225133 0x4cd0d3d78 0x2cd0d3d78))) (N 4225193 (N 4225191 (nl 4225163 0x6898d3d78 0x2c8ccbd78) (nl 4225192 0x6858d3d78 0x4c4ccbd78)) (N 4226001 (nl 4225974 0x2c4ccbd78 0x38c9a3d78) (nl 4226030 0x38c9a3d78 0x38c5a3d78)))) (N 4226307 (N 4226244 (N 4226156 (nl 4226154 0x32d1a3d78 0x38d193d78) (nl 4226214 0x34d1a3d78 0x6869a3d78)) (N 4226249 (nl 4226248 0x38d193d78 0x32d1a3d78) (nl 4226278 0x2065393d7c 0x2aa9a3d78))) (N 4226369 (N 4226338 (nl 4226308 0x4a69a3d78 0x2a69a3d78) (nl 4226368 0x2aa5a3d78 0x2a65a3d78)) (N 4227053 (nl 4227051 0x2065593d7c 0x38d193d78) (nl 4227054 0x34d1a3d78 0x38d193d78)))))))) (N 4246917 (N 4231646 (N 4229728 (N 4227988 (N 4227924 (N 4227117 (N 4227059 (L 0x32d1a3d78) (nl 4227088 0x2065593d7c 0x2aa9a3d78)) (N 4227921 (nl 4227118 0x4a69a3d78 0x2a69a3d78) (nl 4227923 0x38d18bd78 0x34d1a3d78))) (N 4227956 (N 4227929 (nl 4227928 0x38d18bd78 0x32d1a3d78) (nl 4227954 0x206598bd7c 0x38d18bd78)) (N 4227959 (nl 4227958 0x34d1a3d78 0x32d1a3d78) (nl 4227986 0x205558bd7c 0x2ca9a3d78)))) (N 4228828 (N 4228016 (N 4228014 (L 0x2aa9a3d78) (nl 4228015 0x6869a3d78 0x4c69a3d78)) (N 4228018 (nl 4228017 0x2c69a3d78 0x4a69a3d78) (nl 4228019 0x2a69a3d78 0x206598bd7c))) (N 4228918 (N 4228858 (nl 4228856 0x32d133d78 0x34d133d78) (nl 4228914 0x32d133d78 0x686933d78)) (N 4229721 (nl 4228919 0x2a711bd78 0x203591bd7c) (nl 4229727 0x68e0b3d78 0x52d0b3d78))))) (N 4230658 (N 4229784 (N 4229756 (N 4229754 (L 0x32d0b3d78) (nl 4229755 0x68e0b3d78 0x54d0b3d78)) (N 4229758 (nl 4229757 0x34d0b3d78 0x52d0b3d78) (nl 4229759 0x32d0b3d78 0x203d09bd7c))) (N 4229817 (N 4229789 (nl 4229788 0x68a8b3d78 0x2ab09bd78) (nl 4229814 0x203989bd7c 0x6868b3d78)) (N 4229819 (nl 4229818 0x4a709bd78 0x2a709bd78) (nl 4230654 0x203589bd7c 0x31d1a3d78)))) (N 4230869 (N 4230718 (N 4230688 (nl 4230659 0x32d1a3d78 0x2065593d7c) (nl 4230717 0x2aa9a3d78 0x4a69a3d78)) (N 4230838 (nl 4230748 0x2a69a3d78 0x32d1a3d78) (nl 4230868 0x2aa5a3d78 0x2a65a3d78))) (N 4231614 (N 4231556 (nl 4231554 0x2065593d7c 0x31d1a3d78) (nl 4231586 0x34d1a3d78 0x2ca9a3d78)) (N 4231616 (nl 4231615 0x6869a3d78 0x4c69a3d78) (nl 4231644 0x2c69a3d78 0x31d1a3d78)))))) (N 4234407 (N 4233414 (N 4231738 (N 4231678 (N 4231648 (L 0x34d1a3d78) (nl 4231649 0x32d1a3d78 0x206538bd7c)) (N 4231708 (nl 4231707 0x2aa9a3d78 0x4a69a3d78) (nl 4231709 0x2a69a3d78 0x206598bd7c))) (N 4232548 (N 4231769 (nl 4231768 0x2aa5a3d78 0x2a65a3d78) (nl 4232514 0x205558bd7c 0x685953d78)) (N 4232668 (nl 4232608 0x2ad153d78 0x235963d78) (nl 4232669 0x235563d78 0x2064733d7c)))) (N 4233538 (N 4233449 (N 4233447 (nl 4233444 0x6858d3d78 0x68d0d3d78) (nl 4233448 0x4ad0d3d78 0x2ad0d3d78)) (N 4233507 (nl 4233478 0x206c2b3d7c 0x2398e3d78) (nl 4233508 0x4358e3d78 0x2358e3d78))) (N 4234344 (N 4233568 (nl 4233539 0x2394e3d78 0x20686b3d7c) (nl 4233569 0x2354e3d78 0x20646b3d7c)) (N 4234349 (nl 4234348 0x31d1a3d78 0x32d1a3d78) (nl 4234378 0x2065387d7c 0x2aa9a3d78))))) (N 4246018 (N 4236238 (N 4234468 (N 4234408 (L 0x4a69a3d78) (nl 4234438 0x2a69a3d78 0x2aa5a3d78)) (N 4235368 (nl 4234469 0x2a65a3d78 0x2065587d7c) (nl 4235369 0x235563d78 0x2064733d7c))) (N 4237168 (N 4236268 (nl 4236239 0x2394e3d78 0x20686b3d7c) (nl 4236269 0x2354e3d78 0x20646b3d7c)) (N 4238069 (nl 4237169 0x235563d78 0x205472bd7c) (nl 4245568 0x20546abd7c 0xa35f5e77c)))) (N 4246678 (N 4246468 (N 4246461 (nl 4246168 0x234d3ef78 0x7a34d3ef78) (nl 4246467 0xe25ede77c 0xc35ede77c)) (N 4246517 (nl 4246491 0xa35ede77c 0x70c8bef78) (nl 4246575 0x62e0bef78 0x64e0bef78))) (N 4246854 (N 4246733 (nl 4246731 0x23c8bef78 0x70c4bef78) (nl 4246791 0x26c4bef78 0x704cbef78)) (N 4246859 (nl 4246858 0x61e0bef78 0x23e0bef78) (nl 4246888 0x206c4bef7c 0x238cbef78))))))) (N 4273677 (N 4256758 (N 4252131 (N 4247818 (N 4247038 (N 4246918 (L 0x434cbef78) (nl 4246948 0x234cbef78 0x23e0bef78)) (N 4247069 (nl 4247068 0x7a38cbef78 0x7a34cbef78) (nl 4247758 0x20646bef7c 0x2ae192f78))) (N 4250333 (N 4248598 (nl 4248538 0x235992f78 0x2ac5c2f78) (nl 4250278 0x2a4dc2f78 0x2ac9c2f78)) (N 4250393 (nl 4250391 0x2cc5c2f78 0x684dc2f78) (nl 4252078 0x2c4dc2f78 0x2ac89af78)))) (N 4254928 (N 4253248 (N 4252133 (L 0x70d09af78) (nl 4252191 0x2cc49af78 0x70589af78)) (N 4253369 (nl 4253368 0x2ae192f78 0x235592f78) (nl 4254058 0x2065592f7c 0x2ae192f78))) (N 4255018 (N 4254958 (nl 4254956 0x2ae18af78 0x2ce18af78) (nl 4255014 0x2ae18af78 0x70598af78)) (N 4255918 (nl 4255019 0x23598af78 0x206598af7c) (nl 4256754 0x23591af78 0x68e09af78))))) (N 4260538 (N 4258556 (N 4256817 (N 4256759 (L 0x2ae09af78) (nl 4256788 0x203d09af7c 0x23989af78)) (N 4257658 (nl 4256818 0x43589af78 0x23589af78) (nl 4257868 0x2ac5c2f78 0x2355c2f78))) (N 4258768 (N 4258648 (nl 4258614 0x2cc5c2f78 0x6159c2f78) (nl 4258708 0x2ac3c2f78 0x2359c2f78)) (N 4259668 (nl 4258769 0x2355c2f78 0x205558af7c) (nl 4260448 0x2a3531af78 0x23e0b2f78)))) (N 4263268 (N 4261468 (N 4260569 (nl 4260568 0x2a3929af78 0x2a3529af78) (nl 4261348 0x20646b2f7c 0x2ac3c2f78)) (N 4262368 (nl 4261469 0x2355c2f78 0x2065586f7c) (nl 4263238 0x523531af6c 0x523929af6c))) (N 4273467 (N 4265069 (nl 4264168 0x523529af6c 0x7a34d32f78) (nl 4273461 0x20546aaf7c 0x3435edd77c)) (N 4273517 (nl 4273491 0xc35edd77c 0x70c8bdf78) (nl 4273575 0x62e0bdf78 0x64e0bdf78)))))) (N 4275597 (N 4273948 (N 4273854 (N 4273732 (N 4273678 (L 0x43c8bdf78) (nl 4273731 0x23c8bdf78 0x70c4bdf78)) (N 4273761 (nl 4273733 0x46c4bdf78 0x26c4bdf78) (nl 4273791 0x708cbdf78 0x704cbdf78))) (N 4273887 (N 4273858 (nl 4273857 0x61e0bdf78 0x43e0bdf78) (nl 4273859 0x23e0bdf78 0x206c4bdf7c)) (N 4273917 (nl 4273888 0x438cbdf78 0x238cbdf78) (nl 4273947 0x434cbdf78 0x43e0bdf78)))) (N 4274788 (N 4274754 (N 4274038 (nl 4274037 0x23e0bdf78 0x7c38cbdf78) (nl 4274039 0x7a38cbdf78 0x20686bdf7c)) (N 4274758 (nl 4274757 0x68e191f78 0x4ae191f78) (nl 4274759 0x2ae191f78 0x206d191f7c))) (N 4275537 (N 4274818 (nl 4274817 0x239991f78 0x435991f78) (nl 4275534 0x235991f78 0x68c5c1f78)) (N 4275539 (nl 4275538 0x4ac5c1f78 0x2ac5c1f78) (nl 4275568 0x20cc591f7c 0x2a8dc1f78))))) (N 4277392 (N 4277301 (N 4277274 (N 4275598 (L 0x4a4dc1f78) (nl 4276431 0x2a4dc1f78 0x68c5c1f78)) (N 4277278 (nl 4277277 0x68c9c1f78 0x4ac9c1f78) (nl 4277279 0x2ac9c1f78 0x20cc989f7c))) (N 4277333 (N 4277331 (nl 4277330 0x68c9c1f78 0x68c5c1f78) (nl 4277332 0x68c5c1f78 0x4cc5c1f78)) (N 4277363 (nl 4277361 0x2cc5c1f78 0x688dc1f78) (nl 4277391 0x2c8dc1f78 0x684dc1f78)))) (N 4279131 (N 4278233 (N 4278178 (nl 4277393 0x4c4dc1f78 0x2c4dc1f78) (nl 4278231 0x2ac919f78 0x70d119f78)) (N 4279077 (nl 4278291 0x2cc519f78 0x705919f78) (nl 4279078 0x4ac899f78 0x2ac899f78))) (N 4279191 (N 4279133 (nl 4279132 0x70d099f78 0x4cc499f78) (nl 4279161 0x2cc499f78 0x709899f78)) (N 4280247 (nl 4280154 0x705899f78 0x68e191f78) (nl 4280248 0x4ae191f78 0x2ae191f78))))))))) (N 4443956 (N 4336168 (N 4287448 (N 4283757 (N 4281959 (N 4281921 (N 4280369 (N 4280339 (L 0x239591f78) (nl 4280368 0x2069591f7c 0x235591f78)) (N 4281057 (nl 4281051 0x2065591f7c 0x68e191f78) (nl 4281058 0x4ae191f78 0x2ae191f78))) (N 4281955 (N 4281928 (nl 4281927 0x68e189f78 0x4ae189f78) (nl 4281954 0x2ae189f78 0x68e189f78)) (N 4281957 (nl 4281956 0x4ce189f78 0x2ce189f78) (nl 4281958 0x4ae189f78 0x2ae189f78)))) (N 4282019 (N 4281989 (N 4281984 (L 0x206d189f7c) (nl 4281988 0x709989f78 0x239989f78)) (N 4282017 (nl 4282014 0x2069989f7c 0x705989f78) (nl 4282018 0x435989f78 0x235989f78))) (N 4282888 (N 4282858 (nl 4282854 0x2065989f7c 0x68e119f78) (nl 4282859 0x2ae119f78 0x203d119f7c)) (N 4282918 (nl 4282917 0x239919f78 0x435919f78) (nl 4283754 0x235919f78 0x68e099f78))))) (N 4285644 (N 4284658 (N 4283787 (N 4283758 (L 0x4ae099f78) (nl 4283759 0x2ae099f78 0x203d099f7c)) (N 4283817 (nl 4283788 0x439899f78 0x239899f78) (nl 4284657 0x435899f78 0x4ac5c1f78))) (N 4285555 (N 4284868 (nl 4284838 0x2ac5c1f78 0x2395c1f78) (nl 4285554 0x2355c1f78 0x61d1c1f78)) (N 4285584 (nl 4285556 0x4cc5c1f78 0x2cc5c1f78) (nl 4285614 0x6199c1f78 0x6159c1f78)))) (N 4285739 (N 4285678 (N 4285648 (nl 4285647 0x61d1c1f78 0x4ac3c1f78) (nl 4285649 0x2ac3c1f78 0x206c3a1f7c)) (N 4285708 (nl 4285707 0x2399c1f78 0x4359c1f78) (nl 4285738 0x2359c1f78 0x2395c1f78))) (N 4286638 (N 4285769 (nl 4285768 0x2059589f7c 0x2355c1f78) (nl 4286548 0x2055589f7c 0x23e131f78)) (N 4286669 (nl 4286668 0x2a39319f78 0x2a35319f78) (nl 4287447 0x2064731f7c 0x43e0b1f78)))))) (N 4312708 (N 4291168 (N 4288439 (N 4287539 (N 4287537 (L 0x23e0b1f78) (nl 4287538 0x2c39299f78 0x2a39299f78)) (N 4288348 (nl 4288347 0x20686b1f7c 0x4ac3c1f78) (nl 4288438 0x2ac3c1f78 0x2395c1f78))) (N 4289368 (N 4288469 (nl 4288468 0x2069585f7c 0x2355c1f78) (nl 4289338 0x2065585f7c 0x5239319f6c)) (N 4290238 (nl 4290237 0x5235319f6c 0x5439299f6c) (nl 4291138 0x5239299f6c 0x7a38d31f78)))) (N 4312554 (N 4308921 (N 4307154 (nl 4291169 0x7a34d31f78 0x2054729f7c) (nl 4308051 0x38e1a3278 0x38e1a3278)) (N 4311838 (nl 4311658 0x38e1a3278 0x38d1c3278) (nl 4311868 0x2ab1c3278 0x2a71c3278))) (N 4312648 (N 4312614 (nl 4312556 0x38d1c3278 0x38d1c3278) (nl 4312644 0x6871c3278 0x38d1c3278)) (N 4312678 (nl 4312649 0x38d1c3278 0x20671a327c) (nl 4312707 0x2ab1c3278 0x4a71c3278))))) (N 4334931 (N 4314447 (N 4312769 (N 4312738 (L 0x2a71c3278) (nl 4312768 0x2ab1c3278 0x2a71c3278)) (N 4313668 (nl 4313548 0x20c65a327c 0x2ae163278) (nl 4313669 0x235563278 0x206556327c))) (N 4314568 (N 4314538 (nl 4314448 0x4ae0e3278 0x2ae0e3278) (nl 4314539 0x2394e3278 0x20694e327c)) (N 4334034 (nl 4314569 0x2354e3278 0x20654e327c) (nl 4334248 0x38c5a3878 0x32d1a3878)))) (N 4336014 (N 4335830 (N 4335238 (nl 4335058 0x38c5a3878 0x32d1a3878) (nl 4335268 0x2aa5a3878 0x2a65a3878)) (N 4335954 (nl 4335928 0x38c5a3878 0x32d1a3878) (nl 4335956 0x38d18b878 0x34d1a3878))) (N 4336078 (N 4336048 (nl 4336044 0x6869a3878 0x38d18b878) (nl 4336049 0x32d1a3878 0x20c718b27c)) (N 4336108 (nl 4336107 0x2aa9a3878 0x4a69a3878) (nl 4336138 0x2a69a3878 0x2aa5a3878))))))) (N 4389986 (N 4388030 (N 4361368 (N 4337848 (N 4337068 (N 4336169 (L 0x2a65a3878) (nl 4336948 0x20c65a327c 0x32d133878)) (N 4337754 (nl 4337069 0x2a711b878 0x206712b27c) (nl 4337847 0x68e0b3878 0x52d0b3878))) (N 4337969 (N 4337939 (nl 4337938 0x32d0b3878 0x2ab09b878) (nl 4337968 0x206b0ab27c 0x2a709b878)) (N 4361158 (nl 4361031 0x20670ab27c 0x38c5a3878) (nl 4361338 0x32d1a3878 0x2aa5a3878)))) (N 4363017 (N 4362954 (N 4362951 (L 0x2a65a3878) (nl 4362953 0x38d18b878 0x34d1a3878)) (N 4362959 (nl 4362958 0x38d18b878 0x32d1a3878) (nl 4362988 0x20c718b27c 0x2aa9a3878))) (N 4364757 (N 4363858 (nl 4363018 0x4a69a3878 0x2a69a3878) (nl 4364751 0x32d133878 0x68e0b3878)) (N 4387974 (nl 4364758 0x52d0b3878 0x32d0b3878) (nl 4388001 0x38c9a3878 0x38c9a3878))))) (N 4389053 (N 4388249 (N 4388156 (N 4388128 (L 0x38c5a3878) (nl 4388154 0x32d1a3878 0x38d193878)) (N 4388244 (nl 4388214 0x34d1a3878 0x6869a3878) (nl 4388248 0x38d193878 0x32d1a3878))) (N 4388338 (N 4388307 (nl 4388278 0x20c719317c 0x2aa9a3878) (nl 4388308 0x4a69a3878 0x2a69a3878)) (N 4388369 (nl 4388368 0x2aa5a3878 0x2a65a3878) (nl 4389051 0x20c65a317c 0x38d193878)))) (N 4389923 (N 4389088 (N 4389058 (nl 4389054 0x34d1a3878 0x38d193878) (nl 4389059 0x32d1a3878 0x20c719317c)) (N 4389118 (nl 4389117 0x2aa9a3878 0x4a69a3878) (nl 4389921 0x2a69a3878 0x38d18b878))) (N 4389954 (N 4389928 (nl 4389924 0x34d1a3878 0x38d18b878) (nl 4389929 0x32d1a3878 0x20c718b17c)) (N 4389958 (nl 4389956 0x38d18b878 0x34d1a3878) (nl 4389959 0x32d1a3878 0x20c718b17c)))))) (N 4415368 (N 4391727 (N 4390019 (N 4390015 (N 4389988 (L 0x2ca9a3878) (nl 4390014 0x2aa9a3878 0x6869a3878)) (N 4390017 (nl 4390016 0x4c69a3878 0x2c69a3878) (nl 4390018 0x4a69a3878 0x2a69a3878))) (N 4390914 (N 4390856 (nl 4390828 0x20c69a317c 0x32d133878) (nl 4390858 0x34d133878 0x32d133878)) (N 4390919 (nl 4390918 0x686933878 0x2a711b878) (nl 4391721 0x206713317c 0x68e0b3878)))) (N 4391784 (N 4391756 (N 4391754 (nl 4391728 0x52d0b3878 0x32d0b3878) (nl 4391755 0x68e0b3878 0x54d0b3878)) (N 4391758 (nl 4391757 0x34d0b3878 0x52d0b3878) (nl 4391759 0x32d0b3878 0x206d0b387c))) (N 4391817 (N 4391789 (nl 4391788 0x68a8b3878 0x2ab09b878) (nl 4391814 0x206b0b317c 0x6868b3878)) (N 4391819 (nl 4391818 0x4a709b878 0x2a709b878) (nl 4415248 0x20670b317c 0x2ae1a2a78))))) (N 4418818 (N 4417018 (N 4416928 (N 4415369 (L 0x2355a2a78) (nl 4416058 0x20655a2a7c 0x2ae1a2a78)) (N 4416958 (nl 4416956 0x2ae1a2a78 0x2ce1a2a78) (nl 4417014 0x2ae1a2a78 0x7059a2a78))) (N 4418758 (N 4417918 (nl 4417019 0x2359a2a78 0x20659a297c) (nl 4418754 0x235916978 0x68e0b2a78)) (N 4418788 (nl 4418759 0x2ae09aa78 0x206d0aaa7c) (nl 4418817 0x239896978 0x435896978)))) (N 4443051 (N 4442338 (N 4442247 (nl 4442154 0x235896978 0x68e1a1a78) (nl 4442248 0x4ae1a1a78 0x2ae1a1a78)) (N 4442368 (nl 4442339 0x2395a1a78 0x20695a1a7c) (nl 4442369 0x2355a1a78 0x20655a1a7c))) (N 4443927 (N 4443058 (nl 4443057 0x68e1a1a78 0x4ae1a1a78) (nl 4443921 0x2ae1a1a78 0x68e1a1a78)) (N 4443954 (nl 4443928 0x4ae1a1a78 0x2ae1a1a78) (nl 4443955 0x68e1a1a78 0x4ce1a1a78)))))))) (N 4556668 (N 4501648 (N 4472754 (N 4444917 (N 4444014 (N 4443959 (N 4443957 (L 0x2ce1a1a78) (nl 4443958 0x4ae1a1a78 0x2ae1a1a78)) (N 4443988 (nl 4443984 0x20cd189a7c 0x7099a1a78) (nl 4443989 0x2399a1a78 0x20699a197c))) (N 4444854 (N 4444018 (nl 4444017 0x7059a1a78 0x4359a1a78) (nl 4444019 0x2359a1a78 0x20659a197c)) (N 4444859 (nl 4444858 0x68e131a78 0x2ae119a78) (nl 4444888 0x206d129a7c 0x239915978)))) (N 4445788 (N 4445757 (N 4444918 (L 0x435915978) (nl 4445754 0x235915978 0x68e0b1a78)) (N 4445759 (nl 4445758 0x4ae099a78 0x2ae099a78) (nl 4445787 0x206d0a9a7c 0x439895978))) (N 4470928 (N 4469248 (nl 4445817 0x239895978 0x435895978) (nl 4470058 0x32e1a3478 0x32e1a3478)) (N 4470956 (nl 4470954 0x32e1a3478 0x38e18b478) (nl 4471014 0x34e1a3478 0x7069a3478))))) (N 4477469 (N 4474707 (N 4474644 (N 4473838 (L 0x70e0b3478) (nl 4473868 0x2aa5c3478 0x2a65c3478)) (N 4474649 (nl 4474648 0x38d1c3278 0x32d1c3478) (nl 4474678 0x20671a327c 0x2aa9c3478))) (N 4476448 (N 4475548 (nl 4474708 0x4a69c3478 0x2a69c3478) (nl 4476447 0x2ae153478 0x4ae0d3478)) (N 4477438 (nl 4477348 0x2ae0d3478 0x32d1c3478) (nl 4477468 0x2aa5c3478 0x2a65c3478)))) (N 4497953 (N 4480168 (N 4479238 (nl 4478368 0x20c65a327c 0x235553478) (nl 4479268 0x2394d3478 0x2354d3478)) (N 4481069 (nl 4480169 0x23534b478 0x205554b47c) (nl 4497951 0x20554cb47c 0x38e18b478))) (N 4501559 (N 4501554 (nl 4499751 0x34e1a3478 0x70e0b3478) (nl 4501558 0x38d1c3278 0x32d1c3478)) (N 4501617 (nl 4501588 0x20671a327c 0x2aa9c3478) (nl 4501618 0x4a69c3478 0x2a69c3478)))))) (N 4528707 (N 4527718 (N 4524921 (N 4501769 (N 4501738 (L 0x32d1c3478) (nl 4501768 0x2aa5c3478 0x2a65c3478)) (N 4503538 (nl 4502668 0x20c65a327c 0x235553478) (nl 4503568 0x2394d3478 0x2354d3478))) (N 4527658 (N 4526721 (nl 4524923 0x38e18b478 0x34e1a3478) (nl 4527654 0x70e0b3478 0x38d1c3178)) (N 4527688 (nl 4527659 0x32d1c3478 0x20671a317c) (nl 4527717 0x2aa9c3478 0x4a69c3478)))) (N 4528614 (N 4527869 (N 4527838 (nl 4527748 0x2a69c3478 0x32d1c3478) (nl 4527868 0x2aa5c3478 0x2a65c3478)) (N 4528556 (nl 4528554 0x20c65a317c 0x38d1c3178) (nl 4528586 0x34d1c3478 0x2ca9c3478))) (N 4528646 (N 4528616 (nl 4528615 0x6869c3478 0x4c69c3478) (nl 4528644 0x2c69c3478 0x38d1c3178)) (N 4528649 (nl 4528648 0x34d1c3478 0x32d1c3478) (nl 4528678 0x20671a317c 0x2aa9c3478))))) (N 4530449 (N 4529548 (N 4528738 (N 4528708 (L 0x4a69c3478) (nl 4528709 0x2a69c3478 0x20c69a317c)) (N 4528769 (nl 4528768 0x2aa5c3478 0x2a65c3478) (nl 4529514 0x20c65a317c 0x705953478))) (N 4530414 (N 4529668 (nl 4529608 0x2ae153478 0x235953478) (nl 4529669 0x235553478 0x206555347c)) (N 4530447 (nl 4530444 0x7058d3478 0x68e0d3478) (nl 4530448 0x4ae0d3478 0x2ae0d3478)))) (N 4554658 (N 4530538 (N 4530507 (nl 4530478 0x20cd0d317c 0x2398d3478) (nl 4530508 0x4358d3478 0x2358d3478)) (N 4530568 (nl 4530539 0x2394d3478 0x20694d347c) (nl 4530569 0x2354d3478 0x20654d347c))) (N 4555648 (N 4555556 (nl 4554868 0x32d1c2678 0x2a71c2378) (nl 4555614 0x34d1c2678 0x6869c2678)) (N 4555768 (nl 4555708 0x32d1c2678 0x2a71c2378) (nl 4555769 0x2a71c2378 0x20665a267c))))))) (N 4638478 (N 4584448 (N 4582647 (N 4581838 (N 4557568 (N 4557448 (L 0x235362378) (nl 4557538 0x2ae0e2378 0x2392e2378)) (N 4581657 (nl 4557569 0x2352e2378 0x20352e237c) (nl 4581658 0x52d1c1678 0x32d1c1678))) (N 4582556 (N 4582554 (nl 4581868 0x2ab1c1378 0x2a71c1378) (nl 4582555 0x68e1c1678 0x54d1c1678)) (N 4582614 (nl 4582584 0x34d1c1678 0x68a9c1678) (nl 4582644 0x6869c1678 0x68e1c1678)))) (N 4582739 (N 4582678 (N 4582648 (L 0x52d1c1678) (nl 4582649 0x32d1c1678 0x206d1c167c)) (N 4582708 (nl 4582707 0x2ab1c1378 0x4a71c1378) (nl 4582738 0x2a71c1378 0x2ab1c1378))) (N 4583638 (N 4582769 (nl 4582768 0x206a5a167c 0x2a71c1378) (nl 4583548 0x20665a167c 0x2ae161378)) (N 4583669 (nl 4583668 0x239361378 0x235361378) (nl 4584447 0x203536137c 0x4ae0e1378))))) (N 4615169 (N 4609768 (N 4584539 (N 4584537 (L 0x2ae0e1378) (nl 4584538 0x4392e1378 0x2392e1378)) (N 4609648 (nl 4609554 0x20392e137c 0x31d1a3878) (nl 4609738 0x32d1a3878 0x2aa5a3878))) (N 4611568 (N 4610668 (nl 4609769 0x2a65a3878 0x20665a347c) (nl 4611538 0x235563878 0x2394e3878)) (N 4612468 (nl 4612438 0x2354e3878 0x2aa5a3878) (nl 4615168 0x2a65a3878 0x235563878)))) (N 4636708 (N 4636648 (N 4636644 (nl 4616069 0x205554b47c 0x20554cb47c) (nl 4636646 0x31d1a3878 0x34d1a3878)) (N 4636678 (nl 4636649 0x32d1a3878 0x20663a347c) (nl 4636707 0x2aa9a3878 0x4a69a3878))) (N 4638444 (N 4637548 (nl 4636709 0x2a69a3878 0x20669a347c) (nl 4637608 0x2ad153878 0x235963878)) (N 4638448 (nl 4638447 0x68d0d3878 0x4ad0d3878) (nl 4638449 0x2ad0d3878 0x206d0d347c)))))) (N 4692448 (N 4641239 (N 4639407 (N 4639344 (N 4638507 (L 0x2398e3878) (nl 4638508 0x4358e3878 0x2358e3878)) (N 4639349 (nl 4639348 0x31d1a3878 0x32d1a3878) (nl 4639378 0x20663a347c 0x2aa9a3878))) (N 4639469 (N 4639438 (nl 4639408 0x4a69a3878 0x2a69a3878) (nl 4639468 0x2aa5a3878 0x2a65a3878)) (N 4640369 (nl 4640368 0x20665a347c 0x235563878) (nl 4641238 0x206555347c 0x2394e3878)))) (N 4666468 (N 4642169 (N 4641269 (nl 4641268 0x20694d347c 0x2354e3878) (nl 4642168 0x20654d347c 0x235563878)) (N 4665448 (nl 4643069 0x205554b47c 0x20554cb47c) (nl 4666348 0x23e0b2c78 0x2ad1c2a78))) (N 4668268 (N 4667368 (nl 4666469 0x2355c2c78 0x20655a2a7c) (nl 4668238 0x2a35362378 0x2a392e2378)) (N 4670069 (nl 4669168 0x2a352e2378 0x2a35362378) (nl 4692447 0x20546aac7c 0x43e0b1c78))))) (N 4720438 (N 4694338 (N 4693438 (N 4693347 (L 0x23e0b1c78) (nl 4693348 0x4ad1c1a78 0x2ad1c1a78)) (N 4693468 (nl 4693439 0x2395c1c78 0x20695a1a7c) (nl 4693469 0x2355c1c78 0x20655a1a7c))) (N 4696138 (N 4695237 (nl 4694368 0x2a39361378 0x2a35361378) (nl 4695238 0x2c392e1378 0x2a392e1378)) (N 4696169 (nl 4696168 0x2a39361378 0x2a35361378) (nl 4720348 0x2054729c7c 0x32d1a3878)))) (N 4724069 (N 4722238 (N 4720469 (nl 4720468 0x2aa5a3878 0x2a65a3878) (nl 4721368 0x20665a347c 0x235563878)) (N 4723168 (nl 4722268 0x2394e3878 0x2354e3878) (nl 4723169 0x235563878 0x205554b47c))) (N 4777168 (N 4751069 (nl 4750168 0x20554cb47c 0x523536236c) (nl 4777138 0x20546aac7c 0x523936136c)) (N 4804168 (nl 4777169 0x523536136c 0x2054729c7c) (nl 4805069 0xa3534a47c 0x20546aac7c))))))))))
set_option maxRecDepth 200000 in
private def wTree0_4 : WTree := N 5199114 (N 5073268 (N 5038828 (N 5030006 (N 5028928 (N 5028054 (N 5027745 (N 5027664 (N 5027636 (N 5027606 (L 0x2cd7cfd78) (nl 5027618 0x25d7ebd78 0x2fafafd78)) (N 5027638 (L 0x25bdafd78) (nl 5027660 0x23bdafd78 0x647dafd78))) (N 5027667 (N 5027665 (L 0x617dafd78) (nl 5027666 0x457dafd78 0x257dafd78)) (N 5027690 (nl 5027669 0x437dafd78 0x2056faf5fa) (nl 5027716 0x2cc9ebd78 0x2cc9ebd78)))) (N 5027930 (N 5027900 (N 5027874 (L 0x2cc9ebd78) (nl 5027876 0x29c9ebd78 0x2cc9ebd78)) (N 5027901 (L 0x2cc9ebd78) (nl 5027903 0x2ac9ebd78 0x2cc9ebd78))) (N 5028024 (N 5027990 (L 0x2cc5ebd78) (nl 5028020 0x684debd78 0x2cc9ebd78)) (N 5028028 (nl 5028026 0x29c9ebd78 0x2cc9ebd78) (nl 5028029 0x2ac9ebd78 0x20659af9fa))))) (N 5028207 (N 5028144 (N 5028114 (N 5028056 (L 0x29c5ebd78) (nl 5028086 0x2cc5ebd78 0x2599ebd78)) (N 5028115 (L 0x6159ebd78) (nl 5028116 0x4559ebd78 0x2559ebd78))) (N 5028149 (N 5028146 (L 0x29c3ebd78) (nl 5028148 0x2cc3ebd78 0x2ac3ebd78)) (N 5028178 (nl 5028176 0x20653af9fa 0x2599ebd78) (nl 5028206 0x2399ebd78 0x2559ebd78)))) (N 5028564 (N 5028238 (N 5028208 (L 0x4359ebd78) (nl 5028209 0x2359ebd78 0x2034bafd7a)) (N 5028269 (L 0x2395ebd78) (nl 5028560 0x20547afd7a 0x645f7bd78))) (N 5028776 (N 5028566 (L 0x615f7bd78) (nl 5028568 0x255f7bd78 0x235f7bd78)) (N 5028890 (nl 5028803 0x2cc97bd78 0x2cc97bd78) (nl 5028926 0x684d7bd78 0x2cc97bd78)))))) (N 5029730 (N 5029465 (N 5029106 (N 5029016 (N 5028956 (L 0x2ac97bd78) (nl 5029014 0x2cc57bd78 0x61597bd78)) (N 5029046 (L 0x25597bd78) (nl 5029048 0x2cc37bd78 0x2ac37bd78))) (N 5029168 (N 5029108 (L 0x25597bd78) (nl 5029109 0x23597bd78 0x2034b7b5fa)) (N 5029460 (nl 5029169 0x23557bd78 0x205477b5fa) (nl 5029464 0x645efbd78 0x615efbd78)))) (N 5029674 (N 5029490 (N 5029466 (L 0x455efbd78) (nl 5029467 0x255efbd78 0x435efbd78)) (N 5029516 (L 0x68c8fbd78) (nl 5029545 0x68c8fbd78 0x68c8fbd78))) (N 5029700 (N 5029675 (L 0x68c8fbd78) (nl 5029676 0x4cc8fbd78 0x2cc8fbd78)) (N 5029702 (nl 5029701 0x68c8fbd78 0x68c8fbd78) (nl 5029703 0x4cc8fbd78 0x2cc8fbd78))))) (N 5029884 (N 5029826 (N 5029820 (N 5029760 (L 0x68c4fbd78) (nl 5029790 0x688cfbd78 0x684cfbd78)) (N 5029824 (L 0x64d0fbd78) (nl 5029825 0x61d0fbd78 0x4cc8fbd78))) (N 5029829 (N 5029827 (L 0x2cc8fbd78) (nl 5029828 0x4ac8fbd78 0x2ac8fbd78)) (N 5029855 (nl 5029854 0x206c8fb5fa 0x61d0fbd78) (nl 5029856 0x4cc4fbd78 0x2cc4fbd78)))) (N 5029946 (N 5029915 (N 5029886 (L 0x6198fbd78) (nl 5029914 0x2598fbd78 0x6158fbd78)) (N 5029944 (nl 5029916 0x4558fbd78 0x2558fbd78) (nl 5029945 0x61d0fbd78 0x4cc2fbd78))) (N 5029949 (N 5029947 (L 0x2cc2fbd78) (nl 5029948 0x4ac2fbd78 0x2ac2fbd78)) (N 5029978 (nl 5029976 0x206c2fb5fa 0x2598fbd78) (nl 5029979 0x2398fbd78 0x2038afb5fa))))))) (N 5034290 (N 5031594 (N 5030756 (N 5030069 (N 5030009 (N 5030007 (L 0x2558fbd78) (nl 5030008 0x4358fbd78 0x2358fbd78)) (N 5030038 (L 0x2034afb5fa) (nl 5030039 0x2394fbd78 0x20586fb5fa))) (N 5030726 (N 5030720 (L 0x20546fb5fa) (nl 5030724 0x38d193d78 0x38d193d78)) (N 5030729 (nl 5030728 0x38d193d78 0x38d193d78) (nl 5030754 0x206598bd7a 0x38d193d78)))) (N 5031504 (N 5030815 (N 5030786 (L 0x38d193d78) (nl 5030814 0x2cb193d78 0x687193d78)) (N 5030816 (L 0x4c7193d78) (nl 5031500 0x2c7193d78 0x38d193d78))) (N 5031509 (N 5031506 (L 0x38d193d78) (nl 5031508 0x38d193d78 0x38d193d78)) (N 5031536 (nl 5031534 0x2065393d7a 0x38d193d78) (nl 5031566 0x38d193d78 0x389993d78))))) (N 5032463 (N 5032378 (N 5032370 (N 5031595 (L 0x6859c3d78) (nl 5031596 0x585993d78 0x385993d78)) (N 5032374 (L 0x38d193d78) (nl 5032376 0x38d193d78 0x38d193d78))) (N 5032403 (N 5032379 (L 0x38d193d78) (nl 5032401 0x2065593d7a 0x38d193d78)) (N 5032431 (nl 5032430 0x38d193d78 0x38d193d78) (nl 5032433 0x38d193d78 0x38d193d78)))) (N 5033300 (N 5032492 (N 5032490 (L 0x389993d78) (nl 5032491 0x6859c3d78 0x6859c3d78)) (N 5033274 (nl 5032493 0x585993d78 0x385993d78) (nl 5033276 0x38d18bd78 0x38d18bd78))) (N 5033330 (N 5033301 (L 0x38d18bd78) (nl 5033303 0x38d18bd78 0x38d18bd78)) (N 5034176 (nl 5033390 0x38d18bd78 0x6859c3d78) (nl 5034203 0x2cd153d78 0x2cd153d78)))))) (N 5037024 (N 5036126 (N 5035102 (N 5035076 (N 5035074 (L 0x685953d78) (nl 5035075 0x68d0d3d78 0x4cd0d3d78)) (N 5035100 (L 0x2cd0d3d78) (nl 5035101 0x68d0d3d78 0x68d0d3d78))) (N 5035160 (N 5035103 (L 0x4cd0d3d78) (nl 5035130 0x2cd0d3d78 0x68d0d3d78)) (N 5036000 (nl 5035190 0x6898d3d78 0x6858d3d78) (nl 5036124 0x38c9a3d78 0x38d193d78)))) (N 5036278 (N 5036248 (N 5036244 (L 0x34d1a3d78) (nl 5036246 0x38d193d78 0x34d1a3d78)) (N 5036249 (L 0x32d1a3d78) (nl 5036276 0x2065393d7a 0x2ca9a3d78))) (N 5036308 (N 5036306 (L 0x2aa9a3d78) (nl 5036307 0x2c69a3d78 0x4a69a3d78)) (N 5037021 (nl 5036309 0x2a69a3d78 0x2065393d7a) (nl 5037023 0x38d193d78 0x34d1a3d78))))) (N 5037118 (N 5037059 (N 5037054 (N 5037028 (L 0x38d193d78) (nl 5037029 0x32d1a3d78 0x2065987d7a)) (N 5037056 (L 0x38d193d78) (nl 5037058 0x34d1a3d78 0x32d1a3d78))) (N 5037114 (N 5037086 (L 0x2065593d7a) (nl 5037088 0x2ca9a3d78 0x2aa9a3d78)) (N 5037116 (nl 5037115 0x6869a3d78 0x4c69a3d78) (nl 5037117 0x2c69a3d78 0x4a69a3d78)))) (N 5037954 (N 5037924 (N 5037119 (L 0x2a69a3d78) (nl 5037920 0x2065593d7a 0x38d18bd78)) (N 5037928 (nl 5037926 0x38d18bd78 0x34d1a3d78) (nl 5037929 0x32d1a3d78 0x206598bd7a))) (N 5038014 (N 5037956 (L 0x38d18bd78) (nl 5037986 0x34d1a3d78 0x2ca9a3d78)) (N 5038016 (nl 5038015 0x6869a3d78 0x4c69a3d78) (nl 5038826 0x2c69a3d78 0x34d133d78)))))))) (N 5056516 (N 5042609 (N 5040715 (N 5039756 (N 5039725 (N 5038916 (N 5038856 (L 0x32d133d78) (nl 5038914 0x34d133d78 0x686933d78)) (N 5039720 (L 0x2c711bd78) (nl 5039724 0x68e0b3d78 0x68e0b3d78))) (N 5039728 (N 5039726 (L 0x54d0b3d78) (nl 5039727 0x34d0b3d78 0x52d0b3d78)) (N 5039754 (nl 5039729 0x32d0b3d78 0x203d09bd7a) (nl 5039755 0x68e0b3d78 0x54d0b3d78)))) (N 5040624 (N 5039814 (N 5039784 (L 0x34d0b3d78) (nl 5039786 0x68a8b3d78 0x2cb09bd78)) (N 5039815 (L 0x6868b3d78) (nl 5039816 0x4c709bd78 0x2c709bd78))) (N 5040654 (N 5040628 (L 0x31d1a3d78) (nl 5040629 0x32d1a3d78 0x2035993d7a)) (N 5040686 (nl 5040656 0x31d1a3d78 0x34d1a3d78) (nl 5040714 0x2ca9a3d78 0x6869a3d78))))) (N 5041644 (N 5040778 (N 5040746 (N 5040716 (L 0x4c69a3d78) (nl 5040744 0x2c69a3d78 0x31d1a3d78)) (N 5040748 (L 0x34d1a3d78) (nl 5040749 0x32d1a3d78 0x2065393d7a))) (N 5040809 (N 5040807 (L 0x2aa9a3d78) (nl 5040808 0x4a69a3d78 0x2a69a3d78)) (N 5040868 (nl 5040838 0x2065393d7a 0x2aa5a3d78) (nl 5040869 0x2a65a3d78 0x2065593d7a)))) (N 5041707 (N 5041649 (N 5041646 (L 0x31d1a3d78) (nl 5041648 0x34d1a3d78 0x32d1a3d78)) (N 5041678 (nl 5041676 0x206538bd7a 0x2ca9a3d78) (nl 5041706 0x2aa9a3d78 0x2c69a3d78))) (N 5042546 (N 5041708 (L 0x4a69a3d78) (nl 5041709 0x2a69a3d78 0x206598bd7a)) (N 5042606 (nl 5042548 0x2cd153d78 0x2ad153d78) (nl 5042608 0x255963d78 0x235963d78)))))) (N 5044469 (N 5043509 (N 5043449 (N 5043446 (N 5043444 (L 0x2034b33d7a) (nl 5043445 0x68d0d3d78 0x4cd0d3d78)) (N 5043447 (L 0x2cd0d3d78) (nl 5043448 0x4ad0d3d78 0x2ad0d3d78))) (N 5043479 (N 5043476 (L 0x206c2b3d7a) (nl 5043478 0x2598e3d78 0x2398e3d78)) (N 5043507 (nl 5043506 0x2038ab3d7a 0x2558e3d78) (nl 5043508 0x4358e3d78 0x2358e3d78)))) (N 5044378 (N 5044348 (N 5044344 (L 0x2034ab3d7a) (nl 5044346 0x31d1a3d78 0x34d1a3d78)) (N 5044349 (L 0x32d1a3d78) (nl 5044376 0x2065387d7a 0x2ca9a3d78))) (N 5044408 (N 5044406 (L 0x2aa9a3d78) (nl 5044407 0x2c69a3d78 0x4a69a3d78)) (N 5044438 (nl 5044409 0x2a69a3d78 0x2065987d7a) (nl 5044468 0x2aa5a3d78 0x2a65a3d78))))) (N 5047169 (N 5046208 (N 5045368 (N 5045308 (L 0x2065587d7a) (nl 5045309 0x235963d78 0x2034b33d7a)) (N 5045369 (L 0x235563d78) (nl 5046207 0x2064733d7a 0x4358e3d78))) (N 5046239 (N 5046209 (L 0x2358e3d78) (nl 5046238 0x2034ab3d7a 0x2394e3d78)) (N 5046269 (nl 5046268 0x20686b3d7a 0x2354e3d78) (nl 5047168 0x20646b3d7a 0x235563d78)))) (N 5056460 (N 5055568 (N 5048069 (L 0x205472bd7a) (nl 5055566 0x20546abd7a 0x5a35f5e6fa)) (N 5056108 (nl 5056016 0xa35f5e6fa 0x2a5473ef78) (nl 5056168 0x234b3ef78 0x7a34d3ef6c))) (N 5056466 (N 5056464 (L 0x3615ede77a) (nl 5056465 0xe15ede77a 0x5c35ede6fa)) (N 5056468 (nl 5056467 0x5a35ede6fa 0xc35ede6fa) (nl 5056490 0xa35ede6fa 0x70c8bef78))))))) (N 5064028 (N 5057068 (N 5056886 (N 5056730 (N 5056676 (N 5056545 (L 0x64e0bef78) (nl 5056674 0x64e0bef78 0x70c8bef78)) (N 5056701 (L 0x25c4bef78) (nl 5056703 0x70c8bef78 0x26c2bef78))) (N 5056828 (N 5056790 (L 0x70c4bef78) (nl 5056824 0x704cbef78 0x61e0bef78)) (N 5056854 (nl 5056829 0x23e0bef78 0x203c8bef7a) (nl 5056856 0x61e0bef78 0x25e0bef78)))) (N 5056948 (N 5056916 (N 5056914 (L 0x2a586bef78) (nl 5056915 0x704cbef78 0x2c546bef78)) (N 5056944 (L 0x2a546bef78) (nl 5056946 0x61e0bef78 0x25e0bef78))) (N 5057007 (N 5056949 (L 0x23e0bef78) (nl 5056978 0x206c2bef7a 0x238abef78)) (N 5057009 (nl 5057008 0x434abef78 0x234abef78) (nl 5057038 0x2034abef7a 0x7a38cbef6c))))) (N 5059493 (N 5058508 (N 5057756 (N 5057069 (L 0x7a34cbef6c) (nl 5057728 0x20546bef7a 0x2ae192f78)) (N 5057814 (L 0x2ce192f78) (nl 5057816 0x705992f78 0x25598af78))) (N 5058596 (N 5058536 (L 0x2ac9c2f78) (nl 5058594 0x2cc5c2f78 0x684dc2f78)) (N 5059433 (nl 5059378 0x2c4dc2f78 0x2ac9c2f78) (nl 5059491 0x2cc5c2f78 0x684dc2f78)))) (N 5062103 (N 5060390 (N 5060276 (L 0x2c4dc2f78) (nl 5060303 0x2cc9c2f78 0x2cc9c2f78)) (N 5062076 (nl 5062074 0x684dc2f78 0x70d09af78) (nl 5062101 0x29c89af78 0x70d09af78))) (N 5063246 (N 5062130 (L 0x2ac89af78) (nl 5062190 0x70d09af78 0x70589af78)) (N 5063308 (nl 5063248 0x2ce192f78 0x2ae192f78) (nl 5063309 0x235992f78 0x2065392f7a)))))) (N 5067868 (N 5066728 (N 5064926 (N 5064114 (N 5064056 (L 0x2ae192f78) (nl 5064058 0x2ce192f78 0x2ae192f78)) (N 5064118 (L 0x705992f78) (nl 5064119 0x235992f78 0x2065592f7a))) (N 5065014 (N 5064928 (L 0x2ce18af78) (nl 5064956 0x2ae18af78 0x2ce18af78)) (N 5065916 (nl 5065016 0x70598af78 0x25598af78) (nl 5066724 0x25590ef78 0x68e09af78)))) (N 5066815 (N 5066756 (N 5066729 (L 0x2ae09af78) (nl 5066754 0x203d09af7a 0x68e09af78)) (N 5066786 (L 0x2ce09af78) (nl 5066814 0x25988ef78 0x70589af78))) (N 5067656 (N 5066816 (L 0x45588ef78) (nl 5067628 0x25588ef78 0x2ac9c2f78)) (N 5067748 (nl 5067714 0x2cc5c2f78 0x6159c2f78) (nl 5067808 0x2ac3c2f78 0x2359c2f78))))) (N 5070507 (N 5068709 (N 5068648 (N 5067869 (L 0x2355c2f78) (nl 5068646 0x2065592f7a 0x2cc3c2f78)) (N 5068706 (L 0x2ac3c2f78) (nl 5068708 0x2559c2f78 0x2359c2f78))) (N 5070446 (N 5069608 (L 0x206598af7a) (nl 5070444 0x234b32f78 0x61e0b2f78)) (N 5070449 (nl 5070448 0x25e0b2f78 0x23e0b2f78) (nl 5070478 0x206c2b2f7a 0x238ab2f78)))) (N 5071468 (N 5071346 (N 5070508 (L 0x434ab2f78) (nl 5070509 0x234ab2f78 0x2034ab2f7a)) (N 5071408 (nl 5071348 0x2cc3c2f78 0x2ac3c2f78) (nl 5071409 0x2359c2f78 0x2065986f7a))) (N 5072368 (N 5071469 (L 0x2355c2f78) (nl 5072308 0x2065586f7a 0x234b32f78)) (N 5073208 (nl 5073207 0x523531af78 0x434ab2f78) (nl 5073238 0x234ab2f78 0x523929af78))))))))) (N 5097444 (N 5089130 (N 5084784 (N 5083856 (N 5083676 (N 5083465 (N 5075069 (N 5073269 (L 0x523529af78) (nl 5074168 0x20646b2f7a 0x7a34d32f6c)) (N 5083460 (L 0x20546aaf7a) (nl 5083464 0x12435edd6fa 0x5c35edd6fa))) (N 5083516 (N 5083467 (L 0x5c35edd6fa) (nl 5083490 0xc35edd6fa 0x70c8bdf78)) (N 5083674 (nl 5083545 0x64e0bdf78 0x64e0bdf78) (nl 5083675 0x70c8bdf78 0x45c4bdf78)))) (N 5083790 (N 5083703 (N 5083701 (L 0x25c4bdf78) (nl 5083702 0x70c8bdf78 0x46c2bdf78)) (N 5083730 (L 0x26c2bdf78) (nl 5083760 0x70c4bdf78 0x708cbdf78))) (N 5083828 (N 5083824 (L 0x704cbdf78) (nl 5083827 0x61e0bdf78 0x43e0bdf78)) (N 5083854 (nl 5083829 0x23e0bdf78 0x203c8bdf7a) (nl 5083855 0x61e0bdf78 0x45e0bdf78))))) (N 5083978 (N 5083944 (N 5083886 (N 5083884 (L 0x25e0bdf78) (nl 5083885 0x708cbdf78 0x2c586bdf78)) (N 5083914 (L 0x2a586bdf78) (nl 5083915 0x704cbdf78 0x2c546bdf78))) (N 5083947 (N 5083945 (L 0x61e0bdf78) (nl 5083946 0x45e0bdf78 0x25e0bdf78)) (N 5083949 (nl 5083948 0x43e0bdf78 0x23e0bdf78) (nl 5083977 0x206c2bdf7a 0x438abdf78)))) (N 5084724 (N 5084037 (N 5083979 (L 0x238abdf78) (nl 5084007 0x2038abdf7a 0x434abdf78)) (N 5084038 (L 0x7c38cbdf6c) (nl 5084039 0x7a38cbdf6c 0x20586bdf7a))) (N 5084729 (N 5084727 (L 0x68e191f78) (nl 5084728 0x4ae191f78 0x2ae191f78)) (N 5084755 (nl 5084754 0x206d191f7a 0x68e191f78) (nl 5084756 0x4ce191f78 0x2ce191f78)))))) (N 5086461 (N 5085566 (N 5085507 (N 5084815 (N 5084786 (L 0x709991f78) (nl 5084814 0x259989f78 0x705991f78)) (N 5084816 (L 0x455989f78) (nl 5085504 0x255989f78 0x68c9c1f78))) (N 5085534 (N 5085508 (L 0x4ac9c1f78) (nl 5085509 0x2ac9c1f78 0x20ac991f7a)) (N 5085536 (nl 5085535 0x68c5c1f78 0x4cc5c1f78) (nl 5085564 0x2cc5c1f78 0x688dc1f78)))) (N 5086378 (N 5085596 (N 5085594 (L 0x2c8dc1f78) (nl 5085595 0x684dc1f78 0x4c4dc1f78)) (N 5086374 (L 0x2c4dc1f78) (nl 5086377 0x68c9c1f78 0x4ac9c1f78))) (N 5086430 (N 5086379 (L 0x2ac9c1f78) (nl 5086401 0x20ac991f7a 0x68c9c1f78)) (N 5086432 (nl 5086431 0x68c5c1f78 0x68c5c1f78) (nl 5086433 0x4cc5c1f78 0x2cc5c1f78))))) (N 5087360 (N 5087275 (N 5086492 (N 5086463 (L 0x688dc1f78) (nl 5086491 0x2c8dc1f78 0x684dc1f78)) (N 5086493 (L 0x4c4dc1f78) (nl 5087274 0x2c4dc1f78 0x68c9c1f78))) (N 5087301 (N 5087276 (L 0x4cc9c1f78) (nl 5087300 0x2cc9c1f78 0x68c9c1f78)) (N 5087303 (nl 5087302 0x68c9c1f78 0x4cc9c1f78) (nl 5087330 0x2cc9c1f78 0x68c5c1f78)))) (N 5088290 (N 5088176 (N 5087390 (L 0x688dc1f78) (nl 5088174 0x684dc1f78 0x70d119f78)) (N 5088203 (nl 5088201 0x29c919f78 0x70d119f78) (nl 5088230 0x2ac919f78 0x70d119f78))) (N 5089076 (N 5089074 (L 0x705919f78) (nl 5089075 0x70d099f78 0x49c899f78)) (N 5089102 (nl 5089101 0x29c899f78 0x70d099f78) (nl 5089103 0x4ac899f78 0x2ac899f78))))))) (N 5092915 (N 5091089 (N 5090308 (N 5090246 (N 5090124 (N 5089160 (L 0x70d099f78) (nl 5089190 0x709899f78 0x705899f78)) (N 5090244 (L 0x68e191f78) (nl 5090245 0x68e191f78 0x4ce191f78))) (N 5090249 (N 5090247 (L 0x2ce191f78) (nl 5090248 0x4ae191f78 0x2ae191f78)) (N 5090279 (nl 5090278 0x206d191f7a 0x239991f78) (nl 5090307 0x2069391f7a 0x435991f78)))) (N 5091055 (N 5091027 (N 5090309 (L 0x235991f78) (nl 5091021 0x2065391f7a 0x68e191f78)) (N 5091028 (L 0x4ae191f78) (nl 5091054 0x2ae191f78 0x68e191f78))) (N 5091058 (N 5091056 (L 0x4ce191f78) (nl 5091057 0x2ce191f78 0x4ae191f78)) (N 5091084 (nl 5091059 0x2ae191f78 0x206d191f7a) (nl 5091088 0x709991f78 0x239991f78))))) (N 5091955 (N 5091924 (N 5091118 (N 5091114 (L 0x2069591f7a) (nl 5091117 0x705991f78 0x435991f78)) (N 5091119 (L 0x235991f78) (nl 5091920 0x2065591f7a 0x68e189f78))) (N 5091927 (N 5091925 (L 0x68e189f78) (nl 5091926 0x4ce189f78 0x2ce189f78)) (N 5091929 (nl 5091928 0x4ae189f78 0x2ae189f78) (nl 5091954 0x206d189f7a 0x68e189f78)))) (N 5092824 (N 5091986 (N 5091956 (L 0x4ce189f78) (nl 5091984 0x2ce189f78 0x709989f78)) (N 5092015 (nl 5092014 0x259989f78 0x705989f78) (nl 5092016 0x455989f78 0x255989f78))) (N 5092854 (N 5092828 (L 0x68e119f78) (nl 5092829 0x2ae119f78 0x203d119f7a)) (N 5092886 (nl 5092856 0x68e119f78 0x2ce119f78) (nl 5092914 0x25990df78 0x705919f78)))))) (N 5094807 (N 5093815 (N 5093754 (N 5093727 (N 5092916 (L 0x45590df78) (nl 5093724 0x25590df78 0x68e099f78)) (N 5093728 (L 0x4ae099f78) (nl 5093729 0x2ae099f78 0x203d099f7a))) (N 5093784 (N 5093755 (L 0x68e099f78) (nl 5093756 0x4ce099f78 0x2ce099f78)) (N 5093786 (nl 5093785 0x709899f78 0x45988df78) (nl 5093814 0x25988df78 0x705899f78)))) (N 5094684 (N 5094654 (N 5094627 (L 0x45588df78) (nl 5094628 0x4ac9c1f78 0x2ac9c1f78)) (N 5094655 (L 0x61d1c1f78) (nl 5094656 0x4cc5c1f78 0x2cc5c1f78))) (N 5094747 (N 5094714 (L 0x6199c1f78) (nl 5094744 0x6159c1f78 0x61d1c1f78)) (N 5094749 (nl 5094748 0x4ac3c1f78 0x2ac3c1f78) (nl 5094778 0x206c3a1f7a 0x2399c1f78))))) (N 5095678 (N 5095644 (N 5094839 (N 5094808 (L 0x4359c1f78) (nl 5094838 0x2359c1f78 0x2395c1f78)) (N 5094868 (L 0x2069591f7a) (nl 5094869 0x2355c1f78 0x2065591f7a))) (N 5095647 (N 5095645 (L 0x61d1c1f78) (nl 5095646 0x4cc3c1f78 0x2cc3c1f78)) (N 5095649 (nl 5095648 0x4ac3c1f78 0x2ac3c1f78) (nl 5095676 0x206c3a1f7a 0x2599c1f78)))) (N 5096546 (N 5095707 (N 5095679 (L 0x2399c1f78) (nl 5095706 0x2069989f7a 0x2559c1f78)) (N 5095709 (nl 5095708 0x4359c1f78 0x2359c1f78) (nl 5096544 0x2065989f7a 0x61e131f78))) (N 5096578 (N 5096548 (L 0x25e131f78) (nl 5096549 0x23e131f78 0x206c331f7a)) (N 5096608 (nl 5096607 0x238b31f78 0x434b31f78) (nl 5096609 0x234b31f78 0x2034b31f7a)))))))) (N 5146107 (N 5121869 (N 5099307 (N 5098347 (N 5097477 (N 5097447 (N 5097445 (L 0x61e0b1f78) (nl 5097446 0x45e0b1f78 0x25e0b1f78)) (N 5097448 (L 0x43e0b1f78) (nl 5097449 0x23e0b1f78 0x206c2b1f7a))) (N 5097507 (N 5097478 (L 0x438ab1f78) (nl 5097479 0x238ab1f78 0x2038ab1f7a)) (N 5098345 (nl 5098344 0x434ab1f78 0x61d1c1f78) (nl 5098346 0x4cc3c1f78 0x2cc3c1f78)))) (N 5098408 (N 5098378 (N 5098348 (L 0x4ac3c1f78) (nl 5098349 0x2ac3c1f78 0x206c3a1f7a)) (N 5098379 (L 0x2399c1f78) (nl 5098407 0x2069985f7a 0x4359c1f78))) (N 5098439 (N 5098409 (L 0x2359c1f78) (nl 5098438 0x2065985f7a 0x2395c1f78)) (N 5098469 (nl 5098468 0x2069585f7a 0x2355c1f78) (nl 5099278 0x2065585f7a 0x238b31f78))))) (N 5118021 (N 5100237 (N 5099368 (N 5099308 (L 0x434b31f78) (nl 5099338 0x234b31f78 0x5239319f78)) (N 5099369 (L 0x5235319f78) (nl 5100207 0x2064731f7a 0x434ab1f78))) (N 5101138 (N 5100238 (L 0x5439299f78) (nl 5100239 0x5239299f78 0x20686b1f7a)) (N 5101169 (nl 5101168 0x7a38d31f6c 0x7a34d31f6c) (nl 5117124 0x2054729f7a 0x38e1a3278)))) (N 5121748 (N 5121654 (N 5118920 (L 0x38e1a3278) (nl 5121628 0x38e1a3278 0x38d1c3278)) (N 5121714 (nl 5121656 0x38d1c3278 0x38d1c3278) (nl 5121744 0x6871c3278 0x38d1c3278))) (N 5121807 (N 5121749 (L 0x38d1c3278) (nl 5121778 0x20671a327a 0x2ab1c3278)) (N 5121838 (nl 5121808 0x4a71c3278 0x2a71c3278) (nl 5121868 0x2ab1c3278 0x2a71c3278)))))) (N 5144004 (N 5123608 (N 5122678 (N 5122648 (N 5122644 (L 0x20c65a327a) (nl 5122646 0x38d1c3278 0x38d1c3278)) (N 5122649 (L 0x38d1c3278) (nl 5122676 0x20671a327a 0x2cb1c3278))) (N 5122708 (N 5122706 (L 0x2ab1c3278) (nl 5122707 0x2c71c3278 0x4a71c3278)) (N 5123546 (nl 5122709 0x2a71c3278 0x20a69a327a) (nl 5123548 0x2ce163278 0x2ae163278)))) (N 5124448 (N 5124445 (N 5123609 (L 0x235963278) (nl 5124444 0x206596317a 0x68e0e3278)) (N 5124446 (L 0x4ce0e3278) (nl 5124447 0x2ce0e3278 0x4ae0e3278))) (N 5124479 (N 5124449 (L 0x2ae0e3278) (nl 5124478 0x20ad0d327a 0x2398e3278)) (N 5124508 (nl 5124507 0x20698e317a 0x4358e3278) (nl 5124509 0x2358e3278 0x20658e317a))))) (N 5145207 (N 5145054 (N 5144901 (N 5144244 (L 0x38c9a3878) (nl 5144246 0x38d193878 0x34d1a3878)) (N 5144930 (L 0x38c9a3878) (nl 5145028 0x38c5a3878 0x32d1a3878))) (N 5145144 (N 5145056 (L 0x38d193878) (nl 5145114 0x34d1a3878 0x6869a3878)) (N 5145149 (nl 5145148 0x38d193878 0x32d1a3878) (nl 5145178 0x20a719327a 0x2aa9a3878)))) (N 5146044 (N 5145268 (N 5145208 (L 0x4a69a3878) (nl 5145238 0x2a69a3878 0x2aa5a3878)) (N 5145924 (nl 5145269 0x2a65a3878 0x20c65a327a) (nl 5145926 0x38d18b878 0x34d1a3878))) (N 5146049 (N 5146046 (L 0x38d18b878) (nl 5146048 0x34d1a3878 0x32d1a3878)) (N 5146078 (nl 5146076 0x20c718b27a 0x2ca9a3878) (nl 5146106 0x2aa9a3878 0x2c69a3878))))))) (N 5172988 (N 5171244 (N 5147849 (N 5147009 (N 5146946 (N 5146108 (L 0x4a69a3878) (nl 5146109 0x2a69a3878 0x20a69a327a)) (N 5146948 (L 0x34d133878) (nl 5147008 0x32d133878 0x2a711b878))) (N 5147845 (N 5147724 (L 0x206712b27a) (nl 5147844 0x68e0b3878 0x68e0b3878)) (N 5147847 (nl 5147846 0x54d0b3878 0x34d0b3878) (nl 5147848 0x52d0b3878 0x32d0b3878)))) (N 5170974 (N 5147907 (N 5147878 (L 0x206d0b387a) (nl 5147879 0x2ab09b878 0x206b0ab27a)) (N 5147908 (L 0x4a709b878) (nl 5147909 0x2a709b878 0x20670ab27a))) (N 5171128 (N 5171001 (L 0x38c9a3878) (nl 5171030 0x38c9a3878 0x38c5a3878)) (N 5171156 (nl 5171154 0x32d1a3878 0x38d193878) (nl 5171214 0x34d1a3878 0x6869a3878))))) (N 5172059 (N 5171338 (N 5171278 (N 5171248 (L 0x38d193878) (nl 5171249 0x32d1a3878 0x20a719327a)) (N 5171307 (L 0x2aa9a3878) (nl 5171308 0x4a69a3878 0x2a69a3878))) (N 5172051 (N 5171368 (L 0x2aa5a3878) (nl 5171369 0x2a65a3878 0x20c65a327a)) (N 5172054 (nl 5172053 0x38d193878 0x34d1a3878) (nl 5172058 0x38d193878 0x32d1a3878)))) (N 5172928 (N 5172118 (N 5172088 (L 0x20a719327a) (nl 5172117 0x2aa9a3878 0x4a69a3878)) (N 5172923 (nl 5172921 0x2a69a3878 0x38d18b878) (nl 5172924 0x34d1a3878 0x38d18b878))) (N 5172956 (N 5172929 (L 0x32d1a3878) (nl 5172954 0x20c718b27a 0x38d18b878)) (N 5172959 (nl 5172958 0x34d1a3878 0x32d1a3878) (nl 5172986 0x20c718b27a 0x2ca9a3878)))))) (N 5174817 (N 5174721 (N 5173019 (N 5173016 (N 5173014 (L 0x2aa9a3878) (nl 5173015 0x6869a3878 0x4c69a3878)) (N 5173017 (L 0x2c69a3878) (nl 5173018 0x4a69a3878 0x2a69a3878))) (N 5173858 (N 5173828 (L 0x20a69a327a) (nl 5173856 0x32d133878 0x34d133878)) (N 5173918 (nl 5173914 0x32d133878 0x686933878) (nl 5173919 0x2a711b878 0x206712b27a)))) (N 5174757 (N 5174754 (N 5174727 (L 0x68e0b3878) (nl 5174728 0x52d0b3878 0x32d0b3878)) (N 5174755 (L 0x68e0b3878) (nl 5174756 0x54d0b3878 0x34d0b3878))) (N 5174784 (N 5174758 (L 0x52d0b3878) (nl 5174759 0x32d0b3878 0x206d0b387a)) (N 5174789 (nl 5174788 0x68a8b3878 0x2ab09b878) (nl 5174814 0x206b0ab27a 0x6868b3878))))) (N 5198307 (N 5198244 (N 5198000 (N 5174818 (L 0x4a709b878) (nl 5174819 0x2a709b878 0x20670ab27a)) (N 5198124 (L 0x38c9a3878) (nl 5198126 0x38d193878 0x34d1a3878))) (N 5198249 (N 5198246 (L 0x38d193878) (nl 5198248 0x34d1a3878 0x32d1a3878)) (N 5198278 (nl 5198276 0x20c719317a 0x2ca9a3878) (nl 5198306 0x2aa9a3878 0x2c69a3878)))) (N 5199029 (N 5199021 (N 5198308 (L 0x4a69a3878) (nl 5198309 0x2a69a3878 0x20c69a317a)) (N 5199024 (nl 5199023 0x38d193878 0x34d1a3878) (nl 5199028 0x38d193878 0x32d1a3878))) (N 5199058 (N 5199054 (L 0x20c719317a) (nl 5199056 0x38d193878 0x34d1a3878)) (N 5199086 (nl 5199059 0x32d1a3878 0x20c719317a) (nl 5199088 0x2ca9a3878 0x2aa9a3878)))))))))) (N 5478207 (N 5313478 (N 5254824 (N 5227916 (N 5201727 (N 5199986 (N 5199920 (N 5199117 (N 5199115 (L 0x6869a3878) (nl 5199116 0x4c69a3878 0x2c69a3878)) (N 5199118 (L 0x4a69a3878) (nl 5199119 0x2a69a3878 0x20c69a317a))) (N 5199928 (N 5199924 (L 0x38d18b878) (nl 5199926 0x38d18b878 0x34d1a3878)) (N 5199954 (nl 5199929 0x32d1a3878 0x20c718b17a) (nl 5199956 0x38d18b878 0x34d1a3878)))) (N 5200856 (N 5200016 (N 5200014 (L 0x2ca9a3878) (nl 5200015 0x6869a3878 0x4c69a3878)) (N 5200826 (L 0x2c69a3878) (nl 5200828 0x34d133878 0x32d133878))) (N 5201720 (N 5200914 (L 0x34d133878) (nl 5200916 0x686933878 0x2c711b878)) (N 5201725 (nl 5201724 0x68e0b3878 0x68e0b3878) (nl 5201726 0x54d0b3878 0x34d0b3878))))) (N 5225308 (N 5201784 (N 5201754 (N 5201728 (L 0x52d0b3878) (nl 5201729 0x32d0b3878 0x206d0b387a)) (N 5201755 (L 0x68e0b3878) (nl 5201756 0x54d0b3878 0x34d0b3878))) (N 5201815 (N 5201786 (L 0x68a8b3878) (nl 5201814 0x2cb09b878 0x6868b3878)) (N 5225246 (nl 5201816 0x4c709b878 0x2c709b878) (nl 5225248 0x2ce1a2a78 0x2ae1a2a78)))) (N 5226118 (N 5226056 (N 5225309 (L 0x2359a2a78) (nl 5226028 0x20659a297a 0x2ae1a2a78)) (N 5226058 (L 0x2ce1a2a78) (nl 5226114 0x2ae1a2a78 0x7059a2a78))) (N 5226928 (N 5226119 (L 0x2359a2a78) (nl 5226926 0x20659a297a 0x2ce1a2a78)) (N 5227014 (nl 5226956 0x2ae1a2a78 0x2ce1a2a78) (nl 5227016 0x7059a2a78 0x2559a2978)))))) (N 5253055 (N 5252246 (N 5228786 (N 5228729 (N 5228724 (L 0x25590e978) (nl 5228728 0x68e0b2a78 0x2ae09aa78)) (N 5228754 (L 0x206d0aaa7a) (nl 5228756 0x68e0b2a78 0x2ce09a978))) (N 5228816 (N 5228814 (L 0x25988e978) (nl 5228815 0x70589a978 0x45588e978)) (N 5252244 (nl 5252124 0x25588e978 0x68e1a1a78) (nl 5252245 0x68e1a1a78 0x4ce1a1a78)))) (N 5252307 (N 5252249 (N 5252247 (L 0x2ce1a1a78) (nl 5252248 0x4ae1a1a78 0x2ae1a1a78)) (N 5252278 (L 0x20ad191a7a) (nl 5252279 0x2399a1a78 0x20699a197a))) (N 5253021 (N 5252308 (L 0x4359a1a78) (nl 5252309 0x2359a1a78 0x20659a197a)) (N 5253028 (nl 5253027 0x68e1a1a78 0x4ae1a1a78) (nl 5253054 0x2ae1a1a78 0x68e1a1a78))))) (N 5253924 (N 5253088 (N 5253058 (N 5253056 (L 0x4ce1a1a78) (nl 5253057 0x2ce1a1a78 0x4ae1a1a78)) (N 5253059 (L 0x2ae1a1a78) (nl 5253084 0x20ad191a7a 0x7099a1a78))) (N 5253117 (N 5253089 (L 0x2399a1a78) (nl 5253114 0x20699a197a 0x7059a1a78)) (N 5253119 (nl 5253118 0x4359a1a78 0x2359a1a78) (nl 5253920 0x20659a197a 0x68e1a1a78)))) (N 5253955 (N 5253927 (N 5253925 (L 0x68e1a1a78) (nl 5253926 0x4ce1a1a78 0x2ce1a1a78)) (N 5253929 (nl 5253928 0x4ae1a1a78 0x2ae1a1a78) (nl 5253954 0x20cd189a7a 0x68e1a1a78))) (N 5253986 (N 5253956 (L 0x4ce1a1a78) (nl 5253984 0x2ce1a1a78 0x7099a1a78)) (N 5254015 (nl 5254014 0x2599a1978 0x7059a1a78) (nl 5254016 0x4559a1978 0x2559a1978))))))) (N 5287468 (N 5280114 (N 5255754 (N 5254914 (N 5254854 (N 5254828 (L 0x68e131a78) (nl 5254829 0x2ae119a78 0x206d129a7a)) (N 5254856 (L 0x68e131a78) (nl 5254886 0x2ce119978 0x25990d978))) (N 5255724 (N 5254915 (L 0x705919978) (nl 5254916 0x45590d978 0x25590d978)) (N 5255728 (nl 5255727 0x68e0b1a78 0x4ae099a78) (nl 5255729 0x2ae099a78 0x206d0a9a7a)))) (N 5255814 (N 5255784 (N 5255755 (L 0x68e0b1a78) (nl 5255756 0x4ce099978 0x2ce099978)) (N 5255785 (L 0x709899978) (nl 5255786 0x45988d978 0x25988d978))) (N 5279246 (N 5255815 (L 0x705899978) (nl 5279244 0x45588d978 0x38e193478)) (N 5280054 (nl 5280028 0x34e1a3478 0x32e1a3478) (nl 5280056 0x38e193478 0x34e1a3478))))) (N 5284706 (N 5283749 (N 5282724 (N 5280924 (L 0x7069a3478) (nl 5280926 0x38e18b478 0x34e1a3478)) (N 5283744 (L 0x70e0b3478) (nl 5283748 0x38d1c3278 0x32d1c3478))) (N 5283808 (N 5283778 (L 0x20671a327a) (nl 5283807 0x2aa9c3478 0x4a69c3478)) (N 5284646 (nl 5284644 0x2a69c3478 0x38d1c3278) (nl 5284676 0x34d1c3478 0x2ca9c3478)))) (N 5287348 (N 5286445 (N 5285546 (L 0x2c69c3478) (nl 5286444 0x2ce153478 0x68e0d3478)) (N 5287344 (nl 5286446 0x4ce0d3478 0x2ce0d3478) (nl 5287346 0x38d1c3278 0x34d1c3478))) (N 5287407 (N 5287349 (L 0x32d1c3478) (nl 5287378 0x20671a327a 0x2aa9c3478)) (N 5287409 (nl 5287408 0x4a69c3478 0x2a69c3478) (nl 5287438 0x20a69a327a 0x2aa5c3478)))))) (N 5311554 (N 5307921 (N 5289208 (N 5288368 (N 5287469 (L 0x2a65c3478) (nl 5288308 0x20c65a327a 0x235953478)) (N 5288369 (L 0x235553478) (nl 5289207 0x206555347a 0x4358d3478))) (N 5289268 (N 5289238 (L 0x2358d3478) (nl 5289239 0x2394d3478 0x20694d347a)) (N 5307051 (nl 5289269 0x2354d3478 0x20654d347a) (nl 5307053 0x38e193478 0x34e1a3478)))) (N 5310688 (N 5310654 (N 5307923 (L 0x38e18b478) (nl 5309721 0x34e1a3478 0x70e0b3478)) (N 5310658 (L 0x38d1c3278) (nl 5310659 0x32d1c3478 0x20671a327a))) (N 5310748 (N 5310717 (L 0x2aa9c3478) (nl 5310718 0x4a69c3478 0x2a69c3478)) (N 5310868 (nl 5310838 0x32d1c3478 0x2aa5c3478) (nl 5310869 0x2a65c3478 0x20c65a327a))))) (N 5311709 (N 5311644 (N 5311614 (N 5311556 (L 0x38d1c3278) (nl 5311586 0x34d1c3478 0x2ca9c3478)) (N 5311615 (L 0x6869c3478) (nl 5311616 0x4c69c3478 0x2c69c3478))) (N 5311649 (N 5311646 (L 0x38d1c3278) (nl 5311648 0x34d1c3478 0x32d1c3478)) (N 5311707 (nl 5311678 0x20671a327a 0x2aa9c3478) (nl 5311708 0x4a69c3478 0x2a69c3478)))) (N 5312668 (N 5311769 (N 5311738 (L 0x20a69a327a) (nl 5311768 0x2aa5c3478 0x2a65c3478)) (N 5312548 (nl 5312514 0x20c65a327a 0x705953478) (nl 5312608 0x2ae153478 0x235953478))) (N 5313444 (N 5312669 (L 0x235553478) (nl 5313414 0x206555347a 0x7058d3478)) (N 5313448 (nl 5313447 0x68e0d3478 0x4ae0d3478) (nl 5313449 0x2ae0d3478 0x20ad0d327a)))))))) (N 5392707 (N 5340506 (N 5337838 (N 5337656 (N 5313569 (N 5313538 (N 5313507 (L 0x2398d3478) (nl 5313508 0x4358d3478 0x2358d3478)) (N 5313539 (L 0x2394d3478) (nl 5313568 0x20694d347a 0x2354d3478))) (N 5337624 (N 5334920 (L 0x20654d347a) (nl 5336720 0x38e18b478 0x70e0b3478)) (N 5337629 (nl 5337628 0x38d1c3178 0x32d1c3478) (nl 5337654 0x20671a317a 0x38d1c3178)))) (N 5337746 (N 5337715 (N 5337686 (L 0x34d1c3478) (nl 5337714 0x2ca9c3478 0x6869c3478)) (N 5337716 (L 0x4c69c3478) (nl 5337744 0x2c69c3478 0x38d1c3178))) (N 5337778 (N 5337748 (L 0x34d1c3478) (nl 5337749 0x32d1c3478 0x20671a317a)) (N 5337808 (nl 5337807 0x2aa9c3478 0x4a69c3478) (nl 5337809 0x2a69c3478 0x20c69a317a))))) (N 5339546 (N 5338649 (N 5338644 (N 5337868 (L 0x2aa5c3478) (nl 5337869 0x2a65c3478 0x20c65a317a)) (N 5338646 (L 0x38d1c3178) (nl 5338648 0x34d1c3478 0x32d1c3478))) (N 5338706 (N 5338676 (L 0x20671a317a) (nl 5338678 0x2ca9c3478 0x2aa9c3478)) (N 5338708 (nl 5338707 0x2c69c3478 0x4a69c3478) (nl 5338709 0x2a69c3478 0x20c69a317a)))) (N 5340446 (N 5339608 (N 5339548 (L 0x2ce153478) (nl 5339606 0x2ae153478 0x255353478)) (N 5340444 (nl 5339609 0x235953478 0x206535347a) (nl 5340445 0x68e0d3478 0x4ce0d3478))) (N 5340449 (N 5340447 (L 0x2ce0d3478) (nl 5340448 0x4ae0d3478 0x2ae0d3478)) (N 5340478 (nl 5340476 0x20cd0d317a 0x2592d3478) (nl 5340479 0x2398d3478 0x20692d347a)))))) (N 5391628 (N 5365706 (N 5364714 (N 5340509 (N 5340507 (L 0x2552d3478) (nl 5340508 0x4358d3478 0x2358d3478)) (N 5364628 (L 0x20652d347a) (nl 5364656 0x32d1c2678 0x34d1c2678))) (N 5364868 (N 5364748 (L 0x6869c2678) (nl 5364808 0x32d1c2678 0x2a71c2378)) (N 5365646 (nl 5364869 0x2a71c2378 0x20665a267a) (nl 5365648 0x34d1c2678 0x32d1c2678)))) (N 5367448 (N 5366608 (N 5365708 (L 0x2c71c2378) (nl 5365709 0x2a71c2378 0x20669a257a)) (N 5367444 (L 0x235962378) (nl 5367446 0x68e0d2678 0x2ce0e2378))) (N 5367507 (N 5367449 (L 0x2ae0e2378) (nl 5367478 0x206d0d257a 0x2398e2378)) (N 5367509 (nl 5367508 0x4358e2378 0x2358e2378) (nl 5391627 0x20358e237a 0x52d1c1678))))) (N 5391838 (N 5391744 (N 5391656 (N 5391654 (L 0x32d1c1678) (nl 5391655 0x68e1c1678 0x54d1c1678)) (N 5391684 (L 0x34d1c1678) (nl 5391714 0x68a9c1678 0x6869c1678))) (N 5391749 (N 5391747 (L 0x68e1c1678) (nl 5391748 0x52d1c1678 0x32d1c1678)) (N 5391807 (nl 5391778 0x206d1c167a 0x2ab1c1378) (nl 5391808 0x4a71c1378 0x2a71c1378)))) (N 5392647 (N 5391869 (N 5391839 (L 0x2ab1c1378) (nl 5391868 0x206a5a167a 0x2a71c1378)) (N 5392645 (nl 5392644 0x20665a167a 0x68e1c1678) (nl 5392646 0x54d1c1678 0x34d1c1678))) (N 5392676 (N 5392648 (L 0x52d1c1678) (nl 5392649 0x32d1c1678 0x206d1c167a)) (N 5392679 (nl 5392678 0x2cb1c1378 0x2ab1c1378) (nl 5392706 0x206a9a157a 0x2c71c1378))))))) (N 5423369 (N 5419644 (N 5394446 (N 5393549 (N 5393544 (N 5392708 (L 0x4a71c1378) (nl 5392709 0x2a71c1378 0x20669a157a)) (N 5393546 (L 0x68e151678) (nl 5393548 0x2ce161378 0x2ae161378))) (N 5393608 (N 5393578 (L 0x206d15157a) (nl 5393607 0x239961378 0x435961378)) (N 5394444 (nl 5393609 0x235961378 0x203596137a) (nl 5394445 0x68e0d1678 0x4ce0e1378)))) (N 5394479 (N 5394449 (N 5394447 (L 0x2ce0e1378) (nl 5394448 0x4ae0e1378 0x2ae0e1378)) (N 5394477 (L 0x206d0d157a) (nl 5394478 0x4398e1378 0x2398e1378))) (N 5418748 (N 5394507 (L 0x20398e137a) (nl 5418654 0x4358e1378 0x31d1a3878)) (N 5418868 (nl 5418838 0x32d1a3878 0x2aa5a3878) (nl 5418869 0x2a65a3878 0x20665a347a))))) (N 5421449 (N 5419708 (N 5419649 (N 5419646 (L 0x31d1a3878) (nl 5419648 0x34d1a3878 0x32d1a3878)) (N 5419678 (L 0x20663a347a) (nl 5419707 0x2aa9a3878 0x4a69a3878))) (N 5420608 (N 5419709 (L 0x2a69a3878) (nl 5420548 0x20669a347a 0x2ad153878)) (N 5421447 (nl 5421444 0x235963878 0x68d0d3878) (nl 5421448 0x4ad0d3878 0x2ad0d3878)))) (N 5422378 (N 5421508 (N 5421478 (L 0x206d0d347a) (nl 5421507 0x2398e3878 0x4358e3878)) (N 5422348 (nl 5422344 0x2358e3878 0x31d1a3878) (nl 5422349 0x32d1a3878 0x20663a347a))) (N 5422438 (N 5422407 (L 0x2aa9a3878) (nl 5422408 0x4a69a3878 0x2a69a3878)) (N 5422469 (nl 5422468 0x2aa5a3878 0x2a65a3878) (nl 5423368 0x20665a347a 0x235563878)))))) (N 5449407 (N 5447606 (N 5425169 (N 5424268 (N 5424238 (L 0x206555347a) (nl 5424239 0x2394e3878 0x20694d347a)) (N 5424269 (L 0x2354e3878) (nl 5425168 0x20654d347a 0x235563878))) (N 5446646 (N 5426069 (L 0x205554b47a) (nl 5446644 0x20554cb47a 0x31d1a3878)) (N 5446706 (nl 5446676 0x34d1a3878 0x2ca9a3878) (nl 5447546 0x2c69a3878 0x2cd153878)))) (N 5449344 (N 5448446 (N 5448444 (L 0x255963878) (nl 5448445 0x68d0d3878 0x4cd0d3878)) (N 5448476 (L 0x2cd0d3878) (nl 5448506 0x2598e3878 0x2558e3878))) (N 5449349 (N 5449346 (L 0x31d1a3878) (nl 5449348 0x34d1a3878 0x32d1a3878)) (N 5449378 (nl 5449376 0x20663a347a 0x2ca9a3878) (nl 5449406 0x2aa9a3878 0x2c69a3878))))) (N 5451238 (N 5450308 (N 5449438 (N 5449408 (L 0x4a69a3878) (nl 5449409 0x2a69a3878 0x20669a347a)) (N 5449468 (L 0x2aa5a3878) (nl 5449469 0x2a65a3878 0x20665a347a))) (N 5450369 (N 5450309 (L 0x235963878) (nl 5450368 0x206535347a 0x235563878)) (N 5451208 (nl 5451207 0x206555347a 0x4358e3878) (nl 5451209 0x2358e3878 0x20652d347a)))) (N 5476348 (N 5451269 (N 5451239 (L 0x2394e3878) (nl 5451268 0x20694d347a 0x2354e3878)) (N 5475446 (nl 5475444 0x20654d347a 0x68e0b2a78) (nl 5476346 0x25e0b2c78 0x2cd1c2a78))) (N 5476468 (N 5476408 (L 0x2ad1c2a78) (nl 5476409 0x2359c2c78 0x20653a2a7a)) (N 5477308 (nl 5476469 0x2355c2c78 0x20655a2a7a) (nl 5477368 0x234b32c78 0x2a35362378))))))))) (N 5957844 (N 5894754 (N 5533168 (N 5504338 (N 5503349 (N 5502445 (N 5478268 (N 5478208 (L 0x434ab2c78) (nl 5478238 0x234ab2c78 0x2a392e2378)) (N 5478269 (L 0x2a352e2378) (nl 5502444 0x20646b2c7a 0x68e0b1a78))) (N 5503345 (N 5502446 (L 0x45e0b1c78) (nl 5503344 0x25e0b1c78 0x68d1c1a78)) (N 5503347 (nl 5503346 0x4cd1c1a78 0x2cd1c1a78) (nl 5503348 0x4ad1c1a78 0x2ad1c1a78)))) (N 5503438 (N 5503407 (N 5503378 (L 0x206d1a1a7a) (nl 5503379 0x2399c1c78 0x20693a1a7a)) (N 5503408 (L 0x4359c1c78) (nl 5503409 0x2359c1c78 0x20653a1a7a))) (N 5503469 (N 5503439 (L 0x2395c1c78) (nl 5503468 0x20695a1a7a 0x2355c1c78)) (N 5504307 (nl 5504278 0x20655a1a7a 0x238b31c78) (nl 5504308 0x434b31c78 0x234b31c78))))) (N 5530408 (N 5505239 (N 5505207 (N 5504368 (L 0x2a39361378) (nl 5504369 0x2a35361378 0x2064731c7a)) (N 5505237 (L 0x434ab1c78) (nl 5505238 0x2c392e1378 0x2a392e1378))) (N 5530348 (N 5530344 (L 0x20686b1c7a) (nl 5530346 0x31d1a3878 0x34d1a3878)) (N 5530378 (nl 5530349 0x32d1a3878 0x20663a347a) (nl 5530407 0x2aa9a3878 0x4a69a3878)))) (N 5531369 (N 5530468 (N 5530409 (L 0x2a69a3878) (nl 5530438 0x20669a347a 0x2aa5a3878)) (N 5531308 (nl 5530469 0x2a65a3878 0x20665a347a) (nl 5531368 0x235963878 0x235563878))) (N 5532238 (N 5532207 (L 0x206555347a) (nl 5532208 0x4358e3878 0x2358e3878)) (N 5532268 (nl 5532239 0x2394e3878 0x20694d347a) (nl 5532269 0x2354e3878 0x20654d347a)))))) (N 5876728 (N 5587168 (N 5559269 (N 5558368 (N 5533169 (L 0x235563878) (nl 5534069 0x205554b47a 0x20554cb47a)) (N 5559238 (L 0x529710e378) (nl 5559268 0x529b08e378 0x529708e378))) (N 5586237 (N 5560168 (L 0x20646b2c7a) (nl 5561069 0x5235362378 0x20546aac7a)) (N 5586239 (nl 5586238 0x549b08d378 0x529b08d378) (nl 5587138 0x20686b1c7a 0x5239361378)))) (N 5866914 (N 5615069 (N 5587169 (L 0x5235361378) (nl 5614168 0x2054729c7a 0xa3534a47a)) (N 5866828 (L 0x20546aac7a) (nl 5866856 0x23c8bef5c 0x25c4bef5c))) (N 5867068 (N 5866948 (L 0x614cbef5c) (nl 5867008 0x23c2bef5c 0x234abef5c)) (N 5874118 (nl 5873308 0x7a34cbef5c 0x235992f5c) (nl 5875016 0x235992f5c 0x25598af5c))))) (N 5893827 (N 5880508 (N 5877868 (N 5876756 (L 0x2ac89af5c) (nl 5876814 0x2cc49af5c 0x61589af5c)) (N 5878708 (L 0x235592f5c) (nl 5880448 0x23598af5c 0x23c2b2f5c))) (N 5883268 (N 5881408 (L 0x234ab2f5c) (nl 5881468 0x235986f5c 0x235586f5c)) (N 5893701 (nl 5893674 0x523529af5c 0x61c8bdf5c) (nl 5893730 0x62c8bdf5c 0x64c4bdf5c)))) (N 5893944 (N 5893855 (N 5893828 (L 0x43c8bdf5c) (nl 5893854 0x23c8bdf5c 0x61c4bdf5c)) (N 5893884 (nl 5893856 0x45c4bdf5c 0x25c4bdf5c) (nl 5893914 0x618cbdf5c 0x614cbdf5c))) (N 5893978 (N 5893947 (L 0x61c2bdf5c) (nl 5893948 0x43c2bdf5c 0x23c2bdf5c)) (N 5894038 (nl 5894007 0x238abdf5c 0x434abdf5c) (nl 5894728 0x7a38cbdf5c 0x2ac991f5c))))))) (N 5904838 (N 5901054 (N 5897301 (N 5895594 (N 5895508 (N 5894756 (L 0x61d191f5c) (nl 5894814 0x2cc591f5c 0x615991f5c)) (N 5895534 (L 0x2ac991f5c) (nl 5895536 0x68c591f5c 0x2cc591f5c))) (N 5896433 (N 5896378 (L 0x684d91f5c) (nl 5896431 0x2ac991f5c 0x68c591f5c)) (N 5897274 (nl 5896491 0x2cc591f5c 0x684d91f5c) (nl 5897276 0x68c989f5c 0x2cc989f5c)))) (N 5899130 (N 5897390 (N 5897303 (L 0x68c989f5c) (nl 5897330 0x2cc989f5c 0x68c589f5c)) (N 5899074 (L 0x684d89f5c) (nl 5899101 0x68c899f5c 0x68c899f5c))) (N 5900249 (N 5900244 (L 0x68c499f5c) (nl 5900248 0x61d191f5c 0x2ac391f5c)) (N 5900307 (nl 5900278 0x206e1897de 0x239991f5c) (nl 5900308 0x435991f5c 0x235991f5c))))) (N 5902015 (N 5901924 (N 5901088 (N 5901058 (L 0x61d191f5c) (nl 5901059 0x2ac591f5c 0x206e1857de)) (N 5901117 (L 0x239991f5c) (nl 5901118 0x435991f5c 0x235991f5c))) (N 5901954 (N 5901928 (L 0x61d189f5c) (nl 5901929 0x2ac989f5c 0x206e1897de)) (N 5901986 (nl 5901956 0x61d189f5c 0x2cc589f5c) (nl 5902014 0x259989f5c 0x615989f5c)))) (N 5903754 (N 5902856 (N 5902016 (L 0x455989f5c) (nl 5902828 0x255989f5c 0x2ac919f5c)) (N 5903727 (nl 5902914 0x2cc519f5c 0x615919f5c) (nl 5903728 0x4ac899f5c 0x2ac899f5c))) (N 5903784 (N 5903755 (L 0x61d099f5c) (nl 5903756 0x4cc499f5c 0x2cc499f5c)) (N 5904654 (nl 5903814 0x619899f5c 0x615899f5c) (nl 5904748 0x61c5a1f5c 0x2ac391f5c)))))) (N 5908468 (N 5907444 (N 5905649 (N 5905644 (N 5904868 (L 0x239591f5c) (nl 5904869 0x235591f5c 0x20647c17de)) (N 5905646 (L 0x61c3a1f5c) (nl 5905648 0x2cc389f5c 0x2ac389f5c))) (N 5905708 (N 5905678 (L 0x206c3c17de) (nl 5905707 0x239989f5c 0x435989f5c)) (N 5906548 (nl 5905709 0x235989f5c 0x2034bc17de) (nl 5906608 0x23c331f5c 0x234b31f5c)))) (N 5908344 (N 5907449 (N 5907447 (L 0x61c2b1f5c) (nl 5907448 0x43c2b1f5c 0x23c2b1f5c)) (N 5907478 (L 0x203e0997de) (nl 5907507 0x238ab1f5c 0x434ab1f5c))) (N 5908378 (N 5908348 (L 0x61c3a1f5c) (nl 5908349 0x2ac385f5c 0x206c3c17de)) (N 5908408 (nl 5908407 0x239985f5c 0x435985f5c) (nl 5908438 0x235985f5c 0x239585f5c))))) (N 5934444 (N 5931868 (N 5910238 (N 5908469 (L 0x235585f5c) (nl 5909368 0x20647c17de 0x5235319f5c)) (N 5911168 (L 0x5239299f5c) (nl 5931748 0x7a34d31f5c 0x32d1a325c))) (N 5932648 (N 5931869 (L 0x2a65a325c) (nl 5932646 0x20655c325e 0x34d1a325c)) (N 5932709 (nl 5932708 0x32d1a325c 0x2a69a325c) (nl 5933608 0x20659c315e 0x23596325c)))) (N 5955268 (N 5934478 (N 5934448 (L 0x68d0d325c) (nl 5934449 0x2ad0d325c 0x206e0b315e)) (N 5934508 (nl 5934507 0x2398e325c 0x4358e325c) (nl 5955148 0x2358e325c 0x32d1a325c))) (N 5956048 (N 5955269 (L 0x2a65a325c) (nl 5956046 0x206559385e 0x34d1a325c)) (N 5956109 (nl 5956108 0x32d1a325c 0x2a69a325c) (nl 5957008 0x206598b85e 0x2a711b25c)))))))) (N 6123538 (N 6038814 (N 6008309 (N 5983014 (N 5981248 (N 5957878 (N 5957848 (L 0x68d09b85c) (nl 5957849 0x32d0b325c 0x203d09b85e)) (N 5957907 (L 0x2ab09b25c) (nl 5957908 0x4a709b25c 0x2a709b25c))) (N 5982058 (N 5981368 (L 0x32d1a325c) (nl 5981369 0x2a65a325c 0x206559385e)) (N 5982956 (nl 5982928 0x32d1a325c 0x32d1a325c) (nl 5982958 0x34d1a325c 0x32d1a325c)))) (N 5984759 (N 5983918 (N 5983018 (L 0x6869a325c) (nl 5983019 0x2a69a325c 0x206598b85e)) (N 5984754 (L 0x2a711b25c) (nl 5984758 0x68d09b85c 0x32d0b325c))) (N 5984818 (N 5984788 (L 0x203d09b85e) (nl 5984817 0x2ab09b25c 0x4a709b25c)) (N 6008248 (nl 6008246 0x2a709b25c 0x34d1a315c) (nl 6008308 0x32d1a315c 0x2a69a315c))))) (N 6011724 (N 6009119 (N 6009058 (N 6009028 (L 0x206539385e) (nl 6009056 0x32d1a315c 0x34d1a315c)) (N 6009114 (L 0x32d1a315c) (nl 6009118 0x6869a315c 0x2a69a315c))) (N 6009956 (N 6009926 (L 0x206559385e) (nl 6009928 0x34d1a315c 0x32d1a315c)) (N 6010016 (nl 6010014 0x34d1a315c 0x6869a315c) (nl 6010916 0x2c69a315c 0x2c711b15c)))) (N 6011815 (N 6011754 (N 6011728 (L 0x68d09b85c) (nl 6011729 0x32d0b315c 0x203d09b85e)) (N 6011786 (nl 6011756 0x68d09b85c 0x34d0b315c) (nl 6011814 0x2cb09b15c 0x6868b315c))) (N 6036118 (N 6011816 (L 0x4c709b15c) (nl 6035308 0x2c709b15c 0x2359a2a5c)) (N 6038728 (nl 6037016 0x2359a2a5c 0x2559a295c) (nl 6038756 0x2ad09aa5c 0x2cd09a95c)))))) (N 6065728 (N 6063924 (N 6062308 (N 6062249 (N 6062244 (L 0x68589a95c) (nl 6062248 0x68d191a5c 0x2ad191a5c)) (N 6062278 (L 0x20ae19135e) (nl 6062307 0x2399a1a5c 0x4359a1a5c))) (N 6063059 (N 6063054 (L 0x2359a1a5c) (nl 6063058 0x68d191a5c 0x2ad191a5c)) (N 6063117 (nl 6063088 0x20ae19135e 0x2399a1a5c) (nl 6063118 0x4359a1a5c 0x2359a1a5c)))) (N 6064014 (N 6063954 (N 6063928 (L 0x68d189a5c) (nl 6063929 0x2ad189a5c 0x20ce18935e)) (N 6063956 (L 0x68d189a5c) (nl 6063986 0x2cd189a5c 0x2599a195c))) (N 6064828 (N 6064015 (L 0x685989a5c) (nl 6064016 0x4559a195c 0x2559a195c)) (N 6064914 (nl 6064856 0x2ad119a5c 0x2cd11995c) (nl 6065727 0x68591995c 0x4ad099a5c))))) (N 6098368 (N 6093748 (N 6065756 (N 6065754 (L 0x2ad099a5c) (nl 6065755 0x68d099a5c 0x4cd09995c)) (N 6065784 (L 0x2cd09995c) (nl 6065814 0x68989995c 0x68589995c))) (N 6097348 (N 6094646 (L 0x32d1a325c) (nl 6096444 0x34d1a325c 0x68d0d325c)) (N 6097468 (nl 6097408 0x32d1a325c 0x2a69a325c) (nl 6097469 0x2a65a325c 0x20655c325e)))) (N 6121614 (N 6099269 (N 6099238 (L 0x23555345c) (nl 6099268 0x2394d345c 0x2354d345c)) (N 6120868 (nl 6120658 0x20646a725e 0x32d1a325c) (nl 6121556 0x2a65a325c 0x34d1a325c))) (N 6121768 (N 6121648 (L 0x6869a325c) (nl 6121708 0x32d1a325c 0x2a69a325c)) (N 6122668 (nl 6121769 0x2a65a325c 0x20655c325e) (nl 6123448 0x23555345c 0x2ad0d325c))))))) (N 6232348 (N 6177448 (N 6148708 (N 6147748 (N 6147628 (N 6123568 (L 0x2394d345c) (nl 6123569 0x2354d345c 0x20546ab25e)) (N 6147656 (L 0x32d1a315c) (nl 6147714 0x34d1a315c 0x6869a315c))) (N 6147869 (N 6147808 (L 0x32d1a315c) (nl 6147868 0x2a69a315c 0x2965a315c)) (N 6148648 (nl 6148646 0x20555c315e 0x34d1a315c) (nl 6148706 0x32d1a315c 0x2c69a315c)))) (N 6150449 (N 6150444 (N 6148709 (L 0x2a69a315c) (nl 6149608 0x20659c315e 0x23595345c)) (N 6150446 (L 0x68d0d315c) (nl 6150448 0x2cd0d315c 0x2ad0d315c))) (N 6150508 (N 6150478 (L 0x206e0b315e) (nl 6150507 0x2398d345c 0x4358d345c)) (N 6174868 (nl 6150509 0x2358d345c 0x2034ab315e) (nl 6175708 0x2965a235c 0x2a69a235c))))) (N 6202708 (N 6201869 (N 6201748 (N 6177508 (L 0x2ad0d235c) (nl 6201654 0x2358e235c 0x68d1c135c)) (N 6201838 (L 0x32d1a135c) (nl 6201868 0x29a5a135c 0x2965a135c))) (N 6202648 (N 6202644 (L 0x20353c135e) (nl 6202646 0x68d1c135c 0x34d1a135c)) (N 6202678 (nl 6202649 0x32d1a135c 0x203d1c135e) (nl 6202707 0x2aa9a135c 0x4a69a135c)))) (N 6204449 (N 6203608 (N 6202709 (L 0x2a69a135c) (nl 6203548 0x20359c135e 0x2ad15135c)) (N 6204447 (nl 6204444 0x23596135c 0x68d0d135c) (nl 6204448 0x4ad0d135c 0x2ad0d135c))) (N 6228868 (N 6204478 (L 0x203e0b135e) (nl 6204507 0x2398e135c 0x4358e135c)) (N 6229708 (nl 6229648 0x2a659345c 0x32c3a345c) (nl 6231448 0x2a698b45c 0x2ac2d345c)))))) (N 6286468 (N 6259348 (N 6235168 (N 6233368 (N 6232468 (L 0x32c3a345c) (nl 6232469 0x2a658745c 0x206558785e)) (N 6234238 (L 0x23555345c) (nl 6234268 0x2394d345c 0x2354d345c))) (N 6256706 (N 6236069 (L 0x23534b45c) (nl 6256646 0x20546ab85e 0x34c3a345c)) (N 6258446 (nl 6258444 0x2c698b45c 0x61d0d345c) (nl 6259346 0x2cc2d345c 0x34c3a345c)))) (N 6260368 (N 6259468 (N 6259408 (L 0x32c3a345c) (nl 6259409 0x2a698745c 0x206598785e)) (N 6259469 (L 0x2a658745c) (nl 6260308 0x206558785e 0x23595345c))) (N 6261238 (N 6261207 (L 0x23555345c) (nl 6261208 0x4358d345c 0x2358d345c)) (N 6261269 (nl 6261268 0x2394d345c 0x2354d345c) (nl 6286408 0x20646b385e 0x2359a2a5c))))) (N 6315238 (N 6313378 (N 6313344 (N 6288268 (L 0x2355a2a5c) (nl 6312444 0x2a352e235c 0x61d0b1a5c)) (N 6313348 (L 0x61d1a1a5c) (nl 6313349 0x2ac3a1a5c 0x206c3c165e))) (N 6313438 (N 6313407 (L 0x2399a1a5c) (nl 6313408 0x4359a1a5c 0x2359a1a5c)) (N 6313469 (nl 6313468 0x2395a1a5c 0x2355a1a5c) (nl 6314368 0x20647c165e 0x2a3536135c)))) (N 6342268 (N 6340468 (N 6340348 (L 0x2a392e135c) (nl 6340408 0x32c3a345c 0x2a698745c)) (N 6341368 (nl 6340469 0x2a658745c 0x206558785e) (nl 6342238 0x23555345c 0x2394d345c))) (N 6344069 (N 6342269 (L 0x2354d345c) (nl 6343168 0x20646b385e 0x23534b45c)) (N 6396238 (nl 6369268 0x20546ab85e 0x529708e35c) (nl 6397168 0x529b08d35c 0x523536135c))))))))))
set_option maxRecDepth 200000 in
private def wTree0_5 : WTree := N 9443668 (N 6987449 (N 6819055 (N 6720237 (N 6711117 (N 6706461 (N 6704756 (N 6703944 (N 6703827 (N 6703701 (L 0x543c8bdf3c) (nl 6703730 0x2c3c8bdf3c 0x2c5c4bdf3c)) (N 6703855 (nl 6703854 0x43c8bdf3c 0x543c2bdf3c) (nl 6703884 0x45c4bdf3c 0x618cbdf3c))) (N 6704727 (N 6703977 (nl 6703947 0x543c4bdf3c 0x43c2bdf3c) (nl 6704037 0x438abdf3c 0x7c38cbdf3c)) (N 6704754 (nl 6704728 0x4ac991f3c 0x239991f3c) (nl 6704755 0x49c591f3c 0x4cc591f3c)))) (N 6705536 (N 6705507 (N 6704784 (L 0x259591f3c) (nl 6704814 0x619991f3c 0x494d91f3c)) (N 6705534 (nl 6705508 0x4ac991f3c 0x239991f3c) (nl 6705535 0x49c591f3c 0x4cc591f3c))) (N 6706378 (N 6705594 (nl 6705564 0x259591f3c 0x688d91f3c) (nl 6706377 0x494d91f3c 0x4ac991f3c)) (N 6706432 (nl 6706431 0x239991f3c 0x4ac591f3c) (nl 6706433 0x4cc591f3c 0x269591f3c))))) (N 6709101 (N 6707303 (N 6707275 (N 6706491 (L 0x688d91f3c) (nl 6707274 0x4a4d91f3c 0x49c989f3c)) (N 6707301 (nl 6707276 0x4cc989f3c 0x259989f3c) (nl 6707302 0x4ac989f3c 0x4cc989f3c))) (N 6708174 (N 6707360 (nl 6707330 0x269989f3c 0x4cc589f3c) (nl 6707390 0x688d89f3c 0x4c4d89f3c)) (N 6708230 (nl 6708201 0x68c919f3c 0x68c919f3c) (nl 6709074 0x68c519f3c 0x49c899f3c)))) (N 6710278 (N 6710247 (N 6709130 (L 0x4ac899f3c) (nl 6710244 0x4cc499f3c 0x49c391f3c)) (N 6710249 (nl 6710248 0x4ac391f3c 0x239391f3c) (nl 6710277 0x206e1897be 0x439991f3c))) (N 6711058 (N 6711054 (nl 6710307 0x239991f3c 0x435991f3c) (nl 6711057 0x49c591f3c 0x4ac591f3c)) (N 6711087 (nl 6711059 0x239591f3c 0x206e1857be) (nl 6711088 0x439991f3c 0x239991f3c)))))) (N 6715644 (N 6712854 (N 6711956 (N 6711928 (N 6711924 (L 0x435991f3c) (nl 6711927 0x49c989f3c 0x4ac989f3c)) (N 6711954 (nl 6711929 0x239989f3c 0x206e1897be) (nl 6711955 0x49c589f3c 0x4cc589f3c))) (N 6712014 (N 6711985 (nl 6711984 0x259589f3c 0x619989f3c) (nl 6711986 0x459989f3c 0x259989f3c)) (N 6712827 (nl 6712015 0x494d89f3c 0x455989f3c) (nl 6712828 0x4ac919f3c 0x2ac919f3c)))) (N 6713755 (N 6712884 (N 6712855 (L 0x61d119f3c) (nl 6712856 0x4cc519f3c 0x2cc519f3c)) (N 6713727 (nl 6712914 0x619919f3c 0x615919f3c) (nl 6713754 0x4ac899f3c 0x49c499f3c))) (N 6714748 (N 6714654 (nl 6713784 0x4cc499f3c 0x619899f3c) (nl 6714747 0x49c591f3c 0x4ac391f3c)) (N 6714838 (nl 6714837 0x239391f3c 0x439591f3c) (nl 6714839 0x239591f3c 0x20687c17be))))) (N 6716607 (N 6715678 (N 6715647 (N 6715645 (L 0x49c389f3c) (nl 6715646 0x4cc389f3c 0x259389f3c)) (N 6715649 (nl 6715648 0x4ac389f3c 0x239389f3c) (nl 6715677 0x206c3c17be 0x439989f3c))) (N 6716547 (N 6715707 (nl 6715679 0x239989f3c 0x2038bc17be) (nl 6716544 0x435989f3c 0x61c331f3c)) (N 6716549 (nl 6716548 0x43c331f3c 0x23c331f3c) (nl 6716578 0x203e1197be 0x238b31f3c)))) (N 6718349 (N 6717477 (N 6717444 (L 0x434b31f3c) (nl 6717447 0x49c299f3c 0x43c2b1f3c)) (N 6718347 (nl 6718344 0x438ab1f3c 0x549c589f3c) (nl 6718348 0x4ac385f3c 0x5239389f3c))) (N 6718437 (N 6718378 (nl 6718377 0x206c3c17be 0x439985f3c) (nl 6718407 0x239985f3c 0x435985f3c)) (N 6718439 (nl 6718438 0x439585f3c 0x239585f3c) (nl 6719338 0x20687c17be 0x5239319f3c))))))) (N 6767847 (N 6744477 (N 6742678 (N 6741868 (N 6741747 (N 6721138 (L 0x5439299f3c) (nl 6741654 0x7a38d31f3c 0x29a5a323c)) (N 6741838 (nl 6741748 0x1932d1a325c 0x2aa3a323c) (nl 6741839 0x2aa5a323c 0x20695c323e))) (N 6742646 (N 6742644 (nl 6741869 0x23556323c 0x20655c323e) (nl 6742645 0x29a3a323c 0x1934d1a325c)) (N 6742648 (nl 6742647 0x2ca3a323c 0x1932d1a325c) (nl 6742649 0x2aa3a323c 0x206d1c323e)))) (N 6743549 (N 6742708 (N 6742679 (L 0x2aa9a323c) (nl 6742707 0x20699c313e 0x4a69a323c)) (N 6743544 (nl 6742709 0x23596323c 0x20659c313e) (nl 6743548 0x31d13323c 0x2ad15323c))) (N 6744444 (N 6743607 (nl 6743578 0x206e13313e 0x23996323c) (nl 6743608 0x43596323c 0x23596323c)) (N 6744448 (nl 6744447 0x51d0b323c 0x4ad0d323c) (nl 6744449 0x23b0b323c 0x206e0b313e))))) (N 6766047 (N 6765238 (N 6764244 (N 6744478 (L 0x4398e323c) (nl 6744507 0x2398e323c 0x4358e323c)) (N 6765147 (nl 6765054 0x29b19323c 0x29b19323c) (nl 6765148 0x1932d1a325c 0x2ab19323c))) (N 6765924 (N 6765268 (nl 6765239 0x2aa5a323c 0x206959383e) (nl 6765269 0x23713323c 0x206559383e)) (N 6766045 (nl 6766044 0x29b18b23c 0x29b18b23c) (nl 6766046 0x1934d1a325c 0x2cb18b23c)))) (N 6766109 (N 6766078 (N 6766048 (L 0x1932d1a325c) (nl 6766049 0x2ab18b23c 0x206d18b83e)) (N 6766107 (nl 6766079 0x2aa9a323c 0x206998b83e) (nl 6766108 0x4a69a323c 0x23712b23c))) (N 6766978 (N 6766948 (nl 6766944 0x206598b83e 0x38d11b23c) (nl 6766949 0x32d13323c 0x203d11b83e)) (N 6767008 (nl 6767007 0x2ab11b23c 0x4a711b23c) (nl 6767844 0x2a711b23c 0x58d09b23c)))))) (N 6793018 (N 6792058 (N 6791247 (N 6767877 (N 6767848 (L 0x52d0b323c) (nl 6767849 0x2ab09b23c 0x203d09b83e)) (N 6767907 (nl 6767878 0x4ab09b23c 0x2ab09b23c) (nl 6791154 0x4a709b23c 0x29b19323c))) (N 6791368 (N 6791338 (nl 6791248 0x1932d1a325c 0x2ab19323c) (nl 6791339 0x2aa5a323c 0x206959383e)) (N 6792051 (nl 6791369 0x23713323c 0x206559383e) (nl 6792057 0x2ab19323c 0x1932d1a325c)))) (N 6792957 (N 6792928 (N 6792921 (L 0x2ab19323c) (nl 6792927 0x2ab18b23c 0x1932d1a325c)) (N 6792955 (nl 6792954 0x2ab18b23c 0x29b18b23c) (nl 6792956 0x1934d1a325c 0x2cb18b23c))) (N 6792988 (N 6792959 (nl 6792958 0x1932d1a325c 0x2ab18b23c) (nl 6792984 0x206d18b83e 0x38998b23c)) (N 6793014 (nl 6792989 0x2aa9a323c 0x206998b83e) (nl 6793017 0x58598b23c 0x4a69a323c))))) (N 6818124 (N 6793918 (N 6793858 (N 6793019 (L 0x23712b23c) (nl 6793854 0x206598b83e 0x38d11b23c)) (N 6793888 (nl 6793859 0x32d13323c 0x203d11b83e) (nl 6793917 0x2ab11b23c 0x4a711b23c))) (N 6794759 (N 6794757 (nl 6794754 0x2a711b23c 0x58d09b23c) (nl 6794758 0x52d0b323c 0x2ab09b23c)) (N 6794788 (nl 6794787 0x203d09b83e 0x4ab09b23c) (nl 6794817 0x2ab09b23c 0x4a709b23c)))) (N 6818279 (N 6818247 (N 6818245 (nl 6818244 0x29b19313c 0x29b19313c) (nl 6818246 0x1934d1a315c 0x2cb19313c)) (N 6818249 (nl 6818248 0x1932d1a315c 0x2ab19313c) (nl 6818278 0x206d19383e 0x2aa9a313c))) (N 6819021 (N 6818308 (nl 6818307 0x206939383e 0x4a69a313c) (nl 6818309 0x23713313c 0x206539383e)) (N 6819028 (nl 6819027 0x2ab19313c 0x1932d1a315c) (nl 6819054 0x2ab19313c 0x29b19313c)))))))) (N 6904644 (N 6846924 (N 6820854 (N 6819926 (N 6819089 (N 6819058 (N 6819056 (L 0x1934d1a315c) (nl 6819057 0x2cb19313c 0x1932d1a315c)) (N 6819084 (nl 6819059 0x2ab19313c 0x206d19383e) (nl 6819088 0x38999313c 0x2aa9a313c))) (N 6819119 (N 6819117 (nl 6819114 0x206959383e 0x58599313c) (nl 6819118 0x4a69a313c 0x23713313c)) (N 6819924 (nl 6819920 0x206559383e 0x2cb18b13c) (nl 6819925 0x29b18b13c 0x1934d1a315c)))) (N 6819984 (N 6819929 (N 6819927 (L 0x2cb18b13c) (nl 6819928 0x1932d1a315c 0x29b18b13c)) (N 6819955 (nl 6819954 0x206d18b83e 0x29b18b13c) (nl 6819956 0x1934d1a315c 0x2cb18b13c))) (N 6820016 (N 6820014 (nl 6819986 0x38998b13c 0x2ca9a313c) (nl 6820015 0x58598b13c 0x4c69a313c)) (N 6820828 (nl 6820824 0x25712b13c 0x38d11b13c) (nl 6820829 0x32d13313c 0x203d11b83e))))) (N 6821786 (N 6821727 (N 6820914 (N 6820856 (L 0x38d11b13c) (nl 6820886 0x34d13313c 0x2cb11b13c)) (N 6820916 (nl 6820915 0x68693313c 0x4c711b13c) (nl 6821724 0x2c711b13c 0x58d09b13c))) (N 6821755 (N 6821729 (nl 6821728 0x52d0b313c 0x29b09b13c) (nl 6821754 0x203d09b83e 0x58d09b13c)) (N 6821784 (nl 6821756 0x54d0b313c 0x2cb09b13c) (nl 6821785 0x68a8b313c 0x4cb09b13c)))) (N 6845307 (N 6845244 (N 6821814 (L 0x2cb09b13c) (nl 6821815 0x58589b13c 0x4c709b13c)) (N 6845249 (nl 6845248 0x38d19233c 0x2ad192a3c) (nl 6845278 0x20ae19233e 0x2399a2a3c))) (N 6846059 (N 6846054 (nl 6845308 0x4359a2a3c 0x2359a2a3c) (nl 6846058 0x38d19233c 0x2ad192a3c)) (N 6846117 (nl 6846088 0x20ae19233e 0x2399a2a3c) (nl 6846118 0x4359a2a3c 0x2359a2a3c)))))) (N 6873087 (N 6848755 (N 6847015 (N 6846954 (N 6846928 (L 0x38d18a33c) (nl 6846929 0x2ad18aa3c 0x20ce18a33e)) (N 6846986 (nl 6846956 0x38d18a33c 0x2cd18aa3c) (nl 6847014 0x2599a293c 0x68598aa3c))) (N 6847914 (N 6847828 (nl 6847016 0x4559a293c 0x2559a293c) (nl 6847856 0x2ad11aa3c 0x2cd11a93c)) (N 6848728 (nl 6848727 0x68591a93c 0x4ad09aa3c) (nl 6848754 0x2ad09aa3c 0x68d09aa3c)))) (N 6872249 (N 6848814 (N 6848756 (L 0x4cd09a93c) (nl 6848784 0x2cd09a93c 0x68989a93c)) (N 6872247 (nl 6872244 0x68589a93c 0x58d19133c) (nl 6872248 0x4ad191a3c 0x2ab19133c))) (N 6873054 (N 6872278 (nl 6872277 0x20ae19133e 0x4399a1a3c) (nl 6872307 0x2399a1a3c 0x4359a1a3c)) (N 6873058 (nl 6873057 0x58d19133c 0x4ad191a3c) (nl 6873059 0x2ab19133c 0x20ae19133e))))) (N 6874827 (N 6873954 (N 6873924 (N 6873088 (L 0x4399a1a3c) (nl 6873117 0x2399a1a3c 0x4359a1a3c)) (N 6873928 (nl 6873927 0x58d18933c 0x4ad189a3c) (nl 6873929 0x29b18933c 0x20ce18933e))) (N 6873985 (N 6873956 (nl 6873955 0x58d18933c 0x4cd189a3c) (nl 6873984 0x2cb18933c 0x689989a3c)) (N 6874014 (nl 6873986 0x4599a193c 0x2599a193c) (nl 6874015 0x58598933c 0x4559a193c)))) (N 6875754 (N 6874856 (N 6874854 (nl 6874828 0x4ad119a3c 0x2ad119a3c) (nl 6874855 0x68d119a3c 0x4cd11993c)) (N 6874914 (nl 6874884 0x2cd11993c 0x68991993c) (nl 6875727 0x68591993c 0x4ad099a3c))) (N 6900054 (N 6875784 (nl 6875755 0x58d08d33c 0x4cd09993c) (nl 6899244 0x68989993c 0x29b19323c)) (N 6903747 (nl 6900924 0x29b19323c 0x29b18b23c) (nl 6903748 0x1932d1a325c 0x2aa3a323c))))))) (N 6957714 (N 6931556 (N 6907469 (N 6907348 (N 6905544 (N 6904645 (L 0x29a3a323c) (nl 6904646 0x1934d1a325c 0x2ca3a323c)) (N 6907344 (nl 6906444 0x31d13323c 0x51d0b323c) (nl 6907347 0x29a3a323c 0x1932d1a325c))) (N 6907408 (N 6907378 (nl 6907349 0x2aa3a323c 0x206d1c323e) (nl 6907407 0x2aa9a323c 0x4a69a323c)) (N 6907439 (nl 6907438 0x23596323c 0x2aa5a323c) (nl 6907468 0x20695c323e 0x23556323c)))) (N 6927051 (N 6908369 (N 6908338 (L 0x20655c323e) (nl 6908368 0x23955343c 0x23555343c)) (N 6909238 (nl 6909237 0x206472723e 0x4394d343c) (nl 6909239 0x2394d343c 0x20686a723e))) (N 6930838 (N 6930657 (nl 6927921 0x2ab19323c 0x2ab18b23c) (nl 6930658 0x1932d1a325c 0x2aa5a323c)) (N 6931554 (nl 6930868 0x2aa5a323c 0x23556323c) (nl 6931555 0x29a5a323c 0x1934d1a325c))))) (N 6932638 (N 6931678 (N 6931644 (N 6931584 (L 0x2ca5a323c) (nl 6931614 0x3199a323c 0x5159a323c)) (N 6931648 (nl 6931647 0x29a3a323c 0x1932d1a325c) (nl 6931649 0x2aa3a323c 0x206d1c323e))) (N 6931739 (N 6931708 (nl 6931707 0x2aa9a323c 0x4a69a323c) (nl 6931738 0x23596323c 0x2aa5a323c)) (N 6931769 (nl 6931768 0x20695c323e 0x23556323c) (nl 6932548 0x20655c323e 0x2ad15323c)))) (N 6933539 (N 6933447 (N 6932668 (L 0x23955343c) (nl 6932669 0x23555343c 0x205472b23e)) (N 6933537 (nl 6933448 0x4ad0d323c 0x23b0b323c) (nl 6933538 0x4394d343c 0x2394d343c))) (N 6957654 (N 6957627 (nl 6954920 0x20586ab23e 0x2cb18b13c) (nl 6957628 0x1932d1a315c 0x2aa9a313c)) (N 6957656 (nl 6957655 0x29a5a313c 0x1934d1a315c) (nl 6957684 0x2ca5a313c 0x3199a313c)))))) (N 6959607 (N 6958647 (N 6957808 (N 6957748 (N 6957744 (L 0x5159a313c) (nl 6957747 0x29a3a313c 0x1932d1a315c)) (N 6957778 (nl 6957749 0x2aa3a313c 0x206d1c313e) (nl 6957807 0x2aa9a313c 0x4a69a313c))) (N 6957869 (N 6957839 (nl 6957838 0x23596313c 0x29a5a313c) (nl 6957868 0x20595c313e 0x23536313c)) (N 6958645 (nl 6958644 0x20555c313e 0x29a3a313c) (nl 6958646 0x1934d1a315c 0x2ca3a313c)))) (N 6958707 (N 6958676 (N 6958648 (L 0x1932d1a315c) (nl 6958649 0x2aa3a313c 0x206d1c313e)) (N 6958679 (nl 6958678 0x2ca9a313c 0x2aa9a313c) (nl 6958706 0x20699c313e 0x25596313c))) (N 6959546 (N 6958709 (nl 6958708 0x4a69a313c 0x23596313c) (nl 6959544 0x20659c313e 0x31d13313c)) (N 6959549 (nl 6959548 0x2cd15313c 0x2ad15313c) (nl 6959578 0x206e13313e 0x23995343c))))) (N 6984838 (N 6960448 (N 6960444 (N 6959608 (L 0x43595343c) (nl 6959609 0x23595343c 0x2034b3313e)) (N 6960446 (nl 6960445 0x51d0b313c 0x4cd0d313c) (nl 6960447 0x25b0b313c 0x4ad0d313c))) (N 6960479 (N 6960477 (nl 6960449 0x23b0b313c 0x206e0b313e) (nl 6960478 0x4398d343c 0x2398d343c)) (N 6984654 (nl 6960507 0x2038ab313e 0x4358d343c) (nl 6984748 0x31d1a233c 0x32d1a233c)))) (N 6985707 (N 6985646 (N 6984869 (nl 6984868 0x29a5a233c 0x2965a233c) (nl 6985644 0x20353c233e 0x31d1a233c)) (N 6985649 (nl 6985648 0x34d1a233c 0x32d1a233c) (nl 6985678 0x203d1c233e 0x2aa9a233c))) (N 6986608 (N 6985709 (nl 6985708 0x4a69a233c 0x2a69a233c) (nl 6986548 0x20359c233e 0x2ad15233c)) (N 6987447 (nl 6987444 0x23596233c 0x68d0d233c) (nl 6987448 0x4ad0d233c 0x2ad0d233c))))))))) (N 8438004 (N 7150439 (N 7068444 (N 7039644 (N 7012677 (N 7011838 (N 7011654 (N 6987478 (L 0x203e0b233e) (nl 6987507 0x2398e233c 0x4358e233c)) (N 7011748 (nl 7011747 0x51d1a133c 0x52d1a133c) (nl 7011837 0x2aa3a133c 0x49a5a133c))) (N 7012646 (N 7012644 (nl 7011839 0x29a5a133c 0x20393c133e) (nl 7012645 0x51d1a133c 0x54d1a133c)) (N 7012648 (nl 7012647 0x2ca3a133c 0x52d1a133c) (nl 7012649 0x2aa3a133c 0x203d1c133e)))) (N 7013549 (N 7012707 (N 7012678 (L 0x4aa9a133c) (nl 7012679 0x2aa9a133c 0x20399c133e)) (N 7013547 (nl 7013544 0x4a69a133c 0x68d15133c) (nl 7013548 0x4ad15133c 0x2ad15133c))) (N 7014447 (N 7013607 (nl 7013578 0x203e13133e 0x23996133c) (nl 7014444 0x43596133c 0x51d0b133c)) (N 7038838 (nl 7014477 0x4ad0d133c 0x4398e133c) (nl 7038868 0x2aa59343c 0x23555343c))))) (N 7042469 (N 7040548 (N 7039649 (N 7039647 (L 0x29a38b43c) (nl 7039648 0x1932c3a345c 0x2aa38b43c)) (N 7039707 (nl 7039678 0x206c3a383e 0x2aa98b43c) (nl 7039708 0x4a698b43c 0x23594b43c))) (N 7042348 (N 7041448 (nl 7041447 0x2ac35343c 0x4ac2d343c) (nl 7042347 0x23a2b343c 0x1932c3a345c)) (N 7042439 (nl 7042438 0x2aa38743c 0x2aa58743c) (nl 7042468 0x206958783e 0x23554743c)))) (N 7045169 (N 7044237 (N 7043338 (L 0x206558783e) (nl 7043368 0x23955343c 0x23555343c)) (N 7045138 (nl 7044238 0x4394d343c 0x2394d343c) (nl 7045168 0x23934b43c 0x23534b43c))) (N 7066676 (N 7066645 (nl 7066644 0x205472b83e 0x29a38b43c) (nl 7066646 0x1934c3a345c 0x2ca38b43c)) (N 7067544 (nl 7066706 0x2ca98b43c 0x25594b43c) (nl 7067546 0x31c33343c 0x2cc35343c)))))) (N 7096348 (N 7069439 (N 7069348 (N 7069344 (N 7068445 (L 0x51c2b343c) (nl 7068446 0x4cc2d343c 0x25a2b343c)) (N 7069346 (nl 7069345 0x2a9a3a313c 0x1934c3a345c) (nl 7069347 0x2ca38743c 0x1932c3a345c))) (N 7069407 (N 7069378 (nl 7069349 0x2aa38743c 0x206c3a383e) (nl 7069379 0x2aa98743c 0x206998783e)) (N 7069409 (nl 7069408 0x4a698743c 0x23594743c) (nl 7069438 0x206598783e 0x2aa58743c)))) (N 7070368 (N 7070278 (N 7069468 (L 0x206958783e) (nl 7069469 0x23554743c 0x206558783e)) (N 7070308 (nl 7070307 0x23995343c 0x43595343c) (nl 7070338 0x23595343c 0x23955343c))) (N 7071238 (N 7071207 (nl 7070369 0x23555343c 0x206473383e) (nl 7071237 0x4358d343c 0x4394d343c)) (N 7095444 (nl 7071239 0x2394d343c 0x20686b383e) (nl 7096344 0x61d0b2a3c 0x31c3a263c))))) (N 7123377 (N 7096469 (N 7096407 (N 7096349 (L 0x2ac3a2a3c) (nl 7096378 0x206c3c263e 0x2399a2a3c)) (N 7096438 (nl 7096408 0x4359a2a3c 0x2359a2a3c) (nl 7096468 0x2395a2a3c 0x2355a2a3c))) (N 7123344 (N 7098238 (nl 7097368 0x20647c263e 0x2a3536233c) (nl 7122444 0x2a392e233c 0x51d09963c)) (N 7123348 (nl 7123347 0x51c3a163c 0x4ac3a1a3c) (nl 7123349 0x23a3a163c 0x206c3c163e)))) (N 7150344 (N 7123438 (N 7123407 (nl 7123378 0x4399a1a3c 0x2399a1a3c) (nl 7123437 0x4359a1a3c 0x4395a1a3c)) (N 7124338 (nl 7123439 0x2395a1a3c 0x20687c163e) (nl 7125237 0x2a3936133c 0x2c392e133c))) (N 7150378 (N 7150348 (nl 7150347 0x523938b43c 0x1932c3a345c) (nl 7150349 0x2aa38743c 0x206c3a383e)) (N 7150408 (nl 7150407 0x2aa98743c 0x4a698743c) (nl 7150438 0x23594743c 0x2aa58743c))))))) (N 7855169 (N 7714646 (N 7206237 (N 7152238 (N 7151338 (N 7150468 (L 0x206958783e) (nl 7150469 0x23554743c 0x206558783e)) (N 7151369 (nl 7151368 0x23955343c 0x23555343c) (nl 7152237 0x206473383e 0x4394d343c))) (N 7153169 (N 7153138 (nl 7152239 0x2394d343c 0x20686b383e) (nl 7153168 0x23934b43c 0x23534b43c)) (N 7179238 (nl 7178368 0x205472b83e 0x529710e33c) (nl 7180168 0x529b08e33c 0x523536233c)))) (N 7601154 (N 7551654 (N 7207138 (L 0x549b08d33c) (nl 7234168 0x523936133c 0x8234b2a23e)) (N 7575054 (nl 7574244 0x38d1c3260 0x38d193860) (nl 7575924 0x38d193860 0x38d18b860))) (N 7629021 (N 7602921 (nl 7602051 0x38d193860 0x38d193860) (nl 7628124 0x38d18b860 0x38d193860)) (N 7713748 (nl 7629920 0x38d193860 0x38d18b860) (nl 7714644 0x32d1c3460 0x38d1c3260))))) (N 7849649 (N 7767654 (N 7741554 (N 7716444 (L 0x34d1c3460) (nl 7740658 0x68e0d3460 0x32d1c3460)) (N 7741614 (nl 7741556 0x38d1c3260 0x34d1c3460) (nl 7767628 0x6869c3460 0x32d1c3460))) (N 7848838 (N 7767714 (nl 7767656 0x38d1c3160 0x34d1c3460) (nl 7821654 0x6869c3460 0x68e1c1660)) (N 7849644 (nl 7848868 0x2aa5a3860 0x2a65a3860) (nl 7849648 0x31d1a3860 0x32d1a3860)))) (N 7852348 (N 7849708 (N 7849678 (L 0x20671a3864) (nl 7849707 0x2aa9a3860 0x4a69a3860)) (N 7851447 (nl 7850548 0x2a69a3860 0x2ad153860) (nl 7851448 0x4ad0d3860 0x2ad0d3860))) (N 7853368 (N 7852468 (nl 7852438 0x32d1a3860 0x2aa5a3860) (nl 7852469 0x2a65a3860 0x20c65a3864)) (N 7854268 (nl 7854238 0x235563860 0x2394e3860) (nl 7855168 0x2354e3860 0x235563860)))))) (N 7905444 (N 7879407 (N 7878444 (N 7876646 (N 7856069 (L 0x2065563864) (nl 7876644 0x20654e3864 0x31d1a3860)) (N 7876706 (nl 7876676 0x34d1a3860 0x2ca9a3860) (nl 7877546 0x2c69a3860 0x2cd153860))) (N 7879346 (N 7878446 (nl 7878445 0x68d0d3860 0x4cd0d3860) (nl 7879344 0x2cd0d3860 0x31d1a3860)) (N 7879349 (nl 7879348 0x34d1a3860 0x32d1a3860) (nl 7879378 0x20671a3864 0x2aa9a3860)))) (N 7880368 (N 7879438 (N 7879408 (L 0x4a69a3860) (nl 7879409 0x2a69a3860 0x20a69a3864)) (N 7879469 (nl 7879468 0x2aa5a3860 0x2a65a3860) (nl 7880308 0x20c65a3864 0x235963860))) (N 7881238 (N 7881207 (nl 7880369 0x235563860 0x2065563864) (nl 7881208 0x4358e3860 0x2358e3860)) (N 7881268 (nl 7881239 0x2394e3860 0x20694e3864) (nl 7881269 0x2354e3860 0x20654e3864))))) (N 7933407 (N 7908268 (N 7906468 (N 7906348 (L 0x68e0b2a60) (nl 7906408 0x2ad1c2a60 0x2359c2c60)) (N 7907368 (nl 7906469 0x2355c2c60 0x20655c2c64) (nl 7908238 0x2a35362360 0x2a392e2360))) (N 7933347 (N 7932444 (nl 7908269 0x2a352e2360 0x20546b2c62) (nl 7933344 0x68e0b1a60 0x68d1c1a60)) (N 7933349 (nl 7933348 0x4ad1c1a60 0x2ad1c1a60) (nl 7933378 0x20ad1c1a64 0x2399c1c60)))) (N 7934369 (N 7933468 (N 7933438 (nl 7933408 0x4359c1c60 0x2359c1c60) (nl 7933439 0x2395c1c60 0x20695c1c64)) (N 7934338 (nl 7933469 0x2355c1c60 0x20655c1c64) (nl 7934368 0x2a39361360 0x2a35361360))) (N 8384934 (N 7935238 (nl 7935237 0x2054731c62 0x2c392e1360) (nl 7935239 0x2a392e1360 0x20586b1c62)) (N 8411931 (nl 8411034 0x38c5a3860 0x38c5a3860) (nl 8412830 0x38c5a3860 0x38c5a3860)))))))) (N 9331014 (N 8581349 (N 8554348 (N 8547954 (N 8527344 (N 8520148 (N 8438901 (L 0x38c9a3860) (nl 8438930 0x38c9a3860 0x38c5a3860)) (N 8521046 (nl 8521044 0x32e1a3460 0x38e18b460) (nl 8522844 0x34e1a3460 0x70e0b3460))) (N 8527407 (N 8527349 (nl 8527348 0x38d1c3260 0x32d1c3460) (nl 8527378 0x20671a3270 0x2aa9c3460)) (N 8547058 (nl 8527408 0x4a69c3460 0x2a69c3460) (nl 8547928 0x32e1a3460 0x32e1a3460)))) (N 8551648 (N 8549754 (N 8547956 (L 0x38e18b460) (nl 8548014 0x34e1a3460 0x7069a3460)) (N 8550868 (nl 8550838 0x70e0b3460 0x2aa5c3460) (nl 8551644 0x2a65c3460 0x38d1c3260))) (N 8551708 (N 8551678 (nl 8551649 0x32d1c3460 0x20671a3270) (nl 8551707 0x2aa9c3460 0x4a69c3460)) (N 8553447 (nl 8552548 0x2a69c3460 0x2ae153460) (nl 8553448 0x4ae0d3460 0x2ae0d3460))))) (N 8577749 (N 8557168 (N 8554469 (N 8554438 (L 0x32d1c3460) (nl 8554468 0x2aa5c3460 0x2a65c3460)) (N 8556238 (nl 8555368 0x20c65a3270 0x235553460) (nl 8556268 0x2394d3460 0x2354d3460))) (N 8574926 (N 8558069 (nl 8557169 0x23534b460 0x205554b470) (nl 8574924 0x20554cb470 0x38e18b460)) (N 8577744 (nl 8576724 0x34e1a3460 0x70e0b3460) (nl 8577748 0x38d1c3160 0x32d1c3460)))) (N 8578706 (N 8577808 (N 8577778 (L 0x20671a3170) (nl 8577807 0x2aa9c3460 0x4a69c3460)) (N 8578646 (nl 8578644 0x2a69c3460 0x38d1c3160) (nl 8578676 0x34d1c3460 0x2ca9c3460))) (N 8580446 (N 8580444 (nl 8579546 0x2c69c3460 0x2ce153460) (nl 8580445 0x68e0d3460 0x4ce0d3460)) (N 8581346 (nl 8581344 0x2ce0d3460 0x38d1c3160) (nl 8581348 0x34d1c3460 0x32d1c3460)))))) (N 8632644 (N 8583268 (N 8581469 (N 8581408 (N 8581378 (L 0x20671a3170) (nl 8581407 0x2aa9c3460 0x4a69c3460)) (N 8581438 (nl 8581409 0x2a69c3460 0x20c69a3170) (nl 8581468 0x2aa5c3460 0x2a65c3460))) (N 8583207 (N 8582368 (nl 8582308 0x20c65a3170 0x235953460) (nl 8582369 0x235553460 0x2065553470)) (N 8583238 (nl 8583208 0x4358d3460 0x2358d3460) (nl 8583239 0x2394d3460 0x20694d3470)))) (N 8608468 (N 8605646 (N 8583269 (L 0x2354d3460) (nl 8604748 0x20654d3470 0x32d1c2660)) (N 8608348 (nl 8607444 0x34d1c2660 0x68e0d2660) (nl 8608408 0x32d1c2660 0x2a71c2360))) (N 8610268 (N 8609368 (nl 8608469 0x2a71c2360 0x20665a2670) (nl 8610238 0x235362360 0x2392e2360)) (N 8631747 (nl 8610269 0x2352e2360 0x20352e2370) (nl 8631748 0x52d1c1660 0x32d1c1660))))) (N 8635469 (N 8635348 (N 8633544 (N 8632645 (L 0x68e1c1660) (nl 8632646 0x54d1c1660 0x34d1c1660)) (N 8635344 (nl 8634444 0x68e151660 0x68e0d1660) (nl 8635347 0x68e1c1660 0x52d1c1660))) (N 8635408 (N 8635378 (nl 8635349 0x32d1c1660 0x206d1c1670) (nl 8635407 0x2ab1c1360 0x4a71c1360)) (N 8635439 (nl 8635438 0x2a71c1360 0x2ab1c1360) (nl 8635468 0x206a5a1670 0x2a71c1360)))) (N 9247974 (N 8637237 (N 8636368 (nl 8636338 0x20665a1670 0x239361360) (nl 8636369 0x235361360 0x2035361370)) (N 8637239 (nl 8637238 0x4392e1360 0x2392e1360) (nl 9221031 0x20392e1370 0x38c5a3860))) (N 9330058 (N 9248030 (nl 9248001 0x38c9a3860 0x38c9a3860) (nl 9329248 0x38c5a3860 0x32e1a3460)) (N 9330954 (nl 9330928 0x32e1a3460 0x32e1a3460) (nl 9330956 0x38e18b460 0x34e1a3460))))))) (N 9388648 (N 9361617 (N 9337468 (N 9334678 (N 9333868 (N 9332754 (L 0x7069a3460) (nl 9333838 0x70e0b3460 0x2aa5c3460)) (N 9334648 (nl 9334644 0x2a65c3460 0x38d1c3260) (nl 9334649 0x32d1c3460 0x20671a3270))) (N 9336447 (N 9334708 (nl 9334707 0x2aa9c3460 0x4a69c3460) (nl 9335548 0x2a69c3460 0x2ae153460)) (N 9337348 (nl 9336448 0x4ae0d3460 0x2ae0d3460) (nl 9337438 0x32d1c3460 0x2aa5c3460)))) (N 9341069 (N 9339238 (N 9337469 (L 0x2a65c3460) (nl 9338368 0x20c65a3270 0x235553460)) (N 9340168 (nl 9339268 0x2394d3460 0x2354d3460) (nl 9340169 0x23534b460 0x205554b470))) (N 9361554 (N 9357953 (nl 9357951 0x20554cb470 0x38e18b460) (nl 9359751 0x34e1a3460 0x70e0b3460)) (N 9361559 (nl 9361558 0x38d1c3260 0x32d1c3460) (nl 9361588 0x20671a3270 0x2aa9c3460))))) (N 9387688 (N 9363538 (N 9361738 (N 9361618 (L 0x4a69c3460) (nl 9361648 0x2a69c3460 0x32d1c3460)) (N 9361769 (nl 9361768 0x2aa5c3460 0x2a65c3460) (nl 9362668 0x20c65a3270 0x235553460))) (N 9386721 (N 9384921 (nl 9363568 0x2394d3460 0x2354d3460) (nl 9384923 0x38e18b460 0x34e1a3460)) (N 9387658 (nl 9387654 0x70e0b3460 0x38d1c3160) (nl 9387659 0x32d1c3460 0x20671a3170)))) (N 9388554 (N 9387748 (N 9387717 (L 0x2aa9c3460) (nl 9387718 0x4a69c3460 0x2a69c3460)) (N 9387868 (nl 9387838 0x32d1c3460 0x2aa5c3460) (nl 9387869 0x2a65c3460 0x20c65a3170))) (N 9388615 (N 9388586 (nl 9388556 0x38d1c3160 0x34d1c3460) (nl 9388614 0x2ca9c3460 0x6869c3460)) (N 9388644 (nl 9388616 0x4c69c3460 0x2c69c3460) (nl 9388646 0x38d1c3160 0x34d1c3460)))))) (N 9415648 (N 9390444 (N 9388768 (N 9388707 (N 9388649 (L 0x32d1c3460) (nl 9388678 0x20671a3170 0x2aa9c3460)) (N 9388709 (nl 9388708 0x4a69c3460 0x2a69c3460) (nl 9388738 0x20c69a3170 0x2aa5c3460))) (N 9389608 (N 9389514 (nl 9388769 0x2a65c3460 0x20c65a3170) (nl 9389548 0x705953460 0x2ae153460)) (N 9389669 (nl 9389668 0x235953460 0x235553460) (nl 9390414 0x2065553470 0x7058d3460)))) (N 9390538 (N 9390449 (N 9390447 (L 0x68e0d3460) (nl 9390448 0x4ae0d3460 0x2ae0d3460)) (N 9390507 (nl 9390478 0x20cd0d3170 0x2398d3460) (nl 9390508 0x4358d3460 0x2358d3460))) (N 9414658 (N 9390568 (nl 9390539 0x2394d3460 0x20694d3470) (nl 9390569 0x2354d3460 0x20654d3470)) (N 9415556 (nl 9414868 0x32d1c2660 0x2a71c2360) (nl 9415614 0x34d1c2660 0x6869c2660))))) (N 9442556 (N 9417568 (N 9415769 (N 9415708 (L 0x32d1c2660) (nl 9415768 0x2a71c2360 0x2a71c2360)) (N 9417448 (nl 9416668 0x20665a2670 0x235362360) (nl 9417538 0x2ae0e2360 0x2392e2360))) (N 9441838 (N 9441657 (nl 9417569 0x2352e2360 0x20352e2370) (nl 9441658 0x52d1c1660 0x32d1c1660)) (N 9442554 (nl 9441868 0x2ab1c1360 0x2a71c1360) (nl 9442555 0x68e1c1660 0x54d1c1660)))) (N 9442707 (N 9442647 (N 9442614 (nl 9442584 0x34d1c1660 0x68a9c1660) (nl 9442644 0x6869c1660 0x68e1c1660)) (N 9442649 (nl 9442648 0x52d1c1660 0x32d1c1660) (nl 9442678 0x206d1c1670 0x2ab1c1360))) (N 9442768 (N 9442738 (nl 9442708 0x4a71c1360 0x2a71c1360) (nl 9442739 0x2ab1c1360 0x206a5a1670)) (N 9443548 (nl 9442769 0x2a71c1360 0x20665a1670) (nl 9443638 0x2ae161360 0x239361360)))))))))) (N 12684444 (N 10983568 (N 10197869 (N 10170717 (N 10146446 (N 10140926 (N 10058000 (N 9444448 (N 9443669 (L 0x235361360) (nl 9444447 0x2035361370 0x4ae0e1360)) (N 9444538 (nl 9444537 0x2ae0e1360 0x4392e1360) (nl 9444539 0x2392e1360 0x20392e1370))) (N 10140054 (N 10139246 (nl 10139244 0x38c9a3860 0x38e193460) (nl 10140028 0x34e1a3460 0x32e1a3460)) (N 10140114 (nl 10140056 0x38e193460 0x34e1a3460) (nl 10140924 0x7069a3460 0x38e18b460)))) (N 10143808 (N 10143748 (N 10142724 (L 0x34e1a3460) (nl 10143744 0x70e0b3460 0x38d1c3260)) (N 10143778 (nl 10143749 0x32d1c3460 0x20671a3270) (nl 10143807 0x2aa9c3460 0x4a69c3460))) (N 10144706 (N 10144646 (nl 10144644 0x2a69c3460 0x38d1c3260) (nl 10144676 0x34d1c3460 0x2ca9c3460)) (N 10146444 (nl 10145546 0x2c69c3460 0x2ce153460) (nl 10146445 0x68e0d3460 0x4ce0d3460))))) (N 10149207 (N 10147408 (N 10147348 (N 10147344 (L 0x2ce0d3460) (nl 10147346 0x38d1c3260 0x34d1c3460)) (N 10147378 (nl 10147349 0x32d1c3460 0x20671a3270) (nl 10147407 0x2aa9c3460 0x4a69c3460))) (N 10147469 (N 10147438 (nl 10147409 0x2a69c3460 0x20a69a3270) (nl 10147468 0x2aa5c3460 0x2a65c3460)) (N 10148368 (nl 10148308 0x20c65a3270 0x235953460) (nl 10148369 0x235553460 0x2065553470)))) (N 10167053 (N 10149239 (N 10149208 (L 0x4358d3460) (nl 10149238 0x2358d3460 0x2394d3460)) (N 10149269 (nl 10149268 0x20694d3470 0x2354d3460) (nl 10167051 0x20654d3470 0x38e193460))) (N 10170654 (N 10167923 (nl 10167921 0x34e1a3460 0x38e18b460) (nl 10169721 0x34e1a3460 0x70e0b3460)) (N 10170659 (nl 10170658 0x38d1c3260 0x32d1c3460) (nl 10170688 0x20671a3270 0x2aa9c3460)))))) (N 10173447 (N 10171649 (N 10171556 (N 10170838 (N 10170718 (L 0x4a69c3460) (nl 10170748 0x2a69c3460 0x32d1c3460)) (N 10170869 (nl 10170868 0x2aa5c3460 0x2a65c3460) (nl 10171554 0x20c65a3270 0x38d1c3260))) (N 10171616 (N 10171614 (nl 10171586 0x34d1c3460 0x2ca9c3460) (nl 10171615 0x6869c3460 0x4c69c3460)) (N 10171646 (nl 10171644 0x2c69c3460 0x38d1c3260) (nl 10171648 0x34d1c3460 0x32d1c3460)))) (N 10171769 (N 10171708 (N 10171678 (L 0x20671a3270) (nl 10171707 0x2aa9c3460 0x4a69c3460)) (N 10171738 (nl 10171709 0x2a69c3460 0x20a69a3270) (nl 10171768 0x2aa5c3460 0x2a65c3460))) (N 10172668 (N 10172548 (nl 10172514 0x20c65a3270 0x705953460) (nl 10172608 0x2ae153460 0x235953460)) (N 10173414 (nl 10172669 0x235553460 0x2065553470) (nl 10173444 0x7058d3460 0x68e0d3460))))) (N 10197654 (N 10173539 (N 10173478 (N 10173448 (L 0x4ae0d3460) (nl 10173449 0x2ae0d3460 0x20ad0d3270)) (N 10173508 (nl 10173507 0x2398d3460 0x4358d3460) (nl 10173538 0x2358d3460 0x2394d3460))) (N 10196720 (N 10173569 (nl 10173568 0x20694d3470 0x2354d3460) (nl 10194920 0x20654d3470 0x38e18b460)) (N 10197628 (nl 10197624 0x70e0b3460 0x38d1c3160) (nl 10197629 0x32d1c3460 0x20671a3170)))) (N 10197748 (N 10197715 (N 10197686 (nl 10197656 0x38d1c3160 0x34d1c3460) (nl 10197714 0x2ca9c3460 0x6869c3460)) (N 10197744 (nl 10197716 0x4c69c3460 0x2c69c3460) (nl 10197746 0x38d1c3160 0x34d1c3460))) (N 10197808 (N 10197778 (nl 10197749 0x32d1c3460 0x20671a3170) (nl 10197807 0x2aa9c3460 0x4a69c3460)) (N 10197838 (nl 10197809 0x2a69c3460 0x20c69a3170) (nl 10197868 0x2aa5c3460 0x2a65c3460))))))) (N 10251749 (N 10224656 (N 10199609 (N 10198706 (N 10198648 (N 10198644 (L 0x20c65a3170) (nl 10198646 0x38d1c3160 0x34d1c3460)) (N 10198676 (nl 10198649 0x32d1c3460 0x20671a3170) (nl 10198678 0x2ca9c3460 0x2aa9c3460))) (N 10199546 (N 10198708 (nl 10198707 0x2c69c3460 0x4a69c3460) (nl 10198709 0x2a69c3460 0x20c69a3170)) (N 10199606 (nl 10199548 0x2ce153460 0x2ae153460) (nl 10199608 0x255353460 0x235953460)))) (N 10200476 (N 10200446 (N 10200444 (L 0x2065353470) (nl 10200445 0x68e0d3460 0x4ce0d3460)) (N 10200448 (nl 10200447 0x2ce0d3460 0x4ae0d3460) (nl 10200449 0x2ae0d3460 0x20cd0d3170))) (N 10200507 (N 10200479 (nl 10200478 0x2592d3460 0x2398d3460) (nl 10200506 0x20692d3470 0x2552d3460)) (N 10200509 (nl 10200508 0x4358d3460 0x2358d3460) (nl 10224628 0x20652d3470 0x32d1c2660))))) (N 10227449 (N 10225648 (N 10224808 (N 10224714 (L 0x34d1c2660) (nl 10224748 0x6869c2660 0x32d1c2660)) (N 10224869 (nl 10224868 0x2a71c2360 0x2a71c2360) (nl 10225646 0x20665a2670 0x34d1c2660))) (N 10226608 (N 10225708 (nl 10225706 0x32d1c2660 0x2c71c2360) (nl 10225709 0x2a71c2360 0x20669a2570)) (N 10227446 (nl 10227444 0x235962360 0x68e0d2660) (nl 10227448 0x2ce0e2360 0x2ae0e2360)))) (N 10251654 (N 10227508 (N 10227478 (L 0x206d0d2570) (nl 10227507 0x2398e2360 0x4358e2360)) (N 10251627 (nl 10227509 0x2358e2360 0x20358e2370) (nl 10251628 0x52d1c1660 0x32d1c1660))) (N 10251714 (N 10251656 (nl 10251655 0x68e1c1660 0x54d1c1660) (nl 10251684 0x34d1c1660 0x68a9c1660)) (N 10251747 (nl 10251744 0x6869c1660 0x68e1c1660) (nl 10251748 0x52d1c1660 0x32d1c1660)))))) (N 10254445 (N 10252678 (N 10251869 (N 10251808 (N 10251778 (L 0x206d1c1670) (nl 10251807 0x2ab1c1360 0x4a71c1360)) (N 10251839 (nl 10251838 0x2a71c1360 0x2ab1c1360) (nl 10251868 0x206a5a1670 0x2a71c1360))) (N 10252647 (N 10252645 (nl 10252644 0x20665a1670 0x68e1c1660) (nl 10252646 0x54d1c1660 0x34d1c1660)) (N 10252649 (nl 10252648 0x52d1c1660 0x32d1c1660) (nl 10252676 0x206d1c1670 0x2cb1c1360)))) (N 10253546 (N 10252707 (N 10252679 (L 0x2ab1c1360) (nl 10252706 0x206a9a1570 0x2c71c1360)) (N 10252709 (nl 10252708 0x4a71c1360 0x2a71c1360) (nl 10253544 0x20669a1570 0x68e151660))) (N 10253607 (N 10253549 (nl 10253548 0x2ce161360 0x2ae161360) (nl 10253578 0x206d151570 0x239961360)) (N 10253609 (nl 10253608 0x435961360 0x235961360) (nl 10254444 0x2035961370 0x68e0d1660))))) (N 10957469 (N 10254479 (N 10254448 (N 10254446 (L 0x4ce0e1360) (nl 10254447 0x2ce0e1360 0x4ae0e1360)) (N 10254477 (nl 10254449 0x2ae0e1360 0x206d0d1570) (nl 10254478 0x4398e1360 0x2398e1360))) (N 10956444 (N 10953748 (nl 10254507 0x20398e1370 0x4358e1360) (nl 10954646 0x32d1c3444 0x34d1c3444)) (N 10957408 (nl 10957348 0x68e0d3444 0x32d1c3444) (nl 10957468 0x2a69c3444 0x2a65c3444)))) (N 10981614 (N 10959269 (N 10959238 (nl 10958368 0x20655c3454 0x235553450) (nl 10959268 0x2394d3450 0x2354d3450)) (N 10980868 (nl 10980658 0x20546b3452 0x32d1c3444) (nl 10981556 0x2a65c3444 0x34d1c3444))) (N 10981769 (N 10981708 (nl 10981648 0x6869c3444 0x32d1c3444) (nl 10981768 0x2a69c3444 0x2a65c3444)) (N 10983448 (nl 10982668 0x20655c3454 0x235553450) (nl 10983538 0x2ae0d3444 0x2394d3450)))))))) (N 11817838 (N 11767348 (N 11061868 (N 11010444 (N 11007868 (N 11007656 (N 10983569 (L 0x2354d3450) (nl 11007628 0x20546b3452 0x32d1c3444)) (N 11007748 (nl 11007714 0x34d1c3444 0x6869c3444) (nl 11007808 0x32d1c3444 0x2a69c3444))) (N 11008706 (N 11008646 (nl 11007869 0x2a65c3444 0x20655c3454) (nl 11008648 0x34d1c3444 0x32d1c3444)) (N 11008709 (nl 11008708 0x2c69c3442 0x2a69c3444) (nl 11009608 0x20659c3452 0x235953450)))) (N 11010509 (N 11010449 (N 11010446 (L 0x68e0d3444) (nl 11010448 0x2ce0d3442 0x2ae0d3444)) (N 11010507 (nl 11010478 0x206e0b3452 0x2398d3450) (nl 11010508 0x4358d3450 0x2358d3450))) (N 11037508 (N 11035708 (nl 11034868 0x2034ab3452 0x2a71c2344) (nl 11037448 0x2a71c2344 0x2ae0e2344)) (N 11061748 (nl 11061654 0x2358e2350 0x68e1c1644) (nl 11061838 0x32d1c1644 0x2ab1c1344))))) (N 11064449 (N 11062707 (N 11062646 (N 11061869 (L 0x2a71c1344) (nl 11062644 0x20353c1354 0x68e1c1644)) (N 11062649 (nl 11062648 0x34d1c1544 0x32d1c1644) (nl 11062678 0x206d1c1554 0x2ab1c1344))) (N 11063608 (N 11062709 (nl 11062708 0x4a71c1344 0x2a71c1344) (nl 11063548 0x20359c12d2 0x2ae161344)) (N 11064447 (nl 11064444 0x235961350 0x68e0d1544) (nl 11064448 0x4ae0e1344 0x2ae0e1344)))) (N 11763748 (N 11759244 (N 11064478 (L 0x203e0b12d2) (nl 11064507 0x2398e1350 0x4358e1350)) (N 11760924 (nl 11760054 0x38e193406 0x38e193406) (nl 11763747 0x38e18b406 0x1932d1c3444))) (N 11765544 (N 11764645 (nl 11764644 0x2ad1c3214 0x38d1c3206) (nl 11764646 0x1934d1c3444 0x2cd1c3212)) (N 11767344 (nl 11766444 0x38e133222 0x68e0b3212) (nl 11767347 0x38d1c3206 0x1932d1c3444)))))) (N 11791678 (N 11787051 (N 11767468 (N 11767407 (N 11767349 (L 0x2ad1c3214) (nl 11767378 0x20ad1c3234 0x2aa9c3424)) (N 11767438 (nl 11767408 0x4a69c3424 0x2359c3414) (nl 11767439 0x2aa5c3424 0x20695c3434))) (N 11768369 (N 11768338 (nl 11767469 0x2355c3414 0x20655c3434) (nl 11768368 0x239553430 0x235553430)) (N 11769238 (nl 11769237 0x2054733432 0x4394d3430) (nl 11769239 0x2394d3430 0x20586b3432)))) (N 11791555 (N 11790658 (N 11787921 (L 0x38e193406) (nl 11790657 0x38e18b406 0x1932d1c3444)) (N 11790868 (nl 11790838 0x2ad1c3214 0x2aa5c3424) (nl 11791554 0x2355c3414 0x38d1c3206))) (N 11791644 (N 11791584 (nl 11791556 0x1934d1c3444 0x2cd1c3212) (nl 11791614 0x3899c3222 0x6859c3212)) (N 11791648 (nl 11791647 0x38d1c3206 0x1932d1c3444) (nl 11791649 0x2ad1c3214 0x20ad1c3234))))) (N 11793539 (N 11792548 (N 11791738 (N 11791707 (L 0x2aa9c3424) (nl 11791708 0x4a69c3424 0x2359c3414)) (N 11791768 (nl 11791739 0x2aa5c3424 0x20695c3434) (nl 11791769 0x2355c3414 0x20655c3434))) (N 11793447 (N 11792668 (nl 11792638 0x2ae153424 0x239553430) (nl 11792669 0x235553430 0x2054733432)) (N 11793537 (nl 11793448 0x4ae0d3424 0x23e0b3414) (nl 11793538 0x4394d3430 0x2394d3430)))) (N 11817714 (N 11817654 (N 11817627 (nl 11814920 0x20586b3432 0x38e18b406) (nl 11817628 0x1932d1c3444 0x2ad1c3114)) (N 11817656 (nl 11817655 0x38d1c3106 0x1934d1c3444) (nl 11817684 0x2cd1c3114 0x3899c3124))) (N 11817749 (N 11817747 (nl 11817744 0x6859c3114 0x38d1c3106) (nl 11817748 0x1932d1c3444 0x2ad1c3114)) (N 11817807 (nl 11817778 0x20cd1c3134 0x2aa9c3424) (nl 11817808 0x4a69c3424 0x2359c3414))))))) (N 11871838 (N 11820449 (N 11818708 (N 11818647 (N 11817869 (N 11817839 (L 0x2aa5c3424) (nl 11817868 0x20695c3434 0x2355c3414)) (N 11818645 (nl 11818644 0x20655c3434 0x38d1c3106) (nl 11818646 0x1934d1c3444 0x2cd1c3114))) (N 11818678 (N 11818649 (nl 11818648 0x1932d1c3444 0x2ad1c3114) (nl 11818676 0x20cd1c3134 0x2ca9c3422)) (N 11818706 (nl 11818679 0x2aa9c3424 0x20699c3432) (nl 11818707 0x2559c3412 0x4a69c3424)))) (N 11819607 (N 11819546 (N 11818709 (L 0x2359c3414) (nl 11819544 0x20659c3432 0x38e133124)) (N 11819549 (nl 11819548 0x2ce153422 0x2ae153424) (nl 11819578 0x206e133432 0x239953430))) (N 11820445 (N 11819609 (nl 11819608 0x435953430 0x235953430) (nl 11820444 0x2034b33432 0x68e0b3114)) (N 11820447 (nl 11820446 0x4ce0d3422 0x25e0b3412) (nl 11820448 0x4ae0d3424 0x23e0b3414))))) (N 11845707 (N 11844838 (N 11820479 (N 11820477 (L 0x206e0b3432) (nl 11820478 0x4398d3430 0x2398d3430)) (N 11844654 (nl 11820507 0x2038ab3432 0x4358d3430) (nl 11844748 0x38d1c2324 0x32d1c2624))) (N 11845646 (N 11844869 (nl 11844868 0x2ab1c2324 0x2a71c2324) (nl 11845644 0x20353c2334 0x38d1c2324)) (N 11845649 (nl 11845648 0x34d1c2524 0x32d1c2624) (nl 11845678 0x206d1c2534 0x2ab1c2324)))) (N 11847448 (N 11846548 (N 11845708 (L 0x4a71c2324) (nl 11845709 0x2a71c2324 0x20359c22b2)) (N 11847444 (nl 11846608 0x2ae162324 0x235962330) (nl 11847447 0x68e0d2524 0x4ae0e2324))) (N 11871654 (N 11847478 (nl 11847449 0x2ae0e2324 0x203e0b22b2) (nl 11847507 0x2398e2330 0x4358e2330)) (N 11871748 (nl 11871747 0x68d1c1314 0x52d1c1624) (nl 11871837 0x2ad1c1314 0x4ab1c1324)))))) (N 12601648 (N 11873549 (N 11872649 (N 11872645 (N 11871839 (L 0x2ab1c1324) (nl 11872644 0x20393c1334 0x68d1c1314)) (N 11872647 (nl 11872646 0x54d1c1524 0x2cd1c1312) (nl 11872648 0x52d1c1624 0x2ad1c1314))) (N 11872707 (N 11872678 (nl 11872677 0x206d1c1534 0x4ab1c1324) (nl 11872679 0x2ab1c1324 0x20399c12b2)) (N 11873547 (nl 11873544 0x4a71c1324 0x68e151524) (nl 11873548 0x4ae161324 0x2ae161324)))) (N 12577348 (N 11874444 (N 11873578 (L 0x203e1312b2) (nl 11873607 0x239961330 0x435961330)) (N 11874477 (nl 11874447 0x68e0b1312 0x4ae0e1324) (nl 12577344 0x4398e1330 0x38d1c3260))) (N 12577408 (N 12577378 (nl 12577349 0x32d1c3460 0x20a71c3264) (nl 12577407 0x2aa9c3460 0x4a69c3460)) (N 12600868 (nl 12600838 0x2a69c3460 0x2aa5c3460) (nl 12601644 0x2a65c3460 0x38d1c3260))))) (N 12628646 (N 12603448 (N 12601707 (N 12601649 (L 0x32d1c3460) (nl 12601678 0x20a71c3264 0x2aa9c3460)) (N 12602548 (nl 12601708 0x4a69c3460 0x2a69c3460) (nl 12603447 0x2ae153460 0x4ae0d3460))) (N 12627778 (N 12627748 (nl 12627744 0x2ae0d3460 0x38d1c3160) (nl 12627749 0x32d1c3460 0x20c71c3164)) (N 12627808 (nl 12627807 0x2aa9c3460 0x4a69c3460) (nl 12628644 0x2a69c3460 0x38d1c3160)))) (N 12655646 (N 12630444 (N 12628706 (nl 12628676 0x34d1c3460 0x2ca9c3460) (nl 12629546 0x2c69c3460 0x2ce153460)) (N 12630446 (nl 12630445 0x68e0d3460 0x4ce0d3460) (nl 12654748 0x2ce0d3460 0x32d1c2660))) (N 12682644 (N 12681747 (nl 12657444 0x34d1c2660 0x68e0d2660) (nl 12681748 0x52d1c1660 0x32d1c1660)) (N 12682646 (nl 12682645 0x68e1c1660 0x54d1c1660) (nl 12683544 0x34d1c1660 0x68e151660))))))))) (N 14360308 (N 13549407 (N 13411588 (N 12820348 (N 12739408 (N 12714238 (N 12712438 (N 12709644 (L 0x68e0d1660) (nl 12712348 0x31d1a3860 0x32d1a3860)) (N 12712469 (nl 12712468 0x2aa5a3860 0x2a65a3860) (nl 12713368 0x20c65a3864 0x235563860))) (N 12739348 (N 12739344 (nl 12714268 0x2394e3860 0x2354e3860) (nl 12739346 0x31d1a3860 0x34d1a3860)) (N 12739378 (nl 12739349 0x32d1a3860 0x20671a3864) (nl 12739407 0x2aa9a3860 0x4a69a3860)))) (N 12793344 (N 12741207 (N 12739409 (L 0x2a69a3860) (nl 12740308 0x20a69a3864 0x235963860)) (N 12766348 (nl 12741208 0x4358e3860 0x2358e3860) (nl 12766408 0x2ad1c2a60 0x2359c2c60))) (N 12793378 (N 12793348 (nl 12793347 0x68d1c1a60 0x4ad1c1a60) (nl 12793349 0x2ad1c1a60 0x20ad1c1a64)) (N 12793408 (nl 12793407 0x2399c1c60 0x4359c1c60) (nl 12820344 0x2359c1c60 0x31d1a3860))))) (N 12823169 (N 12820469 (N 12820407 (N 12820349 (L 0x32d1a3860) (nl 12820378 0x20671a3864 0x2aa9a3860)) (N 12820438 (nl 12820408 0x4a69a3860 0x2a69a3860) (nl 12820468 0x2aa5a3860 0x2a65a3860))) (N 12822239 (N 12821369 (nl 12821368 0x20c65a3864 0x235563860) (nl 12822238 0x2065553868 0x2394e3860)) (N 12822269 (nl 12822268 0x20694d3868 0x2354e3860) (nl 12823168 0x20654d3868 0x235563860)))) (N 12876237 (N 12849238 (N 12824069 (L 0x205554b868) (nl 12848368 0x20554cb868 0x529710e360)) (N 12850168 (nl 12849268 0x529b08e360 0x529708e360) (nl 12851069 0x5235362360 0x20546aaa68))) (N 12877169 (N 12877138 (nl 12876238 0x549b08d360 0x529b08d360) (nl 12877168 0x5239361360 0x5235361360)) (N 13411558 (nl 13411554 0x2054729a68 0x38d1c3260) (nl 13411559 0x32d1c3460 0x20a71c3264)))))) (N 13519768 (N 13439514 (N 13437717 (N 13437654 (N 13411617 (L 0x2aa9c3460) (nl 13411618 0x4a69c3460 0x2a69c3460)) (N 13437659 (nl 13437658 0x38d1c3160 0x32d1c3460) (nl 13437688 0x20c71c3164 0x2aa9c3460))) (N 13438586 (N 13438554 (nl 13437718 0x4a69c3460 0x2a69c3460) (nl 13438556 0x38d1c3160 0x34d1c3460)) (N 13438615 (nl 13438614 0x2ca9c3460 0x6869c3460) (nl 13438616 0x4c69c3460 0x2c69c3460)))) (N 13492554 (N 13465556 (N 13440414 (L 0x705953460) (nl 13464658 0x7058d3460 0x32d1c2660)) (N 13491657 (nl 13465614 0x34d1c2660 0x6869c2660) (nl 13491658 0x52d1c1660 0x32d1c1660))) (N 13492614 (N 13492556 (nl 13492555 0x68e1c1660 0x54d1c1660) (nl 13492584 0x34d1c1660 0x68a9c1660)) (N 13519648 (nl 13519554 0x6869c1660 0x31d1a3860) (nl 13519738 0x32d1a3860 0x2aa5a3860))))) (N 13546707 (N 13525168 (N 13521538 (N 13519769 (L 0x2a65a3860) (nl 13520668 0x20c65a3864 0x235563860)) (N 13522438 (nl 13521568 0x2394e3860 0x2354e3860) (nl 13522468 0x2aa5a3860 0x2a65a3860))) (N 13546646 (N 13526069 (nl 13525169 0x235563860 0x205554b868) (nl 13546644 0x20554cb868 0x31d1a3860)) (N 13546649 (nl 13546648 0x34d1a3860 0x32d1a3860) (nl 13546678 0x20671a3864 0x2aa9a3860)))) (N 13548449 (N 13547608 (N 13546709 (nl 13546708 0x4a69a3860 0x2a69a3860) (nl 13547548 0x20a69a3864 0x2ad153860)) (N 13548447 (nl 13548444 0x235963860 0x68d0d3860) (nl 13548448 0x4ad0d3860 0x2ad0d3860))) (N 13549344 (N 13548507 (nl 13548478 0x20ad0d3864 0x2398e3860) (nl 13548508 0x4358e3860 0x2358e3860)) (N 13549349 (nl 13549348 0x31d1a3860 0x32d1a3860) (nl 13549378 0x20671a3864 0x2aa9a3860))))))) (N 14328868 (N 13603469 (N 13576348 (N 13551238 (N 13549468 (N 13549408 (L 0x4a69a3860) (nl 13549438 0x2a69a3860 0x2aa5a3860)) (N 13550368 (nl 13549469 0x2a65a3860 0x20c65a3864) (nl 13550369 0x235563860 0x2065553868))) (N 13552168 (N 13551268 (nl 13551239 0x2394e3860 0x20694d3868) (nl 13551269 0x2354e3860 0x20654d3868)) (N 13553069 (nl 13552169 0x235563860 0x205554b868) (nl 13575448 0x20554cb868 0x23e0b2c60)))) (N 13580069 (N 13577368 (N 13576468 (L 0x2ad1c2a60) (nl 13576469 0x2355c2c60 0x20655c2a68)) (N 13578268 (nl 13578238 0x2a35362360 0x2a392e2360) (nl 13579168 0x2a352e2360 0x2a35362360))) (N 13603348 (N 13602448 (nl 13602447 0x20546aaa68 0x43e0b1c60) (nl 13603347 0x23e0b1c60 0x4ad1c1a60)) (N 13603439 (nl 13603438 0x2ad1c1a60 0x2395c1c60) (nl 13603468 0x20695c1a68 0x2355c1c60))))) (N 14247715 (N 13606169 (N 13605237 (N 13604338 (L 0x20655c1a68) (nl 13604368 0x2a39361360 0x2a35361360)) (N 13606138 (nl 13605238 0x2c392e1360 0x2a392e1360) (nl 13606168 0x2a39361360 0x2a35361360))) (N 14247654 (N 14247628 (nl 14247624 0x2054729a68 0x38d1c3160) (nl 14247629 0x32d1c3460 0x20c71c3162)) (N 14247686 (nl 14247656 0x38d1c3160 0x34d1c3460) (nl 14247714 0x2ca9c3460 0x6869c3460)))) (N 14301654 (N 14274656 (N 14247716 (L 0x4c69c3460) (nl 14274628 0x2c69c3460 0x32d1c2660)) (N 14301627 (nl 14274714 0x34d1c2660 0x6869c2660) (nl 14301628 0x52d1c1660 0x32d1c1660))) (N 14301714 (N 14301656 (nl 14301655 0x68e1c1660 0x54d1c1660) (nl 14301684 0x34d1c1660 0x68a9c1660)) (N 14328748 (nl 14328654 0x6869c1660 0x31d1a3860) (nl 14328838 0x32d1a3860 0x2aa5a3860)))))) (N 14334238 (N 14331449 (N 14329707 (N 14329646 (N 14328869 (L 0x2a65a3860) (nl 14329644 0x20c65a3862 0x31d1a3860)) (N 14329649 (nl 14329648 0x34d1a3860 0x32d1a3860) (nl 14329678 0x20671a3862 0x2aa9a3860))) (N 14330608 (N 14329709 (nl 14329708 0x4a69a3860 0x2a69a3860) (nl 14330548 0x20c69a3862 0x2ad153860)) (N 14331447 (nl 14331444 0x235963860 0x68d0d3860) (nl 14331448 0x4ad0d3860 0x2ad0d3860)))) (N 14332378 (N 14331508 (N 14331478 (L 0x20cd0d3862) (nl 14331507 0x2398e3860 0x4358e3860)) (N 14332348 (nl 14332344 0x2358e3860 0x31d1a3860) (nl 14332349 0x32d1a3860 0x20671a3862))) (N 14332468 (N 14332408 (nl 14332407 0x2aa9a3860 0x4a69a3860) (nl 14332438 0x2a69a3860 0x2aa5a3860)) (N 14333368 (nl 14332469 0x2a65a3860 0x20c65a3862) (nl 14333369 0x235563860 0x2065553868))))) (N 14358446 (N 14356644 (N 14334269 (N 14334239 (L 0x2394e3860) (nl 14334268 0x20694d3868 0x2354e3860)) (N 14335169 (nl 14335168 0x20654d3868 0x235563860) (nl 14336069 0x205554b868 0x20554cb868))) (N 14357546 (N 14356676 (nl 14356646 0x31d1a3860 0x34d1a3860) (nl 14356706 0x2ca9a3860 0x2c69a3860)) (N 14358444 (nl 14357606 0x2cd153860 0x255963860) (nl 14358445 0x68d0d3860 0x4cd0d3860)))) (N 14359378 (N 14359346 (N 14358506 (nl 14358476 0x2cd0d3860 0x2598e3860) (nl 14359344 0x2558e3860 0x31d1a3860)) (N 14359349 (nl 14359348 0x34d1a3860 0x32d1a3860) (nl 14359376 0x20671a3862 0x2ca9a3860))) (N 14359409 (N 14359407 (nl 14359406 0x2aa9a3860 0x2c69a3860) (nl 14359408 0x4a69a3860 0x2a69a3860)) (N 14359468 (nl 14359438 0x20c69a3862 0x2aa5a3860) (nl 14359469 0x2a65a3860 0x20c65a3862)))))))) (N 15954238 (N 15142468 (N 14413345 (N 14386408 (N 14361238 (N 14360369 (N 14360309 (L 0x235963860) (nl 14360368 0x2065353868 0x235563860)) (N 14361208 (nl 14361207 0x2065553868 0x4358e3860) (nl 14361209 0x2358e3860 0x20652d3868))) (N 14385444 (N 14361268 (nl 14361239 0x2394e3860 0x20694d3868) (nl 14361269 0x2354e3860 0x20654d3868)) (N 14386346 (nl 14385446 0x68e0b2a60 0x25e0b2c60) (nl 14386348 0x2cd1c2a60 0x2ad1c2a60)))) (N 14388208 (N 14386469 (N 14386409 (L 0x2359c2c60) (nl 14386468 0x20653c2a68 0x2355c2c60)) (N 14387368 (nl 14387308 0x20655c2a68 0x234b32c60) (nl 14388207 0x2a35362360 0x434ab2c60))) (N 14412444 (N 14388268 (nl 14388238 0x234ab2c60 0x2a392e2360) (nl 14388269 0x2a352e2360 0x20646a6a68)) (N 14412446 (nl 14412445 0x68e0b1a60 0x45e0b1c60) (nl 14413344 0x25e0b1c60 0x68d1c1a60))))) (N 14414307 (N 14413407 (N 14413348 (N 14413346 (L 0x4cd1c1a60) (nl 14413347 0x2cd1c1a60 0x4ad1c1a60)) (N 14413378 (nl 14413349 0x2ad1c1a60 0x20cd1c1a62) (nl 14413379 0x2399c1c60 0x20693c1a68))) (N 14413439 (N 14413409 (nl 14413408 0x4359c1c60 0x2359c1c60) (nl 14413438 0x20653c1a68 0x2395c1c60)) (N 14413469 (nl 14413468 0x20695c1a68 0x2355c1c60) (nl 14414278 0x20655c1a68 0x238b31c60)))) (N 14415238 (N 14414368 (N 14414308 (L 0x434b31c60) (nl 14414338 0x234b31c60 0x2a39361360)) (N 14415207 (nl 14414369 0x2a35361360 0x2064725a68) (nl 14415237 0x434ab1c60 0x2c392e1360))) (N 15139648 (N 15111654 (nl 14415239 0x2a392e1360 0x20686a5a68) (nl 15138868 0x68e1c1644 0x2a65a3844)) (N 15141448 (nl 15139708 0x32d1a3844 0x2a69a3844) (nl 15142348 0x2ad0d3844 0x32d1a3844)))))) (N 15223349 (N 15169468 (N 15166646 (N 15144238 (N 15142469 (L 0x2a65a3844) (nl 15143368 0x20665a384c 0x235563844)) (N 15145168 (nl 15144268 0x2394e3844 0x2354e3844) (nl 15146069 0x235563844 0x20352e3846))) (N 15169346 (N 15168444 (nl 15166706 0x34d1a3844 0x2c69a3842) (nl 15168446 0x68d0d3844 0x2cd0d3842)) (N 15169408 (nl 15169348 0x34d1a3844 0x32d1a3844) (nl 15169409 0x2a69a3844 0x20669a384a)))) (N 15171268 (N 15170368 (N 15169469 (L 0x2a65a3844) (nl 15170308 0x20665a384c 0x235963844)) (N 15171208 (nl 15171207 0x235563844 0x4358e3844) (nl 15171238 0x2358e3844 0x2394e3844))) (N 15198268 (N 15196408 (nl 15171269 0x2354e3844 0x20352e3846) (nl 15196468 0x2359c2c44 0x2355c2c44)) (N 15223344 (nl 15222444 0x2a352e2350 0x68e0b1a42) (nl 15223348 0x68d1c1a44 0x2ad1c1a44))))) (N 15949649 (N 15224368 (N 15223408 (N 15223378 (L 0x206d1c1a4a) (nl 15223407 0x2399c1c44 0x4359c1c44)) (N 15223468 (nl 15223438 0x2359c1c44 0x2395c1c44) (nl 15223469 0x2355c1c44 0x20353c1c46))) (N 15948868 (N 15921654 (nl 15225238 0x2a35361350 0x2a392e1350) (nl 15948838 0x68e1c130c 0x2aa5a3824)) (N 15949647 (nl 15949644 0x2965a3806 0x31d1a3806) (nl 15949648 0x1932d1a3844 0x32d1a3806)))) (N 15952348 (N 15950548 (N 15949707 (nl 15949678 0x206d1c382c 0x2aa9a3824) (nl 15949708 0x4a69a3824 0x2a69a3806)) (N 15951448 (nl 15951447 0x2ad153824 0x4ad0d3824) (nl 15952347 0x2ad0d3806 0x1932d1a3844))) (N 15952469 (N 15952439 (nl 15952438 0x32d1a3806 0x2aa5a3824) (nl 15952468 0x206a5a382c 0x2965a3806)) (N 15953368 (nl 15953338 0x20665a382c 0x239563824) (nl 15954237 0x235563824 0x4394e3824))))))) (N 16033438 (N 15980307 (N 15979345 (N 15976676 (N 15955169 (N 15955138 (L 0x2394e3824) (nl 15955168 0x239563824 0x235563824)) (N 15976645 (nl 15976644 0x2035363826 0x31d1a3806) (nl 15976646 0x1934d1a3844 0x34d1a3806))) (N 15978444 (N 15977544 (nl 15976706 0x2ca9a3822 0x2969a3806) (nl 15977546 0x31d133824 0x2cd153822)) (N 15978446 (nl 15978445 0x68d0d3806 0x4cd0d3822) (nl 15979344 0x29d0d3806 0x31d1a3806)))) (N 15979407 (N 15979348 (N 15979346 (L 0x1934d1a3844) (nl 15979347 0x34d1a3806 0x1932d1a3844)) (N 15979378 (nl 15979349 0x32d1a3806 0x206d1c382c) (nl 15979379 0x2aa9a3824 0x206a9a382a))) (N 15979439 (N 15979409 (nl 15979408 0x4a69a3824 0x2a69a3806) (nl 15979438 0x20669a382a 0x2aa5a3824)) (N 15979469 (nl 15979468 0x206a5a382c 0x2965a3806) (nl 15980278 0x20665a382c 0x239963824))))) (N 16006408 (N 15981238 (N 15980368 (N 15980308 (L 0x435963824) (nl 15980338 0x235963824 0x239563824)) (N 15981207 (nl 15980369 0x235563824 0x2035363826) (nl 15981237 0x4358e3824 0x4394e3824))) (N 16006348 (N 16005444 (nl 15981239 0x2394e3824 0x20392e3826) (nl 16006344 0x68e0b2a22 0x31d1c2624)) (N 16006378 (nl 16006349 0x2ad1c2a24 0x206d1c2a2a) (nl 16006407 0x2399c2c24 0x4359c2c24)))) (N 16033344 (N 16006469 (N 16006438 (L 0x2359c2c24) (nl 16006468 0x2395c2c24 0x2355c2c24)) (N 16008238 (nl 16007368 0x20353c2c26 0x2a35362330) (nl 16032444 0x2a392e2330 0x68e0a9a06))) (N 16033377 (N 16033348 (nl 16033347 0x68d1c1a06 0x4ad1c1a24) (nl 16033349 0x2ad1c1a06 0x206d1c1a2a)) (N 16033407 (nl 16033378 0x4399c1c24 0x2399c1c24) (nl 16033437 0x4359c1c24 0x4395c1c24)))))) (N 16816469 (N 16789349 (N 16765168 (N 16035237 (N 16033439 (L 0x2395c1c24) (nl 16034338 0x20393c1c26 0x2a39361330)) (N 16762438 (nl 16759648 0x2c392e1330 0x32d1a3860) (nl 16762468 0x2aa5a3860 0x2a65a3860))) (N 16786646 (N 16766069 (nl 16765169 0x235563860 0x205554b470) (nl 16786644 0x20554cb470 0x31d1a3860)) (N 16789344 (nl 16788444 0x34d1a3860 0x68d0d3860) (nl 16789348 0x31d1a3860 0x32d1a3860)))) (N 16790368 (N 16789408 (N 16789378 (L 0x20663a3470) (nl 16789407 0x2aa9a3860 0x4a69a3860)) (N 16789468 (nl 16789438 0x2a69a3860 0x2aa5a3860) (nl 16789469 0x2a65a3860 0x20665a3470))) (N 16791268 (N 16791238 (nl 16790369 0x235563860 0x2065553470) (nl 16791239 0x2394e3860 0x20694d3470)) (N 16816348 (nl 16791269 0x2354e3860 0x20654d3470) (nl 16816468 0x2ad1c2a60 0x2355c2c60))))) (N 16870438 (N 16843439 (N 16818268 (N 16817368 (L 0x20655a2a70) (nl 16818238 0x2a35362360 0x2a392e2360)) (N 16843348 (nl 16843347 0x2a352e2360 0x4ad1c1a60) (nl 16843438 0x2ad1c1a60 0x2395c1c60))) (N 16844368 (N 16843469 (nl 16843468 0x20695a1a70 0x2355c1c60) (nl 16844338 0x20655a1a70 0x2a39361360)) (N 16845238 (nl 16845237 0x2a35361360 0x2c392e1360) (nl 16870348 0x2a392e1360 0x32d1a3860)))) (N 16874069 (N 16872238 (N 16870469 (nl 16870468 0x2aa5a3860 0x2a65a3860) (nl 16871368 0x20665a3470 0x235563860)) (N 16873168 (nl 16872268 0x2394e3860 0x2354e3860) (nl 16873169 0x235563860 0x205554b470))) (N 16927168 (N 16901069 (nl 16900168 0x20554cb470 0x5235362360) (nl 16927138 0x20546aac70 0x5239361360)) (N 16954168 (nl 16927169 0x5235361360 0x2054729c70) (nl 16955069 0xa3534a470 0x20546aac70))))))))))
set_option maxRecDepth 200000 in
private def wTree0_6 : WTree := N 18463408 (N 17680348 (N 17627308 (N 17599409 (N 17599376 (N 17599348 (nl 17599346 0x31d1a3860 0x34d1a3860) (nl 17599349 0x32d1a3860 0x20663a3470)) (N 17599406 (nl 17599378 0x2ca9a3860 0x2aa9a3860) (N 17599407 (L 0x2c69a3860) (nl 17599408 0x4a69a3860 0x2a69a3860)))) (N 17601209 (N 17600309 (nl 17600308 0x20669a3470 0x235963860) (N 17601207 (L 0x2065353470) (nl 17601208 0x4358e3860 0x2358e3860))) (N 17626348 (nl 17626346 0x20652d3470 0x2cd1c2a60) (N 17626408 (L 0x2ad1c2a60) (nl 17626409 0x2359c2c60 0x20653a2a70))))) (N 17653379 (N 17653346 (N 17628208 (nl 17628207 0x234b32c60 0x434ab2c60) (N 17653344 (L 0x234ab2c60) (nl 17653345 0x68d1c1a60 0x4cd1c1a60))) (N 17653348 (nl 17653347 0x2cd1c1a60 0x4ad1c1a60) (N 17653349 (L 0x2ad1c1a60) (nl 17653378 0x206d1a1a70 0x2399c1c60)))) (N 17654307 (N 17653408 (nl 17653407 0x20693a1a70 0x4359c1c60) (N 17653409 (L 0x2359c1c60) (nl 17654278 0x20653a1a70 0x238b31c60))) (N 17655207 (nl 17654308 0x434b31c60 0x234b31c60) (N 17680344 (L 0x434ab1c60) (nl 17680346 0x31d1a3860 0x34d1a3860)))))) (N 17683169 (N 17681308 (N 17680408 (N 17680378 (nl 17680349 0x32d1a3860 0x20663a3470) (nl 17680407 0x2aa9a3860 0x4a69a3860)) (N 17680438 (nl 17680409 0x2a69a3860 0x20669a3470) (N 17680468 (L 0x2aa5a3860) (nl 17680469 0x2a65a3860 0x20665a3470)))) (N 17682238 (N 17681369 (nl 17681368 0x235963860 0x235563860) (N 17682207 (L 0x2065553470) (nl 17682208 0x4358e3860 0x2358e3860))) (N 17682268 (nl 17682239 0x2394e3860 0x20694d3470) (N 17682269 (L 0x2354e3860) (nl 17683168 0x20654d3470 0x235563860))))) (N 17736239 (N 17709269 (N 17708368 (nl 17684069 0x205554b470 0x20554cb470) (N 17709238 (L 0x529710e360) (nl 17709268 0x529b08e360 0x529708e360))) (N 17711069 (nl 17710168 0x20646b2c70 0x5235362360) (N 17736237 (L 0x20546aac70) (nl 17736238 0x549b08d360 0x529b08d360)))) (N 18463344 (N 17737168 (nl 17737138 0x20686b1c70 0x5239361360) (N 17737169 (L 0x5235361360) (nl 18436408 0x2054729c70 0x2359c2a48))) (N 18463349 (nl 18463348 0x68d1c1a44 0x2ad1c1a44) (N 18463378 (L 0x206d1c1554) (nl 18463407 0x2399c1a48 0x4359c1a48))))))) (N 19303168 (N 19273378 (N 18493168 (N 18490469 (N 18490408 (nl 18490348 0x2359c1a48 0x32d1a3844) (nl 18490468 0x2a69a3844 0x2a65a3844)) (N 18492238 (nl 18491368 0x20655a3854 0x235553848) (N 18492268 (L 0x2394d3848) (nl 18492269 0x2354d3848 0x20646b3858)))) (N 19273344 (N 18519268 (nl 18494069 0x23534b848 0x20546ab858) (N 18546238 (L 0x529708e350) (nl 18547168 0x529b08d350 0x5235361350))) (N 19273348 (nl 19273347 0x61d1c1614 0x4ad1c1a24) (N 19273349 (L 0x23d1c1614) (nl 19273377 0x206d1c1534 0x4399c1a28))))) (N 19300439 (N 19300349 (N 19300344 (nl 19273407 0x2399c1a28 0x4359c1a28) (N 19300347 (L 0x31c3a380c) (nl 19300348 0x1932d1a3844 0x2ac3a3814))) (N 19300407 (nl 19300378 0x206d1a3834 0x2aa9a3824) (N 19300408 (L 0x4a69a3824) (nl 19300438 0x2359a3814 0x2aa5a3824)))) (N 19301369 (N 19300469 (nl 19300468 0x20695a3834 0x2355a3814) (N 19301338 (L 0x20655a3834) (nl 19301368 0x239553828 0x235553828))) (N 19302238 (nl 19302237 0x2064733838 0x4394d3828) (N 19302239 (L 0x2394d3828) (nl 19303138 0x20686b3838 0x23934b828)))))) (N 20112268 (N 20110378 (N 19356237 (N 19328368 (nl 19303169 0x23534b828 0x205472b838) (N 19329238 (L 0x529710e330) (nl 19330168 0x529b08e330 0x5235362330))) (N 20110344 (nl 19357138 0x549b08d330 0x5239361330) (N 20110348 (L 0x31d1a3860) (nl 20110349 0x32d1a3860 0x20663a3470)))) (N 20110469 (N 20110408 (nl 20110407 0x2aa9a3860 0x4a69a3860) (N 20110438 (L 0x2a69a3860) (nl 20110468 0x2aa5a3860 0x2a65a3860))) (N 20111369 (nl 20111368 0x20665a3470 0x235563860) (N 20112238 (L 0x2065553470) (nl 20112239 0x2394e3860 0x20694d3470))))) (N 20166237 (N 20138368 (N 20113168 (nl 20112269 0x2354e3860 0x20654d3470) (N 20113169 (L 0x235563860) (nl 20114069 0x205554b470 0x20554cb470))) (N 20139268 (nl 20139238 0x529710e360 0x529b08e360) (N 20140168 (L 0x529708e360) (nl 20141069 0x5235362360 0x20546aac70)))) (N 20194168 (N 20167138 (nl 20166238 0x549b08d360 0x529b08d360) (N 20167168 (L 0x5239361360) (nl 20167169 0x5235361360 0x2054729c70))) (N 20977168 (nl 20195069 0xa3534a470 0x20546aac70) (N 21787138 (L 0x5235361344) (nl 21814168 0x5239361324 0x5a35362826)))))))

set_option maxRecDepth 200000 in
private def wTree2 : WTree := N 803133677 (N 733308007 (N 527318553 (N 24556034 (N 24443529 (N 3494984 (N 3494979 (N 3494977 (L 0x8efffff00) (nl 3494978 0x8efffff00 0x8efffff00)) (N 3494982 (L 0x8efffff00) (nl 3494983 0xa8efffff00 0x807fffff00))) (N 3494994 (N 3494988 (L 0x87fffff00) (nl 3494989 0x807fffff00 0x87fffff00)) (N 24443527 (nl 24443526 0x87fffff00 0x12f6f2ef00) (nl 24443528 0x3af6f2ef00 0x62f6f2ef00)))) (N 24443544 (N 24443534 (N 24443532 (L 0x8af6f2ef00) (nl 24443533 0xb2f6f2ef00 0xdaf6f2ef00)) (N 24443538 (L 0x102f6f2ef00) (nl 24443539 0x12af6f2ef00 0x152f6f2ef00))) (N 24556028 (N 24556026 (L 0x17af6f2ef00) (nl 24556027 0x12f6eaef00 0x3af6eaef00)) (N 24556032 (nl 24556029 0x62f6eaef00 0x8af6eaef00) (nl 24556033 0xb2f6eaef00 0xdaf6eaef00))))) (N 24558669 (N 24558653 (N 24556044 (N 24556038 (L 0x102f6eaef00) (nl 24556039 0x12af6eaef00 0x152f6eaef00)) (N 24558651 (L 0x17af6eaef00) (nl 24558652 0x2035efaf00 0x4835efaf00))) (N 24558658 (N 24558654 (L 0x7035efaf00) (nl 24558657 0x9835efaf00 0x2035edef00)) (N 24558663 (nl 24558659 0x2035edef00 0x2035edef00) (nl 24558664 0x4835edef00 0x4835edef00)))) (N 104831233 (N 104831228 (N 104831226 (L 0x7035edef00) (nl 104831227 0xec3ffffe 0xec3ffffe)) (N 104831229 (L 0xec3ffffe) (nl 104831232 0xec3ffffe 0xa0ec3ffffe))) (N 104831239 (N 104831234 (L 0x787d1ffffe) (nl 104831238 0x7d1ffffe 0x787d1ffffe)) (N 527318551 (nl 104831244 0x7d1ffffe 0x7d1ffffe) (nl 527318552 0x2f6f7b5f8 0x2af6f7b5f8)))))) (N 628568564 (N 628451233 (N 527318564 (N 527318558 (N 527318554 (L 0x5af6f6fc6e) (nl 527318557 0x7af6f6f778 0xa2f6f7b5f8)) (N 527318559 (L 0xd2f6f6fc6e) (nl 527318563 0xf2f6f6f778 0x122f6f6fc6e))) (N 628451227 (N 527318569 (L 0x142f6f6f778) (nl 628451226 0x16af6f6f774 0xed7cfd78)) (N 628451229 (nl 628451228 0xed7cfd78 0xed7cfd78) (nl 628451232 0xed7cfd78 0xa0ed7cfd78)))) (N 628568552 (N 628451239 (N 628451234 (L 0x787cfaf76c) (nl 628451238 0x7d7ebd78 0x787cfaf76c)) (N 628451244 (L 0x7d7ebd78) (nl 628568551 0x7d7ebd78 0x2f6f7b5f8))) (N 628568557 (N 628568553 (L 0x2af6f7b5f8) (nl 628568554 0x52f6f7b5f8 0x2f6f3fd78)) (N 628568559 (nl 628568558 0xa2f6f7b5f8 0xcaf6f7b5f8) (nl 628568563 0x12f6f575fa 0x11af6f7b5f8))))) (N 628683727 (N 628571182 (N 628571177 (N 628568569 (L 0x3af6f575fa) (nl 628571176 0x62f6f575fa 0x2056f7b5eb)) (N 628571178 (L 0x2055f7b5f3) (nl 628571179 0x2055f7b5f3 0x2055f7b5f3))) (N 628571188 (N 628571183 (L 0x7035f5f5f9) (nl 628571184 0x4835f5f5f9 0x4855f5f5fa)) (N 628571194 (nl 628571189 0x2035f5f5f9 0x2055f5f5fa) (nl 628683726 0x2055f5f5fa 0x88b6ef33ee)))) (N 628683738 (N 628683732 (N 628683728 (L 0x17876ef35ee) (nl 628683729 0x8876ef35ee 0x75efbd78)) (N 628683733 (L 0x17876ef35ee) (nl 628683734 0x8876ef35ee 0x75efbd78))) (N 733308001 (N 628683739 (L 0x8876ef35ee) (nl 628683744 0x75efbd78 0x75efbd78)) (N 733308003 (nl 733308002 0xe15ede5de 0x3615ede5de) (nl 733308004 0x5e15ede5de 0x8615ede5de))))))) (N 738779929 (N 736683003 (N 735633677 (N 735408676 (N 733308013 (N 733308008 (L 0xae15ede5de) (nl 733308009 0xd615ede5de 0xfe15ede5de)) (N 733308014 (L 0x12615ede5de) (nl 733308019 0x14e15ede5de 0x17615ede5de))) (N 735408682 (N 735408677 (L 0x20646e27de) (nl 735408679 0x48646e27de 0x9834ce27de)) (N 735408689 (nl 735408684 0x20646c67de 0x20646c67de) (nl 735633676 0x48646c67de 0x20646e27de)))) (N 735633702 (N 735633683 (N 735633678 (L 0x48646e27de) (nl 735633682 0x70646e27de 0x20546ca7de)) (N 735633688 (L 0x20546ca7de) (nl 735633701 0x205468e7de 0x206708e7de))) (N 735633708 (N 735633703 (L 0x486708e7de) (nl 735633707 0x706708e7de 0x205648e7de)) (N 736683001 (nl 735633713 0x205648e7de 0x205468e7de) (nl 736683002 0xe15edd5de 0x3615edd5de))))) (N 736743633 (N 736683014 (N 736683008 (N 736683004 (L 0x5e15edd5de) (nl 736683007 0x8615edd5de 0xae15edd5de)) (N 736683009 (L 0xd615edd5de) (nl 736683013 0xfe15edd5de 0x12615edd5de))) (N 736743627 (N 736683019 (L 0x14e15edd5de) (nl 736743626 0x17615edd5de 0x203c2bdf5e)) (N 736743629 (nl 736743628 0x483c2bdf5e 0x703c2bdf5e) (nl 736743632 0x983c2bdf5e 0x203c2bdbde)))) (N 738671177 (N 736743639 (N 736743634 (L 0x203c2bdbde) (nl 736743638 0x203c2bdbde 0x483c2bdbde)) (N 736743644 (L 0x483c2bdbde) (nl 738671176 0x703c2bdbde 0x20647617de))) (N 738671184 (N 738671179 (L 0x48647617de) (nl 738671182 0x9834d617de 0x20647457de)) (N 738779926 (nl 738671189 0x20647457de 0x48647457de) (nl 738779927 0x20686e17de 0x48686e17de)))))) (N 789296159 (N 738896207 (N 738896178 (N 738779939 (N 738779932 (L 0x9838ce17de) (nl 738779934 0x20686c57de 0x20686c57de)) (N 738896176 (L 0x48686c57de) (nl 738896177 0x20647617de 0x48647617de))) (N 738896188 (N 738896182 (L 0x70647617de) (nl 738896183 0x20547497de 0x20547497de)) (N 738896202 (nl 738896201 0x205470d7de 0x206710d7de) (nl 738896203 0x486710d7de 0x706710d7de)))) (N 786033658 (N 786033651 (N 738896208 (L 0x205650d7de) (nl 738896213 0x205650d7de 0x205470d7de)) (N 786033653 (L 0x20646b2c5e) (nl 786033654 0x703529ac5e 0x9834aaac5e))) (N 789296151 (N 786033659 (L 0x20646a6a5e) (nl 786033669 0x20646a6a5e 0x48646a635e)) (N 789296154 (nl 789296153 0x2064731c5e 0x7035319c5e) (nl 789296158 0x9834b29c5e 0x2064725a5e))))) (N 796383664 (N 789404909 (N 789404903 (N 789296169 (L 0x2064725a5e) (nl 789404901 0x486472535e 0x20686b1c5e)) (N 789404904 (L 0x7039299c5e) (nl 789404908 0x9838aa9c5e 0x20686a5a5e))) (N 796383652 (N 789404919 (L 0x20686a5a5e) (nl 796383651 0x48686a535e 0x20546aac5e)) (N 796383657 (nl 796383654 0x48546aac5e 0x9834cb2c5e) (nl 796383659 0x20546aaa5e 0x20546aaa5e)))) (N 803133651 (N 799646154 (N 799646151 (L 0x48546aaa5e) (nl 799646152 0x2054729c5e 0x4854729c5e)) (N 799646159 (nl 799646157 0x9834d31c5e 0x2054729a5e) (nl 799646164 0x2054729a5e 0x4854729a5e))) (N 803133657 (N 803133652 (L 0x20546aac5e) (nl 803133653 0x48546aac5e 0x70546aac5e)) (N 803133663 (nl 803133658 0xc0546aac5e 0x20546aa95e) (nl 803133676 0x48546aa95e 0x20546e255e)))))))) (N 2001029888 (N 897521164 (N 840142457 (N 839917429 (N 803133702 (N 803133683 (N 803133678 (L 0x48546e255e) (nl 803133682 0x70546e255e 0x20546c655e)) (N 803133688 (L 0x20546ca55e) (nl 803133701 0x48546ca55e 0x205708e55e))) (N 803133708 (N 803133703 (L 0x485708e55e) (nl 803133707 0x705708e55e 0x205628e55e)) (N 839917426 (nl 803133713 0x205648e55e 0x485648e55e) (nl 839917427 0x20687617be 0x48687617be)))) (N 840142428 (N 839917439 (N 839917432 (L 0x9838d617be) (nl 839917434 0x20687457be 0x20687457be)) (N 840142426 (L 0x48687457be) (nl 840142427 0x20687617be 0x48687617be))) (N 840142438 (N 840142432 (L 0x70687617be) (nl 840142433 0x20587497be 0x20587497be)) (N 840142452 (nl 840142451 0x205870d7be 0x206b10d7be) (nl 840142453 0x486b10d7be 0x706b10d7be))))) (N 887279909 (N 887171158 (N 887171151 (N 840142458 (L 0x205a50d7be) (nl 840142463 0x205a50d7be 0x205870d7be)) (N 887171153 (L 0x2064732c3e) (nl 887171154 0x703531ac3e 0x9834b2ac3e))) (N 887279901 (N 887171159 (L 0x2064726a3e) (nl 887171169 0x2064726a3e 0x486472633e)) (N 887279904 (nl 887279903 0x20686b2c3e 0x703929ac3e) (nl 887279908 0x9838aaac3e 0x20686a6a3e)))) (N 890542409 (N 890542403 (N 887279919 (L 0x20686a6a3e) (nl 890542401 0x48686a633e 0x2068731c3e)) (N 890542404 (L 0x7039319c3e) (nl 890542408 0x9838b29c3e 0x2068725a3e))) (N 897521152 (N 890542419 (L 0x2068725a3e) (nl 897521151 0x486872533e 0x205472ac3e)) (N 897521157 (nl 897521154 0x485472ac3e 0x9834d32c3e) (nl 897521159 0x205472aa3e 0x205472aa3e)))))) (N 1899783628 (N 904271176 (N 900892414 (N 900892404 (N 900892401 (L 0x485472aa3e) (nl 900892402 0x2058729c3e 0x4858729c3e)) (N 900892407 (L 0x9838d31c3e) (nl 900892409 0x2058729a3e 0x2058729a3e))) (N 904271153 (N 904271151 (L 0x4858729a3e) (nl 904271152 0x205472ac3e 0x485472ac3e)) (N 904271158 (nl 904271157 0x705472ac3e 0xc05472ac3e) (nl 904271163 0x205472a93e 0x485472a93e)))) (N 904271201 (N 904271182 (N 904271177 (L 0x205476253e) (nl 904271178 0x485476253e 0x705476253e)) (N 904271183 (L 0x205474653e) (nl 904271188 0x205474a53e 0x485474a53e))) (N 904271207 (N 904271202 (L 0x205710e53e) (nl 904271203 0x485710e53e 0x705710e53e)) (N 904271213 (nl 904271208 0x205630e53e 0x205650e53e) (nl 1899783627 0x485650e53e 0x48352e2358))))) (N 1903154879 (N 1903046128 (N 1899783639 (N 1899783629 (L 0x20646a6a4a) (nl 1899783638 0x20646a6a4c 0x48352d2358)) (N 1899783644 (L 0x48352d2358) (nl 1903046127 0x20646a6c46 0x4835361358))) (N 1903046139 (N 1903046129 (L 0x2064725a4a) (nl 1903046138 0x2064725a4c 0x4835351358)) (N 1903154877 (nl 1903046144 0x4835351358 0x2064725c46) (nl 1903154878 0x48392e1358 0x20686a5a4a)))) (N 2000921129 (N 1903154894 (N 1903154888 (L 0x20686a5a4c) (nl 1903154889 0x48392d1358 0x48392d1358)) (N 2000921127 (L 0x20686a5c46) (nl 2000921128 0x4835362338 0x2064726a2a))) (N 2000921144 (N 2000921138 (L 0x2064726a2c) (nl 2000921139 0x4835352338 0x4835352338)) (N 2001029878 (nl 2001029877 0x2064726c26 0x48392e2338) (nl 2001029879 0x20686a6a2a 0x20686a6a2c))))))) (N 2622146152 (N 2416271144 (N 2315133634 (N 2004292388 (N 2004292377 (N 2001029889 (L 0x48392d2338) (nl 2001029894 0x48392d2338 0x20686a6c26)) (N 2004292378 (L 0x4839361338) (nl 2004292379 0x2068725a2a 0x2068725a2c))) (N 2315133626 (N 2004292389 (L 0x4839351338) (nl 2004292394 0x4839351338 0x2068725c26)) (N 2315133629 (nl 2315133628 0x20546aac58 0x48546aaa4a) (nl 2315133633 0x48546aaa4c 0x20546aaa58)))) (N 2318396134 (N 2318396128 (N 2315133644 (L 0x20546aaa58) (nl 2318396126 0x48546aac46 0x2054729c58)) (N 2318396129 (L 0x4854729a4a) (nl 2318396133 0x4854729a4c 0x2054729a58))) (N 2416271128 (N 2318396144 (L 0x2054729a58) (nl 2416271126 0x4854729c46 0x205472ac38)) (N 2416271133 (nl 2416271129 0x485472aa2a 0x485472aa2c) (nl 2416271134 0x205472aa38 0x205472aa38))))) (N 2618883651 (N 2419642394 (N 2419642379 (N 2419642376 (L 0x485472ac26) (nl 2419642378 0x2058729c38 0x4858729a2a)) (N 2419642383 (L 0x4858729a2c) (nl 2419642384 0x2058729a38 0x2058729a38))) (N 2618883629 (N 2618883626 (L 0x4858729c26) (nl 2618883627 0x20546aac58 0x48546aac58)) (N 2618883634 (nl 2618883632 0x9834cb2c58 0x20546aaa58) (nl 2618883639 0x20546aaa58 0x48546aaa58)))) (N 2622146126 (N 2618883657 (N 2618883652 (L 0x20546aac58) (nl 2618883654 0x20546aa4d4 0x20546aa654)) (N 2618883659 (L 0x20546aaa58) (nl 2618883664 0x20546aaa58 0x48546aaa58))) (N 2622146132 (N 2622146127 (L 0x2054729c58) (nl 2622146129 0x4854729c58 0x9834d31c58)) (N 2622146139 (nl 2622146134 0x2054729a58 0x2054729a58) (nl 2622146151 0x4854729a58 0x2054729c58)))))) (N 2726771132 (N 2723392379 (N 2625633627 (N 2622146159 (N 2622146154 (L 0x20547294d4) (nl 2622146157 0x2054729654 0x2054729a58)) (N 2622146164 (L 0x2054729a58) (nl 2625633626 0x4854729a58 0x20546aac58))) (N 2625633634 (N 2625633629 (L 0x48546aac58) (nl 2625633632 0x998469a658 0xc0546aac58)) (N 2723392376 (nl 2625633639 0x991469a658 0x70546aac46) (nl 2723392377 0x2058729c38 0x4858729c38)))) (N 2723392404 (N 2723392389 (N 2723392382 (L 0x9838d31c38) (nl 2723392384 0x2058729a38 0x2058729a38)) (N 2723392401 (L 0x4858729a38) (nl 2723392402 0x2058729c38 0x20587294b4))) (N 2723392414 (N 2723392407 (L 0x2058729634) (nl 2723392409 0x2058729a38 0x2058729a38)) (N 2726771127 (nl 2726771126 0x4858729a38 0x205472ac38) (nl 2726771129 0x485472ac38 0x998471a638))))) (N 2828133658 (N 2828133632 (N 2828133626 (N 2726771134 (L 0xc05472ac38) (nl 2726771139 0x991471a638 0x705472ac26)) (N 2828133627 (L 0x20546aac58) (nl 2828133628 0x48546aac58 0x70546aac58))) (N 2828133651 (N 2828133633 (L 0xc0546aac58) (nl 2828133638 0xe8546aac58 0x138546aac58)) (N 2828133653 (nl 2828133652 0x20546aac58 0x48546aac58) (nl 2828133657 0x70546aac58 0xc0546aac58)))) (N 2828133688 (N 2828133677 (N 2828133663 (L 0x20546aa958) (nl 2828133676 0x48546aa958 0x20546e2558)) (N 2828133682 (nl 2828133678 0x48546e2558 0x70546e2558) (nl 2828133683 0x20546c6558 0x20546ca558))) (N 2828133703 (N 2828133701 (L 0x48546ca558) (nl 2828133702 0x205708e558 0x485708e558)) (N 2828133708 (nl 2828133707 0x705708e558 0x205628e558) (nl 2828133713 0x205648e558 0x485648e558))))))))

set_option maxRecDepth 200000 in
private def wTreeS : WTree := N 25142847 (N 977743 (N 977741 (L 0xaf5f7ae00) (nl 977742 0xaf6f7ae00 0x32f6f7ae00)) (N 25142845 (nl 977744 0x5af6f7ae00 0x82f6f7ae00) (nl 25142846 0xe5f7b9f8 0xa0e5f7b9f8))) (N 29332321 (N 25142849 (nl 25142848 0x118e5f7b9f8 0x8876f735ee) (nl 29332320 0x75f7bd78 0x615ebef5c)) (N 29332323 (nl 29332322 0x615edef5c 0x2e15edef5c) (nl 29332324 0x5625edef5c 0x7e25edef5c)))

private def allRange (lo hi : ℕ) (f : ℕ → Bool) : Bool :=
  if hi ≤ lo then true
  else
    let rec go : ℕ → ℕ → Bool
      | 0, _ => true
      | n + 1, cur => f cur && go n (cur + 1)
    go (hi - lo) lo

private def bon2 (i0 c1 c2 : ℕ) (i c : ℕ) : ℕ :=
  if Nat.beq i i0 && (Nat.beq c c1 || Nat.beq c c2) then 1 else 0

private def bonS (u0 u1 u2 u3 u4 cb : ℕ) (i c : ℕ) : ℕ :=
  let ui := match i with | 0 => u0 | 1 => u1 | 2 => u2 | 3 => u3 | _ => u4
  if (bitAt ui 5 || bitAt ui 6) && Nat.beq c cb then 1 else 0

private def chkOne0 (wt : WTree) (k0 k1 k2 k3 k4 : ℕ) : Bool :=
  if !isValid5 k0 k1 k2 k3 k4 then true
  else
    let key := idx5 k0 k1 k2 k3 k4
    let code := non0Code key
    if Nat.beq code 0 then
      checkSched5 k0 k1 k2 k3 k4 (wt.get key) (fun _ _ => 0)
    else true

private def chk0Range (lo hi : ℕ) (wt : WTree) : Bool :=
  allRange lo hi fun k0 =>
  allRange k0 30 fun k1 =>
  allRange k1 30 fun k2 =>
  allRange k2 30 fun k3 =>
  allRange k3 30 fun k4 =>
    chkOne0 wt k0 k1 k2 k3 k4

private def chk2HitForSlot (k0 k1 k2 k3 k4 i0 : ℕ) : Bool :=
  let key := idx5 k0 k1 k2 k3 k4
  let ui := stateU (match i0 with | 0 => k0 | 1 => k1 | 2 => k2 | 3 => k3 | _ => k4)
  allRange 0 5 fun c1 =>
  allRange (c1 + 1) 5 fun c2 =>
    if bitAt ui c1 || bitAt ui c2 then true
    else checkSched5 k0 k1 k2 k3 k4 (wTree2.get (key * 125 + i0 * 25 + c1 * 5 + c2)) (bon2 i0 c1 c2)

private def chkOneNon0 (k0 k1 k2 k3 k4 : ℕ) : Bool :=
  let key := idx5 k0 k1 k2 k3 k4
  let code := non0Code key
  let mode := code / 8
  let param := code % 8
  let u0 := stateU k0; let u1 := stateU k1; let u2 := stateU k2
  let u3 := stateU k3; let u4 := stateU k4
  let w0 := cntBit5 u0 u1 u2 u3 u4 0; let w1 := cntBit5 u0 u1 u2 u3 u4 1
  let w2 := cntBit5 u0 u1 u2 u3 u4 2; let w3 := cntBit5 u0 u1 u2 u3 u4 3
  let w4 := cntBit5 u0 u1 u2 u3 u4 4; let w5 := cntBit5 u0 u1 u2 u3 u4 5
  let w6 := cntBit5 u0 u1 u2 u3 u4 6
  match mode with
  | 1 =>
      let wc := match param with | 0 => w0 | 1 => w1 | 2 => w2 | 3 => w3 | _ => w4
      let p := (if Nat.ble (stateDeg k0) 2 then 1 else 0) + (if Nat.ble (stateDeg k1) 2 then 1 else 0) +
               (if Nat.ble (stateDeg k2) 2 then 1 else 0) + (if Nat.ble (stateDeg k3) 2 then 1 else 0) +
               (if Nat.ble (stateDeg k4) 2 then 1 else 0)
      let mixOk := Nat.beq wc 1 || Nat.beq wc 2 || Nat.beq wc 4 ||
                   (Nat.beq wc 3 && Nat.beq param 4 && Nat.beq p 5 &&
                    Nat.beq w0 0 && Nat.beq w1 0 && Nat.beq w2 0 && Nat.beq w3 0)
      Nat.blt param 5 && Nat.beq w5 3 && Nat.beq w6 3 && mixOk &&
      allRange 0 5 fun i =>
        let ui := stateU (match i with | 0 => k0 | 1 => k1 | 2 => k2 | 3 => k3 | _ => k4)
        if !bitAt ui param then true
        else
          allRange 0 5 (fun c => if Nat.beq c param then true else !bitAt ui c) &&
          chk2HitForSlot k0 k1 k2 k3 k4 i
  | 2 =>
      let ui := stateU (match param with | 0 => k0 | 1 => k1 | 2 => k2 | 3 => k3 | _ => k4)
      Nat.blt param 5 && Nat.beq w5 1 && bitAt ui 5 &&
      allRange 0 5 (fun c => !bitAt ui c) &&
      chk2HitForSlot k0 k1 k2 k3 k4 param
  | 3 =>
      let ui := stateU (match param with | 0 => k0 | 1 => k1 | 2 => k2 | 3 => k3 | _ => k4)
      Nat.blt param 5 && Nat.beq w5 2 && Nat.beq w6 3 && bitAt ui 5 && !bitAt ui 6 &&
      allRange 0 5 (fun c => !bitAt ui c) &&
      chk2HitForSlot k0 k1 k2 k3 k4 param
  | 4 =>
      let ui := stateU (match param with | 0 => k0 | 1 => k1 | 2 => k2 | 3 => k3 | _ => k4)
      Nat.blt param 5 && Nat.beq w5 2 && Nat.beq w6 2 && bitAt ui 5 && !bitAt ui 6 &&
      allRange 0 5 (fun c => !bitAt ui c) &&
      chk2HitForSlot k0 k1 k2 k3 k4 param &&
      allRange 0 5 fun cb =>
        checkSched5 k0 k1 k2 k3 k4 (wTreeS.get (key * 5 + cb)) (bonS u0 u1 u2 u3 u4 cb)
  | _ => false

private def non0KeyCheck : Bool :=
  allRange 0 30 fun k0 =>
  allRange k0 30 fun k1 =>
  allRange k1 30 fun k2 =>
  allRange k2 30 fun k3 =>
  allRange k3 30 fun k4 =>
    if !isValid5 k0 k1 k2 k3 k4 then true
    else if Nat.beq (non0Code (idx5 k0 k1 k2 k3 k4)) 0 then true
    else chkOneNon0 k0 k1 k2 k3 k4

private lemma allRange_spec (lo hi : ℕ) (f : ℕ → Bool) (h : allRange lo hi f = true) :
    ∀ x, lo ≤ x → x < hi → f x = true := by
  unfold allRange at h
  split_ifs at h with hge
  · intro x h1 h2; omega
  · have hgo : ∀ n cur, allRange.go f n cur = true → ∀ x, cur ≤ x → x < cur + n → f x = true := by
      intro n
      induction n with
      | zero => intro cur _ x h1 h2; omega
      | succ n ih =>
        intro cur hcur x h1 h2
        simp only [allRange.go, Bool.and_eq_true] at hcur
        by_cases hx : x = cur
        · exact hx ▸ hcur.1
        · exact ih (cur + 1) hcur.2 x (by omega) (by omega)
    intro x h1 h2
    exact hgo (hi - lo) lo h x h1 (by omega)

private lemma chk0Range_spec (lo hi : ℕ) (wt : WTree) (h : chk0Range lo hi wt = true) :
    ∀ k0, lo ≤ k0 → k0 < hi → ∀ k1 k2 k3 k4, k0 ≤ k1 → k1 ≤ k2 → k2 ≤ k3 → k3 ≤ k4 → k4 < 30 →
      isValid5 k0 k1 k2 k3 k4 = true → non0Code (idx5 k0 k1 k2 k3 k4) = 0 →
      checkSched5 k0 k1 k2 k3 k4 (wt.get (idx5 k0 k1 k2 k3 k4)) (fun _ _ => 0) = true := by
  intro k0 hlo hhi k1 k2 k3 k4 h01 h12 h23 h34 h4 hval hcode
  have h0 := allRange_spec lo hi _ h k0 hlo hhi
  have h1 := allRange_spec k0 30 _ h0 k1 h01 (by omega)
  have h2 := allRange_spec k1 30 _ h1 k2 h12 (by omega)
  have h3 := allRange_spec k2 30 _ h2 k3 h23 (by omega)
  have h4' := allRange_spec k3 30 _ h3 k4 h34 h4
  simp only [chkOne0, hval, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hcode, Nat.beq_eq,
    ↓reduceIte] at h4'
  exact h4'

private def nst (g : ℕ → ℕ → ℕ → ℕ → ℕ → Bool) (k0 k1 : ℕ) : Bool :=
  allRange k1 30 fun k2 =>
  allRange k2 30 fun k3 =>
  allRange k3 30 fun k4 => g k0 k1 k2 k3 k4

private def chkNon (k0 k1 k2 k3 k4 : ℕ) : Bool :=
    if !isValid5 k0 k1 k2 k3 k4 then true
    else if Nat.beq (non0Code (idx5 k0 k1 k2 k3 k4)) 0 then true
    else chkOneNon0 k0 k1 k2 k3 k4

private lemma allRange_of (lo hi : ℕ) (f : ℕ → Bool) (h : ∀ x, lo ≤ x → x < hi → f x = true) :
    allRange lo hi f = true := by
  unfold allRange
  split_ifs with hge
  · rfl
  · have hgo : ∀ n cur, (∀ x, cur ≤ x → x < cur + n → f x = true) → allRange.go f n cur = true := by
      intro n
      induction n with
      | zero => intro cur _; rfl
      | succ n ih =>
        intro cur hc
        simp only [allRange.go, Bool.and_eq_true]
        exact ⟨hc cur le_rfl (by omega), ih (cur + 1) fun x h1 h2 => hc x (by omega) (by omega)⟩
    exact hgo (hi - lo) lo fun x h1 h2 => h x h1 (by omega)

private lemma nst_all (lo hi : ℕ) (g : ℕ → ℕ → ℕ → ℕ → ℕ → Bool)
    (h : ∀ k0, lo ≤ k0 → k0 < hi → ∀ k1, k0 ≤ k1 → k1 < 30 → nst g k0 k1 = true) :
    (allRange lo hi fun k0 => allRange k0 30 fun k1 => nst g k0 k1) = true :=
  allRange_of _ _ _ fun k0 a b => allRange_of _ _ _ fun k1 c d => h k0 a b k1 c d

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem segs0 :
    ((allRange 0 3 fun k1 => nst (chkOne0 wTree0_0) 0 k1) = true) ∧
    ((allRange 3 7 fun k1 => nst (chkOne0 wTree0_0) 0 k1) = true) ∧
    ((allRange 7 13 fun k1 => nst (chkOne0 wTree0_0) 0 k1) = true) ∧
    ((allRange 13 30 fun k1 => nst (chkOne0 wTree0_0) 0 k1) = true) ∧
    ((allRange 1 4 fun k1 => nst (chkOne0 wTree0_1) 1 k1) = true) ∧
    ((allRange 4 8 fun k1 => nst (chkOne0 wTree0_1) 1 k1) = true) ∧
    ((allRange 8 16 fun k1 => nst (chkOne0 wTree0_1) 1 k1) = true) ∧
    ((allRange 16 30 fun k1 => nst (chkOne0 wTree0_1) 1 k1) = true) ∧
    ((allRange 2 5 fun k1 => nst (chkOne0 wTree0_2) 2 k1) = true) ∧
    ((allRange 5 10 fun k1 => nst (chkOne0 wTree0_2) 2 k1) = true) ∧
    ((allRange 10 30 fun k1 => nst (chkOne0 wTree0_2) 2 k1) = true) ∧
    ((allRange 3 7 fun k1 => nst (chkOne0 wTree0_2) 3 k1) = true) ∧
    ((allRange 7 13 fun k1 => nst (chkOne0 wTree0_2) 3 k1) = true) ∧
    ((allRange 13 30 fun k1 => nst (chkOne0 wTree0_2) 3 k1) = true) ∧
    ((allRange 4 8 fun k1 => nst (chkOne0 wTree0_3) 4 k1) = true) ∧
    ((allRange 8 16 fun k1 => nst (chkOne0 wTree0_3) 4 k1) = true) ∧
    ((allRange 16 30 fun k1 => nst (chkOne0 wTree0_3) 4 k1) = true) ∧
    ((allRange 5 10 fun k1 => nst (chkOne0 wTree0_3) 5 k1) = true) ∧
    ((allRange 10 30 fun k1 => nst (chkOne0 wTree0_3) 5 k1) = true) ∧
    ((allRange 6 11 fun k1 => nst (chkOne0 wTree0_4) 6 k1) = true) := by
  have s0 : (allRange 0 3 fun k1 => nst (chkOne0 wTree0_0) 0 k1) = true := by decide +kernel
  have s1 : (allRange 3 7 fun k1 => nst (chkOne0 wTree0_0) 0 k1) = true := by decide +kernel
  have s2 : (allRange 7 13 fun k1 => nst (chkOne0 wTree0_0) 0 k1) = true := by decide +kernel
  have s3 : (allRange 13 30 fun k1 => nst (chkOne0 wTree0_0) 0 k1) = true := by decide +kernel
  have s4 : (allRange 1 4 fun k1 => nst (chkOne0 wTree0_1) 1 k1) = true := by decide +kernel
  have s5 : (allRange 4 8 fun k1 => nst (chkOne0 wTree0_1) 1 k1) = true := by decide +kernel
  have s6 : (allRange 8 16 fun k1 => nst (chkOne0 wTree0_1) 1 k1) = true := by decide +kernel
  have s7 : (allRange 16 30 fun k1 => nst (chkOne0 wTree0_1) 1 k1) = true := by decide +kernel
  have s8 : (allRange 2 5 fun k1 => nst (chkOne0 wTree0_2) 2 k1) = true := by decide +kernel
  have s9 : (allRange 5 10 fun k1 => nst (chkOne0 wTree0_2) 2 k1) = true := by decide +kernel
  have s10 : (allRange 10 30 fun k1 => nst (chkOne0 wTree0_2) 2 k1) = true := by decide +kernel
  have s11 : (allRange 3 7 fun k1 => nst (chkOne0 wTree0_2) 3 k1) = true := by decide +kernel
  have s12 : (allRange 7 13 fun k1 => nst (chkOne0 wTree0_2) 3 k1) = true := by decide +kernel
  have s13 : (allRange 13 30 fun k1 => nst (chkOne0 wTree0_2) 3 k1) = true := by decide +kernel
  have s14 : (allRange 4 8 fun k1 => nst (chkOne0 wTree0_3) 4 k1) = true := by decide +kernel
  have s15 : (allRange 8 16 fun k1 => nst (chkOne0 wTree0_3) 4 k1) = true := by decide +kernel
  have s16 : (allRange 16 30 fun k1 => nst (chkOne0 wTree0_3) 4 k1) = true := by decide +kernel
  have s17 : (allRange 5 10 fun k1 => nst (chkOne0 wTree0_3) 5 k1) = true := by decide +kernel
  have s18 : (allRange 10 30 fun k1 => nst (chkOne0 wTree0_3) 5 k1) = true := by decide +kernel
  have s19 : (allRange 6 11 fun k1 => nst (chkOne0 wTree0_4) 6 k1) = true := by decide +kernel
  exact ⟨s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19⟩

private theorem sg_s0 : (allRange 0 3 fun k1 => nst (chkOne0 wTree0_0) 0 k1) = true := segs0.1
private theorem sg_s1 : (allRange 3 7 fun k1 => nst (chkOne0 wTree0_0) 0 k1) = true := segs0.2.1
private theorem sg_s2 : (allRange 7 13 fun k1 => nst (chkOne0 wTree0_0) 0 k1) = true := segs0.2.2.1
private theorem sg_s3 : (allRange 13 30 fun k1 => nst (chkOne0 wTree0_0) 0 k1) = true := segs0.2.2.2.1
private theorem sg_s4 : (allRange 1 4 fun k1 => nst (chkOne0 wTree0_1) 1 k1) = true := segs0.2.2.2.2.1
private theorem sg_s5 : (allRange 4 8 fun k1 => nst (chkOne0 wTree0_1) 1 k1) = true := segs0.2.2.2.2.2.1
private theorem sg_s6 : (allRange 8 16 fun k1 => nst (chkOne0 wTree0_1) 1 k1) = true := segs0.2.2.2.2.2.2.1
private theorem sg_s7 : (allRange 16 30 fun k1 => nst (chkOne0 wTree0_1) 1 k1) = true := segs0.2.2.2.2.2.2.2.1
private theorem sg_s8 : (allRange 2 5 fun k1 => nst (chkOne0 wTree0_2) 2 k1) = true := segs0.2.2.2.2.2.2.2.2.1
private theorem sg_s9 : (allRange 5 10 fun k1 => nst (chkOne0 wTree0_2) 2 k1) = true := segs0.2.2.2.2.2.2.2.2.2.1
private theorem sg_s10 : (allRange 10 30 fun k1 => nst (chkOne0 wTree0_2) 2 k1) = true := segs0.2.2.2.2.2.2.2.2.2.2.1
private theorem sg_s11 : (allRange 3 7 fun k1 => nst (chkOne0 wTree0_2) 3 k1) = true := segs0.2.2.2.2.2.2.2.2.2.2.2.1
private theorem sg_s12 : (allRange 7 13 fun k1 => nst (chkOne0 wTree0_2) 3 k1) = true := segs0.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem sg_s13 : (allRange 13 30 fun k1 => nst (chkOne0 wTree0_2) 3 k1) = true := segs0.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem sg_s14 : (allRange 4 8 fun k1 => nst (chkOne0 wTree0_3) 4 k1) = true := segs0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem sg_s15 : (allRange 8 16 fun k1 => nst (chkOne0 wTree0_3) 4 k1) = true := segs0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem sg_s16 : (allRange 16 30 fun k1 => nst (chkOne0 wTree0_3) 4 k1) = true := segs0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem sg_s17 : (allRange 5 10 fun k1 => nst (chkOne0 wTree0_3) 5 k1) = true := segs0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem sg_s18 : (allRange 10 30 fun k1 => nst (chkOne0 wTree0_3) 5 k1) = true := segs0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem sg_s19 : (allRange 6 11 fun k1 => nst (chkOne0 wTree0_4) 6 k1) = true := segs0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem segs1 :
    ((allRange 11 30 fun k1 => nst (chkOne0 wTree0_4) 6 k1) = true) ∧
    ((allRange 7 13 fun k1 => nst (chkOne0 wTree0_4) 7 k1) = true) ∧
    ((allRange 13 30 fun k1 => nst (chkOne0 wTree0_4) 7 k1) = true) ∧
    ((allRange 8 9 fun k0 => allRange k0 30 fun k1 => nst (chkOne0 wTree0_5) k0 k1) = true) ∧
    ((allRange 9 10 fun k0 => allRange k0 30 fun k1 => nst (chkOne0 wTree0_5) k0 k1) = true) ∧
    ((allRange 10 11 fun k0 => allRange k0 30 fun k1 => nst (chkOne0 wTree0_5) k0 k1) = true) ∧
    ((allRange 11 12 fun k0 => allRange k0 30 fun k1 => nst (chkOne0 wTree0_5) k0 k1) = true) ∧
    ((allRange 12 14 fun k0 => allRange k0 30 fun k1 => nst (chkOne0 wTree0_5) k0 k1) = true) ∧
    ((allRange 14 19 fun k0 => allRange k0 30 fun k1 => nst (chkOne0 wTree0_5) k0 k1) = true) ∧
    ((allRange 19 21 fun k0 => allRange k0 30 fun k1 => nst (chkOne0 wTree0_5) k0 k1) = true) ∧
    ((allRange 21 30 fun k0 => allRange k0 30 fun k1 => nst (chkOne0 wTree0_6) k0 k1) = true) ∧
    ((allRange 0 3 fun k1 => nst (chkNon) 0 k1) = true) ∧
    ((allRange 3 7 fun k1 => nst (chkNon) 0 k1) = true) ∧
    ((allRange 7 13 fun k1 => nst (chkNon) 0 k1) = true) ∧
    ((allRange 13 30 fun k1 => nst (chkNon) 0 k1) = true) ∧
    ((allRange 1 4 fun k1 => nst (chkNon) 1 k1) = true) ∧
    ((allRange 4 8 fun k1 => nst (chkNon) 1 k1) = true) ∧
    ((allRange 8 16 fun k1 => nst (chkNon) 1 k1) = true) ∧
    ((allRange 16 30 fun k1 => nst (chkNon) 1 k1) = true) ∧
    ((allRange 2 5 fun k1 => nst (chkNon) 2 k1) = true) ∧
    ((allRange 5 10 fun k1 => nst (chkNon) 2 k1) = true) := by
  have s20 : (allRange 11 30 fun k1 => nst (chkOne0 wTree0_4) 6 k1) = true := by decide +kernel
  have s21 : (allRange 7 13 fun k1 => nst (chkOne0 wTree0_4) 7 k1) = true := by decide +kernel
  have s22 : (allRange 13 30 fun k1 => nst (chkOne0 wTree0_4) 7 k1) = true := by decide +kernel
  have s23 : (allRange 8 9 fun k0 => allRange k0 30 fun k1 => nst (chkOne0 wTree0_5) k0 k1) = true := by decide +kernel
  have s24 : (allRange 9 10 fun k0 => allRange k0 30 fun k1 => nst (chkOne0 wTree0_5) k0 k1) = true := by decide +kernel
  have s25 : (allRange 10 11 fun k0 => allRange k0 30 fun k1 => nst (chkOne0 wTree0_5) k0 k1) = true := by decide +kernel
  have s26 : (allRange 11 12 fun k0 => allRange k0 30 fun k1 => nst (chkOne0 wTree0_5) k0 k1) = true := by decide +kernel
  have s27 : (allRange 12 14 fun k0 => allRange k0 30 fun k1 => nst (chkOne0 wTree0_5) k0 k1) = true := by decide +kernel
  have s28 : (allRange 14 19 fun k0 => allRange k0 30 fun k1 => nst (chkOne0 wTree0_5) k0 k1) = true := by decide +kernel
  have s29 : (allRange 19 21 fun k0 => allRange k0 30 fun k1 => nst (chkOne0 wTree0_5) k0 k1) = true := by decide +kernel
  have s30 : (allRange 21 30 fun k0 => allRange k0 30 fun k1 => nst (chkOne0 wTree0_6) k0 k1) = true := by decide +kernel
  have s31 : (allRange 0 3 fun k1 => nst (chkNon) 0 k1) = true := by decide +kernel
  have s32 : (allRange 3 7 fun k1 => nst (chkNon) 0 k1) = true := by decide +kernel
  have s33 : (allRange 7 13 fun k1 => nst (chkNon) 0 k1) = true := by decide +kernel
  have s34 : (allRange 13 30 fun k1 => nst (chkNon) 0 k1) = true := by decide +kernel
  have s35 : (allRange 1 4 fun k1 => nst (chkNon) 1 k1) = true := by decide +kernel
  have s36 : (allRange 4 8 fun k1 => nst (chkNon) 1 k1) = true := by decide +kernel
  have s37 : (allRange 8 16 fun k1 => nst (chkNon) 1 k1) = true := by decide +kernel
  have s38 : (allRange 16 30 fun k1 => nst (chkNon) 1 k1) = true := by decide +kernel
  have s39 : (allRange 2 5 fun k1 => nst (chkNon) 2 k1) = true := by decide +kernel
  have s40 : (allRange 5 10 fun k1 => nst (chkNon) 2 k1) = true := by decide +kernel
  exact ⟨s20, s21, s22, s23, s24, s25, s26, s27, s28, s29, s30, s31, s32, s33, s34, s35, s36, s37, s38, s39, s40⟩

private theorem sg_s20 : (allRange 11 30 fun k1 => nst (chkOne0 wTree0_4) 6 k1) = true := segs1.1
private theorem sg_s21 : (allRange 7 13 fun k1 => nst (chkOne0 wTree0_4) 7 k1) = true := segs1.2.1
private theorem sg_s22 : (allRange 13 30 fun k1 => nst (chkOne0 wTree0_4) 7 k1) = true := segs1.2.2.1
private theorem sg_s23 : (allRange 8 9 fun k0 => allRange k0 30 fun k1 => nst (chkOne0 wTree0_5) k0 k1) = true := segs1.2.2.2.1
private theorem sg_s24 : (allRange 9 10 fun k0 => allRange k0 30 fun k1 => nst (chkOne0 wTree0_5) k0 k1) = true := segs1.2.2.2.2.1
private theorem sg_s25 : (allRange 10 11 fun k0 => allRange k0 30 fun k1 => nst (chkOne0 wTree0_5) k0 k1) = true := segs1.2.2.2.2.2.1
private theorem sg_s26 : (allRange 11 12 fun k0 => allRange k0 30 fun k1 => nst (chkOne0 wTree0_5) k0 k1) = true := segs1.2.2.2.2.2.2.1
private theorem sg_s27 : (allRange 12 14 fun k0 => allRange k0 30 fun k1 => nst (chkOne0 wTree0_5) k0 k1) = true := segs1.2.2.2.2.2.2.2.1
private theorem sg_s28 : (allRange 14 19 fun k0 => allRange k0 30 fun k1 => nst (chkOne0 wTree0_5) k0 k1) = true := segs1.2.2.2.2.2.2.2.2.1
private theorem sg_s29 : (allRange 19 21 fun k0 => allRange k0 30 fun k1 => nst (chkOne0 wTree0_5) k0 k1) = true := segs1.2.2.2.2.2.2.2.2.2.1
private theorem sg_s30 : (allRange 21 30 fun k0 => allRange k0 30 fun k1 => nst (chkOne0 wTree0_6) k0 k1) = true := segs1.2.2.2.2.2.2.2.2.2.2.1
private theorem sg_s31 : (allRange 0 3 fun k1 => nst (chkNon) 0 k1) = true := segs1.2.2.2.2.2.2.2.2.2.2.2.1
private theorem sg_s32 : (allRange 3 7 fun k1 => nst (chkNon) 0 k1) = true := segs1.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem sg_s33 : (allRange 7 13 fun k1 => nst (chkNon) 0 k1) = true := segs1.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem sg_s34 : (allRange 13 30 fun k1 => nst (chkNon) 0 k1) = true := segs1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem sg_s35 : (allRange 1 4 fun k1 => nst (chkNon) 1 k1) = true := segs1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem sg_s36 : (allRange 4 8 fun k1 => nst (chkNon) 1 k1) = true := segs1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem sg_s37 : (allRange 8 16 fun k1 => nst (chkNon) 1 k1) = true := segs1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem sg_s38 : (allRange 16 30 fun k1 => nst (chkNon) 1 k1) = true := segs1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem sg_s39 : (allRange 2 5 fun k1 => nst (chkNon) 2 k1) = true := segs1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem sg_s40 : (allRange 5 10 fun k1 => nst (chkNon) 2 k1) = true := segs1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem segs2 :
    ((allRange 10 30 fun k1 => nst (chkNon) 2 k1) = true) ∧
    ((allRange 3 7 fun k1 => nst (chkNon) 3 k1) = true) ∧
    ((allRange 7 13 fun k1 => nst (chkNon) 3 k1) = true) ∧
    ((allRange 13 30 fun k1 => nst (chkNon) 3 k1) = true) ∧
    ((allRange 4 8 fun k1 => nst (chkNon) 4 k1) = true) ∧
    ((allRange 8 16 fun k1 => nst (chkNon) 4 k1) = true) ∧
    ((allRange 16 30 fun k1 => nst (chkNon) 4 k1) = true) ∧
    ((allRange 5 10 fun k1 => nst (chkNon) 5 k1) = true) ∧
    ((allRange 10 30 fun k1 => nst (chkNon) 5 k1) = true) ∧
    ((allRange 6 11 fun k1 => nst (chkNon) 6 k1) = true) ∧
    ((allRange 11 30 fun k1 => nst (chkNon) 6 k1) = true) ∧
    ((allRange 7 13 fun k1 => nst (chkNon) 7 k1) = true) ∧
    ((allRange 13 30 fun k1 => nst (chkNon) 7 k1) = true) ∧
    ((allRange 8 9 fun k0 => allRange k0 30 fun k1 => nst (chkNon) k0 k1) = true) ∧
    ((allRange 9 10 fun k0 => allRange k0 30 fun k1 => nst (chkNon) k0 k1) = true) ∧
    ((allRange 10 11 fun k0 => allRange k0 30 fun k1 => nst (chkNon) k0 k1) = true) ∧
    ((allRange 11 12 fun k0 => allRange k0 30 fun k1 => nst (chkNon) k0 k1) = true) ∧
    ((allRange 12 14 fun k0 => allRange k0 30 fun k1 => nst (chkNon) k0 k1) = true) ∧
    ((allRange 14 19 fun k0 => allRange k0 30 fun k1 => nst (chkNon) k0 k1) = true) ∧
    ((allRange 19 30 fun k0 => allRange k0 30 fun k1 => nst (chkNon) k0 k1) = true) := by
  have s41 : (allRange 10 30 fun k1 => nst (chkNon) 2 k1) = true := by decide +kernel
  have s42 : (allRange 3 7 fun k1 => nst (chkNon) 3 k1) = true := by decide +kernel
  have s43 : (allRange 7 13 fun k1 => nst (chkNon) 3 k1) = true := by decide +kernel
  have s44 : (allRange 13 30 fun k1 => nst (chkNon) 3 k1) = true := by decide +kernel
  have s45 : (allRange 4 8 fun k1 => nst (chkNon) 4 k1) = true := by decide +kernel
  have s46 : (allRange 8 16 fun k1 => nst (chkNon) 4 k1) = true := by decide +kernel
  have s47 : (allRange 16 30 fun k1 => nst (chkNon) 4 k1) = true := by decide +kernel
  have s48 : (allRange 5 10 fun k1 => nst (chkNon) 5 k1) = true := by decide +kernel
  have s49 : (allRange 10 30 fun k1 => nst (chkNon) 5 k1) = true := by decide +kernel
  have s50 : (allRange 6 11 fun k1 => nst (chkNon) 6 k1) = true := by decide +kernel
  have s51 : (allRange 11 30 fun k1 => nst (chkNon) 6 k1) = true := by decide +kernel
  have s52 : (allRange 7 13 fun k1 => nst (chkNon) 7 k1) = true := by decide +kernel
  have s53 : (allRange 13 30 fun k1 => nst (chkNon) 7 k1) = true := by decide +kernel
  have s54 : (allRange 8 9 fun k0 => allRange k0 30 fun k1 => nst (chkNon) k0 k1) = true := by decide +kernel
  have s55 : (allRange 9 10 fun k0 => allRange k0 30 fun k1 => nst (chkNon) k0 k1) = true := by decide +kernel
  have s56 : (allRange 10 11 fun k0 => allRange k0 30 fun k1 => nst (chkNon) k0 k1) = true := by decide +kernel
  have s57 : (allRange 11 12 fun k0 => allRange k0 30 fun k1 => nst (chkNon) k0 k1) = true := by decide +kernel
  have s58 : (allRange 12 14 fun k0 => allRange k0 30 fun k1 => nst (chkNon) k0 k1) = true := by decide +kernel
  have s59 : (allRange 14 19 fun k0 => allRange k0 30 fun k1 => nst (chkNon) k0 k1) = true := by decide +kernel
  have s60 : (allRange 19 30 fun k0 => allRange k0 30 fun k1 => nst (chkNon) k0 k1) = true := by decide +kernel
  exact ⟨s41, s42, s43, s44, s45, s46, s47, s48, s49, s50, s51, s52, s53, s54, s55, s56, s57, s58, s59, s60⟩

private theorem sg_s41 : (allRange 10 30 fun k1 => nst (chkNon) 2 k1) = true := segs2.1
private theorem sg_s42 : (allRange 3 7 fun k1 => nst (chkNon) 3 k1) = true := segs2.2.1
private theorem sg_s43 : (allRange 7 13 fun k1 => nst (chkNon) 3 k1) = true := segs2.2.2.1
private theorem sg_s44 : (allRange 13 30 fun k1 => nst (chkNon) 3 k1) = true := segs2.2.2.2.1
private theorem sg_s45 : (allRange 4 8 fun k1 => nst (chkNon) 4 k1) = true := segs2.2.2.2.2.1
private theorem sg_s46 : (allRange 8 16 fun k1 => nst (chkNon) 4 k1) = true := segs2.2.2.2.2.2.1
private theorem sg_s47 : (allRange 16 30 fun k1 => nst (chkNon) 4 k1) = true := segs2.2.2.2.2.2.2.1
private theorem sg_s48 : (allRange 5 10 fun k1 => nst (chkNon) 5 k1) = true := segs2.2.2.2.2.2.2.2.1
private theorem sg_s49 : (allRange 10 30 fun k1 => nst (chkNon) 5 k1) = true := segs2.2.2.2.2.2.2.2.2.1
private theorem sg_s50 : (allRange 6 11 fun k1 => nst (chkNon) 6 k1) = true := segs2.2.2.2.2.2.2.2.2.2.1
private theorem sg_s51 : (allRange 11 30 fun k1 => nst (chkNon) 6 k1) = true := segs2.2.2.2.2.2.2.2.2.2.2.1
private theorem sg_s52 : (allRange 7 13 fun k1 => nst (chkNon) 7 k1) = true := segs2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem sg_s53 : (allRange 13 30 fun k1 => nst (chkNon) 7 k1) = true := segs2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem sg_s54 : (allRange 8 9 fun k0 => allRange k0 30 fun k1 => nst (chkNon) k0 k1) = true := segs2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem sg_s55 : (allRange 9 10 fun k0 => allRange k0 30 fun k1 => nst (chkNon) k0 k1) = true := segs2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem sg_s56 : (allRange 10 11 fun k0 => allRange k0 30 fun k1 => nst (chkNon) k0 k1) = true := segs2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem sg_s57 : (allRange 11 12 fun k0 => allRange k0 30 fun k1 => nst (chkNon) k0 k1) = true := segs2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem sg_s58 : (allRange 12 14 fun k0 => allRange k0 30 fun k1 => nst (chkNon) k0 k1) = true := segs2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem sg_s59 : (allRange 14 19 fun k0 => allRange k0 30 fun k1 => nst (chkNon) k0 k1) = true := segs2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem sg_s60 : (allRange 19 30 fun k0 => allRange k0 30 fun k1 => nst (chkNon) k0 k1) = true := segs2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

set_option maxHeartbeats 8000000 in
private lemma chk0_chunk0 : chk0Range 0 1 wTree0_0 = true := by
  unfold chk0Range
  refine nst_all 0 1 (chkOne0 wTree0_0) fun k0 a b k1 c d => ?_
  by_cases h_s0 : k0 < 1
  · obtain rfl : k0 = 0 := by omega
    by_cases q_s0 : k1 < 3
    · exact allRange_spec 0 3 _ sg_s0 k1 (by omega) (by omega)
    by_cases q_s1 : k1 < 7
    · exact allRange_spec 3 7 _ sg_s1 k1 (by omega) (by omega)
    by_cases q_s2 : k1 < 13
    · exact allRange_spec 7 13 _ sg_s2 k1 (by omega) (by omega)
    exact allRange_spec 13 30 _ sg_s3 k1 (by omega) (by omega)
  omega

set_option maxHeartbeats 8000000 in
private lemma chk0_chunk1 : chk0Range 1 2 wTree0_1 = true := by
  unfold chk0Range
  refine nst_all 1 2 (chkOne0 wTree0_1) fun k0 a b k1 c d => ?_
  by_cases h_s4 : k0 < 2
  · obtain rfl : k0 = 1 := by omega
    by_cases q_s4 : k1 < 4
    · exact allRange_spec 1 4 _ sg_s4 k1 (by omega) (by omega)
    by_cases q_s5 : k1 < 8
    · exact allRange_spec 4 8 _ sg_s5 k1 (by omega) (by omega)
    by_cases q_s6 : k1 < 16
    · exact allRange_spec 8 16 _ sg_s6 k1 (by omega) (by omega)
    exact allRange_spec 16 30 _ sg_s7 k1 (by omega) (by omega)
  omega

set_option maxHeartbeats 8000000 in
private lemma chk0_chunk2 : chk0Range 2 4 wTree0_2 = true := by
  unfold chk0Range
  refine nst_all 2 4 (chkOne0 wTree0_2) fun k0 a b k1 c d => ?_
  by_cases h_s8 : k0 < 3
  · obtain rfl : k0 = 2 := by omega
    by_cases q_s8 : k1 < 5
    · exact allRange_spec 2 5 _ sg_s8 k1 (by omega) (by omega)
    by_cases q_s9 : k1 < 10
    · exact allRange_spec 5 10 _ sg_s9 k1 (by omega) (by omega)
    exact allRange_spec 10 30 _ sg_s10 k1 (by omega) (by omega)
  by_cases h_s11 : k0 < 4
  · obtain rfl : k0 = 3 := by omega
    by_cases q_s11 : k1 < 7
    · exact allRange_spec 3 7 _ sg_s11 k1 (by omega) (by omega)
    by_cases q_s12 : k1 < 13
    · exact allRange_spec 7 13 _ sg_s12 k1 (by omega) (by omega)
    exact allRange_spec 13 30 _ sg_s13 k1 (by omega) (by omega)
  omega

set_option maxHeartbeats 8000000 in
private lemma chk0_chunk3 : chk0Range 4 6 wTree0_3 = true := by
  unfold chk0Range
  refine nst_all 4 6 (chkOne0 wTree0_3) fun k0 a b k1 c d => ?_
  by_cases h_s14 : k0 < 5
  · obtain rfl : k0 = 4 := by omega
    by_cases q_s14 : k1 < 8
    · exact allRange_spec 4 8 _ sg_s14 k1 (by omega) (by omega)
    by_cases q_s15 : k1 < 16
    · exact allRange_spec 8 16 _ sg_s15 k1 (by omega) (by omega)
    exact allRange_spec 16 30 _ sg_s16 k1 (by omega) (by omega)
  by_cases h_s17 : k0 < 6
  · obtain rfl : k0 = 5 := by omega
    by_cases q_s17 : k1 < 10
    · exact allRange_spec 5 10 _ sg_s17 k1 (by omega) (by omega)
    exact allRange_spec 10 30 _ sg_s18 k1 (by omega) (by omega)
  omega

set_option maxHeartbeats 8000000 in
private lemma chk0_chunk4 : chk0Range 6 8 wTree0_4 = true := by
  unfold chk0Range
  refine nst_all 6 8 (chkOne0 wTree0_4) fun k0 a b k1 c d => ?_
  by_cases h_s19 : k0 < 7
  · obtain rfl : k0 = 6 := by omega
    by_cases q_s19 : k1 < 11
    · exact allRange_spec 6 11 _ sg_s19 k1 (by omega) (by omega)
    exact allRange_spec 11 30 _ sg_s20 k1 (by omega) (by omega)
  by_cases h_s21 : k0 < 8
  · obtain rfl : k0 = 7 := by omega
    by_cases q_s21 : k1 < 13
    · exact allRange_spec 7 13 _ sg_s21 k1 (by omega) (by omega)
    exact allRange_spec 13 30 _ sg_s22 k1 (by omega) (by omega)
  omega

set_option maxHeartbeats 8000000 in
private lemma chk0_chunk5 : chk0Range 8 21 wTree0_5 = true := by
  unfold chk0Range
  refine nst_all 8 21 (chkOne0 wTree0_5) fun k0 a b k1 c d => ?_
  by_cases h_s23 : k0 < 9
  · exact allRange_spec k0 30 _ (allRange_spec 8 9 _ sg_s23 k0 (by omega) h_s23) k1 c d
  by_cases h_s24 : k0 < 10
  · exact allRange_spec k0 30 _ (allRange_spec 9 10 _ sg_s24 k0 (by omega) h_s24) k1 c d
  by_cases h_s25 : k0 < 11
  · exact allRange_spec k0 30 _ (allRange_spec 10 11 _ sg_s25 k0 (by omega) h_s25) k1 c d
  by_cases h_s26 : k0 < 12
  · exact allRange_spec k0 30 _ (allRange_spec 11 12 _ sg_s26 k0 (by omega) h_s26) k1 c d
  by_cases h_s27 : k0 < 14
  · exact allRange_spec k0 30 _ (allRange_spec 12 14 _ sg_s27 k0 (by omega) h_s27) k1 c d
  by_cases h_s28 : k0 < 19
  · exact allRange_spec k0 30 _ (allRange_spec 14 19 _ sg_s28 k0 (by omega) h_s28) k1 c d
  by_cases h_s29 : k0 < 21
  · exact allRange_spec k0 30 _ (allRange_spec 19 21 _ sg_s29 k0 (by omega) h_s29) k1 c d
  omega

set_option maxHeartbeats 8000000 in
private lemma chk0_chunk6 : chk0Range 21 30 wTree0_6 = true := by
  unfold chk0Range
  refine nst_all 21 30 (chkOne0 wTree0_6) fun k0 a b k1 c d => ?_
  by_cases h_s30 : k0 < 30
  · exact allRange_spec k0 30 _ (allRange_spec 21 30 _ sg_s30 k0 (by omega) h_s30) k1 c d
  omega

set_option maxHeartbeats 8000000 in
private lemma chkNon0_all : non0KeyCheck = true := by
  unfold non0KeyCheck
  refine nst_all 0 30 (chkNon) fun k0 a b k1 c d => ?_
  by_cases h_s31 : k0 < 1
  · obtain rfl : k0 = 0 := by omega
    by_cases q_s31 : k1 < 3
    · exact allRange_spec 0 3 _ sg_s31 k1 (by omega) (by omega)
    by_cases q_s32 : k1 < 7
    · exact allRange_spec 3 7 _ sg_s32 k1 (by omega) (by omega)
    by_cases q_s33 : k1 < 13
    · exact allRange_spec 7 13 _ sg_s33 k1 (by omega) (by omega)
    exact allRange_spec 13 30 _ sg_s34 k1 (by omega) (by omega)
  by_cases h_s35 : k0 < 2
  · obtain rfl : k0 = 1 := by omega
    by_cases q_s35 : k1 < 4
    · exact allRange_spec 1 4 _ sg_s35 k1 (by omega) (by omega)
    by_cases q_s36 : k1 < 8
    · exact allRange_spec 4 8 _ sg_s36 k1 (by omega) (by omega)
    by_cases q_s37 : k1 < 16
    · exact allRange_spec 8 16 _ sg_s37 k1 (by omega) (by omega)
    exact allRange_spec 16 30 _ sg_s38 k1 (by omega) (by omega)
  by_cases h_s39 : k0 < 3
  · obtain rfl : k0 = 2 := by omega
    by_cases q_s39 : k1 < 5
    · exact allRange_spec 2 5 _ sg_s39 k1 (by omega) (by omega)
    by_cases q_s40 : k1 < 10
    · exact allRange_spec 5 10 _ sg_s40 k1 (by omega) (by omega)
    exact allRange_spec 10 30 _ sg_s41 k1 (by omega) (by omega)
  by_cases h_s42 : k0 < 4
  · obtain rfl : k0 = 3 := by omega
    by_cases q_s42 : k1 < 7
    · exact allRange_spec 3 7 _ sg_s42 k1 (by omega) (by omega)
    by_cases q_s43 : k1 < 13
    · exact allRange_spec 7 13 _ sg_s43 k1 (by omega) (by omega)
    exact allRange_spec 13 30 _ sg_s44 k1 (by omega) (by omega)
  by_cases h_s45 : k0 < 5
  · obtain rfl : k0 = 4 := by omega
    by_cases q_s45 : k1 < 8
    · exact allRange_spec 4 8 _ sg_s45 k1 (by omega) (by omega)
    by_cases q_s46 : k1 < 16
    · exact allRange_spec 8 16 _ sg_s46 k1 (by omega) (by omega)
    exact allRange_spec 16 30 _ sg_s47 k1 (by omega) (by omega)
  by_cases h_s48 : k0 < 6
  · obtain rfl : k0 = 5 := by omega
    by_cases q_s48 : k1 < 10
    · exact allRange_spec 5 10 _ sg_s48 k1 (by omega) (by omega)
    exact allRange_spec 10 30 _ sg_s49 k1 (by omega) (by omega)
  by_cases h_s50 : k0 < 7
  · obtain rfl : k0 = 6 := by omega
    by_cases q_s50 : k1 < 11
    · exact allRange_spec 6 11 _ sg_s50 k1 (by omega) (by omega)
    exact allRange_spec 11 30 _ sg_s51 k1 (by omega) (by omega)
  by_cases h_s52 : k0 < 8
  · obtain rfl : k0 = 7 := by omega
    by_cases q_s52 : k1 < 13
    · exact allRange_spec 7 13 _ sg_s52 k1 (by omega) (by omega)
    exact allRange_spec 13 30 _ sg_s53 k1 (by omega) (by omega)
  by_cases h_s54 : k0 < 9
  · exact allRange_spec k0 30 _ (allRange_spec 8 9 _ sg_s54 k0 (by omega) h_s54) k1 c d
  by_cases h_s55 : k0 < 10
  · exact allRange_spec k0 30 _ (allRange_spec 9 10 _ sg_s55 k0 (by omega) h_s55) k1 c d
  by_cases h_s56 : k0 < 11
  · exact allRange_spec k0 30 _ (allRange_spec 10 11 _ sg_s56 k0 (by omega) h_s56) k1 c d
  by_cases h_s57 : k0 < 12
  · exact allRange_spec k0 30 _ (allRange_spec 11 12 _ sg_s57 k0 (by omega) h_s57) k1 c d
  by_cases h_s58 : k0 < 14
  · exact allRange_spec k0 30 _ (allRange_spec 12 14 _ sg_s58 k0 (by omega) h_s58) k1 c d
  by_cases h_s59 : k0 < 19
  · exact allRange_spec k0 30 _ (allRange_spec 14 19 _ sg_s59 k0 (by omega) h_s59) k1 c d
  by_cases h_s60 : k0 < 30
  · exact allRange_spec k0 30 _ (allRange_spec 19 30 _ sg_s60 k0 (by omega) h_s60) k1 c d
  omega

private lemma chk0_all (k0 k1 k2 k3 k4 : ℕ)
    (h01 : k0 ≤ k1) (h12 : k1 ≤ k2) (h23 : k2 ≤ k3) (h34 : k3 ≤ k4) (h4 : k4 < 30)
    (hval : isValid5 k0 k1 k2 k3 k4 = true)
    (hcode : non0Code (idx5 k0 k1 k2 k3 k4) = 0) :
    ∃ w : ℕ, checkSched5 k0 k1 k2 k3 k4 w (fun _ _ => 0) = true := by
  if hlt0 : k0 < 1 then
    exact ⟨wTree0_0.get (idx5 k0 k1 k2 k3 k4), chk0Range_spec 0 1 wTree0_0 chk0_chunk0 k0 (by omega) hlt0 k1 k2 k3 k4 h01 h12 h23 h34 h4 hval hcode⟩
  else
  if hlt1 : k0 < 2 then
    exact ⟨wTree0_1.get (idx5 k0 k1 k2 k3 k4), chk0Range_spec 1 2 wTree0_1 chk0_chunk1 k0 (by omega) hlt1 k1 k2 k3 k4 h01 h12 h23 h34 h4 hval hcode⟩
  else
  if hlt2 : k0 < 4 then
    exact ⟨wTree0_2.get (idx5 k0 k1 k2 k3 k4), chk0Range_spec 2 4 wTree0_2 chk0_chunk2 k0 (by omega) hlt2 k1 k2 k3 k4 h01 h12 h23 h34 h4 hval hcode⟩
  else
  if hlt3 : k0 < 6 then
    exact ⟨wTree0_3.get (idx5 k0 k1 k2 k3 k4), chk0Range_spec 4 6 wTree0_3 chk0_chunk3 k0 (by omega) hlt3 k1 k2 k3 k4 h01 h12 h23 h34 h4 hval hcode⟩
  else
  if hlt4 : k0 < 8 then
    exact ⟨wTree0_4.get (idx5 k0 k1 k2 k3 k4), chk0Range_spec 6 8 wTree0_4 chk0_chunk4 k0 (by omega) hlt4 k1 k2 k3 k4 h01 h12 h23 h34 h4 hval hcode⟩
  else
  if hlt5 : k0 < 21 then
    exact ⟨wTree0_5.get (idx5 k0 k1 k2 k3 k4), chk0Range_spec 8 21 wTree0_5 chk0_chunk5 k0 (by omega) hlt5 k1 k2 k3 k4 h01 h12 h23 h34 h4 hval hcode⟩
  else
  exact ⟨wTree0_6.get (idx5 k0 k1 k2 k3 k4), chk0Range_spec 21 30 wTree0_6 chk0_chunk6 k0 (by omega) (by omega) k1 k2 k3 k4 h01 h12 h23 h34 h4 hval hcode⟩

private lemma chkNon0_spec (k0 k1 k2 k3 k4 : ℕ)
    (h01 : k0 ≤ k1) (h12 : k1 ≤ k2) (h23 : k2 ≤ k3) (h34 : k3 ≤ k4) (h4 : k4 < 30)
    (hval : isValid5 k0 k1 k2 k3 k4 = true)
    (hcode : non0Code (idx5 k0 k1 k2 k3 k4) ≠ 0) :
    chkOneNon0 k0 k1 k2 k3 k4 = true := by
  have h0 := allRange_spec 0 30 _ chkNon0_all k0 (Nat.zero_le _) (by omega)
  have h1 := allRange_spec k0 30 _ h0 k1 h01 (by omega)
  have h2 := allRange_spec k1 30 _ h1 k2 h12 (by omega)
  have h3 := allRange_spec k2 30 _ h2 k3 h23 (by omega)
  have h4' := allRange_spec k3 30 _ h3 k4 h34 h4
  have hbeq : Nat.beq (non0Code (idx5 k0 k1 k2 k3 k4)) 0 = false := by
    cases hb : Nat.beq (non0Code (idx5 k0 k1 k2 k3 k4)) 0
    · rfl
    · exact absurd (Nat.beq_eq.mp hb) hcode
  simp only [hval, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hbeq] at h4'
  exact h4'

-- ============================================================================
-- Bridge lemmas from checkSched5 to close_of_k7_exact_sched
-- ============================================================================

private lemma nat_ble_eq_true (a b : ℕ) : Nat.ble a b = true ↔ a ≤ b := by simp [Nat.ble_eq]
private lemma nat_blt_eq_true (a b : ℕ) : Nat.blt a b = true ↔ a < b := by simp [Nat.blt_eq]
private lemma nat_beq_eq_true (a b : ℕ) : Nat.beq a b = true ↔ a = b := by simp [Nat.beq_eq]

private lemma pop7_eq_card (a : ℕ) (_ha : a < 128) :
    pop7 a = (univ.filter fun t : Fin 7 => bitAt a t.1 = true).card := by
  have h : (univ.filter fun t : Fin 7 => bitAt a t.1 = true).card =
      ∑ t : Fin 7, if bitAt a t.1 = true then 1 else 0 := by
    rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
  rw [h, Fin.sum_univ_seven]; rfl

private lemma fut7_eq_card (a : ℕ) (_ha : a < 128) (t : Fin 7) :
    fut7 a t.1 = (univ.filter fun t' : Fin 7 => t.1 < t'.1 ∧ bitAt a t'.1 = true).card := by
  have h : (univ.filter fun t' : Fin 7 => t.1 < t'.1 ∧ bitAt a t'.1 = true).card =
      ∑ t' : Fin 7, if Nat.blt t.1 t'.1 && bitAt a t'.1 then 1 else 0 := by
    rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
    congr 1; ext t'; simp only [mem_filter, mem_univ, true_and, Bool.and_eq_true, nat_blt_eq_true]
  rw [h, Fin.sum_univ_seven]
  have h0 : (Nat.blt t.1 0 && bitAt a 0) = false := by
    have : Nat.blt t.1 0 = false := by cases t.1 <;> rfl
    rw [this]; rfl
  simp only [Fin.val_zero, h0, Bool.false_eq_true, ↓reduceIte, zero_add]; rfl

private lemma perm20_lt7 (pid : ℕ) (hpid : pid < 20) (t : Fin 7) : perm20 pid t.1 < 7 := by
  have h : ∀ (p : Fin 20) (r : Fin 7), perm20 p.1 r.1 < 7 := by decide +kernel
  exact h ⟨pid, hpid⟩ t

private lemma perm20_inj (pid : ℕ) (hpid : pid < 20) :
    ∀ t1 t2 : Fin 7, perm20 pid t1.1 = perm20 pid t2.1 → t1 = t2 := by
  have h : ∀ (p : Fin 20) (t1 t2 : Fin 7), perm20 p.1 t1.1 = perm20 p.1 t2.1 → t1 = t2 := by decide +kernel
  exact h ⟨pid, hpid⟩

private lemma perm20_lt5_iff (pid : ℕ) (hpid : pid < 20) (t : Fin 7) :
    perm20 pid t.1 < 5 ↔ t.1 < 5 := by
  have h : ∀ (p : Fin 20) (r : Fin 7), perm20 p.1 r.1 < 5 ↔ r.1 < 5 := by decide +kernel
  exact h ⟨pid, hpid⟩ t

private lemma stairOk5Fast_imp (b0 b1 b2 b3 b4 : Bool) (s0 s1 s2 s3 s4 : ℕ)
    (h : stairOk5Fast b0 b1 b2 b3 b4 s0 s1 s2 s3 s4 = true) :
    ∀ k : ℕ, ((if b0 && Nat.ble s0 k then 1 else 0) + (if b1 && Nat.ble s1 k then 1 else 0) +
              (if b2 && Nat.ble s2 k then 1 else 0) + (if b3 && Nat.ble s3 k then 1 else 0) +
              (if b4 && Nat.ble s4 k then 1 else 0)) ≤ k := by
  have hd_pos : ∀ (b : Bool) (s : ℕ), 1 ≤ s →
      (if b then dSc5 s else 0) =
      (if b && Nat.ble s 1 then 1 else 0) + 8 * (if b && Nat.ble s 2 then 1 else 0) +
      64 * (if b && Nat.ble s 3 then 1 else 0) + 512 * (if b && Nat.ble s 4 then 1 else 0) := by
    intro b s hs; cases b
    · rfl
    · match s with
      | 0 => omega
      | 1 => rfl | 2 => rfl | 3 => rfl | 4 => rfl
      | n + 5 =>
        have b1 : Nat.ble (n + 5) 1 = false := rfl
        have b2 : Nat.ble (n + 5) 2 = false := rfl
        have b3 : Nat.ble (n + 5) 3 = false := rfl
        have b4 : Nat.ble (n + 5) 4 = false := rfl
        simp [dSc5, b1, b2, b3, b4]
  unfold stairOk5Fast at h; dsimp only at h
  simp only [Bool.and_eq_true, nat_blt_eq_true, nat_ble_eq_true] at h
  rcases h with ⟨⟨⟨⟨hlt, h1⟩, h2⟩, h3⟩, h4⟩
  have hnz : ∀ (b : Bool) (s : ℕ), (if b then dSc5 s else 0) < 4096 → b = true → 1 ≤ s := by
    intro b s hlt' hb; subst hb; by_contra h0; have : s = 0 := by omega
    subst this; simp [dSc5] at hlt'
  have hpos0 : b0 = true → 1 ≤ s0 := hnz b0 s0 (by omega)
  have hpos1 : b1 = true → 1 ≤ s1 := hnz b1 s1 (by omega)
  have hpos2 : b2 = true → 1 ≤ s2 := hnz b2 s2 (by omega)
  have hpos3 : b3 = true → 1 ≤ s3 := hnz b3 s3 (by omega)
  have hpos4 : b4 = true → 1 ≤ s4 := hnz b4 s4 (by omega)
  have heq_t : ∀ (b : Bool) (s : ℕ), (b = true → 1 ≤ s) →
      (if b then dSc5 s else 0) =
      (if b && Nat.ble s 1 then 1 else 0) + 8 * (if b && Nat.ble s 2 then 1 else 0) +
      64 * (if b && Nat.ble s 3 then 1 else 0) + 512 * (if b && Nat.ble s 4 then 1 else 0) := by
    intro b s hp; cases b
    · rfl
    · exact hd_pos true s (hp rfl)
  rw [heq_t b0 s0 hpos0, heq_t b1 s1 hpos1, heq_t b2 s2 hpos2, heq_t b3 s3 hpos3, heq_t b4 s4 hpos4] at h1 h2 h3 h4
  let c1 := (if b0 && Nat.ble s0 1 then 1 else 0) + (if b1 && Nat.ble s1 1 then 1 else 0) +
            (if b2 && Nat.ble s2 1 then 1 else 0) + (if b3 && Nat.ble s3 1 then 1 else 0) +
            (if b4 && Nat.ble s4 1 then 1 else 0)
  let c2 := (if b0 && Nat.ble s0 2 then 1 else 0) + (if b1 && Nat.ble s1 2 then 1 else 0) +
            (if b2 && Nat.ble s2 2 then 1 else 0) + (if b3 && Nat.ble s3 2 then 1 else 0) +
            (if b4 && Nat.ble s4 2 then 1 else 0)
  let c3 := (if b0 && Nat.ble s0 3 then 1 else 0) + (if b1 && Nat.ble s1 3 then 1 else 0) +
            (if b2 && Nat.ble s2 3 then 1 else 0) + (if b3 && Nat.ble s3 3 then 1 else 0) +
            (if b4 && Nat.ble s4 3 then 1 else 0)
  let c4 := (if b0 && Nat.ble s0 4 then 1 else 0) + (if b1 && Nat.ble s1 4 then 1 else 0) +
            (if b2 && Nat.ble s2 4 then 1 else 0) + (if b3 && Nat.ble s3 4 then 1 else 0) +
            (if b4 && Nat.ble s4 4 then 1 else 0)
  have hite : ∀ (c : Bool), (if c = true then (1 : ℕ) else 0) ≤ 1 := fun c => by cases c <;> decide
  have hadd5 : ∀ a0 a1 a2 a3 a4 : ℕ, a0 ≤ 1 → a1 ≤ 1 → a2 ≤ 1 → a3 ≤ 1 → a4 ≤ 1 → a0 + a1 + a2 + a3 + a4 ≤ 5 := by omega
  have hc1_le5 : c1 ≤ 5 := hadd5 _ _ _ _ _ (hite _) (hite _) (hite _) (hite _) (hite _)
  have hc2_le5 : c2 ≤ 5 := hadd5 _ _ _ _ _ (hite _) (hite _) (hite _) (hite _) (hite _)
  have hc3_le5 : c3 ≤ 5 := hadd5 _ _ _ _ _ (hite _) (hite _) (hite _) (hite _) (hite _)
  have hc4_le5 : c4 ≤ 5 := hadd5 _ _ _ _ _ (hite _) (hite _) (hite _) (hite _) (hite _)
  have hsum_eq :
      ((if b0 && Nat.ble s0 1 then 1 else 0) + 8 * (if b0 && Nat.ble s0 2 then 1 else 0) +
        64 * (if b0 && Nat.ble s0 3 then 1 else 0) + 512 * (if b0 && Nat.ble s0 4 then 1 else 0)) +
      ((if b1 && Nat.ble s1 1 then 1 else 0) + 8 * (if b1 && Nat.ble s1 2 then 1 else 0) +
        64 * (if b1 && Nat.ble s1 3 then 1 else 0) + 512 * (if b1 && Nat.ble s1 4 then 1 else 0)) +
      ((if b2 && Nat.ble s2 1 then 1 else 0) + 8 * (if b2 && Nat.ble s2 2 then 1 else 0) +
        64 * (if b2 && Nat.ble s2 3 then 1 else 0) + 512 * (if b2 && Nat.ble s2 4 then 1 else 0)) +
      ((if b3 && Nat.ble s3 1 then 1 else 0) + 8 * (if b3 && Nat.ble s3 2 then 1 else 0) +
        64 * (if b3 && Nat.ble s3 3 then 1 else 0) + 512 * (if b3 && Nat.ble s3 4 then 1 else 0)) +
      ((if b4 && Nat.ble s4 1 then 1 else 0) + 8 * (if b4 && Nat.ble s4 2 then 1 else 0) +
        64 * (if b4 && Nat.ble s4 3 then 1 else 0) + 512 * (if b4 && Nat.ble s4 4 then 1 else 0)) =
      c1 + 8 * c2 + 64 * c3 + 512 * c4 := by dsimp only [c1, c2, c3, c4]; ring
  rw [hsum_eq] at h1 h2 h3 h4
  have hdec4 : ∀ x1 x2 x3 x4 : ℕ, x1 ≤ 5 → x2 ≤ 5 → x3 ≤ 5 → x4 ≤ 5 →
      (x1 + 8 * x2 + 64 * x3 + 512 * x4) % 8 ≤ 1 →
      ((x1 + 8 * x2 + 64 * x3 + 512 * x4) / 8) % 8 ≤ 2 →
      ((x1 + 8 * x2 + 64 * x3 + 512 * x4) / 64) % 8 ≤ 3 →
      (x1 + 8 * x2 + 64 * x3 + 512 * x4) / 512 ≤ 4 →
      x1 ≤ 1 ∧ x2 ≤ 2 ∧ x3 ≤ 3 ∧ x4 ≤ 4 := by omega
  obtain ⟨hc1, hc2, hc3, hc4⟩ := hdec4 c1 c2 c3 c4 hc1_le5 hc2_le5 hc3_le5 hc4_le5 h1 h2 h3 h4
  have h0_eq : ∀ (b : Bool) (s : ℕ), (b = true → 1 ≤ s) → (if (b && Nat.ble s 0) = true then 1 else 0) = 0 := by
    intro b s hp; cases b
    · rfl
    · have h1 := hp rfl
      have hf : Nat.ble s 0 = false := by cases s; omega; rfl
      simp [hf]
  intro k
  match k with
  | 0 => rw [h0_eq _ _ hpos0, h0_eq _ _ hpos1, h0_eq _ _ hpos2, h0_eq _ _ hpos3, h0_eq _ _ hpos4]
  | 1 => exact hc1
  | 2 => exact hc2
  | 3 => exact hc3
  | 4 => exact hc4
  | k + 5 =>
    have := hadd5 _ _ _ _ _ (hite (b0 && Nat.ble s0 (k + 5))) (hite (b1 && Nat.ble s1 (k + 5)))
      (hite (b2 && Nat.ble s2 (k + 5))) (hite (b3 && Nat.ble s3 (k + 5))) (hite (b4 && Nat.ble s4 (k + 5)))
    omega

private lemma avail_lb_hit (L : Finset (Finset (Fin 13)))
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hb3 : ∀ b ∈ L, b.card ≤ 3)
    (Sc : Finset (Fin 13)) (v : Fin 13) (hv_not : v ∉ Sc) :
    12 + (univ.filter fun u => u ∈ Sc ∧ ∃ B ∈ L.filter (fun b => 3 ≤ b.card), v ∈ B ∧ u ∈ B).card ≤
      (L.filter fun e => e.card = 2 ∧ v ∈ e ∧ Disjoint e Sc).card +
        Sc.card + 2 * ((L.filter (fun b => 3 ≤ b.card)).filter fun b => v ∈ b).card := by
  let L3 := L.filter fun b => 3 ≤ b.card
  let T3 := L3.filter fun b => v ∈ b
  let N3 := (T3.biUnion id).erase v
  let G2 := L.filter fun e => e.card = 2 ∧ v ∈ e ∧ Disjoint e Sc
  have hc3 : ∀ b ∈ L3, b.card = 3 := fun b hb => by
    have := hb3 b (mem_filter.mp hb).1; have := (mem_filter.mp hb).2; omega
  have hN3_card : N3.card = 2 * T3.card := by
    have heq : N3 = T3.biUnion fun b => b.erase v := by
      ext x; simp only [N3, T3, mem_erase, mem_biUnion, id_eq, mem_filter]
      constructor
      · rintro ⟨hxv, b, hb, hxb⟩; exact ⟨b, hb, hxv, hxb⟩
      · rintro ⟨b, hb, hxv, hxb⟩; exact ⟨hxv, b, hb, hxb⟩
    rw [heq, card_biUnion]
    · rw [sum_congr rfl (fun b hb => by
        rw [card_erase_of_mem (mem_filter.mp hb).2, hc3 b (mem_filter.mp hb).1]),
        sum_const, smul_eq_mul, mul_comm]
    · intro a ha b hb hab
      rw [Function.onFun, disjoint_left]
      intro x hxa hxb
      have hxv := (mem_erase.mp hxa).1
      have h2 : ({v, x} : Finset (Fin 13)) ⊆ a ∩ b := by
        intro y hy; simp only [mem_insert, mem_singleton] at hy
        rcases hy with rfl | rfl
        · exact mem_inter.mpr ⟨(mem_filter.mp ha).2, (mem_filter.mp hb).2⟩
        · exact mem_inter.mpr ⟨(mem_erase.mp hxa).2, (mem_erase.mp hxb).2⟩
      have hc2 := card_le_card h2; rw [card_pair hxv.symm] at hc2
      have := hlin a (mem_filter.mp (mem_filter.mp ha).1).1 b (mem_filter.mp (mem_filter.mp hb).1).1 hab
      omega
  have hU_sub : (univ.erase v) \ (N3 ∪ Sc) ⊆ G2.biUnion (fun e => e.erase v) := by
    intro w hw
    have hwv : w ≠ v := (mem_erase.mp (mem_sdiff.mp hw).1).1
    have hw_notN : w ∉ N3 := fun h => (mem_sdiff.mp hw).2 (mem_union_left _ h)
    have hw_notS : w ∉ Sc := fun h => (mem_sdiff.mp hw).2 (mem_union_right _ h)
    obtain ⟨e, heL, hve, hwe⟩ := hcov v w hwv.symm
    have he2 : e.card = 2 := by
      have hle := hb3 e heL
      by_contra hne2
      have hge3 : 3 ≤ e.card := by
        have h2 : ({v, w} : Finset (Fin 13)) ⊆ e := by
          intro y hy; simp only [mem_insert, mem_singleton] at hy
          rcases hy with rfl | rfl; exact hve; exact hwe
        have := card_le_card h2; rw [card_pair hwv.symm] at this; omega
      exact hw_notN (mem_erase.mpr ⟨hwv, mem_biUnion.mpr ⟨e, mem_filter.mpr ⟨mem_filter.mpr ⟨heL, hge3⟩, hve⟩, hwe⟩⟩)
    have he_pair : e = {v, w} := by
      have hsub : ({v, w} : Finset (Fin 13)) ⊆ e := by
        intro y hy; simp only [mem_insert, mem_singleton] at hy
        rcases hy with rfl | rfl; exact hve; exact hwe
      exact (eq_of_subset_of_card_le hsub (by rw [card_pair hwv.symm, he2])).symm
    have hdisj_e : Disjoint e Sc := by
      rw [he_pair, disjoint_left]; intro y hy
      simp only [mem_insert, mem_singleton] at hy
      rcases hy with rfl | rfl; exact hv_not; exact hw_notS
    exact mem_biUnion.mpr ⟨e, mem_filter.mpr ⟨heL, he2, hve, hdisj_e⟩, mem_erase.mpr ⟨hwv, hwe⟩⟩
  have hG2_le : (G2.biUnion (fun e => e.erase v)).card ≤ G2.card := by
    calc (G2.biUnion fun e => e.erase v).card
        ≤ ∑ e ∈ G2, (e.erase v).card := card_biUnion_le
      _ = ∑ _e ∈ G2, 1 := sum_congr rfl fun e he => by
          have h := (mem_filter.mp he).2; rw [card_erase_of_mem h.2.1, h.1]
      _ = G2.card := by rw [sum_const, smul_eq_mul, mul_one]
  have hsub_u : N3 ∪ Sc ⊆ univ.erase v := by
    intro x hx; refine mem_erase.mpr ⟨?_, mem_univ _⟩
    rcases mem_union.mp hx with h1 | h2
    · exact (mem_erase.mp h1).1
    · exact fun heq => hv_not (heq ▸ h2)
  have hdiff : ((univ.erase v) \ (N3 ∪ Sc)).card = 12 - (N3 ∪ Sc).card := by
    rw [card_sdiff_of_subset hsub_u, card_erase_of_mem (mem_univ v), card_univ, Fintype.card_fin]
  have hle12 : (N3 ∪ Sc).card ≤ 12 := by
    calc (N3 ∪ Sc).card ≤ (univ.erase v).card := card_le_card hsub_u
      _ = 12 := by rw [card_erase_of_mem (mem_univ v), card_univ, Fintype.card_fin]
  have hunion : (N3 ∪ Sc).card + (N3 ∩ Sc).card = N3.card + Sc.card := card_union_add_card_inter N3 Sc
  have hle2 : 12 - (N3 ∪ Sc).card ≤ G2.card := by rw [← hdiff]; exact (card_le_card hU_sub).trans hG2_le
  have hhit_eq : (univ.filter fun u => u ∈ Sc ∧ ∃ B ∈ L.filter (fun b => 3 ≤ b.card), v ∈ B ∧ u ∈ B) = N3 ∩ Sc := by
    ext u
    simp only [N3, T3, L3, mem_filter, mem_univ, true_and, mem_inter, mem_erase, mem_biUnion, id_eq]
    constructor
    · rintro ⟨huS, B, ⟨hBL, hB3⟩, hvB, huB⟩
      exact ⟨⟨fun h => hv_not (h ▸ huS), B, ⟨⟨hBL, hB3⟩, hvB⟩, huB⟩, huS⟩
    · rintro ⟨⟨_, B, ⟨⟨hBL, hB3⟩, hvB⟩, huB⟩, huS⟩
      exact ⟨huS, B, ⟨hBL, hB3⟩, hvB, huB⟩
  rw [hhit_eq]
  change 12 + (N3 ∩ Sc).card ≤ G2.card + Sc.card + 2 * T3.card
  omega

set_option maxHeartbeats 1600000 in
private lemma close_of_checkSched5
    (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hb3 : ∀ b ∈ L, b.card ≤ 3)
    (hMcore : ∃ M ⊆ L, (∀ a ∈ L.filter (fun b => 3 ≤ b.card), a ∈ M) ∧
      (∀ a ∈ M, 13 ≤ ((M.erase a).filter fun b => (a ∩ b).Nonempty).card) ∧
      ¬ ∃ (k : ℕ) (c3 : ↑(L.filter (fun b => 3 ≤ b.card)) → Fin k) (N : Fin k → Finset (Finset (Fin 13))),
        (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
        (∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
        (∀ A e, e ∈ N (c3 A) → Disjoint A.1 e) ∧
        (∀ v, k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ univ.biUnion N).card ≤ 13) ∧
        ∀ B, B ⊆ univ.filter (fun v =>
            k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ univ.biUnion N).card = 13) →
          B.Nonempty →
          ∃ x ∈ B, (((M.filter fun e => e.card = 2) \ univ.biUnion N).filter
            fun e => x ∈ e ∧ e ⊆ B).card ≤ 1)
    (c3 : ↑(L.filter (fun b => 3 ≤ b.card)) → Fin 7)
    (S : Fin 7 → Finset (Fin 13))
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (hS : ∀ c v, v ∈ S c ↔ ∃ A : ↑(L.filter (fun b => 3 ≤ b.card)), c3 A = c ∧ v ∈ A.1)
    (hScard : ∀ c : Fin 7, (S c).card = if c.1 < 5 then 6 else 3)
    (σ : Fin 7 → Fin 7) (hσ_inj : Function.Injective σ) (hσ_lt5 : ∀ c : Fin 7, (σ c).1 < 5 ↔ c.1 < 5)
    (slotV : Fin 5 → Fin 13) (ks : Fin 5 → ℕ)
    (hslot_mem : ∀ v : Fin 13, ((L.filter (fun b => 3 ≤ b.card)).filter (fun b => v ∈ b)).card ≤ 2 ↔
      ∃ i : Fin 5, stateDeg (ks i) ≤ 2 ∧ slotV i = v)
    (hslot_inj : ∀ i j : Fin 5, stateDeg (ks i) ≤ 2 → stateDeg (ks j) ≤ 2 → slotV i = slotV j → i = j)
    (hd_eq : ∀ i : Fin 5, stateDeg (ks i) ≤ 2 →
      ((L.filter (fun b => 3 ≤ b.card)).filter (fun b => slotV i ∈ b)).card = stateDeg (ks i))
    (hu_bit : ∀ i : Fin 5, stateDeg (ks i) ≤ 2 → ∀ c : Fin 7,
      bitAt (stateU (ks i)) c.1 = decide (slotV i ∈ S (σ c)))
    (bon : ℕ → ℕ → ℕ)
    (hbon : ∀ i : Fin 5, stateDeg (ks i) ≤ 2 → ∀ c : Fin 7, slotV i ∉ S (σ c) →
      bon i.1 c.1 ≤ (univ.filter fun u => u ∈ S (σ c) ∧ ∃ B ∈ L.filter (fun b => 3 ≤ b.card), slotV i ∈ B ∧ u ∈ B).card)
    (w : ℕ)
    (hchk : checkSched5 (ks 0) (ks 1) (ks 2) (ks 3) (ks 4) w bon = true) :
    False := by
  let L3 := L.filter fun b => 3 ≤ b.card
  let d3 := fun v : Fin 13 => (L3.filter fun b => v ∈ b).card
  let a : Fin 5 → ℕ := fun i => (w / 128 ^ i.1) % 128
  let r5 := w / 128 ^ 5
  let vs_n := r5 % 5
  let pid := r5 / 5
  have hr5_eq : w / 128 / 128 / 128 / 128 / 128 = r5 := by
    dsimp only [r5]; simp only [Nat.div_div_eq_div_mul]; rfl
  have ha_eq0 : a 0 = w % 128 := by simp [a]
  have ha_eq1 : a 1 = (w / 128) % 128 := by simp [a]
  have ha_eq2 : a 2 = (w / 128 / 128) % 128 := by dsimp only [a]; simp only [Nat.div_div_eq_div_mul]; rfl
  have ha_eq3 : a 3 = (w / 128 / 128 / 128) % 128 := by dsimp only [a]; simp only [Nat.div_div_eq_div_mul]; rfl
  have ha_eq4 : a 4 = (w / 128 / 128 / 128 / 128) % 128 := by dsimp only [a]; simp only [Nat.div_div_eq_div_mul]; rfl
  have ha_lt : ∀ i : Fin 5, a i < 128 := fun i => Nat.mod_lt _ (by decide)
  unfold checkSched5 at hchk
  simp only [Bool.and_eq_true, nat_blt_eq_true, nat_ble_eq_true] at hchk
  have hpid : pid < 20 := by
    dsimp only [pid]; rw [← hr5_eq]; exact hchk.1.1.1.1.1.1.1.1.1.1.1.1.1
  have hvs_lt : vs_n < 5 := Nat.mod_lt _ (by decide)
  let vs_i : Fin 5 := ⟨vs_n, hvs_lt⟩
  let vs : Fin 13 := slotV vs_i
  have hdVs_le : stateDeg (ks vs_i) ≤ 2 := by
    have hd := hchk.1.1.1.1.1.1.1.1.1.1.1.1.2
    have hvn : w / 128 / 128 / 128 / 128 / 128 % 5 = vs_i.1 := by dsimp only [vs_i, vs_n]; rw [hr5_eq]
    rw [hvn] at hd
    have hm : ∀ j : Fin 5, (match j.1 with | 0 => stateDeg (ks 0) | 1 => stateDeg (ks 1) | 2 => stateDeg (ks 2) | 3 => stateDeg (ks 3) | _ => stateDeg (ks 4)) ≤ 2 → stateDeg (ks j) ≤ 2 :=
      fun j hj => by fin_cases j <;> exact hj
    exact hm vs_i hd
  have hslot_ok : ∀ i : Fin 5,
      checkSlot (stateDeg (ks i)) (stateU (ks i)) (a i) pid (if i = vs_i then 1 else 0) = true := by
    have hvn : w / 128 / 128 / 128 / 128 / 128 % 5 = vs_i.1 := by dsimp only [vs_i, vs_n]; rw [hr5_eq]
    have hpn : w / 128 / 128 / 128 / 128 / 128 / 5 = pid := by dsimp only [pid]; rw [hr5_eq]
    have hbeqi : ∀ j : Fin 5, (if Nat.beq vs_i.1 j.1 then 1 else 0) = (if j = vs_i then 1 else 0) := by
      intro j; by_cases he : j = vs_i
      · rw [if_pos he, he, if_pos ((nat_beq_eq_true _ _).mpr rfl)]
      · rw [if_neg he, if_neg (fun hb => he (Fin.ext ((nat_beq_eq_true _ _).mp hb).symm))]
    intro i; fin_cases i
    · have h0 := hchk.1.1.1.1.1.1.1.1.1.1.1.2; rw [← ha_eq0, hpn, hvn] at h0; exact (hbeqi 0) ▸ h0
    · have h1 := hchk.1.1.1.1.1.1.1.1.1.1.2; rw [← ha_eq1, hpn, hvn] at h1; exact (hbeqi 1) ▸ h1
    · have h2 := hchk.1.1.1.1.1.1.1.1.1.2; rw [← ha_eq2, hpn, hvn] at h2; exact (hbeqi 2) ▸ h2
    · have h3 := hchk.1.1.1.1.1.1.1.1.2; rw [← ha_eq3, hpn, hvn] at h3; exact (hbeqi 3) ▸ h3
    · have h4 := hchk.1.1.1.1.1.1.1.2; rw [← ha_eq4, hpn, hvn] at h4; exact (hbeqi 4) ▸ h4
  have hround_ok : ∀ t : Fin 7,
      checkRound5 (a 0) (a 1) (a 2) (a 3) (a 4) vs_i.1 pid t.1 bon = true := by
    have hvn : w / 128 / 128 / 128 / 128 / 128 % 5 = vs_i.1 := by dsimp only [vs_i, vs_n]; rw [hr5_eq]
    have hpn : w / 128 / 128 / 128 / 128 / 128 / 5 = pid := by dsimp only [pid]; rw [hr5_eq]
    intro t; fin_cases t
    · rw [ha_eq0, ha_eq1, ha_eq2, ha_eq3, ha_eq4, ← hvn, ← hpn]; exact hchk.1.1.1.1.1.1.2
    · rw [ha_eq0, ha_eq1, ha_eq2, ha_eq3, ha_eq4, ← hvn, ← hpn]; exact hchk.1.1.1.1.1.2
    · rw [ha_eq0, ha_eq1, ha_eq2, ha_eq3, ha_eq4, ← hvn, ← hpn]; exact hchk.1.1.1.1.2
    · rw [ha_eq0, ha_eq1, ha_eq2, ha_eq3, ha_eq4, ← hvn, ← hpn]; exact hchk.1.1.1.2
    · rw [ha_eq0, ha_eq1, ha_eq2, ha_eq3, ha_eq4, ← hvn, ← hpn]; exact hchk.1.1.2
    · rw [ha_eq0, ha_eq1, ha_eq2, ha_eq3, ha_eq4, ← hvn, ← hpn]; exact hchk.1.2
    · rw [ha_eq0, ha_eq1, ha_eq2, ha_eq3, ha_eq4, ← hvn, ← hpn]; exact hchk.2
  let cols : Fin 7 → Fin 7 := fun t => σ ⟨perm20 pid t.1, perm20_lt7 pid hpid t⟩
  have hcols_inj : Function.Injective cols := fun t1 t2 h =>
    perm20_inj pid hpid t1 t2 (congrArg Fin.val (hσ_inj h))
  let A : Fin 7 → Finset (Fin 13) := fun t =>
    univ.filter fun v => ∃ i : Fin 5, stateDeg (ks i) ≤ 2 ∧ slotV i = v ∧ bitAt (a i) t.1 = true
  have hmemA : ∀ t : Fin 7, ∀ i : Fin 5, stateDeg (ks i) ≤ 2 →
      (slotV i ∈ A t ↔ bitAt (a i) t.1 = true) := by
    intro t i hi
    simp only [A, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨j, hj, heq, hb⟩
      have hij : j = i := hslot_inj j i hj hi heq
      exact hij ▸ hb
    · intro hb; exact ⟨i, hi, rfl, hb⟩
  have ha_pop : ∀ i : Fin 5, stateDeg (ks i) ≤ 2 →
      pop7 (a i) = 7 - 2 * stateDeg (ks i) - (if i = vs_i then 1 else 0) := by
    intro i hi
    have hsi := hslot_ok i
    unfold checkSlot at hsi
    rw [if_pos ((nat_ble_eq_true _ _).mpr hi)] at hsi
    simp only [Bool.and_eq_true, nat_beq_eq_true] at hsi
    exact hsi.1.1.1.1.1.1.1
  have ha_disj : ∀ i : Fin 5, stateDeg (ks i) ≤ 2 → ∀ t : Fin 7,
      bitAt (a i) t.1 = true → bitAt (stateU (ks i)) (perm20 pid t.1) = false := by
    intro i hi t hbit
    have hsi := hslot_ok i
    unfold checkSlot at hsi
    rw [if_pos ((nat_ble_eq_true _ _).mpr hi)] at hsi
    simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff] at hsi
    fin_cases t
    · rcases hsi.1.1.1.1.1.1.2 with h | h; exact absurd hbit (by rw [h]; decide); exact h
    · rcases hsi.1.1.1.1.1.2 with h | h; exact absurd hbit (by rw [h]; decide); exact h
    · rcases hsi.1.1.1.1.2 with h | h; exact absurd hbit (by rw [h]; decide); exact h
    · rcases hsi.1.1.1.2 with h | h; exact absurd hbit (by rw [h]; decide); exact h
    · rcases hsi.1.1.2 with h | h; exact absurd hbit (by rw [h]; decide); exact h
    · rcases hsi.1.2 with h | h; exact absurd hbit (by rw [h]; decide); exact h
    · rcases hsi.2 with h | h; exact absurd hbit (by rw [h]; decide); exact h
  have hneed_eq : ∀ v : Fin 13, (univ.filter fun t : Fin 7 => v ∈ A t).card =
      if d3 v ≤ 2 then 7 - 2 * d3 v - (if v = vs then 1 else 0) else 0 := by
    intro v
    by_cases hv : d3 v ≤ 2
    · rw [if_pos hv]
      obtain ⟨i, hi, rfl⟩ := (hslot_mem v).mp hv
      have hfilt : (univ.filter fun t : Fin 7 => slotV i ∈ A t) =
          univ.filter fun t : Fin 7 => bitAt (a i) t.1 = true := by
        ext t; simp only [mem_filter, mem_univ, true_and]; exact hmemA t i hi
      have hdi : d3 (slotV i) = stateDeg (ks i) := hd_eq i hi
      rw [hfilt, ← pop7_eq_card (a i) (ha_lt i), ha_pop i hi, hdi]
      have hvs_iff : slotV i = vs ↔ i = vs_i :=
        ⟨fun h => hslot_inj i vs_i hi hdVs_le h, fun h => congrArg slotV h⟩
      by_cases he : i = vs_i
      · rw [if_pos he, if_pos (hvs_iff.mpr he)]
      · rw [if_neg he, if_neg (mt hvs_iff.mp he)]
    · rw [if_neg hv]
      rw [card_eq_zero, filter_eq_empty_iff]
      intro t _ hmem
      simp only [A, mem_filter, mem_univ, true_and] at hmem
      obtain ⟨i, hi, rfl, _⟩ := hmem
      exact hv ((hslot_mem (slotV i)).mpr ⟨i, hi, rfl⟩)
  let score : Fin 7 → Fin 13 → ℕ := fun t v =>
    if h : ∃ i : Fin 5, stateDeg (ks i) ≤ 2 ∧ slotV i = v then
      let i := h.choose
      (if 5 ≤ t.1 then 3 else 0) + (if i = vs_i then 1 else 0) + fut7 (a i) t.1 + bon i.1 (perm20 pid t.1)
    else 0
  refine close_of_k7_exact_sched L hsize hlin hcov hb3 hMcore c3 hc3 S
    (fun B v hv => (hS (c3 B) v).mpr ⟨B, rfl, hv⟩) cols hcols_inj vs A hneed_eq score ?_ ?_
  · intro t v hvt
    simp only [A, mem_filter, mem_univ, true_and] at hvt
    obtain ⟨i, hi, rfl, hbit⟩ := hvt
    have hd3v : d3 (slotV i) ≤ 2 := (hslot_mem (slotV i)).mpr ⟨i, hi, rfl⟩
    have hhex : ∃ j : Fin 5, stateDeg (ks j) ≤ 2 ∧ slotV j = slotV i := ⟨i, hi, rfl⟩
    have hch : hhex.choose = i := hslot_inj hhex.choose i hhex.choose_spec.1 hi hhex.choose_spec.2
    have hsc_eq : score t (slotV i) =
        (if 5 ≤ t.1 then 3 else 0) + (if i = vs_i then 1 else 0) + fut7 (a i) t.1 + bon i.1 (perm20 pid t.1) := by
      simp only [score, hhex, ↓reduceDIte, hch]
    have hvt' : slotV i ∈ A t := (hmemA t i hi).mpr hbit
    have hpf := pf_eq_need_sub_one_sub_fut A
      (fun x => if d3 x ≤ 2 then 7 - 2 * d3 x - (if x = vs then 1 else 0) else 0) (slotV i) (hneed_eq (slotV i)) t hvt'
    rw [if_pos hd3v] at hpf
    have hfut_lt : (univ.filter fun t' : Fin 7 => t.1 < t'.1 ∧ slotV i ∈ A t').card <
        7 - 2 * d3 (slotV i) - (if slotV i = vs then 1 else 0) := by
      have hEq := hneed_eq (slotV i); rw [if_pos hd3v] at hEq; rw [← hEq]
      refine card_lt_card (ssubset_iff_of_subset ?_ |>.mpr ⟨t, mem_filter.mpr ⟨mem_univ _, hvt'⟩, ?_⟩)
      · intro t' ht'; exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp ht').2.2⟩
      · intro ht'; have := (mem_filter.mp ht').2.1; omega
    have hfut_eq : (univ.filter fun t' : Fin 7 => t.1 < t'.1 ∧ slotV i ∈ A t').card = fut7 (a i) t.1 := by
      rw [fut7_eq_card (a i) (ha_lt i) t]
      congr 1; ext t'; simp only [mem_filter, mem_univ, true_and, hmemA t' i hi]
    let c_idx : Fin 7 := ⟨perm20 pid t.1, perm20_lt7 pid hpid t⟩
    have hvnotS : slotV i ∉ S (cols t) := by
      have hfb := ha_disj i hi t hbit
      have hbu := hu_bit i hi c_idx
      change bitAt (stateU (ks i)) (perm20 pid t.1) = decide (slotV i ∈ S (cols t)) at hbu
      rw [hbu] at hfb; exact of_decide_eq_false hfb
    have hlb := avail_lb_hit L hlin hcov hb3 (S (cols t)) (slotV i) hvnotS
    have hbon_i := hbon i hi c_idx hvnotS
    have hSc : (S (cols t)).card = if 5 ≤ t.1 then 3 else 6 := by
      rw [hScard (cols t)]
      have hlt5 : (cols t).1 < 5 ↔ t.1 < 5 := by
        dsimp only [cols]
        rw [hσ_lt5 ⟨perm20 pid t.1, perm20_lt7 pid hpid t⟩]
        exact perm20_lt5_iff pid hpid t
      by_cases ht5 : 5 ≤ t.1
      · rw [if_pos ht5, if_neg (by intro h; have := hlt5.mp h; omega)]
      · rw [if_neg ht5, if_pos (hlt5.mpr (by omega))]
    have hvs_iff : slotV i = vs ↔ i = vs_i :=
      ⟨fun h => hslot_inj i vs_i hi hdVs_le h, fun h => congrArg slotV h⟩
    have hvs_nat : (if slotV i = vs then 1 else 0) = (if i = vs_i then 1 else 0) := by
      by_cases he : i = vs_i
      · rw [if_pos he, if_pos (hvs_iff.mpr he)]
      · rw [if_neg he, if_neg (mt hvs_iff.mp he)]
    rw [← hpf, hsc_eq, hfut_eq]
    rw [hfut_eq] at hfut_lt
    have hhit_le : bon i.1 (perm20 pid t.1) ≤
        (univ.filter fun u => u ∈ S (cols t) ∧ ∃ B ∈ L.filter (fun b => 3 ≤ b.card), slotV i ∈ B ∧ u ∈ B).card := hbon_i
    have hG2_eq : ((L.filter fun e => e.card = 2 ∧ slotV i ∈ e).filter fun e => Disjoint e (S (cols t))) =
        (L.filter fun e => e.card = 2 ∧ slotV i ∈ e ∧ Disjoint e (S (cols t))) := by
      ext e; simp only [mem_filter]; tauto
    rw [hG2_eq]
    rw [hSc] at hlb
    have hlb' : 12 + (univ.filter fun u => u ∈ S (cols t) ∧ ∃ B ∈ L.filter (fun b => 3 ≤ b.card), slotV i ∈ B ∧ u ∈ B).card ≤
        (L.filter fun e => e.card = 2 ∧ slotV i ∈ e ∧ Disjoint e (S (cols t))).card +
          (if 5 ≤ t.1 then 3 else 6) + 2 * d3 (slotV i) := hlb
    split_ifs at hlb' hfut_lt hvs_nat ⊢ <;> omega
  · intro t k
    have hrt := hround_ok t
    unfold checkRound5 at hrt
    have hst := stairOk5Fast_imp _ _ _ _ _ _ _ _ _ _ hrt k
    have hbase_eq : (if Nat.ble 5 t.1 then 3 else 0) = (if 5 ≤ t.1 then 3 else 0) := by
      by_cases h5 : 5 ≤ t.1
      · rw [if_pos h5, if_pos ((nat_ble_eq_true _ _).mpr h5)]
      · rw [if_neg h5, if_neg (fun hb => h5 ((nat_ble_eq_true _ _).mp hb))]
    have hvs_eq : ∀ j : Fin 5, (if Nat.beq vs_i.1 j.1 then 1 else 0) = (if j = vs_i then 1 else 0) := by
      intro j; by_cases hj : j = vs_i
      · rw [if_pos hj, hj, if_pos ((nat_beq_eq_true _ _).mpr rfl)]
      · rw [if_neg hj, if_neg (fun hb => hj (Fin.ext ((nat_beq_eq_true _ _).mp hb).symm))]
    let S_idx : Finset (Fin 5) := univ.filter fun i : Fin 5 =>
      bitAt (a i) t.1 = true ∧
      Nat.ble ((if 5 ≤ t.1 then 3 else 0) + (if i = vs_i then 1 else 0) + fut7 (a i) t.1 + bon i.1 (perm20 pid t.1)) k = true
    have hcard_S : S_idx.card =
        (if bitAt (a 0) t.1 && Nat.ble ((if Nat.ble 5 t.1 then 3 else 0) + (if Nat.beq vs_i.1 0 then 1 else 0) + fut7 (a 0) t.1 + bon 0 (perm20 pid t.1)) k then 1 else 0) +
        (if bitAt (a 1) t.1 && Nat.ble ((if Nat.ble 5 t.1 then 3 else 0) + (if Nat.beq vs_i.1 1 then 1 else 0) + fut7 (a 1) t.1 + bon 1 (perm20 pid t.1)) k then 1 else 0) +
        (if bitAt (a 2) t.1 && Nat.ble ((if Nat.ble 5 t.1 then 3 else 0) + (if Nat.beq vs_i.1 2 then 1 else 0) + fut7 (a 2) t.1 + bon 2 (perm20 pid t.1)) k then 1 else 0) +
        (if bitAt (a 3) t.1 && Nat.ble ((if Nat.ble 5 t.1 then 3 else 0) + (if Nat.beq vs_i.1 3 then 1 else 0) + fut7 (a 3) t.1 + bon 3 (perm20 pid t.1)) k then 1 else 0) +
        (if bitAt (a 4) t.1 && Nat.ble ((if Nat.ble 5 t.1 then 3 else 0) + (if Nat.beq vs_i.1 4 then 1 else 0) + fut7 (a 4) t.1 + bon 4 (perm20 pid t.1)) k then 1 else 0) := by
      have h5 : S_idx.card = ∑ i : Fin 5, if i ∈ S_idx then 1 else 0 := by
        rw [Finset.sum_boole, Nat.cast_id]; congr 1; ext i; simp
      have hterm : ∀ i : Fin 5, (if i ∈ S_idx then 1 else 0) =
          if bitAt (a i) t.1 && Nat.ble ((if Nat.ble 5 t.1 then 3 else 0) + (if Nat.beq vs_i.1 i.1 then 1 else 0) + fut7 (a i) t.1 + bon i.1 (perm20 pid t.1)) k then 1 else 0 := by
        intro i; simp only [S_idx, mem_filter, mem_univ, true_and, hbase_eq, hvs_eq i, Bool.and_eq_true]
      rw [h5, sum_congr rfl (fun i _ => hterm i), Fin.sum_univ_five]
      rfl
    have hcard_le : ((A t).filter fun v => score t v ≤ k).card ≤ S_idx.card := by
      refine card_le_card_of_injOn (fun v => if h : ∃ i : Fin 5, stateDeg (ks i) ≤ 2 ∧ slotV i = v then h.choose else 0) ?_ ?_
      · intro v hv
        have hv' := mem_filter.mp hv
        have hvA := mem_filter.mp hv'.1
        obtain ⟨i, hi, rfl, hbit⟩ := hvA.2
        have hhex : ∃ j : Fin 5, stateDeg (ks j) ≤ 2 ∧ slotV j = slotV i := ⟨i, hi, rfl⟩
        have hch : hhex.choose = i := hslot_inj hhex.choose i hhex.choose_spec.1 hi hhex.choose_spec.2
        simp only [hhex, ↓reduceDIte, hch]
        have hsc : score t (slotV i) = (if 5 ≤ t.1 then 3 else 0) + (if i = vs_i then 1 else 0) + fut7 (a i) t.1 + bon i.1 (perm20 pid t.1) := by
          simp only [score, hhex, ↓reduceDIte, hch]
        exact mem_filter.mpr ⟨mem_univ _, hbit, (nat_ble_eq_true _ _).mpr (hsc ▸ hv'.2)⟩
      · intro v1 hv1 v2 hv2 heq
        obtain ⟨i1, hi1, rfl, _⟩ := (mem_filter.mp (mem_filter.mp hv1).1).2
        obtain ⟨i2, hi2, rfl, _⟩ := (mem_filter.mp (mem_filter.mp hv2).1).2
        have h1 : ∃ j : Fin 5, stateDeg (ks j) ≤ 2 ∧ slotV j = slotV i1 := ⟨i1, hi1, rfl⟩
        have h2 : ∃ j : Fin 5, stateDeg (ks j) ≤ 2 ∧ slotV j = slotV i2 := ⟨i2, hi2, rfl⟩
        have hc1 : h1.choose = i1 := hslot_inj h1.choose i1 h1.choose_spec.1 hi1 h1.choose_spec.2
        have hc2 : h2.choose = i2 := hslot_inj h2.choose i2 h2.choose_spec.1 hi2 h2.choose_spec.2
        simp only [h1, h2, ↓reduceDIte, hc1, hc2] at heq
        exact congrArg slotV heq
    exact hcard_le.trans (hcard_S.symm ▸ hst)

-- ============================================================================
-- Structural helpers for canonicalization and Q-neighbor hit lemmas
-- ============================================================================

private lemma state_of_du (d u : ℕ) (hd : d ≤ 2)
    (hu_lt : u < 128) (hpop : pop7 u = d) :
    ∃ k < 30, stateDeg k = d ∧ stateU k = u := by
  have h : ∀ u' : Fin 128, pop7 u'.1 ≤ 2 →
      uToK u'.1 < 30 ∧ stateDeg (uToK u'.1) = pop7 u'.1 ∧ stateU (uToK u'.1) = u'.1 := by decide +kernel
  have hle : pop7 (⟨u, hu_lt⟩ : Fin 128).1 ≤ 2 := by dsimp; omega
  obtain ⟨h1, h2, h3⟩ := h ⟨u, hu_lt⟩ hle
  exact ⟨uToK u, h1, h2.trans hpop, h3⟩

private lemma mkMask7_lt (p : Fin 7 → Prop) [DecidablePred p] :
    (if p 0 then 1 else 0) + (if p 1 then 2 else 0) + (if p 2 then 4 else 0) +
    (if p 3 then 8 else 0) + (if p 4 then 16 else 0) + (if p 5 then 32 else 0) +
    (if p 6 then 64 else 0) < 128 := by
  have h : ∀ (q : Prop) [Decidable q] (m : ℕ), (if q then m else 0) ≤ m := fun _ _ _ => by split_ifs <;> omega
  have h0 := h (p 0) 1; have h1 := h (p 1) 2; have h2 := h (p 2) 4
  have h3 := h (p 3) 8; have h4 := h (p 4) 16; have h5 := h (p 5) 32; have h6 := h (p 6) 64
  omega

private lemma base2_bits (b0 b1 b2 b3 b4 b5 b6 : ℕ)
    (h0 : b0 ≤ 1) (h1 : b1 ≤ 1) (h2 : b2 ≤ 1) (h3 : b3 ≤ 1)
    (h4 : b4 ≤ 1) (h5 : b5 ≤ 1) (h6 : b6 ≤ 1) :
    (b0 + 2 * b1 + 4 * b2 + 8 * b3 + 16 * b4 + 32 * b5 + 64 * b6) / 2 ^ 0 % 2 = b0 ∧
    (b0 + 2 * b1 + 4 * b2 + 8 * b3 + 16 * b4 + 32 * b5 + 64 * b6) / 2 ^ 1 % 2 = b1 ∧
    (b0 + 2 * b1 + 4 * b2 + 8 * b3 + 16 * b4 + 32 * b5 + 64 * b6) / 2 ^ 2 % 2 = b2 ∧
    (b0 + 2 * b1 + 4 * b2 + 8 * b3 + 16 * b4 + 32 * b5 + 64 * b6) / 2 ^ 3 % 2 = b3 ∧
    (b0 + 2 * b1 + 4 * b2 + 8 * b3 + 16 * b4 + 32 * b5 + 64 * b6) / 2 ^ 4 % 2 = b4 ∧
    (b0 + 2 * b1 + 4 * b2 + 8 * b3 + 16 * b4 + 32 * b5 + 64 * b6) / 2 ^ 5 % 2 = b5 ∧
    (b0 + 2 * b1 + 4 * b2 + 8 * b3 + 16 * b4 + 32 * b5 + 64 * b6) / 2 ^ 6 % 2 = b6 := by
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩

private lemma bitAt_mkMask7 (p : Fin 7 → Prop) [DecidablePred p] (c : Fin 7) :
    bitAt ((if p 0 then 1 else 0) + (if p 1 then 2 else 0) + (if p 2 then 4 else 0) +
           (if p 3 then 8 else 0) + (if p 4 then 16 else 0) + (if p 5 then 32 else 0) +
           (if p 6 then 64 else 0)) c.1 = decide (p c) := by
  let b0 : ℕ := if p 0 then 1 else 0
  let b1 : ℕ := if p 1 then 1 else 0
  let b2 : ℕ := if p 2 then 1 else 0
  let b3 : ℕ := if p 3 then 1 else 0
  let b4 : ℕ := if p 4 then 1 else 0
  let b5 : ℕ := if p 5 then 1 else 0
  let b6 : ℕ := if p 6 then 1 else 0
  have hb0 : b0 ≤ 1 := by dsimp [b0]; split_ifs <;> omega
  have hb1 : b1 ≤ 1 := by dsimp [b1]; split_ifs <;> omega
  have hb2 : b2 ≤ 1 := by dsimp [b2]; split_ifs <;> omega
  have hb3 : b3 ≤ 1 := by dsimp [b3]; split_ifs <;> omega
  have hb4 : b4 ≤ 1 := by dsimp [b4]; split_ifs <;> omega
  have hb5 : b5 ≤ 1 := by dsimp [b5]; split_ifs <;> omega
  have hb6 : b6 ≤ 1 := by dsimp [b6]; split_ifs <;> omega
  have hmul : ∀ (q : Prop) [Decidable q] (m : ℕ), (if q then m else 0) = m * (if q then 1 else 0) :=
    fun _ _ _ => by split_ifs <;> omega
  have hsum : (if p 0 then 1 else 0) + (if p 1 then 2 else 0) + (if p 2 then 4 else 0) +
      (if p 3 then 8 else 0) + (if p 4 then 16 else 0) + (if p 5 then 32 else 0) +
      (if p 6 then 64 else 0) = b0 + 2 * b1 + 4 * b2 + 8 * b3 + 16 * b4 + 32 * b5 + 64 * b6 := by
    rw [hmul (p 1) 2, hmul (p 2) 4, hmul (p 3) 8, hmul (p 4) 16, hmul (p 5) 32, hmul (p 6) 64]
  obtain ⟨r0, r1, r2, r3, r4, r5, r6⟩ := base2_bits b0 b1 b2 b3 b4 b5 b6 hb0 hb1 hb2 hb3 hb4 hb5 hb6
  rw [hsum]; unfold bitAt
  fin_cases c
  · rw [r0]; dsimp only [b0]; by_cases h : p 0; · simp [h]
    · simp [h]; rfl
  · rw [r1]; dsimp only [b1]; by_cases h : p 1; · simp [h]
    · simp [h]; rfl
  · rw [r2]; dsimp only [b2]; by_cases h : p 2; · simp [h]
    · simp [h]; rfl
  · rw [r3]; dsimp only [b3]; by_cases h : p 3; · simp [h]
    · simp [h]; rfl
  · rw [r4]; dsimp only [b4]; by_cases h : p 4; · simp [h]
    · simp [h]; rfl
  · rw [r5]; dsimp only [b5]; by_cases h : p 5; · simp [h]
    · simp [h]; rfl
  · rw [r6]; dsimp only [b6]; by_cases h : p 6; · simp [h]
    · simp [h]; rfl

private lemma mkMask7_pop (p : Fin 7 → Prop) [DecidablePred p] :
    pop7 ((if p 0 then 1 else 0) + (if p 1 then 2 else 0) + (if p 2 then 4 else 0) +
          (if p 3 then 8 else 0) + (if p 4 then 16 else 0) + (if p 5 then 32 else 0) +
          (if p 6 then 64 else 0)) = (univ.filter p).card := by
  rw [pop7_eq_card _ (mkMask7_lt p)]
  congr 1; ext c
  simp only [mem_filter, mem_univ, true_and, bitAt_mkMask7 p c, decide_eq_true_eq]

private lemma sort_fin5_perm (f : Fin 5 → ℕ) :
    ∃ τ : Fin 5 → Fin 5, Function.Injective τ ∧ ∀ i j : Fin 5, i ≤ j → f (τ i) ≤ f (τ j) := by
  let l := (List.finRange 5).mergeSort (fun a b => decide (f a ≤ f b))
  have hl_perm : l.Perm (List.finRange 5) := List.mergeSort_perm _ _
  have hl_len : l.length = 5 := by rw [hl_perm.length_eq, List.length_finRange]
  have hl_nd : l.Nodup := hl_perm.nodup_iff.mpr (List.nodup_finRange 5)
  have hl_sorted : l.Pairwise (fun a b => f a ≤ f b) := by
    have hpw := List.pairwise_mergeSort (le := fun a b : Fin 5 => decide (f a ≤ f b))
      (fun a b c hab hbc => decide_eq_true ((of_decide_eq_true hab).trans (of_decide_eq_true hbc)))
      (fun a b => by
        by_cases h : f a ≤ f b
        · exact (Bool.or_eq_true _ _).mpr (Or.inl (decide_eq_true h))
        · exact (Bool.or_eq_true _ _).mpr (Or.inr (decide_eq_true (by omega))))
      (List.finRange 5)
    exact hpw.imp (fun h => of_decide_eq_true h)
  let τ : Fin 5 → Fin 5 := fun i => l.get ⟨i.1, by omega⟩
  refine ⟨τ, ?_, ?_⟩
  · intro i j hij
    have := (List.nodup_iff_injective_get.mp hl_nd) hij
    exact Fin.ext (Fin.mk.inj this)
  · intro i j hij
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · exact List.pairwise_iff_get.mp hl_sorted ⟨i.1, by omega⟩ ⟨j.1, by omega⟩ hlt

private lemma sort_fin2_perm (f : Fin 2 → ℕ) :
    ∃ τ : Fin 2 → Fin 2, Function.Injective τ ∧ f (τ 0) ≤ f (τ 1) := by
  by_cases h : f 0 ≤ f 1
  · exact ⟨id, Function.injective_id, h⟩
  · refine ⟨fun i => if i = 0 then 1 else 0, ?_, by simp; omega⟩
    intro a b hab; fin_cases a <;> fin_cases b <;> simp at hab ⊢

private lemma S_inter_single_le (L L3 : Finset (Finset (Fin 13))) (hL3 : L3 ⊆ L)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (c3 : ↑L3 → Fin 7)
    (S : Fin 7 → Finset (Fin 13))
    (hS : ∀ c v, v ∈ S c ↔ ∃ A : ↑L3, c3 A = c ∧ v ∈ A.1)
    (c : Fin 7) (T : ↑L3) (hct : c3 T ≠ c) :
    (S c ∩ T.1).card ≤ (L3.attach.filter fun A => c3 A = c).card := by
  let Cs : Finset ↑L3 := L3.attach.filter fun A => c3 A = c
  have hsub : S c ∩ T.1 ⊆ Cs.biUnion (fun A => A.1 ∩ T.1) := by
    intro v hv
    obtain ⟨hvS, hvt⟩ := mem_inter.mp hv
    obtain ⟨A, hAc, hvA⟩ := (hS c v).mp hvS
    exact mem_biUnion.mpr ⟨A, mem_filter.mpr ⟨mem_attach _ _, hAc⟩, mem_inter.mpr ⟨hvA, hvt⟩⟩
  have h1 : ∀ A ∈ Cs, (A.1 ∩ T.1).card ≤ 1 := by
    intro A hA
    have hAc : c3 A = c := (mem_filter.mp hA).2
    have hne : A.1 ≠ T.1 := fun heq => hct (by
      have : T = A := Subtype.ext heq.symm
      rw [this, hAc])
    exact hlin A.1 (hL3 A.2) T.1 (hL3 T.2) hne
  calc (S c ∩ T.1).card
      ≤ (Cs.biUnion (fun A => A.1 ∩ T.1)).card := card_le_card hsub
    _ ≤ ∑ A ∈ Cs, (A.1 ∩ T.1).card := card_biUnion_le
    _ ≤ ∑ _A ∈ Cs, 1 := sum_le_sum h1
    _ = Cs.card := by simp

private lemma col_class_card (L3 : Finset (Finset (Fin 13)))
    (h3 : ∀ b ∈ L3, b.card = 3)
    (c3 : ↑L3 → Fin 7)
    (S : Fin 7 → Finset (Fin 13))
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (hS : ∀ c v, v ∈ S c ↔ ∃ A : ↑L3, c3 A = c ∧ v ∈ A.1)
    (c : Fin 7) :
    (S c).card = 3 * (L3.attach.filter fun A => c3 A = c).card := by
  let Cs : Finset ↑L3 := L3.attach.filter fun A => c3 A = c
  have hEq : S c = Cs.biUnion (fun A => A.1) := by
    ext v; simp only [hS c v, mem_biUnion, Cs, mem_filter, mem_attach, true_and]
  rw [hEq, card_biUnion]
  · rw [sum_congr rfl (fun A _ => h3 A.1 A.2), sum_const, smul_eq_mul, mul_comm]
  · intro A hA B hB hAB
    refine disjoint_left.mpr fun v hvA hvB => ?_
    exact hc3 A B hAB ⟨v, mem_inter.mpr ⟨hvA, hvB⟩⟩ ((mem_filter.mp hA).2.trans (mem_filter.mp hB).2.symm)

private lemma single_triple_of_card3 (L3 : Finset (Finset (Fin 13)))
    (h3 : ∀ b ∈ L3, b.card = 3)
    (c3 : ↑L3 → Fin 7)
    (S : Fin 7 → Finset (Fin 13))
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (hS : ∀ c v, v ∈ S c ↔ ∃ A : ↑L3, c3 A = c ∧ v ∈ A.1)
    (c : Fin 7) (hSc : (S c).card = 3) :
    ∃ A : ↑L3, c3 A = c ∧ S c = A.1 := by
  let Cs : Finset ↑L3 := L3.attach.filter fun A => c3 A = c
  have hcc : Cs.card = 1 := by have h := col_class_card L3 h3 c3 S hc3 hS c; dsimp only [Cs]; omega
  obtain ⟨A, hAeq⟩ := card_eq_one.mp hcc
  have hAc : c3 A = c := by
    have hAm : A ∈ Cs := hAeq ▸ mem_singleton_self A
    exact (mem_filter.mp hAm).2
  refine ⟨A, hAc, ?_⟩
  ext v; rw [hS c v]
  constructor
  · rintro ⟨B, hBc, hvB⟩
    have hBmem : B ∈ Cs := mem_filter.mpr ⟨mem_attach _ _, hBc⟩
    rw [hAeq, mem_singleton] at hBmem; exact hBmem ▸ hvB
  · intro hvA; exact ⟨A, hAc, hvA⟩

private lemma two_triples_of_card6 (L3 : Finset (Finset (Fin 13)))
    (h3 : ∀ b ∈ L3, b.card = 3)
    (c3 : ↑L3 → Fin 7)
    (S : Fin 7 → Finset (Fin 13))
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (hS : ∀ c v, v ∈ S c ↔ ∃ A : ↑L3, c3 A = c ∧ v ∈ A.1)
    (c : Fin 7) (hSc : (S c).card = 6) :
    ∃ A B : ↑L3, A ≠ B ∧ c3 A = c ∧ c3 B = c ∧ Disjoint A.1 B.1 ∧ S c = A.1 ∪ B.1 := by
  let Cs : Finset ↑L3 := L3.attach.filter fun A => c3 A = c
  have hcc : Cs.card = 2 := by have h := col_class_card L3 h3 c3 S hc3 hS c; dsimp only [Cs]; omega
  obtain ⟨A, B, hAB, hEq⟩ := card_eq_two.mp hcc
  have hAc : c3 A = c := by
    have hAm : A ∈ Cs := hEq ▸ mem_insert_self A {B}
    exact (mem_filter.mp hAm).2
  have hBc : c3 B = c := by
    have hBm : B ∈ Cs := hEq ▸ mem_insert_of_mem (mem_singleton_self B)
    exact (mem_filter.mp hBm).2
  have hdisj : Disjoint A.1 B.1 := disjoint_left.mpr fun v hvA hvB =>
    hc3 A B hAB ⟨v, mem_inter.mpr ⟨hvA, hvB⟩⟩ (hAc.trans hBc.symm)
  refine ⟨A, B, hAB, hAc, hBc, hdisj, ?_⟩
  ext v; rw [hS c v, mem_union]
  constructor
  · rintro ⟨C, hCc, hvC⟩
    have hCmem : C ∈ Cs := mem_filter.mpr ⟨mem_attach _ _, hCc⟩
    rw [hEq, mem_insert, mem_singleton] at hCmem
    rcases hCmem with rfl | rfl; exact Or.inl hvC; exact Or.inr hvC
  · rintro (hvA | hvB)
    · exact ⟨A, hAc, hvA⟩
    · exact ⟨B, hBc, hvB⟩

private lemma q_pairs_bound (L : Finset (Finset (Fin 13)))
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (Q : Finset (Fin 13)) :
    2 * ∑ t ∈ L.filter (fun b => 3 ≤ b.card), (t ∩ Q).card * ((t ∩ Q).card - 1) / 2 ≤ Q.card * (Q.card - 1) := by
  let L3 := L.filter (fun b => 3 ≤ b.card)
  let f : Finset (Fin 13) → Finset (Finset (Fin 13)) := fun t => (t ∩ Q).powersetCard 2
  have hdisj : (L3 : Set (Finset (Fin 13))).PairwiseDisjoint f := by
    intro t1 ht1 t2 ht2 hne
    refine disjoint_left.mpr fun e he1 he2 => ?_
    obtain ⟨hsub1, hc1⟩ := mem_powersetCard.mp he1
    obtain ⟨hsub2, _⟩ := mem_powersetCard.mp he2
    have hle := hlin t1 (mem_filter.mp ht1).1 t2 (mem_filter.mp ht2).1 hne
    have hsub : e ⊆ t1 ∩ t2 := subset_inter (hsub1.trans inter_subset_left) (hsub2.trans inter_subset_left)
    have := card_le_card hsub; omega
  have hsubQ : L3.biUnion f ⊆ Q.powersetCard 2 := by
    intro e he
    obtain ⟨t, _, het⟩ := mem_biUnion.mp he
    obtain ⟨hsub, hc⟩ := mem_powersetCard.mp het
    exact mem_powersetCard.mpr ⟨hsub.trans inter_subset_right, hc⟩
  have hcard_le : (L3.biUnion f).card ≤ (Q.powersetCard 2).card := card_le_card hsubQ
  rw [card_biUnion hdisj, card_powersetCard] at hcard_le
  have hterm : ∀ t ∈ L3, (f t).card = (t ∩ Q).card * ((t ∩ Q).card - 1) / 2 := fun t _ => by
    dsimp only [f]; rw [card_powersetCard, Nat.choose_two_right]
  rw [sum_congr rfl hterm, Nat.choose_two_right] at hcard_le
  have heven : 2 ∣ Q.card * (Q.card - 1) := Nat.even_mul_pred_self Q.card |>.two_dvd
  change 2 * ∑ t ∈ L3, (t ∩ Q).card * ((t ∩ Q).card - 1) / 2 ≤ Q.card * (Q.card - 1)
  omega

private lemma q_triples_bound (L : Finset (Finset (Fin 13)))
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hb3 : ∀ b ∈ L, b.card ≤ 3)
    (Q : Finset (Fin 13)) :
    3 * (L.filter fun b => 3 ≤ b.card ∧ b ⊆ Q).card ≤ Q.card * ((Q.card - 1) / 2) := by
  let TQ := L.filter fun b => 3 ≤ b.card ∧ b ⊆ Q
  have hsum : ∑ t ∈ TQ, t.card = ∑ q ∈ Q, (TQ.filter fun t => q ∈ t).card := by
    calc ∑ t ∈ TQ, t.card
        = ∑ t ∈ TQ, ∑ q ∈ Q, if q ∈ t then 1 else 0 := by
          refine sum_congr rfl fun t ht => ?_
          rw [sum_boole, Nat.cast_id]
          have hsub : t ⊆ Q := (mem_filter.mp ht).2.2
          have : Q.filter (fun q => q ∈ t) = t := by ext q; simp; exact fun h => hsub h
          rw [this]
      _ = ∑ q ∈ Q, ∑ t ∈ TQ, if q ∈ t then 1 else 0 := sum_comm
      _ = ∑ q ∈ Q, (TQ.filter fun t => q ∈ t).card := by
          refine sum_congr rfl fun q _ => by rw [sum_boole, Nat.cast_id]
  have h3t : ∑ t ∈ TQ, t.card = 3 * TQ.card := by
    have h : ∀ t ∈ TQ, t.card = 3 := fun t ht => by
      have h1 := (mem_filter.mp ht).2.1; have h2 := hb3 t (mem_filter.mp ht).1; omega
    rw [sum_congr rfl h, sum_const, smul_eq_mul, mul_comm]
  have hdegQ : ∀ q ∈ Q, (TQ.filter fun t => q ∈ t).card ≤ (Q.card - 1) / 2 := by
    intro q hq
    let Tq := TQ.filter fun t => q ∈ t
    have hdisj : (Tq : Set (Finset (Fin 13))).PairwiseDisjoint (fun t => t.erase q) := by
      intro t1 ht1 t2 ht2 hne
      refine disjoint_left.mpr fun x hx1 hx2 => ?_
      have hxne : x ≠ q := (mem_erase.mp hx1).1
      have hq1 : q ∈ t1 := (mem_filter.mp ht1).2
      have hq2 : q ∈ t2 := (mem_filter.mp ht2).2
      have hsub : ({q, x} : Finset (Fin 13)) ⊆ t1 ∩ t2 := by
        intro y hy; simp only [mem_insert, mem_singleton] at hy
        rcases hy with rfl | rfl
        · exact mem_inter.mpr ⟨hq1, hq2⟩
        · exact mem_inter.mpr ⟨(mem_erase.mp hx1).2, (mem_erase.mp hx2).2⟩
      have hle := hlin t1 (mem_filter.mp (mem_filter.mp ht1).1).1 t2 (mem_filter.mp (mem_filter.mp ht2).1).1 hne
      have h2 := card_le_card hsub; rw [card_pair hxne.symm] at h2; omega
    have hsub : Tq.biUnion (fun t => t.erase q) ⊆ Q.erase q := by
      intro x hx
      obtain ⟨t, ht, hxt⟩ := mem_biUnion.mp hx
      exact mem_erase.mpr ⟨(mem_erase.mp hxt).1, (mem_filter.mp (mem_filter.mp ht).1).2.2 (mem_erase.mp hxt).2⟩
    have hle := card_le_card hsub
    rw [card_biUnion hdisj, card_erase_of_mem hq] at hle
    have h2 : ∀ t ∈ Tq, (t.erase q).card = 2 := fun t ht => by
      have h1 := (mem_filter.mp (mem_filter.mp ht).1).2.1
      have h2 := hb3 t (mem_filter.mp (mem_filter.mp ht).1).1
      rw [card_erase_of_mem (mem_filter.mp ht).2]; omega
    rw [sum_congr rfl h2, sum_const, smul_eq_mul] at hle
    change Tq.card ≤ (Q.card - 1) / 2
    omega
  calc 3 * TQ.card = ∑ q ∈ Q, (TQ.filter fun t => q ∈ t).card := h3t.symm.trans hsum
    _ ≤ ∑ _q ∈ Q, (Q.card - 1) / 2 := sum_le_sum hdegQ
    _ = Q.card * ((Q.card - 1) / 2) := by rw [sum_const, smul_eq_mul]

private lemma choose2_triple_lb (a b : ℕ) (ha : a ≤ 3) (hb : b ≤ 3) :
    qPairs6 (6 - a - b) ≤ a * (a - 1) / 2 + b * (b - 1) / 2 := by
  have h : ∀ (x y : Fin 4), qPairs6 (6 - x.1 - y.1) ≤ x.1 * (x.1 - 1) / 2 + y.1 * (y.1 - 1) / 2 := by decide
  exact h ⟨a, by omega⟩ ⟨b, by omega⟩

private lemma q_colors_ge3
    (L3 : Finset (Finset (Fin 13)))
    (c3 : ↑L3 → Fin 7)
    (S : Fin 7 → Finset (Fin 13))
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (hS : ∀ c v, v ∈ S c ↔ ∃ A : ↑L3, c3 A = c ∧ v ∈ A.1)
    (σ : Fin 7 → Fin 7) (hσ_inj : Function.Injective σ)
    (q : Fin 13) (hdq : 3 ≤ (L3.filter fun b => q ∈ b).card) :
    3 ≤ (univ.filter fun c : Fin 7 => q ∈ S (σ c)).card := by
  let Tq : Finset ↑L3 := L3.attach.filter fun A => q ∈ A.1
  have hTq_eq : Tq.card = (L3.filter fun b => q ∈ b).card := by
    refine card_bij (fun A _ => A.1) ?_ ?_ ?_
    · intro A hA; exact mem_filter.mpr ⟨A.2, (mem_filter.mp hA).2⟩
    · intro A _ B _ h; exact Subtype.ext h
    · intro b hb; exact ⟨⟨b, (mem_filter.mp hb).1⟩, mem_filter.mpr ⟨mem_attach _ _, (mem_filter.mp hb).2⟩, rfl⟩
  have hσ_surj : Function.Surjective σ := Finite.injective_iff_surjective.mp hσ_inj
  let σinv : Fin 7 → Fin 7 := fun y => (hσ_surj y).choose
  have hσinv : ∀ y, σ (σinv y) = y := fun y => (hσ_surj y).choose_spec
  have hcard_le : Tq.card ≤ (univ.filter fun c : Fin 7 => q ∈ S (σ c)).card := by
    refine card_le_card_of_injOn (fun A => σinv (c3 A)) ?_ ?_
    · intro A hA
      exact mem_filter.mpr ⟨mem_univ _, by rw [hσinv]; exact (hS (c3 A) q).mpr ⟨A, rfl, (mem_filter.mp hA).2⟩⟩
    · intro A hA B hB heq
      dsimp only at heq
      have hcEq : c3 A = c3 B := by rw [← hσinv (c3 A), ← hσinv (c3 B), heq]
      by_contra hne
      exact hc3 A B hne ⟨q, mem_inter.mpr ⟨(mem_filter.mp hA).2, (mem_filter.mp hB).2⟩⟩ hcEq
  omega

private lemma q_two_big_colors_of_not_small
    (L3 : Finset (Finset (Fin 13)))
    (c3 : ↑L3 → Fin 7)
    (S : Fin 7 → Finset (Fin 13))
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (hS : ∀ c v, v ∈ S c ↔ ∃ A : ↑L3, c3 A = c ∧ v ∈ A.1)
    (σ : Fin 7 → Fin 7) (hσ_inj : Function.Injective σ)
    (q : Fin 13) (hdq : 3 ≤ (L3.filter fun b => q ∈ b).card)
    (c_excl : Fin 7)
    (hnot5 : c_excl = 5 ∨ q ∉ S (σ 5)) (hnot6 : c_excl = 6 ∨ q ∉ S (σ 6)) :
    ∃ c1 c2 : Fin 5, c1 < c2 ∧ c1.1 ≠ c_excl.1 ∧ c2.1 ≠ c_excl.1 ∧
      q ∈ S (σ ⟨c1.1, by omega⟩) ∧ q ∈ S (σ ⟨c2.1, by omega⟩) := by
  let Cq : Finset (Fin 7) := univ.filter fun c : Fin 7 => q ∈ S (σ c)
  have hCq_ge3 : 3 ≤ Cq.card := q_colors_ge3 L3 c3 S hc3 hS σ hσ_inj q hdq
  let Bq : Finset (Fin 5) := univ.filter fun c : Fin 5 => c.1 ≠ c_excl.1 ∧ q ∈ S (σ ⟨c.1, by omega⟩)
  have hBq_ge2 : 2 ≤ Bq.card := by
    have hsub : Cq.erase c_excl ⊆ Bq.image (fun c : Fin 5 => (⟨c.1, by omega⟩ : Fin 7)) := by
      intro c hc
      obtain ⟨hne, hmem⟩ := mem_erase.mp hc
      have hqS := (mem_filter.mp hmem).2
      have hc_lt5 : c.1 < 5 := by
        by_contra hge
        have h56 : c = 5 ∨ c = 6 := by
          have := c.2; rcases Nat.eq_or_lt_of_le (show 5 ≤ c.1 by omega) with h5 | h6
          · exact Or.inl (Fin.ext h5.symm)
          · exact Or.inr (Fin.ext (by omega))
        rcases h56 with rfl | rfl
        · rcases hnot5 with h | h; exact hne h.symm; exact h hqS
        · rcases hnot6 with h | h; exact hne h.symm; exact h hqS
      exact mem_image.mpr ⟨⟨c.1, hc_lt5⟩, mem_filter.mpr ⟨mem_univ _, fun h => hne (Fin.ext h), hqS⟩, Fin.ext rfl⟩
    have hle := card_le_card hsub
    have himg : (Bq.image (fun c : Fin 5 => (⟨c.1, by omega⟩ : Fin 7))).card ≤ Bq.card := card_image_le
    have her : Cq.card - 1 ≤ (Cq.erase c_excl).card := pred_card_le_card_erase
    omega
  obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.mp (by omega : 1 < Bq.card)
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · exact ⟨a, b, hlt, (mem_filter.mp ha).2.1, (mem_filter.mp hb).2.1, (mem_filter.mp ha).2.2, (mem_filter.mp hb).2.2⟩
  · exact ⟨b, a, hgt, (mem_filter.mp hb).2.1, (mem_filter.mp ha).2.1, (mem_filter.mp hb).2.2, (mem_filter.mp ha).2.2⟩

private lemma q_one_big_color
    (L3 : Finset (Finset (Fin 13)))
    (c3 : ↑L3 → Fin 7)
    (S : Fin 7 → Finset (Fin 13))
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (hS : ∀ c v, v ∈ S c ↔ ∃ A : ↑L3, c3 A = c ∧ v ∈ A.1)
    (σ : Fin 7 → Fin 7) (hσ_inj : Function.Injective σ)
    (q : Fin 13) (hdq : 3 ≤ (L3.filter fun b => q ∈ b).card) :
    ∃ cb : Fin 5, q ∈ S (σ ⟨cb.1, by omega⟩) := by
  let Cq : Finset (Fin 7) := univ.filter fun c : Fin 7 => q ∈ S (σ c)
  have hCq_ge3 : 3 ≤ Cq.card := q_colors_ge3 L3 c3 S hc3 hS σ hσ_inj q hdq
  have hsub : ¬ Cq ⊆ {(5 : Fin 7), (6 : Fin 7)} := fun h => by
    have := (card_le_card h).trans (card_le_two); omega
  rw [Finset.not_subset] at hsub
  obtain ⟨c, hcCq, hcnot⟩ := hsub
  simp only [mem_insert, mem_singleton, not_or] at hcnot
  have hlt5 : c.1 < 5 := by
    have := c.2
    have h5 : c.1 ≠ 5 := fun h => hcnot.1 (Fin.ext h)
    have h6 : c.1 ≠ 6 := fun h => hcnot.2 (Fin.ext h)
    omega
  exact ⟨⟨c.1, hlt5⟩, (mem_filter.mp hcCq).2⟩

private lemma hit_ge_one_of_common_triple
    (L : Finset (Finset (Fin 13)))
    (S_c : Finset (Fin 13)) (v q : Fin 13)
    (t : Finset (Fin 13)) (ht : t ∈ L.filter (fun b => 3 ≤ b.card))
    (hvt : v ∈ t) (hqt : q ∈ t) (hqS : q ∈ S_c) :
    1 ≤ (univ.filter fun u => u ∈ S_c ∧ ∃ B ∈ L.filter (fun b => 3 ≤ b.card), v ∈ B ∧ u ∈ B).card := by
  exact Finset.card_pos.mpr ⟨q, by simp only [mem_filter, mem_univ, true_and]; exact ⟨hqS, t, mem_filter.mp ht, hvt, hqt⟩⟩

private lemma fin5_match (ks : Fin 5 → ℕ) (i : Fin 5) :
    (match i.1 with | 0 => ks 0 | 1 => ks 1 | 2 => ks 2 | 3 => ks 3 | _ => ks 4) = ks i := by
  fin_cases i <;> rfl

private lemma extract_state_v
    (L3 : Finset (Finset (Fin 13))) (c3 : ↑L3 → Fin 7) (S : Fin 7 → Finset (Fin 13))
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (hS : ∀ c v, v ∈ S c ↔ ∃ A : ↑L3, c3 A = c ∧ v ∈ A.1)
    (σ : Fin 7 → Fin 7) (hσ_inj : Function.Injective σ)
    (v : Fin 13) (hdv : (L3.filter fun b => v ∈ b).card ≤ 2) :
    ∃ k < 30, stateDeg k = (L3.filter fun b => v ∈ b).card ∧
      ∀ c : Fin 7, bitAt (stateU k) c.1 = decide (v ∈ S (σ c)) := by
  have hσ_surj : Function.Surjective σ := Finite.injective_iff_surjective.mp hσ_inj
  let σinv : Fin 7 → Fin 7 := fun y => (hσ_surj y).choose
  have hσinv : ∀ y, σ (σinv y) = y := fun y => (hσ_surj y).choose_spec
  let p : Fin 7 → Prop := fun c => v ∈ S (σ c)
  let u := (if p 0 then 1 else 0) + (if p 1 then 2 else 0) + (if p 2 then 4 else 0) +
           (if p 3 then 8 else 0) + (if p 4 then 16 else 0) + (if p 5 then 32 else 0) +
           (if p 6 then 64 else 0)
  have hbit : ∀ c : Fin 7, bitAt u c.1 = decide (p c) := bitAt_mkMask7 p
  have hpop : pop7 u = (L3.filter fun b => v ∈ b).card := by
    rw [mkMask7_pop p]
    refine card_bij (fun c hc => ((hS (σ c) v).mp (mem_filter.mp hc).2).choose.1) ?_ ?_ ?_
    · intro c hc
      have hvc : v ∈ S (σ c) := (mem_filter.mp hc).2
      have hsp := ((hS (σ c) v).mp hvc).choose_spec
      exact mem_filter.mpr ⟨((hS (σ c) v).mp hvc).choose.2, hsp.2⟩
    · intro c1 hc1 c2 hc2 heq
      have hv1 : v ∈ S (σ c1) := (mem_filter.mp hc1).2
      have hv2 : v ∈ S (σ c2) := (mem_filter.mp hc2).2
      have hsp1 := ((hS (σ c1) v).mp hv1).choose_spec
      have hsp2 := ((hS (σ c2) v).mp hv2).choose_spec
      have hsub : ((hS (σ c1) v).mp hv1).choose = ((hS (σ c2) v).mp hv2).choose := Subtype.ext heq
      exact hσ_inj (hsp1.1.symm.trans ((congrArg c3 hsub).trans hsp2.1))
    · intro b hb
      obtain ⟨hbL3, hvb⟩ := mem_filter.mp hb
      let c := σinv (c3 ⟨b, hbL3⟩)
      have hvc : v ∈ S (σ c) := by rw [hσinv]; exact (hS _ v).mpr ⟨⟨b, hbL3⟩, rfl, hvb⟩
      refine ⟨c, mem_filter.mpr ⟨mem_univ _, hvc⟩, ?_⟩
      have hsp := ((hS (σ c) v).mp hvc).choose_spec
      by_contra hne
      have hneq : ((hS (σ c) v).mp hvc).choose ≠ ⟨b, hbL3⟩ := fun h => hne (congrArg Subtype.val h)
      exact hc3 _ _ hneq ⟨v, mem_inter.mpr ⟨hsp.2, hvb⟩⟩ (hsp.1.trans (hσinv _))
  obtain ⟨k, hk30, hkd, hku⟩ := state_of_du _ u hdv (mkMask7_lt p) hpop
  exact ⟨k, hk30, hkd, fun c => hku ▸ hbit c⟩

set_option maxHeartbeats 2400000 in
theorem h1_solution :
    OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1.H1 := by
  intro L L3 d3 P hsize hlin hcov hb3 hMcore h12 hmax4 hd4 hn0_le3 hP5 hcol
  obtain ⟨c3, S, hc3, hS, hScard⟩ := hcol
  obtain ⟨v4, hv4⟩ := hmax4
  let Q : Finset (Fin 13) := univ.filter fun v : Fin 13 => 3 ≤ d3 v
  have hPQ_disj : Disjoint P Q := disjoint_left.mpr fun v hvP hvQ => by
    have h1 := (mem_filter.mp hvP).2; have h2 := (mem_filter.mp hvQ).2; omega
  have hPQ_union : P ∪ Q = univ := by
    ext v; simp only [mem_union, P, Q, mem_filter, mem_univ, true_and, iff_true]; omega
  have hPQ_card : P.card + Q.card = 13 := by
    rw [← card_union_of_disjoint hPQ_disj, hPQ_union, card_univ, Fintype.card_fin]
  have hsum_d3 : ∑ v : Fin 13, d3 v = 36 := by
    have h1 : ∑ v : Fin 13, d3 v = ∑ b ∈ L3, b.card := by
      calc ∑ v : Fin 13, (L3.filter fun b => v ∈ b).card
          = ∑ v : Fin 13, ∑ b ∈ L3, if v ∈ b then 1 else 0 :=
            sum_congr rfl fun v _ => by rw [sum_boole, Nat.cast_id]
        _ = ∑ b ∈ L3, ∑ v : Fin 13, if v ∈ b then 1 else 0 := sum_comm
        _ = ∑ b ∈ L3, b.card := sum_congr rfl fun b _ => by rw [sum_boole, Nat.cast_id]; simp
    have h3 : ∀ b ∈ L3, b.card = 3 := fun b hb => by
      have hge := (mem_filter.mp hb).2; have hle := hb3 b (mem_filter.mp hb).1; omega
    rw [h1, sum_congr rfl h3, sum_const, smul_eq_mul, h12]
  obtain ⟨τ5, hτ5_inj, hτ5_mono⟩ := sort_fin5_perm (fun c : Fin 5 => (S ⟨c.1, by omega⟩ ∩ P).card)
  obtain ⟨τ2, hτ2_inj, hτ2_mono⟩ := sort_fin2_perm (fun c : Fin 2 => (S ⟨5 + c.1, by omega⟩ ∩ P).card)
  let σ : Fin 7 → Fin 7 := fun c =>
    if h : c.1 < 5 then ⟨(τ5 ⟨c.1, h⟩).1, by omega⟩
    else ⟨5 + (τ2 ⟨c.1 - 5, by omega⟩).1, by omega⟩
  have hσ_lt5 : ∀ c : Fin 7, (σ c).1 < 5 ↔ c.1 < 5 := by
    intro c; by_cases h : c.1 < 5
    · simp only [σ, h, ↓reduceDIte, iff_true]; exact (τ5 ⟨c.1, h⟩).2
    · simp only [σ, h, ↓reduceDIte, iff_false]; omega
  have hσ_inj : Function.Injective σ := by
    intro a b hab
    by_cases ha : a.1 < 5 <;> by_cases hb : b.1 < 5
    · simp only [σ, ha, hb, ↓reduceDIte] at hab
      exact Fin.ext (Fin.mk.inj (hτ5_inj (Fin.ext (Fin.mk.inj hab))))
    · have := (hσ_lt5 a).mpr ha; rw [hab, hσ_lt5 b] at this; exact absurd this hb
    · have := (hσ_lt5 b).mpr hb; rw [← hab, hσ_lt5 a] at this; exact absurd this ha
    · simp only [σ, ha, hb, ↓reduceDIte] at hab
      have hval : (τ2 ⟨a.1 - 5, by omega⟩).1 = (τ2 ⟨b.1 - 5, by omega⟩).1 := by
        have := Fin.mk.inj hab; omega
      have := Fin.mk.inj (hτ2_inj (Fin.ext hval)); exact Fin.ext (by omega)
  have hσ_surj : Function.Surjective σ := Finite.injective_iff_surjective.mp hσ_inj
  let σinv : Fin 7 → Fin 7 := fun y => (hσ_surj y).choose
  have hσinv : ∀ y, σ (σinv y) = y := fun y => (hσ_surj y).choose_spec
  have hstate_v : ∀ v : Fin 13, v ∈ P → ∃ k < 30, stateDeg k = d3 v ∧
      ∀ c : Fin 7, bitAt (stateU k) c.1 = decide (v ∈ S (σ c)) :=
    fun v hvP => extract_state_v L3 c3 S hc3 hS σ hσ_inj v (mem_filter.mp hvP).2
  have hsum_Q_bounds : 3 * Q.card + 1 ≤ ∑ v ∈ Q, d3 v ∧ ∑ v ∈ Q, d3 v ≤ 4 * Q.card := by
    have hv4Q : v4 ∈ Q := mem_filter.mpr ⟨mem_univ _, by omega⟩
    have h1 : ∑ v ∈ Q, d3 v = d3 v4 + ∑ v ∈ Q.erase v4, d3 v := (add_sum_erase Q d3 hv4Q).symm
    have h2 : ∑ v ∈ Q.erase v4, 3 ≤ ∑ v ∈ Q.erase v4, d3 v :=
      sum_le_sum fun v hv => (mem_filter.mp (mem_of_mem_erase hv)).2
    rw [sum_const, smul_eq_mul, card_erase_of_mem hv4Q] at h2
    have hQpos : 1 ≤ Q.card := card_pos.mpr ⟨v4, hv4Q⟩
    have hhi : ∑ v ∈ Q, d3 v ≤ 4 * Q.card := by
      calc ∑ v ∈ Q, d3 v ≤ ∑ _v ∈ Q, 4 := sum_le_sum fun v _ => hd4 v
        _ = 4 * Q.card := by rw [sum_const, smul_eq_mul, mul_comm]
    exact ⟨by omega, hhi⟩
  have hsplit_d3 : ∑ v ∈ P, d3 v + ∑ v ∈ Q, d3 v = 36 := by
    rw [← sum_union hPQ_disj, hPQ_union]; exact hsum_d3
  have hP_ge2 : 2 ≤ P.card := by
    have hsum_P : ∑ v ∈ P, d3 v ≤ 2 * P.card := by
      calc ∑ v ∈ P, d3 v ≤ ∑ _v ∈ P, 2 := sum_le_sum fun v hv => (mem_filter.mp hv).2
        _ = 2 * P.card := by rw [sum_const, smul_eq_mul, mul_comm]
    omega
  let eP : Fin P.card ≃ P := (Fintype.equivFinOfCardEq (Fintype.card_coe P)).symm
  let rawV : Fin 5 → Fin 13 := fun i => if h : i.1 < P.card then (eP ⟨i.1, h⟩).1 else v4
  let rawK : Fin 5 → ℕ := fun i =>
    if h : i.1 < P.card then (hstate_v (eP ⟨i.1, h⟩).1 (eP ⟨i.1, h⟩).2).choose else 0
  obtain ⟨π, hπ_inj, hπ_mono⟩ := sort_fin5_perm rawK
  let slotV : Fin 5 → Fin 13 := fun i => rawV (π i)
  let ks : Fin 5 → ℕ := fun i => rawK (π i)
  have hks_lt : ∀ i : Fin 5, ks i < 30 := fun i => by
    dsimp only [ks, rawK]; split_ifs with h
    · exact (hstate_v (eP ⟨(π i).1, h⟩).1 (eP ⟨(π i).1, h⟩).2).choose_spec.1
    · omega
  have hks_deg_le2 : ∀ i : Fin 5, stateDeg (ks i) ≤ 2 ↔ (π i).1 < P.card := by
    intro i; dsimp only [ks, rawK]
    by_cases h : (π i).1 < P.card
    · rw [dif_pos h]
      have hsp := (hstate_v (eP ⟨(π i).1, h⟩).1 (eP ⟨(π i).1, h⟩).2).choose_spec.2.1
      have hdp := (mem_filter.mp (eP ⟨(π i).1, h⟩).2).2
      exact ⟨fun _ => h, fun _ => by omega⟩
    · rw [dif_neg h]
      exact ⟨fun h0 => absurd h0 (by decide), fun hlt => absurd hlt h⟩
  have hslot_mem : ∀ v : Fin 13, d3 v ≤ 2 ↔ ∃ i : Fin 5, stateDeg (ks i) ≤ 2 ∧ slotV i = v := by
    intro v; constructor
    · intro hdv
      have hvP : v ∈ P := mem_filter.mpr ⟨mem_univ _, hdv⟩
      let j := eP.symm ⟨v, hvP⟩
      have hπ_surj : Function.Surjective π := Finite.injective_iff_surjective.mp hπ_inj
      obtain ⟨i, hi⟩ := hπ_surj ⟨j.1, by omega⟩
      refine ⟨i, (hks_deg_le2 i).mpr (by rw [hi]; exact j.2), ?_⟩
      dsimp only [slotV, rawV]; rw [hi, dif_pos j.2]
      have : (⟨j.1, j.2⟩ : Fin P.card) = j := Fin.ext rfl
      rw [this]; exact congrArg Subtype.val (eP.apply_symm_apply ⟨v, hvP⟩)
    · rintro ⟨i, hi, rfl⟩
      have hlt := (hks_deg_le2 i).mp hi
      dsimp only [slotV, rawV]; rw [dif_pos hlt]
      exact (mem_filter.mp (eP ⟨(π i).1, hlt⟩).2).2
  have hslot_inj : ∀ i j : Fin 5, stateDeg (ks i) ≤ 2 → stateDeg (ks j) ≤ 2 → slotV i = slotV j → i = j := by
    intro i j hi hj heq
    have hli := (hks_deg_le2 i).mp hi
    have hlj := (hks_deg_le2 j).mp hj
    dsimp only [slotV, rawV] at heq
    rw [dif_pos hli, dif_pos hlj] at heq
    exact hπ_inj (Fin.ext (Fin.mk.inj (eP.injective (Subtype.ext heq))))
  have hd_eq : ∀ i : Fin 5, stateDeg (ks i) ≤ 2 → d3 (slotV i) = stateDeg (ks i) := by
    intro i hi
    have hlt := (hks_deg_le2 i).mp hi
    dsimp only [slotV, rawV, ks, rawK]; rw [dif_pos hlt, dif_pos hlt]
    exact (hstate_v (eP ⟨(π i).1, hlt⟩).1 (eP ⟨(π i).1, hlt⟩).2).choose_spec.2.1.symm
  have hu_bit : ∀ i : Fin 5, stateDeg (ks i) ≤ 2 → ∀ c : Fin 7,
      bitAt (stateU (ks i)) c.1 = decide (slotV i ∈ S (σ c)) := by
    intro i hi c
    have hlt := (hks_deg_le2 i).mp hi
    dsimp only [slotV, rawV, ks, rawK]; simp only [hlt, ↓reduceDIte]
    exact (hstate_v (eP ⟨(π i).1, hlt⟩).1 (eP ⟨(π i).1, hlt⟩).2).choose_spec.2.2 c
  have hu_dummy : ∀ i : Fin 5, ¬ stateDeg (ks i) ≤ 2 → stateU (ks i) = 0 := by
    intro i hi
    have hge : ¬ (π i).1 < P.card := fun h => hi ((hks_deg_le2 i).mpr h)
    dsimp only [ks, rawK]; rw [dif_neg hge]; rfl
  have hcnt_act : (if Nat.ble (stateDeg (ks 0)) 2 then 1 else 0) +
      (if Nat.ble (stateDeg (ks 1)) 2 then 1 else 0) +
      (if Nat.ble (stateDeg (ks 2)) 2 then 1 else 0) +
      (if Nat.ble (stateDeg (ks 3)) 2 then 1 else 0) +
      (if Nat.ble (stateDeg (ks 4)) 2 then 1 else 0) = P.card := by
    have h : P.card = (univ.filter fun i : Fin 5 => stateDeg (ks i) ≤ 2).card := by
      refine card_bij (fun v hv => ((hslot_mem v).mp (mem_filter.mp hv).2).choose) ?_ ?_ ?_
      · intro v hv; exact mem_filter.mpr ⟨mem_univ _, ((hslot_mem v).mp (mem_filter.mp hv).2).choose_spec.1⟩
      · intro v1 hv1 v2 hv2 heq
        have h1 := ((hslot_mem v1).mp (mem_filter.mp hv1).2).choose_spec.2
        have h2 := ((hslot_mem v2).mp (mem_filter.mp hv2).2).choose_spec.2
        rw [← h1, ← h2, heq]
      · intro i hi
        have hi2 := (mem_filter.mp hi).2
        refine ⟨slotV i, mem_filter.mpr ⟨mem_univ _, (hslot_mem (slotV i)).mpr ⟨i, hi2, rfl⟩⟩, ?_⟩
        have hsp := ((hslot_mem (slotV i)).mp ((hslot_mem (slotV i)).mpr ⟨i, hi2, rfl⟩)).choose_spec
        exact hslot_inj _ i hsp.1 hi2 hsp.2
    rw [h]
    have hsum : (univ.filter fun i : Fin 5 => stateDeg (ks i) ≤ 2).card =
        ∑ i : Fin 5, if Nat.ble (stateDeg (ks i)) 2 = true then 1 else 0 := by
      rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
      congr 1; ext i; simp only [mem_filter, mem_univ, true_and, nat_ble_eq_true]
    rw [hsum, Fin.sum_univ_five]
  have hcnt_deg : ∀ m : ℕ, m ≤ 2 →
      (if Nat.beq (stateDeg (ks 0)) m then 1 else 0) +
      (if Nat.beq (stateDeg (ks 1)) m then 1 else 0) +
      (if Nat.beq (stateDeg (ks 2)) m then 1 else 0) +
      (if Nat.beq (stateDeg (ks 3)) m then 1 else 0) +
      (if Nat.beq (stateDeg (ks 4)) m then 1 else 0) = (univ.filter fun v : Fin 13 => d3 v = m).card := by
    intro m hm
    have h : (univ.filter fun v : Fin 13 => d3 v = m).card =
        (univ.filter fun i : Fin 5 => stateDeg (ks i) = m).card := by
      refine card_bij (fun v hv => ((hslot_mem v).mp (by have := (mem_filter.mp hv).2; omega)).choose) ?_ ?_ ?_
      · intro v hv
        have hsp := ((hslot_mem v).mp (by have := (mem_filter.mp hv).2; omega)).choose_spec
        have hde := hd_eq _ hsp.1; rw [hsp.2] at hde
        exact mem_filter.mpr ⟨mem_univ _, by have := (mem_filter.mp hv).2; omega⟩
      · intro v1 hv1 v2 hv2 heq
        have h1 := ((hslot_mem v1).mp (by have := (mem_filter.mp hv1).2; omega)).choose_spec.2
        have h2 := ((hslot_mem v2).mp (by have := (mem_filter.mp hv2).2; omega)).choose_spec.2
        exact h1.symm.trans ((congrArg slotV heq).trans h2)
      · intro i hi
        have him : stateDeg (ks i) = m := (mem_filter.mp hi).2
        have hi2 : stateDeg (ks i) ≤ 2 := by omega
        have hdv : d3 (slotV i) = m := (hd_eq i hi2).trans him
        refine ⟨slotV i, mem_filter.mpr ⟨mem_univ _, hdv⟩, ?_⟩
        have hsp := ((hslot_mem (slotV i)).mp (by omega)).choose_spec
        exact hslot_inj _ i hsp.1 hi2 hsp.2
    rw [h]
    have hsum : (univ.filter fun i : Fin 5 => stateDeg (ks i) = m).card =
        ∑ i : Fin 5, if Nat.beq (stateDeg (ks i)) m = true then 1 else 0 := by
      rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
      congr 1; ext i; simp only [mem_filter, mem_univ, true_and, nat_beq_eq_true]
    rw [hsum, Fin.sum_univ_five]
  have hcnt_w : ∀ c : Fin 7,
      cntBit5 (stateU (ks 0)) (stateU (ks 1)) (stateU (ks 2)) (stateU (ks 3)) (stateU (ks 4)) c.1 =
      (S (σ c) ∩ P).card := by
    intro c
    have h : (S (σ c) ∩ P).card = (univ.filter fun i : Fin 5 => bitAt (stateU (ks i)) c.1 = true).card := by
      refine card_bij (fun v hv => ((hslot_mem v).mp (mem_filter.mp (mem_inter.mp hv).2).2).choose) ?_ ?_ ?_
      · intro v hv
        have hsp := ((hslot_mem v).mp (mem_filter.mp (mem_inter.mp hv).2).2).choose_spec
        have hb := hu_bit _ hsp.1 c; rw [hsp.2] at hb
        exact mem_filter.mpr ⟨mem_univ _, hb.trans (decide_eq_true (mem_inter.mp hv).1)⟩
      · intro v1 hv1 v2 hv2 heq
        have h1 := ((hslot_mem v1).mp (mem_filter.mp (mem_inter.mp hv1).2).2).choose_spec.2
        have h2 := ((hslot_mem v2).mp (mem_filter.mp (mem_inter.mp hv2).2).2).choose_spec.2
        rw [← h1, ← h2, heq]
      · intro i hi
        have hbit : bitAt (stateU (ks i)) c.1 = true := (mem_filter.mp hi).2
        have hi2 : stateDeg (ks i) ≤ 2 := by
          by_contra hnot; rw [hu_dummy i hnot] at hbit
          have : bitAt 0 c.1 = false := by fin_cases c <;> decide
          exact Bool.false_ne_true (this.symm.trans hbit)
        have hvS : slotV i ∈ S (σ c) := of_decide_eq_true ((hu_bit i hi2 c).symm.trans hbit)
        have hvP : slotV i ∈ P := mem_filter.mpr ⟨mem_univ _, (hslot_mem (slotV i)).mpr ⟨i, hi2, rfl⟩⟩
        refine ⟨slotV i, mem_inter.mpr ⟨hvS, hvP⟩, ?_⟩
        have hsp := ((hslot_mem (slotV i)).mp (mem_filter.mp hvP).2).choose_spec
        exact hslot_inj _ i hsp.1 hi2 hsp.2
    rw [h]
    have hsum : (univ.filter fun i : Fin 5 => bitAt (stateU (ks i)) c.1 = true).card =
        ∑ i : Fin 5, if bitAt (stateU (ks i)) c.1 = true then 1 else 0 := by
      rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
    rw [hsum, Fin.sum_univ_five]; rfl
  have hcnt_both : ∀ c d : Fin 7,
      cntBoth5 (stateU (ks 0)) (stateU (ks 1)) (stateU (ks 2)) (stateU (ks 3)) (stateU (ks 4)) c.1 d.1 =
      (S (σ c) ∩ S (σ d) ∩ P).card := by
    intro c d
    have h : (S (σ c) ∩ S (σ d) ∩ P).card =
        (univ.filter fun i : Fin 5 => (bitAt (stateU (ks i)) c.1 && bitAt (stateU (ks i)) d.1) = true).card := by
      refine card_bij (fun v hv => ((hslot_mem v).mp (mem_filter.mp (mem_inter.mp hv).2).2).choose) ?_ ?_ ?_
      · intro v hv
        have hsp := ((hslot_mem v).mp (mem_filter.mp (mem_inter.mp hv).2).2).choose_spec
        have hbc := hu_bit _ hsp.1 c; rw [hsp.2] at hbc
        have hbd := hu_bit _ hsp.1 d; rw [hsp.2] at hbd
        exact mem_filter.mpr ⟨mem_univ _, (Bool.and_eq_true _ _).mpr
          ⟨hbc.trans (decide_eq_true (mem_inter.mp (mem_inter.mp hv).1).1),
           hbd.trans (decide_eq_true (mem_inter.mp (mem_inter.mp hv).1).2)⟩⟩
      · intro v1 hv1 v2 hv2 heq
        have h1 := ((hslot_mem v1).mp (mem_filter.mp (mem_inter.mp hv1).2).2).choose_spec.2
        have h2 := ((hslot_mem v2).mp (mem_filter.mp (mem_inter.mp hv2).2).2).choose_spec.2
        rw [← h1, ← h2, heq]
      · intro i hi
        obtain ⟨hbc, hbd⟩ := (Bool.and_eq_true _ _).mp (mem_filter.mp hi).2
        have hi2 : stateDeg (ks i) ≤ 2 := by
          by_contra hnot; rw [hu_dummy i hnot] at hbc
          have : bitAt 0 c.1 = false := by fin_cases c <;> decide
          exact Bool.false_ne_true (this.symm.trans hbc)
        have hvS1 : slotV i ∈ S (σ c) := of_decide_eq_true ((hu_bit i hi2 c).symm.trans hbc)
        have hvS2 : slotV i ∈ S (σ d) := of_decide_eq_true ((hu_bit i hi2 d).symm.trans hbd)
        have hvP : slotV i ∈ P := mem_filter.mpr ⟨mem_univ _, (hslot_mem (slotV i)).mpr ⟨i, hi2, rfl⟩⟩
        refine ⟨slotV i, mem_inter.mpr ⟨mem_inter.mpr ⟨hvS1, hvS2⟩, hvP⟩, ?_⟩
        have hsp := ((hslot_mem (slotV i)).mp (mem_filter.mp hvP).2).choose_spec
        exact hslot_inj _ i hsp.1 hi2 hsp.2
    rw [h]
    have hsum : (univ.filter fun i : Fin 5 => (bitAt (stateU (ks i)) c.1 && bitAt (stateU (ks i)) d.1) = true).card =
        ∑ i : Fin 5, if (bitAt (stateU (ks i)) c.1 && bitAt (stateU (ks i)) d.1) = true then 1 else 0 := by
      rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
    rw [hsum, Fin.sum_univ_five]; rfl
  have hL3_sub : L3 ⊆ L := filter_subset _ _
  have h3_L3 : ∀ b ∈ L3, b.card = 3 := fun b hb => by
    have hge := (mem_filter.mp hb).2; have hle := hb3 b (mem_filter.mp hb).1; omega
  have hS_inter_56_full : (S (σ 5) ∩ S (σ 6)).card ≤ 1 := by
    have h6c : (S (σ 6)).card = 3 := by rw [hScard]; simp [(hσ_lt5 6).not.mpr (by decide)]
    have h5c : (S (σ 5)).card = 3 := by rw [hScard]; simp [(hσ_lt5 5).not.mpr (by decide)]
    obtain ⟨A6, hA6c, hA6eq⟩ := single_triple_of_card3 L3 h3_L3 c3 S hc3 hS (σ 6) h6c
    have hne : c3 A6 ≠ σ 5 := by rw [hA6c]; exact fun h => absurd (hσ_inj h) (by decide)
    have h1 := S_inter_single_le L L3 hL3_sub hlin c3 S hS (σ 5) A6 hne
    have hcc : (L3.attach.filter fun A => c3 A = σ 5).card = 1 := by
      have := col_class_card L3 h3_L3 c3 S hc3 hS (σ 5); omega
    rw [hA6eq]; exact h1.trans (by omega)
  have hS_inter_cd : ∀ c : Fin 5, ∀ d : Fin 7, 5 ≤ d.1 → (S (σ ⟨c.1, by omega⟩) ∩ S (σ d) ∩ P).card ≤ 2 := by
    intro c d hd
    have hdc : (S (σ d)).card = 3 := by rw [hScard]; simp [(hσ_lt5 d).not.mpr (by omega)]
    have hcc : (S (σ ⟨c.1, by omega⟩)).card = 6 := by rw [hScard]; simp [(hσ_lt5 ⟨c.1, by omega⟩).mpr c.2]
    obtain ⟨Ad, hAdc, hAdeq⟩ := single_triple_of_card3 L3 h3_L3 c3 S hc3 hS (σ d) hdc
    have hne : c3 Ad ≠ σ ⟨c.1, by omega⟩ := by
      rw [hAdc]; exact fun h => by have := congrArg Fin.val (hσ_inj h); dsimp at this; omega
    have h1 := S_inter_single_le L L3 hL3_sub hlin c3 S hS (σ ⟨c.1, by omega⟩) Ad hne
    have h2 : (L3.attach.filter fun A => c3 A = σ ⟨c.1, by omega⟩).card = 2 := by
      have := col_class_card L3 h3_L3 c3 S hc3 hS (σ ⟨c.1, by omega⟩); omega
    have hsub : S (σ ⟨c.1, by omega⟩) ∩ S (σ d) ∩ P ⊆ S (σ ⟨c.1, by omega⟩) ∩ Ad.1 := by
      rw [← hAdeq]; exact inter_subset_left
    exact (card_le_card hsub).trans (h1.trans (by omega))
  have hqp_col6 : ∀ c : Fin 7, c.1 < 5 →
      qPairs6 (S (σ c) ∩ P).card ≤
      ∑ A ∈ L3.attach.filter (fun A => c3 A = σ c), (A.1 ∩ Q).card * ((A.1 ∩ Q).card - 1) / 2 := by
    intro c hc
    have hSc6 : (S (σ c)).card = 6 := by rw [hScard]; simp [(hσ_lt5 c).mpr hc]
    obtain ⟨A, B, hAB, hAc, hBc, hdisj, hEq⟩ := two_triples_of_card6 L3 h3_L3 c3 S hc3 hS (σ c) hSc6
    have hfilt : (L3.attach.filter fun C => c3 C = σ c) = {A, B} := by
      ext C; simp only [mem_filter, mem_attach, true_and, mem_insert, mem_singleton]
      constructor
      · intro hCc
        have h3 : (C.1).card = 3 := by have := (mem_filter.mp C.2).2; have := hb3 C.1 (mem_filter.mp C.2).1; omega
        obtain ⟨x, hx⟩ := card_pos.mp (by omega : 0 < C.1.card)
        have hxS : x ∈ S (σ c) := (hS (σ c) x).mpr ⟨C, hCc, hx⟩
        rw [hEq, mem_union] at hxS
        rcases hxS with hxA | hxB
        · left; by_contra hne; exact hc3 C A hne ⟨x, mem_inter.mpr ⟨hx, hxA⟩⟩ (hCc.trans hAc.symm)
        · right; by_contra hne; exact hc3 C B hne ⟨x, mem_inter.mpr ⟨hx, hxB⟩⟩ (hCc.trans hBc.symm)
      · rintro (rfl | rfl); exact hAc; exact hBc
    rw [hfilt, sum_pair hAB]
    have hA3 : A.1.card = 3 := by have := (mem_filter.mp A.2).2; have := hb3 A.1 (mem_filter.mp A.2).1; omega
    have hB3 : B.1.card = 3 := by have := (mem_filter.mp B.2).2; have := hb3 B.1 (mem_filter.mp B.2).1; omega
    have hSQ : (S (σ c) ∩ P).card + (S (σ c) ∩ Q).card = 6 := by
      rw [← card_union_of_disjoint (hPQ_disj.mono inter_subset_right inter_subset_right),
          ← inter_union_distrib_left, hPQ_union, inter_univ, hSc6]
    have hSQ_eq : (S (σ c) ∩ Q).card = (A.1 ∩ Q).card + (B.1 ∩ Q).card := by
      rw [hEq, union_inter_distrib_right, card_union_of_disjoint (hdisj.mono inter_subset_left inter_subset_left)]
    have h1 := choose2_triple_lb (A.1 ∩ Q).card (B.1 ∩ Q).card
      ((card_le_card inter_subset_left).trans (by omega))
      ((card_le_card inter_subset_left).trans (by omega))
    have hsub_eq : 6 - (A.1 ∩ Q).card - (B.1 ∩ Q).card = (S (σ c) ∩ P).card := by omega
    rw [hsub_eq] at h1; exact h1
  have hqp_col3 : ∀ c : Fin 7, 5 ≤ c.1 →
      qPairs3 (S (σ c) ∩ P).card ≤
      ∑ A ∈ L3.attach.filter (fun A => c3 A = σ c), (A.1 ∩ Q).card * ((A.1 ∩ Q).card - 1) / 2 := by
    intro c hc
    have hSc3 : (S (σ c)).card = 3 := by rw [hScard]; simp [(hσ_lt5 c).not.mpr (by omega)]
    obtain ⟨A, hAc, hEq⟩ := single_triple_of_card3 L3 h3_L3 c3 S hc3 hS (σ c) hSc3
    have hfilt : (L3.attach.filter fun C => c3 C = σ c) = {A} := by
      ext C; simp only [mem_filter, mem_attach, true_and, mem_singleton]
      constructor
      · intro hCc
        have h3 : (C.1).card = 3 := by have := (mem_filter.mp C.2).2; have := hb3 C.1 (mem_filter.mp C.2).1; omega
        obtain ⟨x, hx⟩ := card_pos.mp (by omega : 0 < C.1.card)
        have hxA : x ∈ A.1 := hEq ▸ (hS (σ c) x).mpr ⟨C, hCc, hx⟩
        by_contra hne; exact hc3 C A hne ⟨x, mem_inter.mpr ⟨hx, hxA⟩⟩ (hCc.trans hAc.symm)
      · rintro rfl; exact hAc
    rw [hfilt, sum_singleton]
    have hSQ : (S (σ c) ∩ P).card + (S (σ c) ∩ Q).card = 3 := by
      rw [← card_union_of_disjoint (hPQ_disj.mono inter_subset_right inter_subset_right),
          ← inter_union_distrib_left, hPQ_union, inter_univ, hSc3]
    rw [← hEq]
    have hqeq : (S (σ c) ∩ Q).card = 3 - (S (σ c) ∩ P).card := by omega
    rw [hqeq]
    have h3 : ∀ m : Fin 4, qPairs3 m.1 ≤ (3 - m.1) * (3 - m.1 - 1) / 2 := by decide
    exact h3 ⟨(S (σ c) ∩ P).card, by omega⟩
  have hsub_of_inter0 : ∀ t : Finset (Fin 13), (t ∩ P).card = 0 → t ⊆ Q := by
    intro t ht0 x hxt
    have hxP : x ∉ P := fun h => by have := card_pos.mpr ⟨x, mem_inter.mpr ⟨hxt, h⟩⟩; omega
    exact (mem_union.mp (hPQ_union.symm ▸ mem_univ x)).resolve_left hxP
  have hqt_col6 : ∀ c : Fin 7, c.1 < 5 →
      qTri6 (S (σ c) ∩ P).card ≤ (L3.attach.filter fun A => c3 A = σ c ∧ A.1 ⊆ Q).card := by
    intro c hc
    have hSc6 : (S (σ c)).card = 6 := by rw [hScard]; simp [(hσ_lt5 c).mpr hc]
    obtain ⟨A, B, hAB, hAc, hBc, hdisj, hEq⟩ := two_triples_of_card6 L3 h3_L3 c3 S hc3 hS (σ c) hSc6
    have hSP : (S (σ c) ∩ P).card = (A.1 ∩ P).card + (B.1 ∩ P).card := by
      rw [hEq, union_inter_distrib_right, card_union_of_disjoint (hdisj.mono inter_subset_left inter_subset_left)]
    unfold qTri6
    by_cases h0 : (S (σ c) ∩ P).card = 0
    · rw [if_pos ((nat_beq_eq_true _ _).mpr h0)]
      have hsub : ({A, B} : Finset ↑L3) ⊆ L3.attach.filter fun C => c3 C = σ c ∧ C.1 ⊆ Q := by
        intro C hC; simp only [mem_insert, mem_singleton] at hC
        rcases hC with hCA | hCB
        · rw [hCA]; exact mem_filter.mpr ⟨mem_attach _ _, hAc, hsub_of_inter0 A.1 (by omega)⟩
        · rw [hCB]; exact mem_filter.mpr ⟨mem_attach _ _, hBc, hsub_of_inter0 B.1 (by omega)⟩
      have := card_le_card hsub; rw [card_pair hAB] at this; exact this
    · rw [if_neg (fun hb => h0 ((nat_beq_eq_true _ _).mp hb))]
      by_cases h1 : (S (σ c) ∩ P).card = 1
      · rw [if_pos ((nat_beq_eq_true _ _).mpr h1)]
        by_cases hA0 : (A.1 ∩ P).card = 0
        · exact card_pos.mpr ⟨A, mem_filter.mpr ⟨mem_attach _ _, hAc, hsub_of_inter0 A.1 hA0⟩⟩
        · exact card_pos.mpr ⟨B, mem_filter.mpr ⟨mem_attach _ _, hBc, hsub_of_inter0 B.1 (by omega)⟩⟩
      · rw [if_neg (fun hb => h1 ((nat_beq_eq_true _ _).mp hb))]; exact Nat.zero_le _
  have hqt_col3 : ∀ c : Fin 7, 5 ≤ c.1 →
      qTri3 (S (σ c) ∩ P).card ≤ (L3.attach.filter fun A => c3 A = σ c ∧ A.1 ⊆ Q).card := by
    intro c hc
    have hSc3 : (S (σ c)).card = 3 := by rw [hScard]; simp [(hσ_lt5 c).not.mpr (by omega)]
    obtain ⟨A, hAc, hEq⟩ := single_triple_of_card3 L3 h3_L3 c3 S hc3 hS (σ c) hSc3
    unfold qTri3
    by_cases h0 : (S (σ c) ∩ P).card = 0
    · rw [if_pos ((nat_beq_eq_true _ _).mpr h0)]
      exact card_pos.mpr ⟨A, mem_filter.mpr ⟨mem_attach _ _, hAc, hsub_of_inter0 A.1 (hEq ▸ h0)⟩⟩
    · rw [if_neg (fun hb => h0 ((nat_beq_eq_true _ _).mp hb))]; exact Nat.zero_le _
  have hqp_total : qPairs6 (S (σ 0) ∩ P).card + qPairs6 (S (σ 1) ∩ P).card + qPairs6 (S (σ 2) ∩ P).card +
      qPairs6 (S (σ 3) ∩ P).card + qPairs6 (S (σ 4) ∩ P).card + qPairs3 (S (σ 5) ∩ P).card +
      qPairs3 (S (σ 6) ∩ P).card ≤ ∑ t ∈ L3, (t ∩ Q).card * ((t ∩ Q).card - 1) / 2 := by
    have hpart : ∑ c : Fin 7, ∑ A ∈ L3.attach.filter (fun A => c3 A = σ c), (A.1 ∩ Q).card * ((A.1 ∩ Q).card - 1) / 2 =
        ∑ t ∈ L3, (t ∩ Q).card * ((t ∩ Q).card - 1) / 2 := by
      have hσ_surj : Function.Surjective σ := Finite.injective_iff_surjective.mp hσ_inj
      let σinv : Fin 7 → Fin 7 := fun y => (hσ_surj y).choose
      have hσinv : ∀ y, σ (σinv y) = y := fun y => (hσ_surj y).choose_spec
      rw [← sum_biUnion]
      · refine sum_bij (fun A _ => A.1) ?_ ?_ ?_ ?_
        · intro A _; exact A.2
        · intro A _ B _ h; exact Subtype.ext h
        · intro b hb; refine ⟨⟨b, hb⟩, mem_biUnion.mpr ⟨σinv (c3 ⟨b, hb⟩), mem_univ _, mem_filter.mpr ⟨mem_attach _ _, (hσinv _).symm⟩⟩, rfl⟩
        · intro A _; rfl
      · intro c1 _ c2 _ hne
        exact disjoint_left.mpr fun A h1 h2 => hne (hσ_inj ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2))
    rw [← hpart, Fin.sum_univ_seven]
    have := hqp_col6 0 (by decide); have := hqp_col6 1 (by decide); have := hqp_col6 2 (by decide)
    have := hqp_col6 3 (by decide); have := hqp_col6 4 (by decide)
    have := hqp_col3 5 (by decide); have := hqp_col3 6 (by decide)
    omega
  have hqt_total : ∑ c : Fin 7, (L3.attach.filter fun A => c3 A = σ c ∧ A.1 ⊆ Q).card =
      (L.filter fun b => 3 ≤ b.card ∧ b ⊆ Q).card := by
    have hσ_surj : Function.Surjective σ := Finite.injective_iff_surjective.mp hσ_inj
    let σinv : Fin 7 → Fin 7 := fun y => (hσ_surj y).choose
    have hσinv : ∀ y, σ (σinv y) = y := fun y => (hσ_surj y).choose_spec
    rw [← card_biUnion]
    · refine card_bij (fun A _ => A.1) ?_ ?_ ?_
      · intro A hA
        obtain ⟨_, _, hAf⟩ := mem_biUnion.mp hA
        exact mem_filter.mpr ⟨(mem_filter.mp A.2).1, (mem_filter.mp A.2).2, (mem_filter.mp hAf).2.2⟩
      · intro A _ B _ h; exact Subtype.ext h
      · intro b hb
        obtain ⟨hbL, hb3', hbQ⟩ := mem_filter.mp hb
        let A : ↑L3 := ⟨b, mem_filter.mpr ⟨hbL, hb3'⟩⟩
        exact ⟨A, mem_biUnion.mpr ⟨σinv (c3 A), mem_univ _, mem_filter.mpr ⟨mem_attach _ _, (hσinv _).symm, hbQ⟩⟩, rfl⟩
    · intro c1 _ c2 _ hne
      exact disjoint_left.mpr fun A h1 h2 => hne (hσ_inj ((mem_filter.mp h1).2.1.symm.trans (mem_filter.mp h2).2.1))
  have hval_w0 : cntBit5 (stateU (ks 0)) (stateU (ks 1)) (stateU (ks 2)) (stateU (ks 3)) (stateU (ks 4)) 0 = (S (σ 0) ∩ P).card := hcnt_w 0
  have hval_w1 : cntBit5 (stateU (ks 0)) (stateU (ks 1)) (stateU (ks 2)) (stateU (ks 3)) (stateU (ks 4)) 1 = (S (σ 1) ∩ P).card := hcnt_w 1
  have hval_w2 : cntBit5 (stateU (ks 0)) (stateU (ks 1)) (stateU (ks 2)) (stateU (ks 3)) (stateU (ks 4)) 2 = (S (σ 2) ∩ P).card := hcnt_w 2
  have hval_w3 : cntBit5 (stateU (ks 0)) (stateU (ks 1)) (stateU (ks 2)) (stateU (ks 3)) (stateU (ks 4)) 3 = (S (σ 3) ∩ P).card := hcnt_w 3
  have hval_w4 : cntBit5 (stateU (ks 0)) (stateU (ks 1)) (stateU (ks 2)) (stateU (ks 3)) (stateU (ks 4)) 4 = (S (σ 4) ∩ P).card := hcnt_w 4
  have hval_w5 : cntBit5 (stateU (ks 0)) (stateU (ks 1)) (stateU (ks 2)) (stateU (ks 3)) (stateU (ks 4)) 5 = (S (σ 5) ∩ P).card := hcnt_w 5
  have hval_w6 : cntBit5 (stateU (ks 0)) (stateU (ks 1)) (stateU (ks 2)) (stateU (ks 3)) (stateU (ks 4)) 6 = (S (σ 6) ∩ P).card := hcnt_w 6
  have hcb_56 : cntBoth5 (stateU (ks 0)) (stateU (ks 1)) (stateU (ks 2)) (stateU (ks 3)) (stateU (ks 4)) 5 6 = (S (σ 5) ∩ S (σ 6) ∩ P).card := hcnt_both 5 6
  have hcb_05 : cntBoth5 (stateU (ks 0)) (stateU (ks 1)) (stateU (ks 2)) (stateU (ks 3)) (stateU (ks 4)) 0 5 = (S (σ 0) ∩ S (σ 5) ∩ P).card := hcnt_both 0 5
  have hcb_15 : cntBoth5 (stateU (ks 0)) (stateU (ks 1)) (stateU (ks 2)) (stateU (ks 3)) (stateU (ks 4)) 1 5 = (S (σ 1) ∩ S (σ 5) ∩ P).card := hcnt_both 1 5
  have hcb_25 : cntBoth5 (stateU (ks 0)) (stateU (ks 1)) (stateU (ks 2)) (stateU (ks 3)) (stateU (ks 4)) 2 5 = (S (σ 2) ∩ S (σ 5) ∩ P).card := hcnt_both 2 5
  have hcb_35 : cntBoth5 (stateU (ks 0)) (stateU (ks 1)) (stateU (ks 2)) (stateU (ks 3)) (stateU (ks 4)) 3 5 = (S (σ 3) ∩ S (σ 5) ∩ P).card := hcnt_both 3 5
  have hcb_45 : cntBoth5 (stateU (ks 0)) (stateU (ks 1)) (stateU (ks 2)) (stateU (ks 3)) (stateU (ks 4)) 4 5 = (S (σ 4) ∩ S (σ 5) ∩ P).card := hcnt_both 4 5
  have hcb_06 : cntBoth5 (stateU (ks 0)) (stateU (ks 1)) (stateU (ks 2)) (stateU (ks 3)) (stateU (ks 4)) 0 6 = (S (σ 0) ∩ S (σ 6) ∩ P).card := hcnt_both 0 6
  have hcb_16 : cntBoth5 (stateU (ks 0)) (stateU (ks 1)) (stateU (ks 2)) (stateU (ks 3)) (stateU (ks 4)) 1 6 = (S (σ 1) ∩ S (σ 6) ∩ P).card := hcnt_both 1 6
  have hcb_26 : cntBoth5 (stateU (ks 0)) (stateU (ks 1)) (stateU (ks 2)) (stateU (ks 3)) (stateU (ks 4)) 2 6 = (S (σ 2) ∩ S (σ 6) ∩ P).card := hcnt_both 2 6
  have hcb_36 : cntBoth5 (stateU (ks 0)) (stateU (ks 1)) (stateU (ks 2)) (stateU (ks 3)) (stateU (ks 4)) 3 6 = (S (σ 3) ∩ S (σ 6) ∩ P).card := hcnt_both 3 6
  have hcb_46 : cntBoth5 (stateU (ks 0)) (stateU (ks 1)) (stateU (ks 2)) (stateU (ks 3)) (stateU (ks 4)) 4 6 = (S (σ 4) ∩ S (σ 6) ∩ P).card := hcnt_both 4 6
  have hval : isValid5 (ks 0) (ks 1) (ks 2) (ks 3) (ks 4) = true := by
    unfold isValid5; dsimp only
    simp only [hcnt_act, hcnt_deg 0 (by decide), hcnt_deg 1 (by decide), hcnt_deg 2 (by decide),
      hval_w0, hval_w1, hval_w2, hval_w3, hval_w4, hval_w5, hval_w6,
      hcb_56, hcb_05, hcb_15, hcb_25, hcb_35, hcb_45,
      hcb_06, hcb_16, hcb_26, hcb_36, hcb_46]
    have hP_part : (univ.filter fun v : Fin 13 => d3 v = 0).card +
        (univ.filter fun v : Fin 13 => d3 v = 1).card +
        (univ.filter fun v : Fin 13 => d3 v = 2).card = P.card := by
      have h01 : Disjoint (univ.filter fun v : Fin 13 => d3 v = 0) (univ.filter fun v : Fin 13 => d3 v = 1) :=
        disjoint_left.mpr fun v h1 h2 => by have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
      have h012 : Disjoint ((univ.filter fun v : Fin 13 => d3 v = 0) ∪ (univ.filter fun v : Fin 13 => d3 v = 1))
          (univ.filter fun v : Fin 13 => d3 v = 2) :=
        disjoint_left.mpr fun v h1 h2 => by
          rcases mem_union.mp h1 with h | h <;> have := (mem_filter.mp h).2 <;> have := (mem_filter.mp h2).2 <;> omega
      rw [← card_union_of_disjoint h01, ← card_union_of_disjoint h012]
      congr 1; ext v; simp only [mem_union, mem_filter, mem_univ, true_and, P]; omega
    have hsumP_eq : ∑ v ∈ P, d3 v =
        (univ.filter fun v : Fin 13 => d3 v = 1).card + 2 * (univ.filter fun v : Fin 13 => d3 v = 2).card := by
      have h01 : Disjoint (univ.filter fun v : Fin 13 => d3 v = 0) (univ.filter fun v : Fin 13 => d3 v = 1) :=
        disjoint_left.mpr fun v h1 h2 => by have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
      have h012 : Disjoint ((univ.filter fun v : Fin 13 => d3 v = 0) ∪ (univ.filter fun v : Fin 13 => d3 v = 1))
          (univ.filter fun v : Fin 13 => d3 v = 2) :=
        disjoint_left.mpr fun v h1 h2 => by
          rcases mem_union.mp h1 with h | h <;> have := (mem_filter.mp h).2 <;> have := (mem_filter.mp h2).2 <;> omega
      have hPu : P = ((univ.filter fun v : Fin 13 => d3 v = 0) ∪ (univ.filter fun v : Fin 13 => d3 v = 1)) ∪
          (univ.filter fun v : Fin 13 => d3 v = 2) := by
        ext v; simp only [mem_union, mem_filter, mem_univ, true_and, P]; omega
      rw [hPu, sum_union h012, sum_union h01]
      have s0 : ∑ v ∈ univ.filter (fun v : Fin 13 => d3 v = 0), d3 v = 0 :=
        sum_eq_zero fun v hv => (mem_filter.mp hv).2
      have s1 : ∑ v ∈ univ.filter (fun v : Fin 13 => d3 v = 1), d3 v = (univ.filter fun v : Fin 13 => d3 v = 1).card := by
        rw [sum_congr rfl fun v hv => (mem_filter.mp hv).2, sum_const, smul_eq_mul, mul_one]
      have s2 : ∑ v ∈ univ.filter (fun v : Fin 13 => d3 v = 2), d3 v = 2 * (univ.filter fun v : Fin 13 => d3 v = 2).card := by
        rw [sum_congr rfl fun v hv => (mem_filter.mp hv).2, sum_const, smul_eq_mul, mul_comm]
      rw [s0, s1, s2, zero_add]
    have hvprof : validProf P.card (univ.filter fun v : Fin 13 => d3 v = 0).card
        (univ.filter fun v : Fin 13 => d3 v = 1).card (univ.filter fun v : Fin 13 => d3 v = 2).card = true := by
      unfold validProf
      simp only [Bool.and_eq_true, nat_ble_eq_true, nat_beq_eq_true]
      refine ⟨⟨⟨⟨⟨hP_ge2, hP5⟩, hn0_le3⟩, hP_part⟩, by omega⟩, by omega⟩
    rw [hvprof]; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have hw_mono : (Nat.ble (S (σ 0) ∩ P).card (S (σ 1) ∩ P).card &&
        Nat.ble (S (σ 1) ∩ P).card (S (σ 2) ∩ P).card &&
        Nat.ble (S (σ 2) ∩ P).card (S (σ 3) ∩ P).card &&
        Nat.ble (S (σ 3) ∩ P).card (S (σ 4) ∩ P).card &&
        Nat.ble (S (σ 5) ∩ P).card (S (σ 6) ∩ P).card &&
        Nat.ble (S (σ 6) ∩ P).card 3) = true := by
      simp only [Bool.and_eq_true, nat_ble_eq_true]
      have h63 : (S (σ 6) ∩ P).card ≤ 3 := (card_le_card inter_subset_left).trans (by rw [hScard]; simp [(hσ_lt5 6).not.mpr (by decide)])
      refine ⟨⟨⟨⟨⟨hτ5_mono 0 1 (by decide), hτ5_mono 1 2 (by decide)⟩, hτ5_mono 2 3 (by decide)⟩,
        hτ5_mono 3 4 (by decide)⟩, hτ2_mono⟩, h63⟩
    rw [hw_mono]; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have h56b : Nat.ble (S (σ 5) ∩ S (σ 6) ∩ P).card 1 = true :=
      (nat_ble_eq_true _ _).mpr ((card_le_card inter_subset_left).trans hS_inter_56_full)
    rw [h56b]; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have hcdb : (Nat.ble (S (σ 0) ∩ S (σ 5) ∩ P).card 2 && Nat.ble (S (σ 1) ∩ S (σ 5) ∩ P).card 2 &&
        Nat.ble (S (σ 2) ∩ S (σ 5) ∩ P).card 2 && Nat.ble (S (σ 3) ∩ S (σ 5) ∩ P).card 2 &&
        Nat.ble (S (σ 4) ∩ S (σ 5) ∩ P).card 2 && Nat.ble (S (σ 0) ∩ S (σ 6) ∩ P).card 2 &&
        Nat.ble (S (σ 1) ∩ S (σ 6) ∩ P).card 2 && Nat.ble (S (σ 2) ∩ S (σ 6) ∩ P).card 2 &&
        Nat.ble (S (σ 3) ∩ S (σ 6) ∩ P).card 2 && Nat.ble (S (σ 4) ∩ S (σ 6) ∩ P).card 2) = true := by
      simp only [Bool.and_eq_true, nat_ble_eq_true]
      exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨hS_inter_cd 0 5 (by decide), hS_inter_cd 1 5 (by decide)⟩, hS_inter_cd 2 5 (by decide)⟩,
        hS_inter_cd 3 5 (by decide)⟩, hS_inter_cd 4 5 (by decide)⟩, hS_inter_cd 0 6 (by decide)⟩,
        hS_inter_cd 1 6 (by decide)⟩, hS_inter_cd 2 6 (by decide)⟩, hS_inter_cd 3 6 (by decide)⟩, hS_inter_cd 4 6 (by decide)⟩
    rw [hcdb]; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    simp only [Bool.and_eq_true, nat_ble_eq_true]
    have hQeq : 13 - P.card = Q.card := by omega
    rw [hQeq]
    have hqpb := q_pairs_bound L hlin Q
    have hqtb := q_triples_bound L hlin hb3 Q
    have hqt_lb : qTri6 (S (σ 0) ∩ P).card + qTri6 (S (σ 1) ∩ P).card + qTri6 (S (σ 2) ∩ P).card +
        qTri6 (S (σ 3) ∩ P).card + qTri6 (S (σ 4) ∩ P).card + qTri3 (S (σ 5) ∩ P).card +
        qTri3 (S (σ 6) ∩ P).card ≤ (L.filter fun b => 3 ≤ b.card ∧ b ⊆ Q).card := by
      rw [← hqt_total, Fin.sum_univ_seven]
      have := hqt_col6 0 (by decide); have := hqt_col6 1 (by decide); have := hqt_col6 2 (by decide)
      have := hqt_col6 3 (by decide); have := hqt_col6 4 (by decide)
      have := hqt_col3 5 (by decide); have := hqt_col3 6 (by decide)
      omega
    have hQ_eq : Q.card = 13 - P.card := by omega
    rw [hQ_eq] at hqpb hqtb ⊢
    change 2 * ∑ t ∈ L3, (t ∩ Q).card * ((t ∩ Q).card - 1) / 2 ≤ (13 - P.card) * (13 - P.card - 1) at hqpb
    have hPcases : P.card = 2 ∨ P.card = 3 ∨ P.card = 4 ∨ P.card = 5 := by omega
    rcases hPcases with hP | hP | hP | hP <;> (rw [hP] at hqpb hqtb ⊢; exact ⟨by omega, by omega⟩)
  have h01 : ks 0 ≤ ks 1 := hπ_mono 0 1 (by decide)
  have h12' : ks 1 ≤ ks 2 := hπ_mono 1 2 (by decide)
  have h23 : ks 2 ≤ ks 3 := hπ_mono 2 3 (by decide)
  have h34 : ks 3 ≤ ks 4 := hπ_mono 3 4 (by decide)
  have h4lt : ks 4 < 30 := hks_lt 4
  -- Case split: 0-hit vs 48 Q-neighbor hit tuples
  by_cases hcode : non0Code (idx5 (ks 0) (ks 1) (ks 2) (ks 3) (ks 4)) = 0
  · obtain ⟨w0, hw0⟩ := chk0_all (ks 0) (ks 1) (ks 2) (ks 3) (ks 4) h01 h12' h23 h34 h4lt hval hcode
    exact close_of_checkSched5 L hsize hlin hcov hb3 hMcore c3 S hc3 hS hScard σ hσ_inj hσ_lt5
      slotV ks hslot_mem hslot_inj hd_eq hu_bit (fun _ _ => 0) (fun _ _ _ _ => Nat.zero_le _) w0 hw0
  · have hnon0 := chkNon0_spec (ks 0) (ks 1) (ks 2) (ks 3) (ks 4) h01 h12' h23 h34 h4lt hval hcode
    let key := idx5 (ks 0) (ks 1) (ks 2) (ks 3) (ks 4)
    let code := non0Code key
    let mode := code / 8
    let param := code % 8
    have h2hit_close : ∀ (i0 : Fin 5) (c1 c2 : Fin 5) (t : Finset (Fin 13)) (q : Fin 13),
        stateDeg (ks i0) ≤ 2 → c1 < c2 →
        bitAt (stateU (ks i0)) c1.1 = false → bitAt (stateU (ks i0)) c2.1 = false →
        t ∈ L3 → slotV i0 ∈ t → q ∈ t →
        q ∈ S (σ ⟨c1.1, by omega⟩) → q ∈ S (σ ⟨c2.1, by omega⟩) →
        chk2HitForSlot (ks 0) (ks 1) (ks 2) (ks 3) (ks 4) i0.1 = true → False := by
      intro i0 c1 c2 t q hi0 h12lt hb1 hb2 ht hv0t hqt hq1 hq2 hchk2
      unfold chk2HitForSlot at hchk2
      rw [fin5_match ks i0] at hchk2
      have hc1 := allRange_spec 0 5 _ hchk2 c1.1 (Nat.zero_le _) c1.2
      have hc2 := allRange_spec (c1.1 + 1) 5 _ hc1 c2.1 h12lt c2.2
      simp only [hb1, hb2, Bool.or_self, Bool.false_eq_true, ↓reduceIte] at hc2
      refine close_of_checkSched5 L hsize hlin hcov hb3 hMcore c3 S hc3 hS hScard σ hσ_inj hσ_lt5
        slotV ks hslot_mem hslot_inj hd_eq hu_bit (bon2 i0.1 c1.1 c2.1) ?_ _ hc2
      intro i hi c _
      unfold bon2
      by_cases hb : (Nat.beq i.1 i0.1 && (Nat.beq c.1 c1.1 || Nat.beq c.1 c2.1)) = true
      · rw [if_pos hb]
        simp only [Bool.and_eq_true, Bool.or_eq_true, nat_beq_eq_true] at hb
        have hii : i = i0 := Fin.ext hb.1
        subst hii
        rcases hb.2 with hcc | hcc
        · have hceq : c = ⟨c1.1, by omega⟩ := Fin.ext hcc
          rw [hceq]; exact hit_ge_one_of_common_triple L _ (slotV i) q t ht hv0t hqt hq1
        · have hceq : c = ⟨c2.1, by omega⟩ := Fin.ext hcc
          rw [hceq]; exact hit_ge_one_of_common_triple L _ (slotV i) q t ht hv0t hqt hq2
      · rw [if_neg hb]; exact Nat.zero_le _
    unfold chkOneNon0 at hnon0
    change (match mode with | 1 => _ | 2 => _ | 3 => _ | 4 => _ | _ => false) = true at hnon0
    have hmode_cases : mode = 1 ∨ mode = 2 ∨ mode = 3 ∨ mode = 4 := by
      rcases mode with _ | _ | _ | _ | _ | m <;> simp at hnon0 ⊢
    rcases hmode_cases with hm | hm | hm | hm
    · -- Mode 1: w5 = 3, w6 = 3, param = c0 < 5 has a mixed triple (P and Q)
      rw [hm] at hnon0; dsimp only at hnon0
      simp only [hcnt_act, hval_w0, hval_w1, hval_w2, hval_w3, hval_w4, hval_w5, hval_w6,
        Bool.and_eq_true, Bool.or_eq_true, nat_blt_eq_true, nat_beq_eq_true] at hnon0
      have hp5 : param < 5 := hnon0.1.1.1.1
      have hw5 : (S (σ 5) ∩ P).card = 3 := hnon0.1.1.1.2
      have hw6 : (S (σ 6) ∩ P).card = 3 := hnon0.1.1.2
      have hmix_cond := hnon0.1.2
      have hall_i := hnon0.2
      let c0 : Fin 5 := ⟨param, hp5⟩
      let c0_7 : Fin 7 := ⟨param, by omega⟩
      have hwc0_eq : (match non0Code (idx5 (ks 0) (ks 1) (ks 2) (ks 3) (ks 4)) % 8 with
          | 0 => (S (σ 0) ∩ P).card | 1 => (S (σ 1) ∩ P).card | 2 => (S (σ 2) ∩ P).card
          | 3 => (S (σ 3) ∩ P).card | _ => (S (σ 4) ∩ P).card) = (S (σ c0_7) ∩ P).card := by
        have h : ∀ j : Fin 5, (match j.1 with
            | 0 => (S (σ 0) ∩ P).card | 1 => (S (σ 1) ∩ P).card | 2 => (S (σ 2) ∩ P).card
            | 3 => (S (σ 3) ∩ P).card | _ => (S (σ 4) ∩ P).card) = (S (σ ⟨j.1, by omega⟩) ∩ P).card :=
          fun j => by fin_cases j <;> rfl
        exact h c0
      rw [hwc0_eq] at hmix_cond
      have hSc0 : (S (σ c0_7)).card = 6 := by rw [hScard]; simp [(hσ_lt5 c0_7).mpr hp5]
      obtain ⟨A, B, hAB, hAc, hBc, hdisj, hEq⟩ := two_triples_of_card6 L3 h3_L3 c3 S hc3 hS (σ c0_7) hSc0
      have hA3 : A.1.card = 3 := by have := (mem_filter.mp A.2).2; have := hb3 A.1 (mem_filter.mp A.2).1; omega
      have hB3 : B.1.card = 3 := by have := (mem_filter.mp B.2).2; have := hb3 B.1 (mem_filter.mp B.2).1; omega
      have hSP : (S (σ c0_7) ∩ P).card = (A.1 ∩ P).card + (B.1 ∩ P).card := by
        rw [hEq, union_inter_distrib_right, card_union_of_disjoint (hdisj.mono inter_subset_left inter_subset_left)]
      have hA_le3 : (A.1 ∩ P).card ≤ 3 := (card_le_card inter_subset_left).trans (by omega)
      have hB_le3 : (B.1 ∩ P).card ≤ 3 := (card_le_card inter_subset_left).trans (by omega)
      -- Prove one of A, B has 1 <= |t cap P| <= 2
      have hmix_AB : (1 ≤ (A.1 ∩ P).card ∧ (A.1 ∩ P).card ≤ 2) ∨ (1 ≤ (B.1 ∩ P).card ∧ (B.1 ∩ P).card ≤ 2) := by
        by_contra hnot
        have hA03 : (A.1 ∩ P).card = 0 ∨ (A.1 ∩ P).card = 3 := by omega
        have hB03 : (B.1 ∩ P).card = 0 ∨ (B.1 ∩ P).card = 3 := by omega
        rcases hmix_cond with ((hw1 | hw2) | hw4) | ⟨⟨⟨⟨⟨⟨hw3, hp4⟩, hP5eq⟩, hw0⟩, hw1⟩, hw2⟩, hw3'⟩
        · omega
        · omega
        · omega
        · -- (A cap P, B cap P) in ((0, 3), (3, 0)), so at least 1 Q-triple in c0_7 = 4, plus 8 in 0..3 -> 9 Q-triples > 8!
          have hQ8 : Q.card = 8 := by omega
          have hqtb := q_triples_bound L hlin hb3 Q
          rw [hQ8] at hqtb
          have hqt0 : 2 ≤ (L3.attach.filter fun C => c3 C = σ 0 ∧ C.1 ⊆ Q).card := by
            have := hqt_col6 0 (by decide); rw [hw0] at this; exact this
          have hqt1 : 2 ≤ (L3.attach.filter fun C => c3 C = σ 1 ∧ C.1 ⊆ Q).card := by
            have := hqt_col6 1 (by decide); rw [hw1] at this; exact this
          have hqt2 : 2 ≤ (L3.attach.filter fun C => c3 C = σ 2 ∧ C.1 ⊆ Q).card := by
            have := hqt_col6 2 (by decide); rw [hw2] at this; exact this
          have hqt3 : 2 ≤ (L3.attach.filter fun C => c3 C = σ 3 ∧ C.1 ⊆ Q).card := by
            have := hqt_col6 3 (by decide); rw [hw3'] at this; exact this
          have hc4eq : c0_7 = 4 := Fin.ext hp4
          have hqt4 : 1 ≤ (L3.attach.filter fun C => c3 C = σ 4 ∧ C.1 ⊆ Q).card := by
            rcases hA03 with hA0 | hA3'
            · exact card_pos.mpr ⟨A, mem_filter.mpr ⟨mem_attach _ _, hc4eq ▸ hAc, hsub_of_inter0 A.1 hA0⟩⟩
            · have hB0 : (B.1 ∩ P).card = 0 := by omega
              exact card_pos.mpr ⟨B, mem_filter.mpr ⟨mem_attach _ _, hc4eq ▸ hBc, hsub_of_inter0 B.1 hB0⟩⟩
          have hsum9 : 9 ≤ (L.filter fun b => 3 ≤ b.card ∧ b ⊆ Q).card := by
            rw [← hqt_total, Fin.sum_univ_seven]; omega
          omega
      have hex_mix : ∃ t : ↑L3, c3 t = σ c0_7 ∧ (t.1 ∩ P).Nonempty ∧ (t.1 ∩ Q).Nonempty := by
        rcases hmix_AB with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have hPQ_A : (A.1 ∩ P).card + (A.1 ∩ Q).card = 3 := by
            rw [← card_union_of_disjoint (hPQ_disj.mono inter_subset_right inter_subset_right),
                ← inter_union_distrib_left, hPQ_union, inter_univ, hA3]
          exact ⟨A, hAc, card_pos.mp (by omega), card_pos.mp (by omega)⟩
        · have hPQ_B : (B.1 ∩ P).card + (B.1 ∩ Q).card = 3 := by
            rw [← card_union_of_disjoint (hPQ_disj.mono inter_subset_right inter_subset_right),
                ← inter_union_distrib_left, hPQ_union, inter_univ, hB3]
          exact ⟨B, hBc, card_pos.mp (by omega), card_pos.mp (by omega)⟩
      obtain ⟨T, hTc, ⟨v, hvTP⟩, ⟨q, hqTQ⟩⟩ := hex_mix
      obtain ⟨hvT, hvP⟩ := mem_inter.mp hvTP
      obtain ⟨hqT, hqQ⟩ := mem_inter.mp hqTQ
      obtain ⟨i0, hi0, hvi0⟩ := (hslot_mem v).mp (mem_filter.mp hvP).2
      subst hvi0
      have hvSc0 : slotV i0 ∈ S (σ c0_7) := (hS (σ c0_7) (slotV i0)).mpr ⟨T, hTc, hvT⟩
      have hbit_c0 : bitAt (stateU (ks i0)) param = true := (hu_bit i0 hi0 c0_7).trans (decide_eq_true hvSc0)
      have hi_ok := allRange_spec 0 5 _ hall_i i0.1 (Nat.zero_le _) i0.2
      rw [fin5_match ks i0, hbit_c0] at hi_ok
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hi_ok
      have hS5_subP : S (σ 5) ⊆ P := by
        have h5c : (S (σ 5)).card = 3 := by rw [hScard]; simp [(hσ_lt5 5).not.mpr (by decide)]
        have hEq : S (σ 5) ∩ P = S (σ 5) := eq_of_subset_of_card_le inter_subset_left (by omega)
        exact hEq ▸ inter_subset_right
      have hS6_subP : S (σ 6) ⊆ P := by
        have h6c : (S (σ 6)).card = 3 := by rw [hScard]; simp [(hσ_lt5 6).not.mpr (by decide)]
        have hEq : S (σ 6) ∩ P = S (σ 6) := eq_of_subset_of_card_le inter_subset_left (by omega)
        exact hEq ▸ inter_subset_right
      have hq_notP : q ∉ P := disjoint_right.mp hPQ_disj hqQ
      obtain ⟨c1, c2, h12lt, hc1ne, hc2ne, hq1, hq2⟩ := q_two_big_colors_of_not_small L3 c3 S hc3 hS σ hσ_inj
        q (mem_filter.mp hqQ).2 c0_7 (Or.inr fun h => hq_notP (hS5_subP h)) (Or.inr fun h => hq_notP (hS6_subP h))
      have hb1 : bitAt (stateU (ks i0)) c1.1 = false := by
        have hc := allRange_spec 0 5 _ hi_ok.1 c1.1 (Nat.zero_le _) c1.2
        rw [if_neg hc1ne] at hc; simpa using hc
      have hb2 : bitAt (stateU (ks i0)) c2.1 = false := by
        have hc := allRange_spec 0 5 _ hi_ok.1 c2.1 (Nat.zero_le _) c2.2
        rw [if_neg hc2ne] at hc; simpa using hc
      exact h2hit_close i0 c1 c2 T.1 q hi0 h12lt hb1 hb2 T.2 hvT hqT hq1 hq2 hi_ok.2
    · -- Mode 2: w5 = 1, slot param in S_5 with no big color
      rw [hm] at hnon0; dsimp only at hnon0
      simp only [hval_w5, Bool.and_eq_true, nat_blt_eq_true, nat_beq_eq_true] at hnon0
      have hp5 : param < 5 := hnon0.1.1.1.1
      have hw5 : (S (σ 5) ∩ P).card = 1 := hnon0.1.1.1.2
      let i0 : Fin 5 := ⟨param, hp5⟩
      have hbit5 : bitAt (stateU (ks i0)) 5 = true := by
        have := hnon0.1.1.2; rwa [fin5_match ks i0] at this
      have hnobig : ∀ c : Fin 5, bitAt (stateU (ks i0)) c.1 = false := by
        intro c; have h := allRange_spec 0 5 _ hnon0.1.2 c.1 (Nat.zero_le _) c.2
        rw [fin5_match ks i0] at h; simpa using h
      have hi0 : stateDeg (ks i0) ≤ 2 := by
        by_contra hnot; rw [hu_dummy i0 hnot] at hbit5; exact Bool.false_ne_true hbit5
      have h5c : (S (σ 5)).card = 3 := by rw [hScard]; simp [(hσ_lt5 5).not.mpr (by decide)]
      obtain ⟨A5, hA5c, hA5eq⟩ := single_triple_of_card3 L3 h3_L3 c3 S hc3 hS (σ 5) h5c
      have hvA5 : slotV i0 ∈ A5.1 := hA5eq ▸ of_decide_eq_true ((hu_bit i0 hi0 5).symm.trans hbit5)
      have hQ2 : (S (σ 5) ∩ Q).card = 2 := by
        have := card_union_of_disjoint (s := S (σ 5) ∩ P) (t := S (σ 5) ∩ Q)
          (hPQ_disj.mono inter_subset_right inter_subset_right)
        rw [← inter_union_distrib_left, hPQ_union, inter_univ, h5c] at this; omega
      obtain ⟨q1, hq1, q2, hq2, hq12⟩ := one_lt_card.mp (by omega : 1 < (S (σ 5) ∩ Q).card)
      have hex_q : ∃ q ∈ S (σ 5) ∩ Q, q ∉ S (σ 6) := by
        by_cases h1 : q1 ∉ S (σ 6)
        · exact ⟨q1, hq1, h1⟩
        · push Not at h1
          by_cases h2 : q2 ∉ S (σ 6)
          · exact ⟨q2, hq2, h2⟩
          · push Not at h2
            have hsub : ({q1, q2} : Finset (Fin 13)) ⊆ S (σ 5) ∩ S (σ 6) := by
              intro x hx; simp only [mem_insert, mem_singleton] at hx
              rcases hx with rfl | rfl
              · exact mem_inter.mpr ⟨(mem_inter.mp hq1).1, h1⟩
              · exact mem_inter.mpr ⟨(mem_inter.mp hq2).1, h2⟩
            have h2le := card_le_card hsub; rw [card_pair hq12] at h2le; omega
      obtain ⟨q, hq5Q, hqnot6⟩ := hex_q
      obtain ⟨hq5, hqQ⟩ := mem_inter.mp hq5Q
      obtain ⟨c1, c2, h12lt, _, _, hqc1, hqc2⟩ := q_two_big_colors_of_not_small L3 c3 S hc3 hS σ hσ_inj
        q (mem_filter.mp hqQ).2 5 (Or.inl rfl) (Or.inr hqnot6)
      exact h2hit_close i0 c1 c2 A5.1 q hi0 h12lt (hnobig c1) (hnobig c2) A5.2 hvA5 (hA5eq ▸ hq5) hqc1 hqc2 hnon0.2
    · -- Mode 3: w5 = 2, w6 = 3, slot param in S_5 with no big color
      rw [hm] at hnon0; dsimp only at hnon0
      simp only [hval_w5, hval_w6, Bool.and_eq_true, nat_blt_eq_true, nat_beq_eq_true] at hnon0
      have hp5 : param < 5 := hnon0.1.1.1.1.1.1
      have hw5 : (S (σ 5) ∩ P).card = 2 := hnon0.1.1.1.1.1.2
      have hw6 : (S (σ 6) ∩ P).card = 3 := hnon0.1.1.1.1.2
      let i0 : Fin 5 := ⟨param, hp5⟩
      have hbit5 : bitAt (stateU (ks i0)) 5 = true := by
        have := hnon0.1.1.1.2; rwa [fin5_match ks i0] at this
      have hnobig : ∀ c : Fin 5, bitAt (stateU (ks i0)) c.1 = false := by
        intro c; have h := allRange_spec 0 5 _ hnon0.1.2 c.1 (Nat.zero_le _) c.2
        rw [fin5_match ks i0] at h; simpa using h
      have hi0 : stateDeg (ks i0) ≤ 2 := by
        by_contra hnot; rw [hu_dummy i0 hnot] at hbit5; exact Bool.false_ne_true hbit5
      have h5c : (S (σ 5)).card = 3 := by rw [hScard]; simp [(hσ_lt5 5).not.mpr (by decide)]
      obtain ⟨A5, hA5c, hA5eq⟩ := single_triple_of_card3 L3 h3_L3 c3 S hc3 hS (σ 5) h5c
      have hvA5 : slotV i0 ∈ A5.1 := hA5eq ▸ of_decide_eq_true ((hu_bit i0 hi0 5).symm.trans hbit5)
      have hQ1 : (S (σ 5) ∩ Q).card = 1 := by
        have := card_union_of_disjoint (s := S (σ 5) ∩ P) (t := S (σ 5) ∩ Q)
          (hPQ_disj.mono inter_subset_right inter_subset_right)
        rw [← inter_union_distrib_left, hPQ_union, inter_univ, h5c] at this; omega
      obtain ⟨q, hq5Q⟩ := card_pos.mp (by omega : 0 < (S (σ 5) ∩ Q).card)
      obtain ⟨hq5, hqQ⟩ := mem_inter.mp hq5Q
      have hS6_subP : S (σ 6) ⊆ P := by
        have h6c : (S (σ 6)).card = 3 := by rw [hScard]; simp [(hσ_lt5 6).not.mpr (by decide)]
        have hEq : S (σ 6) ∩ P = S (σ 6) := eq_of_subset_of_card_le inter_subset_left (by omega)
        exact hEq ▸ inter_subset_right
      have hqnot6 : q ∉ S (σ 6) := fun h => disjoint_right.mp hPQ_disj hqQ (hS6_subP h)
      obtain ⟨c1, c2, h12lt, _, _, hqc1, hqc2⟩ := q_two_big_colors_of_not_small L3 c3 S hc3 hS σ hσ_inj
        q (mem_filter.mp hqQ).2 5 (Or.inl rfl) (Or.inr hqnot6)
      exact h2hit_close i0 c1 c2 A5.1 q hi0 h12lt (hnobig c1) (hnobig c2) A5.2 hvA5 (hA5eq ▸ hq5) hqc1 hqc2 hnon0.2
    · -- Mode 4: w5 = 2, w6 = 2, slot param in S_5 with no big color
      rw [hm] at hnon0; dsimp only at hnon0
      simp only [hval_w5, hval_w6, Bool.and_eq_true, nat_blt_eq_true, nat_beq_eq_true] at hnon0
      have hp5 : param < 5 := hnon0.1.1.1.1.1.1.1
      have hw5 : (S (σ 5) ∩ P).card = 2 := hnon0.1.1.1.1.1.1.2
      let i0 : Fin 5 := ⟨param, hp5⟩
      have hbit5 : bitAt (stateU (ks i0)) 5 = true := by
        have := hnon0.1.1.1.1.2; rwa [fin5_match ks i0] at this
      have hnobig : ∀ c : Fin 5, bitAt (stateU (ks i0)) c.1 = false := by
        intro c; have h := allRange_spec 0 5 _ hnon0.1.1.2 c.1 (Nat.zero_le _) c.2
        rw [fin5_match ks i0] at h; simpa using h
      have hi0 : stateDeg (ks i0) ≤ 2 := by
        by_contra hnot; rw [hu_dummy i0 hnot] at hbit5; exact Bool.false_ne_true hbit5
      have h5c : (S (σ 5)).card = 3 := by rw [hScard]; simp [(hσ_lt5 5).not.mpr (by decide)]
      have h6c : (S (σ 6)).card = 3 := by rw [hScard]; simp [(hσ_lt5 6).not.mpr (by decide)]
      obtain ⟨A5, _, hA5eq⟩ := single_triple_of_card3 L3 h3_L3 c3 S hc3 hS (σ 5) h5c
      obtain ⟨A6, _, hA6eq⟩ := single_triple_of_card3 L3 h3_L3 c3 S hc3 hS (σ 6) h6c
      have hvA5 : slotV i0 ∈ A5.1 := hA5eq ▸ of_decide_eq_true ((hu_bit i0 hi0 5).symm.trans hbit5)
      have hQ1 : (S (σ 5) ∩ Q).card = 1 := by
        have := card_union_of_disjoint (s := S (σ 5) ∩ P) (t := S (σ 5) ∩ Q)
          (hPQ_disj.mono inter_subset_right inter_subset_right)
        rw [← inter_union_distrib_left, hPQ_union, inter_univ, h5c] at this; omega
      obtain ⟨q, hq5Q⟩ := card_pos.mp (by omega : 0 < (S (σ 5) ∩ Q).card)
      obtain ⟨hq5, hqQ⟩ := mem_inter.mp hq5Q
      by_cases hq6 : q ∈ S (σ 6)
      · obtain ⟨cb, hqcb⟩ := q_one_big_color L3 c3 S hc3 hS σ hσ_inj q (mem_filter.mp hqQ).2
        have hcb_ok := allRange_spec 0 5 _ hnon0.2 cb.1 (Nat.zero_le _) cb.2
        refine close_of_checkSched5 L hsize hlin hcov hb3 hMcore c3 S hc3 hS hScard σ hσ_inj hσ_lt5
          slotV ks hslot_mem hslot_inj hd_eq hu_bit
          (bonS (stateU (ks 0)) (stateU (ks 1)) (stateU (ks 2)) (stateU (ks 3)) (stateU (ks 4)) cb.1) ?_ _ hcb_ok
        intro i hi c _
        unfold bonS
        have hmatch : (match i.1 with | 0 => stateU (ks 0) | 1 => stateU (ks 1) | 2 => stateU (ks 2) | 3 => stateU (ks 3) | _ => stateU (ks 4)) = stateU (ks i) := by fin_cases i <;> rfl
        rw [hmatch]
        by_cases hb : ((bitAt (stateU (ks i)) 5 || bitAt (stateU (ks i)) 6) && Nat.beq c.1 cb.1) = true
        · rw [if_pos hb]
          simp only [Bool.and_eq_true, Bool.or_eq_true, nat_beq_eq_true] at hb
          have hceq : c = ⟨cb.1, by omega⟩ := Fin.ext hb.2
          rw [hceq]
          rcases hb.1 with hb5 | hb6
          · have hv5 : slotV i ∈ A5.1 := hA5eq ▸ of_decide_eq_true ((hu_bit i hi 5).symm.trans hb5)
            exact hit_ge_one_of_common_triple L _ (slotV i) q A5.1 A5.2 hv5 (hA5eq ▸ hq5) hqcb
          · have hv6 : slotV i ∈ A6.1 := hA6eq ▸ of_decide_eq_true ((hu_bit i hi 6).symm.trans hb6)
            exact hit_ge_one_of_common_triple L _ (slotV i) q A6.1 A6.2 hv6 (hA6eq ▸ hq6) hqcb
        · rw [if_neg hb]; exact Nat.zero_le _
      · obtain ⟨c1, c2, h12lt, _, _, hqc1, hqc2⟩ := q_two_big_colors_of_not_small L3 c3 S hc3 hS σ hσ_inj
          q (mem_filter.mp hqQ).2 5 (Or.inl rfl) (Or.inr hq6)
        exact h2hit_close i0 c1 c2 A5.1 q hi0 h12lt (hnobig c1) (hnobig c2) A5.2 hvA5 (hA5eq ▸ hq5) hqc1 hqc2 hnon0.1.2

end E19H1R1H1

theorem OMA.solution :
    OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1.H1 := by
  exact E19H1R1H1.h1_solution
