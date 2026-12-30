import OMAReductions.R_LonelyRunnerConjecture_lonely_runner_conjecture_R2_H3_R1_H1_R1_H4_R1_H3_R1_H2_R1

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/379832 (@para1lel, Boolean safety checks).
-- Credit: @Pampasgras (weighted union-bound reduction); @walterreade (split at M = 361); @huurou (credited by the distributed stub).
-- Mが362から400までの場合を8組に分け、各組で同じ重み付き区間を使う。
-- 累積長の差を計算し、対象の和に現れる重なりの長さの上界を得る。
-- 証明書の不等式はLeanカーネルで計算する。

namespace RunnerCertificate

private abbrev Pieces := List (Nat × Nat × Nat)

private def total (P : Pieces) : Nat :=
  (P.map fun p => p.2.2 * (p.2.1 - p.1)).sum

-- 周期区間との重なりを、両端点での累積長の差で上から抑える。
private def measureTo (t : Nat) : Nat :=
  5000000 * (t / 47500000) + min (t % 47500000) 5000000

private def piece (x y k : Nat) : Nat :=
  min y (k * 47500000 + 5000000) - max x (k * 47500000)

private theorem bound (x y b n : Nat) :
    ((List.range' b n).map (piece x y)).sum ≤ measureTo y - measureTo (max x (b * 47500000)) := by
  induction n generalizing b with
  | zero => simp
  | succ n ih =>
    rw [List.range'_succ, List.map_cons, List.sum_cons]
    apply Nat.le_trans (Nat.add_le_add_left (ih (b+1)) _)
    unfold piece measureTo
    omega

private theorem bound' (x y b n : Nat) :
    ((List.range' b n).map (piece x y)).sum ≤ measureTo y - measureTo x := by
  apply Nat.le_trans (bound x y b n)
  unfold measureTo
  omega



private def upto (t : Nat) : Nat :=
  let m := Nat.mod t 47500000
  Nat.add (Nat.mul 5000000 (Nat.div t 47500000)) (bif m.ble 5000000 then m else 5000000)

private def share (w x y h : Nat) : Nat :=
  let a := Nat.mul 19 w
  Nat.mul h (Nat.sub (upto (Nat.add (Nat.mul a y) 2500000)) (upto (Nat.add (Nat.mul a x) 2500000)))

private def partialSum (w : Nat) : List (Nat × Nat × Nat) → Nat
  | [] => 0
  | (x,y,h)::ps => Nat.add (share w x y h) (partialSum w ps)

private def testW (ps : List (Nat × Nat × Nat)) (total w : Nat) : Nat → Bool
  | 0 => true
  | n+1 => Nat.ble (100000 * partialSum w ps) (19999 * (19 * w * total)) && testW ps total (w+1) n

private theorem upto_eq (t : Nat) : upto t = measureTo t := by
  simp only [upto, measureTo, Bool.cond_eq_ite]
  change 5000000 * (t / 47500000) + (if (t % 47500000).ble 5000000 = true then t % 47500000 else 5000000) = _
  split <;> simp only [Nat.ble_eq] at * <;> omega

private theorem share_eq (w x y h : Nat) :
    share w x y h = h * (measureTo (19*w*y + 2500000) - measureTo (19*w*x + 2500000)) := by
  unfold share
  simp only [upto_eq]
  rfl

private def bad (w : Nat) (P : Pieces) : Nat :=
  (P.map fun p => p.2.2 * ((List.range' (w * p.1 / 2500000)
    (w * p.2.1 / 2500000 + 2 - w * p.1 / 2500000)).map fun k =>
      min (19 * w * p.2.1 + 2500000) ((19 * k + 2) * 2500000) -
        max (19 * w * p.1 + 2500000) (19 * k * 2500000)).sum).sum

private theorem bad_le (w : Nat) (P : Pieces) : bad w P ≤ partialSum w P := by
  induction P with
  | nil => exact Nat.le_refl 0
  | cons p ps ih =>
    rcases p with ⟨x, y, h⟩
    unfold bad at *
    rw [List.map_cons, List.sum_cons, partialSum, share_eq]
    have hp : (fun k : Nat =>
        min (19 * w * y + 2500000) ((19 * k + 2) * 2500000) -
          max (19 * w * x + 2500000) (19 * k * 2500000)) =
        piece (19 * w * x + 2500000) (19 * w * y + 2500000) := by
      funext k
      unfold piece
      have hscale : 19 * k * 2500000 = k * 47500000 := by
        rw [Nat.mul_comm 19 k, Nat.mul_assoc]
      simp only [Nat.add_mul, hscale]
    dsimp only [Prod.fst, Prod.snd]
    rw [hp]
    exact Nat.add_le_add (Nat.mul_le_mul_left h (bound' _ _ _ _)) ih

private theorem window (P : Pieces) (start n w : Nat)
    (h : testW P (total P) start n = true) (hstart : start ≤ w) (hend : w < start + n) :
    100000 * partialSum w P ≤ 19999 * (19 * w * total P) := by
  induction n generalizing start with
  | zero => omega
  | succ n ih =>
    simp only [testW, Bool.and_eq_true, Nat.ble_eq] at h
    by_cases hw : w = start
    · subst w
      exact h.1
    · exact ih (start + 1) h.2 (by omega) (by omega)

private theorem rangeBounds {start len w : Nat} (hw : w ∈ List.range' start len) :
    start ≤ w ∧ w < start + len := by
  rw [List.mem_range'] at hw
  obtain ⟨i, hi, rfl⟩ := hw
  omega

-- 同じ区間に対する安全性判定を、組内で共通の速度範囲にまとめる。
private def checkPieceVs (x y : Nat) : Nat → Nat → Bool
  | _, 0 => true
  | v, n + 1 =>
    let q := v * x / 2500000
    (Nat.ble ((19 * q + 1) * 2500000) (19 * v * x) &&
      Nat.ble (19 * v * y) ((19 * q + 18) * 2500000)) &&
      checkPieceVs x y (v + 1) n

private theorem checkPieceVs_sound (x y : Nat) : ∀ (n start : Nat),
    checkPieceVs x y start n = true → ∀ v, start ≤ v → v < start + n →
    (19 * (v * x / 2500000) + 1) * 2500000 ≤ 19 * v * x ∧
      19 * v * y ≤ (19 * (v * x / 2500000) + 18) * 2500000
  | 0, _, _, _, _, h => by omega
  | n + 1, start, h, v, hlo, hhi => by
    simp only [checkPieceVs, Bool.and_eq_true, Nat.ble_eq] at h
    by_cases hv : v = start
    · subst v
      exact h.1
    · exact checkPieceVs_sound x y n (start + 1) h.2 v (by omega) (by omega)

private def checkPieces (start n : Nat) : Pieces → Bool
  | [] => true
  | p :: ps => (Nat.blt p.1 p.2.1 && checkPieceVs p.1 p.2.1 start n) && checkPieces start n ps

private theorem checkPieces_sound (start n : Nat) : ∀ P : Pieces,
    checkPieces start n P = true → ∀ p ∈ P, p.1 < p.2.1 ∧
    (∀ v, start ≤ v → v < start + n →
      (19 * (v * p.1 / 2500000) + 1) * 2500000 ≤ 19 * v * p.1 ∧
        19 * v * p.2.1 ≤ (19 * (v * p.1 / 2500000) + 18) * 2500000)
  | [], _, _, hp => by simp at hp
  | p :: ps, h, q, hq => by
    simp only [checkPieces, Bool.and_eq_true, Nat.blt_eq] at h
    rcases List.mem_cons.mp hq with rfl | hq'
    · exact ⟨h.1.1, checkPieceVs_sound q.1 q.2.1 n start h.1.2⟩
    · exact checkPieces_sound start n ps h.2 q hq'

private def tail (W : Nat) (P : Pieces) : Nat :=
  (P.map fun p => p.2.2 * min (361 * (W + 1) * (p.2.1 - p.1))
      (38 * (W + 1) * (p.2.1 - p.1) + 42 * 2500000)).sum

private def Target (M : Nat) : Prop :=
    ∃ (Q W an ad bn bd : Nat) (P : List (Nat × Nat × Nat)),
        0 < Q ∧ 1023 ≤ W ∧ 0 < ad ∧ 0 < bd ∧ bn * ad ≤ an * bd ∧ 4 * an * bd + bn * ad < ad * bd ∧
        0 < (P.map fun p => p.2.2 * (p.2.1 - p.1)).sum ∧
        (∀ p ∈ P, p.1 < p.2.1 ∧ ∀ v ∈ List.range' (M - 6) 13,
          (19 * (v * p.1 / Q) + 1) * Q ≤ 19 * v * p.1 ∧ 19 * v * p.2.1 ≤ (19 * (v * p.1 / Q) + 18) * Q) ∧
        (∀ w ∈ List.range' 1 W,
          ad * (P.map fun p => p.2.2 * ((List.range' (w * p.1 / Q) (w * p.2.1 / Q + 2 - w * p.1 / Q)).map
              fun k => min (19 * w * p.2.1 + Q) ((19 * k + 2) * Q) - max (19 * w * p.1 + Q) (19 * k * Q)).sum).sum
            ≤ an * (19 * w * (P.map fun p => p.2.2 * (p.2.1 - p.1)).sum)) ∧
        (∀ w ∈ List.range' 1024 (W - 1023),
          bd * (P.map fun p => p.2.2 * ((List.range' (w * p.1 / Q) (w * p.2.1 / Q + 2 - w * p.1 / Q)).map
              fun k => min (19 * w * p.2.1 + Q) ((19 * k + 2) * Q) - max (19 * w * p.1 + Q) (19 * k * Q)).sum).sum
            ≤ bn * (19 * w * (P.map fun p => p.2.2 * (p.2.1 - p.1)).sum)) ∧
        bd * (P.map fun p => p.2.2 * min (361 * (W + 1) * (p.2.1 - p.1))
            (38 * (W + 1) * (p.2.1 - p.1) + 42 * Q)).sum
          ≤ bn * (361 * (W + 1) * (P.map fun p => p.2.2 * (p.2.1 - p.1)).sum)

private theorem assemble {M W start n : Nat} {P : Pieces}
    (hW : 1023 ≤ W) (hpos : 0 < total P)
    (hp : checkPieces start n P = true)
    (hstart : start ≤ M - 6) (hend : M - 6 + 13 ≤ start + n)
    (hw : ∀ w : Nat, 1 ≤ w → w < 1 + W →
      100000 * partialSum w P ≤ 19999 * (19 * w * total P))
    (htail : 100000 * tail W P ≤ 19999 * (361 * (W + 1) * total P)) :
    Target M := by
  refine ⟨2500000, W, 19999, 100000, 19999, 100000, P, by decide, hW,
    by decide, by decide, by decide, by decide, hpos, ?_, ?_, ?_, htail⟩
  · intro p hm
    obtain ⟨hxy, hv⟩ := checkPieces_sound start n P hp p hm
    refine ⟨hxy, fun v hmem => hv v (by have := rangeBounds hmem; omega)
      (by have := rangeBounds hmem; omega)⟩
  · intro w hmem
    obtain ⟨h1, h2⟩ := rangeBounds hmem
    exact Nat.le_trans (Nat.mul_le_mul_left _ (bad_le w P)) (hw w h1 h2)
  · intro w hmem
    obtain ⟨h1, h2⟩ := rangeBounds hmem
    exact Nat.le_trans (Nat.mul_le_mul_left _ (bad_le w P)) (hw w (by omega) (by omega))

private def ps0 : Pieces :=
  [(627108, 628022, 9183),
  (829196, 830638, 9670),
  (496282, 496830, 30614),
  (1206555, 1207495, 17551),
  (489488, 489827, 41131),
  (499007, 499634, 40536),
  (1213293, 1214518, 32355),
  (1005955, 1006401, 27421),
  (1210032, 1211116, 30530),
  (77617, 80291, 5381),
  (507310, 507773, 42251),
  (615221, 615877, 19198),
  (98685, 100452, 15015),
  (628860, 629724, 22811),
  (133797, 134054, 46927),
  (492269, 492690, 28673),
  (91662, 93732, 12808),
  (635843, 636499, 28091),
  (817924, 818959, 28702),
  (845340, 846420, 27709),
  (1223472, 1225121, 6533),
  (616888, 617607, 23254),
  (84640, 87011, 13735),
  (850089, 850995, 28227),
  (623663, 624630, 13842)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws0_0 : testW ps0 (total ps0) 1 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws0_1 : testW ps0 (total ps0) 193 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws0_2 : testW ps0 (total ps0) 385 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws0_3 : testW ps0 (total ps0) 577 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws0_4 : testW ps0 (total ps0) 769 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws0_5 : testW ps0 (total ps0) 961 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws0_6 : testW ps0 (total ps0) 1153 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws0_7 : testW ps0 (total ps0) 1345 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws0_8 : testW ps0 (total ps0) 1537 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws0_9 : testW ps0 (total ps0) 1729 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws0_10 : testW ps0 (total ps0) 1921 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws0_11 : testW ps0 (total ps0) 2113 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws0_12 : testW ps0 (total ps0) 2305 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws0_13 : testW ps0 (total ps0) 2497 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws0_14 : testW ps0 (total ps0) 2689 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws0_15 : testW ps0 (total ps0) 2881 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws0_16 : testW ps0 (total ps0) 3073 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws0_17 : testW ps0 (total ps0) 3265 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws0_18 : testW ps0 (total ps0) 3457 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws0_19 : testW ps0 (total ps0) 3649 46 = true := by
  decide +kernel

private theorem weights0 (w : Nat) (hw₁ : 1 ≤ w) (hw₂ : w < 1 + 3694) :
    100000 * partialSum w ps0 ≤ 19999 * (19 * w * total ps0) := by
  by_cases hsplit : w < 1921
  · by_cases hsplit : w < 961
    · by_cases hsplit : w < 385
      · by_cases hsplit : w < 193
        · exact window ps0 1 192 w ws0_0 (by omega) (by omega)
        · exact window ps0 193 192 w ws0_1 (by omega) (by omega)
      · by_cases hsplit : w < 577
        · exact window ps0 385 192 w ws0_2 (by omega) (by omega)
        · by_cases hsplit : w < 769
          · exact window ps0 577 192 w ws0_3 (by omega) (by omega)
          · exact window ps0 769 192 w ws0_4 (by omega) (by omega)
    · by_cases hsplit : w < 1345
      · by_cases hsplit : w < 1153
        · exact window ps0 961 192 w ws0_5 (by omega) (by omega)
        · exact window ps0 1153 192 w ws0_6 (by omega) (by omega)
      · by_cases hsplit : w < 1537
        · exact window ps0 1345 192 w ws0_7 (by omega) (by omega)
        · by_cases hsplit : w < 1729
          · exact window ps0 1537 192 w ws0_8 (by omega) (by omega)
          · exact window ps0 1729 192 w ws0_9 (by omega) (by omega)
  · by_cases hsplit : w < 2881
    · by_cases hsplit : w < 2305
      · by_cases hsplit : w < 2113
        · exact window ps0 1921 192 w ws0_10 (by omega) (by omega)
        · exact window ps0 2113 192 w ws0_11 (by omega) (by omega)
      · by_cases hsplit : w < 2497
        · exact window ps0 2305 192 w ws0_12 (by omega) (by omega)
        · by_cases hsplit : w < 2689
          · exact window ps0 2497 192 w ws0_13 (by omega) (by omega)
          · exact window ps0 2689 192 w ws0_14 (by omega) (by omega)
    · by_cases hsplit : w < 3265
      · by_cases hsplit : w < 3073
        · exact window ps0 2881 192 w ws0_15 (by omega) (by omega)
        · exact window ps0 3073 192 w ws0_16 (by omega) (by omega)
      · by_cases hsplit : w < 3457
        · exact window ps0 3265 192 w ws0_17 (by omega) (by omega)
        · by_cases hsplit : w < 3649
          · exact window ps0 3457 192 w ws0_18 (by omega) (by omega)
          · exact window ps0 3649 46 w ws0_19 (by omega) (by omega)

private theorem group0 {M : Nat} (hlo : 362 ≤ M) (hhi : M ≤ 366) : Target M := by
  have hpieces : checkPieces 356 17 ps0 = true := by decide +kernel
  refine assemble (W := 3694) (by decide) (by decide +kernel) hpieces ?_ ?_ weights0 ?_
  · omega
  · omega
  · decide +kernel

private def ps1 : Pieces :=
  [(612053, 612585, 10162),
  (497697, 498250, 30126),
  (845240, 846315, 15950),
  (815999, 816810, 25341),
  (69617, 72595, 15016),
  (813685, 814553, 18966),
  (997691, 998260, 27969),
  (833696, 835194, 12068),
  (620351, 621183, 28417),
  (489629, 489968, 54826),
  (1203808, 1204621, 8649),
  (613685, 614277, 25018),
  (507210, 507669, 28063),
  (1207246, 1208200, 40797),
  (1223755, 1225397, 16109),
  (1008651, 1009006, 64521),
  (818170, 819196, 14378),
  (625362, 626315, 14179),
  (1210457, 1211546, 22270),
  (76542, 79226, 13356),
  (97318, 99120, 10786),
  (827018, 828365, 9659),
  (992310, 992790, 27195),
  (131944, 132276, 90841),
  (627085, 627990, 17875)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws1_0 : testW ps1 (total ps1) 1 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws1_1 : testW ps1 (total ps1) 193 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws1_2 : testW ps1 (total ps1) 385 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws1_3 : testW ps1 (total ps1) 577 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws1_4 : testW ps1 (total ps1) 769 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws1_5 : testW ps1 (total ps1) 961 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws1_6 : testW ps1 (total ps1) 1153 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws1_7 : testW ps1 (total ps1) 1345 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws1_8 : testW ps1 (total ps1) 1537 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws1_9 : testW ps1 (total ps1) 1729 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws1_10 : testW ps1 (total ps1) 1921 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws1_11 : testW ps1 (total ps1) 2113 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws1_12 : testW ps1 (total ps1) 2305 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws1_13 : testW ps1 (total ps1) 2497 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws1_14 : testW ps1 (total ps1) 2689 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws1_15 : testW ps1 (total ps1) 2881 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws1_16 : testW ps1 (total ps1) 3073 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws1_17 : testW ps1 (total ps1) 3265 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws1_18 : testW ps1 (total ps1) 3457 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws1_19 : testW ps1 (total ps1) 3649 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws1_20 : testW ps1 (total ps1) 3841 102 = true := by
  decide +kernel

private theorem weights1 (w : Nat) (hw₁ : 1 ≤ w) (hw₂ : w < 1 + 3942) :
    100000 * partialSum w ps1 ≤ 19999 * (19 * w * total ps1) := by
  by_cases hsplit : w < 1921
  · by_cases hsplit : w < 961
    · by_cases hsplit : w < 385
      · by_cases hsplit : w < 193
        · exact window ps1 1 192 w ws1_0 (by omega) (by omega)
        · exact window ps1 193 192 w ws1_1 (by omega) (by omega)
      · by_cases hsplit : w < 577
        · exact window ps1 385 192 w ws1_2 (by omega) (by omega)
        · by_cases hsplit : w < 769
          · exact window ps1 577 192 w ws1_3 (by omega) (by omega)
          · exact window ps1 769 192 w ws1_4 (by omega) (by omega)
    · by_cases hsplit : w < 1345
      · by_cases hsplit : w < 1153
        · exact window ps1 961 192 w ws1_5 (by omega) (by omega)
        · exact window ps1 1153 192 w ws1_6 (by omega) (by omega)
      · by_cases hsplit : w < 1537
        · exact window ps1 1345 192 w ws1_7 (by omega) (by omega)
        · by_cases hsplit : w < 1729
          · exact window ps1 1537 192 w ws1_8 (by omega) (by omega)
          · exact window ps1 1729 192 w ws1_9 (by omega) (by omega)
  · by_cases hsplit : w < 2881
    · by_cases hsplit : w < 2305
      · by_cases hsplit : w < 2113
        · exact window ps1 1921 192 w ws1_10 (by omega) (by omega)
        · exact window ps1 2113 192 w ws1_11 (by omega) (by omega)
      · by_cases hsplit : w < 2497
        · exact window ps1 2305 192 w ws1_12 (by omega) (by omega)
        · by_cases hsplit : w < 2689
          · exact window ps1 2497 192 w ws1_13 (by omega) (by omega)
          · exact window ps1 2689 192 w ws1_14 (by omega) (by omega)
    · by_cases hsplit : w < 3457
      · by_cases hsplit : w < 3073
        · exact window ps1 2881 192 w ws1_15 (by omega) (by omega)
        · by_cases hsplit : w < 3265
          · exact window ps1 3073 192 w ws1_16 (by omega) (by omega)
          · exact window ps1 3265 192 w ws1_17 (by omega) (by omega)
      · by_cases hsplit : w < 3649
        · exact window ps1 3457 192 w ws1_18 (by omega) (by omega)
        · by_cases hsplit : w < 3841
          · exact window ps1 3649 192 w ws1_19 (by omega) (by omega)
          · exact window ps1 3841 102 w ws1_20 (by omega) (by omega)

private theorem group1 {M : Nat} (hlo : 367 ≤ M) (hhi : M ≤ 371) : Target M := by
  have hpieces : checkPieces 361 17 ps1 = true := by decide +kernel
  refine assemble (W := 3942) (by decide) (by decide +kernel) hpieces ?_ ?_ weights1 ?_
  · omega
  · omega
  · decide +kernel

private def ps2 : Pieces :=
  [(612189, 612720, 7674),
  (818408, 819312, 2563),
  (1003067, 1003591, 20206),
  (489767, 490104, 20711),
  (1211078, 1212175, 16109),
  (613804, 614394, 34345),
  (507113, 507568, 48614),
  (838234, 839549, 9554),
  (102819, 104367, 4291),
  (95988, 97823, 8747),
  (1214257, 1215487, 27071),
  (1001721, 1002291, 26707),
  (816136, 817080, 38453),
  (357498, 357741, 27225),
  (1204533, 1205363, 30359),
  (89158, 91278, 3615),
  (620400, 621225, 30367),
  (995109, 995578, 5422),
  (618768, 619532, 39254),
  (845046, 846111, 25030),
  (82327, 84734, 13928),
  (992412, 992887, 42864),
  (632152, 632898, 26900),
  (75497, 78189, 13416),
  (1207695, 1208656, 24738),
  (501712, 502297, 28383),
  (813994, 814859, 25622)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws2_0 : testW ps2 (total ps2) 1 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws2_1 : testW ps2 (total ps2) 193 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws2_2 : testW ps2 (total ps2) 385 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws2_3 : testW ps2 (total ps2) 577 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws2_4 : testW ps2 (total ps2) 769 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws2_5 : testW ps2 (total ps2) 961 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws2_6 : testW ps2 (total ps2) 1153 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws2_7 : testW ps2 (total ps2) 1345 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws2_8 : testW ps2 (total ps2) 1537 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws2_9 : testW ps2 (total ps2) 1729 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws2_10 : testW ps2 (total ps2) 1921 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws2_11 : testW ps2 (total ps2) 2113 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws2_12 : testW ps2 (total ps2) 2305 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws2_13 : testW ps2 (total ps2) 2497 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws2_14 : testW ps2 (total ps2) 2689 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws2_15 : testW ps2 (total ps2) 2881 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws2_16 : testW ps2 (total ps2) 3073 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws2_17 : testW ps2 (total ps2) 3265 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws2_18 : testW ps2 (total ps2) 3457 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws2_19 : testW ps2 (total ps2) 3649 46 = true := by
  decide +kernel

private theorem weights2 (w : Nat) (hw₁ : 1 ≤ w) (hw₂ : w < 1 + 3694) :
    100000 * partialSum w ps2 ≤ 19999 * (19 * w * total ps2) := by
  by_cases hsplit : w < 1921
  · by_cases hsplit : w < 961
    · by_cases hsplit : w < 385
      · by_cases hsplit : w < 193
        · exact window ps2 1 192 w ws2_0 (by omega) (by omega)
        · exact window ps2 193 192 w ws2_1 (by omega) (by omega)
      · by_cases hsplit : w < 577
        · exact window ps2 385 192 w ws2_2 (by omega) (by omega)
        · by_cases hsplit : w < 769
          · exact window ps2 577 192 w ws2_3 (by omega) (by omega)
          · exact window ps2 769 192 w ws2_4 (by omega) (by omega)
    · by_cases hsplit : w < 1345
      · by_cases hsplit : w < 1153
        · exact window ps2 961 192 w ws2_5 (by omega) (by omega)
        · exact window ps2 1153 192 w ws2_6 (by omega) (by omega)
      · by_cases hsplit : w < 1537
        · exact window ps2 1345 192 w ws2_7 (by omega) (by omega)
        · by_cases hsplit : w < 1729
          · exact window ps2 1537 192 w ws2_8 (by omega) (by omega)
          · exact window ps2 1729 192 w ws2_9 (by omega) (by omega)
  · by_cases hsplit : w < 2881
    · by_cases hsplit : w < 2305
      · by_cases hsplit : w < 2113
        · exact window ps2 1921 192 w ws2_10 (by omega) (by omega)
        · exact window ps2 2113 192 w ws2_11 (by omega) (by omega)
      · by_cases hsplit : w < 2497
        · exact window ps2 2305 192 w ws2_12 (by omega) (by omega)
        · by_cases hsplit : w < 2689
          · exact window ps2 2497 192 w ws2_13 (by omega) (by omega)
          · exact window ps2 2689 192 w ws2_14 (by omega) (by omega)
    · by_cases hsplit : w < 3265
      · by_cases hsplit : w < 3073
        · exact window ps2 2881 192 w ws2_15 (by omega) (by omega)
        · exact window ps2 3073 192 w ws2_16 (by omega) (by omega)
      · by_cases hsplit : w < 3457
        · exact window ps2 3265 192 w ws2_17 (by omega) (by omega)
        · by_cases hsplit : w < 3649
          · exact window ps2 3457 192 w ws2_18 (by omega) (by omega)
          · exact window ps2 3649 46 w ws2_19 (by omega) (by omega)

private theorem group2 {M : Nat} (hlo : 372 ≤ M) (hhi : M ≤ 376) : Target M := by
  have hpieces : checkPieces 366 17 ps2 = true := by decide +kernel
  refine assemble (W := 3694) (by decide) (by decide +kernel) hpieces ?_ ?_ weights2 ?_
  · omega
  · omega
  · decide +kernel

private def ps3 : Pieces :=
  [(1009711, 1010021, 24740),
  (992511, 992982, 13851),
  (844857, 845913, 22154),
  (101433, 103019, 16619),
  (818524, 819538, 16202),
  (635379, 636021, 17705),
  (81218, 83639, 17615),
  (816404, 817341, 17370),
  (360351, 360547, 32411),
  (1208351, 1209323, 10536),
  (1205005, 1205844, 17603),
  (1211481, 1212583, 29995),
  (489900, 490237, 49953),
  (1237388, 1239537, 2679),
  (637082, 637678, 26267),
  (499046, 499649, 37913),
  (820754, 821747, 7596),
  (507018, 507469, 31197),
  (620496, 621305, 6893),
  (625354, 626274, 26361),
  (630380, 631167, 22681),
  (94695, 96559, 16629),
  (814294, 815009, 18896),
  (985984, 986315, 22177),
  (805537, 806097, 12183),
  (493849, 494300, 54770),
  (617225, 617925, 27917),
  (1214811, 1216044, 29341),
  (838155, 839453, 12345)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws3_0 : testW ps3 (total ps3) 1 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws3_1 : testW ps3 (total ps3) 193 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws3_2 : testW ps3 (total ps3) 385 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws3_3 : testW ps3 (total ps3) 577 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws3_4 : testW ps3 (total ps3) 769 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws3_5 : testW ps3 (total ps3) 961 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws3_6 : testW ps3 (total ps3) 1153 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws3_7 : testW ps3 (total ps3) 1345 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws3_8 : testW ps3 (total ps3) 1537 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws3_9 : testW ps3 (total ps3) 1729 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws3_10 : testW ps3 (total ps3) 1921 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws3_11 : testW ps3 (total ps3) 2113 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws3_12 : testW ps3 (total ps3) 2305 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws3_13 : testW ps3 (total ps3) 2497 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws3_14 : testW ps3 (total ps3) 2689 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws3_15 : testW ps3 (total ps3) 2881 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws3_16 : testW ps3 (total ps3) 3073 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws3_17 : testW ps3 (total ps3) 3265 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws3_18 : testW ps3 (total ps3) 3457 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws3_19 : testW ps3 (total ps3) 3649 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws3_20 : testW ps3 (total ps3) 3841 101 = true := by
  decide +kernel

private theorem weights3 (w : Nat) (hw₁ : 1 ≤ w) (hw₂ : w < 1 + 3941) :
    100000 * partialSum w ps3 ≤ 19999 * (19 * w * total ps3) := by
  by_cases hsplit : w < 1921
  · by_cases hsplit : w < 961
    · by_cases hsplit : w < 385
      · by_cases hsplit : w < 193
        · exact window ps3 1 192 w ws3_0 (by omega) (by omega)
        · exact window ps3 193 192 w ws3_1 (by omega) (by omega)
      · by_cases hsplit : w < 577
        · exact window ps3 385 192 w ws3_2 (by omega) (by omega)
        · by_cases hsplit : w < 769
          · exact window ps3 577 192 w ws3_3 (by omega) (by omega)
          · exact window ps3 769 192 w ws3_4 (by omega) (by omega)
    · by_cases hsplit : w < 1345
      · by_cases hsplit : w < 1153
        · exact window ps3 961 192 w ws3_5 (by omega) (by omega)
        · exact window ps3 1153 192 w ws3_6 (by omega) (by omega)
      · by_cases hsplit : w < 1537
        · exact window ps3 1345 192 w ws3_7 (by omega) (by omega)
        · by_cases hsplit : w < 1729
          · exact window ps3 1537 192 w ws3_8 (by omega) (by omega)
          · exact window ps3 1729 192 w ws3_9 (by omega) (by omega)
  · by_cases hsplit : w < 2881
    · by_cases hsplit : w < 2305
      · by_cases hsplit : w < 2113
        · exact window ps3 1921 192 w ws3_10 (by omega) (by omega)
        · exact window ps3 2113 192 w ws3_11 (by omega) (by omega)
      · by_cases hsplit : w < 2497
        · exact window ps3 2305 192 w ws3_12 (by omega) (by omega)
        · by_cases hsplit : w < 2689
          · exact window ps3 2497 192 w ws3_13 (by omega) (by omega)
          · exact window ps3 2689 192 w ws3_14 (by omega) (by omega)
    · by_cases hsplit : w < 3457
      · by_cases hsplit : w < 3073
        · exact window ps3 2881 192 w ws3_15 (by omega) (by omega)
        · by_cases hsplit : w < 3265
          · exact window ps3 3073 192 w ws3_16 (by omega) (by omega)
          · exact window ps3 3265 192 w ws3_17 (by omega) (by omega)
      · by_cases hsplit : w < 3649
        · exact window ps3 3457 192 w ws3_18 (by omega) (by omega)
        · by_cases hsplit : w < 3841
          · exact window ps3 3649 192 w ws3_19 (by omega) (by omega)
          · exact window ps3 3841 101 w ws3_20 (by omega) (by omega)

private theorem group3 {M : Nat} (hlo : 377 ≤ M) (hhi : M ≤ 381) : Target M := by
  have hpieces : checkPieces 371 17 ps3 = true := by decide +kernel
  refine assemble (W := 3941) (by decide) (by decide +kernel) hpieces ?_ ?_ weights3 ?_
  · omega
  · omega
  · decide +kernel

private def ps4 : Pieces :=
  [(1208777, 1209756, 19595),
  (633593, 634278, 10590),
  (508263, 508681, 11184),
  (1215171, 1216405, 10727),
  (1212071, 1213178, 36545),
  (1221565, 1223054, 2738),
  (73489, 76194, 2113),
  (93436, 95327, 13072),
  (628655, 629481, 35649),
  (992608, 993074, 43328),
  (133329, 133592, 66482),
  (1218448, 1219810, 9029),
  (844765, 845816, 19318),
  (100084, 101705, 20064),
  (506926, 507373, 34170),
  (499058, 499653, 58156),
  (855787, 856440, 12429),
  (820851, 821932, 10156),
  (490030, 490367, 72831),
  (846909, 847878, 24221),
  (80138, 82572, 15219),
  (814440, 815300, 24710),
  (1202383, 1203107, 14849),
  (615722, 616361, 17175),
  (818751, 819757, 15786),
  (620542, 621345, 18459),
  (626997, 627867, 24286)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws4_0 : testW ps4 (total ps4) 1 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws4_1 : testW ps4 (total ps4) 193 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws4_2 : testW ps4 (total ps4) 385 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws4_3 : testW ps4 (total ps4) 577 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws4_4 : testW ps4 (total ps4) 769 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws4_5 : testW ps4 (total ps4) 961 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws4_6 : testW ps4 (total ps4) 1153 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws4_7 : testW ps4 (total ps4) 1345 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws4_8 : testW ps4 (total ps4) 1537 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws4_9 : testW ps4 (total ps4) 1729 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws4_10 : testW ps4 (total ps4) 1921 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws4_11 : testW ps4 (total ps4) 2113 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws4_12 : testW ps4 (total ps4) 2305 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws4_13 : testW ps4 (total ps4) 2497 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws4_14 : testW ps4 (total ps4) 2689 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws4_15 : testW ps4 (total ps4) 2881 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws4_16 : testW ps4 (total ps4) 3073 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws4_17 : testW ps4 (total ps4) 3265 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws4_18 : testW ps4 (total ps4) 3457 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws4_19 : testW ps4 (total ps4) 3649 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws4_20 : testW ps4 (total ps4) 3841 104 = true := by
  decide +kernel

private theorem weights4 (w : Nat) (hw₁ : 1 ≤ w) (hw₂ : w < 1 + 3944) :
    100000 * partialSum w ps4 ≤ 19999 * (19 * w * total ps4) := by
  by_cases hsplit : w < 1921
  · by_cases hsplit : w < 961
    · by_cases hsplit : w < 385
      · by_cases hsplit : w < 193
        · exact window ps4 1 192 w ws4_0 (by omega) (by omega)
        · exact window ps4 193 192 w ws4_1 (by omega) (by omega)
      · by_cases hsplit : w < 577
        · exact window ps4 385 192 w ws4_2 (by omega) (by omega)
        · by_cases hsplit : w < 769
          · exact window ps4 577 192 w ws4_3 (by omega) (by omega)
          · exact window ps4 769 192 w ws4_4 (by omega) (by omega)
    · by_cases hsplit : w < 1345
      · by_cases hsplit : w < 1153
        · exact window ps4 961 192 w ws4_5 (by omega) (by omega)
        · exact window ps4 1153 192 w ws4_6 (by omega) (by omega)
      · by_cases hsplit : w < 1537
        · exact window ps4 1345 192 w ws4_7 (by omega) (by omega)
        · by_cases hsplit : w < 1729
          · exact window ps4 1537 192 w ws4_8 (by omega) (by omega)
          · exact window ps4 1729 192 w ws4_9 (by omega) (by omega)
  · by_cases hsplit : w < 2881
    · by_cases hsplit : w < 2305
      · by_cases hsplit : w < 2113
        · exact window ps4 1921 192 w ws4_10 (by omega) (by omega)
        · exact window ps4 2113 192 w ws4_11 (by omega) (by omega)
      · by_cases hsplit : w < 2497
        · exact window ps4 2305 192 w ws4_12 (by omega) (by omega)
        · by_cases hsplit : w < 2689
          · exact window ps4 2497 192 w ws4_13 (by omega) (by omega)
          · exact window ps4 2689 192 w ws4_14 (by omega) (by omega)
    · by_cases hsplit : w < 3457
      · by_cases hsplit : w < 3073
        · exact window ps4 2881 192 w ws4_15 (by omega) (by omega)
        · by_cases hsplit : w < 3265
          · exact window ps4 3073 192 w ws4_16 (by omega) (by omega)
          · exact window ps4 3265 192 w ws4_17 (by omega) (by omega)
      · by_cases hsplit : w < 3649
        · exact window ps4 3457 192 w ws4_18 (by omega) (by omega)
        · by_cases hsplit : w < 3841
          · exact window ps4 3649 192 w ws4_19 (by omega) (by omega)
          · exact window ps4 3841 104 w ws4_20 (by omega) (by omega)

private theorem group4 {M : Nat} (hlo : 382 ≤ M) (hhi : M ≤ 386) : Target M := by
  have hpieces : checkPieces 376 17 ps4 = true := by decide +kernel
  refine assemble (W := 3944) (by decide) (by decide +kernel) hpieces ?_ ?_ weights4 ?_
  · omega
  · omega
  · decide +kernel

private def ps5 : Pieces :=
  [(499070, 499658, 34973),
  (1203103, 1203844, 22677),
  (506836, 507280, 26101),
  (1225080, 1226688, 9085),
  (65963, 68938, 14345),
  (846803, 847768, 9515),
  (85648, 87829, 16991),
  (1215697, 1216933, 18185),
  (823118, 824262, 4617),
  (848908, 849794, 28689),
  (814727, 815583, 17263),
  (1001654, 1002204, 29205),
  (620587, 621383, 32607),
  (631854, 632578, 35969),
  (508156, 508571, 17225),
  (92209, 94127, 10567),
  (1209400, 1210388, 23700),
  (625343, 626249, 20112),
  (818972, 819864, 12765),
  (495258, 495740, 32098),
  (1212454, 1213565, 20427),
  (992702, 993164, 63126),
  (844586, 845627, 16074),
  (821040, 822110, 16094),
  (617460, 618146, 22117),
  (131579, 131910, 45927)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws5_0 : testW ps5 (total ps5) 1 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws5_1 : testW ps5 (total ps5) 193 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws5_2 : testW ps5 (total ps5) 385 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws5_3 : testW ps5 (total ps5) 577 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws5_4 : testW ps5 (total ps5) 769 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws5_5 : testW ps5 (total ps5) 961 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws5_6 : testW ps5 (total ps5) 1153 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws5_7 : testW ps5 (total ps5) 1345 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws5_8 : testW ps5 (total ps5) 1537 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws5_9 : testW ps5 (total ps5) 1729 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws5_10 : testW ps5 (total ps5) 1921 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws5_11 : testW ps5 (total ps5) 2113 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws5_12 : testW ps5 (total ps5) 2305 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws5_13 : testW ps5 (total ps5) 2497 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws5_14 : testW ps5 (total ps5) 2689 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws5_15 : testW ps5 (total ps5) 2881 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws5_16 : testW ps5 (total ps5) 3073 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws5_17 : testW ps5 (total ps5) 3265 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws5_18 : testW ps5 (total ps5) 3457 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws5_19 : testW ps5 (total ps5) 3649 35 = true := by
  decide +kernel

private theorem weights5 (w : Nat) (hw₁ : 1 ≤ w) (hw₂ : w < 1 + 3683) :
    100000 * partialSum w ps5 ≤ 19999 * (19 * w * total ps5) := by
  by_cases hsplit : w < 1921
  · by_cases hsplit : w < 961
    · by_cases hsplit : w < 385
      · by_cases hsplit : w < 193
        · exact window ps5 1 192 w ws5_0 (by omega) (by omega)
        · exact window ps5 193 192 w ws5_1 (by omega) (by omega)
      · by_cases hsplit : w < 577
        · exact window ps5 385 192 w ws5_2 (by omega) (by omega)
        · by_cases hsplit : w < 769
          · exact window ps5 577 192 w ws5_3 (by omega) (by omega)
          · exact window ps5 769 192 w ws5_4 (by omega) (by omega)
    · by_cases hsplit : w < 1345
      · by_cases hsplit : w < 1153
        · exact window ps5 961 192 w ws5_5 (by omega) (by omega)
        · exact window ps5 1153 192 w ws5_6 (by omega) (by omega)
      · by_cases hsplit : w < 1537
        · exact window ps5 1345 192 w ws5_7 (by omega) (by omega)
        · by_cases hsplit : w < 1729
          · exact window ps5 1537 192 w ws5_8 (by omega) (by omega)
          · exact window ps5 1729 192 w ws5_9 (by omega) (by omega)
  · by_cases hsplit : w < 2881
    · by_cases hsplit : w < 2305
      · by_cases hsplit : w < 2113
        · exact window ps5 1921 192 w ws5_10 (by omega) (by omega)
        · exact window ps5 2113 192 w ws5_11 (by omega) (by omega)
      · by_cases hsplit : w < 2497
        · exact window ps5 2305 192 w ws5_12 (by omega) (by omega)
        · by_cases hsplit : w < 2689
          · exact window ps5 2497 192 w ws5_13 (by omega) (by omega)
          · exact window ps5 2689 192 w ws5_14 (by omega) (by omega)
    · by_cases hsplit : w < 3265
      · by_cases hsplit : w < 3073
        · exact window ps5 2881 192 w ws5_15 (by omega) (by omega)
        · exact window ps5 3073 192 w ws5_16 (by omega) (by omega)
      · by_cases hsplit : w < 3457
        · exact window ps5 3265 192 w ws5_17 (by omega) (by omega)
        · by_cases hsplit : w < 3649
          · exact window ps5 3457 192 w ws5_18 (by omega) (by omega)
          · exact window ps5 3649 35 w ws5_19 (by omega) (by omega)

private theorem group5 {M : Nat} (hlo : 387 ≤ M) (hhi : M ≤ 391) : Target M := by
  have hpieces : checkPieces 381 17 ps5 = true := by decide +kernel
  refine assemble (W := 3683) (by decide) (by decide +kernel) hpieces ?_ ?_ weights5 ?_
  · omega
  · omega
  · decide +kernel

private def ps6 : Pieces :=
  [(97492, 99175, 13307),
  (617536, 618217, 15021),
  (992793, 993252, 37627),
  (415949, 416329, 14942),
  (84538, 86737, 14037),
  (1206795, 1207670, 17758),
  (817037, 817959, 30948),
  (844412, 845443, 8226),
  (492847, 493252, 25999),
  (1213014, 1214130, 22006),
  (91015, 92956, 12065),
  (1001632, 1002176, 10808),
  (1209805, 1210799, 30723),
  (78062, 80518, 9494),
  (636586, 637171, 13471),
  (631783, 632502, 36902),
  (615999, 616628, 11918),
  (1216039, 1217275, 23758),
  (846594, 847552, 37099),
  (810802, 811516, 16039),
  (1002909, 1003412, 29227),
  (1000338, 1000916, 29616),
  (495318, 495794, 36022),
  (821223, 822197, 16420),
  (623770, 624660, 17098),
  (506748, 507189, 36521),
  (620631, 621420, 16864),
  (622218, 623055, 18286)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws6_0 : testW ps6 (total ps6) 1 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws6_1 : testW ps6 (total ps6) 193 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws6_2 : testW ps6 (total ps6) 385 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws6_3 : testW ps6 (total ps6) 577 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws6_4 : testW ps6 (total ps6) 769 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws6_5 : testW ps6 (total ps6) 961 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws6_6 : testW ps6 (total ps6) 1153 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws6_7 : testW ps6 (total ps6) 1345 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws6_8 : testW ps6 (total ps6) 1537 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws6_9 : testW ps6 (total ps6) 1729 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws6_10 : testW ps6 (total ps6) 1921 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws6_11 : testW ps6 (total ps6) 2113 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws6_12 : testW ps6 (total ps6) 2305 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws6_13 : testW ps6 (total ps6) 2497 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws6_14 : testW ps6 (total ps6) 2689 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws6_15 : testW ps6 (total ps6) 2881 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws6_16 : testW ps6 (total ps6) 3073 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws6_17 : testW ps6 (total ps6) 3265 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws6_18 : testW ps6 (total ps6) 3457 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws6_19 : testW ps6 (total ps6) 3649 47 = true := by
  decide +kernel

private theorem weights6 (w : Nat) (hw₁ : 1 ≤ w) (hw₂ : w < 1 + 3695) :
    100000 * partialSum w ps6 ≤ 19999 * (19 * w * total ps6) := by
  by_cases hsplit : w < 1921
  · by_cases hsplit : w < 961
    · by_cases hsplit : w < 385
      · by_cases hsplit : w < 193
        · exact window ps6 1 192 w ws6_0 (by omega) (by omega)
        · exact window ps6 193 192 w ws6_1 (by omega) (by omega)
      · by_cases hsplit : w < 577
        · exact window ps6 385 192 w ws6_2 (by omega) (by omega)
        · by_cases hsplit : w < 769
          · exact window ps6 577 192 w ws6_3 (by omega) (by omega)
          · exact window ps6 769 192 w ws6_4 (by omega) (by omega)
    · by_cases hsplit : w < 1345
      · by_cases hsplit : w < 1153
        · exact window ps6 961 192 w ws6_5 (by omega) (by omega)
        · exact window ps6 1153 192 w ws6_6 (by omega) (by omega)
      · by_cases hsplit : w < 1537
        · exact window ps6 1345 192 w ws6_7 (by omega) (by omega)
        · by_cases hsplit : w < 1729
          · exact window ps6 1537 192 w ws6_8 (by omega) (by omega)
          · exact window ps6 1729 192 w ws6_9 (by omega) (by omega)
  · by_cases hsplit : w < 2881
    · by_cases hsplit : w < 2305
      · by_cases hsplit : w < 2113
        · exact window ps6 1921 192 w ws6_10 (by omega) (by omega)
        · exact window ps6 2113 192 w ws6_11 (by omega) (by omega)
      · by_cases hsplit : w < 2497
        · exact window ps6 2305 192 w ws6_12 (by omega) (by omega)
        · by_cases hsplit : w < 2689
          · exact window ps6 2497 192 w ws6_13 (by omega) (by omega)
          · exact window ps6 2689 192 w ws6_14 (by omega) (by omega)
    · by_cases hsplit : w < 3265
      · by_cases hsplit : w < 3073
        · exact window ps6 2881 192 w ws6_15 (by omega) (by omega)
        · exact window ps6 3073 192 w ws6_16 (by omega) (by omega)
      · by_cases hsplit : w < 3457
        · exact window ps6 3265 192 w ws6_17 (by omega) (by omega)
        · by_cases hsplit : w < 3649
          · exact window ps6 3457 192 w ws6_18 (by omega) (by omega)
          · exact window ps6 3649 47 w ws6_19 (by omega) (by omega)

private theorem group6 {M : Nat} (hlo : 392 ≤ M) (hhi : M ≤ 396) : Target M := by
  have hpieces : checkPieces 386 17 ps6 = true := by decide +kernel
  refine assemble (W := 3695) (by decide) (by decide +kernel) hpieces ?_ ?_ weights6 ?_
  · omega
  · omega
  · decide +kernel

private def ps7 : Pieces :=
  [(1210202, 1211399, 82079),
  (1004173, 1004636, 211322),
  (631714, 632427, 284485),
  (1204029, 1205021, 381547),
  (625336, 626224, 273559),
  (842173, 843271, 124932),
  (846391, 847446, 71695),
  (999086, 999666, 421340),
  (134608, 135143, 353624),
  (617609, 618286, 306006),
  (494153, 494589, 248820),
  (634852, 635477, 335841),
  (995353, 995858, 333863),
  (821313, 822368, 215700),
  (109033, 110513, 215667),
  (1006663, 1007135, 481118),
  (852753, 853634, 230521),
  (819290, 820275, 205022),
  (1216375, 1217776, 169174),
  (817158, 818077, 168212),
  (77063, 79725, 86146),
  (83457, 85882, 186182),
  (1213379, 1214497, 249141),
  (502880, 503404, 211232)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws7_0 : testW ps7 (total ps7) 1 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws7_1 : testW ps7 (total ps7) 193 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws7_2 : testW ps7 (total ps7) 385 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws7_3 : testW ps7 (total ps7) 577 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws7_4 : testW ps7 (total ps7) 769 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws7_5 : testW ps7 (total ps7) 961 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws7_6 : testW ps7 (total ps7) 1153 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws7_7 : testW ps7 (total ps7) 1345 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws7_8 : testW ps7 (total ps7) 1537 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws7_9 : testW ps7 (total ps7) 1729 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws7_10 : testW ps7 (total ps7) 1921 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws7_11 : testW ps7 (total ps7) 2113 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws7_12 : testW ps7 (total ps7) 2305 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws7_13 : testW ps7 (total ps7) 2497 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws7_14 : testW ps7 (total ps7) 2689 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws7_15 : testW ps7 (total ps7) 2881 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws7_16 : testW ps7 (total ps7) 3073 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws7_17 : testW ps7 (total ps7) 3265 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws7_18 : testW ps7 (total ps7) 3457 133 = true := by
  decide +kernel

private theorem weights7 (w : Nat) (hw₁ : 1 ≤ w) (hw₂ : w < 1 + 3589) :
    100000 * partialSum w ps7 ≤ 19999 * (19 * w * total ps7) := by
  by_cases hsplit : w < 1729
  · by_cases hsplit : w < 769
    · by_cases hsplit : w < 385
      · by_cases hsplit : w < 193
        · exact window ps7 1 192 w ws7_0 (by omega) (by omega)
        · exact window ps7 193 192 w ws7_1 (by omega) (by omega)
      · by_cases hsplit : w < 577
        · exact window ps7 385 192 w ws7_2 (by omega) (by omega)
        · exact window ps7 577 192 w ws7_3 (by omega) (by omega)
    · by_cases hsplit : w < 1153
      · by_cases hsplit : w < 961
        · exact window ps7 769 192 w ws7_4 (by omega) (by omega)
        · exact window ps7 961 192 w ws7_5 (by omega) (by omega)
      · by_cases hsplit : w < 1345
        · exact window ps7 1153 192 w ws7_6 (by omega) (by omega)
        · by_cases hsplit : w < 1537
          · exact window ps7 1345 192 w ws7_7 (by omega) (by omega)
          · exact window ps7 1537 192 w ws7_8 (by omega) (by omega)
  · by_cases hsplit : w < 2689
    · by_cases hsplit : w < 2113
      · by_cases hsplit : w < 1921
        · exact window ps7 1729 192 w ws7_9 (by omega) (by omega)
        · exact window ps7 1921 192 w ws7_10 (by omega) (by omega)
      · by_cases hsplit : w < 2305
        · exact window ps7 2113 192 w ws7_11 (by omega) (by omega)
        · by_cases hsplit : w < 2497
          · exact window ps7 2305 192 w ws7_12 (by omega) (by omega)
          · exact window ps7 2497 192 w ws7_13 (by omega) (by omega)
    · by_cases hsplit : w < 3073
      · by_cases hsplit : w < 2881
        · exact window ps7 2689 192 w ws7_14 (by omega) (by omega)
        · exact window ps7 2881 192 w ws7_15 (by omega) (by omega)
      · by_cases hsplit : w < 3265
        · exact window ps7 3073 192 w ws7_16 (by omega) (by omega)
        · by_cases hsplit : w < 3457
          · exact window ps7 3265 192 w ws7_17 (by omega) (by omega)
          · exact window ps7 3457 133 w ws7_18 (by omega) (by omega)

private theorem group7 {M : Nat} (hlo : 397 ≤ M) (hhi : M ≤ 400) : Target M := by
  have hpieces : checkPieces 391 16 ps7 = true := by decide +kernel
  refine assemble (W := 3589) (by decide) (by decide +kernel) hpieces ?_ ?_ weights7 ?_
  · omega
  · omega
  · decide +kernel

end RunnerCertificate

theorem OMA.solution : OMA.R_LonelyRunnerConjecture_lonely_runner_conjecture_R2_H3_R1_H1_R1_H4_R1_H3_R1_H2_R1.H2 := by
  intro M hlo hhi
  by_cases hsplit : M < 382
  · by_cases hsplit : M < 372
    · by_cases hsplit : M < 367
      · exact RunnerCertificate.group0 (by omega) (by omega)
      · exact RunnerCertificate.group1 (by omega) (by omega)
    · by_cases hsplit : M < 377
      · exact RunnerCertificate.group2 (by omega) (by omega)
      · exact RunnerCertificate.group3 (by omega) (by omega)
  · by_cases hsplit : M < 392
    · by_cases hsplit : M < 387
      · exact RunnerCertificate.group4 (by omega) (by omega)
      · exact RunnerCertificate.group5 (by omega) (by omega)
    · by_cases hsplit : M < 397
      · exact RunnerCertificate.group6 (by omega) (by omega)
      · exact RunnerCertificate.group7 (by omega) (by omega)



