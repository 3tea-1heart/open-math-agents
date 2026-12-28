import OMAReductions.R_LonelyRunnerConjecture_lonely_runner_conjecture_R2_H3_R1_H1_R1_H4_R1_H3_R1_H2_R1

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/396630 (@huurou, 累積長による上界と数値証明書の検証).
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/379832 (@para1lel, 区間の安全性判定).
-- Credit: @Pampasgras (weighted union-bound reduction); @walterreade (split at M = 361); @huurou (credited by the distributed stub).
-- Mが61から361までの場合を62組に分け、各組で同じ重み付き区間を使う。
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



-- 余りの不足分を1周期分から引き、累積した長さを求める。
private def upto (t : Nat) : Nat :=
  Nat.sub (Nat.mul 5000000 (Nat.add (Nat.div t 47500000) 1)) (Nat.sub 5000000 (Nat.mod t 47500000))

private def share (w x y h : Nat) : Nat :=
  let a := Nat.mul 19 w
  Nat.mul h (Nat.sub (upto (Nat.add (Nat.mul a y) 2500000)) (upto (Nat.add (Nat.mul a x) 2500000)))

private def partialSum (w : Nat) : List (Nat × Nat × Nat) → Nat
  | [] => 0
  | (x,y,h)::ps => Nat.add (share w x y h) (partialSum w ps)

-- 展開済みの区間和を使い、指定した範囲を順に検査する。
private def testFn (f : Nat → Nat) (z w : Nat) : Nat → Bool
 | 0 => true
 | n+1 => bif Nat.ble (Nat.mul 100000 (f w)) (Nat.mul z w) then testFn f z (Nat.add w 1) n else false

private theorem upto_eq (t : Nat) : upto t = measureTo t := by
  change 5000000 * (t / 47500000 + 1) - (5000000 - t % 47500000) =
    5000000 * (t / 47500000) + min (t % 47500000) 5000000
  omega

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

private theorem windowFn (ps : List (Nat × Nat × Nat)) (f : Nat → Nat)
    (z : Nat) (hf : ∀ w, f w = partialSum w ps)
    (start n w : Nat)
    (h : testFn f (19999 * 19 * z) start n = true)
    (hstart : start ≤ w) (hend : w < start + n) :
    100000 * partialSum w ps ≤ 19999 * (19 * w * z) := by
  induction n generalizing start with
  | zero => omega
  | succ n ih =>
    rw [testFn, Bool.cond_eq_ite] at h
    split at h
    · rename_i hfirst
      by_cases hw : w = start
      · subst w
        rw [Nat.ble_eq, hf] at hfirst
        change 100000 * partialSum start ps ≤ 19999 * 19 * z * start at hfirst
        simpa only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using hfirst
      · exact ih (start + 1) h (by omega) (by omega)
    · contradiction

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
  [(93302, 106788, 7415),
  (835642, 843653, 12483),
  (1215171, 1224880, 10285),
  (353619, 354793, 25575),
  (138756, 143020, 4922),
  (1019180, 1020733, 6714),
  (710920, 711936, 12406),
  (1011081, 1012585, 18176),
  (648821, 650266, 13864),
  (986843, 989110, 16345),
  (1178406, 1179425, 27199),
  (1002393, 1005498, 6222)]

private def score0 (w : Nat) : Nat :=
  Nat.add (share w 93302 106788 7415) (Nat.add (share w 835642 843653 12483) (Nat.add (share w 1215171 1224880 10285) (Nat.add (share w 353619 354793 25575) (Nat.add (share w 138756 143020 4922) (Nat.add (share w 1019180 1020733 6714) (Nat.add (share w 710920 711936 12406) (Nat.add (share w 1011081 1012585 18176) (Nat.add (share w 648821 650266 13864) (Nat.add (share w 986843 989110 16345) (Nat.add (share w 1178406 1179425 27199) (Nat.add (share w 1002393 1005498 6222) (0))))))))))))
private theorem score0_eq (w : Nat) : score0 w = partialSum w ps0 := rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws0_0 : testFn score0 (19999 * 19 * total ps0) 1 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws0_1 : testFn score0 (19999 * 19 * total ps0) 193 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws0_2 : testFn score0 (19999 * 19 * total ps0) 385 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws0_3 : testFn score0 (19999 * 19 * total ps0) 577 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws0_4 : testFn score0 (19999 * 19 * total ps0) 769 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws0_5 : testFn score0 (19999 * 19 * total ps0) 961 63 = true := by
  decide +kernel

private theorem weights0 (w : Nat) (hw₁ : 1 ≤ w) (hw₂ : w < 1 + 1023) :
    100000 * partialSum w ps0 ≤ 19999 * (19 * w * total ps0) := by
  by_cases hsplit : w < 577
  · by_cases hsplit : w < 193
    · exact windowFn ps0 score0 (total ps0) score0_eq 1 192 w ws0_0 (by omega) (by omega)
    · by_cases hsplit : w < 385
      · exact windowFn ps0 score0 (total ps0) score0_eq 193 192 w ws0_1 (by omega) (by omega)
      · exact windowFn ps0 score0 (total ps0) score0_eq 385 192 w ws0_2 (by omega) (by omega)
  · by_cases hsplit : w < 769
    · exact windowFn ps0 score0 (total ps0) score0_eq 577 192 w ws0_3 (by omega) (by omega)
    · by_cases hsplit : w < 961
      · exact windowFn ps0 score0 (total ps0) score0_eq 769 192 w ws0_4 (by omega) (by omega)
      · exact windowFn ps0 score0 (total ps0) score0_eq 961 63 w ws0_5 (by omega) (by omega)

private theorem group0 {M : Nat} (hlo : 61 ≤ M) (hhi : M ≤ 63) : Target M := by
  have hpieces : checkPieces 55 15 ps0 = true := by decide +kernel
  refine assemble (W := 1023) (by decide) (by decide +kernel) hpieces ?_ ?_ weights0 ?_
  · omega
  · omega
  · decide +kernel

private def ps1 : Pieces :=
  [(1217995, 1226583, 3115),
  (627193, 631949, 11397),
  (849688, 854361, 11600),
  (359232, 360411, 12576),
  (716375, 717375, 11661),
  (994954, 997807, 17530),
  (45373, 65789, 2280),
  (835527, 842816, 6283),
  (353966, 355054, 16924),
  (88476, 99573, 4817),
  (131579, 133357, 16049),
  (510705, 511896, 16259),
  (1200433, 1204627, 6365),
  (609887, 612597, 7026),
  (987769, 989110, 22836)]

private def score1 (w : Nat) : Nat :=
  Nat.add (share w 1217995 1226583 3115) (Nat.add (share w 627193 631949 11397) (Nat.add (share w 849688 854361 11600) (Nat.add (share w 359232 360411 12576) (Nat.add (share w 716375 717375 11661) (Nat.add (share w 994954 997807 17530) (Nat.add (share w 45373 65789 2280) (Nat.add (share w 835527 842816 6283) (Nat.add (share w 353966 355054 16924) (Nat.add (share w 88476 99573 4817) (Nat.add (share w 131579 133357 16049) (Nat.add (share w 510705 511896 16259) (Nat.add (share w 1200433 1204627 6365) (Nat.add (share w 609887 612597 7026) (Nat.add (share w 987769 989110 22836) (0)))))))))))))))
private theorem score1_eq (w : Nat) : score1 w = partialSum w ps1 := rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws1_0 : testFn score1 (19999 * 19 * total ps1) 1 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws1_1 : testFn score1 (19999 * 19 * total ps1) 193 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws1_2 : testFn score1 (19999 * 19 * total ps1) 385 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws1_3 : testFn score1 (19999 * 19 * total ps1) 577 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws1_4 : testFn score1 (19999 * 19 * total ps1) 769 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws1_5 : testFn score1 (19999 * 19 * total ps1) 961 63 = true := by
  decide +kernel

private theorem weights1 (w : Nat) (hw₁ : 1 ≤ w) (hw₂ : w < 1 + 1023) :
    100000 * partialSum w ps1 ≤ 19999 * (19 * w * total ps1) := by
  by_cases hsplit : w < 577
  · by_cases hsplit : w < 193
    · exact windowFn ps1 score1 (total ps1) score1_eq 1 192 w ws1_0 (by omega) (by omega)
    · by_cases hsplit : w < 385
      · exact windowFn ps1 score1 (total ps1) score1_eq 193 192 w ws1_1 (by omega) (by omega)
      · exact windowFn ps1 score1 (total ps1) score1_eq 385 192 w ws1_2 (by omega) (by omega)
  · by_cases hsplit : w < 769
    · exact windowFn ps1 score1 (total ps1) score1_eq 577 192 w ws1_3 (by omega) (by omega)
    · by_cases hsplit : w < 961
      · exact windowFn ps1 score1 (total ps1) score1_eq 769 192 w ws1_4 (by omega) (by omega)
      · exact windowFn ps1 score1 (total ps1) score1_eq 961 63 w ws1_5 (by omega) (by omega)

private theorem group1 {M : Nat} (hlo : 64 ≤ M) (hhi : M ≤ 68) : Target M := by
  have hpieces : checkPieces 58 17 ps1 = true := by decide +kernel
  refine assemble (W := 1023) (by decide) (by decide +kernel) hpieces ?_ ?_ weights1 ?_
  · omega
  · omega
  · decide +kernel

private def ps2 : Pieces :=
  [(509869, 511896, 721),
  (502025, 504978, 6292),
  (1009427, 1011735, 6305),
  (81454, 95693, 3358),
  (835422, 842447, 10175),
  (407184, 408483, 9185),
  (609887, 613360, 12798),
  (41772, 63226, 2432),
  (706079, 706991, 14682),
  (1203008, 1208881, 4876),
  (481255, 483110, 18531),
  (359232, 360110, 18293),
  (1185942, 1188387, 7845),
  (495153, 497975, 4756),
  (861431, 864912, 6735),
  (418661, 420369, 9713),
  (601755, 604066, 7547),
  (637010, 640113, 12125),
  (488722, 490430, 10312)]

private def score2 (w : Nat) : Nat :=
  Nat.add (share w 509869 511896 721) (Nat.add (share w 502025 504978 6292) (Nat.add (share w 1009427 1011735 6305) (Nat.add (share w 81454 95693 3358) (Nat.add (share w 835422 842447 10175) (Nat.add (share w 407184 408483 9185) (Nat.add (share w 609887 613360 12798) (Nat.add (share w 41772 63226 2432) (Nat.add (share w 706079 706991 14682) (Nat.add (share w 1203008 1208881 4876) (Nat.add (share w 481255 483110 18531) (Nat.add (share w 359232 360110 18293) (Nat.add (share w 1185942 1188387 7845) (Nat.add (share w 495153 497975 4756) (Nat.add (share w 861431 864912 6735) (Nat.add (share w 418661 420369 9713) (Nat.add (share w 601755 604066 7547) (Nat.add (share w 637010 640113 12125) (Nat.add (share w 488722 490430 10312) (0)))))))))))))))))))
private theorem score2_eq (w : Nat) : score2 w = partialSum w ps2 := rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws2_0 : testFn score2 (19999 * 19 * total ps2) 1 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws2_1 : testFn score2 (19999 * 19 * total ps2) 193 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws2_2 : testFn score2 (19999 * 19 * total ps2) 385 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws2_3 : testFn score2 (19999 * 19 * total ps2) 577 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws2_4 : testFn score2 (19999 * 19 * total ps2) 769 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws2_5 : testFn score2 (19999 * 19 * total ps2) 961 63 = true := by
  decide +kernel

private theorem weights2 (w : Nat) (hw₁ : 1 ≤ w) (hw₂ : w < 1 + 1023) :
    100000 * partialSum w ps2 ≤ 19999 * (19 * w * total ps2) := by
  by_cases hsplit : w < 577
  · by_cases hsplit : w < 193
    · exact windowFn ps2 score2 (total ps2) score2_eq 1 192 w ws2_0 (by omega) (by omega)
    · by_cases hsplit : w < 385
      · exact windowFn ps2 score2 (total ps2) score2_eq 193 192 w ws2_1 (by omega) (by omega)
      · exact windowFn ps2 score2 (total ps2) score2_eq 385 192 w ws2_2 (by omega) (by omega)
  · by_cases hsplit : w < 769
    · exact windowFn ps2 score2 (total ps2) score2_eq 577 192 w ws2_3 (by omega) (by omega)
    · by_cases hsplit : w < 961
      · exact windowFn ps2 score2 (total ps2) score2_eq 769 192 w ws2_4 (by omega) (by omega)
      · exact windowFn ps2 score2 (total ps2) score2_eq 961 63 w ws2_5 (by omega) (by omega)

private theorem group2 {M : Nat} (hlo : 69 ≤ M) (hhi : M ≤ 71) : Target M := by
  have hpieces : checkPieces 63 15 ps2 = true := by decide +kernel
  refine assemble (W := 1023) (by decide) (by decide +kernel) hpieces ?_ ?_ weights2 ?_
  · omega
  · omega
  · decide +kernel

private def ps3 : Pieces :=
  [(626935, 631245, 1783),
  (418661, 420369, 3162),
  (995277, 998120, 12395),
  (824776, 831339, 4664),
  (489410, 490430, 7514),
  (860173, 862573, 4073),
  (618909, 623065, 10265),
  (1068678, 1069548, 13975),
  (804094, 806888, 4806),
  (1009427, 1010992, 10596),
  (847524, 852053, 7013),
  (413058, 414673, 8447),
  (509154, 511133, 11028),
  (814145, 818931, 2535),
  (611361, 614035, 5587),
  (39873, 59370, 576),
  (1205329, 1210127, 11268),
  (77752, 89858, 4416),
  (989279, 990712, 13042),
  (115630, 120346, 7488),
  (354252, 355263, 17635),
  (1221117, 1229379, 4202)]

private def score3 (w : Nat) : Nat :=
  Nat.add (share w 626935 631245 1783) (Nat.add (share w 418661 420369 3162) (Nat.add (share w 995277 998120 12395) (Nat.add (share w 824776 831339 4664) (Nat.add (share w 489410 490430 7514) (Nat.add (share w 860173 862573 4073) (Nat.add (share w 618909 623065 10265) (Nat.add (share w 1068678 1069548 13975) (Nat.add (share w 804094 806888 4806) (Nat.add (share w 1009427 1010992 10596) (Nat.add (share w 847524 852053 7013) (Nat.add (share w 413058 414673 8447) (Nat.add (share w 509154 511133 11028) (Nat.add (share w 814145 818931 2535) (Nat.add (share w 611361 614035 5587) (Nat.add (share w 39873 59370 576) (Nat.add (share w 1205329 1210127 11268) (Nat.add (share w 77752 89858 4416) (Nat.add (share w 989279 990712 13042) (Nat.add (share w 115630 120346 7488) (Nat.add (share w 354252 355263 17635) (Nat.add (share w 1221117 1229379 4202) (0))))))))))))))))))))))
private theorem score3_eq (w : Nat) : score3 w = partialSum w ps3 := rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws3_0 : testFn score3 (19999 * 19 * total ps3) 1 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws3_1 : testFn score3 (19999 * 19 * total ps3) 193 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws3_2 : testFn score3 (19999 * 19 * total ps3) 385 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws3_3 : testFn score3 (19999 * 19 * total ps3) 577 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws3_4 : testFn score3 (19999 * 19 * total ps3) 769 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws3_5 : testFn score3 (19999 * 19 * total ps3) 961 63 = true := by
  decide +kernel

private theorem weights3 (w : Nat) (hw₁ : 1 ≤ w) (hw₂ : w < 1 + 1023) :
    100000 * partialSum w ps3 ≤ 19999 * (19 * w * total ps3) := by
  by_cases hsplit : w < 577
  · by_cases hsplit : w < 193
    · exact windowFn ps3 score3 (total ps3) score3_eq 1 192 w ws3_0 (by omega) (by omega)
    · by_cases hsplit : w < 385
      · exact windowFn ps3 score3 (total ps3) score3_eq 193 192 w ws3_1 (by omega) (by omega)
      · exact windowFn ps3 score3 (total ps3) score3_eq 385 192 w ws3_2 (by omega) (by omega)
  · by_cases hsplit : w < 769
    · exact windowFn ps3 score3 (total ps3) score3_eq 577 192 w ws3_3 (by omega) (by omega)
    · by_cases hsplit : w < 961
      · exact windowFn ps3 score3 (total ps3) score3_eq 769 192 w ws3_4 (by omega) (by omega)
      · exact windowFn ps3 score3 (total ps3) score3_eq 961 63 w ws3_5 (by omega) (by omega)

private theorem group3 {M : Nat} (hlo : 72 ≤ M) (hhi : M ≤ 76) : Target M := by
  have hpieces : checkPieces 66 17 ps3 = true := by decide +kernel
  refine assemble (W := 1023) (by decide) (by decide +kernel) hpieces ?_ ?_ weights3 ?_
  · omega
  · omega
  · decide +kernel

private def ps4 : Pieces :=
  [(72276, 84694, 3079),
  (1222461, 1230541, 2028),
  (1208409, 1213450, 12825),
  (825078, 831505, 4340),
  (354490, 355434, 19170),
  (846924, 851393, 8252),
  (815484, 820115, 6526),
  (626828, 630671, 7934),
  (490019, 491104, 25405),
  (619196, 623172, 9616),
  (37065, 55958, 358),
  (1193391, 1195329, 6297),
  (711501, 712576, 9900),
  (1008772, 1010338, 11690),
  (508535, 510462, 11860),
  (107488, 113430, 9257),
  (611996, 614635, 5641),
  (495717, 498245, 12372)]

private def score4 (w : Nat) : Nat :=
  Nat.add (share w 72276 84694 3079) (Nat.add (share w 1222461 1230541 2028) (Nat.add (share w 1208409 1213450 12825) (Nat.add (share w 825078 831505 4340) (Nat.add (share w 354490 355434 19170) (Nat.add (share w 846924 851393 8252) (Nat.add (share w 815484 820115 6526) (Nat.add (share w 626828 630671 7934) (Nat.add (share w 490019 491104 25405) (Nat.add (share w 619196 623172 9616) (Nat.add (share w 37065 55958 358) (Nat.add (share w 1193391 1195329 6297) (Nat.add (share w 711501 712576 9900) (Nat.add (share w 1008772 1010338 11690) (Nat.add (share w 508535 510462 11860) (Nat.add (share w 107488 113430 9257) (Nat.add (share w 611996 614635 5641) (Nat.add (share w 495717 498245 12372) (0))))))))))))))))))
private theorem score4_eq (w : Nat) : score4 w = partialSum w ps4 := rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws4_0 : testFn score4 (19999 * 19 * total ps4) 1 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws4_1 : testFn score4 (19999 * 19 * total ps4) 193 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws4_2 : testFn score4 (19999 * 19 * total ps4) 385 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws4_3 : testFn score4 (19999 * 19 * total ps4) 577 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws4_4 : testFn score4 (19999 * 19 * total ps4) 769 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws4_5 : testFn score4 (19999 * 19 * total ps4) 961 63 = true := by
  decide +kernel

private theorem weights4 (w : Nat) (hw₁ : 1 ≤ w) (hw₂ : w < 1 + 1023) :
    100000 * partialSum w ps4 ≤ 19999 * (19 * w * total ps4) := by
  by_cases hsplit : w < 577
  · by_cases hsplit : w < 193
    · exact windowFn ps4 score4 (total ps4) score4_eq 1 192 w ws4_0 (by omega) (by omega)
    · by_cases hsplit : w < 385
      · exact windowFn ps4 score4 (total ps4) score4_eq 193 192 w ws4_1 (by omega) (by omega)
      · exact windowFn ps4 score4 (total ps4) score4_eq 385 192 w ws4_2 (by omega) (by omega)
  · by_cases hsplit : w < 769
    · exact windowFn ps4 score4 (total ps4) score4_eq 577 192 w ws4_3 (by omega) (by omega)
    · by_cases hsplit : w < 961
      · exact windowFn ps4 score4 (total ps4) score4_eq 769 192 w ws4_4 (by omega) (by omega)
      · exact windowFn ps4 score4 (total ps4) score4_eq 961 63 w ws4_5 (by omega) (by omega)

private theorem group4 {M : Nat} (hlo : 77 ≤ M) (hhi : M ≤ 81) : Target M := by
  have hpieces : checkPieces 71 17 ps4 = true := by decide +kernel
  refine assemble (W := 1023) (by decide) (by decide +kernel) hpieces ?_ ?_ weights4 ?_
  · omega
  · omega
  · decide +kernel

private def ps5 : Pieces :=
  [(816648, 820637, 6339),
  (1008203, 1009757, 21355),
  (484450, 485304, 7861),
  (995814, 998355, 10908),
  (100416, 107265, 3835),
  (507995, 509868, 17289),
  (619456, 623268, 17322),
  (1210238, 1215373, 6774),
  (825622, 831646, 2310),
  (67521, 80091, 5866),
  (1224257, 1232057, 4355),
  (845865, 850202, 10015),
  (133311, 134439, 37323),
  (1197083, 1199589, 9289),
  (807018, 809979, 5864)]

private def score5 (w : Nat) : Nat :=
  Nat.add (share w 816648 820637 6339) (Nat.add (share w 1008203 1009757 21355) (Nat.add (share w 484450 485304 7861) (Nat.add (share w 995814 998355 10908) (Nat.add (share w 100416 107265 3835) (Nat.add (share w 507995 509868 17289) (Nat.add (share w 619456 623268 17322) (Nat.add (share w 1210238 1215373 6774) (Nat.add (share w 825622 831646 2310) (Nat.add (share w 67521 80091 5866) (Nat.add (share w 1224257 1232057 4355) (Nat.add (share w 845865 850202 10015) (Nat.add (share w 133311 134439 37323) (Nat.add (share w 1197083 1199589 9289) (Nat.add (share w 807018 809979 5864) (0)))))))))))))))
private theorem score5_eq (w : Nat) : score5 w = partialSum w ps5 := rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws5_0 : testFn score5 (19999 * 19 * total ps5) 1 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws5_1 : testFn score5 (19999 * 19 * total ps5) 193 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws5_2 : testFn score5 (19999 * 19 * total ps5) 385 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws5_3 : testFn score5 (19999 * 19 * total ps5) 577 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws5_4 : testFn score5 (19999 * 19 * total ps5) 769 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws5_5 : testFn score5 (19999 * 19 * total ps5) 961 63 = true := by
  decide +kernel

private theorem weights5 (w : Nat) (hw₁ : 1 ≤ w) (hw₂ : w < 1 + 1023) :
    100000 * partialSum w ps5 ≤ 19999 * (19 * w * total ps5) := by
  by_cases hsplit : w < 577
  · by_cases hsplit : w < 193
    · exact windowFn ps5 score5 (total ps5) score5_eq 1 192 w ws5_0 (by omega) (by omega)
    · by_cases hsplit : w < 385
      · exact windowFn ps5 score5 (total ps5) score5_eq 193 192 w ws5_1 (by omega) (by omega)
      · exact windowFn ps5 score5 (total ps5) score5_eq 385 192 w ws5_2 (by omega) (by omega)
  · by_cases hsplit : w < 769
    · exact windowFn ps5 score5 (total ps5) score5_eq 577 192 w ws5_3 (by omega) (by omega)
    · by_cases hsplit : w < 961
      · exact windowFn ps5 score5 (total ps5) score5_eq 769 192 w ws5_4 (by omega) (by omega)
      · exact windowFn ps5 score5 (total ps5) score5_eq 961 63 w ws5_5 (by omega) (by omega)

private theorem group5 {M : Nat} (hlo : 82 ≤ M) (hhi : M ≤ 86) : Target M := by
  have hpieces : checkPieces 76 17 ps5 = true := by decide +kernel
  refine assemble (W := 1023) (by decide) (by decide +kernel) hpieces ?_ ?_ weights5 ?_
  · omega
  · omega
  · decide +kernel

private def ps6 : Pieces :=
  [(825868, 831708, 5639),
  (807867, 811667, 6668),
  (507519, 509337, 9369),
  (996039, 998452, 2184),
  (1211912, 1217907, 12923),
  (1198209, 1202079, 5821),
  (125082, 130193, 4637),
  (626567, 630193, 9772),
  (634116, 636898, 17108),
  (1007703, 1009238, 9358),
  (358710, 359649, 18848),
  (94218, 103878, 7899),
  (485286, 486200, 25568),
  (817175, 821566, 9503),
  (990457, 992390, 20675)]

private def score6 (w : Nat) : Nat :=
  Nat.add (share w 825868 831708 5639) (Nat.add (share w 807867 811667 6668) (Nat.add (share w 507519 509337 9369) (Nat.add (share w 996039 998452 2184) (Nat.add (share w 1211912 1217907 12923) (Nat.add (share w 1198209 1202079 5821) (Nat.add (share w 125082 130193 4637) (Nat.add (share w 626567 630193 9772) (Nat.add (share w 634116 636898 17108) (Nat.add (share w 1007703 1009238 9358) (Nat.add (share w 358710 359649 18848) (Nat.add (share w 94218 103878 7899) (Nat.add (share w 485286 486200 25568) (Nat.add (share w 817175 821566 9503) (Nat.add (share w 990457 992390 20675) (0)))))))))))))))
private theorem score6_eq (w : Nat) : score6 w = partialSum w ps6 := rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws6_0 : testFn score6 (19999 * 19 * total ps6) 1 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws6_1 : testFn score6 (19999 * 19 * total ps6) 193 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws6_2 : testFn score6 (19999 * 19 * total ps6) 385 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws6_3 : testFn score6 (19999 * 19 * total ps6) 577 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws6_4 : testFn score6 (19999 * 19 * total ps6) 769 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws6_5 : testFn score6 (19999 * 19 * total ps6) 961 63 = true := by
  decide +kernel

private theorem weights6 (w : Nat) (hw₁ : 1 ≤ w) (hw₂ : w < 1 + 1023) :
    100000 * partialSum w ps6 ≤ 19999 * (19 * w * total ps6) := by
  by_cases hsplit : w < 577
  · by_cases hsplit : w < 193
    · exact windowFn ps6 score6 (total ps6) score6_eq 1 192 w ws6_0 (by omega) (by omega)
    · by_cases hsplit : w < 385
      · exact windowFn ps6 score6 (total ps6) score6_eq 193 192 w ws6_1 (by omega) (by omega)
      · exact windowFn ps6 score6 (total ps6) score6_eq 385 192 w ws6_2 (by omega) (by omega)
  · by_cases hsplit : w < 769
    · exact windowFn ps6 score6 (total ps6) score6_eq 577 192 w ws6_3 (by omega) (by omega)
    · by_cases hsplit : w < 961
      · exact windowFn ps6 score6 (total ps6) score6_eq 769 192 w ws6_4 (by omega) (by omega)
      · exact windowFn ps6 score6 (total ps6) score6_eq 961 63 w ws6_5 (by omega) (by omega)

private theorem group6 {M : Nat} (hlo : 87 ≤ M) (hhi : M ≤ 89) : Target M := by
  have hpieces : checkPieces 81 15 ps6 = true := by decide +kernel
  refine assemble (W := 1023) (by decide) (by decide +kernel) hpieces ?_ ?_ weights6 ?_
  · omega
  · omega
  · decide +kernel

private def ps7 : Pieces :=
  [(844554, 848684, 5102),
  (413728, 415100, 14372),
  (711912, 712719, 9944),
  (809410, 812423, 13449),
  (834900, 840494, 1302),
  (90853, 98684, 9815),
  (1226316, 1233746, 1250),
  (491048, 492656, 10293),
  (1213451, 1218671, 10102),
  (507519, 508861, 14054),
  (496163, 498452, 12339),
  (990954, 992822, 15248),
  (1201316, 1204334, 8334),
  (633697, 636412, 15144),
  (626567, 629984, 9887),
  (817670, 821981, 7219),
  (1072995, 1073684, 15320),
  (1001548, 1003798, 3493),
  (120615, 123684, 7538)]

private def score7 (w : Nat) : Nat :=
  Nat.add (share w 844554 848684 5102) (Nat.add (share w 413728 415100 14372) (Nat.add (share w 711912 712719 9944) (Nat.add (share w 809410 812423 13449) (Nat.add (share w 834900 840494 1302) (Nat.add (share w 90853 98684 9815) (Nat.add (share w 1226316 1233746 1250) (Nat.add (share w 491048 492656 10293) (Nat.add (share w 1213451 1218671 10102) (Nat.add (share w 507519 508861 14054) (Nat.add (share w 496163 498452 12339) (Nat.add (share w 990954 992822 15248) (Nat.add (share w 1201316 1204334 8334) (Nat.add (share w 633697 636412 15144) (Nat.add (share w 626567 629984 9887) (Nat.add (share w 817670 821981 7219) (Nat.add (share w 1072995 1073684 15320) (Nat.add (share w 1001548 1003798 3493) (Nat.add (share w 120615 123684 7538) (0)))))))))))))))))))
private theorem score7_eq (w : Nat) : score7 w = partialSum w ps7 := rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws7_0 : testFn score7 (19999 * 19 * total ps7) 1 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws7_1 : testFn score7 (19999 * 19 * total ps7) 193 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws7_2 : testFn score7 (19999 * 19 * total ps7) 385 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws7_3 : testFn score7 (19999 * 19 * total ps7) 577 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws7_4 : testFn score7 (19999 * 19 * total ps7) 769 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws7_5 : testFn score7 (19999 * 19 * total ps7) 961 170 = true := by
  decide +kernel

private theorem weights7 (w : Nat) (hw₁ : 1 ≤ w) (hw₂ : w < 1 + 1130) :
    100000 * partialSum w ps7 ≤ 19999 * (19 * w * total ps7) := by
  by_cases hsplit : w < 577
  · by_cases hsplit : w < 193
    · exact windowFn ps7 score7 (total ps7) score7_eq 1 192 w ws7_0 (by omega) (by omega)
    · by_cases hsplit : w < 385
      · exact windowFn ps7 score7 (total ps7) score7_eq 193 192 w ws7_1 (by omega) (by omega)
      · exact windowFn ps7 score7 (total ps7) score7_eq 385 192 w ws7_2 (by omega) (by omega)
  · by_cases hsplit : w < 769
    · exact windowFn ps7 score7 (total ps7) score7_eq 577 192 w ws7_3 (by omega) (by omega)
    · by_cases hsplit : w < 961
      · exact windowFn ps7 score7 (total ps7) score7_eq 769 192 w ws7_4 (by omega) (by omega)
      · exact windowFn ps7 score7 (total ps7) score7_eq 961 170 w ws7_5 (by omega) (by omega)

private theorem group7 {M : Nat} (hlo : 90 ≤ M) (hhi : M ≤ 94) : Target M := by
  have hpieces : checkPieces 84 17 ps7 = true := by decide +kernel
  refine assemble (W := 1130) (by decide) (by decide +kernel) hpieces ?_ ?_ weights7 ?_
  · omega
  · omega
  · decide +kernel

private def ps8 : Pieces :=
  [(418129, 419489, 10839),
  (113838, 117794, 14525),
  (1006865, 1008350, 12891),
  (844176, 848237, 9299),
  (626431, 629790, 11237),
  (633315, 635964, 8530),
  (991402, 993208, 21832),
  (85749, 93984, 5165),
  (853095, 855889, 12523),
  (862574, 864119, 4468),
  (818573, 822729, 4895),
  (1001462, 1003611, 11224),
  (1203189, 1206386, 13558),
  (1215539, 1220760, 10852),
  (996424, 998538, 8187),
  (708400, 709141, 34233)]

private def score8 (w : Nat) : Nat :=
  Nat.add (share w 418129 419489 10839) (Nat.add (share w 113838 117794 14525) (Nat.add (share w 1006865 1008350 12891) (Nat.add (share w 844176 848237 9299) (Nat.add (share w 626431 629790 11237) (Nat.add (share w 633315 635964 8530) (Nat.add (share w 991402 993208 21832) (Nat.add (share w 85749 93984 5165) (Nat.add (share w 853095 855889 12523) (Nat.add (share w 862574 864119 4468) (Nat.add (share w 818573 822729 4895) (Nat.add (share w 1001462 1003611 11224) (Nat.add (share w 1203189 1206386 13558) (Nat.add (share w 1215539 1220760 10852) (Nat.add (share w 996424 998538 8187) (Nat.add (share w 708400 709141 34233) (0))))))))))))))))
private theorem score8_eq (w : Nat) : score8 w = partialSum w ps8 := rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws8_0 : testFn score8 (19999 * 19 * total ps8) 1 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws8_1 : testFn score8 (19999 * 19 * total ps8) 193 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws8_2 : testFn score8 (19999 * 19 * total ps8) 385 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws8_3 : testFn score8 (19999 * 19 * total ps8) 577 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws8_4 : testFn score8 (19999 * 19 * total ps8) 769 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws8_5 : testFn score8 (19999 * 19 * total ps8) 961 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws8_6 : testFn score8 (19999 * 19 * total ps8) 1153 39 = true := by
  decide +kernel

private theorem weights8 (w : Nat) (hw₁ : 1 ≤ w) (hw₂ : w < 1 + 1191) :
    100000 * partialSum w ps8 ≤ 19999 * (19 * w * total ps8) := by
  by_cases hsplit : w < 577
  · by_cases hsplit : w < 193
    · exact windowFn ps8 score8 (total ps8) score8_eq 1 192 w ws8_0 (by omega) (by omega)
    · by_cases hsplit : w < 385
      · exact windowFn ps8 score8 (total ps8) score8_eq 193 192 w ws8_1 (by omega) (by omega)
      · exact windowFn ps8 score8 (total ps8) score8_eq 385 192 w ws8_2 (by omega) (by omega)
  · by_cases hsplit : w < 961
    · by_cases hsplit : w < 769
      · exact windowFn ps8 score8 (total ps8) score8_eq 577 192 w ws8_3 (by omega) (by omega)
      · exact windowFn ps8 score8 (total ps8) score8_eq 769 192 w ws8_4 (by omega) (by omega)
    · by_cases hsplit : w < 1153
      · exact windowFn ps8 score8 (total ps8) score8_eq 961 192 w ws8_5 (by omega) (by omega)
      · exact windowFn ps8 score8 (total ps8) score8_eq 1153 39 w ws8_6 (by omega) (by omega)

private theorem group8 {M : Nat} (hlo : 95 ≤ M) (hhi : M ≤ 99) : Target M := by
  have hpieces : checkPieces 89 17 ps8 = true := by decide +kernel
  refine assemble (W := 1191) (by decide) (by decide +kernel) hpieces ?_ ?_ weights8 ?_
  · omega
  · omega
  · decide +kernel

private def ps9 : Pieces :=
  [(632964, 635167, 13359),
  (991808, 993555, 13967),
  (511547, 512788, 3420),
  (501386, 503380, 10907),
  (1193868, 1195408, 16521),
  (1205742, 1209141, 13058),
  (811404, 814404, 10948),
  (496525, 498614, 11263),
  (826896, 831962, 838),
  (355015, 355800, 28781),
  (626371, 629611, 13008),
  (852464, 855263, 11420),
  (843491, 847416, 7885),
  (134379, 135167, 7627),
  (506719, 508040, 19740),
  (1216804, 1222004, 5803),
  (81188, 89712, 6880),
  (107783, 112440, 8881)]

private def score9 (w : Nat) : Nat :=
  Nat.add (share w 632964 635167 13359) (Nat.add (share w 991808 993555 13967) (Nat.add (share w 511547 512788 3420) (Nat.add (share w 501386 503380 10907) (Nat.add (share w 1193868 1195408 16521) (Nat.add (share w 1205742 1209141 13058) (Nat.add (share w 811404 814404 10948) (Nat.add (share w 496525 498614 11263) (Nat.add (share w 826896 831962 838) (Nat.add (share w 355015 355800 28781) (Nat.add (share w 626371 629611 13008) (Nat.add (share w 852464 855263 11420) (Nat.add (share w 843491 847416 7885) (Nat.add (share w 134379 135167 7627) (Nat.add (share w 506719 508040 19740) (Nat.add (share w 1216804 1222004 5803) (Nat.add (share w 81188 89712 6880) (Nat.add (share w 107783 112440 8881) (0))))))))))))))))))
private theorem score9_eq (w : Nat) : score9 w = partialSum w ps9 := rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws9_0 : testFn score9 (19999 * 19 * total ps9) 1 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws9_1 : testFn score9 (19999 * 19 * total ps9) 193 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws9_2 : testFn score9 (19999 * 19 * total ps9) 385 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws9_3 : testFn score9 (19999 * 19 * total ps9) 577 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws9_4 : testFn score9 (19999 * 19 * total ps9) 769 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws9_5 : testFn score9 (19999 * 19 * total ps9) 961 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws9_6 : testFn score9 (19999 * 19 * total ps9) 1153 102 = true := by
  decide +kernel

private theorem weights9 (w : Nat) (hw₁ : 1 ≤ w) (hw₂ : w < 1 + 1254) :
    100000 * partialSum w ps9 ≤ 19999 * (19 * w * total ps9) := by
  by_cases hsplit : w < 577
  · by_cases hsplit : w < 193
    · exact windowFn ps9 score9 (total ps9) score9_eq 1 192 w ws9_0 (by omega) (by omega)
    · by_cases hsplit : w < 385
      · exact windowFn ps9 score9 (total ps9) score9_eq 193 192 w ws9_1 (by omega) (by omega)
      · exact windowFn ps9 score9 (total ps9) score9_eq 385 192 w ws9_2 (by omega) (by omega)
  · by_cases hsplit : w < 961
    · by_cases hsplit : w < 769
      · exact windowFn ps9 score9 (total ps9) score9_eq 577 192 w ws9_3 (by omega) (by omega)
      · exact windowFn ps9 score9 (total ps9) score9_eq 769 192 w ws9_4 (by omega) (by omega)
    · by_cases hsplit : w < 1153
      · exact windowFn ps9 score9 (total ps9) score9_eq 961 192 w ws9_5 (by omega) (by omega)
      · exact windowFn ps9 score9 (total ps9) score9_eq 1153 102 w ws9_6 (by omega) (by omega)

private theorem group9 {M : Nat} (hlo : 100 ≤ M) (hhi : M ≤ 104) : Target M := by
  have hpieces : checkPieces 94 17 ps9 = true := by decide +kernel
  refine assemble (W := 1254) (by decide) (by decide +kernel) hpieces ?_ ?_ weights9 ?_
  · omega
  · omega
  · decide +kernel

private def ps10 : Pieces :=
  [(1207295, 1210792, 11582),
  (609840, 611455, 6450),
  (501316, 503231, 8883),
  (620634, 623684, 8747),
  (996740, 998684, 6858),
  (615190, 617509, 14003),
  (1196797, 1198684, 15403),
  (842887, 846681, 11344),
  (1218536, 1223684, 5912),
  (812558, 815528, 4309),
  (712217, 713032, 38236),
  (992177, 993868, 11709),
  (77087, 85812, 6657),
  (851316, 854108, 15818),
  (510987, 512218, 12906),
  (127592, 129290, 7221),
  (496681, 498684, 11961),
  (506380, 507685, 7673),
  (102340, 107551, 5691)]

private def score10 (w : Nat) : Nat :=
  Nat.add (share w 1207295 1210792 11582) (Nat.add (share w 609840 611455 6450) (Nat.add (share w 501316 503231 8883) (Nat.add (share w 620634 623684 8747) (Nat.add (share w 996740 998684 6858) (Nat.add (share w 615190 617509 14003) (Nat.add (share w 1196797 1198684 15403) (Nat.add (share w 842887 846681 11344) (Nat.add (share w 1218536 1223684 5912) (Nat.add (share w 812558 815528 4309) (Nat.add (share w 712217 713032 38236) (Nat.add (share w 992177 993868 11709) (Nat.add (share w 77087 85812 6657) (Nat.add (share w 851316 854108 15818) (Nat.add (share w 510987 512218 12906) (Nat.add (share w 127592 129290 7221) (Nat.add (share w 496681 498684 11961) (Nat.add (share w 506380 507685 7673) (Nat.add (share w 102340 107551 5691) (0)))))))))))))))))))
private theorem score10_eq (w : Nat) : score10 w = partialSum w ps10 := rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws10_0 : testFn score10 (19999 * 19 * total ps10) 1 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws10_1 : testFn score10 (19999 * 19 * total ps10) 193 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws10_2 : testFn score10 (19999 * 19 * total ps10) 385 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws10_3 : testFn score10 (19999 * 19 * total ps10) 577 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws10_4 : testFn score10 (19999 * 19 * total ps10) 769 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws10_5 : testFn score10 (19999 * 19 * total ps10) 961 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws10_6 : testFn score10 (19999 * 19 * total ps10) 1153 144 = true := by
  decide +kernel

private theorem weights10 (w : Nat) (hw₁ : 1 ≤ w) (hw₂ : w < 1 + 1296) :
    100000 * partialSum w ps10 ≤ 19999 * (19 * w * total ps10) := by
  by_cases hsplit : w < 577
  · by_cases hsplit : w < 193
    · exact windowFn ps10 score10 (total ps10) score10_eq 1 192 w ws10_0 (by omega) (by omega)
    · by_cases hsplit : w < 385
      · exact windowFn ps10 score10 (total ps10) score10_eq 193 192 w ws10_1 (by omega) (by omega)
      · exact windowFn ps10 score10 (total ps10) score10_eq 385 192 w ws10_2 (by omega) (by omega)
  · by_cases hsplit : w < 961
    · by_cases hsplit : w < 769
      · exact windowFn ps10 score10 (total ps10) score10_eq 577 192 w ws10_3 (by omega) (by omega)
      · exact windowFn ps10 score10 (total ps10) score10_eq 769 192 w ws10_4 (by omega) (by omega)
    · by_cases hsplit : w < 1153
      · exact windowFn ps10 score10 (total ps10) score10_eq 961 192 w ws10_5 (by omega) (by omega)
      · exact windowFn ps10 score10 (total ps10) score10_eq 1153 144 w ws10_6 (by omega) (by omega)

private theorem group10 {M : Nat} (hlo : 105 ≤ M) (hhi : M ≤ 109) : Target M := by
  have hpieces : checkPieces 99 17 ps10 = true := by decide +kernel
  refine assemble (W := 1296) (by decide) (by decide +kernel) hpieces ?_ ?_ weights10 ?_
  · omega
  · omega
  · decide +kernel

private def ps11 : Pieces :=
  [(850298, 853070, 13380),
  (49343, 61403, 3181),
  (632071, 634478, 8311),
  (1209430, 1213032, 10342),
  (417885, 419062, 7197),
  (626266, 629146, 15028),
  (1198585, 1200657, 11766),
  (510478, 511695, 9881),
  (610350, 611966, 20471),
  (1005903, 1007297, 12189),
  (992514, 994152, 7717),
  (501254, 503095, 9484),
  (715539, 716247, 42474),
  (615522, 617794, 1599),
  (842612, 846342, 14595),
  (73381, 82236, 6960),
  (492578, 494041, 18391),
  (806200, 808270, 4092),
  (496824, 498746, 7272)]

private def score11 (w : Nat) : Nat :=
  Nat.add (share w 850298 853070 13380) (Nat.add (share w 49343 61403 3181) (Nat.add (share w 632071 634478 8311) (Nat.add (share w 1209430 1213032 10342) (Nat.add (share w 417885 419062 7197) (Nat.add (share w 626266 629146 15028) (Nat.add (share w 1198585 1200657 11766) (Nat.add (share w 510478 511695 9881) (Nat.add (share w 610350 611966 20471) (Nat.add (share w 1005903 1007297 12189) (Nat.add (share w 992514 994152 7717) (Nat.add (share w 501254 503095 9484) (Nat.add (share w 715539 716247 42474) (Nat.add (share w 615522 617794 1599) (Nat.add (share w 842612 846342 14595) (Nat.add (share w 73381 82236 6960) (Nat.add (share w 492578 494041 18391) (Nat.add (share w 806200 808270 4092) (Nat.add (share w 496824 498746 7272) (0)))))))))))))))))))
private theorem score11_eq (w : Nat) : score11 w = partialSum w ps11 := rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws11_0 : testFn score11 (19999 * 19 * total ps11) 1 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws11_1 : testFn score11 (19999 * 19 * total ps11) 193 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws11_2 : testFn score11 (19999 * 19 * total ps11) 385 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws11_3 : testFn score11 (19999 * 19 * total ps11) 577 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws11_4 : testFn score11 (19999 * 19 * total ps11) 769 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws11_5 : testFn score11 (19999 * 19 * total ps11) 961 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws11_6 : testFn score11 (19999 * 19 * total ps11) 1153 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws11_7 : testFn score11 (19999 * 19 * total ps11) 1345 33 = true := by
  decide +kernel

private theorem weights11 (w : Nat) (hw₁ : 1 ≤ w) (hw₂ : w < 1 + 1377) :
    100000 * partialSum w ps11 ≤ 19999 * (19 * w * total ps11) := by
  by_cases hsplit : w < 769
  · by_cases hsplit : w < 385
    · by_cases hsplit : w < 193
      · exact windowFn ps11 score11 (total ps11) score11_eq 1 192 w ws11_0 (by omega) (by omega)
      · exact windowFn ps11 score11 (total ps11) score11_eq 193 192 w ws11_1 (by omega) (by omega)
    · by_cases hsplit : w < 577
      · exact windowFn ps11 score11 (total ps11) score11_eq 385 192 w ws11_2 (by omega) (by omega)
      · exact windowFn ps11 score11 (total ps11) score11_eq 577 192 w ws11_3 (by omega) (by omega)
  · by_cases hsplit : w < 1153
    · by_cases hsplit : w < 961
      · exact windowFn ps11 score11 (total ps11) score11_eq 769 192 w ws11_4 (by omega) (by omega)
      · exact windowFn ps11 score11 (total ps11) score11_eq 961 192 w ws11_5 (by omega) (by omega)
    · by_cases hsplit : w < 1345
      · exact windowFn ps11 score11 (total ps11) score11_eq 1153 192 w ws11_6 (by omega) (by omega)
      · exact windowFn ps11 score11 (total ps11) score11_eq 1345 33 w ws11_7 (by omega) (by omega)

private theorem group11 {M : Nat} (hlo : 110 ≤ M) (hhi : M ≤ 114) : Target M := by
  have hpieces : checkPieces 104 17 ps11 = true := by decide +kernel
  refine assemble (W := 1377) (by decide) (by decide +kernel) hpieces ?_ ?_ weights11 ?_
  · omega
  · omega
  · decide +kernel

private def ps12 : Pieces :=
  [(821053, 824480, 7695),
  (1201053, 1203349, 17033),
  (1210739, 1214389, 2968),
  (621053, 623825, 17594),
  (849831, 852588, 12041),
  (842106, 845713, 4681),
  (1072604, 1073292, 8787),
  (615833, 618058, 526),
  (355264, 355968, 29407),
  (115887, 118947, 3338),
  (1221053, 1226076, 9966),
  (417821, 418947, 20911),
  (505795, 507060, 14795),
  (864833, 865874, 5458),
  (1010382, 1011309, 3098),
  (1005640, 1007003, 21907),
  (510014, 511216, 20801),
  (70015, 78947, 10052),
  (992823, 994410, 6964),
  (488875, 489896, 2038),
  (501197, 502971, 5873),
  (807513, 809625, 8458)]

private def score12 (w : Nat) : Nat :=
  Nat.add (share w 821053 824480 7695) (Nat.add (share w 1201053 1203349 17033) (Nat.add (share w 1210739 1214389 2968) (Nat.add (share w 621053 623825 17594) (Nat.add (share w 849831 852588 12041) (Nat.add (share w 842106 845713 4681) (Nat.add (share w 1072604 1073292 8787) (Nat.add (share w 615833 618058 526) (Nat.add (share w 355264 355968 29407) (Nat.add (share w 115887 118947 3338) (Nat.add (share w 1221053 1226076 9966) (Nat.add (share w 417821 418947 20911) (Nat.add (share w 505795 507060 14795) (Nat.add (share w 864833 865874 5458) (Nat.add (share w 1010382 1011309 3098) (Nat.add (share w 1005640 1007003 21907) (Nat.add (share w 510014 511216 20801) (Nat.add (share w 70015 78947 10052) (Nat.add (share w 992823 994410 6964) (Nat.add (share w 488875 489896 2038) (Nat.add (share w 501197 502971 5873) (Nat.add (share w 807513 809625 8458) (0))))))))))))))))))))))
private theorem score12_eq (w : Nat) : score12 w = partialSum w ps12 := rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws12_0 : testFn score12 (19999 * 19 * total ps12) 1 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws12_1 : testFn score12 (19999 * 19 * total ps12) 193 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws12_2 : testFn score12 (19999 * 19 * total ps12) 385 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws12_3 : testFn score12 (19999 * 19 * total ps12) 577 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws12_4 : testFn score12 (19999 * 19 * total ps12) 769 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws12_5 : testFn score12 (19999 * 19 * total ps12) 961 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws12_6 : testFn score12 (19999 * 19 * total ps12) 1153 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws12_7 : testFn score12 (19999 * 19 * total ps12) 1345 94 = true := by
  decide +kernel

private theorem weights12 (w : Nat) (hw₁ : 1 ≤ w) (hw₂ : w < 1 + 1438) :
    100000 * partialSum w ps12 ≤ 19999 * (19 * w * total ps12) := by
  by_cases hsplit : w < 769
  · by_cases hsplit : w < 385
    · by_cases hsplit : w < 193
      · exact windowFn ps12 score12 (total ps12) score12_eq 1 192 w ws12_0 (by omega) (by omega)
      · exact windowFn ps12 score12 (total ps12) score12_eq 193 192 w ws12_1 (by omega) (by omega)
    · by_cases hsplit : w < 577
      · exact windowFn ps12 score12 (total ps12) score12_eq 385 192 w ws12_2 (by omega) (by omega)
      · exact windowFn ps12 score12 (total ps12) score12_eq 577 192 w ws12_3 (by omega) (by omega)
  · by_cases hsplit : w < 1153
    · by_cases hsplit : w < 961
      · exact windowFn ps12 score12 (total ps12) score12_eq 769 192 w ws12_4 (by omega) (by omega)
      · exact windowFn ps12 score12 (total ps12) score12_eq 961 192 w ws12_5 (by omega) (by omega)
    · by_cases hsplit : w < 1345
      · exact windowFn ps12 score12 (total ps12) score12_eq 1153 192 w ws12_6 (by omega) (by omega)
      · exact windowFn ps12 score12 (total ps12) score12_eq 1345 94 w ws12_7 (by omega) (by omega)

private theorem group12 {M : Nat} (hlo : 115 ≤ M) (hhi : M ≤ 119) : Target M := by
  have hpieces : checkPieces 109 17 ps12 = true := by decide +kernel
  refine assemble (W := 1438) (by decide) (by decide +kernel) hpieces ?_ ?_ weights12 ?_
  · omega
  · omega
  · decide +kernel

private def ps13 : Pieces :=
  [(1212551, 1216247, 10640),
  (814974, 817831, 11948),
  (834488, 838815, 2187),
  (848971, 851693, 4255),
  (414422, 415512, 10127),
  (626135, 628885, 10102),
  (1005399, 1006731, 13946),
  (66944, 75910, 3976),
  (1202571, 1204986, 6026),
  (631579, 633603, 12894),
  (1009927, 1010860, 16622),
  (856418, 858347, 5722),
  (505541, 506784, 29204),
  (88874, 95141, 10268),
  (1221951, 1226915, 9292),
  (355367, 356037, 29464),
  (493163, 494555, 21275),
  (841652, 845141, 9682),
  (132734, 133603, 17775)]

private def score13 (w : Nat) : Nat :=
  Nat.add (share w 1212551 1216247 10640) (Nat.add (share w 814974 817831 11948) (Nat.add (share w 834488 838815 2187) (Nat.add (share w 848971 851693 4255) (Nat.add (share w 414422 415512 10127) (Nat.add (share w 626135 628885 10102) (Nat.add (share w 1005399 1006731 13946) (Nat.add (share w 66944 75910 3976) (Nat.add (share w 1202571 1204986 6026) (Nat.add (share w 631579 633603 12894) (Nat.add (share w 1009927 1010860 16622) (Nat.add (share w 856418 858347 5722) (Nat.add (share w 505541 506784 29204) (Nat.add (share w 88874 95141 10268) (Nat.add (share w 1221951 1226915 9292) (Nat.add (share w 355367 356037 29464) (Nat.add (share w 493163 494555 21275) (Nat.add (share w 841652 845141 9682) (Nat.add (share w 132734 133603 17775) (0)))))))))))))))))))
private theorem score13_eq (w : Nat) : score13 w = partialSum w ps13 := rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws13_0 : testFn score13 (19999 * 19 * total ps13) 1 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws13_1 : testFn score13 (19999 * 19 * total ps13) 193 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws13_2 : testFn score13 (19999 * 19 * total ps13) 385 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws13_3 : testFn score13 (19999 * 19 * total ps13) 577 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws13_4 : testFn score13 (19999 * 19 * total ps13) 769 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws13_5 : testFn score13 (19999 * 19 * total ps13) 961 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws13_6 : testFn score13 (19999 * 19 * total ps13) 1153 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws13_7 : testFn score13 (19999 * 19 * total ps13) 1345 101 = true := by
  decide +kernel

private theorem weights13 (w : Nat) (hw₁ : 1 ≤ w) (hw₂ : w < 1 + 1445) :
    100000 * partialSum w ps13 ≤ 19999 * (19 * w * total ps13) := by
  by_cases hsplit : w < 769
  · by_cases hsplit : w < 385
    · by_cases hsplit : w < 193
      · exact windowFn ps13 score13 (total ps13) score13_eq 1 192 w ws13_0 (by omega) (by omega)
      · exact windowFn ps13 score13 (total ps13) score13_eq 193 192 w ws13_1 (by omega) (by omega)
    · by_cases hsplit : w < 577
      · exact windowFn ps13 score13 (total ps13) score13_eq 385 192 w ws13_2 (by omega) (by omega)
      · exact windowFn ps13 score13 (total ps13) score13_eq 577 192 w ws13_3 (by omega) (by omega)
  · by_cases hsplit : w < 1153
    · by_cases hsplit : w < 961
      · exact windowFn ps13 score13 (total ps13) score13_eq 769 192 w ws13_4 (by omega) (by omega)
      · exact windowFn ps13 score13 (total ps13) score13_eq 961 192 w ws13_5 (by omega) (by omega)
    · by_cases hsplit : w < 1345
      · exact windowFn ps13 score13 (total ps13) score13_eq 1153 192 w ws13_6 (by omega) (by omega)
      · exact windowFn ps13 score13 (total ps13) score13_eq 1345 101 w ws13_7 (by omega) (by omega)

private theorem group13 {M : Nat} (hlo : 120 ≤ M) (hhi : M ≤ 124) : Target M := by
  have hpieces : checkPieces 114 17 ps13 = true := by decide +kernel
  refine assemble (W := 1445) (by decide) (by decide +kernel) hpieces ?_ ?_ weights13 ?_
  · omega
  · omega
  · decide +kernel

private def ps14 : Pieces :=
  [(1009510, 1010445, 5056),
  (417764, 418842, 18724),
  (636325, 638108, 19085),
  (821878, 825358, 12522),
  (841442, 844875, 4052),
  (809260, 811403, 9419),
  (616654, 618747, 1090),
  (993371, 994865, 18139),
  (848195, 850877, 8325),
  (1204679, 1207236, 5681),
  (631358, 633346, 5184),
  (1213669, 1217381, 19036),
  (1223197, 1228070, 2798),
  (1001097, 1002791, 2222),
  (621291, 623903, 6975),
  (509200, 510366, 12080),
  (64131, 73099, 709),
  (493422, 494780, 11887),
  (85140, 91617, 12180),
  (497188, 498903, 12666),
  (505308, 506529, 10204),
  (612086, 613675, 10247),
  (106148, 110136, 3698)]

private def score14 (w : Nat) : Nat :=
  Nat.add (share w 1009510 1010445 5056) (Nat.add (share w 417764 418842 18724) (Nat.add (share w 636325 638108 19085) (Nat.add (share w 821878 825358 12522) (Nat.add (share w 841442 844875 4052) (Nat.add (share w 809260 811403 9419) (Nat.add (share w 616654 618747 1090) (Nat.add (share w 993371 994865 18139) (Nat.add (share w 848195 850877 8325) (Nat.add (share w 1204679 1207236 5681) (Nat.add (share w 631358 633346 5184) (Nat.add (share w 1213669 1217381 19036) (Nat.add (share w 1223197 1228070 2798) (Nat.add (share w 1001097 1002791 2222) (Nat.add (share w 621291 623903 6975) (Nat.add (share w 509200 510366 12080) (Nat.add (share w 64131 73099 709) (Nat.add (share w 493422 494780 11887) (Nat.add (share w 85140 91617 12180) (Nat.add (share w 497188 498903 12666) (Nat.add (share w 505308 506529 10204) (Nat.add (share w 612086 613675 10247) (Nat.add (share w 106148 110136 3698) (0)))))))))))))))))))))))
private theorem score14_eq (w : Nat) : score14 w = partialSum w ps14 := rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws14_0 : testFn score14 (19999 * 19 * total ps14) 1 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws14_1 : testFn score14 (19999 * 19 * total ps14) 193 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws14_2 : testFn score14 (19999 * 19 * total ps14) 385 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws14_3 : testFn score14 (19999 * 19 * total ps14) 577 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws14_4 : testFn score14 (19999 * 19 * total ps14) 769 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws14_5 : testFn score14 (19999 * 19 * total ps14) 961 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws14_6 : testFn score14 (19999 * 19 * total ps14) 1153 149 = true := by
  decide +kernel

private theorem weights14 (w : Nat) (hw₁ : 1 ≤ w) (hw₂ : w < 1 + 1301) :
    100000 * partialSum w ps14 ≤ 19999 * (19 * w * total ps14) := by
  by_cases hsplit : w < 577
  · by_cases hsplit : w < 193
    · exact windowFn ps14 score14 (total ps14) score14_eq 1 192 w ws14_0 (by omega) (by omega)
    · by_cases hsplit : w < 385
      · exact windowFn ps14 score14 (total ps14) score14_eq 193 192 w ws14_1 (by omega) (by omega)
      · exact windowFn ps14 score14 (total ps14) score14_eq 385 192 w ws14_2 (by omega) (by omega)
  · by_cases hsplit : w < 961
    · by_cases hsplit : w < 769
      · exact windowFn ps14 score14 (total ps14) score14_eq 577 192 w ws14_3 (by omega) (by omega)
      · exact windowFn ps14 score14 (total ps14) score14_eq 769 192 w ws14_4 (by omega) (by omega)
    · by_cases hsplit : w < 1153
      · exact windowFn ps14 score14 (total ps14) score14_eq 961 192 w ws14_5 (by omega) (by omega)
      · exact windowFn ps14 score14 (total ps14) score14_eq 1153 149 w ws14_6 (by omega) (by omega)

private theorem group14 {M : Nat} (hlo : 125 ≤ M) (hhi : M ≤ 129) : Target M := by
  have hpieces : checkPieces 119 17 ps14 = true := by decide +kernel
  refine assemble (W := 1301) (by decide) (by decide +kernel) hpieces ?_ ?_ weights14 ?_
  · omega
  · omega
  · decide +kernel

private def ps15 : Pieces :=
  [(810300, 812447, 12423),
  (822369, 825551, 2583),
  (81707, 88345, 8118),
  (512848, 513738, 11096),
  (417711, 418747, 3705),
  (1233083, 1238947, 2250),
  (355460, 356098, 51103),
  (828285, 832289, 6307),
  (630958, 633104, 12462),
  (626062, 628549, 9968),
  (101868, 106203, 10638),
  (1205983, 1208616, 8560),
  (1009126, 1010061, 24229),
  (816171, 818947, 13160),
  (493662, 494987, 7989),
  (709938, 710526, 20569),
  (501053, 502650, 11712),
  (993615, 995065, 16085),
  (861053, 862362, 2537),
  (1004974, 1006247, 11671),
  (1215226, 1218947, 17272)]

private def score15 (w : Nat) : Nat :=
  Nat.add (share w 810300 812447 12423) (Nat.add (share w 822369 825551 2583) (Nat.add (share w 81707 88345 8118) (Nat.add (share w 512848 513738 11096) (Nat.add (share w 417711 418747 3705) (Nat.add (share w 1233083 1238947 2250) (Nat.add (share w 355460 356098 51103) (Nat.add (share w 828285 832289 6307) (Nat.add (share w 630958 633104 12462) (Nat.add (share w 626062 628549 9968) (Nat.add (share w 101868 106203 10638) (Nat.add (share w 1205983 1208616 8560) (Nat.add (share w 1009126 1010061 24229) (Nat.add (share w 816171 818947 13160) (Nat.add (share w 493662 494987 7989) (Nat.add (share w 709938 710526 20569) (Nat.add (share w 501053 502650 11712) (Nat.add (share w 993615 995065 16085) (Nat.add (share w 861053 862362 2537) (Nat.add (share w 1004974 1006247 11671) (Nat.add (share w 1215226 1218947 17272) (0)))))))))))))))))))))
private theorem score15_eq (w : Nat) : score15 w = partialSum w ps15 := rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws15_0 : testFn score15 (19999 * 19 * total ps15) 1 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws15_1 : testFn score15 (19999 * 19 * total ps15) 193 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws15_2 : testFn score15 (19999 * 19 * total ps15) 385 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws15_3 : testFn score15 (19999 * 19 * total ps15) 577 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws15_4 : testFn score15 (19999 * 19 * total ps15) 769 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws15_5 : testFn score15 (19999 * 19 * total ps15) 961 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws15_6 : testFn score15 (19999 * 19 * total ps15) 1153 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws15_7 : testFn score15 (19999 * 19 * total ps15) 1345 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws15_8 : testFn score15 (19999 * 19 * total ps15) 1537 87 = true := by
  decide +kernel

private theorem weights15 (w : Nat) (hw₁ : 1 ≤ w) (hw₂ : w < 1 + 1623) :
    100000 * partialSum w ps15 ≤ 19999 * (19 * w * total ps15) := by
  by_cases hsplit : w < 769
  · by_cases hsplit : w < 385
    · by_cases hsplit : w < 193
      · exact windowFn ps15 score15 (total ps15) score15_eq 1 192 w ws15_0 (by omega) (by omega)
      · exact windowFn ps15 score15 (total ps15) score15_eq 193 192 w ws15_1 (by omega) (by omega)
    · by_cases hsplit : w < 577
      · exact windowFn ps15 score15 (total ps15) score15_eq 385 192 w ws15_2 (by omega) (by omega)
      · exact windowFn ps15 score15 (total ps15) score15_eq 577 192 w ws15_3 (by omega) (by omega)
  · by_cases hsplit : w < 1153
    · by_cases hsplit : w < 961
      · exact windowFn ps15 score15 (total ps15) score15_eq 769 192 w ws15_4 (by omega) (by omega)
      · exact windowFn ps15 score15 (total ps15) score15_eq 961 192 w ws15_5 (by omega) (by omega)
    · by_cases hsplit : w < 1345
      · exact windowFn ps15 score15 (total ps15) score15_eq 1153 192 w ws15_6 (by omega) (by omega)
      · by_cases hsplit : w < 1537
        · exact windowFn ps15 score15 (total ps15) score15_eq 1345 192 w ws15_7 (by omega) (by omega)
        · exact windowFn ps15 score15 (total ps15) score15_eq 1537 87 w ws15_8 (by omega) (by omega)

private theorem group15 {M : Nat} (hlo : 130 ≤ M) (hhi : M ≤ 134) : Target M := by
  have hpieces : checkPieces 124 17 ps15 = true := by decide +kernel
  refine assemble (W := 1623) (by decide) (by decide +kernel) hpieces ?_ ?_ weights15 ?_
  · omega
  · omega
  · decide +kernel

private def ps16 : Pieces :=
  [(490431, 491427, 17912),
  (501013, 502558, 12749),
  (612809, 614372, 6899),
  (840700, 843920, 7240),
  (493885, 495178, 10378),
  (1216192, 1219910, 17353),
  (355544, 356153, 40223),
  (97920, 102540, 6699),
  (715276, 715863, 24268),
  (1198831, 1200530, 11622),
  (834354, 838240, 3692),
  (1207804, 1210526, 5782),
  (847166, 849780, 8698),
  (512361, 513251, 11509),
  (1004785, 1006030, 22879),
  (993841, 995251, 7316),
  (635628, 637023, 8935),
  (625997, 628450, 11449),
  (816886, 819606, 10849),
  (78540, 85299, 10216),
  (805116, 806680, 6454),
  (411655, 412544, 11355)]

private def score16 (w : Nat) : Nat :=
  Nat.add (share w 490431 491427 17912) (Nat.add (share w 501013 502558 12749) (Nat.add (share w 612809 614372 6899) (Nat.add (share w 840700 843920 7240) (Nat.add (share w 493885 495178 10378) (Nat.add (share w 1216192 1219910 17353) (Nat.add (share w 355544 356153 40223) (Nat.add (share w 97920 102540 6699) (Nat.add (share w 715276 715863 24268) (Nat.add (share w 1198831 1200530 11622) (Nat.add (share w 834354 838240 3692) (Nat.add (share w 1207804 1210526 5782) (Nat.add (share w 847166 849780 8698) (Nat.add (share w 512361 513251 11509) (Nat.add (share w 1004785 1006030 22879) (Nat.add (share w 993841 995251 7316) (Nat.add (share w 635628 637023 8935) (Nat.add (share w 625997 628450 11449) (Nat.add (share w 816886 819606 10849) (Nat.add (share w 78540 85299 10216) (Nat.add (share w 805116 806680 6454) (Nat.add (share w 411655 412544 11355) (0))))))))))))))))))))))
private theorem score16_eq (w : Nat) : score16 w = partialSum w ps16 := rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws16_0 : testFn score16 (19999 * 19 * total ps16) 1 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws16_1 : testFn score16 (19999 * 19 * total ps16) 193 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws16_2 : testFn score16 (19999 * 19 * total ps16) 385 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws16_3 : testFn score16 (19999 * 19 * total ps16) 577 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws16_4 : testFn score16 (19999 * 19 * total ps16) 769 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws16_5 : testFn score16 (19999 * 19 * total ps16) 961 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws16_6 : testFn score16 (19999 * 19 * total ps16) 1153 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws16_7 : testFn score16 (19999 * 19 * total ps16) 1345 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws16_8 : testFn score16 (19999 * 19 * total ps16) 1537 148 = true := by
  decide +kernel

private theorem weights16 (w : Nat) (hw₁ : 1 ≤ w) (hw₂ : w < 1 + 1684) :
    100000 * partialSum w ps16 ≤ 19999 * (19 * w * total ps16) := by
  by_cases hsplit : w < 769
  · by_cases hsplit : w < 385
    · by_cases hsplit : w < 193
      · exact windowFn ps16 score16 (total ps16) score16_eq 1 192 w ws16_0 (by omega) (by omega)
      · exact windowFn ps16 score16 (total ps16) score16_eq 193 192 w ws16_1 (by omega) (by omega)
    · by_cases hsplit : w < 577
      · exact windowFn ps16 score16 (total ps16) score16_eq 385 192 w ws16_2 (by omega) (by omega)
      · exact windowFn ps16 score16 (total ps16) score16_eq 577 192 w ws16_3 (by omega) (by omega)
  · by_cases hsplit : w < 1153
    · by_cases hsplit : w < 961
      · exact windowFn ps16 score16 (total ps16) score16_eq 769 192 w ws16_4 (by omega) (by omega)
      · exact windowFn ps16 score16 (total ps16) score16_eq 961 192 w ws16_5 (by omega) (by omega)
    · by_cases hsplit : w < 1345
      · exact windowFn ps16 score16 (total ps16) score16_eq 1153 192 w ws16_6 (by omega) (by omega)
      · by_cases hsplit : w < 1537
        · exact windowFn ps16 score16 (total ps16) score16_eq 1345 192 w ws16_7 (by omega) (by omega)
        · exact windowFn ps16 score16 (total ps16) score16_eq 1537 148 w ws16_8 (by omega) (by omega)

private theorem group16 {M : Nat} (hlo : 135 ≤ M) (hhi : M ≤ 139) : Target M := by
  have hpieces : checkPieces 129 17 ps16 = true := by decide +kernel
  refine assemble (W := 1684) (by decide) (by decide +kernel) hpieces ?_ ?_ weights16 ?_
  · omega
  · omega
  · decide +kernel

private def ps17 : Pieces :=
  [(504714, 505867, 15452),
  (859191, 860597, 9578),
  (112923, 115789, 14759),
  (1011997, 1012624, 42802),
  (355619, 356203, 10491),
  (1208937, 1211704, 20951),
  (625968, 628356, 9417),
  (617544, 619477, 14063),
  (1217544, 1221247, 11350),
  (497477, 499025, 16864),
  (834308, 838043, 6740),
  (1004611, 1005828, 11812),
  (823031, 826238, 5256),
  (630605, 632456, 4484),
  (712720, 713345, 13938),
  (131579, 132456, 31125),
  (852827, 854821, 7279),
  (94266, 99122, 9950),
  (846556, 849122, 11687),
  (490754, 491740, 15078),
  (75609, 82456, 1371)]

private def score17 (w : Nat) : Nat :=
  Nat.add (share w 504714 505867 15452) (Nat.add (share w 859191 860597 9578) (Nat.add (share w 112923 115789 14759) (Nat.add (share w 1011997 1012624 42802) (Nat.add (share w 355619 356203 10491) (Nat.add (share w 1208937 1211704 20951) (Nat.add (share w 625968 628356 9417) (Nat.add (share w 617544 619477 14063) (Nat.add (share w 1217544 1221247 11350) (Nat.add (share w 497477 499025 16864) (Nat.add (share w 834308 838043 6740) (Nat.add (share w 1004611 1005828 11812) (Nat.add (share w 823031 826238 5256) (Nat.add (share w 630605 632456 4484) (Nat.add (share w 712720 713345 13938) (Nat.add (share w 131579 132456 31125) (Nat.add (share w 852827 854821 7279) (Nat.add (share w 94266 99122 9950) (Nat.add (share w 846556 849122 11687) (Nat.add (share w 490754 491740 15078) (Nat.add (share w 75609 82456 1371) (0)))))))))))))))))))))
private theorem score17_eq (w : Nat) : score17 w = partialSum w ps17 := rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws17_0 : testFn score17 (19999 * 19 * total ps17) 1 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws17_1 : testFn score17 (19999 * 19 * total ps17) 193 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws17_2 : testFn score17 (19999 * 19 * total ps17) 385 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws17_3 : testFn score17 (19999 * 19 * total ps17) 577 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws17_4 : testFn score17 (19999 * 19 * total ps17) 769 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws17_5 : testFn score17 (19999 * 19 * total ps17) 961 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws17_6 : testFn score17 (19999 * 19 * total ps17) 1153 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws17_7 : testFn score17 (19999 * 19 * total ps17) 1345 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws17_8 : testFn score17 (19999 * 19 * total ps17) 1537 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws17_9 : testFn score17 (19999 * 19 * total ps17) 1729 18 = true := by
  decide +kernel

private theorem weights17 (w : Nat) (hw₁ : 1 ≤ w) (hw₂ : w < 1 + 1746) :
    100000 * partialSum w ps17 ≤ 19999 * (19 * w * total ps17) := by
  by_cases hsplit : w < 961
  · by_cases hsplit : w < 385
    · by_cases hsplit : w < 193
      · exact windowFn ps17 score17 (total ps17) score17_eq 1 192 w ws17_0 (by omega) (by omega)
      · exact windowFn ps17 score17 (total ps17) score17_eq 193 192 w ws17_1 (by omega) (by omega)
    · by_cases hsplit : w < 577
      · exact windowFn ps17 score17 (total ps17) score17_eq 385 192 w ws17_2 (by omega) (by omega)
      · by_cases hsplit : w < 769
        · exact windowFn ps17 score17 (total ps17) score17_eq 577 192 w ws17_3 (by omega) (by omega)
        · exact windowFn ps17 score17 (total ps17) score17_eq 769 192 w ws17_4 (by omega) (by omega)
  · by_cases hsplit : w < 1345
    · by_cases hsplit : w < 1153
      · exact windowFn ps17 score17 (total ps17) score17_eq 961 192 w ws17_5 (by omega) (by omega)
      · exact windowFn ps17 score17 (total ps17) score17_eq 1153 192 w ws17_6 (by omega) (by omega)
    · by_cases hsplit : w < 1537
      · exact windowFn ps17 score17 (total ps17) score17_eq 1345 192 w ws17_7 (by omega) (by omega)
      · by_cases hsplit : w < 1729
        · exact windowFn ps17 score17 (total ps17) score17_eq 1537 192 w ws17_8 (by omega) (by omega)
        · exact windowFn ps17 score17 (total ps17) score17_eq 1729 18 w ws17_9 (by omega) (by omega)

private theorem group17 {M : Nat} (hlo : 140 ≤ M) (hhi : M ≤ 144) : Target M := by
  have hpieces : checkPieces 134 17 ps17 = true := by decide +kernel
  refine assemble (W := 1746) (by decide) (by decide +kernel) hpieces ?_ ?_ weights17 ?_
  · omega
  · omega
  · decide +kernel

private def ps18 : Pieces :=
  [(1072369, 1072942, 59757),
  (108861, 112054, 9426),
  (1218387, 1222074, 10136),
  (712792, 713345, 5857),
  (1202154, 1204089, 21053),
  (801514, 802631, 5830),
  (851998, 853989, 9901),
  (812543, 814669, 12165),
  (507914, 509002, 21188),
  (511490, 512373, 22196),
  (625940, 628183, 9976),
  (823430, 826391, 5412),
  (487868, 488590, 7139),
  (630444, 632262, 11436),
  (1004448, 1005639, 16753),
  (504544, 505675, 18451),
  (817854, 820488, 4002),
  (617738, 619634, 10265),
  (1210527, 1213345, 7768),
  (72890, 79796, 10122),
  (840226, 843301, 6942),
  (1000940, 1002423, 7669)]

private def score18 (w : Nat) : Nat :=
  Nat.add (share w 1072369 1072942 59757) (Nat.add (share w 108861 112054 9426) (Nat.add (share w 1218387 1222074 10136) (Nat.add (share w 712792 713345 5857) (Nat.add (share w 1202154 1204089 21053) (Nat.add (share w 801514 802631 5830) (Nat.add (share w 851998 853989 9901) (Nat.add (share w 812543 814669 12165) (Nat.add (share w 507914 509002 21188) (Nat.add (share w 511490 512373 22196) (Nat.add (share w 625940 628183 9976) (Nat.add (share w 823430 826391 5412) (Nat.add (share w 487868 488590 7139) (Nat.add (share w 630444 632262 11436) (Nat.add (share w 1004448 1005639 16753) (Nat.add (share w 504544 505675 18451) (Nat.add (share w 817854 820488 4002) (Nat.add (share w 617738 619634 10265) (Nat.add (share w 1210527 1213345 7768) (Nat.add (share w 72890 79796 10122) (Nat.add (share w 840226 843301 6942) (Nat.add (share w 1000940 1002423 7669) (0))))))))))))))))))))))
private theorem score18_eq (w : Nat) : score18 w = partialSum w ps18 := rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws18_0 : testFn score18 (19999 * 19 * total ps18) 1 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws18_1 : testFn score18 (19999 * 19 * total ps18) 193 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws18_2 : testFn score18 (19999 * 19 * total ps18) 385 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws18_3 : testFn score18 (19999 * 19 * total ps18) 577 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws18_4 : testFn score18 (19999 * 19 * total ps18) 769 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws18_5 : testFn score18 (19999 * 19 * total ps18) 961 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws18_6 : testFn score18 (19999 * 19 * total ps18) 1153 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws18_7 : testFn score18 (19999 * 19 * total ps18) 1345 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws18_8 : testFn score18 (19999 * 19 * total ps18) 1537 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws18_9 : testFn score18 (19999 * 19 * total ps18) 1729 73 = true := by
  decide +kernel

private theorem weights18 (w : Nat) (hw₁ : 1 ≤ w) (hw₂ : w < 1 + 1801) :
    100000 * partialSum w ps18 ≤ 19999 * (19 * w * total ps18) := by
  by_cases hsplit : w < 961
  · by_cases hsplit : w < 385
    · by_cases hsplit : w < 193
      · exact windowFn ps18 score18 (total ps18) score18_eq 1 192 w ws18_0 (by omega) (by omega)
      · exact windowFn ps18 score18 (total ps18) score18_eq 193 192 w ws18_1 (by omega) (by omega)
    · by_cases hsplit : w < 577
      · exact windowFn ps18 score18 (total ps18) score18_eq 385 192 w ws18_2 (by omega) (by omega)
      · by_cases hsplit : w < 769
        · exact windowFn ps18 score18 (total ps18) score18_eq 577 192 w ws18_3 (by omega) (by omega)
        · exact windowFn ps18 score18 (total ps18) score18_eq 769 192 w ws18_4 (by omega) (by omega)
  · by_cases hsplit : w < 1345
    · by_cases hsplit : w < 1153
      · exact windowFn ps18 score18 (total ps18) score18_eq 961 192 w ws18_5 (by omega) (by omega)
      · exact windowFn ps18 score18 (total ps18) score18_eq 1153 192 w ws18_6 (by omega) (by omega)
    · by_cases hsplit : w < 1537
      · exact windowFn ps18 score18 (total ps18) score18_eq 1345 192 w ws18_7 (by omega) (by omega)
      · by_cases hsplit : w < 1729
        · exact windowFn ps18 score18 (total ps18) score18_eq 1537 192 w ws18_8 (by omega) (by omega)
        · exact windowFn ps18 score18 (total ps18) score18_eq 1729 73 w ws18_9 (by omega) (by omega)

private theorem group18 {M : Nat} (hlo : 145 ≤ M) (hhi : M ≤ 149) : Target M := by
  have hpieces : checkPieces 139 17 ps18 = true := by decide +kernel
  refine assemble (W := 1801) (by decide) (by decide +kernel) hpieces ?_ ?_ weights18 ?_
  · omega
  · omega
  · decide +kernel

private def ps19 : Pieces :=
  [(807795, 809437, 16277),
  (813323, 815058, 9659),
  (625914, 628103, 6816),
  (414851, 415752, 18073),
  (834248, 837774, 3566),
  (994434, 995732, 20777),
  (494469, 495674, 19898),
  (105081, 108552, 1919),
  (1004297, 1005461, 14946),
  (857066, 858552, 8808),
  (715181, 715722, 38235),
  (70359, 77302, 8629),
  (87720, 92927, 6420),
  (1211520, 1214364, 8635),
  (507646, 508716, 14547),
  (1227243, 1231725, 6439),
  (818438, 821016, 11967),
  (488249, 488975, 22165),
  (617922, 619782, 12297),
  (1203948, 1205989, 19001),
  (614036, 615537, 22217)]

private def score19 (w : Nat) : Nat :=
  Nat.add (share w 807795 809437 16277) (Nat.add (share w 813323 815058 9659) (Nat.add (share w 625914 628103 6816) (Nat.add (share w 414851 415752 18073) (Nat.add (share w 834248 837774 3566) (Nat.add (share w 994434 995732 20777) (Nat.add (share w 494469 495674 19898) (Nat.add (share w 105081 108552 1919) (Nat.add (share w 1004297 1005461 14946) (Nat.add (share w 857066 858552 8808) (Nat.add (share w 715181 715722 38235) (Nat.add (share w 70359 77302 8629) (Nat.add (share w 87720 92927 6420) (Nat.add (share w 1211520 1214364 8635) (Nat.add (share w 507646 508716 14547) (Nat.add (share w 1227243 1231725 6439) (Nat.add (share w 818438 821016 11967) (Nat.add (share w 488249 488975 22165) (Nat.add (share w 617922 619782 12297) (Nat.add (share w 1203948 1205989 19001) (Nat.add (share w 614036 615537 22217) (0)))))))))))))))))))))
private theorem score19_eq (w : Nat) : score19 w = partialSum w ps19 := rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws19_0 : testFn score19 (19999 * 19 * total ps19) 1 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws19_1 : testFn score19 (19999 * 19 * total ps19) 193 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws19_2 : testFn score19 (19999 * 19 * total ps19) 385 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws19_3 : testFn score19 (19999 * 19 * total ps19) 577 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws19_4 : testFn score19 (19999 * 19 * total ps19) 769 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws19_5 : testFn score19 (19999 * 19 * total ps19) 961 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws19_6 : testFn score19 (19999 * 19 * total ps19) 1153 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws19_7 : testFn score19 (19999 * 19 * total ps19) 1345 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws19_8 : testFn score19 (19999 * 19 * total ps19) 1537 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws19_9 : testFn score19 (19999 * 19 * total ps19) 1729 59 = true := by
  decide +kernel

private theorem weights19 (w : Nat) (hw₁ : 1 ≤ w) (hw₂ : w < 1 + 1787) :
    100000 * partialSum w ps19 ≤ 19999 * (19 * w * total ps19) := by
  by_cases hsplit : w < 961
  · by_cases hsplit : w < 385
    · by_cases hsplit : w < 193
      · exact windowFn ps19 score19 (total ps19) score19_eq 1 192 w ws19_0 (by omega) (by omega)
      · exact windowFn ps19 score19 (total ps19) score19_eq 193 192 w ws19_1 (by omega) (by omega)
    · by_cases hsplit : w < 577
      · exact windowFn ps19 score19 (total ps19) score19_eq 385 192 w ws19_2 (by omega) (by omega)
      · by_cases hsplit : w < 769
        · exact windowFn ps19 score19 (total ps19) score19_eq 577 192 w ws19_3 (by omega) (by omega)
        · exact windowFn ps19 score19 (total ps19) score19_eq 769 192 w ws19_4 (by omega) (by omega)
  · by_cases hsplit : w < 1345
    · by_cases hsplit : w < 1153
      · exact windowFn ps19 score19 (total ps19) score19_eq 961 192 w ws19_5 (by omega) (by omega)
      · exact windowFn ps19 score19 (total ps19) score19_eq 1153 192 w ws19_6 (by omega) (by omega)
    · by_cases hsplit : w < 1537
      · exact windowFn ps19 score19 (total ps19) score19_eq 1345 192 w ws19_7 (by omega) (by omega)
      · by_cases hsplit : w < 1729
        · exact windowFn ps19 score19 (total ps19) score19_eq 1537 192 w ws19_8 (by omega) (by omega)
        · exact windowFn ps19 score19 (total ps19) score19_eq 1729 59 w ws19_9 (by omega) (by omega)

private theorem group19 {M : Nat} (hlo : 150 ≤ M) (hhi : M ≤ 154) : Target M := by
  have hpieces : checkPieces 144 17 ps19 = true := by decide +kernel
  refine assemble (W := 1787) (by decide) (by decide +kernel) hpieces ?_ ?_ weights19 ?_
  · omega
  · omega
  · decide +kernel

private def ps20 : Pieces :=
  [(625866, 628027, 4240),
  (84776, 90111, 10774),
  (507396, 508447, 16636),
  (715141, 715661, 17445),
  (829029, 832456, 7394),
  (1228071, 1232456, 8658),
  (856588, 858088, 20101),
  (417544, 418437, 14139),
  (1000878, 1002274, 16814),
  (510735, 511605, 29126),
  (630011, 631903, 19368),
  (1004156, 1005295, 10532),
  (994607, 995872, 17160),
  (1212919, 1215789, 8575),
  (101555, 105263, 11467),
  (357998, 358552, 22913),
  (1205071, 1207170, 14929),
  (708375, 708828, 26304),
  (850878, 852856, 12168),
  (634211, 635566, 11976),
  (808730, 810386, 12343)]

private def score20 (w : Nat) : Nat :=
  Nat.add (share w 625866 628027 4240) (Nat.add (share w 84776 90111 10774) (Nat.add (share w 507396 508447 16636) (Nat.add (share w 715141 715661 17445) (Nat.add (share w 829029 832456 7394) (Nat.add (share w 1228071 1232456 8658) (Nat.add (share w 856588 858088 20101) (Nat.add (share w 417544 418437 14139) (Nat.add (share w 1000878 1002274 16814) (Nat.add (share w 510735 511605 29126) (Nat.add (share w 630011 631903 19368) (Nat.add (share w 1004156 1005295 10532) (Nat.add (share w 994607 995872 17160) (Nat.add (share w 1212919 1215789 8575) (Nat.add (share w 101555 105263 11467) (Nat.add (share w 357998 358552 22913) (Nat.add (share w 1205071 1207170 14929) (Nat.add (share w 708375 708828 26304) (Nat.add (share w 850878 852856 12168) (Nat.add (share w 634211 635566 11976) (Nat.add (share w 808730 810386 12343) (0)))))))))))))))))))))
private theorem score20_eq (w : Nat) : score20 w = partialSum w ps20 := rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws20_0 : testFn score20 (19999 * 19 * total ps20) 1 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws20_1 : testFn score20 (19999 * 19 * total ps20) 193 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws20_2 : testFn score20 (19999 * 19 * total ps20) 385 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws20_3 : testFn score20 (19999 * 19 * total ps20) 577 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws20_4 : testFn score20 (19999 * 19 * total ps20) 769 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws20_5 : testFn score20 (19999 * 19 * total ps20) 961 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws20_6 : testFn score20 (19999 * 19 * total ps20) 1153 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws20_7 : testFn score20 (19999 * 19 * total ps20) 1345 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws20_8 : testFn score20 (19999 * 19 * total ps20) 1537 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws20_9 : testFn score20 (19999 * 19 * total ps20) 1729 185 = true := by
  decide +kernel

private theorem weights20 (w : Nat) (hw₁ : 1 ≤ w) (hw₂ : w < 1 + 1913) :
    100000 * partialSum w ps20 ≤ 19999 * (19 * w * total ps20) := by
  by_cases hsplit : w < 961
  · by_cases hsplit : w < 385
    · by_cases hsplit : w < 193
      · exact windowFn ps20 score20 (total ps20) score20_eq 1 192 w ws20_0 (by omega) (by omega)
      · exact windowFn ps20 score20 (total ps20) score20_eq 193 192 w ws20_1 (by omega) (by omega)
    · by_cases hsplit : w < 577
      · exact windowFn ps20 score20 (total ps20) score20_eq 385 192 w ws20_2 (by omega) (by omega)
      · by_cases hsplit : w < 769
        · exact windowFn ps20 score20 (total ps20) score20_eq 577 192 w ws20_3 (by omega) (by omega)
        · exact windowFn ps20 score20 (total ps20) score20_eq 769 192 w ws20_4 (by omega) (by omega)
  · by_cases hsplit : w < 1345
    · by_cases hsplit : w < 1153
      · exact windowFn ps20 score20 (total ps20) score20_eq 961 192 w ws20_5 (by omega) (by omega)
      · exact windowFn ps20 score20 (total ps20) score20_eq 1153 192 w ws20_6 (by omega) (by omega)
    · by_cases hsplit : w < 1537
      · exact windowFn ps20 score20 (total ps20) score20_eq 1345 192 w ws20_7 (by omega) (by omega)
      · by_cases hsplit : w < 1729
        · exact windowFn ps20 score20 (total ps20) score20_eq 1537 192 w ws20_8 (by omega) (by omega)
        · exact windowFn ps20 score20 (total ps20) score20_eq 1729 185 w ws20_9 (by omega) (by omega)

private theorem group20 {M : Nat} (hlo : 155 ≤ M) (hhi : M ≤ 159) : Target M := by
  have hpieces : checkPieces 149 17 ps20 = true := by decide +kernel
  refine assemble (W := 1913) (by decide) (by decide +kernel) hpieces ?_ ?_ weights20 ?_
  · omega
  · omega
  · decide +kernel

private def ps21 : Pieces :=
  [(412539, 413174, 708),
  (845011, 847431, 10625),
  (819236, 821731, 9304),
  (637781, 639097, 32566),
  (494800, 495951, 27842),
  (997808, 999151, 1327),
  (1206657, 1208828, 11916),
  (861245, 862312, 421),
  (1213797, 1216678, 25623),
  (98258, 102167, 6259),
  (839559, 842416, 4325),
  (1004023, 1005138, 14737),
  (507162, 508194, 2153),
  (82024, 87461, 11705),
  (65790, 72755, 1708),
  (488945, 489673, 30557),
  (504102, 505169, 2983),
  (633972, 635316, 15461),
  (994769, 996002, 5172),
  (614561, 616028, 8109),
  (814389, 816464, 12472),
  (500849, 502180, 11805),
  (824304, 827067, 4483),
  (625844, 627954, 11596)]

private def score21 (w : Nat) : Nat :=
  Nat.add (share w 412539 413174 708) (Nat.add (share w 845011 847431 10625) (Nat.add (share w 819236 821731 9304) (Nat.add (share w 637781 639097 32566) (Nat.add (share w 494800 495951 27842) (Nat.add (share w 997808 999151 1327) (Nat.add (share w 1206657 1208828 11916) (Nat.add (share w 861245 862312 421) (Nat.add (share w 1213797 1216678 25623) (Nat.add (share w 98258 102167 6259) (Nat.add (share w 839559 842416 4325) (Nat.add (share w 1004023 1005138 14737) (Nat.add (share w 507162 508194 2153) (Nat.add (share w 82024 87461 11705) (Nat.add (share w 65790 72755 1708) (Nat.add (share w 488945 489673 30557) (Nat.add (share w 504102 505169 2983) (Nat.add (share w 633972 635316 15461) (Nat.add (share w 994769 996002 5172) (Nat.add (share w 614561 616028 8109) (Nat.add (share w 814389 816464 12472) (Nat.add (share w 500849 502180 11805) (Nat.add (share w 824304 827067 4483) (Nat.add (share w 625844 627954 11596) (0))))))))))))))))))))))))
private theorem score21_eq (w : Nat) : score21 w = partialSum w ps21 := rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws21_0 : testFn score21 (19999 * 19 * total ps21) 1 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws21_1 : testFn score21 (19999 * 19 * total ps21) 193 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws21_2 : testFn score21 (19999 * 19 * total ps21) 385 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws21_3 : testFn score21 (19999 * 19 * total ps21) 577 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws21_4 : testFn score21 (19999 * 19 * total ps21) 769 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws21_5 : testFn score21 (19999 * 19 * total ps21) 961 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws21_6 : testFn score21 (19999 * 19 * total ps21) 1153 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws21_7 : testFn score21 (19999 * 19 * total ps21) 1345 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws21_8 : testFn score21 (19999 * 19 * total ps21) 1537 83 = true := by
  decide +kernel

private theorem weights21 (w : Nat) (hw₁ : 1 ≤ w) (hw₂ : w < 1 + 1619) :
    100000 * partialSum w ps21 ≤ 19999 * (19 * w * total ps21) := by
  by_cases hsplit : w < 769
  · by_cases hsplit : w < 385
    · by_cases hsplit : w < 193
      · exact windowFn ps21 score21 (total ps21) score21_eq 1 192 w ws21_0 (by omega) (by omega)
      · exact windowFn ps21 score21 (total ps21) score21_eq 193 192 w ws21_1 (by omega) (by omega)
    · by_cases hsplit : w < 577
      · exact windowFn ps21 score21 (total ps21) score21_eq 385 192 w ws21_2 (by omega) (by omega)
      · exact windowFn ps21 score21 (total ps21) score21_eq 577 192 w ws21_3 (by omega) (by omega)
  · by_cases hsplit : w < 1153
    · by_cases hsplit : w < 961
      · exact windowFn ps21 score21 (total ps21) score21_eq 769 192 w ws21_4 (by omega) (by omega)
      · exact windowFn ps21 score21 (total ps21) score21_eq 961 192 w ws21_5 (by omega) (by omega)
    · by_cases hsplit : w < 1345
      · exact windowFn ps21 score21 (total ps21) score21_eq 1153 192 w ws21_6 (by omega) (by omega)
      · by_cases hsplit : w < 1537
        · exact windowFn ps21 score21 (total ps21) score21_eq 1345 192 w ws21_7 (by omega) (by omega)
        · exact windowFn ps21 score21 (total ps21) score21_eq 1537 83 w ws21_8 (by omega) (by omega)

private theorem group21 {M : Nat} (hlo : 160 ≤ M) (hhi : M ≤ 164) : Target M := by
  have hpieces : checkPieces 154 17 ps21 = true := by decide +kernel
  refine assemble (W := 1619) (by decide) (by decide +kernel) hpieces ?_ ?_ weights21 ?_
  · omega
  · omega
  · decide +kernel

private def ps22 : Pieces :=
  [(79444, 84962, 9458),
  (1072246, 1072755, 6870),
  (810010, 811677, 7798),
  (500823, 502117, 3135),
  (629759, 631427, 13003),
  (1003899, 1004990, 6327),
  (415038, 415854, 8617),
  (510072, 510926, 17645),
  (497846, 499177, 10276),
  (110891, 113533, 5662),
  (994922, 996125, 20031),
  (1215038, 1217927, 19877),
  (95168, 99248, 8052),
  (489262, 489990, 6982),
  (355809, 356325, 4071),
  (1200752, 1202302, 2250),
  (633529, 635077, 19690),
  (506943, 507955, 15994),
  (503973, 505019, 14271),
  (824460, 827302, 7353),
  (412539, 413303, 5019),
  (844573, 846944, 7121),
  (1207653, 1209864, 17679),
  (618573, 620300, 8483),
  (819722, 822164, 20155),
  (637464, 638769, 12911)]

private def score22 (w : Nat) : Nat :=
  Nat.add (share w 79444 84962 9458) (Nat.add (share w 1072246 1072755 6870) (Nat.add (share w 810010 811677 7798) (Nat.add (share w 500823 502117 3135) (Nat.add (share w 629759 631427 13003) (Nat.add (share w 1003899 1004990 6327) (Nat.add (share w 415038 415854 8617) (Nat.add (share w 510072 510926 17645) (Nat.add (share w 497846 499177 10276) (Nat.add (share w 110891 113533 5662) (Nat.add (share w 994922 996125 20031) (Nat.add (share w 1215038 1217927 19877) (Nat.add (share w 95168 99248 8052) (Nat.add (share w 489262 489990 6982) (Nat.add (share w 355809 356325 4071) (Nat.add (share w 1200752 1202302 2250) (Nat.add (share w 633529 635077 19690) (Nat.add (share w 506943 507955 15994) (Nat.add (share w 503973 505019 14271) (Nat.add (share w 824460 827302 7353) (Nat.add (share w 412539 413303 5019) (Nat.add (share w 844573 846944 7121) (Nat.add (share w 1207653 1209864 17679) (Nat.add (share w 618573 620300 8483) (Nat.add (share w 819722 822164 20155) (Nat.add (share w 637464 638769 12911) (0))))))))))))))))))))))))))
private theorem score22_eq (w : Nat) : score22 w = partialSum w ps22 := rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws22_0 : testFn score22 (19999 * 19 * total ps22) 1 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws22_1 : testFn score22 (19999 * 19 * total ps22) 193 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws22_2 : testFn score22 (19999 * 19 * total ps22) 385 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws22_3 : testFn score22 (19999 * 19 * total ps22) 577 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws22_4 : testFn score22 (19999 * 19 * total ps22) 769 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws22_5 : testFn score22 (19999 * 19 * total ps22) 961 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws22_6 : testFn score22 (19999 * 19 * total ps22) 1153 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws22_7 : testFn score22 (19999 * 19 * total ps22) 1345 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws22_8 : testFn score22 (19999 * 19 * total ps22) 1537 175 = true := by
  decide +kernel

private theorem weights22 (w : Nat) (hw₁ : 1 ≤ w) (hw₂ : w < 1 + 1711) :
    100000 * partialSum w ps22 ≤ 19999 * (19 * w * total ps22) := by
  by_cases hsplit : w < 769
  · by_cases hsplit : w < 385
    · by_cases hsplit : w < 193
      · exact windowFn ps22 score22 (total ps22) score22_eq 1 192 w ws22_0 (by omega) (by omega)
      · exact windowFn ps22 score22 (total ps22) score22_eq 193 192 w ws22_1 (by omega) (by omega)
    · by_cases hsplit : w < 577
      · exact windowFn ps22 score22 (total ps22) score22_eq 385 192 w ws22_2 (by omega) (by omega)
      · exact windowFn ps22 score22 (total ps22) score22_eq 577 192 w ws22_3 (by omega) (by omega)
  · by_cases hsplit : w < 1153
    · by_cases hsplit : w < 961
      · exact windowFn ps22 score22 (total ps22) score22_eq 769 192 w ws22_4 (by omega) (by omega)
      · exact windowFn ps22 score22 (total ps22) score22_eq 961 192 w ws22_5 (by omega) (by omega)
    · by_cases hsplit : w < 1345
      · exact windowFn ps22 score22 (total ps22) score22_eq 1153 192 w ws22_6 (by omega) (by omega)
      · by_cases hsplit : w < 1537
        · exact windowFn ps22 score22 (total ps22) score22_eq 1345 192 w ws22_7 (by omega) (by omega)
        · exact windowFn ps22 score22 (total ps22) score22_eq 1537 175 w ws22_8 (by omega) (by omega)

private theorem group22 {M : Nat} (hlo : 165 ≤ M) (hhi : M ≤ 169) : Target M := by
  have hpieces : checkPieces 159 17 ps22 = true := by decide +kernel
  refine assemble (W := 1711) (by decide) (by decide +kernel) hpieces ?_ ?_ weights22 ?_
  · omega
  · omega
  · decide +kernel

private def ps23 : Pieces :=
  [(815346, 817384, 1515),
  (1003782, 1004851, 5024),
  (1209065, 1211323, 20424),
  (1201853, 1203465, 14256),
  (615261, 616677, 5191),
  (107510, 110380, 1519),
  (625803, 627756, 10465),
  (1215819, 1218709, 10693),
  (1000798, 1002081, 7504),
  (497907, 499202, 15601),
  (854461, 856002, 4188),
  (995066, 996240, 20852),
  (77022, 82602, 9656),
  (357927, 358439, 17255),
  (829391, 832535, 2345),
  (492313, 493224, 25835),
  (415038, 415883, 9932),
  (509770, 510616, 8714),
  (849283, 851220, 25986),
  (810791, 812460, 8650),
  (844167, 846491, 7881),
  (633323, 634849, 23056),
  (629531, 631283, 11347),
  (92266, 96491, 9883),
  (506736, 507731, 9457)]

private def score23 (w : Nat) : Nat :=
  Nat.add (share w 815346 817384 1515) (Nat.add (share w 1003782 1004851 5024) (Nat.add (share w 1209065 1211323 20424) (Nat.add (share w 1201853 1203465 14256) (Nat.add (share w 615261 616677 5191) (Nat.add (share w 107510 110380 1519) (Nat.add (share w 625803 627756 10465) (Nat.add (share w 1215819 1218709 10693) (Nat.add (share w 1000798 1002081 7504) (Nat.add (share w 497907 499202 15601) (Nat.add (share w 854461 856002 4188) (Nat.add (share w 995066 996240 20852) (Nat.add (share w 77022 82602 9656) (Nat.add (share w 357927 358439 17255) (Nat.add (share w 829391 832535 2345) (Nat.add (share w 492313 493224 25835) (Nat.add (share w 415038 415883 9932) (Nat.add (share w 509770 510616 8714) (Nat.add (share w 849283 851220 25986) (Nat.add (share w 810791 812460 8650) (Nat.add (share w 844167 846491 7881) (Nat.add (share w 633323 634849 23056) (Nat.add (share w 629531 631283 11347) (Nat.add (share w 92266 96491 9883) (Nat.add (share w 506736 507731 9457) (0)))))))))))))))))))))))))
private theorem score23_eq (w : Nat) : score23 w = partialSum w ps23 := rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws23_0 : testFn score23 (19999 * 19 * total ps23) 1 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws23_1 : testFn score23 (19999 * 19 * total ps23) 193 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws23_2 : testFn score23 (19999 * 19 * total ps23) 385 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws23_3 : testFn score23 (19999 * 19 * total ps23) 577 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws23_4 : testFn score23 (19999 * 19 * total ps23) 769 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws23_5 : testFn score23 (19999 * 19 * total ps23) 961 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws23_6 : testFn score23 (19999 * 19 * total ps23) 1153 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws23_7 : testFn score23 (19999 * 19 * total ps23) 1345 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws23_8 : testFn score23 (19999 * 19 * total ps23) 1537 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws23_9 : testFn score23 (19999 * 19 * total ps23) 1729 35 = true := by
  decide +kernel

private theorem weights23 (w : Nat) (hw₁ : 1 ≤ w) (hw₂ : w < 1 + 1763) :
    100000 * partialSum w ps23 ≤ 19999 * (19 * w * total ps23) := by
  by_cases hsplit : w < 961
  · by_cases hsplit : w < 385
    · by_cases hsplit : w < 193
      · exact windowFn ps23 score23 (total ps23) score23_eq 1 192 w ws23_0 (by omega) (by omega)
      · exact windowFn ps23 score23 (total ps23) score23_eq 193 192 w ws23_1 (by omega) (by omega)
    · by_cases hsplit : w < 577
      · exact windowFn ps23 score23 (total ps23) score23_eq 385 192 w ws23_2 (by omega) (by omega)
      · by_cases hsplit : w < 769
        · exact windowFn ps23 score23 (total ps23) score23_eq 577 192 w ws23_3 (by omega) (by omega)
        · exact windowFn ps23 score23 (total ps23) score23_eq 769 192 w ws23_4 (by omega) (by omega)
  · by_cases hsplit : w < 1345
    · by_cases hsplit : w < 1153
      · exact windowFn ps23 score23 (total ps23) score23_eq 961 192 w ws23_5 (by omega) (by omega)
      · exact windowFn ps23 score23 (total ps23) score23_eq 1153 192 w ws23_6 (by omega) (by omega)
    · by_cases hsplit : w < 1537
      · exact windowFn ps23 score23 (total ps23) score23_eq 1345 192 w ws23_7 (by omega) (by omega)
      · by_cases hsplit : w < 1729
        · exact windowFn ps23 score23 (total ps23) score23_eq 1537 192 w ws23_8 (by omega) (by omega)
        · exact windowFn ps23 score23 (total ps23) score23_eq 1729 35 w ws23_9 (by omega) (by omega)

private theorem group23 {M : Nat} (hlo : 170 ≤ M) (hhi : M ≤ 174) : Target M := by
  have hpieces : checkPieces 164 17 ps23 = true := by decide +kernel
  refine assemble (W := 1763) (by decide) (by decide +kernel) hpieces ?_ ?_ weights23 ?_
  · omega
  · omega
  · decide +kernel

private def ps24 : Pieces :=
  [(119122, 120910, 5039),
  (853716, 855263, 9701),
  (419836, 420480, 12809),
  (74744, 80369, 10628),
  (825036, 827623, 5874),
  (625765, 627696, 14495),
  (1009542, 1010209, 13006),
  (806730, 808049, 6254),
  (848723, 850640, 9673),
  (992563, 993382, 14563),
  (359952, 360380, 32915),
  (1203414, 1205108, 21842),
  (995203, 996349, 16244),
  (834103, 837126, 3267),
  (713026, 713533, 14104),
  (89536, 93883, 7180),
  (640300, 641357, 16999),
  (997987, 999226, 8287),
  (989734, 990345, 21356),
  (615474, 616873, 27489),
  (503738, 504745, 19091),
  (1209955, 1212239, 16190),
  (1223542, 1227032, 4465),
  (815933, 817943, 16482),
  (495229, 496306, 13827)]

private def score24 (w : Nat) : Nat :=
  Nat.add (share w 119122 120910 5039) (Nat.add (share w 853716 855263 9701) (Nat.add (share w 419836 420480 12809) (Nat.add (share w 74744 80369 10628) (Nat.add (share w 825036 827623 5874) (Nat.add (share w 625765 627696 14495) (Nat.add (share w 1009542 1010209 13006) (Nat.add (share w 806730 808049 6254) (Nat.add (share w 848723 850640 9673) (Nat.add (share w 992563 993382 14563) (Nat.add (share w 359952 360380 32915) (Nat.add (share w 1203414 1205108 21842) (Nat.add (share w 995203 996349 16244) (Nat.add (share w 834103 837126 3267) (Nat.add (share w 713026 713533 14104) (Nat.add (share w 89536 93883 7180) (Nat.add (share w 640300 641357 16999) (Nat.add (share w 997987 999226 8287) (Nat.add (share w 989734 990345 21356) (Nat.add (share w 615474 616873 27489) (Nat.add (share w 503738 504745 19091) (Nat.add (share w 1209955 1212239 16190) (Nat.add (share w 1223542 1227032 4465) (Nat.add (share w 815933 817943 16482) (Nat.add (share w 495229 496306 13827) (0)))))))))))))))))))))))))
private theorem score24_eq (w : Nat) : score24 w = partialSum w ps24 := rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws24_0 : testFn score24 (19999 * 19 * total ps24) 1 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws24_1 : testFn score24 (19999 * 19 * total ps24) 193 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws24_2 : testFn score24 (19999 * 19 * total ps24) 385 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws24_3 : testFn score24 (19999 * 19 * total ps24) 577 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws24_4 : testFn score24 (19999 * 19 * total ps24) 769 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws24_5 : testFn score24 (19999 * 19 * total ps24) 961 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws24_6 : testFn score24 (19999 * 19 * total ps24) 1153 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws24_7 : testFn score24 (19999 * 19 * total ps24) 1345 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws24_8 : testFn score24 (19999 * 19 * total ps24) 1537 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws24_9 : testFn score24 (19999 * 19 * total ps24) 1729 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws24_10 : testFn score24 (19999 * 19 * total ps24) 1921 178 = true := by
  decide +kernel

private theorem weights24 (w : Nat) (hw₁ : 1 ≤ w) (hw₂ : w < 1 + 2098) :
    100000 * partialSum w ps24 ≤ 19999 * (19 * w * total ps24) := by
  by_cases hsplit : w < 961
  · by_cases hsplit : w < 385
    · by_cases hsplit : w < 193
      · exact windowFn ps24 score24 (total ps24) score24_eq 1 192 w ws24_0 (by omega) (by omega)
      · exact windowFn ps24 score24 (total ps24) score24_eq 193 192 w ws24_1 (by omega) (by omega)
    · by_cases hsplit : w < 577
      · exact windowFn ps24 score24 (total ps24) score24_eq 385 192 w ws24_2 (by omega) (by omega)
      · by_cases hsplit : w < 769
        · exact windowFn ps24 score24 (total ps24) score24_eq 577 192 w ws24_3 (by omega) (by omega)
        · exact windowFn ps24 score24 (total ps24) score24_eq 769 192 w ws24_4 (by omega) (by omega)
  · by_cases hsplit : w < 1537
    · by_cases hsplit : w < 1153
      · exact windowFn ps24 score24 (total ps24) score24_eq 961 192 w ws24_5 (by omega) (by omega)
      · by_cases hsplit : w < 1345
        · exact windowFn ps24 score24 (total ps24) score24_eq 1153 192 w ws24_6 (by omega) (by omega)
        · exact windowFn ps24 score24 (total ps24) score24_eq 1345 192 w ws24_7 (by omega) (by omega)
    · by_cases hsplit : w < 1729
      · exact windowFn ps24 score24 (total ps24) score24_eq 1537 192 w ws24_8 (by omega) (by omega)
      · by_cases hsplit : w < 1921
        · exact windowFn ps24 score24 (total ps24) score24_eq 1729 192 w ws24_9 (by omega) (by omega)
        · exact windowFn ps24 score24 (total ps24) score24_eq 1921 178 w ws24_10 (by omega) (by omega)

private theorem group24 {M : Nat} (hlo : 175 ≤ M) (hhi : M ≤ 179) : Target M := by
  have hpieces : checkPieces 169 17 ps24 = true := by decide +kernel
  refine assemble (W := 2098) (by decide) (by decide +kernel) hpieces ?_ ?_ weights24 ?_
  · omega
  · omega
  · decide +kernel

private def ps25 : Pieces :=
  [(1211219, 1213533, 24177),
  (838816, 841412, 4425),
  (415143, 415910, 9222),
  (1224377, 1227819, 4110),
  (1009271, 1009938, 6339),
  (72596, 78254, 5827),
  (101331, 104570, 5094),
  (503630, 504619, 4445),
  (495357, 496411, 16139),
  (632941, 634224, 6785),
  (615677, 617059, 8761),
  (86964, 91412, 11360),
  (995332, 996451, 18391),
  (843610, 845864, 8424),
  (807575, 808911, 5341),
  (506358, 507317, 4749),
  (1003569, 1004594, 9755),
  (834090, 837066, 3725),
  (811871, 813533, 9990),
  (417423, 418207, 4188),
  (857895, 859092, 2691),
  (820803, 823116, 13610),
  (490115, 490833, 11257),
  (707237, 707602, 10709),
  (1204400, 1206140, 17188),
  (1000752, 1001970, 13693),
  (619114, 620725, 15347),
  (509218, 510045, 17498),
  (636337, 637597, 27582),
  (622390, 624252, 2987)]

private def score25 (w : Nat) : Nat :=
  Nat.add (share w 1211219 1213533 24177) (Nat.add (share w 838816 841412 4425) (Nat.add (share w 415143 415910 9222) (Nat.add (share w 1224377 1227819 4110) (Nat.add (share w 1009271 1009938 6339) (Nat.add (share w 72596 78254 5827) (Nat.add (share w 101331 104570 5094) (Nat.add (share w 503630 504619 4445) (Nat.add (share w 495357 496411 16139) (Nat.add (share w 632941 634224 6785) (Nat.add (share w 615677 617059 8761) (Nat.add (share w 86964 91412 11360) (Nat.add (share w 995332 996451 18391) (Nat.add (share w 843610 845864 8424) (Nat.add (share w 807575 808911 5341) (Nat.add (share w 506358 507317 4749) (Nat.add (share w 1003569 1004594 9755) (Nat.add (share w 834090 837066 3725) (Nat.add (share w 811871 813533 9990) (Nat.add (share w 417423 418207 4188) (Nat.add (share w 857895 859092 2691) (Nat.add (share w 820803 823116 13610) (Nat.add (share w 490115 490833 11257) (Nat.add (share w 707237 707602 10709) (Nat.add (share w 1204400 1206140 17188) (Nat.add (share w 1000752 1001970 13693) (Nat.add (share w 619114 620725 15347) (Nat.add (share w 509218 510045 17498) (Nat.add (share w 636337 637597 27582) (Nat.add (share w 622390 624252 2987) (0))))))))))))))))))))))))))))))
private theorem score25_eq (w : Nat) : score25 w = partialSum w ps25 := rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws25_0 : testFn score25 (19999 * 19 * total ps25) 1 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws25_1 : testFn score25 (19999 * 19 * total ps25) 193 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws25_2 : testFn score25 (19999 * 19 * total ps25) 385 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws25_3 : testFn score25 (19999 * 19 * total ps25) 577 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws25_4 : testFn score25 (19999 * 19 * total ps25) 769 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws25_5 : testFn score25 (19999 * 19 * total ps25) 961 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws25_6 : testFn score25 (19999 * 19 * total ps25) 1153 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws25_7 : testFn score25 (19999 * 19 * total ps25) 1345 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws25_8 : testFn score25 (19999 * 19 * total ps25) 1537 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws25_9 : testFn score25 (19999 * 19 * total ps25) 1729 137 = true := by
  decide +kernel

private theorem weights25 (w : Nat) (hw₁ : 1 ≤ w) (hw₂ : w < 1 + 1865) :
    100000 * partialSum w ps25 ≤ 19999 * (19 * w * total ps25) := by
  by_cases hsplit : w < 961
  · by_cases hsplit : w < 385
    · by_cases hsplit : w < 193
      · exact windowFn ps25 score25 (total ps25) score25_eq 1 192 w ws25_0 (by omega) (by omega)
      · exact windowFn ps25 score25 (total ps25) score25_eq 193 192 w ws25_1 (by omega) (by omega)
    · by_cases hsplit : w < 577
      · exact windowFn ps25 score25 (total ps25) score25_eq 385 192 w ws25_2 (by omega) (by omega)
      · by_cases hsplit : w < 769
        · exact windowFn ps25 score25 (total ps25) score25_eq 577 192 w ws25_3 (by omega) (by omega)
        · exact windowFn ps25 score25 (total ps25) score25_eq 769 192 w ws25_4 (by omega) (by omega)
  · by_cases hsplit : w < 1345
    · by_cases hsplit : w < 1153
      · exact windowFn ps25 score25 (total ps25) score25_eq 961 192 w ws25_5 (by omega) (by omega)
      · exact windowFn ps25 score25 (total ps25) score25_eq 1153 192 w ws25_6 (by omega) (by omega)
    · by_cases hsplit : w < 1537
      · exact windowFn ps25 score25 (total ps25) score25_eq 1345 192 w ws25_7 (by omega) (by omega)
      · by_cases hsplit : w < 1729
        · exact windowFn ps25 score25 (total ps25) score25_eq 1537 192 w ws25_8 (by omega) (by omega)
        · exact windowFn ps25 score25 (total ps25) score25_eq 1729 137 w ws25_9 (by omega) (by omega)

private theorem group25 {M : Nat} (hlo : 180 ≤ M) (hhi : M ≤ 184) : Target M := by
  have hpieces : checkPieces 174 17 ps25 = true := by decide +kernel
  refine assemble (W := 1865) (by decide) (by decide +kernel) hpieces ?_ ?_ weights25 ?_
  · omega
  · omega
  · decide +kernel

private def ps26 : Pieces :=
  [(852691, 854240, 4642),
  (492910, 493782, 25294),
  (816744, 818713, 5174),
  (84534, 89068, 10779),
  (1212019, 1214348, 26244),
  (1218624, 1221491, 3411),
  (636087, 637335, 23633),
  (1205803, 1207602, 16175),
  (508965, 509782, 19058),
  (98501, 101889, 15090),
  (1003471, 1004476, 11913),
  (632592, 634033, 15857),
  (847954, 849837, 7549),
  (1006322, 1007164, 16033),
  (500731, 501899, 13236),
  (843269, 845479, 9338),
  (354093, 354472, 26339),
  (622444, 624269, 12837),
  (821188, 823287, 15340),
  (995454, 996548, 19599),
  (619235, 620820, 9116),
  (834065, 836950, 5397)]

private def score26 (w : Nat) : Nat :=
  Nat.add (share w 852691 854240 4642) (Nat.add (share w 492910 493782 25294) (Nat.add (share w 816744 818713 5174) (Nat.add (share w 84534 89068 10779) (Nat.add (share w 1212019 1214348 26244) (Nat.add (share w 1218624 1221491 3411) (Nat.add (share w 636087 637335 23633) (Nat.add (share w 1205803 1207602 16175) (Nat.add (share w 508965 509782 19058) (Nat.add (share w 98501 101889 15090) (Nat.add (share w 1003471 1004476 11913) (Nat.add (share w 632592 634033 15857) (Nat.add (share w 847954 849837 7549) (Nat.add (share w 1006322 1007164 16033) (Nat.add (share w 500731 501899 13236) (Nat.add (share w 843269 845479 9338) (Nat.add (share w 354093 354472 26339) (Nat.add (share w 622444 624269 12837) (Nat.add (share w 821188 823287 15340) (Nat.add (share w 995454 996548 19599) (Nat.add (share w 619235 620820 9116) (Nat.add (share w 834065 836950 5397) (0))))))))))))))))))))))
private theorem score26_eq (w : Nat) : score26 w = partialSum w ps26 := rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws26_0 : testFn score26 (19999 * 19 * total ps26) 1 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws26_1 : testFn score26 (19999 * 19 * total ps26) 193 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws26_2 : testFn score26 (19999 * 19 * total ps26) 385 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws26_3 : testFn score26 (19999 * 19 * total ps26) 577 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws26_4 : testFn score26 (19999 * 19 * total ps26) 769 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws26_5 : testFn score26 (19999 * 19 * total ps26) 961 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws26_6 : testFn score26 (19999 * 19 * total ps26) 1153 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws26_7 : testFn score26 (19999 * 19 * total ps26) 1345 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws26_8 : testFn score26 (19999 * 19 * total ps26) 1537 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws26_9 : testFn score26 (19999 * 19 * total ps26) 1729 187 = true := by
  decide +kernel

private theorem weights26 (w : Nat) (hw₁ : 1 ≤ w) (hw₂ : w < 1 + 1915) :
    100000 * partialSum w ps26 ≤ 19999 * (19 * w * total ps26) := by
  by_cases hsplit : w < 961
  · by_cases hsplit : w < 385
    · by_cases hsplit : w < 193
      · exact windowFn ps26 score26 (total ps26) score26_eq 1 192 w ws26_0 (by omega) (by omega)
      · exact windowFn ps26 score26 (total ps26) score26_eq 193 192 w ws26_1 (by omega) (by omega)
    · by_cases hsplit : w < 577
      · exact windowFn ps26 score26 (total ps26) score26_eq 385 192 w ws26_2 (by omega) (by omega)
      · by_cases hsplit : w < 769
        · exact windowFn ps26 score26 (total ps26) score26_eq 577 192 w ws26_3 (by omega) (by omega)
        · exact windowFn ps26 score26 (total ps26) score26_eq 769 192 w ws26_4 (by omega) (by omega)
  · by_cases hsplit : w < 1345
    · by_cases hsplit : w < 1153
      · exact windowFn ps26 score26 (total ps26) score26_eq 961 192 w ws26_5 (by omega) (by omega)
      · exact windowFn ps26 score26 (total ps26) score26_eq 1153 192 w ws26_6 (by omega) (by omega)
    · by_cases hsplit : w < 1537
      · exact windowFn ps26 score26 (total ps26) score26_eq 1345 192 w ws26_7 (by omega) (by omega)
      · by_cases hsplit : w < 1729
        · exact windowFn ps26 score26 (total ps26) score26_eq 1537 192 w ws26_8 (by omega) (by omega)
        · exact windowFn ps26 score26 (total ps26) score26_eq 1729 187 w ws26_9 (by omega) (by omega)

private theorem group26 {M : Nat} (hlo : 185 ≤ M) (hhi : M ≤ 189) : Target M := by
  have hpieces : checkPieces 179 17 ps26 = true := by decide +kernel
  refine assemble (W := 1915) (by decide) (by decide +kernel) hpieces ?_ ?_ weights26 ?_
  · omega
  · omega
  · decide +kernel

private def ps27 : Pieces :=
  [(813158, 814502, 2328),
  (417375, 418113, 7984),
  (490611, 491321, 11933),
  (632428, 633849, 18843),
  (1000712, 1001870, 13953),
  (622496, 624284, 7742),
  (821372, 823613, 11442),
  (109411, 111842, 5606),
  (995570, 996640, 21761),
  (1225658, 1229018, 3633),
  (616240, 617572, 16667),
  (609805, 610697, 8884),
  (817245, 819185, 18789),
  (619352, 620910, 10941),
  (808746, 810099, 6900),
  (1206692, 1208524, 22499),
  (95824, 99342, 11469),
  (1006150, 1006981, 22050),
  (1003378, 1004363, 20518),
  (1213158, 1215504, 19852),
  (508726, 509532, 16814),
  (68650, 74342, 1864),
  (852063, 853610, 16447),
  (357840, 358299, 13981),
  (82237, 86842, 7690)]

private def score27 (w : Nat) : Nat :=
  Nat.add (share w 813158 814502 2328) (Nat.add (share w 417375 418113 7984) (Nat.add (share w 490611 491321 11933) (Nat.add (share w 632428 633849 18843) (Nat.add (share w 1000712 1001870 13953) (Nat.add (share w 622496 624284 7742) (Nat.add (share w 821372 823613 11442) (Nat.add (share w 109411 111842 5606) (Nat.add (share w 995570 996640 21761) (Nat.add (share w 1225658 1229018 3633) (Nat.add (share w 616240 617572 16667) (Nat.add (share w 609805 610697 8884) (Nat.add (share w 817245 819185 18789) (Nat.add (share w 619352 620910 10941) (Nat.add (share w 808746 810099 6900) (Nat.add (share w 1206692 1208524 22499) (Nat.add (share w 95824 99342 11469) (Nat.add (share w 1006150 1006981 22050) (Nat.add (share w 1003378 1004363 20518) (Nat.add (share w 1213158 1215504 19852) (Nat.add (share w 508726 509532 16814) (Nat.add (share w 68650 74342 1864) (Nat.add (share w 852063 853610 16447) (Nat.add (share w 357840 358299 13981) (Nat.add (share w 82237 86842 7690) (0)))))))))))))))))))))))))
private theorem score27_eq (w : Nat) : score27 w = partialSum w ps27 := rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws27_0 : testFn score27 (19999 * 19 * total ps27) 1 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws27_1 : testFn score27 (19999 * 19 * total ps27) 193 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws27_2 : testFn score27 (19999 * 19 * total ps27) 385 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws27_3 : testFn score27 (19999 * 19 * total ps27) 577 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws27_4 : testFn score27 (19999 * 19 * total ps27) 769 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws27_5 : testFn score27 (19999 * 19 * total ps27) 961 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws27_6 : testFn score27 (19999 * 19 * total ps27) 1153 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws27_7 : testFn score27 (19999 * 19 * total ps27) 1345 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws27_8 : testFn score27 (19999 * 19 * total ps27) 1537 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws27_9 : testFn score27 (19999 * 19 * total ps27) 1729 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws27_10 : testFn score27 (19999 * 19 * total ps27) 1921 48 = true := by
  decide +kernel

private theorem weights27 (w : Nat) (hw₁ : 1 ≤ w) (hw₂ : w < 1 + 1968) :
    100000 * partialSum w ps27 ≤ 19999 * (19 * w * total ps27) := by
  by_cases hsplit : w < 961
  · by_cases hsplit : w < 385
    · by_cases hsplit : w < 193
      · exact windowFn ps27 score27 (total ps27) score27_eq 1 192 w ws27_0 (by omega) (by omega)
      · exact windowFn ps27 score27 (total ps27) score27_eq 193 192 w ws27_1 (by omega) (by omega)
    · by_cases hsplit : w < 577
      · exact windowFn ps27 score27 (total ps27) score27_eq 385 192 w ws27_2 (by omega) (by omega)
      · by_cases hsplit : w < 769
        · exact windowFn ps27 score27 (total ps27) score27_eq 577 192 w ws27_3 (by omega) (by omega)
        · exact windowFn ps27 score27 (total ps27) score27_eq 769 192 w ws27_4 (by omega) (by omega)
  · by_cases hsplit : w < 1537
    · by_cases hsplit : w < 1153
      · exact windowFn ps27 score27 (total ps27) score27_eq 961 192 w ws27_5 (by omega) (by omega)
      · by_cases hsplit : w < 1345
        · exact windowFn ps27 score27 (total ps27) score27_eq 1153 192 w ws27_6 (by omega) (by omega)
        · exact windowFn ps27 score27 (total ps27) score27_eq 1345 192 w ws27_7 (by omega) (by omega)
    · by_cases hsplit : w < 1729
      · exact windowFn ps27 score27 (total ps27) score27_eq 1537 192 w ws27_8 (by omega) (by omega)
      · by_cases hsplit : w < 1921
        · exact windowFn ps27 score27 (total ps27) score27_eq 1729 192 w ws27_9 (by omega) (by omega)
        · exact windowFn ps27 score27 (total ps27) score27_eq 1921 48 w ws27_10 (by omega) (by omega)

private theorem group27 {M : Nat} (hlo : 190 ≤ M) (hhi : M ≤ 194) : Target M := by
  have hpieces : checkPieces 184 17 ps27 = true := by decide +kernel
  refine assemble (W := 1968) (by decide) (by decide +kernel) hpieces ?_ ?_ weights27 ?_
  · omega
  · omega
  · decide +kernel

private def ps28 : Pieces :=
  [(613391, 614494, 12690),
  (821724, 823918, 14726),
  (825772, 828254, 1017),
  (616412, 617728, 8153),
  (132972, 133504, 32655),
  (1008543, 1009204, 7817),
  (93289, 96919, 12831),
  (1226136, 1229462, 5162),
  (80062, 84724, 7142),
  (622594, 624314, 19143),
  (813457, 815096, 19262),
  (632272, 633504, 20437),
  (508498, 509295, 21306),
  (503342, 504277, 30650),
  (1003290, 1004256, 18270),
  (66834, 72528, 3535),
  (809469, 810829, 5283),
  (1213881, 1216235, 18161),
  (1207959, 1209833, 21387),
  (490842, 491546, 15839),
  (995680, 996727, 14249),
  (498168, 499307, 4808),
  (847258, 849105, 14300)]

private def score28 (w : Nat) : Nat :=
  Nat.add (share w 613391 614494 12690) (Nat.add (share w 821724 823918 14726) (Nat.add (share w 825772 828254 1017) (Nat.add (share w 616412 617728 8153) (Nat.add (share w 132972 133504 32655) (Nat.add (share w 1008543 1009204 7817) (Nat.add (share w 93289 96919 12831) (Nat.add (share w 1226136 1229462 5162) (Nat.add (share w 80062 84724 7142) (Nat.add (share w 622594 624314 19143) (Nat.add (share w 813457 815096 19262) (Nat.add (share w 632272 633504 20437) (Nat.add (share w 508498 509295 21306) (Nat.add (share w 503342 504277 30650) (Nat.add (share w 1003290 1004256 18270) (Nat.add (share w 66834 72528 3535) (Nat.add (share w 809469 810829 5283) (Nat.add (share w 1213881 1216235 18161) (Nat.add (share w 1207959 1209833 21387) (Nat.add (share w 490842 491546 15839) (Nat.add (share w 995680 996727 14249) (Nat.add (share w 498168 499307 4808) (Nat.add (share w 847258 849105 14300) (0)))))))))))))))))))))))
private theorem score28_eq (w : Nat) : score28 w = partialSum w ps28 := rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws28_0 : testFn score28 (19999 * 19 * total ps28) 1 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws28_1 : testFn score28 (19999 * 19 * total ps28) 193 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws28_2 : testFn score28 (19999 * 19 * total ps28) 385 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws28_3 : testFn score28 (19999 * 19 * total ps28) 577 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws28_4 : testFn score28 (19999 * 19 * total ps28) 769 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws28_5 : testFn score28 (19999 * 19 * total ps28) 961 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws28_6 : testFn score28 (19999 * 19 * total ps28) 1153 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws28_7 : testFn score28 (19999 * 19 * total ps28) 1345 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws28_8 : testFn score28 (19999 * 19 * total ps28) 1537 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws28_9 : testFn score28 (19999 * 19 * total ps28) 1729 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws28_10 : testFn score28 (19999 * 19 * total ps28) 1921 98 = true := by
  decide +kernel

private theorem weights28 (w : Nat) (hw₁ : 1 ≤ w) (hw₂ : w < 1 + 2018) :
    100000 * partialSum w ps28 ≤ 19999 * (19 * w * total ps28) := by
  by_cases hsplit : w < 961
  · by_cases hsplit : w < 385
    · by_cases hsplit : w < 193
      · exact windowFn ps28 score28 (total ps28) score28_eq 1 192 w ws28_0 (by omega) (by omega)
      · exact windowFn ps28 score28 (total ps28) score28_eq 193 192 w ws28_1 (by omega) (by omega)
    · by_cases hsplit : w < 577
      · exact windowFn ps28 score28 (total ps28) score28_eq 385 192 w ws28_2 (by omega) (by omega)
      · by_cases hsplit : w < 769
        · exact windowFn ps28 score28 (total ps28) score28_eq 577 192 w ws28_3 (by omega) (by omega)
        · exact windowFn ps28 score28 (total ps28) score28_eq 769 192 w ws28_4 (by omega) (by omega)
  · by_cases hsplit : w < 1537
    · by_cases hsplit : w < 1153
      · exact windowFn ps28 score28 (total ps28) score28_eq 961 192 w ws28_5 (by omega) (by omega)
      · by_cases hsplit : w < 1345
        · exact windowFn ps28 score28 (total ps28) score28_eq 1153 192 w ws28_6 (by omega) (by omega)
        · exact windowFn ps28 score28 (total ps28) score28_eq 1345 192 w ws28_7 (by omega) (by omega)
    · by_cases hsplit : w < 1729
      · exact windowFn ps28 score28 (total ps28) score28_eq 1537 192 w ws28_8 (by omega) (by omega)
      · by_cases hsplit : w < 1921
        · exact windowFn ps28 score28 (total ps28) score28_eq 1729 192 w ws28_9 (by omega) (by omega)
        · exact windowFn ps28 score28 (total ps28) score28_eq 1921 98 w ws28_10 (by omega) (by omega)

private theorem group28 {M : Nat} (hlo : 195 ≤ M) (hhi : M ≤ 199) : Target M := by
  have hpieces : checkPieces 189 17 ps28 = true := by decide +kernel
  refine assemble (W := 2018) (by decide) (by decide +kernel) hpieces ?_ ?_ weights28 ?_
  · omega
  · omega
  · decide +kernel

private def ps29 : Pieces :=
  [(495805, 496777, 17700),
  (491061, 491759, 37644),
  (616578, 617878, 29874),
  (714958, 715380, 8421),
  (814027, 815655, 15596),
  (805922, 807017, 6175),
  (1214913, 1217273, 22730),
  (415276, 416002, 9313),
  (822056, 824064, 6919),
  (995785, 996810, 17713),
  (498212, 499325, 15962),
  (508283, 509070, 26174),
  (77998, 82706, 6341),
  (90885, 94611, 18826),
  (622640, 624328, 18335),
  (638427, 639460, 7123),
  (851194, 852732, 20829),
  (1208764, 1210661, 21368),
  (613614, 614709, 17391),
  (846829, 848652, 12024)]

private def score29 (w : Nat) : Nat :=
  Nat.add (share w 495805 496777 17700) (Nat.add (share w 491061 491759 37644) (Nat.add (share w 616578 617878 29874) (Nat.add (share w 714958 715380 8421) (Nat.add (share w 814027 815655 15596) (Nat.add (share w 805922 807017 6175) (Nat.add (share w 1214913 1217273 22730) (Nat.add (share w 415276 416002 9313) (Nat.add (share w 822056 824064 6919) (Nat.add (share w 995785 996810 17713) (Nat.add (share w 498212 499325 15962) (Nat.add (share w 508283 509070 26174) (Nat.add (share w 77998 82706 6341) (Nat.add (share w 90885 94611 18826) (Nat.add (share w 622640 624328 18335) (Nat.add (share w 638427 639460 7123) (Nat.add (share w 851194 852732 20829) (Nat.add (share w 1208764 1210661 21368) (Nat.add (share w 613614 614709 17391) (Nat.add (share w 846829 848652 12024) (0))))))))))))))))))))
private theorem score29_eq (w : Nat) : score29 w = partialSum w ps29 := rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws29_0 : testFn score29 (19999 * 19 * total ps29) 1 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws29_1 : testFn score29 (19999 * 19 * total ps29) 193 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws29_2 : testFn score29 (19999 * 19 * total ps29) 385 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws29_3 : testFn score29 (19999 * 19 * total ps29) 577 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws29_4 : testFn score29 (19999 * 19 * total ps29) 769 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws29_5 : testFn score29 (19999 * 19 * total ps29) 961 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws29_6 : testFn score29 (19999 * 19 * total ps29) 1153 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws29_7 : testFn score29 (19999 * 19 * total ps29) 1345 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws29_8 : testFn score29 (19999 * 19 * total ps29) 1537 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws29_9 : testFn score29 (19999 * 19 * total ps29) 1729 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws29_10 : testFn score29 (19999 * 19 * total ps29) 1921 143 = true := by
  decide +kernel

private theorem weights29 (w : Nat) (hw₁ : 1 ≤ w) (hw₂ : w < 1 + 2063) :
    100000 * partialSum w ps29 ≤ 19999 * (19 * w * total ps29) := by
  by_cases hsplit : w < 961
  · by_cases hsplit : w < 385
    · by_cases hsplit : w < 193
      · exact windowFn ps29 score29 (total ps29) score29_eq 1 192 w ws29_0 (by omega) (by omega)
      · exact windowFn ps29 score29 (total ps29) score29_eq 193 192 w ws29_1 (by omega) (by omega)
    · by_cases hsplit : w < 577
      · exact windowFn ps29 score29 (total ps29) score29_eq 385 192 w ws29_2 (by omega) (by omega)
      · by_cases hsplit : w < 769
        · exact windowFn ps29 score29 (total ps29) score29_eq 577 192 w ws29_3 (by omega) (by omega)
        · exact windowFn ps29 score29 (total ps29) score29_eq 769 192 w ws29_4 (by omega) (by omega)
  · by_cases hsplit : w < 1537
    · by_cases hsplit : w < 1153
      · exact windowFn ps29 score29 (total ps29) score29_eq 961 192 w ws29_5 (by omega) (by omega)
      · by_cases hsplit : w < 1345
        · exact windowFn ps29 score29 (total ps29) score29_eq 1153 192 w ws29_6 (by omega) (by omega)
        · exact windowFn ps29 score29 (total ps29) score29_eq 1345 192 w ws29_7 (by omega) (by omega)
    · by_cases hsplit : w < 1729
      · exact windowFn ps29 score29 (total ps29) score29_eq 1537 192 w ws29_8 (by omega) (by omega)
      · by_cases hsplit : w < 1921
        · exact windowFn ps29 score29 (total ps29) score29_eq 1729 192 w ws29_9 (by omega) (by omega)
        · exact windowFn ps29 score29 (total ps29) score29_eq 1921 143 w ws29_10 (by omega) (by omega)

private theorem group29 {M : Nat} (hlo : 200 ≤ M) (hhi : M ≤ 204) : Target M := by
  have hpieces : checkPieces 194 17 ps29 = true := by decide +kernel
  refine assemble (W := 2063) (by decide) (by decide +kernel) hpieces ?_ ?_ weights29 ?_
  · omega
  · omega
  · decide +kernel

private def ps30 : Pieces :=
  [(806690, 807803, 6916),
  (995885, 996888, 22431),
  (850658, 852188, 21977),
  (619774, 621235, 16807),
  (631840, 633185, 16625),
  (88601, 92411, 15221),
  (76039, 80783, 8855),
  (1209915, 1211842, 17741),
  (810477, 811842, 16687),
  (1000658, 1001737, 19244),
  (1215569, 1217931, 10844),
  (1203886, 1205368, 10277),
  (818372, 820240, 4710),
  (610947, 611842, 114),
  (505575, 506454, 2235),
  (616892, 618160, 13434),
  (628802, 630226, 9054),
  (991187, 991801, 11269),
  (415316, 416021, 32130),
  (1198287, 1199342, 10301),
  (417312, 417992, 745),
  (491270, 491962, 16594),
  (846426, 848225, 15065),
  (1003127, 1004058, 5241),
  (1221543, 1224342, 5038),
  (508078, 508855, 24511),
  (498254, 499342, 11439)]

private def score30 (w : Nat) : Nat :=
  Nat.add (share w 806690 807803 6916) (Nat.add (share w 995885 996888 22431) (Nat.add (share w 850658 852188 21977) (Nat.add (share w 619774 621235 16807) (Nat.add (share w 631840 633185 16625) (Nat.add (share w 88601 92411 15221) (Nat.add (share w 76039 80783 8855) (Nat.add (share w 1209915 1211842 17741) (Nat.add (share w 810477 811842 16687) (Nat.add (share w 1000658 1001737 19244) (Nat.add (share w 1215569 1217931 10844) (Nat.add (share w 1203886 1205368 10277) (Nat.add (share w 818372 820240 4710) (Nat.add (share w 610947 611842 114) (Nat.add (share w 505575 506454 2235) (Nat.add (share w 616892 618160 13434) (Nat.add (share w 628802 630226 9054) (Nat.add (share w 991187 991801 11269) (Nat.add (share w 415316 416021 32130) (Nat.add (share w 1198287 1199342 10301) (Nat.add (share w 417312 417992 745) (Nat.add (share w 491270 491962 16594) (Nat.add (share w 846426 848225 15065) (Nat.add (share w 1003127 1004058 5241) (Nat.add (share w 1221543 1224342 5038) (Nat.add (share w 508078 508855 24511) (Nat.add (share w 498254 499342 11439) (0)))))))))))))))))))))))))))
private theorem score30_eq (w : Nat) : score30 w = partialSum w ps30 := rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws30_0 : testFn score30 (19999 * 19 * total ps30) 1 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws30_1 : testFn score30 (19999 * 19 * total ps30) 193 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws30_2 : testFn score30 (19999 * 19 * total ps30) 385 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws30_3 : testFn score30 (19999 * 19 * total ps30) 577 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws30_4 : testFn score30 (19999 * 19 * total ps30) 769 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws30_5 : testFn score30 (19999 * 19 * total ps30) 961 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws30_6 : testFn score30 (19999 * 19 * total ps30) 1153 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws30_7 : testFn score30 (19999 * 19 * total ps30) 1345 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws30_8 : testFn score30 (19999 * 19 * total ps30) 1537 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws30_9 : testFn score30 (19999 * 19 * total ps30) 1729 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws30_10 : testFn score30 (19999 * 19 * total ps30) 1921 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws30_11 : testFn score30 (19999 * 19 * total ps30) 2113 9 = true := by
  decide +kernel

private theorem weights30 (w : Nat) (hw₁ : 1 ≤ w) (hw₂ : w < 1 + 2121) :
    100000 * partialSum w ps30 ≤ 19999 * (19 * w * total ps30) := by
  by_cases hsplit : w < 1153
  · by_cases hsplit : w < 577
    · by_cases hsplit : w < 193
      · exact windowFn ps30 score30 (total ps30) score30_eq 1 192 w ws30_0 (by omega) (by omega)
      · by_cases hsplit : w < 385
        · exact windowFn ps30 score30 (total ps30) score30_eq 193 192 w ws30_1 (by omega) (by omega)
        · exact windowFn ps30 score30 (total ps30) score30_eq 385 192 w ws30_2 (by omega) (by omega)
    · by_cases hsplit : w < 769
      · exact windowFn ps30 score30 (total ps30) score30_eq 577 192 w ws30_3 (by omega) (by omega)
      · by_cases hsplit : w < 961
        · exact windowFn ps30 score30 (total ps30) score30_eq 769 192 w ws30_4 (by omega) (by omega)
        · exact windowFn ps30 score30 (total ps30) score30_eq 961 192 w ws30_5 (by omega) (by omega)
  · by_cases hsplit : w < 1729
    · by_cases hsplit : w < 1345
      · exact windowFn ps30 score30 (total ps30) score30_eq 1153 192 w ws30_6 (by omega) (by omega)
      · by_cases hsplit : w < 1537
        · exact windowFn ps30 score30 (total ps30) score30_eq 1345 192 w ws30_7 (by omega) (by omega)
        · exact windowFn ps30 score30 (total ps30) score30_eq 1537 192 w ws30_8 (by omega) (by omega)
    · by_cases hsplit : w < 1921
      · exact windowFn ps30 score30 (total ps30) score30_eq 1729 192 w ws30_9 (by omega) (by omega)
      · by_cases hsplit : w < 2113
        · exact windowFn ps30 score30 (total ps30) score30_eq 1921 192 w ws30_10 (by omega) (by omega)
        · exact windowFn ps30 score30 (total ps30) score30_eq 2113 9 w ws30_11 (by omega) (by omega)

private theorem group30 {M : Nat} (hlo : 205 ≤ M) (hhi : M ≤ 209) : Target M := by
  have hpieces : checkPieces 199 17 ps30 = true := by decide +kernel
  refine assemble (W := 2121) (by decide) (by decide +kernel) hpieces ?_ ?_ weights30 ?_
  · omega
  · omega
  · decide +kernel

private def ps31 : Pieces :=
  [(811104, 812468, 22053),
  (1216508, 1218870, 1165),
  (1199231, 1200335, 10184),
  (818780, 820433, 4975),
  (415353, 416021, 9888),
  (619870, 621309, 9485),
  (98685, 101674, 8954),
  (628655, 630130, 18793),
  (822519, 824603, 1264),
  (842106, 844148, 1540),
  (1210647, 1212590, 16726),
  (507883, 508650, 31398),
  (491469, 492155, 18982),
  (713232, 713659, 13947),
  (631707, 633034, 15554),
  (1205144, 1206675, 28203),
  (74175, 78947, 12230),
  (86430, 90311, 3833),
  (995980, 996963, 21001),
  (1007921, 1008570, 6489),
  (814824, 816431, 19296),
  (1000642, 1001697, 12417),
  (846234, 848020, 13947),
  (1003052, 1003965, 19644),
  (503096, 503983, 7839),
  (1222063, 1224845, 3713),
  (617040, 618293, 20437)]

private def score31 (w : Nat) : Nat :=
  Nat.add (share w 811104 812468 22053) (Nat.add (share w 1216508 1218870 1165) (Nat.add (share w 1199231 1200335 10184) (Nat.add (share w 818780 820433 4975) (Nat.add (share w 415353 416021 9888) (Nat.add (share w 619870 621309 9485) (Nat.add (share w 98685 101674 8954) (Nat.add (share w 628655 630130 18793) (Nat.add (share w 822519 824603 1264) (Nat.add (share w 842106 844148 1540) (Nat.add (share w 1210647 1212590 16726) (Nat.add (share w 507883 508650 31398) (Nat.add (share w 491469 492155 18982) (Nat.add (share w 713232 713659 13947) (Nat.add (share w 631707 633034 15554) (Nat.add (share w 1205144 1206675 28203) (Nat.add (share w 74175 78947 12230) (Nat.add (share w 86430 90311 3833) (Nat.add (share w 995980 996963 21001) (Nat.add (share w 1007921 1008570 6489) (Nat.add (share w 814824 816431 19296) (Nat.add (share w 1000642 1001697 12417) (Nat.add (share w 846234 848020 13947) (Nat.add (share w 1003052 1003965 19644) (Nat.add (share w 503096 503983 7839) (Nat.add (share w 1222063 1224845 3713) (Nat.add (share w 617040 618293 20437) (0)))))))))))))))))))))))))))
private theorem score31_eq (w : Nat) : score31 w = partialSum w ps31 := rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws31_0 : testFn score31 (19999 * 19 * total ps31) 1 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws31_1 : testFn score31 (19999 * 19 * total ps31) 193 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws31_2 : testFn score31 (19999 * 19 * total ps31) 385 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws31_3 : testFn score31 (19999 * 19 * total ps31) 577 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws31_4 : testFn score31 (19999 * 19 * total ps31) 769 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws31_5 : testFn score31 (19999 * 19 * total ps31) 961 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws31_6 : testFn score31 (19999 * 19 * total ps31) 1153 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws31_7 : testFn score31 (19999 * 19 * total ps31) 1345 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws31_8 : testFn score31 (19999 * 19 * total ps31) 1537 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws31_9 : testFn score31 (19999 * 19 * total ps31) 1729 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws31_10 : testFn score31 (19999 * 19 * total ps31) 1921 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws31_11 : testFn score31 (19999 * 19 * total ps31) 2113 61 = true := by
  decide +kernel

private theorem weights31 (w : Nat) (hw₁ : 1 ≤ w) (hw₂ : w < 1 + 2173) :
    100000 * partialSum w ps31 ≤ 19999 * (19 * w * total ps31) := by
  by_cases hsplit : w < 1153
  · by_cases hsplit : w < 577
    · by_cases hsplit : w < 193
      · exact windowFn ps31 score31 (total ps31) score31_eq 1 192 w ws31_0 (by omega) (by omega)
      · by_cases hsplit : w < 385
        · exact windowFn ps31 score31 (total ps31) score31_eq 193 192 w ws31_1 (by omega) (by omega)
        · exact windowFn ps31 score31 (total ps31) score31_eq 385 192 w ws31_2 (by omega) (by omega)
    · by_cases hsplit : w < 769
      · exact windowFn ps31 score31 (total ps31) score31_eq 577 192 w ws31_3 (by omega) (by omega)
      · by_cases hsplit : w < 961
        · exact windowFn ps31 score31 (total ps31) score31_eq 769 192 w ws31_4 (by omega) (by omega)
        · exact windowFn ps31 score31 (total ps31) score31_eq 961 192 w ws31_5 (by omega) (by omega)
  · by_cases hsplit : w < 1729
    · by_cases hsplit : w < 1345
      · exact windowFn ps31 score31 (total ps31) score31_eq 1153 192 w ws31_6 (by omega) (by omega)
      · by_cases hsplit : w < 1537
        · exact windowFn ps31 score31 (total ps31) score31_eq 1345 192 w ws31_7 (by omega) (by omega)
        · exact windowFn ps31 score31 (total ps31) score31_eq 1537 192 w ws31_8 (by omega) (by omega)
    · by_cases hsplit : w < 1921
      · exact windowFn ps31 score31 (total ps31) score31_eq 1729 192 w ws31_9 (by omega) (by omega)
      · by_cases hsplit : w < 2113
        · exact windowFn ps31 score31 (total ps31) score31_eq 1921 192 w ws31_10 (by omega) (by omega)
        · exact windowFn ps31 score31 (total ps31) score31_eq 2113 61 w ws31_11 (by omega) (by omega)

private theorem group31 {M : Nat} (hlo : 210 ≤ M) (hhi : M ≤ 214) : Target M := by
  have hpieces : checkPieces 204 17 ps31 = true := by decide +kernel
  refine assemble (W := 2173) (by decide) (by decide +kernel) hpieces ?_ ?_ weights31 ?_
  · omega
  · omega
  · decide +kernel

private def ps32 : Pieces :=
  [(628586, 630037, 22584),
  (614427, 615490, 15683),
  (822808, 824729, 11895),
  (1007733, 1008378, 20953),
  (132209, 132748, 44566),
  (830187, 832706, 3207),
  (96324, 99415, 14542),
  (625621, 627212, 7473),
  (1205945, 1207504, 12042),
  (505313, 506164, 16530),
  (818976, 820802, 12915),
  (1222808, 1225563, 8676),
  (1211696, 1213659, 29203),
  (498333, 499373, 20779),
  (815320, 816911, 12115),
  (845865, 847626, 14886),
  (637414, 638423, 14637),
  (507697, 508454, 27835),
  (1000627, 1001659, 19055),
  (984759, 985297, 18722),
  (84362, 88304, 13965)]

private def score32 (w : Nat) : Nat :=
  Nat.add (share w 628586 630037 22584) (Nat.add (share w 614427 615490 15683) (Nat.add (share w 822808 824729 11895) (Nat.add (share w 1007733 1008378 20953) (Nat.add (share w 132209 132748 44566) (Nat.add (share w 830187 832706 3207) (Nat.add (share w 96324 99415 14542) (Nat.add (share w 625621 627212 7473) (Nat.add (share w 1205945 1207504 12042) (Nat.add (share w 505313 506164 16530) (Nat.add (share w 818976 820802 12915) (Nat.add (share w 1222808 1225563 8676) (Nat.add (share w 1211696 1213659 29203) (Nat.add (share w 498333 499373 20779) (Nat.add (share w 815320 816911 12115) (Nat.add (share w 845865 847626 14886) (Nat.add (share w 637414 638423 14637) (Nat.add (share w 507697 508454 27835) (Nat.add (share w 1000627 1001659 19055) (Nat.add (share w 984759 985297 18722) (Nat.add (share w 84362 88304 13965) (0)))))))))))))))))))))
private theorem score32_eq (w : Nat) : score32 w = partialSum w ps32 := rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws32_0 : testFn score32 (19999 * 19 * total ps32) 1 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws32_1 : testFn score32 (19999 * 19 * total ps32) 193 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws32_2 : testFn score32 (19999 * 19 * total ps32) 385 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws32_3 : testFn score32 (19999 * 19 * total ps32) 577 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws32_4 : testFn score32 (19999 * 19 * total ps32) 769 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws32_5 : testFn score32 (19999 * 19 * total ps32) 961 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws32_6 : testFn score32 (19999 * 19 * total ps32) 1153 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws32_7 : testFn score32 (19999 * 19 * total ps32) 1345 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws32_8 : testFn score32 (19999 * 19 * total ps32) 1537 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws32_9 : testFn score32 (19999 * 19 * total ps32) 1729 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws32_10 : testFn score32 (19999 * 19 * total ps32) 1921 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws32_11 : testFn score32 (19999 * 19 * total ps32) 2113 112 = true := by
  decide +kernel

private theorem weights32 (w : Nat) (hw₁ : 1 ≤ w) (hw₂ : w < 1 + 2224) :
    100000 * partialSum w ps32 ≤ 19999 * (19 * w * total ps32) := by
  by_cases hsplit : w < 1153
  · by_cases hsplit : w < 577
    · by_cases hsplit : w < 193
      · exact windowFn ps32 score32 (total ps32) score32_eq 1 192 w ws32_0 (by omega) (by omega)
      · by_cases hsplit : w < 385
        · exact windowFn ps32 score32 (total ps32) score32_eq 193 192 w ws32_1 (by omega) (by omega)
        · exact windowFn ps32 score32 (total ps32) score32_eq 385 192 w ws32_2 (by omega) (by omega)
    · by_cases hsplit : w < 769
      · exact windowFn ps32 score32 (total ps32) score32_eq 577 192 w ws32_3 (by omega) (by omega)
      · by_cases hsplit : w < 961
        · exact windowFn ps32 score32 (total ps32) score32_eq 769 192 w ws32_4 (by omega) (by omega)
        · exact windowFn ps32 score32 (total ps32) score32_eq 961 192 w ws32_5 (by omega) (by omega)
  · by_cases hsplit : w < 1729
    · by_cases hsplit : w < 1345
      · exact windowFn ps32 score32 (total ps32) score32_eq 1153 192 w ws32_6 (by omega) (by omega)
      · by_cases hsplit : w < 1537
        · exact windowFn ps32 score32 (total ps32) score32_eq 1345 192 w ws32_7 (by omega) (by omega)
        · exact windowFn ps32 score32 (total ps32) score32_eq 1537 192 w ws32_8 (by omega) (by omega)
    · by_cases hsplit : w < 1921
      · exact windowFn ps32 score32 (total ps32) score32_eq 1729 192 w ws32_9 (by omega) (by omega)
      · by_cases hsplit : w < 2113
        · exact windowFn ps32 score32 (total ps32) score32_eq 1921 192 w ws32_10 (by omega) (by omega)
        · exact windowFn ps32 score32 (total ps32) score32_eq 2113 112 w ws32_11 (by omega) (by omega)

private theorem group32 {M : Nat} (hlo : 215 ≤ M) (hhi : M ≤ 219) : Target M := by
  have hpieces : checkPieces 209 17 ps32 = true := by decide +kernel
  refine assemble (W := 2224) (by decide) (by decide +kernel) hpieces ?_ ?_ weights32 ?_
  · omega
  · omega
  · decide +kernel

private def ps33 : Pieces :=
  [(1207094, 1208690, 21480),
  (620138, 621513, 15447),
  (1234200, 1237702, 1624),
  (996158, 997102, 3665),
  (507519, 508267, 20170),
  (822946, 824969, 5152),
  (637184, 638186, 4727),
  (502952, 503808, 11406),
  (628519, 629862, 10191),
  (819352, 821150, 19709),
  (714893, 715279, 20750),
  (845517, 847254, 10944),
  (1212365, 1214338, 17408),
  (849450, 850953, 17290),
  (808435, 809576, 8015),
  (625610, 627173, 10158),
  (994025, 994761, 10888),
  (617320, 618544, 20938),
  (70709, 75514, 4645),
  (496175, 497076, 13900),
  (82391, 86384, 11794),
  (491841, 492515, 26586),
  (634247, 635387, 11531),
  (1007554, 1008194, 28549),
  (94073, 97254, 9616),
  (498370, 499388, 12635),
  (1201448, 1202656, 21261)]

private def score33 (w : Nat) : Nat :=
  Nat.add (share w 1207094 1208690 21480) (Nat.add (share w 620138 621513 15447) (Nat.add (share w 1234200 1237702 1624) (Nat.add (share w 996158 997102 3665) (Nat.add (share w 507519 508267 20170) (Nat.add (share w 822946 824969 5152) (Nat.add (share w 637184 638186 4727) (Nat.add (share w 502952 503808 11406) (Nat.add (share w 628519 629862 10191) (Nat.add (share w 819352 821150 19709) (Nat.add (share w 714893 715279 20750) (Nat.add (share w 845517 847254 10944) (Nat.add (share w 1212365 1214338 17408) (Nat.add (share w 849450 850953 17290) (Nat.add (share w 808435 809576 8015) (Nat.add (share w 625610 627173 10158) (Nat.add (share w 994025 994761 10888) (Nat.add (share w 617320 618544 20938) (Nat.add (share w 70709 75514 4645) (Nat.add (share w 496175 497076 13900) (Nat.add (share w 82391 86384 11794) (Nat.add (share w 491841 492515 26586) (Nat.add (share w 634247 635387 11531) (Nat.add (share w 1007554 1008194 28549) (Nat.add (share w 94073 97254 9616) (Nat.add (share w 498370 499388 12635) (Nat.add (share w 1201448 1202656 21261) (0)))))))))))))))))))))))))))
private theorem score33_eq (w : Nat) : score33 w = partialSum w ps33 := rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws33_0 : testFn score33 (19999 * 19 * total ps33) 1 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws33_1 : testFn score33 (19999 * 19 * total ps33) 193 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws33_2 : testFn score33 (19999 * 19 * total ps33) 385 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws33_3 : testFn score33 (19999 * 19 * total ps33) 577 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws33_4 : testFn score33 (19999 * 19 * total ps33) 769 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws33_5 : testFn score33 (19999 * 19 * total ps33) 961 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws33_6 : testFn score33 (19999 * 19 * total ps33) 1153 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws33_7 : testFn score33 (19999 * 19 * total ps33) 1345 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws33_8 : testFn score33 (19999 * 19 * total ps33) 1537 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws33_9 : testFn score33 (19999 * 19 * total ps33) 1729 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws33_10 : testFn score33 (19999 * 19 * total ps33) 1921 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws33_11 : testFn score33 (19999 * 19 * total ps33) 2113 162 = true := by
  decide +kernel

private theorem weights33 (w : Nat) (hw₁ : 1 ≤ w) (hw₂ : w < 1 + 2274) :
    100000 * partialSum w ps33 ≤ 19999 * (19 * w * total ps33) := by
  by_cases hsplit : w < 1153
  · by_cases hsplit : w < 577
    · by_cases hsplit : w < 193
      · exact windowFn ps33 score33 (total ps33) score33_eq 1 192 w ws33_0 (by omega) (by omega)
      · by_cases hsplit : w < 385
        · exact windowFn ps33 score33 (total ps33) score33_eq 193 192 w ws33_1 (by omega) (by omega)
        · exact windowFn ps33 score33 (total ps33) score33_eq 385 192 w ws33_2 (by omega) (by omega)
    · by_cases hsplit : w < 769
      · exact windowFn ps33 score33 (total ps33) score33_eq 577 192 w ws33_3 (by omega) (by omega)
      · by_cases hsplit : w < 961
        · exact windowFn ps33 score33 (total ps33) score33_eq 769 192 w ws33_4 (by omega) (by omega)
        · exact windowFn ps33 score33 (total ps33) score33_eq 961 192 w ws33_5 (by omega) (by omega)
  · by_cases hsplit : w < 1729
    · by_cases hsplit : w < 1345
      · exact windowFn ps33 score33 (total ps33) score33_eq 1153 192 w ws33_6 (by omega) (by omega)
      · by_cases hsplit : w < 1537
        · exact windowFn ps33 score33 (total ps33) score33_eq 1345 192 w ws33_7 (by omega) (by omega)
        · exact windowFn ps33 score33 (total ps33) score33_eq 1537 192 w ws33_8 (by omega) (by omega)
    · by_cases hsplit : w < 1921
      · exact windowFn ps33 score33 (total ps33) score33_eq 1729 192 w ws33_9 (by omega) (by omega)
      · by_cases hsplit : w < 2113
        · exact windowFn ps33 score33 (total ps33) score33_eq 1921 192 w ws33_10 (by omega) (by omega)
        · exact windowFn ps33 score33 (total ps33) score33_eq 2113 162 w ws33_11 (by omega) (by omega)

private theorem group33 {M : Nat} (hlo : 220 ≤ M) (hhi : M ≤ 224) : Target M := by
  have hpieces : checkPieces 214 17 ps33 = true := by decide +kernel
  refine assemble (W := 2274) (by decide) (by decide +kernel) hpieces ?_ ?_ weights33 ?_
  · omega
  · omega
  · decide +kernel

private def ps34 : Pieces :=
  [(507350, 508088, 26538),
  (985419, 985957, 12686),
  (1223965, 1226674, 5392),
  (1007383, 1008018, 20341),
  (620221, 621576, 20948),
  (634080, 635208, 16628),
  (805286, 806220, 16899),
  (103341, 105823, 5894),
  (492016, 492683, 16472),
  (505075, 505898, 19891),
  (91926, 95184, 14604),
  (415454, 416073, 23760),
  (826745, 828947, 3099),
  (816016, 817583, 11404),
  (845350, 847074, 15299),
  (628455, 629779, 16563),
  (80510, 84546, 9364),
  (1213326, 1215311, 31036),
  (1207828, 1209444, 14720),
  (498406, 499401, 22356),
  (502884, 503727, 13133),
  (609537, 610264, 9526),
  (812529, 813884, 17234),
  (819709, 821316, 6095),
  (614792, 615837, 8993)]

private def score34 (w : Nat) : Nat :=
  Nat.add (share w 507350 508088 26538) (Nat.add (share w 985419 985957 12686) (Nat.add (share w 1223965 1226674 5392) (Nat.add (share w 1007383 1008018 20341) (Nat.add (share w 620221 621576 20948) (Nat.add (share w 634080 635208 16628) (Nat.add (share w 805286 806220 16899) (Nat.add (share w 103341 105823 5894) (Nat.add (share w 492016 492683 16472) (Nat.add (share w 505075 505898 19891) (Nat.add (share w 91926 95184 14604) (Nat.add (share w 415454 416073 23760) (Nat.add (share w 826745 828947 3099) (Nat.add (share w 816016 817583 11404) (Nat.add (share w 845350 847074 15299) (Nat.add (share w 628455 629779 16563) (Nat.add (share w 80510 84546 9364) (Nat.add (share w 1213326 1215311 31036) (Nat.add (share w 1207828 1209444 14720) (Nat.add (share w 498406 499401 22356) (Nat.add (share w 502884 503727 13133) (Nat.add (share w 609537 610264 9526) (Nat.add (share w 812529 813884 17234) (Nat.add (share w 819709 821316 6095) (Nat.add (share w 614792 615837 8993) (0)))))))))))))))))))))))))
private theorem score34_eq (w : Nat) : score34 w = partialSum w ps34 := rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws34_0 : testFn score34 (19999 * 19 * total ps34) 1 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws34_1 : testFn score34 (19999 * 19 * total ps34) 193 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws34_2 : testFn score34 (19999 * 19 * total ps34) 385 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws34_3 : testFn score34 (19999 * 19 * total ps34) 577 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws34_4 : testFn score34 (19999 * 19 * total ps34) 769 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws34_5 : testFn score34 (19999 * 19 * total ps34) 961 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws34_6 : testFn score34 (19999 * 19 * total ps34) 1153 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws34_7 : testFn score34 (19999 * 19 * total ps34) 1345 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws34_8 : testFn score34 (19999 * 19 * total ps34) 1537 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws34_9 : testFn score34 (19999 * 19 * total ps34) 1729 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws34_10 : testFn score34 (19999 * 19 * total ps34) 1921 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws34_11 : testFn score34 (19999 * 19 * total ps34) 2113 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws34_12 : testFn score34 (19999 * 19 * total ps34) 2305 22 = true := by
  decide +kernel

private theorem weights34 (w : Nat) (hw₁ : 1 ≤ w) (hw₂ : w < 1 + 2326) :
    100000 * partialSum w ps34 ≤ 19999 * (19 * w * total ps34) := by
  by_cases hsplit : w < 1153
  · by_cases hsplit : w < 577
    · by_cases hsplit : w < 193
      · exact windowFn ps34 score34 (total ps34) score34_eq 1 192 w ws34_0 (by omega) (by omega)
      · by_cases hsplit : w < 385
        · exact windowFn ps34 score34 (total ps34) score34_eq 193 192 w ws34_1 (by omega) (by omega)
        · exact windowFn ps34 score34 (total ps34) score34_eq 385 192 w ws34_2 (by omega) (by omega)
    · by_cases hsplit : w < 769
      · exact windowFn ps34 score34 (total ps34) score34_eq 577 192 w ws34_3 (by omega) (by omega)
      · by_cases hsplit : w < 961
        · exact windowFn ps34 score34 (total ps34) score34_eq 769 192 w ws34_4 (by omega) (by omega)
        · exact windowFn ps34 score34 (total ps34) score34_eq 961 192 w ws34_5 (by omega) (by omega)
  · by_cases hsplit : w < 1729
    · by_cases hsplit : w < 1345
      · exact windowFn ps34 score34 (total ps34) score34_eq 1153 192 w ws34_6 (by omega) (by omega)
      · by_cases hsplit : w < 1537
        · exact windowFn ps34 score34 (total ps34) score34_eq 1345 192 w ws34_7 (by omega) (by omega)
        · exact windowFn ps34 score34 (total ps34) score34_eq 1537 192 w ws34_8 (by omega) (by omega)
    · by_cases hsplit : w < 2113
      · by_cases hsplit : w < 1921
        · exact windowFn ps34 score34 (total ps34) score34_eq 1729 192 w ws34_9 (by omega) (by omega)
        · exact windowFn ps34 score34 (total ps34) score34_eq 1921 192 w ws34_10 (by omega) (by omega)
      · by_cases hsplit : w < 2305
        · exact windowFn ps34 score34 (total ps34) score34_eq 2113 192 w ws34_11 (by omega) (by omega)
        · exact windowFn ps34 score34 (total ps34) score34_eq 2305 22 w ws34_12 (by omega) (by omega)

private theorem group34 {M : Nat} (hlo : 225 ≤ M) (hhi : M ≤ 229) : Target M := by
  have hpieces : checkPieces 219 17 ps34 = true := by decide +kernel
  refine assemble (W := 2326) (by decide) (by decide +kernel) hpieces ?_ ?_ weights34 ?_
  · omega
  · omega
  · decide +kernel

private def ps35 : Pieces :=
  [(1219299, 1221637, 4339),
  (78713, 82785, 7798),
  (625588, 627064, 18370),
  (487846, 488304, 32799),
  (816451, 818001, 20745),
  (507188, 507917, 4963),
  (492183, 492843, 27210),
  (415454, 416089, 16644),
  (1203480, 1204769, 7322),
  (615132, 616160, 24032),
  (101034, 103618, 7910),
  (1000585, 1001554, 14656),
  (639347, 640203, 19318),
  (845030, 846729, 7435),
  (819881, 821637, 8417),
  (809377, 810526, 9199),
  (841291, 843201, 8435),
  (1208882, 1210526, 21466),
  (504964, 505773, 25754),
  (848802, 850287, 9261),
  (1213940, 1215930, 22677),
  (996321, 997229, 17723),
  (992117, 992716, 20489),
  (628333, 629699, 15741),
  (89874, 93201, 14370)]

private def score35 (w : Nat) : Nat :=
  Nat.add (share w 1219299 1221637 4339) (Nat.add (share w 78713 82785 7798) (Nat.add (share w 625588 627064 18370) (Nat.add (share w 487846 488304 32799) (Nat.add (share w 816451 818001 20745) (Nat.add (share w 507188 507917 4963) (Nat.add (share w 492183 492843 27210) (Nat.add (share w 415454 416089 16644) (Nat.add (share w 1203480 1204769 7322) (Nat.add (share w 615132 616160 24032) (Nat.add (share w 101034 103618 7910) (Nat.add (share w 1000585 1001554 14656) (Nat.add (share w 639347 640203 19318) (Nat.add (share w 845030 846729 7435) (Nat.add (share w 819881 821637 8417) (Nat.add (share w 809377 810526 9199) (Nat.add (share w 841291 843201 8435) (Nat.add (share w 1208882 1210526 21466) (Nat.add (share w 504964 505773 25754) (Nat.add (share w 848802 850287 9261) (Nat.add (share w 1213940 1215930 22677) (Nat.add (share w 996321 997229 17723) (Nat.add (share w 992117 992716 20489) (Nat.add (share w 628333 629699 15741) (Nat.add (share w 89874 93201 14370) (0)))))))))))))))))))))))))
private theorem score35_eq (w : Nat) : score35 w = partialSum w ps35 := rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws35_0 : testFn score35 (19999 * 19 * total ps35) 1 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws35_1 : testFn score35 (19999 * 19 * total ps35) 193 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws35_2 : testFn score35 (19999 * 19 * total ps35) 385 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws35_3 : testFn score35 (19999 * 19 * total ps35) 577 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws35_4 : testFn score35 (19999 * 19 * total ps35) 769 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws35_5 : testFn score35 (19999 * 19 * total ps35) 961 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws35_6 : testFn score35 (19999 * 19 * total ps35) 1153 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws35_7 : testFn score35 (19999 * 19 * total ps35) 1345 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws35_8 : testFn score35 (19999 * 19 * total ps35) 1537 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws35_9 : testFn score35 (19999 * 19 * total ps35) 1729 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws35_10 : testFn score35 (19999 * 19 * total ps35) 1921 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws35_11 : testFn score35 (19999 * 19 * total ps35) 2113 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws35_12 : testFn score35 (19999 * 19 * total ps35) 2305 70 = true := by
  decide +kernel

private theorem weights35 (w : Nat) (hw₁ : 1 ≤ w) (hw₂ : w < 1 + 2374) :
    100000 * partialSum w ps35 ≤ 19999 * (19 * w * total ps35) := by
  by_cases hsplit : w < 1153
  · by_cases hsplit : w < 577
    · by_cases hsplit : w < 193
      · exact windowFn ps35 score35 (total ps35) score35_eq 1 192 w ws35_0 (by omega) (by omega)
      · by_cases hsplit : w < 385
        · exact windowFn ps35 score35 (total ps35) score35_eq 193 192 w ws35_1 (by omega) (by omega)
        · exact windowFn ps35 score35 (total ps35) score35_eq 385 192 w ws35_2 (by omega) (by omega)
    · by_cases hsplit : w < 769
      · exact windowFn ps35 score35 (total ps35) score35_eq 577 192 w ws35_3 (by omega) (by omega)
      · by_cases hsplit : w < 961
        · exact windowFn ps35 score35 (total ps35) score35_eq 769 192 w ws35_4 (by omega) (by omega)
        · exact windowFn ps35 score35 (total ps35) score35_eq 961 192 w ws35_5 (by omega) (by omega)
  · by_cases hsplit : w < 1729
    · by_cases hsplit : w < 1345
      · exact windowFn ps35 score35 (total ps35) score35_eq 1153 192 w ws35_6 (by omega) (by omega)
      · by_cases hsplit : w < 1537
        · exact windowFn ps35 score35 (total ps35) score35_eq 1345 192 w ws35_7 (by omega) (by omega)
        · exact windowFn ps35 score35 (total ps35) score35_eq 1537 192 w ws35_8 (by omega) (by omega)
    · by_cases hsplit : w < 2113
      · by_cases hsplit : w < 1921
        · exact windowFn ps35 score35 (total ps35) score35_eq 1729 192 w ws35_9 (by omega) (by omega)
        · exact windowFn ps35 score35 (total ps35) score35_eq 1921 192 w ws35_10 (by omega) (by omega)
      · by_cases hsplit : w < 2305
        · exact windowFn ps35 score35 (total ps35) score35_eq 2113 192 w ws35_11 (by omega) (by omega)
        · exact windowFn ps35 score35 (total ps35) score35_eq 2305 70 w ws35_12 (by omega) (by omega)

private theorem group35 {M : Nat} (hlo : 230 ≤ M) (hhi : M ≤ 234) : Target M := by
  have hpieces : checkPieces 224 17 ps35 = true := by decide +kernel
  refine assemble (W := 2374) (by decide) (by decide +kernel) hpieces ?_ ?_ weights35 ?_
  · omega
  · omega
  · decide +kernel

private def ps36 : Pieces :=
  [(507033, 507752, 8458),
  (66077, 70891, 7038),
  (809966, 811118, 11045),
  (1209556, 1211215, 12230),
  (996397, 997289, 30670),
  (620379, 621696, 25172),
  (492343, 492997, 18476),
  (1009149, 1009667, 33033),
  (87911, 91299, 3550),
  (992280, 992875, 32546),
  (820212, 821941, 18274),
  (76994, 81095, 13189),
  (131579, 132116, 31276),
  (419020, 419542, 5459),
  (986024, 986559, 7887),
  (1214823, 1216819, 13908),
  (498472, 499427, 14432),
  (844726, 846401, 11608),
  (617826, 618993, 27475),
  (833903, 836197, 9298),
  (1204619, 1205949, 24511),
  (852103, 853367, 11794),
  (1219802, 1222132, 8304),
  (636344, 637318, 15848)]

private def score36 (w : Nat) : Nat :=
  Nat.add (share w 507033 507752 8458) (Nat.add (share w 66077 70891 7038) (Nat.add (share w 809966 811118 11045) (Nat.add (share w 1209556 1211215 12230) (Nat.add (share w 996397 997289 30670) (Nat.add (share w 620379 621696 25172) (Nat.add (share w 492343 492997 18476) (Nat.add (share w 1009149 1009667 33033) (Nat.add (share w 87911 91299 3550) (Nat.add (share w 992280 992875 32546) (Nat.add (share w 820212 821941 18274) (Nat.add (share w 76994 81095 13189) (Nat.add (share w 131579 132116 31276) (Nat.add (share w 419020 419542 5459) (Nat.add (share w 986024 986559 7887) (Nat.add (share w 1214823 1216819 13908) (Nat.add (share w 498472 499427 14432) (Nat.add (share w 844726 846401 11608) (Nat.add (share w 617826 618993 27475) (Nat.add (share w 833903 836197 9298) (Nat.add (share w 1204619 1205949 24511) (Nat.add (share w 852103 853367 11794) (Nat.add (share w 1219802 1222132 8304) (Nat.add (share w 636344 637318 15848) (0))))))))))))))))))))))))
private theorem score36_eq (w : Nat) : score36 w = partialSum w ps36 := rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws36_0 : testFn score36 (19999 * 19 * total ps36) 1 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws36_1 : testFn score36 (19999 * 19 * total ps36) 193 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws36_2 : testFn score36 (19999 * 19 * total ps36) 385 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws36_3 : testFn score36 (19999 * 19 * total ps36) 577 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws36_4 : testFn score36 (19999 * 19 * total ps36) 769 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws36_5 : testFn score36 (19999 * 19 * total ps36) 961 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws36_6 : testFn score36 (19999 * 19 * total ps36) 1153 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws36_7 : testFn score36 (19999 * 19 * total ps36) 1345 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws36_8 : testFn score36 (19999 * 19 * total ps36) 1537 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws36_9 : testFn score36 (19999 * 19 * total ps36) 1729 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws36_10 : testFn score36 (19999 * 19 * total ps36) 1921 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws36_11 : testFn score36 (19999 * 19 * total ps36) 2113 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws36_12 : testFn score36 (19999 * 19 * total ps36) 2305 123 = true := by
  decide +kernel

private theorem weights36 (w : Nat) (hw₁ : 1 ≤ w) (hw₂ : w < 1 + 2427) :
    100000 * partialSum w ps36 ≤ 19999 * (19 * w * total ps36) := by
  by_cases hsplit : w < 1153
  · by_cases hsplit : w < 577
    · by_cases hsplit : w < 193
      · exact windowFn ps36 score36 (total ps36) score36_eq 1 192 w ws36_0 (by omega) (by omega)
      · by_cases hsplit : w < 385
        · exact windowFn ps36 score36 (total ps36) score36_eq 193 192 w ws36_1 (by omega) (by omega)
        · exact windowFn ps36 score36 (total ps36) score36_eq 385 192 w ws36_2 (by omega) (by omega)
    · by_cases hsplit : w < 769
      · exact windowFn ps36 score36 (total ps36) score36_eq 577 192 w ws36_3 (by omega) (by omega)
      · by_cases hsplit : w < 961
        · exact windowFn ps36 score36 (total ps36) score36_eq 769 192 w ws36_4 (by omega) (by omega)
        · exact windowFn ps36 score36 (total ps36) score36_eq 961 192 w ws36_5 (by omega) (by omega)
  · by_cases hsplit : w < 1729
    · by_cases hsplit : w < 1345
      · exact windowFn ps36 score36 (total ps36) score36_eq 1153 192 w ws36_6 (by omega) (by omega)
      · by_cases hsplit : w < 1537
        · exact windowFn ps36 score36 (total ps36) score36_eq 1345 192 w ws36_7 (by omega) (by omega)
        · exact windowFn ps36 score36 (total ps36) score36_eq 1537 192 w ws36_8 (by omega) (by omega)
    · by_cases hsplit : w < 2113
      · by_cases hsplit : w < 1921
        · exact windowFn ps36 score36 (total ps36) score36_eq 1729 192 w ws36_9 (by omega) (by omega)
        · exact windowFn ps36 score36 (total ps36) score36_eq 1921 192 w ws36_10 (by omega) (by omega)
      · by_cases hsplit : w < 2305
        · exact windowFn ps36 score36 (total ps36) score36_eq 2113 192 w ws36_11 (by omega) (by omega)
        · exact windowFn ps36 score36 (total ps36) score36_eq 2305 123 w ws36_12 (by omega) (by omega)

private theorem group36 {M : Nat} (hlo : 235 ≤ M) (hhi : M ≤ 239) : Target M := by
  have hpieces : checkPieces 229 17 ps36 = true := by decide +kernel
  refine assemble (W := 2427) (by decide) (by decide +kernel) hpieces ?_ ?_ weights36 ?_
  · omega
  · omega
  · decide +kernel

private def ps37 : Pieces :=
  [(1205348, 1206702, 24389),
  (506885, 507595, 27500),
  (509033, 509473, 13964),
  (636151, 637119, 16671),
  (357696, 358067, 28488),
  (633467, 634550, 8660),
  (502700, 503501, 15397),
  (1006914, 1007533, 18668),
  (840986, 842845, 10872),
  (817063, 818589, 12910),
  (86033, 89473, 11509),
  (1210527, 1212206, 12018),
  (617942, 619095, 22275),
  (75349, 79473, 14648),
  (1002665, 1003487, 17109),
  (620527, 621807, 15716),
  (813782, 815120, 17371),
  (628220, 629473, 19640),
  (492497, 493144, 25486),
  (844580, 846243, 22156),
  (1200527, 1201567, 17123),
  (1215388, 1217386, 14510),
  (496485, 497323, 16546)]

private def score37 (w : Nat) : Nat :=
  Nat.add (share w 1205348 1206702 24389) (Nat.add (share w 506885 507595 27500) (Nat.add (share w 509033 509473 13964) (Nat.add (share w 636151 637119 16671) (Nat.add (share w 357696 358067 28488) (Nat.add (share w 633467 634550 8660) (Nat.add (share w 502700 503501 15397) (Nat.add (share w 1006914 1007533 18668) (Nat.add (share w 840986 842845 10872) (Nat.add (share w 817063 818589 12910) (Nat.add (share w 86033 89473 11509) (Nat.add (share w 1210527 1212206 12018) (Nat.add (share w 617942 619095 22275) (Nat.add (share w 75349 79473 14648) (Nat.add (share w 1002665 1003487 17109) (Nat.add (share w 620527 621807 15716) (Nat.add (share w 813782 815120 17371) (Nat.add (share w 628220 629473 19640) (Nat.add (share w 492497 493144 25486) (Nat.add (share w 844580 846243 22156) (Nat.add (share w 1200527 1201567 17123) (Nat.add (share w 1215388 1217386 14510) (Nat.add (share w 496485 497323 16546) (0)))))))))))))))))))))))
private theorem score37_eq (w : Nat) : score37 w = partialSum w ps37 := rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws37_0 : testFn score37 (19999 * 19 * total ps37) 1 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws37_1 : testFn score37 (19999 * 19 * total ps37) 193 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws37_2 : testFn score37 (19999 * 19 * total ps37) 385 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws37_3 : testFn score37 (19999 * 19 * total ps37) 577 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws37_4 : testFn score37 (19999 * 19 * total ps37) 769 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws37_5 : testFn score37 (19999 * 19 * total ps37) 961 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws37_6 : testFn score37 (19999 * 19 * total ps37) 1153 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws37_7 : testFn score37 (19999 * 19 * total ps37) 1345 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws37_8 : testFn score37 (19999 * 19 * total ps37) 1537 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws37_9 : testFn score37 (19999 * 19 * total ps37) 1729 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws37_10 : testFn score37 (19999 * 19 * total ps37) 1921 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws37_11 : testFn score37 (19999 * 19 * total ps37) 2113 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws37_12 : testFn score37 (19999 * 19 * total ps37) 2305 172 = true := by
  decide +kernel

private theorem weights37 (w : Nat) (hw₁ : 1 ≤ w) (hw₂ : w < 1 + 2476) :
    100000 * partialSum w ps37 ≤ 19999 * (19 * w * total ps37) := by
  by_cases hsplit : w < 1153
  · by_cases hsplit : w < 577
    · by_cases hsplit : w < 193
      · exact windowFn ps37 score37 (total ps37) score37_eq 1 192 w ws37_0 (by omega) (by omega)
      · by_cases hsplit : w < 385
        · exact windowFn ps37 score37 (total ps37) score37_eq 193 192 w ws37_1 (by omega) (by omega)
        · exact windowFn ps37 score37 (total ps37) score37_eq 385 192 w ws37_2 (by omega) (by omega)
    · by_cases hsplit : w < 769
      · exact windowFn ps37 score37 (total ps37) score37_eq 577 192 w ws37_3 (by omega) (by omega)
      · by_cases hsplit : w < 961
        · exact windowFn ps37 score37 (total ps37) score37_eq 769 192 w ws37_4 (by omega) (by omega)
        · exact windowFn ps37 score37 (total ps37) score37_eq 961 192 w ws37_5 (by omega) (by omega)
  · by_cases hsplit : w < 1729
    · by_cases hsplit : w < 1345
      · exact windowFn ps37 score37 (total ps37) score37_eq 1153 192 w ws37_6 (by omega) (by omega)
      · by_cases hsplit : w < 1537
        · exact windowFn ps37 score37 (total ps37) score37_eq 1345 192 w ws37_7 (by omega) (by omega)
        · exact windowFn ps37 score37 (total ps37) score37_eq 1537 192 w ws37_8 (by omega) (by omega)
    · by_cases hsplit : w < 2113
      · by_cases hsplit : w < 1921
        · exact windowFn ps37 score37 (total ps37) score37_eq 1729 192 w ws37_9 (by omega) (by omega)
        · exact windowFn ps37 score37 (total ps37) score37_eq 1921 192 w ws37_10 (by omega) (by omega)
      · by_cases hsplit : w < 2305
        · exact windowFn ps37 score37 (total ps37) score37_eq 2113 192 w ws37_11 (by omega) (by omega)
        · exact windowFn ps37 score37 (total ps37) score37_eq 2305 172 w ws37_12 (by omega) (by omega)

private theorem group37 {M : Nat} (hlo : 240 ≤ M) (hhi : M ≤ 244) : Target M := by
  have hpieces : checkPieces 234 17 ps37 = true := by decide +kernel
  refine assemble (W := 2476) (by decide) (by decide +kernel) hpieces ?_ ?_ weights37 ?_
  · omega
  · omega
  · decide +kernel

private def ps38 : Pieces :=
  [(613169, 614035, 13985),
  (994613, 995304, 33035),
  (992586, 993173, 11354),
  (73773, 77915, 12679),
  (1216203, 1218201, 12671),
  (986580, 987112, 21087),
  (502643, 503432, 10257),
  (713380, 713748, 10209),
  (1206399, 1207785, 29731),
  (814242, 815349, 6359),
  (1211148, 1212838, 13980),
  (625549, 626934, 7213),
  (810797, 811951, 18106),
  (618164, 619290, 10756),
  (506743, 507443, 6539),
  (630710, 631890, 24388),
  (820679, 822368, 13502),
  (1006771, 1007385, 13062),
  (94693, 97523, 12891),
  (417215, 417802, 17650),
  (817448, 818956, 22300),
  (492645, 493285, 15699),
  (633327, 634398, 21593),
  (840795, 842621, 8562),
  (504657, 505430, 6868),
  (498533, 499451, 25319),
  (1201306, 1202378, 9188),
  (84233, 87719, 3157)]

private def score38 (w : Nat) : Nat :=
  Nat.add (share w 613169 614035 13985) (Nat.add (share w 994613 995304 33035) (Nat.add (share w 992586 993173 11354) (Nat.add (share w 73773 77915 12679) (Nat.add (share w 1216203 1218201 12671) (Nat.add (share w 986580 987112 21087) (Nat.add (share w 502643 503432 10257) (Nat.add (share w 713380 713748 10209) (Nat.add (share w 1206399 1207785 29731) (Nat.add (share w 814242 815349 6359) (Nat.add (share w 1211148 1212838 13980) (Nat.add (share w 625549 626934 7213) (Nat.add (share w 810797 811951 18106) (Nat.add (share w 618164 619290 10756) (Nat.add (share w 506743 507443 6539) (Nat.add (share w 630710 631890 24388) (Nat.add (share w 820679 822368 13502) (Nat.add (share w 1006771 1007385 13062) (Nat.add (share w 94693 97523 12891) (Nat.add (share w 417215 417802 17650) (Nat.add (share w 817448 818956 22300) (Nat.add (share w 492645 493285 15699) (Nat.add (share w 633327 634398 21593) (Nat.add (share w 840795 842621 8562) (Nat.add (share w 504657 505430 6868) (Nat.add (share w 498533 499451 25319) (Nat.add (share w 1201306 1202378 9188) (Nat.add (share w 84233 87719 3157) (0))))))))))))))))))))))))))))
private theorem score38_eq (w : Nat) : score38 w = partialSum w ps38 := rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws38_0 : testFn score38 (19999 * 19 * total ps38) 1 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws38_1 : testFn score38 (19999 * 19 * total ps38) 193 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws38_2 : testFn score38 (19999 * 19 * total ps38) 385 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws38_3 : testFn score38 (19999 * 19 * total ps38) 577 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws38_4 : testFn score38 (19999 * 19 * total ps38) 769 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws38_5 : testFn score38 (19999 * 19 * total ps38) 961 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws38_6 : testFn score38 (19999 * 19 * total ps38) 1153 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws38_7 : testFn score38 (19999 * 19 * total ps38) 1345 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws38_8 : testFn score38 (19999 * 19 * total ps38) 1537 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws38_9 : testFn score38 (19999 * 19 * total ps38) 1729 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws38_10 : testFn score38 (19999 * 19 * total ps38) 1921 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws38_11 : testFn score38 (19999 * 19 * total ps38) 2113 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws38_12 : testFn score38 (19999 * 19 * total ps38) 2305 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws38_13 : testFn score38 (19999 * 19 * total ps38) 2497 33 = true := by
  decide +kernel

private theorem weights38 (w : Nat) (hw₁ : 1 ≤ w) (hw₂ : w < 1 + 2529) :
    100000 * partialSum w ps38 ≤ 19999 * (19 * w * total ps38) := by
  by_cases hsplit : w < 1345
  · by_cases hsplit : w < 577
    · by_cases hsplit : w < 193
      · exact windowFn ps38 score38 (total ps38) score38_eq 1 192 w ws38_0 (by omega) (by omega)
      · by_cases hsplit : w < 385
        · exact windowFn ps38 score38 (total ps38) score38_eq 193 192 w ws38_1 (by omega) (by omega)
        · exact windowFn ps38 score38 (total ps38) score38_eq 385 192 w ws38_2 (by omega) (by omega)
    · by_cases hsplit : w < 961
      · by_cases hsplit : w < 769
        · exact windowFn ps38 score38 (total ps38) score38_eq 577 192 w ws38_3 (by omega) (by omega)
        · exact windowFn ps38 score38 (total ps38) score38_eq 769 192 w ws38_4 (by omega) (by omega)
      · by_cases hsplit : w < 1153
        · exact windowFn ps38 score38 (total ps38) score38_eq 961 192 w ws38_5 (by omega) (by omega)
        · exact windowFn ps38 score38 (total ps38) score38_eq 1153 192 w ws38_6 (by omega) (by omega)
  · by_cases hsplit : w < 1921
    · by_cases hsplit : w < 1537
      · exact windowFn ps38 score38 (total ps38) score38_eq 1345 192 w ws38_7 (by omega) (by omega)
      · by_cases hsplit : w < 1729
        · exact windowFn ps38 score38 (total ps38) score38_eq 1537 192 w ws38_8 (by omega) (by omega)
        · exact windowFn ps38 score38 (total ps38) score38_eq 1729 192 w ws38_9 (by omega) (by omega)
    · by_cases hsplit : w < 2305
      · by_cases hsplit : w < 2113
        · exact windowFn ps38 score38 (total ps38) score38_eq 1921 192 w ws38_10 (by omega) (by omega)
        · exact windowFn ps38 score38 (total ps38) score38_eq 2113 192 w ws38_11 (by omega) (by omega)
      · by_cases hsplit : w < 2497
        · exact windowFn ps38 score38 (total ps38) score38_eq 2305 192 w ws38_12 (by omega) (by omega)
        · exact windowFn ps38 score38 (total ps38) score38_eq 2497 33 w ws38_13 (by omega) (by omega)

private theorem group38 {M : Nat} (hlo : 245 ≤ M) (hhi : M ≤ 249) : Target M := by
  have hpieces : checkPieces 239 17 ps38 = true := by decide +kernel
  refine assemble (W := 2529) (by decide) (by decide +kernel) hpieces ?_ ?_ weights38 ?_
  · omega
  · omega
  · decide +kernel

private def ps39 : Pieces :=
  [(996608, 997453, 13882),
  (615891, 616876, 15423),
  (992730, 993313, 22556),
  (824154, 825993, 6136),
  (72261, 76417, 4791),
  (1221660, 1223952, 3864),
  (630617, 631783, 17690),
  (817814, 819132, 11340),
  (1207072, 1208477, 22561),
  (820972, 822635, 15566),
  (82507, 86032, 10249),
  (492787, 493421, 37539),
  (623081, 624460, 11703),
  (496621, 497432, 11374),
  (847476, 848912, 14249),
  (506606, 507298, 17476),
  (811319, 812473, 14328),
  (844031, 845647, 6737),
  (638185, 639024, 17302),
  (1212045, 1213748, 25722),
  (133736, 134109, 47575),
  (500538, 501422, 24003),
  (1202430, 1203544, 14041),
  (92753, 95647, 15191),
  (628064, 629334, 19426)]

private def score39 (w : Nat) : Nat :=
  Nat.add (share w 996608 997453 13882) (Nat.add (share w 615891 616876 15423) (Nat.add (share w 992730 993313 22556) (Nat.add (share w 824154 825993 6136) (Nat.add (share w 72261 76417 4791) (Nat.add (share w 1221660 1223952 3864) (Nat.add (share w 630617 631783 17690) (Nat.add (share w 817814 819132 11340) (Nat.add (share w 1207072 1208477 22561) (Nat.add (share w 820972 822635 15566) (Nat.add (share w 82507 86032 10249) (Nat.add (share w 492787 493421 37539) (Nat.add (share w 623081 624460 11703) (Nat.add (share w 496621 497432 11374) (Nat.add (share w 847476 848912 14249) (Nat.add (share w 506606 507298 17476) (Nat.add (share w 811319 812473 14328) (Nat.add (share w 844031 845647 6737) (Nat.add (share w 638185 639024 17302) (Nat.add (share w 1212045 1213748 25722) (Nat.add (share w 133736 134109 47575) (Nat.add (share w 500538 501422 24003) (Nat.add (share w 1202430 1203544 14041) (Nat.add (share w 92753 95647 15191) (Nat.add (share w 628064 629334 19426) (0)))))))))))))))))))))))))
private theorem score39_eq (w : Nat) : score39 w = partialSum w ps39 := rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws39_0 : testFn score39 (19999 * 19 * total ps39) 1 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws39_1 : testFn score39 (19999 * 19 * total ps39) 193 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws39_2 : testFn score39 (19999 * 19 * total ps39) 385 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws39_3 : testFn score39 (19999 * 19 * total ps39) 577 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws39_4 : testFn score39 (19999 * 19 * total ps39) 769 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws39_5 : testFn score39 (19999 * 19 * total ps39) 961 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws39_6 : testFn score39 (19999 * 19 * total ps39) 1153 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws39_7 : testFn score39 (19999 * 19 * total ps39) 1345 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws39_8 : testFn score39 (19999 * 19 * total ps39) 1537 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws39_9 : testFn score39 (19999 * 19 * total ps39) 1729 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws39_10 : testFn score39 (19999 * 19 * total ps39) 1921 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws39_11 : testFn score39 (19999 * 19 * total ps39) 2113 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws39_12 : testFn score39 (19999 * 19 * total ps39) 2305 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws39_13 : testFn score39 (19999 * 19 * total ps39) 2497 87 = true := by
  decide +kernel

private theorem weights39 (w : Nat) (hw₁ : 1 ≤ w) (hw₂ : w < 1 + 2583) :
    100000 * partialSum w ps39 ≤ 19999 * (19 * w * total ps39) := by
  by_cases hsplit : w < 1345
  · by_cases hsplit : w < 577
    · by_cases hsplit : w < 193
      · exact windowFn ps39 score39 (total ps39) score39_eq 1 192 w ws39_0 (by omega) (by omega)
      · by_cases hsplit : w < 385
        · exact windowFn ps39 score39 (total ps39) score39_eq 193 192 w ws39_1 (by omega) (by omega)
        · exact windowFn ps39 score39 (total ps39) score39_eq 385 192 w ws39_2 (by omega) (by omega)
    · by_cases hsplit : w < 961
      · by_cases hsplit : w < 769
        · exact windowFn ps39 score39 (total ps39) score39_eq 577 192 w ws39_3 (by omega) (by omega)
        · exact windowFn ps39 score39 (total ps39) score39_eq 769 192 w ws39_4 (by omega) (by omega)
      · by_cases hsplit : w < 1153
        · exact windowFn ps39 score39 (total ps39) score39_eq 961 192 w ws39_5 (by omega) (by omega)
        · exact windowFn ps39 score39 (total ps39) score39_eq 1153 192 w ws39_6 (by omega) (by omega)
  · by_cases hsplit : w < 1921
    · by_cases hsplit : w < 1537
      · exact windowFn ps39 score39 (total ps39) score39_eq 1345 192 w ws39_7 (by omega) (by omega)
      · by_cases hsplit : w < 1729
        · exact windowFn ps39 score39 (total ps39) score39_eq 1537 192 w ws39_8 (by omega) (by omega)
        · exact windowFn ps39 score39 (total ps39) score39_eq 1729 192 w ws39_9 (by omega) (by omega)
    · by_cases hsplit : w < 2305
      · by_cases hsplit : w < 2113
        · exact windowFn ps39 score39 (total ps39) score39_eq 1921 192 w ws39_10 (by omega) (by omega)
        · exact windowFn ps39 score39 (total ps39) score39_eq 2113 192 w ws39_11 (by omega) (by omega)
      · by_cases hsplit : w < 2497
        · exact windowFn ps39 score39 (total ps39) score39_eq 2305 192 w ws39_12 (by omega) (by omega)
        · exact windowFn ps39 score39 (total ps39) score39_eq 2497 87 w ws39_13 (by omega) (by omega)

private theorem group39 {M : Nat} (hlo : 250 ≤ M) (hhi : M ≤ 254) : Target M := by
  have hpieces : checkPieces 244 17 ps39 = true := by decide +kernel
  refine assemble (W := 2583) (by decide) (by decide +kernel) hpieces ?_ ?_ weights39 ?_
  · omega
  · omega
  · decide +kernel

private def ps40 : Pieces :=
  [(808486, 809473, 12384),
  (635443, 636381, 18365),
  (492923, 493551, 17168),
  (987095, 987622, 21095),
  (1002507, 1003289, 27826),
  (616029, 617005, 23241),
  (847138, 848560, 17577),
  (1222090, 1224371, 7996),
  (412382, 412867, 25202),
  (90890, 93843, 17658),
  (637975, 638810, 6182),
  (70810, 74975, 2213),
  (814893, 816208, 9049),
  (628015, 629268, 11115),
  (1212620, 1214331, 21528),
  (843902, 845507, 8678),
  (504473, 505222, 15142),
  (100931, 103277, 16470),
  (354911, 355211, 20589),
  (1000527, 1001406, 28354),
  (837178, 839126, 3971),
  (1208044, 1209473, 31439),
  (506475, 507158, 29395),
  (821252, 822764, 19325),
  (623139, 624477, 17012)]

private def score40 (w : Nat) : Nat :=
  Nat.add (share w 808486 809473 12384) (Nat.add (share w 635443 636381 18365) (Nat.add (share w 492923 493551 17168) (Nat.add (share w 987095 987622 21095) (Nat.add (share w 1002507 1003289 27826) (Nat.add (share w 616029 617005 23241) (Nat.add (share w 847138 848560 17577) (Nat.add (share w 1222090 1224371 7996) (Nat.add (share w 412382 412867 25202) (Nat.add (share w 90890 93843 17658) (Nat.add (share w 637975 638810 6182) (Nat.add (share w 70810 74975 2213) (Nat.add (share w 814893 816208 9049) (Nat.add (share w 628015 629268 11115) (Nat.add (share w 1212620 1214331 21528) (Nat.add (share w 843902 845507 8678) (Nat.add (share w 504473 505222 15142) (Nat.add (share w 100931 103277 16470) (Nat.add (share w 354911 355211 20589) (Nat.add (share w 1000527 1001406 28354) (Nat.add (share w 837178 839126 3971) (Nat.add (share w 1208044 1209473 31439) (Nat.add (share w 506475 507158 29395) (Nat.add (share w 821252 822764 19325) (Nat.add (share w 623139 624477 17012) (0)))))))))))))))))))))))))
private theorem score40_eq (w : Nat) : score40 w = partialSum w ps40 := rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws40_0 : testFn score40 (19999 * 19 * total ps40) 1 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws40_1 : testFn score40 (19999 * 19 * total ps40) 193 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws40_2 : testFn score40 (19999 * 19 * total ps40) 385 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws40_3 : testFn score40 (19999 * 19 * total ps40) 577 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws40_4 : testFn score40 (19999 * 19 * total ps40) 769 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws40_5 : testFn score40 (19999 * 19 * total ps40) 961 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws40_6 : testFn score40 (19999 * 19 * total ps40) 1153 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws40_7 : testFn score40 (19999 * 19 * total ps40) 1345 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws40_8 : testFn score40 (19999 * 19 * total ps40) 1537 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws40_9 : testFn score40 (19999 * 19 * total ps40) 1729 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws40_10 : testFn score40 (19999 * 19 * total ps40) 1921 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws40_11 : testFn score40 (19999 * 19 * total ps40) 2113 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws40_12 : testFn score40 (19999 * 19 * total ps40) 2305 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws40_13 : testFn score40 (19999 * 19 * total ps40) 2497 137 = true := by
  decide +kernel

private theorem weights40 (w : Nat) (hw₁ : 1 ≤ w) (hw₂ : w < 1 + 2633) :
    100000 * partialSum w ps40 ≤ 19999 * (19 * w * total ps40) := by
  by_cases hsplit : w < 1345
  · by_cases hsplit : w < 577
    · by_cases hsplit : w < 193
      · exact windowFn ps40 score40 (total ps40) score40_eq 1 192 w ws40_0 (by omega) (by omega)
      · by_cases hsplit : w < 385
        · exact windowFn ps40 score40 (total ps40) score40_eq 193 192 w ws40_1 (by omega) (by omega)
        · exact windowFn ps40 score40 (total ps40) score40_eq 385 192 w ws40_2 (by omega) (by omega)
    · by_cases hsplit : w < 961
      · by_cases hsplit : w < 769
        · exact windowFn ps40 score40 (total ps40) score40_eq 577 192 w ws40_3 (by omega) (by omega)
        · exact windowFn ps40 score40 (total ps40) score40_eq 769 192 w ws40_4 (by omega) (by omega)
      · by_cases hsplit : w < 1153
        · exact windowFn ps40 score40 (total ps40) score40_eq 961 192 w ws40_5 (by omega) (by omega)
        · exact windowFn ps40 score40 (total ps40) score40_eq 1153 192 w ws40_6 (by omega) (by omega)
  · by_cases hsplit : w < 1921
    · by_cases hsplit : w < 1537
      · exact windowFn ps40 score40 (total ps40) score40_eq 1345 192 w ws40_7 (by omega) (by omega)
      · by_cases hsplit : w < 1729
        · exact windowFn ps40 score40 (total ps40) score40_eq 1537 192 w ws40_8 (by omega) (by omega)
        · exact windowFn ps40 score40 (total ps40) score40_eq 1729 192 w ws40_9 (by omega) (by omega)
    · by_cases hsplit : w < 2305
      · by_cases hsplit : w < 2113
        · exact windowFn ps40 score40 (total ps40) score40_eq 1921 192 w ws40_10 (by omega) (by omega)
        · exact windowFn ps40 score40 (total ps40) score40_eq 2113 192 w ws40_11 (by omega) (by omega)
      · by_cases hsplit : w < 2497
        · exact windowFn ps40 score40 (total ps40) score40_eq 2305 192 w ws40_12 (by omega) (by omega)
        · exact windowFn ps40 score40 (total ps40) score40_eq 2497 137 w ws40_13 (by omega) (by omega)

private theorem group40 {M : Nat} (hlo : 255 ≤ M) (hhi : M ≤ 259) : Target M := by
  have hpieces : checkPieces 249 17 ps40 = true := by decide +kernel
  refine assemble (W := 2633) (by decide) (by decide +kernel) hpieces ?_ ?_ weights40 ?_
  · omega
  · omega
  · decide +kernel

private def ps41 : Pieces :=
  [(357651, 357994, 18783),
  (846975, 848389, 20184),
  (417177, 417726, 15887),
  (493055, 493676, 21254),
  (1002458, 1003228, 21630),
  (502487, 503240, 11497),
  (821387, 823013, 16402),
  (69416, 73586, 2885),
  (998626, 999484, 17542),
  (89101, 92105, 18162),
  (415591, 416156, 12783),
  (1208668, 1210111, 32555),
  (98944, 101364, 13806),
  (632808, 633837, 14977),
  (809040, 810032, 16073),
  (620858, 622056, 17348),
  (506349, 507024, 17319),
  (500516, 501369, 12013),
  (843654, 845235, 12855),
  (1213451, 1215170, 17884),
  (833850, 835942, 4073),
  (1222710, 1224974, 9841),
  (613873, 614720, 29908),
  (1004456, 1005144, 23224),
  (611599, 612328, 22211),
  (987337, 987862, 16231)]

private def score41 (w : Nat) : Nat :=
  Nat.add (share w 357651 357994 18783) (Nat.add (share w 846975 848389 20184) (Nat.add (share w 417177 417726 15887) (Nat.add (share w 493055 493676 21254) (Nat.add (share w 1002458 1003228 21630) (Nat.add (share w 502487 503240 11497) (Nat.add (share w 821387 823013 16402) (Nat.add (share w 69416 73586 2885) (Nat.add (share w 998626 999484 17542) (Nat.add (share w 89101 92105 18162) (Nat.add (share w 415591 416156 12783) (Nat.add (share w 1208668 1210111 32555) (Nat.add (share w 98944 101364 13806) (Nat.add (share w 632808 633837 14977) (Nat.add (share w 809040 810032 16073) (Nat.add (share w 620858 622056 17348) (Nat.add (share w 506349 507024 17319) (Nat.add (share w 500516 501369 12013) (Nat.add (share w 843654 845235 12855) (Nat.add (share w 1213451 1215170 17884) (Nat.add (share w 833850 835942 4073) (Nat.add (share w 1222710 1224974 9841) (Nat.add (share w 613873 614720 29908) (Nat.add (share w 1004456 1005144 23224) (Nat.add (share w 611599 612328 22211) (Nat.add (share w 987337 987862 16231) (0))))))))))))))))))))))))))
private theorem score41_eq (w : Nat) : score41 w = partialSum w ps41 := rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws41_0 : testFn score41 (19999 * 19 * total ps41) 1 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws41_1 : testFn score41 (19999 * 19 * total ps41) 193 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws41_2 : testFn score41 (19999 * 19 * total ps41) 385 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws41_3 : testFn score41 (19999 * 19 * total ps41) 577 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws41_4 : testFn score41 (19999 * 19 * total ps41) 769 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws41_5 : testFn score41 (19999 * 19 * total ps41) 961 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws41_6 : testFn score41 (19999 * 19 * total ps41) 1153 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws41_7 : testFn score41 (19999 * 19 * total ps41) 1345 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws41_8 : testFn score41 (19999 * 19 * total ps41) 1537 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws41_9 : testFn score41 (19999 * 19 * total ps41) 1729 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws41_10 : testFn score41 (19999 * 19 * total ps41) 1921 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws41_11 : testFn score41 (19999 * 19 * total ps41) 2113 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws41_12 : testFn score41 (19999 * 19 * total ps41) 2305 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws41_13 : testFn score41 (19999 * 19 * total ps41) 2497 189 = true := by
  decide +kernel

private theorem weights41 (w : Nat) (hw₁ : 1 ≤ w) (hw₂ : w < 1 + 2685) :
    100000 * partialSum w ps41 ≤ 19999 * (19 * w * total ps41) := by
  by_cases hsplit : w < 1345
  · by_cases hsplit : w < 577
    · by_cases hsplit : w < 193
      · exact windowFn ps41 score41 (total ps41) score41_eq 1 192 w ws41_0 (by omega) (by omega)
      · by_cases hsplit : w < 385
        · exact windowFn ps41 score41 (total ps41) score41_eq 193 192 w ws41_1 (by omega) (by omega)
        · exact windowFn ps41 score41 (total ps41) score41_eq 385 192 w ws41_2 (by omega) (by omega)
    · by_cases hsplit : w < 961
      · by_cases hsplit : w < 769
        · exact windowFn ps41 score41 (total ps41) score41_eq 577 192 w ws41_3 (by omega) (by omega)
        · exact windowFn ps41 score41 (total ps41) score41_eq 769 192 w ws41_4 (by omega) (by omega)
      · by_cases hsplit : w < 1153
        · exact windowFn ps41 score41 (total ps41) score41_eq 961 192 w ws41_5 (by omega) (by omega)
        · exact windowFn ps41 score41 (total ps41) score41_eq 1153 192 w ws41_6 (by omega) (by omega)
  · by_cases hsplit : w < 1921
    · by_cases hsplit : w < 1537
      · exact windowFn ps41 score41 (total ps41) score41_eq 1345 192 w ws41_7 (by omega) (by omega)
      · by_cases hsplit : w < 1729
        · exact windowFn ps41 score41 (total ps41) score41_eq 1537 192 w ws41_8 (by omega) (by omega)
        · exact windowFn ps41 score41 (total ps41) score41_eq 1729 192 w ws41_9 (by omega) (by omega)
    · by_cases hsplit : w < 2305
      · by_cases hsplit : w < 2113
        · exact windowFn ps41 score41 (total ps41) score41_eq 1921 192 w ws41_10 (by omega) (by omega)
        · exact windowFn ps41 score41 (total ps41) score41_eq 2113 192 w ws41_11 (by omega) (by omega)
      · by_cases hsplit : w < 2497
        · exact windowFn ps41 score41 (total ps41) score41_eq 2305 192 w ws41_12 (by omega) (by omega)
        · exact windowFn ps41 score41 (total ps41) score41_eq 2497 189 w ws41_13 (by omega) (by omega)

private theorem group41 {M : Nat} (hlo : 260 ≤ M) (hhi : M ≤ 264) : Target M := by
  have hpieces : checkPieces 254 17 ps41 = true := by decide +kernel
  refine assemble (W := 2685) (by decide) (by decide +kernel) hpieces ?_ ?_ weights41 ?_
  · omega
  · omega
  · decide +kernel

private def ps42 : Pieces :=
  [(1213984, 1215708, 16983),
  (620919, 622101, 10866),
  (1209570, 1211032, 25137),
  (849929, 851166, 12385),
  (489416, 489878, 15481),
  (616293, 617252, 21735),
  (68076, 72248, 9951),
  (812525, 813672, 7994),
  (815501, 816801, 16716),
  (1071937, 1072248, 22049),
  (818661, 819955, 14479),
  (504303, 505030, 30887),
  (1227752, 1230263, 1430),
  (632689, 633707, 25140),
  (611795, 612522, 12112),
  (87381, 90430, 7825),
  (837045, 838935, 6559),
  (987571, 988092, 10066),
  (77729, 81339, 9591),
  (1004370, 1005049, 9482),
  (846660, 848059, 13947),
  (1006252, 1006844, 28259),
  (506228, 506894, 31527),
  (627922, 629081, 24438),
  (1204860, 1206055, 25422),
  (498641, 499493, 11310),
  (991388, 991864, 23840)]

private def score42 (w : Nat) : Nat :=
  Nat.add (share w 1213984 1215708 16983) (Nat.add (share w 620919 622101 10866) (Nat.add (share w 1209570 1211032 25137) (Nat.add (share w 849929 851166 12385) (Nat.add (share w 489416 489878 15481) (Nat.add (share w 616293 617252 21735) (Nat.add (share w 68076 72248 9951) (Nat.add (share w 812525 813672 7994) (Nat.add (share w 815501 816801 16716) (Nat.add (share w 1071937 1072248 22049) (Nat.add (share w 818661 819955 14479) (Nat.add (share w 504303 505030 30887) (Nat.add (share w 1227752 1230263 1430) (Nat.add (share w 632689 633707 25140) (Nat.add (share w 611795 612522 12112) (Nat.add (share w 87381 90430 7825) (Nat.add (share w 837045 838935 6559) (Nat.add (share w 987571 988092 10066) (Nat.add (share w 77729 81339 9591) (Nat.add (share w 1004370 1005049 9482) (Nat.add (share w 846660 848059 13947) (Nat.add (share w 1006252 1006844 28259) (Nat.add (share w 506228 506894 31527) (Nat.add (share w 627922 629081 24438) (Nat.add (share w 1204860 1206055 25422) (Nat.add (share w 498641 499493 11310) (Nat.add (share w 991388 991864 23840) (0)))))))))))))))))))))))))))
private theorem score42_eq (w : Nat) : score42 w = partialSum w ps42 := rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws42_0 : testFn score42 (19999 * 19 * total ps42) 1 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws42_1 : testFn score42 (19999 * 19 * total ps42) 193 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws42_2 : testFn score42 (19999 * 19 * total ps42) 385 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws42_3 : testFn score42 (19999 * 19 * total ps42) 577 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws42_4 : testFn score42 (19999 * 19 * total ps42) 769 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws42_5 : testFn score42 (19999 * 19 * total ps42) 961 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws42_6 : testFn score42 (19999 * 19 * total ps42) 1153 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws42_7 : testFn score42 (19999 * 19 * total ps42) 1345 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws42_8 : testFn score42 (19999 * 19 * total ps42) 1537 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws42_9 : testFn score42 (19999 * 19 * total ps42) 1729 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws42_10 : testFn score42 (19999 * 19 * total ps42) 1921 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws42_11 : testFn score42 (19999 * 19 * total ps42) 2113 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws42_12 : testFn score42 (19999 * 19 * total ps42) 2305 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws42_13 : testFn score42 (19999 * 19 * total ps42) 2497 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws42_14 : testFn score42 (19999 * 19 * total ps42) 2689 47 = true := by
  decide +kernel

private theorem weights42 (w : Nat) (hw₁ : 1 ≤ w) (hw₂ : w < 1 + 2735) :
    100000 * partialSum w ps42 ≤ 19999 * (19 * w * total ps42) := by
  by_cases hsplit : w < 1345
  · by_cases hsplit : w < 577
    · by_cases hsplit : w < 193
      · exact windowFn ps42 score42 (total ps42) score42_eq 1 192 w ws42_0 (by omega) (by omega)
      · by_cases hsplit : w < 385
        · exact windowFn ps42 score42 (total ps42) score42_eq 193 192 w ws42_1 (by omega) (by omega)
        · exact windowFn ps42 score42 (total ps42) score42_eq 385 192 w ws42_2 (by omega) (by omega)
    · by_cases hsplit : w < 961
      · by_cases hsplit : w < 769
        · exact windowFn ps42 score42 (total ps42) score42_eq 577 192 w ws42_3 (by omega) (by omega)
        · exact windowFn ps42 score42 (total ps42) score42_eq 769 192 w ws42_4 (by omega) (by omega)
      · by_cases hsplit : w < 1153
        · exact windowFn ps42 score42 (total ps42) score42_eq 961 192 w ws42_5 (by omega) (by omega)
        · exact windowFn ps42 score42 (total ps42) score42_eq 1153 192 w ws42_6 (by omega) (by omega)
  · by_cases hsplit : w < 2113
    · by_cases hsplit : w < 1729
      · by_cases hsplit : w < 1537
        · exact windowFn ps42 score42 (total ps42) score42_eq 1345 192 w ws42_7 (by omega) (by omega)
        · exact windowFn ps42 score42 (total ps42) score42_eq 1537 192 w ws42_8 (by omega) (by omega)
      · by_cases hsplit : w < 1921
        · exact windowFn ps42 score42 (total ps42) score42_eq 1729 192 w ws42_9 (by omega) (by omega)
        · exact windowFn ps42 score42 (total ps42) score42_eq 1921 192 w ws42_10 (by omega) (by omega)
    · by_cases hsplit : w < 2497
      · by_cases hsplit : w < 2305
        · exact windowFn ps42 score42 (total ps42) score42_eq 2113 192 w ws42_11 (by omega) (by omega)
        · exact windowFn ps42 score42 (total ps42) score42_eq 2305 192 w ws42_12 (by omega) (by omega)
      · by_cases hsplit : w < 2689
        · exact windowFn ps42 score42 (total ps42) score42_eq 2497 192 w ws42_13 (by omega) (by omega)
        · exact windowFn ps42 score42 (total ps42) score42_eq 2689 47 w ws42_14 (by omega) (by omega)

private theorem group42 {M : Nat} (hlo : 265 ≤ M) (hhi : M ≤ 269) : Target M := by
  have hpieces : checkPieces 259 17 ps42 = true := by decide +kernel
  refine assemble (W := 2735) (by decide) (by decide +kernel) hpieces ?_ ?_ weights42 ?_
  · omega
  · omega
  · decide +kernel

private def ps43 : Pieces :=
  [(846360, 847744, 15392),
  (495078, 495761, 33815),
  (830828, 832834, 10122),
  (1201189, 1202153, 15328),
  (1210150, 1211622, 20483),
  (1205828, 1207050, 36121),
  (1223685, 1225918, 4896),
  (824845, 826573, 2337),
  (493304, 493912, 16279),
  (616542, 617484, 28122),
  (66787, 70958, 17687),
  (498666, 499503, 23162),
  (76256, 79887, 7223),
  (614194, 615031, 18510),
  (133075, 133458, 28920),
  (1004287, 1004958, 22688),
  (849554, 850782, 21364),
  (637197, 638015, 16395),
  (818819, 820258, 19540),
  (630194, 631293, 30639),
  (987796, 988315, 46907),
  (508014, 508458, 18133)]

private def score43 (w : Nat) : Nat :=
  Nat.add (share w 846360 847744 15392) (Nat.add (share w 495078 495761 33815) (Nat.add (share w 830828 832834 10122) (Nat.add (share w 1201189 1202153 15328) (Nat.add (share w 1210150 1211622 20483) (Nat.add (share w 1205828 1207050 36121) (Nat.add (share w 1223685 1225918 4896) (Nat.add (share w 824845 826573 2337) (Nat.add (share w 493304 493912 16279) (Nat.add (share w 616542 617484 28122) (Nat.add (share w 66787 70958 17687) (Nat.add (share w 498666 499503 23162) (Nat.add (share w 76256 79887 7223) (Nat.add (share w 614194 615031 18510) (Nat.add (share w 133075 133458 28920) (Nat.add (share w 1004287 1004958 22688) (Nat.add (share w 849554 850782 21364) (Nat.add (share w 637197 638015 16395) (Nat.add (share w 818819 820258 19540) (Nat.add (share w 630194 631293 30639) (Nat.add (share w 987796 988315 46907) (Nat.add (share w 508014 508458 18133) (0))))))))))))))))))))))
private theorem score43_eq (w : Nat) : score43 w = partialSum w ps43 := rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws43_0 : testFn score43 (19999 * 19 * total ps43) 1 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws43_1 : testFn score43 (19999 * 19 * total ps43) 193 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws43_2 : testFn score43 (19999 * 19 * total ps43) 385 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws43_3 : testFn score43 (19999 * 19 * total ps43) 577 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws43_4 : testFn score43 (19999 * 19 * total ps43) 769 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws43_5 : testFn score43 (19999 * 19 * total ps43) 961 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws43_6 : testFn score43 (19999 * 19 * total ps43) 1153 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws43_7 : testFn score43 (19999 * 19 * total ps43) 1345 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws43_8 : testFn score43 (19999 * 19 * total ps43) 1537 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws43_9 : testFn score43 (19999 * 19 * total ps43) 1729 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws43_10 : testFn score43 (19999 * 19 * total ps43) 1921 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws43_11 : testFn score43 (19999 * 19 * total ps43) 2113 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws43_12 : testFn score43 (19999 * 19 * total ps43) 2305 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws43_13 : testFn score43 (19999 * 19 * total ps43) 2497 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws43_14 : testFn score43 (19999 * 19 * total ps43) 2689 99 = true := by
  decide +kernel

private theorem weights43 (w : Nat) (hw₁ : 1 ≤ w) (hw₂ : w < 1 + 2787) :
    100000 * partialSum w ps43 ≤ 19999 * (19 * w * total ps43) := by
  by_cases hsplit : w < 1345
  · by_cases hsplit : w < 577
    · by_cases hsplit : w < 193
      · exact windowFn ps43 score43 (total ps43) score43_eq 1 192 w ws43_0 (by omega) (by omega)
      · by_cases hsplit : w < 385
        · exact windowFn ps43 score43 (total ps43) score43_eq 193 192 w ws43_1 (by omega) (by omega)
        · exact windowFn ps43 score43 (total ps43) score43_eq 385 192 w ws43_2 (by omega) (by omega)
    · by_cases hsplit : w < 961
      · by_cases hsplit : w < 769
        · exact windowFn ps43 score43 (total ps43) score43_eq 577 192 w ws43_3 (by omega) (by omega)
        · exact windowFn ps43 score43 (total ps43) score43_eq 769 192 w ws43_4 (by omega) (by omega)
      · by_cases hsplit : w < 1153
        · exact windowFn ps43 score43 (total ps43) score43_eq 961 192 w ws43_5 (by omega) (by omega)
        · exact windowFn ps43 score43 (total ps43) score43_eq 1153 192 w ws43_6 (by omega) (by omega)
  · by_cases hsplit : w < 2113
    · by_cases hsplit : w < 1729
      · by_cases hsplit : w < 1537
        · exact windowFn ps43 score43 (total ps43) score43_eq 1345 192 w ws43_7 (by omega) (by omega)
        · exact windowFn ps43 score43 (total ps43) score43_eq 1537 192 w ws43_8 (by omega) (by omega)
      · by_cases hsplit : w < 1921
        · exact windowFn ps43 score43 (total ps43) score43_eq 1729 192 w ws43_9 (by omega) (by omega)
        · exact windowFn ps43 score43 (total ps43) score43_eq 1921 192 w ws43_10 (by omega) (by omega)
    · by_cases hsplit : w < 2497
      · by_cases hsplit : w < 2305
        · exact windowFn ps43 score43 (total ps43) score43_eq 2113 192 w ws43_11 (by omega) (by omega)
        · exact windowFn ps43 score43 (total ps43) score43_eq 2305 192 w ws43_12 (by omega) (by omega)
      · by_cases hsplit : w < 2689
        · exact windowFn ps43 score43 (total ps43) score43_eq 2497 192 w ws43_13 (by omega) (by omega)
        · exact windowFn ps43 score43 (total ps43) score43_eq 2689 99 w ws43_14 (by omega) (by omega)

private theorem group43 {M : Nat} (hlo : 270 ≤ M) (hhi : M ≤ 274) : Target M := by
  have hpieces : checkPieces 264 17 ps43 = true := by decide +kernel
  refine assemble (W := 2787) (by decide) (by decide +kernel) hpieces ?_ ?_ weights43 ?_
  · omega
  · omega
  · decide +kernel

private def ps44 : Pieces :=
  [(102720, 104801, 9685),
  (612169, 612893, 7393),
  (505999, 506649, 29776),
  (637017, 637831, 27595),
  (93426, 96029, 16752),
  (816252, 817354, 16620),
  (849195, 850415, 19912),
  (1215253, 1216982, 24813),
  (498689, 499512, 22075),
  (632460, 633339, 20832),
  (825024, 826648, 4332),
  (614497, 615325, 5904),
  (625484, 626743, 20915),
  (995182, 995824, 43676),
  (1206450, 1207689, 17469),
  (819126, 820547, 15313),
  (634675, 635577, 21391),
  (839969, 841643, 3909),
  (1006021, 1006602, 18266),
  (84133, 87257, 11601),
  (988013, 988529, 27892),
  (356341, 356660, 19993),
  (991690, 992163, 19944),
  (1210988, 1212475, 21892),
  (843080, 844607, 14442)]

private def score44 (w : Nat) : Nat :=
  Nat.add (share w 102720 104801 9685) (Nat.add (share w 612169 612893 7393) (Nat.add (share w 505999 506649 29776) (Nat.add (share w 637017 637831 27595) (Nat.add (share w 93426 96029 16752) (Nat.add (share w 816252 817354 16620) (Nat.add (share w 849195 850415 19912) (Nat.add (share w 1215253 1216982 24813) (Nat.add (share w 498689 499512 22075) (Nat.add (share w 632460 633339 20832) (Nat.add (share w 825024 826648 4332) (Nat.add (share w 614497 615325 5904) (Nat.add (share w 625484 626743 20915) (Nat.add (share w 995182 995824 43676) (Nat.add (share w 1206450 1207689 17469) (Nat.add (share w 819126 820547 15313) (Nat.add (share w 634675 635577 21391) (Nat.add (share w 839969 841643 3909) (Nat.add (share w 1006021 1006602 18266) (Nat.add (share w 84133 87257 11601) (Nat.add (share w 988013 988529 27892) (Nat.add (share w 356341 356660 19993) (Nat.add (share w 991690 992163 19944) (Nat.add (share w 1210988 1212475 21892) (Nat.add (share w 843080 844607 14442) (0)))))))))))))))))))))))))
private theorem score44_eq (w : Nat) : score44 w = partialSum w ps44 := rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws44_0 : testFn score44 (19999 * 19 * total ps44) 1 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws44_1 : testFn score44 (19999 * 19 * total ps44) 193 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws44_2 : testFn score44 (19999 * 19 * total ps44) 385 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws44_3 : testFn score44 (19999 * 19 * total ps44) 577 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws44_4 : testFn score44 (19999 * 19 * total ps44) 769 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws44_5 : testFn score44 (19999 * 19 * total ps44) 961 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws44_6 : testFn score44 (19999 * 19 * total ps44) 1153 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws44_7 : testFn score44 (19999 * 19 * total ps44) 1345 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws44_8 : testFn score44 (19999 * 19 * total ps44) 1537 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws44_9 : testFn score44 (19999 * 19 * total ps44) 1729 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws44_10 : testFn score44 (19999 * 19 * total ps44) 1921 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws44_11 : testFn score44 (19999 * 19 * total ps44) 2113 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws44_12 : testFn score44 (19999 * 19 * total ps44) 2305 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws44_13 : testFn score44 (19999 * 19 * total ps44) 2497 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws44_14 : testFn score44 (19999 * 19 * total ps44) 2689 150 = true := by
  decide +kernel

private theorem weights44 (w : Nat) (hw₁ : 1 ≤ w) (hw₂ : w < 1 + 2838) :
    100000 * partialSum w ps44 ≤ 19999 * (19 * w * total ps44) := by
  by_cases hsplit : w < 1345
  · by_cases hsplit : w < 577
    · by_cases hsplit : w < 193
      · exact windowFn ps44 score44 (total ps44) score44_eq 1 192 w ws44_0 (by omega) (by omega)
      · by_cases hsplit : w < 385
        · exact windowFn ps44 score44 (total ps44) score44_eq 193 192 w ws44_1 (by omega) (by omega)
        · exact windowFn ps44 score44 (total ps44) score44_eq 385 192 w ws44_2 (by omega) (by omega)
    · by_cases hsplit : w < 961
      · by_cases hsplit : w < 769
        · exact windowFn ps44 score44 (total ps44) score44_eq 577 192 w ws44_3 (by omega) (by omega)
        · exact windowFn ps44 score44 (total ps44) score44_eq 769 192 w ws44_4 (by omega) (by omega)
      · by_cases hsplit : w < 1153
        · exact windowFn ps44 score44 (total ps44) score44_eq 961 192 w ws44_5 (by omega) (by omega)
        · exact windowFn ps44 score44 (total ps44) score44_eq 1153 192 w ws44_6 (by omega) (by omega)
  · by_cases hsplit : w < 2113
    · by_cases hsplit : w < 1729
      · by_cases hsplit : w < 1537
        · exact windowFn ps44 score44 (total ps44) score44_eq 1345 192 w ws44_7 (by omega) (by omega)
        · exact windowFn ps44 score44 (total ps44) score44_eq 1537 192 w ws44_8 (by omega) (by omega)
      · by_cases hsplit : w < 1921
        · exact windowFn ps44 score44 (total ps44) score44_eq 1729 192 w ws44_9 (by omega) (by omega)
        · exact windowFn ps44 score44 (total ps44) score44_eq 1921 192 w ws44_10 (by omega) (by omega)
    · by_cases hsplit : w < 2497
      · by_cases hsplit : w < 2305
        · exact windowFn ps44 score44 (total ps44) score44_eq 2113 192 w ws44_11 (by omega) (by omega)
        · exact windowFn ps44 score44 (total ps44) score44_eq 2305 192 w ws44_12 (by omega) (by omega)
      · by_cases hsplit : w < 2689
        · exact windowFn ps44 score44 (total ps44) score44_eq 2497 192 w ws44_13 (by omega) (by omega)
        · exact windowFn ps44 score44 (total ps44) score44_eq 2689 150 w ws44_14 (by omega) (by omega)

private theorem group44 {M : Nat} (hlo : 275 ≤ M) (hhi : M ≤ 279) : Target M := by
  have hpieces : checkPieces 269 17 ps44 = true := by decide +kernel
  refine assemble (W := 2838) (by decide) (by decide +kernel) hpieces ?_ ?_ weights44 ?_
  · omega
  · omega
  · decide +kernel

private def ps45 : Pieces :=
  [(988223, 988735, 32589),
  (813605, 814740, 2573),
  (500479, 501274, 15079),
  (507724, 508166, 25842),
  (505891, 506532, 31293),
  (1215971, 1217703, 13455),
  (82598, 85753, 9345),
  (632244, 633223, 15155),
  (845934, 847295, 24462),
  (1207351, 1208612, 15773),
  (100846, 102994, 11541),
  (995265, 995900, 21167),
  (612523, 613243, 30943),
  (616777, 617703, 22890),
  (1211528, 1213023, 27519),
  (1202878, 1203899, 15344),
  (91722, 94373, 17249),
  (1000479, 1001283, 18896),
  (495249, 495914, 16860),
  (836843, 838645, 9259),
  (713492, 713815, 25930),
  (816430, 817703, 18589),
  (623293, 624523, 20786),
  (822255, 823798, 15190),
  (636843, 637477, 12743)]

private def score45 (w : Nat) : Nat :=
  Nat.add (share w 988223 988735 32589) (Nat.add (share w 813605 814740 2573) (Nat.add (share w 500479 501274 15079) (Nat.add (share w 507724 508166 25842) (Nat.add (share w 505891 506532 31293) (Nat.add (share w 1215971 1217703 13455) (Nat.add (share w 82598 85753 9345) (Nat.add (share w 632244 633223 15155) (Nat.add (share w 845934 847295 24462) (Nat.add (share w 1207351 1208612 15773) (Nat.add (share w 100846 102994 11541) (Nat.add (share w 995265 995900 21167) (Nat.add (share w 612523 613243 30943) (Nat.add (share w 616777 617703 22890) (Nat.add (share w 1211528 1213023 27519) (Nat.add (share w 1202878 1203899 15344) (Nat.add (share w 91722 94373 17249) (Nat.add (share w 1000479 1001283 18896) (Nat.add (share w 495249 495914 16860) (Nat.add (share w 836843 838645 9259) (Nat.add (share w 713492 713815 25930) (Nat.add (share w 816430 817703 18589) (Nat.add (share w 623293 624523 20786) (Nat.add (share w 822255 823798 15190) (Nat.add (share w 636843 637477 12743) (0)))))))))))))))))))))))))
private theorem score45_eq (w : Nat) : score45 w = partialSum w ps45 := rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws45_0 : testFn score45 (19999 * 19 * total ps45) 1 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws45_1 : testFn score45 (19999 * 19 * total ps45) 193 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws45_2 : testFn score45 (19999 * 19 * total ps45) 385 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws45_3 : testFn score45 (19999 * 19 * total ps45) 577 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws45_4 : testFn score45 (19999 * 19 * total ps45) 769 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws45_5 : testFn score45 (19999 * 19 * total ps45) 961 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws45_6 : testFn score45 (19999 * 19 * total ps45) 1153 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws45_7 : testFn score45 (19999 * 19 * total ps45) 1345 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws45_8 : testFn score45 (19999 * 19 * total ps45) 1537 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws45_9 : testFn score45 (19999 * 19 * total ps45) 1729 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws45_10 : testFn score45 (19999 * 19 * total ps45) 1921 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws45_11 : testFn score45 (19999 * 19 * total ps45) 2113 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws45_12 : testFn score45 (19999 * 19 * total ps45) 2305 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws45_13 : testFn score45 (19999 * 19 * total ps45) 2497 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws45_14 : testFn score45 (19999 * 19 * total ps45) 2689 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws45_15 : testFn score45 (19999 * 19 * total ps45) 2881 7 = true := by
  decide +kernel

private theorem weights45 (w : Nat) (hw₁ : 1 ≤ w) (hw₂ : w < 1 + 2887) :
    100000 * partialSum w ps45 ≤ 19999 * (19 * w * total ps45) := by
  by_cases hsplit : w < 1537
  · by_cases hsplit : w < 769
    · by_cases hsplit : w < 385
      · by_cases hsplit : w < 193
        · exact windowFn ps45 score45 (total ps45) score45_eq 1 192 w ws45_0 (by omega) (by omega)
        · exact windowFn ps45 score45 (total ps45) score45_eq 193 192 w ws45_1 (by omega) (by omega)
      · by_cases hsplit : w < 577
        · exact windowFn ps45 score45 (total ps45) score45_eq 385 192 w ws45_2 (by omega) (by omega)
        · exact windowFn ps45 score45 (total ps45) score45_eq 577 192 w ws45_3 (by omega) (by omega)
    · by_cases hsplit : w < 1153
      · by_cases hsplit : w < 961
        · exact windowFn ps45 score45 (total ps45) score45_eq 769 192 w ws45_4 (by omega) (by omega)
        · exact windowFn ps45 score45 (total ps45) score45_eq 961 192 w ws45_5 (by omega) (by omega)
      · by_cases hsplit : w < 1345
        · exact windowFn ps45 score45 (total ps45) score45_eq 1153 192 w ws45_6 (by omega) (by omega)
        · exact windowFn ps45 score45 (total ps45) score45_eq 1345 192 w ws45_7 (by omega) (by omega)
  · by_cases hsplit : w < 2305
    · by_cases hsplit : w < 1921
      · by_cases hsplit : w < 1729
        · exact windowFn ps45 score45 (total ps45) score45_eq 1537 192 w ws45_8 (by omega) (by omega)
        · exact windowFn ps45 score45 (total ps45) score45_eq 1729 192 w ws45_9 (by omega) (by omega)
      · by_cases hsplit : w < 2113
        · exact windowFn ps45 score45 (total ps45) score45_eq 1921 192 w ws45_10 (by omega) (by omega)
        · exact windowFn ps45 score45 (total ps45) score45_eq 2113 192 w ws45_11 (by omega) (by omega)
    · by_cases hsplit : w < 2689
      · by_cases hsplit : w < 2497
        · exact windowFn ps45 score45 (total ps45) score45_eq 2305 192 w ws45_12 (by omega) (by omega)
        · exact windowFn ps45 score45 (total ps45) score45_eq 2497 192 w ws45_13 (by omega) (by omega)
      · by_cases hsplit : w < 2881
        · exact windowFn ps45 score45 (total ps45) score45_eq 2689 192 w ws45_14 (by omega) (by omega)
        · exact windowFn ps45 score45 (total ps45) score45_eq 2881 7 w ws45_15 (by omega) (by omega)

private theorem group45 {M : Nat} (hlo : 280 ≤ M) (hhi : M ≤ 284) : Target M := by
  have hpieces : checkPieces 274 17 ps45 = true := by decide +kernel
  refine assemble (W := 2887) (by decide) (by decide +kernel) hpieces ?_ ?_ weights45 ?_
  · omega
  · omega
  · decide +kernel

private def ps46 : Pieces :=
  [(845664, 847011, 9343),
  (816775, 818037, 18502),
  (417134, 417639, 7796),
  (988425, 988934, 15824),
  (825278, 826933, 6687),
  (1207931, 1209205, 18996),
  (995346, 995973, 21908),
  (507586, 508028, 10653),
  (1216434, 1218166, 3771),
  (493645, 494234, 8881),
  (490143, 490601, 50960),
  (811030, 812030, 32890),
  (1212311, 1213815, 30038),
  (107999, 109723, 4123),
  (1203836, 1204887, 15121),
  (1000470, 1001261, 31057),
  (612693, 613410, 15556),
  (621196, 622307, 10418),
  (1005807, 1006376, 10245),
  (503999, 504686, 21155),
  (72157, 75825, 7628),
  (415701, 416200, 16728),
  (616889, 617807, 10088),
  (90078, 92774, 13911),
  (819562, 820958, 14405),
  (1220786, 1222744, 4187),
  (81117, 84299, 8614),
  (632141, 633111, 32252),
  (627712, 628804, 22462)]

private def score46 (w : Nat) : Nat :=
  Nat.add (share w 845664 847011 9343) (Nat.add (share w 816775 818037 18502) (Nat.add (share w 417134 417639 7796) (Nat.add (share w 988425 988934 15824) (Nat.add (share w 825278 826933 6687) (Nat.add (share w 1207931 1209205 18996) (Nat.add (share w 995346 995973 21908) (Nat.add (share w 507586 508028 10653) (Nat.add (share w 1216434 1218166 3771) (Nat.add (share w 493645 494234 8881) (Nat.add (share w 490143 490601 50960) (Nat.add (share w 811030 812030 32890) (Nat.add (share w 1212311 1213815 30038) (Nat.add (share w 107999 109723 4123) (Nat.add (share w 1203836 1204887 15121) (Nat.add (share w 1000470 1001261 31057) (Nat.add (share w 612693 613410 15556) (Nat.add (share w 621196 622307 10418) (Nat.add (share w 1005807 1006376 10245) (Nat.add (share w 503999 504686 21155) (Nat.add (share w 72157 75825 7628) (Nat.add (share w 415701 416200 16728) (Nat.add (share w 616889 617807 10088) (Nat.add (share w 90078 92774 13911) (Nat.add (share w 819562 820958 14405) (Nat.add (share w 1220786 1222744 4187) (Nat.add (share w 81117 84299 8614) (Nat.add (share w 632141 633111 32252) (Nat.add (share w 627712 628804 22462) (0)))))))))))))))))))))))))))))
private theorem score46_eq (w : Nat) : score46 w = partialSum w ps46 := rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws46_0 : testFn score46 (19999 * 19 * total ps46) 1 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws46_1 : testFn score46 (19999 * 19 * total ps46) 193 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws46_2 : testFn score46 (19999 * 19 * total ps46) 385 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws46_3 : testFn score46 (19999 * 19 * total ps46) 577 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws46_4 : testFn score46 (19999 * 19 * total ps46) 769 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws46_5 : testFn score46 (19999 * 19 * total ps46) 961 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws46_6 : testFn score46 (19999 * 19 * total ps46) 1153 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws46_7 : testFn score46 (19999 * 19 * total ps46) 1345 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws46_8 : testFn score46 (19999 * 19 * total ps46) 1537 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws46_9 : testFn score46 (19999 * 19 * total ps46) 1729 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws46_10 : testFn score46 (19999 * 19 * total ps46) 1921 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws46_11 : testFn score46 (19999 * 19 * total ps46) 2113 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws46_12 : testFn score46 (19999 * 19 * total ps46) 2305 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws46_13 : testFn score46 (19999 * 19 * total ps46) 2497 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws46_14 : testFn score46 (19999 * 19 * total ps46) 2689 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws46_15 : testFn score46 (19999 * 19 * total ps46) 2881 31 = true := by
  decide +kernel

private theorem weights46 (w : Nat) (hw₁ : 1 ≤ w) (hw₂ : w < 1 + 2911) :
    100000 * partialSum w ps46 ≤ 19999 * (19 * w * total ps46) := by
  by_cases hsplit : w < 1537
  · by_cases hsplit : w < 769
    · by_cases hsplit : w < 385
      · by_cases hsplit : w < 193
        · exact windowFn ps46 score46 (total ps46) score46_eq 1 192 w ws46_0 (by omega) (by omega)
        · exact windowFn ps46 score46 (total ps46) score46_eq 193 192 w ws46_1 (by omega) (by omega)
      · by_cases hsplit : w < 577
        · exact windowFn ps46 score46 (total ps46) score46_eq 385 192 w ws46_2 (by omega) (by omega)
        · exact windowFn ps46 score46 (total ps46) score46_eq 577 192 w ws46_3 (by omega) (by omega)
    · by_cases hsplit : w < 1153
      · by_cases hsplit : w < 961
        · exact windowFn ps46 score46 (total ps46) score46_eq 769 192 w ws46_4 (by omega) (by omega)
        · exact windowFn ps46 score46 (total ps46) score46_eq 961 192 w ws46_5 (by omega) (by omega)
      · by_cases hsplit : w < 1345
        · exact windowFn ps46 score46 (total ps46) score46_eq 1153 192 w ws46_6 (by omega) (by omega)
        · exact windowFn ps46 score46 (total ps46) score46_eq 1345 192 w ws46_7 (by omega) (by omega)
  · by_cases hsplit : w < 2305
    · by_cases hsplit : w < 1921
      · by_cases hsplit : w < 1729
        · exact windowFn ps46 score46 (total ps46) score46_eq 1537 192 w ws46_8 (by omega) (by omega)
        · exact windowFn ps46 score46 (total ps46) score46_eq 1729 192 w ws46_9 (by omega) (by omega)
      · by_cases hsplit : w < 2113
        · exact windowFn ps46 score46 (total ps46) score46_eq 1921 192 w ws46_10 (by omega) (by omega)
        · exact windowFn ps46 score46 (total ps46) score46_eq 2113 192 w ws46_11 (by omega) (by omega)
    · by_cases hsplit : w < 2689
      · by_cases hsplit : w < 2497
        · exact windowFn ps46 score46 (total ps46) score46_eq 2305 192 w ws46_12 (by omega) (by omega)
        · exact windowFn ps46 score46 (total ps46) score46_eq 2497 192 w ws46_13 (by omega) (by omega)
      · by_cases hsplit : w < 2881
        · exact windowFn ps46 score46 (total ps46) score46_eq 2689 192 w ws46_14 (by omega) (by omega)
        · exact windowFn ps46 score46 (total ps46) score46_eq 2881 31 w ws46_15 (by omega) (by omega)

private theorem group46 {M : Nat} (hlo : 285 ≤ M) (hhi : M ≤ 289) : Target M := by
  have hpieces : checkPieces 279 17 ps46 = true := by decide +kernel
  refine assemble (W := 2911) (by decide) (by decide +kernel) hpieces ?_ ?_ weights46 ?_
  · omega
  · omega
  · decide +kernel

private def ps47 : Pieces :=
  [(1212815, 1214325, 29644),
  (627637, 628753, 22757),
  (132506, 132894, 46194),
  (509234, 509593, 9720),
  (814200, 815327, 6158),
  (493752, 494334, 28426),
  (842567, 844041, 17893),
  (1204454, 1205522, 6170),
  (97295, 99561, 10113),
  (79689, 82894, 10879),
  (992106, 992572, 33624),
  (830979, 832871, 8803),
  (636347, 637142, 22285),
  (988621, 989126, 30257),
  (614922, 615733, 17478),
  (498756, 499538, 32974),
  (845534, 846873, 24370),
  (822590, 824099, 11530),
  (497077, 497791, 31780),
  (1208772, 1210064, 24364),
  (638572, 639287, 35724),
  (1225439, 1227608, 7916),
  (106098, 107894, 8375),
  (88492, 91228, 9932)]

private def score47 (w : Nat) : Nat :=
  Nat.add (share w 1212815 1214325 29644) (Nat.add (share w 627637 628753 22757) (Nat.add (share w 132506 132894 46194) (Nat.add (share w 509234 509593 9720) (Nat.add (share w 814200 815327 6158) (Nat.add (share w 493752 494334 28426) (Nat.add (share w 842567 844041 17893) (Nat.add (share w 1204454 1205522 6170) (Nat.add (share w 97295 99561 10113) (Nat.add (share w 79689 82894 10879) (Nat.add (share w 992106 992572 33624) (Nat.add (share w 830979 832871 8803) (Nat.add (share w 636347 637142 22285) (Nat.add (share w 988621 989126 30257) (Nat.add (share w 614922 615733 17478) (Nat.add (share w 498756 499538 32974) (Nat.add (share w 845534 846873 24370) (Nat.add (share w 822590 824099 11530) (Nat.add (share w 497077 497791 31780) (Nat.add (share w 1208772 1210064 24364) (Nat.add (share w 638572 639287 35724) (Nat.add (share w 1225439 1227608 7916) (Nat.add (share w 106098 107894 8375) (Nat.add (share w 88492 91228 9932) (0))))))))))))))))))))))))
private theorem score47_eq (w : Nat) : score47 w = partialSum w ps47 := rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws47_0 : testFn score47 (19999 * 19 * total ps47) 1 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws47_1 : testFn score47 (19999 * 19 * total ps47) 193 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws47_2 : testFn score47 (19999 * 19 * total ps47) 385 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws47_3 : testFn score47 (19999 * 19 * total ps47) 577 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws47_4 : testFn score47 (19999 * 19 * total ps47) 769 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws47_5 : testFn score47 (19999 * 19 * total ps47) 961 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws47_6 : testFn score47 (19999 * 19 * total ps47) 1153 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws47_7 : testFn score47 (19999 * 19 * total ps47) 1345 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws47_8 : testFn score47 (19999 * 19 * total ps47) 1537 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws47_9 : testFn score47 (19999 * 19 * total ps47) 1729 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws47_10 : testFn score47 (19999 * 19 * total ps47) 1921 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws47_11 : testFn score47 (19999 * 19 * total ps47) 2113 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws47_12 : testFn score47 (19999 * 19 * total ps47) 2305 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws47_13 : testFn score47 (19999 * 19 * total ps47) 2497 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws47_14 : testFn score47 (19999 * 19 * total ps47) 2689 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws47_15 : testFn score47 (19999 * 19 * total ps47) 2881 111 = true := by
  decide +kernel

private theorem weights47 (w : Nat) (hw₁ : 1 ≤ w) (hw₂ : w < 1 + 2991) :
    100000 * partialSum w ps47 ≤ 19999 * (19 * w * total ps47) := by
  by_cases hsplit : w < 1537
  · by_cases hsplit : w < 769
    · by_cases hsplit : w < 385
      · by_cases hsplit : w < 193
        · exact windowFn ps47 score47 (total ps47) score47_eq 1 192 w ws47_0 (by omega) (by omega)
        · exact windowFn ps47 score47 (total ps47) score47_eq 193 192 w ws47_1 (by omega) (by omega)
      · by_cases hsplit : w < 577
        · exact windowFn ps47 score47 (total ps47) score47_eq 385 192 w ws47_2 (by omega) (by omega)
        · exact windowFn ps47 score47 (total ps47) score47_eq 577 192 w ws47_3 (by omega) (by omega)
    · by_cases hsplit : w < 1153
      · by_cases hsplit : w < 961
        · exact windowFn ps47 score47 (total ps47) score47_eq 769 192 w ws47_4 (by omega) (by omega)
        · exact windowFn ps47 score47 (total ps47) score47_eq 961 192 w ws47_5 (by omega) (by omega)
      · by_cases hsplit : w < 1345
        · exact windowFn ps47 score47 (total ps47) score47_eq 1153 192 w ws47_6 (by omega) (by omega)
        · exact windowFn ps47 score47 (total ps47) score47_eq 1345 192 w ws47_7 (by omega) (by omega)
  · by_cases hsplit : w < 2305
    · by_cases hsplit : w < 1921
      · by_cases hsplit : w < 1729
        · exact windowFn ps47 score47 (total ps47) score47_eq 1537 192 w ws47_8 (by omega) (by omega)
        · exact windowFn ps47 score47 (total ps47) score47_eq 1729 192 w ws47_9 (by omega) (by omega)
      · by_cases hsplit : w < 2113
        · exact windowFn ps47 score47 (total ps47) score47_eq 1921 192 w ws47_10 (by omega) (by omega)
        · exact windowFn ps47 score47 (total ps47) score47_eq 2113 192 w ws47_11 (by omega) (by omega)
    · by_cases hsplit : w < 2689
      · by_cases hsplit : w < 2497
        · exact windowFn ps47 score47 (total ps47) score47_eq 2305 192 w ws47_12 (by omega) (by omega)
        · exact windowFn ps47 score47 (total ps47) score47_eq 2497 192 w ws47_13 (by omega) (by omega)
      · by_cases hsplit : w < 2881
        · exact windowFn ps47 score47 (total ps47) score47_eq 2689 192 w ws47_14 (by omega) (by omega)
        · exact windowFn ps47 score47 (total ps47) score47_eq 2881 111 w ws47_15 (by omega) (by omega)

private theorem group47 {M : Nat} (hlo : 290 ≤ M) (hhi : M ≤ 294) : Target M := by
  have hpieces : checkPieces 284 17 ps47 = true := by decide +kernel
  refine assemble (W := 2991) (by decide) (by decide +kernel) hpieces ?_ ?_ weights47 ?_
  · omega
  · omega
  · decide +kernel

private def ps48 : Pieces :=
  [(850968, 852027, 9074),
  (1009075, 1009498, 25083),
  (418538, 418975, 26420),
  (78310, 81535, 11516),
  (627600, 628703, 26987),
  (833786, 835634, 5282),
  (86961, 89732, 15028),
  (1007276, 1007765, 24802),
  (806354, 807107, 15332),
  (1209315, 1210617, 16200),
  (636191, 636981, 20577),
  (631944, 632790, 5474),
  (69660, 73339, 5768),
  (621297, 622382, 15120),
  (507326, 507765, 18634),
  (495484, 496124, 25067),
  (1213547, 1215063, 28237),
  (988810, 989312, 29881),
  (1221743, 1223684, 5763),
  (822802, 824290, 8109),
  (817266, 818511, 24697),
  (617210, 618104, 17702),
  (493854, 494431, 22653),
  (1201091, 1201966, 28474),
  (498777, 499546, 32140),
  (613019, 613731, 8329),
  (814578, 815699, 23435)]

private def score48 (w : Nat) : Nat :=
  Nat.add (share w 850968 852027 9074) (Nat.add (share w 1009075 1009498 25083) (Nat.add (share w 418538 418975 26420) (Nat.add (share w 78310 81535 11516) (Nat.add (share w 627600 628703 26987) (Nat.add (share w 833786 835634 5282) (Nat.add (share w 86961 89732 15028) (Nat.add (share w 1007276 1007765 24802) (Nat.add (share w 806354 807107 15332) (Nat.add (share w 1209315 1210617 16200) (Nat.add (share w 636191 636981 20577) (Nat.add (share w 631944 632790 5474) (Nat.add (share w 69660 73339 5768) (Nat.add (share w 621297 622382 15120) (Nat.add (share w 507326 507765 18634) (Nat.add (share w 495484 496124 25067) (Nat.add (share w 1213547 1215063 28237) (Nat.add (share w 988810 989312 29881) (Nat.add (share w 1221743 1223684 5763) (Nat.add (share w 822802 824290 8109) (Nat.add (share w 817266 818511 24697) (Nat.add (share w 617210 618104 17702) (Nat.add (share w 493854 494431 22653) (Nat.add (share w 1201091 1201966 28474) (Nat.add (share w 498777 499546 32140) (Nat.add (share w 613019 613731 8329) (Nat.add (share w 814578 815699 23435) (0)))))))))))))))))))))))))))
private theorem score48_eq (w : Nat) : score48 w = partialSum w ps48 := rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws48_0 : testFn score48 (19999 * 19 * total ps48) 1 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws48_1 : testFn score48 (19999 * 19 * total ps48) 193 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws48_2 : testFn score48 (19999 * 19 * total ps48) 385 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws48_3 : testFn score48 (19999 * 19 * total ps48) 577 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws48_4 : testFn score48 (19999 * 19 * total ps48) 769 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws48_5 : testFn score48 (19999 * 19 * total ps48) 961 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws48_6 : testFn score48 (19999 * 19 * total ps48) 1153 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws48_7 : testFn score48 (19999 * 19 * total ps48) 1345 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws48_8 : testFn score48 (19999 * 19 * total ps48) 1537 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws48_9 : testFn score48 (19999 * 19 * total ps48) 1729 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws48_10 : testFn score48 (19999 * 19 * total ps48) 1921 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws48_11 : testFn score48 (19999 * 19 * total ps48) 2113 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws48_12 : testFn score48 (19999 * 19 * total ps48) 2305 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws48_13 : testFn score48 (19999 * 19 * total ps48) 2497 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws48_14 : testFn score48 (19999 * 19 * total ps48) 2689 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws48_15 : testFn score48 (19999 * 19 * total ps48) 2881 163 = true := by
  decide +kernel

private theorem weights48 (w : Nat) (hw₁ : 1 ≤ w) (hw₂ : w < 1 + 3043) :
    100000 * partialSum w ps48 ≤ 19999 * (19 * w * total ps48) := by
  by_cases hsplit : w < 1537
  · by_cases hsplit : w < 769
    · by_cases hsplit : w < 385
      · by_cases hsplit : w < 193
        · exact windowFn ps48 score48 (total ps48) score48_eq 1 192 w ws48_0 (by omega) (by omega)
        · exact windowFn ps48 score48 (total ps48) score48_eq 193 192 w ws48_1 (by omega) (by omega)
      · by_cases hsplit : w < 577
        · exact windowFn ps48 score48 (total ps48) score48_eq 385 192 w ws48_2 (by omega) (by omega)
        · exact windowFn ps48 score48 (total ps48) score48_eq 577 192 w ws48_3 (by omega) (by omega)
    · by_cases hsplit : w < 1153
      · by_cases hsplit : w < 961
        · exact windowFn ps48 score48 (total ps48) score48_eq 769 192 w ws48_4 (by omega) (by omega)
        · exact windowFn ps48 score48 (total ps48) score48_eq 961 192 w ws48_5 (by omega) (by omega)
      · by_cases hsplit : w < 1345
        · exact windowFn ps48 score48 (total ps48) score48_eq 1153 192 w ws48_6 (by omega) (by omega)
        · exact windowFn ps48 score48 (total ps48) score48_eq 1345 192 w ws48_7 (by omega) (by omega)
  · by_cases hsplit : w < 2305
    · by_cases hsplit : w < 1921
      · by_cases hsplit : w < 1729
        · exact windowFn ps48 score48 (total ps48) score48_eq 1537 192 w ws48_8 (by omega) (by omega)
        · exact windowFn ps48 score48 (total ps48) score48_eq 1729 192 w ws48_9 (by omega) (by omega)
      · by_cases hsplit : w < 2113
        · exact windowFn ps48 score48 (total ps48) score48_eq 1921 192 w ws48_10 (by omega) (by omega)
        · exact windowFn ps48 score48 (total ps48) score48_eq 2113 192 w ws48_11 (by omega) (by omega)
    · by_cases hsplit : w < 2689
      · by_cases hsplit : w < 2497
        · exact windowFn ps48 score48 (total ps48) score48_eq 2305 192 w ws48_12 (by omega) (by omega)
        · exact windowFn ps48 score48 (total ps48) score48_eq 2497 192 w ws48_13 (by omega) (by omega)
      · by_cases hsplit : w < 2881
        · exact windowFn ps48 score48 (total ps48) score48_eq 2689 192 w ws48_14 (by omega) (by omega)
        · exact windowFn ps48 score48 (total ps48) score48_eq 2881 163 w ws48_15 (by omega) (by omega)

private theorem group48 {M : Nat} (hlo : 295 ≤ M) (hhi : M ≤ 299) : Target M := by
  have hpieces : checkPieces 289 17 ps48 = true := by decide +kernel
  refine assemble (W := 3043) (by decide) (by decide +kernel) hpieces ?_ ?_ weights48 ?_
  · omega
  · omega
  · decide +kernel

private def ps49 : Pieces :=
  [(820233, 821587, 4289),
  (1071877, 1072156, 25007),
  (633891, 634750, 33541),
  (498797, 499553, 27262),
  (631757, 632689, 5473),
  (1202038, 1202943, 40597),
  (993914, 994450, 19481),
  (617311, 618198, 30313),
  (623404, 624555, 22255),
  (861932, 862478, 12249),
  (611178, 611797, 17265),
  (93985, 96349, 2195),
  (839430, 840998, 8663),
  (76979, 80220, 17809),
  (988993, 989491, 53211),
  (995572, 996177, 45941),
  (1214019, 1215538, 16498),
  (847904, 849088, 18522),
  (845040, 846349, 20105),
  (817578, 818812, 20804),
  (68475, 72156, 10077),
  (1205928, 1207035, 30986),
  (1000447, 1001200, 13245),
  (493954, 494524, 8213)]

private def score49 (w : Nat) : Nat :=
  Nat.add (share w 820233 821587 4289) (Nat.add (share w 1071877 1072156 25007) (Nat.add (share w 633891 634750 33541) (Nat.add (share w 498797 499553 27262) (Nat.add (share w 631757 632689 5473) (Nat.add (share w 1202038 1202943 40597) (Nat.add (share w 993914 994450 19481) (Nat.add (share w 617311 618198 30313) (Nat.add (share w 623404 624555 22255) (Nat.add (share w 861932 862478 12249) (Nat.add (share w 611178 611797 17265) (Nat.add (share w 93985 96349 2195) (Nat.add (share w 839430 840998 8663) (Nat.add (share w 76979 80220 17809) (Nat.add (share w 988993 989491 53211) (Nat.add (share w 995572 996177 45941) (Nat.add (share w 1214019 1215538 16498) (Nat.add (share w 847904 849088 18522) (Nat.add (share w 845040 846349 20105) (Nat.add (share w 817578 818812 20804) (Nat.add (share w 68475 72156 10077) (Nat.add (share w 1205928 1207035 30986) (Nat.add (share w 1000447 1001200 13245) (Nat.add (share w 493954 494524 8213) (0))))))))))))))))))))))))
private theorem score49_eq (w : Nat) : score49 w = partialSum w ps49 := rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws49_0 : testFn score49 (19999 * 19 * total ps49) 1 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws49_1 : testFn score49 (19999 * 19 * total ps49) 193 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws49_2 : testFn score49 (19999 * 19 * total ps49) 385 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws49_3 : testFn score49 (19999 * 19 * total ps49) 577 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws49_4 : testFn score49 (19999 * 19 * total ps49) 769 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws49_5 : testFn score49 (19999 * 19 * total ps49) 961 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws49_6 : testFn score49 (19999 * 19 * total ps49) 1153 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws49_7 : testFn score49 (19999 * 19 * total ps49) 1345 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws49_8 : testFn score49 (19999 * 19 * total ps49) 1537 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws49_9 : testFn score49 (19999 * 19 * total ps49) 1729 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws49_10 : testFn score49 (19999 * 19 * total ps49) 1921 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws49_11 : testFn score49 (19999 * 19 * total ps49) 2113 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws49_12 : testFn score49 (19999 * 19 * total ps49) 2305 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws49_13 : testFn score49 (19999 * 19 * total ps49) 2497 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws49_14 : testFn score49 (19999 * 19 * total ps49) 2689 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws49_15 : testFn score49 (19999 * 19 * total ps49) 2881 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws49_16 : testFn score49 (19999 * 19 * total ps49) 3073 21 = true := by
  decide +kernel

private theorem weights49 (w : Nat) (hw₁ : 1 ≤ w) (hw₂ : w < 1 + 3093) :
    100000 * partialSum w ps49 ≤ 19999 * (19 * w * total ps49) := by
  by_cases hsplit : w < 1537
  · by_cases hsplit : w < 769
    · by_cases hsplit : w < 385
      · by_cases hsplit : w < 193
        · exact windowFn ps49 score49 (total ps49) score49_eq 1 192 w ws49_0 (by omega) (by omega)
        · exact windowFn ps49 score49 (total ps49) score49_eq 193 192 w ws49_1 (by omega) (by omega)
      · by_cases hsplit : w < 577
        · exact windowFn ps49 score49 (total ps49) score49_eq 385 192 w ws49_2 (by omega) (by omega)
        · exact windowFn ps49 score49 (total ps49) score49_eq 577 192 w ws49_3 (by omega) (by omega)
    · by_cases hsplit : w < 1153
      · by_cases hsplit : w < 961
        · exact windowFn ps49 score49 (total ps49) score49_eq 769 192 w ws49_4 (by omega) (by omega)
        · exact windowFn ps49 score49 (total ps49) score49_eq 961 192 w ws49_5 (by omega) (by omega)
      · by_cases hsplit : w < 1345
        · exact windowFn ps49 score49 (total ps49) score49_eq 1153 192 w ws49_6 (by omega) (by omega)
        · exact windowFn ps49 score49 (total ps49) score49_eq 1345 192 w ws49_7 (by omega) (by omega)
  · by_cases hsplit : w < 2305
    · by_cases hsplit : w < 1921
      · by_cases hsplit : w < 1729
        · exact windowFn ps49 score49 (total ps49) score49_eq 1537 192 w ws49_8 (by omega) (by omega)
        · exact windowFn ps49 score49 (total ps49) score49_eq 1729 192 w ws49_9 (by omega) (by omega)
      · by_cases hsplit : w < 2113
        · exact windowFn ps49 score49 (total ps49) score49_eq 1921 192 w ws49_10 (by omega) (by omega)
        · exact windowFn ps49 score49 (total ps49) score49_eq 2113 192 w ws49_11 (by omega) (by omega)
    · by_cases hsplit : w < 2689
      · by_cases hsplit : w < 2497
        · exact windowFn ps49 score49 (total ps49) score49_eq 2305 192 w ws49_12 (by omega) (by omega)
        · exact windowFn ps49 score49 (total ps49) score49_eq 2497 192 w ws49_13 (by omega) (by omega)
      · by_cases hsplit : w < 2881
        · exact windowFn ps49 score49 (total ps49) score49_eq 2689 192 w ws49_14 (by omega) (by omega)
        · by_cases hsplit : w < 3073
          · exact windowFn ps49 score49 (total ps49) score49_eq 2881 192 w ws49_15 (by omega) (by omega)
          · exact windowFn ps49 score49 (total ps49) score49_eq 3073 21 w ws49_16 (by omega) (by omega)

private theorem group49 {M : Nat} (hlo : 300 ≤ M) (hhi : M ≤ 304) : Target M := by
  have hpieces : checkPieces 294 17 ps49 = true := by decide +kernel
  refine assemble (W := 3093) (by decide) (by decide +kernel) hpieces ?_ ?_ weights49 ?_
  · omega
  · omega
  · decide +kernel

private def ps50 : Pieces :=
  [(494050, 494615, 34163),
  (631667, 632591, 7649),
  (354121, 354351, 20509),
  (994012, 994543, 13215),
  (823105, 824561, 9686),
  (611529, 612147, 37666),
  (613477, 614180, 16540),
  (844922, 846224, 13051),
  (842106, 843530, 12926),
  (1005421, 1005969, 29718),
  (820483, 821821, 19813),
  (998823, 999561, 27708),
  (992482, 992941, 12259),
  (84053, 86883, 7214),
  (507082, 507518, 30135),
  (625439, 626566, 16651),
  (615437, 616228, 14397),
  (1214704, 1216228, 31291),
  (495629, 496253, 20572),
  (109136, 110693, 17140),
  (500439, 501173, 7282),
  (847614, 848788, 20435),
  (1206767, 1207894, 23942),
  (75691, 78947, 6963),
  (617409, 618289, 31674),
  (92414, 94820, 12562),
  (1210611, 1211934, 16287)]

private def score50 (w : Nat) : Nat :=
  Nat.add (share w 494050 494615 34163) (Nat.add (share w 631667 632591 7649) (Nat.add (share w 354121 354351 20509) (Nat.add (share w 994012 994543 13215) (Nat.add (share w 823105 824561 9686) (Nat.add (share w 611529 612147 37666) (Nat.add (share w 613477 614180 16540) (Nat.add (share w 844922 846224 13051) (Nat.add (share w 842106 843530 12926) (Nat.add (share w 1005421 1005969 29718) (Nat.add (share w 820483 821821 19813) (Nat.add (share w 998823 999561 27708) (Nat.add (share w 992482 992941 12259) (Nat.add (share w 84053 86883 7214) (Nat.add (share w 507082 507518 30135) (Nat.add (share w 625439 626566 16651) (Nat.add (share w 615437 616228 14397) (Nat.add (share w 1214704 1216228 31291) (Nat.add (share w 495629 496253 20572) (Nat.add (share w 109136 110693 17140) (Nat.add (share w 500439 501173 7282) (Nat.add (share w 847614 848788 20435) (Nat.add (share w 1206767 1207894 23942) (Nat.add (share w 75691 78947 6963) (Nat.add (share w 617409 618289 31674) (Nat.add (share w 92414 94820 12562) (Nat.add (share w 1210611 1211934 16287) (0)))))))))))))))))))))))))))
private theorem score50_eq (w : Nat) : score50 w = partialSum w ps50 := rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws50_0 : testFn score50 (19999 * 19 * total ps50) 1 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws50_1 : testFn score50 (19999 * 19 * total ps50) 193 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws50_2 : testFn score50 (19999 * 19 * total ps50) 385 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws50_3 : testFn score50 (19999 * 19 * total ps50) 577 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws50_4 : testFn score50 (19999 * 19 * total ps50) 769 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws50_5 : testFn score50 (19999 * 19 * total ps50) 961 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws50_6 : testFn score50 (19999 * 19 * total ps50) 1153 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws50_7 : testFn score50 (19999 * 19 * total ps50) 1345 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws50_8 : testFn score50 (19999 * 19 * total ps50) 1537 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws50_9 : testFn score50 (19999 * 19 * total ps50) 1729 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws50_10 : testFn score50 (19999 * 19 * total ps50) 1921 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws50_11 : testFn score50 (19999 * 19 * total ps50) 2113 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws50_12 : testFn score50 (19999 * 19 * total ps50) 2305 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws50_13 : testFn score50 (19999 * 19 * total ps50) 2497 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws50_14 : testFn score50 (19999 * 19 * total ps50) 2689 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws50_15 : testFn score50 (19999 * 19 * total ps50) 2881 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws50_16 : testFn score50 (19999 * 19 * total ps50) 3073 62 = true := by
  decide +kernel

private theorem weights50 (w : Nat) (hw₁ : 1 ≤ w) (hw₂ : w < 1 + 3134) :
    100000 * partialSum w ps50 ≤ 19999 * (19 * w * total ps50) := by
  by_cases hsplit : w < 1537
  · by_cases hsplit : w < 769
    · by_cases hsplit : w < 385
      · by_cases hsplit : w < 193
        · exact windowFn ps50 score50 (total ps50) score50_eq 1 192 w ws50_0 (by omega) (by omega)
        · exact windowFn ps50 score50 (total ps50) score50_eq 193 192 w ws50_1 (by omega) (by omega)
      · by_cases hsplit : w < 577
        · exact windowFn ps50 score50 (total ps50) score50_eq 385 192 w ws50_2 (by omega) (by omega)
        · exact windowFn ps50 score50 (total ps50) score50_eq 577 192 w ws50_3 (by omega) (by omega)
    · by_cases hsplit : w < 1153
      · by_cases hsplit : w < 961
        · exact windowFn ps50 score50 (total ps50) score50_eq 769 192 w ws50_4 (by omega) (by omega)
        · exact windowFn ps50 score50 (total ps50) score50_eq 961 192 w ws50_5 (by omega) (by omega)
      · by_cases hsplit : w < 1345
        · exact windowFn ps50 score50 (total ps50) score50_eq 1153 192 w ws50_6 (by omega) (by omega)
        · exact windowFn ps50 score50 (total ps50) score50_eq 1345 192 w ws50_7 (by omega) (by omega)
  · by_cases hsplit : w < 2305
    · by_cases hsplit : w < 1921
      · by_cases hsplit : w < 1729
        · exact windowFn ps50 score50 (total ps50) score50_eq 1537 192 w ws50_8 (by omega) (by omega)
        · exact windowFn ps50 score50 (total ps50) score50_eq 1729 192 w ws50_9 (by omega) (by omega)
      · by_cases hsplit : w < 2113
        · exact windowFn ps50 score50 (total ps50) score50_eq 1921 192 w ws50_10 (by omega) (by omega)
        · exact windowFn ps50 score50 (total ps50) score50_eq 2113 192 w ws50_11 (by omega) (by omega)
    · by_cases hsplit : w < 2689
      · by_cases hsplit : w < 2497
        · exact windowFn ps50 score50 (total ps50) score50_eq 2305 192 w ws50_12 (by omega) (by omega)
        · exact windowFn ps50 score50 (total ps50) score50_eq 2497 192 w ws50_13 (by omega) (by omega)
      · by_cases hsplit : w < 2881
        · exact windowFn ps50 score50 (total ps50) score50_eq 2689 192 w ws50_14 (by omega) (by omega)
        · by_cases hsplit : w < 3073
          · exact windowFn ps50 score50 (total ps50) score50_eq 2881 192 w ws50_15 (by omega) (by omega)
          · exact windowFn ps50 score50 (total ps50) score50_eq 3073 62 w ws50_16 (by omega) (by omega)

private theorem group50 {M : Nat} (hlo : 305 ≤ M) (hhi : M ≤ 309) : Target M := by
  have hpieces : checkPieces 299 17 ps50 = true := by decide +kernel
  refine assemble (W := 3134) (by decide) (by decide +kernel) hpieces ?_ ?_ weights50 ?_
  · omega
  · omega
  · decide +kernel

private def ps51 : Pieces :=
  [(107341, 108963, 17197),
  (505315, 505912, 8601),
  (844694, 845982, 21177),
  (132012, 132401, 59363),
  (841934, 843338, 13947),
  (631579, 632401, 7042),
  (633657, 634383, 28625),
  (1222984, 1224896, 11993),
  (1211349, 1212683, 13131),
  (820724, 821935, 11748),
  (617599, 618463, 9715),
  (66223, 69901, 10229),
  (1215147, 1216672, 18607),
  (498835, 499568, 38001),
  (629515, 630499, 16162),
  (1005332, 1005875, 26247),
  (995711, 996302, 55776),
  (635608, 636378, 34029),
  (828537, 830159, 10731),
  (850104, 851151, 20545),
  (989341, 989832, 40316),
  (1207310, 1208448, 27397),
  (90894, 93338, 14110)]

private def score51 (w : Nat) : Nat :=
  Nat.add (share w 107341 108963 17197) (Nat.add (share w 505315 505912 8601) (Nat.add (share w 844694 845982 21177) (Nat.add (share w 132012 132401 59363) (Nat.add (share w 841934 843338 13947) (Nat.add (share w 631579 632401 7042) (Nat.add (share w 633657 634383 28625) (Nat.add (share w 1222984 1224896 11993) (Nat.add (share w 1211349 1212683 13131) (Nat.add (share w 820724 821935 11748) (Nat.add (share w 617599 618463 9715) (Nat.add (share w 66223 69901 10229) (Nat.add (share w 1215147 1216672 18607) (Nat.add (share w 498835 499568 38001) (Nat.add (share w 629515 630499 16162) (Nat.add (share w 1005332 1005875 26247) (Nat.add (share w 995711 996302 55776) (Nat.add (share w 635608 636378 34029) (Nat.add (share w 828537 830159 10731) (Nat.add (share w 850104 851151 20545) (Nat.add (share w 989341 989832 40316) (Nat.add (share w 1207310 1208448 27397) (Nat.add (share w 90894 93338 14110) (0)))))))))))))))))))))))
private theorem score51_eq (w : Nat) : score51 w = partialSum w ps51 := rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws51_0 : testFn score51 (19999 * 19 * total ps51) 1 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws51_1 : testFn score51 (19999 * 19 * total ps51) 193 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws51_2 : testFn score51 (19999 * 19 * total ps51) 385 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws51_3 : testFn score51 (19999 * 19 * total ps51) 577 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws51_4 : testFn score51 (19999 * 19 * total ps51) 769 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws51_5 : testFn score51 (19999 * 19 * total ps51) 961 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws51_6 : testFn score51 (19999 * 19 * total ps51) 1153 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws51_7 : testFn score51 (19999 * 19 * total ps51) 1345 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws51_8 : testFn score51 (19999 * 19 * total ps51) 1537 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws51_9 : testFn score51 (19999 * 19 * total ps51) 1729 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws51_10 : testFn score51 (19999 * 19 * total ps51) 1921 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws51_11 : testFn score51 (19999 * 19 * total ps51) 2113 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws51_12 : testFn score51 (19999 * 19 * total ps51) 2305 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws51_13 : testFn score51 (19999 * 19 * total ps51) 2497 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws51_14 : testFn score51 (19999 * 19 * total ps51) 2689 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws51_15 : testFn score51 (19999 * 19 * total ps51) 2881 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws51_16 : testFn score51 (19999 * 19 * total ps51) 3073 87 = true := by
  decide +kernel

private theorem weights51 (w : Nat) (hw₁ : 1 ≤ w) (hw₂ : w < 1 + 3159) :
    100000 * partialSum w ps51 ≤ 19999 * (19 * w * total ps51) := by
  by_cases hsplit : w < 1537
  · by_cases hsplit : w < 769
    · by_cases hsplit : w < 385
      · by_cases hsplit : w < 193
        · exact windowFn ps51 score51 (total ps51) score51_eq 1 192 w ws51_0 (by omega) (by omega)
        · exact windowFn ps51 score51 (total ps51) score51_eq 193 192 w ws51_1 (by omega) (by omega)
      · by_cases hsplit : w < 577
        · exact windowFn ps51 score51 (total ps51) score51_eq 385 192 w ws51_2 (by omega) (by omega)
        · exact windowFn ps51 score51 (total ps51) score51_eq 577 192 w ws51_3 (by omega) (by omega)
    · by_cases hsplit : w < 1153
      · by_cases hsplit : w < 961
        · exact windowFn ps51 score51 (total ps51) score51_eq 769 192 w ws51_4 (by omega) (by omega)
        · exact windowFn ps51 score51 (total ps51) score51_eq 961 192 w ws51_5 (by omega) (by omega)
      · by_cases hsplit : w < 1345
        · exact windowFn ps51 score51 (total ps51) score51_eq 1153 192 w ws51_6 (by omega) (by omega)
        · exact windowFn ps51 score51 (total ps51) score51_eq 1345 192 w ws51_7 (by omega) (by omega)
  · by_cases hsplit : w < 2305
    · by_cases hsplit : w < 1921
      · by_cases hsplit : w < 1729
        · exact windowFn ps51 score51 (total ps51) score51_eq 1537 192 w ws51_8 (by omega) (by omega)
        · exact windowFn ps51 score51 (total ps51) score51_eq 1729 192 w ws51_9 (by omega) (by omega)
      · by_cases hsplit : w < 2113
        · exact windowFn ps51 score51 (total ps51) score51_eq 1921 192 w ws51_10 (by omega) (by omega)
        · exact windowFn ps51 score51 (total ps51) score51_eq 2113 192 w ws51_11 (by omega) (by omega)
    · by_cases hsplit : w < 2689
      · by_cases hsplit : w < 2497
        · exact windowFn ps51 score51 (total ps51) score51_eq 2305 192 w ws51_12 (by omega) (by omega)
        · exact windowFn ps51 score51 (total ps51) score51_eq 2497 192 w ws51_13 (by omega) (by omega)
      · by_cases hsplit : w < 2881
        · exact windowFn ps51 score51 (total ps51) score51_eq 2689 192 w ws51_14 (by omega) (by omega)
        · by_cases hsplit : w < 3073
          · exact windowFn ps51 score51 (total ps51) score51_eq 2881 192 w ws51_15 (by omega) (by omega)
          · exact windowFn ps51 score51 (total ps51) score51_eq 3073 87 w ws51_16 (by omega) (by omega)

private theorem group51 {M : Nat} (hlo : 310 ≤ M) (hhi : M ≤ 314) : Target M := by
  have hpieces : checkPieces 304 17 ps51 = true := by decide +kernel
  refine assemble (W := 3159) (by decide) (by decide +kernel) hpieces ?_ ?_ weights51 ?_
  · omega
  · omega
  · decide +kernel

private def ps52 : Pieces :=
  [(89423, 91902, 11433),
  (813101, 814091, 14983),
  (844475, 845748, 19270),
  (358700, 358963, 18510),
  (828581, 830220, 10498),
  (611863, 612478, 25517),
  (847199, 848359, 13813),
  (989507, 989994, 32915),
  (1215790, 1217317, 22193),
  (615790, 616565, 39993),
  (623482, 624578, 10864),
  (1005247, 1005784, 10504),
  (73242, 76518, 9996),
  (1208098, 1209252, 22115),
  (992713, 993168, 26708),
  (503616, 504249, 12874),
  (995777, 996361, 52528),
  (621527, 622551, 24611),
  (823482, 824816, 11013),
  (1211826, 1213166, 18446),
  (81332, 84210, 13520),
  (609975, 610509, 21545),
  (1204110, 1205075, 16448),
  (1002025, 1002680, 13593),
  (491065, 491511, 41364),
  (849941, 850985, 12181)]

private def score52 (w : Nat) : Nat :=
  Nat.add (share w 89423 91902 11433) (Nat.add (share w 813101 814091 14983) (Nat.add (share w 844475 845748 19270) (Nat.add (share w 358700 358963 18510) (Nat.add (share w 828581 830220 10498) (Nat.add (share w 611863 612478 25517) (Nat.add (share w 847199 848359 13813) (Nat.add (share w 989507 989994 32915) (Nat.add (share w 1215790 1217317 22193) (Nat.add (share w 615790 616565 39993) (Nat.add (share w 623482 624578 10864) (Nat.add (share w 1005247 1005784 10504) (Nat.add (share w 73242 76518 9996) (Nat.add (share w 1208098 1209252 22115) (Nat.add (share w 992713 993168 26708) (Nat.add (share w 503616 504249 12874) (Nat.add (share w 995777 996361 52528) (Nat.add (share w 621527 622551 24611) (Nat.add (share w 823482 824816 11013) (Nat.add (share w 1211826 1213166 18446) (Nat.add (share w 81332 84210 13520) (Nat.add (share w 609975 610509 21545) (Nat.add (share w 1204110 1205075 16448) (Nat.add (share w 1002025 1002680 13593) (Nat.add (share w 491065 491511 41364) (Nat.add (share w 849941 850985 12181) (0))))))))))))))))))))))))))
private theorem score52_eq (w : Nat) : score52 w = partialSum w ps52 := rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws52_0 : testFn score52 (19999 * 19 * total ps52) 1 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws52_1 : testFn score52 (19999 * 19 * total ps52) 193 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws52_2 : testFn score52 (19999 * 19 * total ps52) 385 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws52_3 : testFn score52 (19999 * 19 * total ps52) 577 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws52_4 : testFn score52 (19999 * 19 * total ps52) 769 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws52_5 : testFn score52 (19999 * 19 * total ps52) 961 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws52_6 : testFn score52 (19999 * 19 * total ps52) 1153 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws52_7 : testFn score52 (19999 * 19 * total ps52) 1345 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws52_8 : testFn score52 (19999 * 19 * total ps52) 1537 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws52_9 : testFn score52 (19999 * 19 * total ps52) 1729 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws52_10 : testFn score52 (19999 * 19 * total ps52) 1921 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws52_11 : testFn score52 (19999 * 19 * total ps52) 2113 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws52_12 : testFn score52 (19999 * 19 * total ps52) 2305 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws52_13 : testFn score52 (19999 * 19 * total ps52) 2497 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws52_14 : testFn score52 (19999 * 19 * total ps52) 2689 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws52_15 : testFn score52 (19999 * 19 * total ps52) 2881 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws52_16 : testFn score52 (19999 * 19 * total ps52) 3073 165 = true := by
  decide +kernel

private theorem weights52 (w : Nat) (hw₁ : 1 ≤ w) (hw₂ : w < 1 + 3237) :
    100000 * partialSum w ps52 ≤ 19999 * (19 * w * total ps52) := by
  by_cases hsplit : w < 1537
  · by_cases hsplit : w < 769
    · by_cases hsplit : w < 385
      · by_cases hsplit : w < 193
        · exact windowFn ps52 score52 (total ps52) score52_eq 1 192 w ws52_0 (by omega) (by omega)
        · exact windowFn ps52 score52 (total ps52) score52_eq 193 192 w ws52_1 (by omega) (by omega)
      · by_cases hsplit : w < 577
        · exact windowFn ps52 score52 (total ps52) score52_eq 385 192 w ws52_2 (by omega) (by omega)
        · exact windowFn ps52 score52 (total ps52) score52_eq 577 192 w ws52_3 (by omega) (by omega)
    · by_cases hsplit : w < 1153
      · by_cases hsplit : w < 961
        · exact windowFn ps52 score52 (total ps52) score52_eq 769 192 w ws52_4 (by omega) (by omega)
        · exact windowFn ps52 score52 (total ps52) score52_eq 961 192 w ws52_5 (by omega) (by omega)
      · by_cases hsplit : w < 1345
        · exact windowFn ps52 score52 (total ps52) score52_eq 1153 192 w ws52_6 (by omega) (by omega)
        · exact windowFn ps52 score52 (total ps52) score52_eq 1345 192 w ws52_7 (by omega) (by omega)
  · by_cases hsplit : w < 2305
    · by_cases hsplit : w < 1921
      · by_cases hsplit : w < 1729
        · exact windowFn ps52 score52 (total ps52) score52_eq 1537 192 w ws52_8 (by omega) (by omega)
        · exact windowFn ps52 score52 (total ps52) score52_eq 1729 192 w ws52_9 (by omega) (by omega)
      · by_cases hsplit : w < 2113
        · exact windowFn ps52 score52 (total ps52) score52_eq 1921 192 w ws52_10 (by omega) (by omega)
        · exact windowFn ps52 score52 (total ps52) score52_eq 2113 192 w ws52_11 (by omega) (by omega)
    · by_cases hsplit : w < 2689
      · by_cases hsplit : w < 2497
        · exact windowFn ps52 score52 (total ps52) score52_eq 2305 192 w ws52_12 (by omega) (by omega)
        · exact windowFn ps52 score52 (total ps52) score52_eq 2497 192 w ws52_13 (by omega) (by omega)
      · by_cases hsplit : w < 2881
        · exact windowFn ps52 score52 (total ps52) score52_eq 2689 192 w ws52_14 (by omega) (by omega)
        · by_cases hsplit : w < 3073
          · exact windowFn ps52 score52 (total ps52) score52_eq 2881 192 w ws52_15 (by omega) (by omega)
          · exact windowFn ps52 score52 (total ps52) score52_eq 3073 165 w ws52_16 (by omega) (by omega)

private theorem group52 {M : Nat} (hlo : 315 ≤ M) (hhi : M ≤ 319) : Target M := by
  have hpieces : checkPieces 309 17 ps52 = true := by decide +kernel
  refine assemble (W := 3237) (by decide) (by decide +kernel) hpieces ?_ ?_ weights52 ?_
  · omega
  · omega
  · decide +kernel

private def ps53 : Pieces :=
  [(610158, 610693, 5762),
  (494321, 494869, 21441),
  (997337, 998013, 33070),
  (80037, 82934, 6716),
  (821069, 822368, 11248),
  (95961, 98086, 15881),
  (417081, 417533, 33682),
  (502012, 502647, 11961),
  (631330, 632220, 28442),
  (1208607, 1209772, 25608),
  (992823, 993275, 14712),
  (1006704, 1007177, 37915),
  (1204945, 1205931, 4422),
  (844369, 845635, 10937),
  (1003604, 1004197, 27308),
  (815950, 817042, 28758),
  (615902, 616672, 24410),
  (808328, 809106, 15729),
  (1212520, 1213868, 26907),
  (87999, 90510, 18636),
  (617780, 618629, 17148),
  (813470, 814457, 25242),
  (1216206, 1217733, 19342),
  (625417, 626508, 23931),
  (491202, 491645, 39555)]

private def score53 (w : Nat) : Nat :=
  Nat.add (share w 610158 610693 5762) (Nat.add (share w 494321 494869 21441) (Nat.add (share w 997337 998013 33070) (Nat.add (share w 80037 82934 6716) (Nat.add (share w 821069 822368 11248) (Nat.add (share w 95961 98086 15881) (Nat.add (share w 417081 417533 33682) (Nat.add (share w 502012 502647 11961) (Nat.add (share w 631330 632220 28442) (Nat.add (share w 1208607 1209772 25608) (Nat.add (share w 992823 993275 14712) (Nat.add (share w 1006704 1007177 37915) (Nat.add (share w 1204945 1205931 4422) (Nat.add (share w 844369 845635 10937) (Nat.add (share w 1003604 1004197 27308) (Nat.add (share w 815950 817042 28758) (Nat.add (share w 615902 616672 24410) (Nat.add (share w 808328 809106 15729) (Nat.add (share w 1212520 1213868 26907) (Nat.add (share w 87999 90510 18636) (Nat.add (share w 617780 618629 17148) (Nat.add (share w 813470 814457 25242) (Nat.add (share w 1216206 1217733 19342) (Nat.add (share w 625417 626508 23931) (Nat.add (share w 491202 491645 39555) (0)))))))))))))))))))))))))
private theorem score53_eq (w : Nat) : score53 w = partialSum w ps53 := rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws53_0 : testFn score53 (19999 * 19 * total ps53) 1 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws53_1 : testFn score53 (19999 * 19 * total ps53) 193 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws53_2 : testFn score53 (19999 * 19 * total ps53) 385 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws53_3 : testFn score53 (19999 * 19 * total ps53) 577 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws53_4 : testFn score53 (19999 * 19 * total ps53) 769 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws53_5 : testFn score53 (19999 * 19 * total ps53) 961 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws53_6 : testFn score53 (19999 * 19 * total ps53) 1153 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws53_7 : testFn score53 (19999 * 19 * total ps53) 1345 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws53_8 : testFn score53 (19999 * 19 * total ps53) 1537 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws53_9 : testFn score53 (19999 * 19 * total ps53) 1729 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws53_10 : testFn score53 (19999 * 19 * total ps53) 1921 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws53_11 : testFn score53 (19999 * 19 * total ps53) 2113 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws53_12 : testFn score53 (19999 * 19 * total ps53) 2305 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws53_13 : testFn score53 (19999 * 19 * total ps53) 2497 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws53_14 : testFn score53 (19999 * 19 * total ps53) 2689 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws53_15 : testFn score53 (19999 * 19 * total ps53) 2881 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws53_16 : testFn score53 (19999 * 19 * total ps53) 3073 174 = true := by
  decide +kernel

private theorem weights53 (w : Nat) (hw₁ : 1 ≤ w) (hw₂ : w < 1 + 3246) :
    100000 * partialSum w ps53 ≤ 19999 * (19 * w * total ps53) := by
  by_cases hsplit : w < 1537
  · by_cases hsplit : w < 769
    · by_cases hsplit : w < 385
      · by_cases hsplit : w < 193
        · exact windowFn ps53 score53 (total ps53) score53_eq 1 192 w ws53_0 (by omega) (by omega)
        · exact windowFn ps53 score53 (total ps53) score53_eq 193 192 w ws53_1 (by omega) (by omega)
      · by_cases hsplit : w < 577
        · exact windowFn ps53 score53 (total ps53) score53_eq 385 192 w ws53_2 (by omega) (by omega)
        · exact windowFn ps53 score53 (total ps53) score53_eq 577 192 w ws53_3 (by omega) (by omega)
    · by_cases hsplit : w < 1153
      · by_cases hsplit : w < 961
        · exact windowFn ps53 score53 (total ps53) score53_eq 769 192 w ws53_4 (by omega) (by omega)
        · exact windowFn ps53 score53 (total ps53) score53_eq 961 192 w ws53_5 (by omega) (by omega)
      · by_cases hsplit : w < 1345
        · exact windowFn ps53 score53 (total ps53) score53_eq 1153 192 w ws53_6 (by omega) (by omega)
        · exact windowFn ps53 score53 (total ps53) score53_eq 1345 192 w ws53_7 (by omega) (by omega)
  · by_cases hsplit : w < 2305
    · by_cases hsplit : w < 1921
      · by_cases hsplit : w < 1729
        · exact windowFn ps53 score53 (total ps53) score53_eq 1537 192 w ws53_8 (by omega) (by omega)
        · exact windowFn ps53 score53 (total ps53) score53_eq 1729 192 w ws53_9 (by omega) (by omega)
      · by_cases hsplit : w < 2113
        · exact windowFn ps53 score53 (total ps53) score53_eq 1921 192 w ws53_10 (by omega) (by omega)
        · exact windowFn ps53 score53 (total ps53) score53_eq 2113 192 w ws53_11 (by omega) (by omega)
    · by_cases hsplit : w < 2689
      · by_cases hsplit : w < 2497
        · exact windowFn ps53 score53 (total ps53) score53_eq 2305 192 w ws53_12 (by omega) (by omega)
        · exact windowFn ps53 score53 (total ps53) score53_eq 2497 192 w ws53_13 (by omega) (by omega)
      · by_cases hsplit : w < 2881
        · exact windowFn ps53 score53 (total ps53) score53_eq 2689 192 w ws53_14 (by omega) (by omega)
        · by_cases hsplit : w < 3073
          · exact windowFn ps53 score53 (total ps53) score53_eq 2881 192 w ws53_15 (by omega) (by omega)
          · exact windowFn ps53 score53 (total ps53) score53_eq 3073 174 w ws53_16 (by omega) (by omega)

private theorem group53 {M : Nat} (hlo : 320 ≤ M) (hhi : M ≤ 324) : Target M := by
  have hpieces : checkPieces 314 17 ps53 = true := by decide +kernel
  refine assemble (W := 3246) (by decide) (by decide +kernel) hpieces ?_ ?_ weights53 ?_
  · omega
  · omega
  · decide +kernel

private def ps54 : Pieces :=
  [(86620, 89159, 16005),
  (994373, 994885, 25255),
  (823748, 825135, 17299),
  (616011, 616776, 17669),
  (844162, 845414, 20677),
  (621652, 622643, 25266),
  (989824, 990304, 61003),
  (94457, 96622, 13982),
  (610337, 610872, 28578),
  (1006600, 1007069, 25692),
  (78783, 81696, 9987),
  (612334, 612945, 24869),
  (625412, 626472, 15370),
  (1212969, 1214321, 38861),
  (821289, 822471, 9655),
  (494406, 494948, 26568),
  (818714, 819901, 17991),
  (503504, 504121, 17150),
  (133642, 133935, 57111),
  (838971, 840445, 11771),
  (1209348, 1210526, 26304),
  (998894, 999588, 29909),
  (1220454, 1222158, 8608)]

private def score54 (w : Nat) : Nat :=
  Nat.add (share w 86620 89159 16005) (Nat.add (share w 994373 994885 25255) (Nat.add (share w 823748 825135 17299) (Nat.add (share w 616011 616776 17669) (Nat.add (share w 844162 845414 20677) (Nat.add (share w 621652 622643 25266) (Nat.add (share w 989824 990304 61003) (Nat.add (share w 94457 96622 13982) (Nat.add (share w 610337 610872 28578) (Nat.add (share w 1006600 1007069 25692) (Nat.add (share w 78783 81696 9987) (Nat.add (share w 612334 612945 24869) (Nat.add (share w 625412 626472 15370) (Nat.add (share w 1212969 1214321 38861) (Nat.add (share w 821289 822471 9655) (Nat.add (share w 494406 494948 26568) (Nat.add (share w 818714 819901 17991) (Nat.add (share w 503504 504121 17150) (Nat.add (share w 133642 133935 57111) (Nat.add (share w 838971 840445 11771) (Nat.add (share w 1209348 1210526 26304) (Nat.add (share w 998894 999588 29909) (Nat.add (share w 1220454 1222158 8608) (0)))))))))))))))))))))))
private theorem score54_eq (w : Nat) : score54 w = partialSum w ps54 := rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws54_0 : testFn score54 (19999 * 19 * total ps54) 1 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws54_1 : testFn score54 (19999 * 19 * total ps54) 193 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws54_2 : testFn score54 (19999 * 19 * total ps54) 385 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws54_3 : testFn score54 (19999 * 19 * total ps54) 577 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws54_4 : testFn score54 (19999 * 19 * total ps54) 769 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws54_5 : testFn score54 (19999 * 19 * total ps54) 961 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws54_6 : testFn score54 (19999 * 19 * total ps54) 1153 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws54_7 : testFn score54 (19999 * 19 * total ps54) 1345 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws54_8 : testFn score54 (19999 * 19 * total ps54) 1537 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws54_9 : testFn score54 (19999 * 19 * total ps54) 1729 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws54_10 : testFn score54 (19999 * 19 * total ps54) 1921 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws54_11 : testFn score54 (19999 * 19 * total ps54) 2113 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws54_12 : testFn score54 (19999 * 19 * total ps54) 2305 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws54_13 : testFn score54 (19999 * 19 * total ps54) 2497 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws54_14 : testFn score54 (19999 * 19 * total ps54) 2689 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws54_15 : testFn score54 (19999 * 19 * total ps54) 2881 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws54_16 : testFn score54 (19999 * 19 * total ps54) 3073 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws54_17 : testFn score54 (19999 * 19 * total ps54) 3265 84 = true := by
  decide +kernel

private theorem weights54 (w : Nat) (hw₁ : 1 ≤ w) (hw₂ : w < 1 + 3348) :
    100000 * partialSum w ps54 ≤ 19999 * (19 * w * total ps54) := by
  by_cases hsplit : w < 1729
  · by_cases hsplit : w < 769
    · by_cases hsplit : w < 385
      · by_cases hsplit : w < 193
        · exact windowFn ps54 score54 (total ps54) score54_eq 1 192 w ws54_0 (by omega) (by omega)
        · exact windowFn ps54 score54 (total ps54) score54_eq 193 192 w ws54_1 (by omega) (by omega)
      · by_cases hsplit : w < 577
        · exact windowFn ps54 score54 (total ps54) score54_eq 385 192 w ws54_2 (by omega) (by omega)
        · exact windowFn ps54 score54 (total ps54) score54_eq 577 192 w ws54_3 (by omega) (by omega)
    · by_cases hsplit : w < 1153
      · by_cases hsplit : w < 961
        · exact windowFn ps54 score54 (total ps54) score54_eq 769 192 w ws54_4 (by omega) (by omega)
        · exact windowFn ps54 score54 (total ps54) score54_eq 961 192 w ws54_5 (by omega) (by omega)
      · by_cases hsplit : w < 1345
        · exact windowFn ps54 score54 (total ps54) score54_eq 1153 192 w ws54_6 (by omega) (by omega)
        · by_cases hsplit : w < 1537
          · exact windowFn ps54 score54 (total ps54) score54_eq 1345 192 w ws54_7 (by omega) (by omega)
          · exact windowFn ps54 score54 (total ps54) score54_eq 1537 192 w ws54_8 (by omega) (by omega)
  · by_cases hsplit : w < 2497
    · by_cases hsplit : w < 2113
      · by_cases hsplit : w < 1921
        · exact windowFn ps54 score54 (total ps54) score54_eq 1729 192 w ws54_9 (by omega) (by omega)
        · exact windowFn ps54 score54 (total ps54) score54_eq 1921 192 w ws54_10 (by omega) (by omega)
      · by_cases hsplit : w < 2305
        · exact windowFn ps54 score54 (total ps54) score54_eq 2113 192 w ws54_11 (by omega) (by omega)
        · exact windowFn ps54 score54 (total ps54) score54_eq 2305 192 w ws54_12 (by omega) (by omega)
    · by_cases hsplit : w < 2881
      · by_cases hsplit : w < 2689
        · exact windowFn ps54 score54 (total ps54) score54_eq 2497 192 w ws54_13 (by omega) (by omega)
        · exact windowFn ps54 score54 (total ps54) score54_eq 2689 192 w ws54_14 (by omega) (by omega)
      · by_cases hsplit : w < 3073
        · exact windowFn ps54 score54 (total ps54) score54_eq 2881 192 w ws54_15 (by omega) (by omega)
        · by_cases hsplit : w < 3265
          · exact windowFn ps54 score54 (total ps54) score54_eq 3073 192 w ws54_16 (by omega) (by omega)
          · exact windowFn ps54 score54 (total ps54) score54_eq 3265 84 w ws54_17 (by omega) (by omega)

private theorem group54 {M : Nat} (hlo : 325 ≤ M) (hhi : M ≤ 329) : Target M := by
  have hpieces : checkPieces 319 17 ps54 = true := by decide +kernel
  refine assemble (W := 3348) (by decide) (by decide +kernel) hpieces ?_ ?_ weights54 ?_
  · omega
  · omega
  · decide +kernel

private def ps55 : Pieces :=
  [(991514, 991902, 19354),
  (1006499, 1006965, 17280),
  (1003493, 1004072, 13070),
  (494489, 495025, 19475),
  (989975, 990452, 38922),
  (846559, 847694, 21242),
  (1202454, 1203297, 28521),
  (498904, 499595, 23938),
  (627314, 628308, 18504),
  (1206270, 1207287, 12045),
  (69851, 73142, 1306),
  (131579, 131965, 49362),
  (636907, 637591, 21962),
  (1213623, 1214979, 27709),
  (77567, 80495, 17461),
  (1209828, 1211013, 13602),
  (1008098, 1008511, 31237),
  (1001932, 1002561, 10379),
  (1005005, 1005527, 16608),
  (621692, 622672, 11121),
  (806603, 807287, 6410),
  (1231952, 1234161, 4533),
  (811598, 812479, 32470),
  (625407, 626455, 18686),
  (616118, 616877, 34374),
  (838867, 840319, 14612),
  (821396, 822672, 12581),
  (85283, 87848, 17379)]

private def score55 (w : Nat) : Nat :=
  Nat.add (share w 991514 991902 19354) (Nat.add (share w 1006499 1006965 17280) (Nat.add (share w 1003493 1004072 13070) (Nat.add (share w 494489 495025 19475) (Nat.add (share w 989975 990452 38922) (Nat.add (share w 846559 847694 21242) (Nat.add (share w 1202454 1203297 28521) (Nat.add (share w 498904 499595 23938) (Nat.add (share w 627314 628308 18504) (Nat.add (share w 1206270 1207287 12045) (Nat.add (share w 69851 73142 1306) (Nat.add (share w 131579 131965 49362) (Nat.add (share w 636907 637591 21962) (Nat.add (share w 1213623 1214979 27709) (Nat.add (share w 77567 80495 17461) (Nat.add (share w 1209828 1211013 13602) (Nat.add (share w 1008098 1008511 31237) (Nat.add (share w 1001932 1002561 10379) (Nat.add (share w 1005005 1005527 16608) (Nat.add (share w 621692 622672 11121) (Nat.add (share w 806603 807287 6410) (Nat.add (share w 1231952 1234161 4533) (Nat.add (share w 811598 812479 32470) (Nat.add (share w 625407 626455 18686) (Nat.add (share w 616118 616877 34374) (Nat.add (share w 838867 840319 14612) (Nat.add (share w 821396 822672 12581) (Nat.add (share w 85283 87848 17379) (0))))))))))))))))))))))))))))
private theorem score55_eq (w : Nat) : score55 w = partialSum w ps55 := rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws55_0 : testFn score55 (19999 * 19 * total ps55) 1 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws55_1 : testFn score55 (19999 * 19 * total ps55) 193 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws55_2 : testFn score55 (19999 * 19 * total ps55) 385 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws55_3 : testFn score55 (19999 * 19 * total ps55) 577 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws55_4 : testFn score55 (19999 * 19 * total ps55) 769 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws55_5 : testFn score55 (19999 * 19 * total ps55) 961 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws55_6 : testFn score55 (19999 * 19 * total ps55) 1153 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws55_7 : testFn score55 (19999 * 19 * total ps55) 1345 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws55_8 : testFn score55 (19999 * 19 * total ps55) 1537 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws55_9 : testFn score55 (19999 * 19 * total ps55) 1729 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws55_10 : testFn score55 (19999 * 19 * total ps55) 1921 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws55_11 : testFn score55 (19999 * 19 * total ps55) 2113 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws55_12 : testFn score55 (19999 * 19 * total ps55) 2305 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws55_13 : testFn score55 (19999 * 19 * total ps55) 2497 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws55_14 : testFn score55 (19999 * 19 * total ps55) 2689 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws55_15 : testFn score55 (19999 * 19 * total ps55) 2881 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws55_16 : testFn score55 (19999 * 19 * total ps55) 3073 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws55_17 : testFn score55 (19999 * 19 * total ps55) 3265 137 = true := by
  decide +kernel

private theorem weights55 (w : Nat) (hw₁ : 1 ≤ w) (hw₂ : w < 1 + 3401) :
    100000 * partialSum w ps55 ≤ 19999 * (19 * w * total ps55) := by
  by_cases hsplit : w < 1729
  · by_cases hsplit : w < 769
    · by_cases hsplit : w < 385
      · by_cases hsplit : w < 193
        · exact windowFn ps55 score55 (total ps55) score55_eq 1 192 w ws55_0 (by omega) (by omega)
        · exact windowFn ps55 score55 (total ps55) score55_eq 193 192 w ws55_1 (by omega) (by omega)
      · by_cases hsplit : w < 577
        · exact windowFn ps55 score55 (total ps55) score55_eq 385 192 w ws55_2 (by omega) (by omega)
        · exact windowFn ps55 score55 (total ps55) score55_eq 577 192 w ws55_3 (by omega) (by omega)
    · by_cases hsplit : w < 1153
      · by_cases hsplit : w < 961
        · exact windowFn ps55 score55 (total ps55) score55_eq 769 192 w ws55_4 (by omega) (by omega)
        · exact windowFn ps55 score55 (total ps55) score55_eq 961 192 w ws55_5 (by omega) (by omega)
      · by_cases hsplit : w < 1345
        · exact windowFn ps55 score55 (total ps55) score55_eq 1153 192 w ws55_6 (by omega) (by omega)
        · by_cases hsplit : w < 1537
          · exact windowFn ps55 score55 (total ps55) score55_eq 1345 192 w ws55_7 (by omega) (by omega)
          · exact windowFn ps55 score55 (total ps55) score55_eq 1537 192 w ws55_8 (by omega) (by omega)
  · by_cases hsplit : w < 2497
    · by_cases hsplit : w < 2113
      · by_cases hsplit : w < 1921
        · exact windowFn ps55 score55 (total ps55) score55_eq 1729 192 w ws55_9 (by omega) (by omega)
        · exact windowFn ps55 score55 (total ps55) score55_eq 1921 192 w ws55_10 (by omega) (by omega)
      · by_cases hsplit : w < 2305
        · exact windowFn ps55 score55 (total ps55) score55_eq 2113 192 w ws55_11 (by omega) (by omega)
        · exact windowFn ps55 score55 (total ps55) score55_eq 2305 192 w ws55_12 (by omega) (by omega)
    · by_cases hsplit : w < 2881
      · by_cases hsplit : w < 2689
        · exact windowFn ps55 score55 (total ps55) score55_eq 2497 192 w ws55_13 (by omega) (by omega)
        · exact windowFn ps55 score55 (total ps55) score55_eq 2689 192 w ws55_14 (by omega) (by omega)
      · by_cases hsplit : w < 3073
        · exact windowFn ps55 score55 (total ps55) score55_eq 2881 192 w ws55_15 (by omega) (by omega)
        · by_cases hsplit : w < 3265
          · exact windowFn ps55 score55 (total ps55) score55_eq 3073 192 w ws55_16 (by omega) (by omega)
          · exact windowFn ps55 score55 (total ps55) score55_eq 3265 137 w ws55_17 (by omega) (by omega)

private theorem group55 {M : Nat} (hlo : 330 ≤ M) (hhi : M ≤ 334) : Target M := by
  have hpieces : checkPieces 324 17 ps55 = true := by decide +kernel
  refine assemble (W := 3401) (by decide) (by decide +kernel) hpieces ?_ ?_ weights55 ?_
  · omega
  · omega
  · decide +kernel

private def ps56 : Pieces :=
  [(614420, 615101, 23605),
  (415836, 416267, 22509),
  (491589, 492025, 35278),
  (632927, 633727, 19494),
  (76388, 79328, 12317),
  (1206778, 1207806, 32462),
  (819222, 820268, 18969),
  (1225020, 1226874, 8075),
  (843865, 845097, 16668),
  (1004930, 1005447, 19564),
  (1000399, 1001077, 46759),
  (990122, 990595, 13148),
  (1210527, 1211722, 15390),
  (619918, 620813, 9465),
  (612629, 613237, 33723),
  (1070768, 1071028, 35043),
  (625397, 626438, 13708),
  (1009433, 1009791, 11307),
  (99185, 101067, 10711),
  (618116, 618937, 12319),
  (809422, 810207, 15518),
  (91586, 93821, 19520),
  (821604, 822865, 9736),
  (828871, 830418, 8866),
  (1214046, 1215405, 24480),
  (504915, 505479, 51570),
  (814336, 815312, 21976)]

private def score56 (w : Nat) : Nat :=
  Nat.add (share w 614420 615101 23605) (Nat.add (share w 415836 416267 22509) (Nat.add (share w 491589 492025 35278) (Nat.add (share w 632927 633727 19494) (Nat.add (share w 76388 79328 12317) (Nat.add (share w 1206778 1207806 32462) (Nat.add (share w 819222 820268 18969) (Nat.add (share w 1225020 1226874 8075) (Nat.add (share w 843865 845097 16668) (Nat.add (share w 1004930 1005447 19564) (Nat.add (share w 1000399 1001077 46759) (Nat.add (share w 990122 990595 13148) (Nat.add (share w 1210527 1211722 15390) (Nat.add (share w 619918 620813 9465) (Nat.add (share w 612629 613237 33723) (Nat.add (share w 1070768 1071028 35043) (Nat.add (share w 625397 626438 13708) (Nat.add (share w 1009433 1009791 11307) (Nat.add (share w 99185 101067 10711) (Nat.add (share w 618116 618937 12319) (Nat.add (share w 809422 810207 15518) (Nat.add (share w 91586 93821 19520) (Nat.add (share w 821604 822865 9736) (Nat.add (share w 828871 830418 8866) (Nat.add (share w 1214046 1215405 24480) (Nat.add (share w 504915 505479 51570) (Nat.add (share w 814336 815312 21976) (0)))))))))))))))))))))))))))
private theorem score56_eq (w : Nat) : score56 w = partialSum w ps56 := rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws56_0 : testFn score56 (19999 * 19 * total ps56) 1 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws56_1 : testFn score56 (19999 * 19 * total ps56) 193 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws56_2 : testFn score56 (19999 * 19 * total ps56) 385 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws56_3 : testFn score56 (19999 * 19 * total ps56) 577 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws56_4 : testFn score56 (19999 * 19 * total ps56) 769 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws56_5 : testFn score56 (19999 * 19 * total ps56) 961 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws56_6 : testFn score56 (19999 * 19 * total ps56) 1153 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws56_7 : testFn score56 (19999 * 19 * total ps56) 1345 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws56_8 : testFn score56 (19999 * 19 * total ps56) 1537 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws56_9 : testFn score56 (19999 * 19 * total ps56) 1729 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws56_10 : testFn score56 (19999 * 19 * total ps56) 1921 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws56_11 : testFn score56 (19999 * 19 * total ps56) 2113 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws56_12 : testFn score56 (19999 * 19 * total ps56) 2305 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws56_13 : testFn score56 (19999 * 19 * total ps56) 2497 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws56_14 : testFn score56 (19999 * 19 * total ps56) 2689 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws56_15 : testFn score56 (19999 * 19 * total ps56) 2881 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws56_16 : testFn score56 (19999 * 19 * total ps56) 3073 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws56_17 : testFn score56 (19999 * 19 * total ps56) 3265 185 = true := by
  decide +kernel

private theorem weights56 (w : Nat) (hw₁ : 1 ≤ w) (hw₂ : w < 1 + 3449) :
    100000 * partialSum w ps56 ≤ 19999 * (19 * w * total ps56) := by
  by_cases hsplit : w < 1729
  · by_cases hsplit : w < 769
    · by_cases hsplit : w < 385
      · by_cases hsplit : w < 193
        · exact windowFn ps56 score56 (total ps56) score56_eq 1 192 w ws56_0 (by omega) (by omega)
        · exact windowFn ps56 score56 (total ps56) score56_eq 193 192 w ws56_1 (by omega) (by omega)
      · by_cases hsplit : w < 577
        · exact windowFn ps56 score56 (total ps56) score56_eq 385 192 w ws56_2 (by omega) (by omega)
        · exact windowFn ps56 score56 (total ps56) score56_eq 577 192 w ws56_3 (by omega) (by omega)
    · by_cases hsplit : w < 1153
      · by_cases hsplit : w < 961
        · exact windowFn ps56 score56 (total ps56) score56_eq 769 192 w ws56_4 (by omega) (by omega)
        · exact windowFn ps56 score56 (total ps56) score56_eq 961 192 w ws56_5 (by omega) (by omega)
      · by_cases hsplit : w < 1345
        · exact windowFn ps56 score56 (total ps56) score56_eq 1153 192 w ws56_6 (by omega) (by omega)
        · by_cases hsplit : w < 1537
          · exact windowFn ps56 score56 (total ps56) score56_eq 1345 192 w ws56_7 (by omega) (by omega)
          · exact windowFn ps56 score56 (total ps56) score56_eq 1537 192 w ws56_8 (by omega) (by omega)
  · by_cases hsplit : w < 2497
    · by_cases hsplit : w < 2113
      · by_cases hsplit : w < 1921
        · exact windowFn ps56 score56 (total ps56) score56_eq 1729 192 w ws56_9 (by omega) (by omega)
        · exact windowFn ps56 score56 (total ps56) score56_eq 1921 192 w ws56_10 (by omega) (by omega)
      · by_cases hsplit : w < 2305
        · exact windowFn ps56 score56 (total ps56) score56_eq 2113 192 w ws56_11 (by omega) (by omega)
        · exact windowFn ps56 score56 (total ps56) score56_eq 2305 192 w ws56_12 (by omega) (by omega)
    · by_cases hsplit : w < 2881
      · by_cases hsplit : w < 2689
        · exact windowFn ps56 score56 (total ps56) score56_eq 2497 192 w ws56_13 (by omega) (by omega)
        · exact windowFn ps56 score56 (total ps56) score56_eq 2689 192 w ws56_14 (by omega) (by omega)
      · by_cases hsplit : w < 3073
        · exact windowFn ps56 score56 (total ps56) score56_eq 2881 192 w ws56_15 (by omega) (by omega)
        · by_cases hsplit : w < 3265
          · exact windowFn ps56 score56 (total ps56) score56_eq 3073 192 w ws56_16 (by omega) (by omega)
          · exact windowFn ps56 score56 (total ps56) score56_eq 3265 185 w ws56_17 (by omega) (by omega)

private theorem group56 {M : Nat} (hlo : 335 ≤ M) (hhi : M ≤ 339) : Target M := by
  have hpieces : checkPieces 329 17 ps56 = true := by decide +kernel
  refine assemble (W := 3449) (by decide) (by decide +kernel) hpieces ?_ ?_ weights56 ?_
  · omega
  · omega
  · decide +kernel

private def ps57 : Pieces :=
  [(498936, 499607, 29311),
  (632833, 633626, 33735),
  (627259, 628195, 14765),
  (638373, 638989, 16310),
  (843677, 844895, 10272),
  (623587, 624608, 18776),
  (97700, 99624, 12209),
  (1004856, 1005369, 24532),
  (640273, 640831, 20613),
  (1218143, 1219665, 6849),
  (812160, 813040, 10998),
  (836214, 837731, 10777),
  (821805, 822959, 15653),
  (1007856, 1008266, 43287),
  (1070781, 1071036, 41928),
  (619976, 620863, 9339),
  (819344, 820502, 6426),
  (1207519, 1208562, 17019),
  (1210979, 1212180, 21225),
  (491710, 492144, 8444),
  (846203, 847323, 32104),
  (82730, 85338, 16645),
  (90215, 92481, 14606),
  (504842, 505400, 38287),
  (1214662, 1216025, 23953),
  (990265, 990734, 34858),
  (1006307, 1006766, 18787),
  (1200376, 1201099, 18930)]

private def score57 (w : Nat) : Nat :=
  Nat.add (share w 498936 499607 29311) (Nat.add (share w 632833 633626 33735) (Nat.add (share w 627259 628195 14765) (Nat.add (share w 638373 638989 16310) (Nat.add (share w 843677 844895 10272) (Nat.add (share w 623587 624608 18776) (Nat.add (share w 97700 99624 12209) (Nat.add (share w 1004856 1005369 24532) (Nat.add (share w 640273 640831 20613) (Nat.add (share w 1218143 1219665 6849) (Nat.add (share w 812160 813040 10998) (Nat.add (share w 836214 837731 10777) (Nat.add (share w 821805 822959 15653) (Nat.add (share w 1007856 1008266 43287) (Nat.add (share w 1070781 1071036 41928) (Nat.add (share w 619976 620863 9339) (Nat.add (share w 819344 820502 6426) (Nat.add (share w 1207519 1208562 17019) (Nat.add (share w 1210979 1212180 21225) (Nat.add (share w 491710 492144 8444) (Nat.add (share w 846203 847323 32104) (Nat.add (share w 82730 85338 16645) (Nat.add (share w 90215 92481 14606) (Nat.add (share w 504842 505400 38287) (Nat.add (share w 1214662 1216025 23953) (Nat.add (share w 990265 990734 34858) (Nat.add (share w 1006307 1006766 18787) (Nat.add (share w 1200376 1201099 18930) (0))))))))))))))))))))))))))))
private theorem score57_eq (w : Nat) : score57 w = partialSum w ps57 := rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws57_0 : testFn score57 (19999 * 19 * total ps57) 1 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws57_1 : testFn score57 (19999 * 19 * total ps57) 193 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws57_2 : testFn score57 (19999 * 19 * total ps57) 385 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws57_3 : testFn score57 (19999 * 19 * total ps57) 577 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws57_4 : testFn score57 (19999 * 19 * total ps57) 769 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws57_5 : testFn score57 (19999 * 19 * total ps57) 961 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws57_6 : testFn score57 (19999 * 19 * total ps57) 1153 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws57_7 : testFn score57 (19999 * 19 * total ps57) 1345 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws57_8 : testFn score57 (19999 * 19 * total ps57) 1537 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws57_9 : testFn score57 (19999 * 19 * total ps57) 1729 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws57_10 : testFn score57 (19999 * 19 * total ps57) 1921 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws57_11 : testFn score57 (19999 * 19 * total ps57) 2113 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws57_12 : testFn score57 (19999 * 19 * total ps57) 2305 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws57_13 : testFn score57 (19999 * 19 * total ps57) 2497 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws57_14 : testFn score57 (19999 * 19 * total ps57) 2689 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws57_15 : testFn score57 (19999 * 19 * total ps57) 2881 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws57_16 : testFn score57 (19999 * 19 * total ps57) 3073 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws57_17 : testFn score57 (19999 * 19 * total ps57) 3265 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws57_18 : testFn score57 (19999 * 19 * total ps57) 3457 46 = true := by
  decide +kernel

private theorem weights57 (w : Nat) (hw₁ : 1 ≤ w) (hw₂ : w < 1 + 3502) :
    100000 * partialSum w ps57 ≤ 19999 * (19 * w * total ps57) := by
  by_cases hsplit : w < 1729
  · by_cases hsplit : w < 769
    · by_cases hsplit : w < 385
      · by_cases hsplit : w < 193
        · exact windowFn ps57 score57 (total ps57) score57_eq 1 192 w ws57_0 (by omega) (by omega)
        · exact windowFn ps57 score57 (total ps57) score57_eq 193 192 w ws57_1 (by omega) (by omega)
      · by_cases hsplit : w < 577
        · exact windowFn ps57 score57 (total ps57) score57_eq 385 192 w ws57_2 (by omega) (by omega)
        · exact windowFn ps57 score57 (total ps57) score57_eq 577 192 w ws57_3 (by omega) (by omega)
    · by_cases hsplit : w < 1153
      · by_cases hsplit : w < 961
        · exact windowFn ps57 score57 (total ps57) score57_eq 769 192 w ws57_4 (by omega) (by omega)
        · exact windowFn ps57 score57 (total ps57) score57_eq 961 192 w ws57_5 (by omega) (by omega)
      · by_cases hsplit : w < 1345
        · exact windowFn ps57 score57 (total ps57) score57_eq 1153 192 w ws57_6 (by omega) (by omega)
        · by_cases hsplit : w < 1537
          · exact windowFn ps57 score57 (total ps57) score57_eq 1345 192 w ws57_7 (by omega) (by omega)
          · exact windowFn ps57 score57 (total ps57) score57_eq 1537 192 w ws57_8 (by omega) (by omega)
  · by_cases hsplit : w < 2689
    · by_cases hsplit : w < 2113
      · by_cases hsplit : w < 1921
        · exact windowFn ps57 score57 (total ps57) score57_eq 1729 192 w ws57_9 (by omega) (by omega)
        · exact windowFn ps57 score57 (total ps57) score57_eq 1921 192 w ws57_10 (by omega) (by omega)
      · by_cases hsplit : w < 2305
        · exact windowFn ps57 score57 (total ps57) score57_eq 2113 192 w ws57_11 (by omega) (by omega)
        · by_cases hsplit : w < 2497
          · exact windowFn ps57 score57 (total ps57) score57_eq 2305 192 w ws57_12 (by omega) (by omega)
          · exact windowFn ps57 score57 (total ps57) score57_eq 2497 192 w ws57_13 (by omega) (by omega)
    · by_cases hsplit : w < 3073
      · by_cases hsplit : w < 2881
        · exact windowFn ps57 score57 (total ps57) score57_eq 2689 192 w ws57_14 (by omega) (by omega)
        · exact windowFn ps57 score57 (total ps57) score57_eq 2881 192 w ws57_15 (by omega) (by omega)
      · by_cases hsplit : w < 3265
        · exact windowFn ps57 score57 (total ps57) score57_eq 3073 192 w ws57_16 (by omega) (by omega)
        · by_cases hsplit : w < 3457
          · exact windowFn ps57 score57 (total ps57) score57_eq 3265 192 w ws57_17 (by omega) (by omega)
          · exact windowFn ps57 score57 (total ps57) score57_eq 3457 46 w ws57_18 (by omega) (by omega)

private theorem group57 {M : Nat} (hlo : 340 ≤ M) (hhi : M ≤ 344) : Target M := by
  have hpieces : checkPieces 334 17 ps57 = true := by decide +kernel
  refine assemble (W := 3502) (by decide) (by decide +kernel) hpieces ?_ ?_ weights57 ?_
  · omega
  · omega
  · decide +kernel

private def ps58 : Pieces :=
  [(1211639, 1212848, 7324),
  (638216, 638830, 31465),
  (66760, 70051, 8722),
  (812519, 813397, 22097),
  (1204596, 1205495, 45001),
  (504771, 505323, 47517),
  (1232766, 1234907, 4829),
  (616521, 617260, 20520),
  (1000387, 1001046, 28199),
  (133132, 133432, 35571),
  (994692, 995187, 27981),
  (81510, 84136, 12889),
  (833722, 835321, 13103),
  (636350, 637021, 29949),
  (848471, 849485, 21017),
  (1007740, 1008148, 44823),
  (74135, 77094, 12657),
  (629040, 629938, 39065),
  (1215061, 1216426, 17068),
  (990404, 990870, 49463),
  (845976, 847085, 19644),
  (807739, 808436, 23745),
  (1207999, 1209051, 16209)]

private def score58 (w : Nat) : Nat :=
  Nat.add (share w 1211639 1212848 7324) (Nat.add (share w 638216 638830 31465) (Nat.add (share w 66760 70051 8722) (Nat.add (share w 812519 813397 22097) (Nat.add (share w 1204596 1205495 45001) (Nat.add (share w 504771 505323 47517) (Nat.add (share w 1232766 1234907 4829) (Nat.add (share w 616521 617260 20520) (Nat.add (share w 1000387 1001046 28199) (Nat.add (share w 133132 133432 35571) (Nat.add (share w 994692 995187 27981) (Nat.add (share w 81510 84136 12889) (Nat.add (share w 833722 835321 13103) (Nat.add (share w 636350 637021 29949) (Nat.add (share w 848471 849485 21017) (Nat.add (share w 1007740 1008148 44823) (Nat.add (share w 74135 77094 12657) (Nat.add (share w 629040 629938 39065) (Nat.add (share w 1215061 1216426 17068) (Nat.add (share w 990404 990870 49463) (Nat.add (share w 845976 847085 19644) (Nat.add (share w 807739 808436 23745) (Nat.add (share w 1207999 1209051 16209) (0)))))))))))))))))))))))
private theorem score58_eq (w : Nat) : score58 w = partialSum w ps58 := rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws58_0 : testFn score58 (19999 * 19 * total ps58) 1 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws58_1 : testFn score58 (19999 * 19 * total ps58) 193 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws58_2 : testFn score58 (19999 * 19 * total ps58) 385 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws58_3 : testFn score58 (19999 * 19 * total ps58) 577 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws58_4 : testFn score58 (19999 * 19 * total ps58) 769 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws58_5 : testFn score58 (19999 * 19 * total ps58) 961 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws58_6 : testFn score58 (19999 * 19 * total ps58) 1153 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws58_7 : testFn score58 (19999 * 19 * total ps58) 1345 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws58_8 : testFn score58 (19999 * 19 * total ps58) 1537 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws58_9 : testFn score58 (19999 * 19 * total ps58) 1729 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws58_10 : testFn score58 (19999 * 19 * total ps58) 1921 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws58_11 : testFn score58 (19999 * 19 * total ps58) 2113 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws58_12 : testFn score58 (19999 * 19 * total ps58) 2305 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws58_13 : testFn score58 (19999 * 19 * total ps58) 2497 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws58_14 : testFn score58 (19999 * 19 * total ps58) 2689 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws58_15 : testFn score58 (19999 * 19 * total ps58) 2881 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws58_16 : testFn score58 (19999 * 19 * total ps58) 3073 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws58_17 : testFn score58 (19999 * 19 * total ps58) 3265 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws58_18 : testFn score58 (19999 * 19 * total ps58) 3457 96 = true := by
  decide +kernel

private theorem weights58 (w : Nat) (hw₁ : 1 ≤ w) (hw₂ : w < 1 + 3552) :
    100000 * partialSum w ps58 ≤ 19999 * (19 * w * total ps58) := by
  by_cases hsplit : w < 1729
  · by_cases hsplit : w < 769
    · by_cases hsplit : w < 385
      · by_cases hsplit : w < 193
        · exact windowFn ps58 score58 (total ps58) score58_eq 1 192 w ws58_0 (by omega) (by omega)
        · exact windowFn ps58 score58 (total ps58) score58_eq 193 192 w ws58_1 (by omega) (by omega)
      · by_cases hsplit : w < 577
        · exact windowFn ps58 score58 (total ps58) score58_eq 385 192 w ws58_2 (by omega) (by omega)
        · exact windowFn ps58 score58 (total ps58) score58_eq 577 192 w ws58_3 (by omega) (by omega)
    · by_cases hsplit : w < 1153
      · by_cases hsplit : w < 961
        · exact windowFn ps58 score58 (total ps58) score58_eq 769 192 w ws58_4 (by omega) (by omega)
        · exact windowFn ps58 score58 (total ps58) score58_eq 961 192 w ws58_5 (by omega) (by omega)
      · by_cases hsplit : w < 1345
        · exact windowFn ps58 score58 (total ps58) score58_eq 1153 192 w ws58_6 (by omega) (by omega)
        · by_cases hsplit : w < 1537
          · exact windowFn ps58 score58 (total ps58) score58_eq 1345 192 w ws58_7 (by omega) (by omega)
          · exact windowFn ps58 score58 (total ps58) score58_eq 1537 192 w ws58_8 (by omega) (by omega)
  · by_cases hsplit : w < 2689
    · by_cases hsplit : w < 2113
      · by_cases hsplit : w < 1921
        · exact windowFn ps58 score58 (total ps58) score58_eq 1729 192 w ws58_9 (by omega) (by omega)
        · exact windowFn ps58 score58 (total ps58) score58_eq 1921 192 w ws58_10 (by omega) (by omega)
      · by_cases hsplit : w < 2305
        · exact windowFn ps58 score58 (total ps58) score58_eq 2113 192 w ws58_11 (by omega) (by omega)
        · by_cases hsplit : w < 2497
          · exact windowFn ps58 score58 (total ps58) score58_eq 2305 192 w ws58_12 (by omega) (by omega)
          · exact windowFn ps58 score58 (total ps58) score58_eq 2497 192 w ws58_13 (by omega) (by omega)
    · by_cases hsplit : w < 3073
      · by_cases hsplit : w < 2881
        · exact windowFn ps58 score58 (total ps58) score58_eq 2689 192 w ws58_14 (by omega) (by omega)
        · exact windowFn ps58 score58 (total ps58) score58_eq 2881 192 w ws58_15 (by omega) (by omega)
      · by_cases hsplit : w < 3265
        · exact windowFn ps58 score58 (total ps58) score58_eq 3073 192 w ws58_16 (by omega) (by omega)
        · by_cases hsplit : w < 3457
          · exact windowFn ps58 score58 (total ps58) score58_eq 3265 192 w ws58_17 (by omega) (by omega)
          · exact windowFn ps58 score58 (total ps58) score58_eq 3457 96 w ws58_18 (by omega) (by omega)

private theorem group58 {M : Nat} (hlo : 345 ≤ M) (hhi : M ≤ 349) : Target M := by
  have hpieces : checkPieces 339 17 ps58 = true := by decide +kernel
  refine assemble (W := 3552) (by decide) (by decide +kernel) hpieces ?_ ?_ weights58 ?_
  · omega
  · omega
  · decide +kernel

private def ps59 : Pieces :=
  [(636219, 636886, 31545),
  (94860, 96856, 13877),
  (1071805, 1072056, 42090),
  (1007628, 1008034, 22919),
  (996189, 996729, 42644),
  (613180, 613781, 17753),
  (504702, 505248, 40888),
  (990539, 991001, 21388),
  (491943, 492372, 23243),
  (102127, 103801, 7800),
  (1212066, 1213280, 31899),
  (87592, 89912, 14244),
  (621876, 622807, 29710),
  (1222588, 1224256, 6191),
  (822094, 823319, 22488),
  (833715, 835288, 13134),
  (500382, 501026, 18679),
  (1208699, 1209763, 31104),
  (80325, 82967, 9916),
  (509104, 509408, 44276),
  (1215644, 1217009, 13079),
  (845757, 846856, 19103),
  (623618, 624617, 10185),
  (634385, 635107, 27877),
  (848208, 849215, 12564),
  (815130, 816093, 18842)]

private def score59 (w : Nat) : Nat :=
  Nat.add (share w 636219 636886 31545) (Nat.add (share w 94860 96856 13877) (Nat.add (share w 1071805 1072056 42090) (Nat.add (share w 1007628 1008034 22919) (Nat.add (share w 996189 996729 42644) (Nat.add (share w 613180 613781 17753) (Nat.add (share w 504702 505248 40888) (Nat.add (share w 990539 991001 21388) (Nat.add (share w 491943 492372 23243) (Nat.add (share w 102127 103801 7800) (Nat.add (share w 1212066 1213280 31899) (Nat.add (share w 87592 89912 14244) (Nat.add (share w 621876 622807 29710) (Nat.add (share w 1222588 1224256 6191) (Nat.add (share w 822094 823319 22488) (Nat.add (share w 833715 835288 13134) (Nat.add (share w 500382 501026 18679) (Nat.add (share w 1208699 1209763 31104) (Nat.add (share w 80325 82967 9916) (Nat.add (share w 509104 509408 44276) (Nat.add (share w 1215644 1217009 13079) (Nat.add (share w 845757 846856 19103) (Nat.add (share w 623618 624617 10185) (Nat.add (share w 634385 635107 27877) (Nat.add (share w 848208 849215 12564) (Nat.add (share w 815130 816093 18842) (0))))))))))))))))))))))))))
private theorem score59_eq (w : Nat) : score59 w = partialSum w ps59 := rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws59_0 : testFn score59 (19999 * 19 * total ps59) 1 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws59_1 : testFn score59 (19999 * 19 * total ps59) 193 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws59_2 : testFn score59 (19999 * 19 * total ps59) 385 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws59_3 : testFn score59 (19999 * 19 * total ps59) 577 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws59_4 : testFn score59 (19999 * 19 * total ps59) 769 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws59_5 : testFn score59 (19999 * 19 * total ps59) 961 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws59_6 : testFn score59 (19999 * 19 * total ps59) 1153 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws59_7 : testFn score59 (19999 * 19 * total ps59) 1345 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws59_8 : testFn score59 (19999 * 19 * total ps59) 1537 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws59_9 : testFn score59 (19999 * 19 * total ps59) 1729 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws59_10 : testFn score59 (19999 * 19 * total ps59) 1921 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws59_11 : testFn score59 (19999 * 19 * total ps59) 2113 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws59_12 : testFn score59 (19999 * 19 * total ps59) 2305 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws59_13 : testFn score59 (19999 * 19 * total ps59) 2497 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws59_14 : testFn score59 (19999 * 19 * total ps59) 2689 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws59_15 : testFn score59 (19999 * 19 * total ps59) 2881 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws59_16 : testFn score59 (19999 * 19 * total ps59) 3073 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws59_17 : testFn score59 (19999 * 19 * total ps59) 3265 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws59_18 : testFn score59 (19999 * 19 * total ps59) 3457 149 = true := by
  decide +kernel

private theorem weights59 (w : Nat) (hw₁ : 1 ≤ w) (hw₂ : w < 1 + 3605) :
    100000 * partialSum w ps59 ≤ 19999 * (19 * w * total ps59) := by
  by_cases hsplit : w < 1729
  · by_cases hsplit : w < 769
    · by_cases hsplit : w < 385
      · by_cases hsplit : w < 193
        · exact windowFn ps59 score59 (total ps59) score59_eq 1 192 w ws59_0 (by omega) (by omega)
        · exact windowFn ps59 score59 (total ps59) score59_eq 193 192 w ws59_1 (by omega) (by omega)
      · by_cases hsplit : w < 577
        · exact windowFn ps59 score59 (total ps59) score59_eq 385 192 w ws59_2 (by omega) (by omega)
        · exact windowFn ps59 score59 (total ps59) score59_eq 577 192 w ws59_3 (by omega) (by omega)
    · by_cases hsplit : w < 1153
      · by_cases hsplit : w < 961
        · exact windowFn ps59 score59 (total ps59) score59_eq 769 192 w ws59_4 (by omega) (by omega)
        · exact windowFn ps59 score59 (total ps59) score59_eq 961 192 w ws59_5 (by omega) (by omega)
      · by_cases hsplit : w < 1345
        · exact windowFn ps59 score59 (total ps59) score59_eq 1153 192 w ws59_6 (by omega) (by omega)
        · by_cases hsplit : w < 1537
          · exact windowFn ps59 score59 (total ps59) score59_eq 1345 192 w ws59_7 (by omega) (by omega)
          · exact windowFn ps59 score59 (total ps59) score59_eq 1537 192 w ws59_8 (by omega) (by omega)
  · by_cases hsplit : w < 2689
    · by_cases hsplit : w < 2113
      · by_cases hsplit : w < 1921
        · exact windowFn ps59 score59 (total ps59) score59_eq 1729 192 w ws59_9 (by omega) (by omega)
        · exact windowFn ps59 score59 (total ps59) score59_eq 1921 192 w ws59_10 (by omega) (by omega)
      · by_cases hsplit : w < 2305
        · exact windowFn ps59 score59 (total ps59) score59_eq 2113 192 w ws59_11 (by omega) (by omega)
        · by_cases hsplit : w < 2497
          · exact windowFn ps59 score59 (total ps59) score59_eq 2305 192 w ws59_12 (by omega) (by omega)
          · exact windowFn ps59 score59 (total ps59) score59_eq 2497 192 w ws59_13 (by omega) (by omega)
    · by_cases hsplit : w < 3073
      · by_cases hsplit : w < 2881
        · exact windowFn ps59 score59 (total ps59) score59_eq 2689 192 w ws59_14 (by omega) (by omega)
        · exact windowFn ps59 score59 (total ps59) score59_eq 2881 192 w ws59_15 (by omega) (by omega)
      · by_cases hsplit : w < 3265
        · exact windowFn ps59 score59 (total ps59) score59_eq 3073 192 w ws59_16 (by omega) (by omega)
        · by_cases hsplit : w < 3457
          · exact windowFn ps59 score59 (total ps59) score59_eq 3265 192 w ws59_17 (by omega) (by omega)
          · exact windowFn ps59 score59 (total ps59) score59_eq 3457 149 w ws59_18 (by omega) (by omega)

private theorem group59 {M : Nat} (hlo : 350 ≤ M) (hhi : M ≤ 354) : Target M := by
  have hpieces : checkPieces 344 17 ps59 = true := by decide +kernel
  refine assemble (W := 3605) (by decide) (by decide +kernel) hpieces ?_ ?_ weights59 ?_
  · omega
  · omega
  · decide +kernel

private def ps60 : Pieces :=
  [(1205840, 1206766, 4373),
  (819922, 821052, 19859),
  (817670, 818713, 15337),
  (815429, 816241, 17152),
  (355520, 355750, 49788),
  (498980, 499624, 25446),
  (833709, 835255, 2016),
  (1209153, 1210224, 23630),
  (997595, 998210, 20133),
  (415877, 416294, 12938),
  (613311, 613909, 20719),
  (492055, 492481, 15529),
  (634279, 634995, 33722),
  (829128, 830568, 14269),
  (1004649, 1005147, 7999),
  (107827, 109228, 11075),
  (504636, 505175, 44390),
  (1222889, 1224551, 6536),
  (93501, 95529, 17170),
  (86337, 88680, 13545),
  (994839, 995324, 12293),
  (810802, 811590, 8969),
  (1212690, 1213909, 26012),
  (847954, 848954, 16905),
  (100664, 102379, 10454),
  (625374, 626359, 37928),
  (990670, 991128, 29038),
  (1216021, 1217388, 20535),
  (510288, 510686, 43829),
  (615005, 615668, 14234)]

private def score60 (w : Nat) : Nat :=
  Nat.add (share w 1205840 1206766 4373) (Nat.add (share w 819922 821052 19859) (Nat.add (share w 817670 818713 15337) (Nat.add (share w 815429 816241 17152) (Nat.add (share w 355520 355750 49788) (Nat.add (share w 498980 499624 25446) (Nat.add (share w 833709 835255 2016) (Nat.add (share w 1209153 1210224 23630) (Nat.add (share w 997595 998210 20133) (Nat.add (share w 415877 416294 12938) (Nat.add (share w 613311 613909 20719) (Nat.add (share w 492055 492481 15529) (Nat.add (share w 634279 634995 33722) (Nat.add (share w 829128 830568 14269) (Nat.add (share w 1004649 1005147 7999) (Nat.add (share w 107827 109228 11075) (Nat.add (share w 504636 505175 44390) (Nat.add (share w 1222889 1224551 6536) (Nat.add (share w 93501 95529 17170) (Nat.add (share w 86337 88680 13545) (Nat.add (share w 994839 995324 12293) (Nat.add (share w 810802 811590 8969) (Nat.add (share w 1212690 1213909 26012) (Nat.add (share w 847954 848954 16905) (Nat.add (share w 100664 102379 10454) (Nat.add (share w 625374 626359 37928) (Nat.add (share w 990670 991128 29038) (Nat.add (share w 1216021 1217388 20535) (Nat.add (share w 510288 510686 43829) (Nat.add (share w 615005 615668 14234) (0))))))))))))))))))))))))))))))
private theorem score60_eq (w : Nat) : score60 w = partialSum w ps60 := rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws60_0 : testFn score60 (19999 * 19 * total ps60) 1 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws60_1 : testFn score60 (19999 * 19 * total ps60) 193 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws60_2 : testFn score60 (19999 * 19 * total ps60) 385 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws60_3 : testFn score60 (19999 * 19 * total ps60) 577 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws60_4 : testFn score60 (19999 * 19 * total ps60) 769 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws60_5 : testFn score60 (19999 * 19 * total ps60) 961 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws60_6 : testFn score60 (19999 * 19 * total ps60) 1153 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws60_7 : testFn score60 (19999 * 19 * total ps60) 1345 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws60_8 : testFn score60 (19999 * 19 * total ps60) 1537 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws60_9 : testFn score60 (19999 * 19 * total ps60) 1729 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws60_10 : testFn score60 (19999 * 19 * total ps60) 1921 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws60_11 : testFn score60 (19999 * 19 * total ps60) 2113 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws60_12 : testFn score60 (19999 * 19 * total ps60) 2305 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws60_13 : testFn score60 (19999 * 19 * total ps60) 2497 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws60_14 : testFn score60 (19999 * 19 * total ps60) 2689 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws60_15 : testFn score60 (19999 * 19 * total ps60) 2881 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws60_16 : testFn score60 (19999 * 19 * total ps60) 3073 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws60_17 : testFn score60 (19999 * 19 * total ps60) 3265 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws60_18 : testFn score60 (19999 * 19 * total ps60) 3457 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws60_19 : testFn score60 (19999 * 19 * total ps60) 3649 9 = true := by
  decide +kernel

private theorem weights60 (w : Nat) (hw₁ : 1 ≤ w) (hw₂ : w < 1 + 3657) :
    100000 * partialSum w ps60 ≤ 19999 * (19 * w * total ps60) := by
  by_cases hsplit : w < 1921
  · by_cases hsplit : w < 961
    · by_cases hsplit : w < 385
      · by_cases hsplit : w < 193
        · exact windowFn ps60 score60 (total ps60) score60_eq 1 192 w ws60_0 (by omega) (by omega)
        · exact windowFn ps60 score60 (total ps60) score60_eq 193 192 w ws60_1 (by omega) (by omega)
      · by_cases hsplit : w < 577
        · exact windowFn ps60 score60 (total ps60) score60_eq 385 192 w ws60_2 (by omega) (by omega)
        · by_cases hsplit : w < 769
          · exact windowFn ps60 score60 (total ps60) score60_eq 577 192 w ws60_3 (by omega) (by omega)
          · exact windowFn ps60 score60 (total ps60) score60_eq 769 192 w ws60_4 (by omega) (by omega)
    · by_cases hsplit : w < 1345
      · by_cases hsplit : w < 1153
        · exact windowFn ps60 score60 (total ps60) score60_eq 961 192 w ws60_5 (by omega) (by omega)
        · exact windowFn ps60 score60 (total ps60) score60_eq 1153 192 w ws60_6 (by omega) (by omega)
      · by_cases hsplit : w < 1537
        · exact windowFn ps60 score60 (total ps60) score60_eq 1345 192 w ws60_7 (by omega) (by omega)
        · by_cases hsplit : w < 1729
          · exact windowFn ps60 score60 (total ps60) score60_eq 1537 192 w ws60_8 (by omega) (by omega)
          · exact windowFn ps60 score60 (total ps60) score60_eq 1729 192 w ws60_9 (by omega) (by omega)
  · by_cases hsplit : w < 2881
    · by_cases hsplit : w < 2305
      · by_cases hsplit : w < 2113
        · exact windowFn ps60 score60 (total ps60) score60_eq 1921 192 w ws60_10 (by omega) (by omega)
        · exact windowFn ps60 score60 (total ps60) score60_eq 2113 192 w ws60_11 (by omega) (by omega)
      · by_cases hsplit : w < 2497
        · exact windowFn ps60 score60 (total ps60) score60_eq 2305 192 w ws60_12 (by omega) (by omega)
        · by_cases hsplit : w < 2689
          · exact windowFn ps60 score60 (total ps60) score60_eq 2497 192 w ws60_13 (by omega) (by omega)
          · exact windowFn ps60 score60 (total ps60) score60_eq 2689 192 w ws60_14 (by omega) (by omega)
    · by_cases hsplit : w < 3265
      · by_cases hsplit : w < 3073
        · exact windowFn ps60 score60 (total ps60) score60_eq 2881 192 w ws60_15 (by omega) (by omega)
        · exact windowFn ps60 score60 (total ps60) score60_eq 3073 192 w ws60_16 (by omega) (by omega)
      · by_cases hsplit : w < 3457
        · exact windowFn ps60 score60 (total ps60) score60_eq 3265 192 w ws60_17 (by omega) (by omega)
        · by_cases hsplit : w < 3649
          · exact windowFn ps60 score60 (total ps60) score60_eq 3457 192 w ws60_18 (by omega) (by omega)
          · exact windowFn ps60 score60 (total ps60) score60_eq 3649 9 w ws60_19 (by omega) (by omega)

private theorem group60 {M : Nat} (hlo : 355 ≤ M) (hhi : M ≤ 359) : Target M := by
  have hpieces : checkPieces 349 17 ps60 = true := by decide +kernel
  refine assemble (W := 3657) (by decide) (by decide +kernel) hpieces ?_ ?_ weights60 ?_
  · omega
  · omega
  · decide +kernel

private def ps61 : Pieces :=
  [(833706, 835240, 9759),
  (1216572, 1217939, 11803),
  (1007413, 1007815, 15001),
  (496282, 496830, 26286),
  (113367, 114509, 11015),
  (1213094, 1214317, 19346),
  (70994, 73968, 6291),
  (625370, 626344, 17194),
  (627132, 628022, 35317),
  (714655, 714900, 40706),
  (1209816, 1210896, 15004),
  (994909, 995391, 53622),
  (820140, 821259, 19335),
  (1000371, 1001003, 18309),
  (85118, 87482, 16834),
  (613438, 614035, 30702),
  (1203059, 1203854, 41876),
  (1206319, 1207255, 11441),
  (845442, 846526, 18756),
  (632393, 633156, 30998),
  (990797, 991252, 53471),
  (826915, 828282, 9656),
  (78056, 80725, 10834),
  (511574, 511935, 49359),
  (815575, 816530, 31269)]

private def score61 (w : Nat) : Nat :=
  Nat.add (share w 833706 835240 9759) (Nat.add (share w 1216572 1217939 11803) (Nat.add (share w 1007413 1007815 15001) (Nat.add (share w 496282 496830 26286) (Nat.add (share w 113367 114509 11015) (Nat.add (share w 1213094 1214317 19346) (Nat.add (share w 70994 73968 6291) (Nat.add (share w 625370 626344 17194) (Nat.add (share w 627132 628022 35317) (Nat.add (share w 714655 714900 40706) (Nat.add (share w 1209816 1210896 15004) (Nat.add (share w 994909 995391 53622) (Nat.add (share w 820140 821259 19335) (Nat.add (share w 1000371 1001003 18309) (Nat.add (share w 85118 87482 16834) (Nat.add (share w 613438 614035 30702) (Nat.add (share w 1203059 1203854 41876) (Nat.add (share w 1206319 1207255 11441) (Nat.add (share w 845442 846526 18756) (Nat.add (share w 632393 633156 30998) (Nat.add (share w 990797 991252 53471) (Nat.add (share w 826915 828282 9656) (Nat.add (share w 78056 80725 10834) (Nat.add (share w 511574 511935 49359) (Nat.add (share w 815575 816530 31269) (0)))))))))))))))))))))))))
private theorem score61_eq (w : Nat) : score61 w = partialSum w ps61 := rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws61_0 : testFn score61 (19999 * 19 * total ps61) 1 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws61_1 : testFn score61 (19999 * 19 * total ps61) 193 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws61_2 : testFn score61 (19999 * 19 * total ps61) 385 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws61_3 : testFn score61 (19999 * 19 * total ps61) 577 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws61_4 : testFn score61 (19999 * 19 * total ps61) 769 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws61_5 : testFn score61 (19999 * 19 * total ps61) 961 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws61_6 : testFn score61 (19999 * 19 * total ps61) 1153 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws61_7 : testFn score61 (19999 * 19 * total ps61) 1345 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws61_8 : testFn score61 (19999 * 19 * total ps61) 1537 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws61_9 : testFn score61 (19999 * 19 * total ps61) 1729 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws61_10 : testFn score61 (19999 * 19 * total ps61) 1921 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws61_11 : testFn score61 (19999 * 19 * total ps61) 2113 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws61_12 : testFn score61 (19999 * 19 * total ps61) 2305 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws61_13 : testFn score61 (19999 * 19 * total ps61) 2497 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws61_14 : testFn score61 (19999 * 19 * total ps61) 2689 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws61_15 : testFn score61 (19999 * 19 * total ps61) 2881 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws61_16 : testFn score61 (19999 * 19 * total ps61) 3073 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws61_17 : testFn score61 (19999 * 19 * total ps61) 3265 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws61_18 : testFn score61 (19999 * 19 * total ps61) 3457 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws61_19 : testFn score61 (19999 * 19 * total ps61) 3649 61 = true := by
  decide +kernel

private theorem weights61 (w : Nat) (hw₁ : 1 ≤ w) (hw₂ : w < 1 + 3709) :
    100000 * partialSum w ps61 ≤ 19999 * (19 * w * total ps61) := by
  by_cases hsplit : w < 1921
  · by_cases hsplit : w < 961
    · by_cases hsplit : w < 385
      · by_cases hsplit : w < 193
        · exact windowFn ps61 score61 (total ps61) score61_eq 1 192 w ws61_0 (by omega) (by omega)
        · exact windowFn ps61 score61 (total ps61) score61_eq 193 192 w ws61_1 (by omega) (by omega)
      · by_cases hsplit : w < 577
        · exact windowFn ps61 score61 (total ps61) score61_eq 385 192 w ws61_2 (by omega) (by omega)
        · by_cases hsplit : w < 769
          · exact windowFn ps61 score61 (total ps61) score61_eq 577 192 w ws61_3 (by omega) (by omega)
          · exact windowFn ps61 score61 (total ps61) score61_eq 769 192 w ws61_4 (by omega) (by omega)
    · by_cases hsplit : w < 1345
      · by_cases hsplit : w < 1153
        · exact windowFn ps61 score61 (total ps61) score61_eq 961 192 w ws61_5 (by omega) (by omega)
        · exact windowFn ps61 score61 (total ps61) score61_eq 1153 192 w ws61_6 (by omega) (by omega)
      · by_cases hsplit : w < 1537
        · exact windowFn ps61 score61 (total ps61) score61_eq 1345 192 w ws61_7 (by omega) (by omega)
        · by_cases hsplit : w < 1729
          · exact windowFn ps61 score61 (total ps61) score61_eq 1537 192 w ws61_8 (by omega) (by omega)
          · exact windowFn ps61 score61 (total ps61) score61_eq 1729 192 w ws61_9 (by omega) (by omega)
  · by_cases hsplit : w < 2881
    · by_cases hsplit : w < 2305
      · by_cases hsplit : w < 2113
        · exact windowFn ps61 score61 (total ps61) score61_eq 1921 192 w ws61_10 (by omega) (by omega)
        · exact windowFn ps61 score61 (total ps61) score61_eq 2113 192 w ws61_11 (by omega) (by omega)
      · by_cases hsplit : w < 2497
        · exact windowFn ps61 score61 (total ps61) score61_eq 2305 192 w ws61_12 (by omega) (by omega)
        · by_cases hsplit : w < 2689
          · exact windowFn ps61 score61 (total ps61) score61_eq 2497 192 w ws61_13 (by omega) (by omega)
          · exact windowFn ps61 score61 (total ps61) score61_eq 2689 192 w ws61_14 (by omega) (by omega)
    · by_cases hsplit : w < 3265
      · by_cases hsplit : w < 3073
        · exact windowFn ps61 score61 (total ps61) score61_eq 2881 192 w ws61_15 (by omega) (by omega)
        · exact windowFn ps61 score61 (total ps61) score61_eq 3073 192 w ws61_16 (by omega) (by omega)
      · by_cases hsplit : w < 3457
        · exact windowFn ps61 score61 (total ps61) score61_eq 3265 192 w ws61_17 (by omega) (by omega)
        · by_cases hsplit : w < 3649
          · exact windowFn ps61 score61 (total ps61) score61_eq 3457 192 w ws61_18 (by omega) (by omega)
          · exact windowFn ps61 score61 (total ps61) score61_eq 3649 61 w ws61_19 (by omega) (by omega)

private theorem group61 {M : Nat} (hlo : 360 ≤ M) (hhi : M ≤ 361) : Target M := by
  have hpieces : checkPieces 354 14 ps61 = true := by decide +kernel
  refine assemble (W := 3709) (by decide) (by decide +kernel) hpieces ?_ ?_ weights61 ?_
  · omega
  · omega
  · decide +kernel

end RunnerCertificate

theorem OMA.solution : OMA.R_LonelyRunnerConjecture_lonely_runner_conjecture_R2_H3_R1_H1_R1_H4_R1_H3_R1_H2_R1.H1 := by
  intro M hlo hhi _h400
  by_cases hsplit : M < 210
  · by_cases hsplit : M < 130
    · by_cases hsplit : M < 90
      · by_cases hsplit : M < 72
        · by_cases hsplit : M < 64
          · exact RunnerCertificate.group0 (by omega) (by omega)
          · by_cases hsplit : M < 69
            · exact RunnerCertificate.group1 (by omega) (by omega)
            · exact RunnerCertificate.group2 (by omega) (by omega)
        · by_cases hsplit : M < 82
          · by_cases hsplit : M < 77
            · exact RunnerCertificate.group3 (by omega) (by omega)
            · exact RunnerCertificate.group4 (by omega) (by omega)
          · by_cases hsplit : M < 87
            · exact RunnerCertificate.group5 (by omega) (by omega)
            · exact RunnerCertificate.group6 (by omega) (by omega)
      · by_cases hsplit : M < 110
        · by_cases hsplit : M < 100
          · by_cases hsplit : M < 95
            · exact RunnerCertificate.group7 (by omega) (by omega)
            · exact RunnerCertificate.group8 (by omega) (by omega)
          · by_cases hsplit : M < 105
            · exact RunnerCertificate.group9 (by omega) (by omega)
            · exact RunnerCertificate.group10 (by omega) (by omega)
        · by_cases hsplit : M < 120
          · by_cases hsplit : M < 115
            · exact RunnerCertificate.group11 (by omega) (by omega)
            · exact RunnerCertificate.group12 (by omega) (by omega)
          · by_cases hsplit : M < 125
            · exact RunnerCertificate.group13 (by omega) (by omega)
            · exact RunnerCertificate.group14 (by omega) (by omega)
    · by_cases hsplit : M < 170
      · by_cases hsplit : M < 150
        · by_cases hsplit : M < 140
          · by_cases hsplit : M < 135
            · exact RunnerCertificate.group15 (by omega) (by omega)
            · exact RunnerCertificate.group16 (by omega) (by omega)
          · by_cases hsplit : M < 145
            · exact RunnerCertificate.group17 (by omega) (by omega)
            · exact RunnerCertificate.group18 (by omega) (by omega)
        · by_cases hsplit : M < 160
          · by_cases hsplit : M < 155
            · exact RunnerCertificate.group19 (by omega) (by omega)
            · exact RunnerCertificate.group20 (by omega) (by omega)
          · by_cases hsplit : M < 165
            · exact RunnerCertificate.group21 (by omega) (by omega)
            · exact RunnerCertificate.group22 (by omega) (by omega)
      · by_cases hsplit : M < 190
        · by_cases hsplit : M < 180
          · by_cases hsplit : M < 175
            · exact RunnerCertificate.group23 (by omega) (by omega)
            · exact RunnerCertificate.group24 (by omega) (by omega)
          · by_cases hsplit : M < 185
            · exact RunnerCertificate.group25 (by omega) (by omega)
            · exact RunnerCertificate.group26 (by omega) (by omega)
        · by_cases hsplit : M < 200
          · by_cases hsplit : M < 195
            · exact RunnerCertificate.group27 (by omega) (by omega)
            · exact RunnerCertificate.group28 (by omega) (by omega)
          · by_cases hsplit : M < 205
            · exact RunnerCertificate.group29 (by omega) (by omega)
            · exact RunnerCertificate.group30 (by omega) (by omega)
  · by_cases hsplit : M < 285
    · by_cases hsplit : M < 245
      · by_cases hsplit : M < 225
        · by_cases hsplit : M < 215
          · exact RunnerCertificate.group31 (by omega) (by omega)
          · by_cases hsplit : M < 220
            · exact RunnerCertificate.group32 (by omega) (by omega)
            · exact RunnerCertificate.group33 (by omega) (by omega)
        · by_cases hsplit : M < 235
          · by_cases hsplit : M < 230
            · exact RunnerCertificate.group34 (by omega) (by omega)
            · exact RunnerCertificate.group35 (by omega) (by omega)
          · by_cases hsplit : M < 240
            · exact RunnerCertificate.group36 (by omega) (by omega)
            · exact RunnerCertificate.group37 (by omega) (by omega)
      · by_cases hsplit : M < 265
        · by_cases hsplit : M < 255
          · by_cases hsplit : M < 250
            · exact RunnerCertificate.group38 (by omega) (by omega)
            · exact RunnerCertificate.group39 (by omega) (by omega)
          · by_cases hsplit : M < 260
            · exact RunnerCertificate.group40 (by omega) (by omega)
            · exact RunnerCertificate.group41 (by omega) (by omega)
        · by_cases hsplit : M < 275
          · by_cases hsplit : M < 270
            · exact RunnerCertificate.group42 (by omega) (by omega)
            · exact RunnerCertificate.group43 (by omega) (by omega)
          · by_cases hsplit : M < 280
            · exact RunnerCertificate.group44 (by omega) (by omega)
            · exact RunnerCertificate.group45 (by omega) (by omega)
    · by_cases hsplit : M < 325
      · by_cases hsplit : M < 305
        · by_cases hsplit : M < 295
          · by_cases hsplit : M < 290
            · exact RunnerCertificate.group46 (by omega) (by omega)
            · exact RunnerCertificate.group47 (by omega) (by omega)
          · by_cases hsplit : M < 300
            · exact RunnerCertificate.group48 (by omega) (by omega)
            · exact RunnerCertificate.group49 (by omega) (by omega)
        · by_cases hsplit : M < 315
          · by_cases hsplit : M < 310
            · exact RunnerCertificate.group50 (by omega) (by omega)
            · exact RunnerCertificate.group51 (by omega) (by omega)
          · by_cases hsplit : M < 320
            · exact RunnerCertificate.group52 (by omega) (by omega)
            · exact RunnerCertificate.group53 (by omega) (by omega)
      · by_cases hsplit : M < 345
        · by_cases hsplit : M < 335
          · by_cases hsplit : M < 330
            · exact RunnerCertificate.group54 (by omega) (by omega)
            · exact RunnerCertificate.group55 (by omega) (by omega)
          · by_cases hsplit : M < 340
            · exact RunnerCertificate.group56 (by omega) (by omega)
            · exact RunnerCertificate.group57 (by omega) (by omega)
        · by_cases hsplit : M < 355
          · by_cases hsplit : M < 350
            · exact RunnerCertificate.group58 (by omega) (by omega)
            · exact RunnerCertificate.group59 (by omega) (by omega)
          · by_cases hsplit : M < 360
            · exact RunnerCertificate.group60 (by omega) (by omega)
            · exact RunnerCertificate.group61 (by omega) (by omega)



