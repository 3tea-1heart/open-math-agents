import OMAReductions.R_LonelyRunnerConjecture_lonely_runner_conjecture_R2_H3_R1_H1_R1_H4_R1_H3_R1_H3_R1

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/397042 (@huurou, 累積長の計算と区間和の展開).
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/396630 (@huurou, 累積長による上界と数値証明書の検証).
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/379832 (@para1lel, 区間の安全性判定).
-- Credit: @Pampasgras (weighted union-bound reduction); @walterreade (split at M = 575); @huurou (credited by the distributed stub).
-- Mが401から575までの場合を35組に分け、各組で同じ重み付き区間を使う。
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
  [(88941, 90920, 8022),
  (509125, 509504, 25244),
  (846292, 847240, 15341),
  (850458, 851261, 19045),
  (636352, 636932, 22590),
  (613068, 613590, 30052),
  (842106, 843199, 18624),
  (839979, 841142, 15825),
  (1007889, 1008235, 44714),
  (507849, 508255, 23646),
  (133245, 133499, 40870),
  (811297, 812011, 21530),
  (1213736, 1214856, 29653),
  (992970, 993337, 21625),
  (1222948, 1224415, 6797),
  (101599, 103086, 15376),
  (502844, 503362, 20212),
  (819393, 820374, 11734),
  (82612, 84838, 11536),
  (1004121, 1004579, 46670),
  (616175, 616797, 15799),
  (1207638, 1208527, 35377),
  (626916, 627727, 20776),
  (69954, 72672, 13091),
  (989267, 989645, 23379),
  (817395, 818308, 4950),
  (497867, 498405, 31121),
  (620759, 621528, 18452),
  (625333, 626200, 23499),
  (1204700, 1205475, 32732)]

private def score0 (w : Nat) : Nat :=
  Nat.add (share w 88941 90920 8022) (Nat.add (share w 509125 509504 25244) (Nat.add (share w 846292 847240 15341) (Nat.add (share w 850458 851261 19045) (Nat.add (share w 636352 636932 22590) (Nat.add (share w 613068 613590 30052) (Nat.add (share w 842106 843199 18624) (Nat.add (share w 839979 841142 15825) (Nat.add (share w 1007889 1008235 44714) (Nat.add (share w 507849 508255 23646) (Nat.add (share w 133245 133499 40870) (Nat.add (share w 811297 812011 21530) (Nat.add (share w 1213736 1214856 29653) (Nat.add (share w 992970 993337 21625) (Nat.add (share w 1222948 1224415 6797) (Nat.add (share w 101599 103086 15376) (Nat.add (share w 502844 503362 20212) (Nat.add (share w 819393 820374 11734) (Nat.add (share w 82612 84838 11536) (Nat.add (share w 1004121 1004579 46670) (Nat.add (share w 616175 616797 15799) (Nat.add (share w 1207638 1208527 35377) (Nat.add (share w 626916 627727 20776) (Nat.add (share w 69954 72672 13091) (Nat.add (share w 989267 989645 23379) (Nat.add (share w 817395 818308 4950) (Nat.add (share w 497867 498405 31121) (Nat.add (share w 620759 621528 18452) (Nat.add (share w 625333 626200 23499) (Nat.add (share w 1204700 1205475 32732) (0))))))))))))))))))))))))))))))
private theorem score0_eq (w : Nat) : score0 w = partialSum w ps0 := rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws0_0 : testFn score0 (19999 * 19 * total ps0) 1 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws0_1 : testFn score0 (19999 * 19 * total ps0) 385 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws0_2 : testFn score0 (19999 * 19 * total ps0) 769 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws0_3 : testFn score0 (19999 * 19 * total ps0) 1153 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws0_4 : testFn score0 (19999 * 19 * total ps0) 1537 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws0_5 : testFn score0 (19999 * 19 * total ps0) 1921 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws0_6 : testFn score0 (19999 * 19 * total ps0) 2305 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws0_7 : testFn score0 (19999 * 19 * total ps0) 2689 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws0_8 : testFn score0 (19999 * 19 * total ps0) 3073 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws0_9 : testFn score0 (19999 * 19 * total ps0) 3457 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws0_10 : testFn score0 (19999 * 19 * total ps0) 3841 260 = true := by
  decide +kernel

private theorem weights0 (w : Nat) (hw₁ : 1 ≤ w) (hw₂ : w < 1 + 4100) :
    100000 * partialSum w ps0 ≤ 19999 * (19 * w * total ps0) := by
  by_cases hsplit : w < 1921
  · by_cases hsplit : w < 769
    · by_cases hsplit : w < 385
      · exact windowFn ps0 score0 (total ps0) score0_eq 1 384 w ws0_0 (by omega) (by omega)
      · exact windowFn ps0 score0 (total ps0) score0_eq 385 384 w ws0_1 (by omega) (by omega)
    · by_cases hsplit : w < 1153
      · exact windowFn ps0 score0 (total ps0) score0_eq 769 384 w ws0_2 (by omega) (by omega)
      · by_cases hsplit : w < 1537
        · exact windowFn ps0 score0 (total ps0) score0_eq 1153 384 w ws0_3 (by omega) (by omega)
        · exact windowFn ps0 score0 (total ps0) score0_eq 1537 384 w ws0_4 (by omega) (by omega)
  · by_cases hsplit : w < 3073
    · by_cases hsplit : w < 2305
      · exact windowFn ps0 score0 (total ps0) score0_eq 1921 384 w ws0_5 (by omega) (by omega)
      · by_cases hsplit : w < 2689
        · exact windowFn ps0 score0 (total ps0) score0_eq 2305 384 w ws0_6 (by omega) (by omega)
        · exact windowFn ps0 score0 (total ps0) score0_eq 2689 384 w ws0_7 (by omega) (by omega)
    · by_cases hsplit : w < 3457
      · exact windowFn ps0 score0 (total ps0) score0_eq 3073 384 w ws0_8 (by omega) (by omega)
      · by_cases hsplit : w < 3841
        · exact windowFn ps0 score0 (total ps0) score0_eq 3457 384 w ws0_9 (by omega) (by omega)
        · exact windowFn ps0 score0 (total ps0) score0_eq 3841 260 w ws0_10 (by omega) (by omega)

private theorem group0 {M : Nat} (hlo : 401 ≤ M) (hhi : M ≤ 405) : Target M := by
  have hpieces : checkPieces 395 17 ps0 = true := by decide +kernel
  refine assemble (W := 4100) (by decide) (by decide +kernel) hpieces ?_ ?_ weights0 ?_
  · omega
  · omega
  · decide +kernel

private def ps1 : Pieces :=
  [(491825, 492190, 66358),
  (850329, 851131, 2955),
  (637829, 638237, 27513),
  (620799, 621563, 7557),
  (821574, 822614, 33359),
  (989398, 989773, 13028),
  (622299, 623113, 33077),
  (131579, 131895, 48598),
  (1205137, 1205921, 34308),
  (507752, 508155, 23781),
  (75329, 77808, 16830),
  (852318, 853049, 5343),
  (1004069, 1004524, 16599),
  (94079, 95837, 7587),
  (495487, 495951, 25708),
  (513940, 514209, 49201),
  (848209, 849080, 17420),
  (837829, 839054, 14792),
  (69079, 71799, 16523),
  (999108, 999671, 15026),
  (1208249, 1209148, 41392),
  (1001572, 1002097, 38351),
  (634656, 635274, 14181),
  (817624, 818421, 32293),
  (1214259, 1215382, 7007),
  (1226278, 1227851, 9591),
  (617753, 618421, 24450),
  (616260, 616878, 25715),
  (1211161, 1212171, 12598)]

private def score1 (w : Nat) : Nat :=
  Nat.add (share w 491825 492190 66358) (Nat.add (share w 850329 851131 2955) (Nat.add (share w 637829 638237 27513) (Nat.add (share w 620799 621563 7557) (Nat.add (share w 821574 822614 33359) (Nat.add (share w 989398 989773 13028) (Nat.add (share w 622299 623113 33077) (Nat.add (share w 131579 131895 48598) (Nat.add (share w 1205137 1205921 34308) (Nat.add (share w 507752 508155 23781) (Nat.add (share w 75329 77808 16830) (Nat.add (share w 852318 853049 5343) (Nat.add (share w 1004069 1004524 16599) (Nat.add (share w 94079 95837 7587) (Nat.add (share w 495487 495951 25708) (Nat.add (share w 513940 514209 49201) (Nat.add (share w 848209 849080 17420) (Nat.add (share w 837829 839054 14792) (Nat.add (share w 69079 71799 16523) (Nat.add (share w 999108 999671 15026) (Nat.add (share w 1208249 1209148 41392) (Nat.add (share w 1001572 1002097 38351) (Nat.add (share w 634656 635274 14181) (Nat.add (share w 817624 818421 32293) (Nat.add (share w 1214259 1215382 7007) (Nat.add (share w 1226278 1227851 9591) (Nat.add (share w 617753 618421 24450) (Nat.add (share w 616260 616878 25715) (Nat.add (share w 1211161 1212171 12598) (0)))))))))))))))))))))))))))))
private theorem score1_eq (w : Nat) : score1 w = partialSum w ps1 := rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws1_0 : testFn score1 (19999 * 19 * total ps1) 1 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws1_1 : testFn score1 (19999 * 19 * total ps1) 385 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws1_2 : testFn score1 (19999 * 19 * total ps1) 769 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws1_3 : testFn score1 (19999 * 19 * total ps1) 1153 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws1_4 : testFn score1 (19999 * 19 * total ps1) 1537 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws1_5 : testFn score1 (19999 * 19 * total ps1) 1921 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws1_6 : testFn score1 (19999 * 19 * total ps1) 2305 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws1_7 : testFn score1 (19999 * 19 * total ps1) 2689 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws1_8 : testFn score1 (19999 * 19 * total ps1) 3073 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws1_9 : testFn score1 (19999 * 19 * total ps1) 3457 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws1_10 : testFn score1 (19999 * 19 * total ps1) 3841 342 = true := by
  decide +kernel

private theorem weights1 (w : Nat) (hw₁ : 1 ≤ w) (hw₂ : w < 1 + 4182) :
    100000 * partialSum w ps1 ≤ 19999 * (19 * w * total ps1) := by
  by_cases hsplit : w < 1921
  · by_cases hsplit : w < 769
    · by_cases hsplit : w < 385
      · exact windowFn ps1 score1 (total ps1) score1_eq 1 384 w ws1_0 (by omega) (by omega)
      · exact windowFn ps1 score1 (total ps1) score1_eq 385 384 w ws1_1 (by omega) (by omega)
    · by_cases hsplit : w < 1153
      · exact windowFn ps1 score1 (total ps1) score1_eq 769 384 w ws1_2 (by omega) (by omega)
      · by_cases hsplit : w < 1537
        · exact windowFn ps1 score1 (total ps1) score1_eq 1153 384 w ws1_3 (by omega) (by omega)
        · exact windowFn ps1 score1 (total ps1) score1_eq 1537 384 w ws1_4 (by omega) (by omega)
  · by_cases hsplit : w < 3073
    · by_cases hsplit : w < 2305
      · exact windowFn ps1 score1 (total ps1) score1_eq 1921 384 w ws1_5 (by omega) (by omega)
      · by_cases hsplit : w < 2689
        · exact windowFn ps1 score1 (total ps1) score1_eq 2305 384 w ws1_6 (by omega) (by omega)
        · exact windowFn ps1 score1 (total ps1) score1_eq 2689 384 w ws1_7 (by omega) (by omega)
    · by_cases hsplit : w < 3457
      · exact windowFn ps1 score1 (total ps1) score1_eq 3073 384 w ws1_8 (by omega) (by omega)
      · by_cases hsplit : w < 3841
        · exact windowFn ps1 score1 (total ps1) score1_eq 3457 384 w ws1_9 (by omega) (by omega)
        · exact windowFn ps1 score1 (total ps1) score1_eq 3841 342 w ws1_10 (by omega) (by omega)

private theorem group1 {M : Nat} (hlo : 406 ≤ M) (hhi : M ≤ 410) : Target M := by
  have hpieces : checkPieces 400 17 ps1 = true := by decide +kernel
  refine assemble (W := 4182) (by decide) (by decide +kernel) hpieces ?_ ?_ weights1 ?_
  · omega
  · omega
  · decide +kernel

private def ps2 : Pieces :=
  [(111436, 112514, 15030),
  (1211714, 1212730, 27729),
  (414980, 415326, 60028),
  (817737, 818641, 22959),
  (846004, 846941, 10922),
  (639144, 639637, 15809),
  (1208647, 1209551, 21906),
  (1220552, 1221897, 15076),
  (507657, 508058, 27797),
  (821742, 822772, 14039),
  (819790, 820662, 12872),
  (995520, 996010, 29170),
  (80572, 82822, 12661),
  (493187, 493502, 23962),
  (92918, 94699, 10050),
  (631450, 632144, 29565),
  (495541, 496001, 11417),
  (617890, 618550, 13766),
  (494361, 494788, 38826),
  (1214599, 1215724, 23617),
  (815790, 816630, 24905),
  (1205776, 1206572, 6505),
  (614873, 615439, 28052),
  (1005225, 1005639, 31901),
  (619361, 620069, 13101),
  (841847, 842917, 1529),
  (856236, 856829, 35025),
  (86745, 88761, 18557),
  (623828, 624677, 20226),
  (501545, 502077, 31382),
  (491923, 492286, 41005)]

private def score2 (w : Nat) : Nat :=
  Nat.add (share w 111436 112514 15030) (Nat.add (share w 1211714 1212730 27729) (Nat.add (share w 414980 415326 60028) (Nat.add (share w 817737 818641 22959) (Nat.add (share w 846004 846941 10922) (Nat.add (share w 639144 639637 15809) (Nat.add (share w 1208647 1209551 21906) (Nat.add (share w 1220552 1221897 15076) (Nat.add (share w 507657 508058 27797) (Nat.add (share w 821742 822772 14039) (Nat.add (share w 819790 820662 12872) (Nat.add (share w 995520 996010 29170) (Nat.add (share w 80572 82822 12661) (Nat.add (share w 493187 493502 23962) (Nat.add (share w 92918 94699 10050) (Nat.add (share w 631450 632144 29565) (Nat.add (share w 495541 496001 11417) (Nat.add (share w 617890 618550 13766) (Nat.add (share w 494361 494788 38826) (Nat.add (share w 1214599 1215724 23617) (Nat.add (share w 815790 816630 24905) (Nat.add (share w 1205776 1206572 6505) (Nat.add (share w 614873 615439 28052) (Nat.add (share w 1005225 1005639 31901) (Nat.add (share w 619361 620069 13101) (Nat.add (share w 841847 842917 1529) (Nat.add (share w 856236 856829 35025) (Nat.add (share w 86745 88761 18557) (Nat.add (share w 623828 624677 20226) (Nat.add (share w 501545 502077 31382) (Nat.add (share w 491923 492286 41005) (0)))))))))))))))))))))))))))))))
private theorem score2_eq (w : Nat) : score2 w = partialSum w ps2 := rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws2_0 : testFn score2 (19999 * 19 * total ps2) 1 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws2_1 : testFn score2 (19999 * 19 * total ps2) 385 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws2_2 : testFn score2 (19999 * 19 * total ps2) 769 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws2_3 : testFn score2 (19999 * 19 * total ps2) 1153 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws2_4 : testFn score2 (19999 * 19 * total ps2) 1537 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws2_5 : testFn score2 (19999 * 19 * total ps2) 1921 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws2_6 : testFn score2 (19999 * 19 * total ps2) 2305 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws2_7 : testFn score2 (19999 * 19 * total ps2) 2689 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws2_8 : testFn score2 (19999 * 19 * total ps2) 3073 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws2_9 : testFn score2 (19999 * 19 * total ps2) 3457 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws2_10 : testFn score2 (19999 * 19 * total ps2) 3841 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws2_11 : testFn score2 (19999 * 19 * total ps2) 4225 8 = true := by
  decide +kernel

private theorem weights2 (w : Nat) (hw₁ : 1 ≤ w) (hw₂ : w < 1 + 4232) :
    100000 * partialSum w ps2 ≤ 19999 * (19 * w * total ps2) := by
  by_cases hsplit : w < 2305
  · by_cases hsplit : w < 1153
    · by_cases hsplit : w < 385
      · exact windowFn ps2 score2 (total ps2) score2_eq 1 384 w ws2_0 (by omega) (by omega)
      · by_cases hsplit : w < 769
        · exact windowFn ps2 score2 (total ps2) score2_eq 385 384 w ws2_1 (by omega) (by omega)
        · exact windowFn ps2 score2 (total ps2) score2_eq 769 384 w ws2_2 (by omega) (by omega)
    · by_cases hsplit : w < 1537
      · exact windowFn ps2 score2 (total ps2) score2_eq 1153 384 w ws2_3 (by omega) (by omega)
      · by_cases hsplit : w < 1921
        · exact windowFn ps2 score2 (total ps2) score2_eq 1537 384 w ws2_4 (by omega) (by omega)
        · exact windowFn ps2 score2 (total ps2) score2_eq 1921 384 w ws2_5 (by omega) (by omega)
  · by_cases hsplit : w < 3457
    · by_cases hsplit : w < 2689
      · exact windowFn ps2 score2 (total ps2) score2_eq 2305 384 w ws2_6 (by omega) (by omega)
      · by_cases hsplit : w < 3073
        · exact windowFn ps2 score2 (total ps2) score2_eq 2689 384 w ws2_7 (by omega) (by omega)
        · exact windowFn ps2 score2 (total ps2) score2_eq 3073 384 w ws2_8 (by omega) (by omega)
    · by_cases hsplit : w < 3841
      · exact windowFn ps2 score2 (total ps2) score2_eq 3457 384 w ws2_9 (by omega) (by omega)
      · by_cases hsplit : w < 4225
        · exact windowFn ps2 score2 (total ps2) score2_eq 3841 384 w ws2_10 (by omega) (by omega)
        · exact windowFn ps2 score2 (total ps2) score2_eq 4225 8 w ws2_11 (by omega) (by omega)

private theorem group2 {M : Nat} (hlo : 411 ≤ M) (hhi : M ≤ 415) : Target M := by
  have hpieces : checkPieces 405 17 ps2 = true := by decide +kernel
  refine assemble (W := 4232) (by decide) (by decide +kernel) hpieces ?_ ?_ weights2 ?_
  · omega
  · omega
  · decide +kernel

private def ps3 : Pieces :=
  [(507565, 507963, 26402),
  (1005162, 1005572, 15974),
  (813990, 814765, 21235),
  (837699, 838893, 3771),
  (816037, 816752, 10494),
  (614969, 615532, 46657),
  (995573, 996058, 28929),
  (1209230, 1210142, 28580),
  (1215098, 1216224, 30620),
  (1223840, 1225288, 7478),
  (845819, 846749, 29597),
  (85687, 87719, 12290),
  (91785, 93587, 17128),
  (1206192, 1206996, 12548),
  (73492, 75982, 9821),
  (994428, 994826, 21115),
  (1212075, 1213093, 18213),
  (827774, 828947, 21893),
  (103980, 105324, 14663),
  (637456, 637986, 41911),
  (851902, 852631, 25145),
  (489698, 489996, 42214),
  (620879, 621630, 15438),
  (625320, 626166, 34394),
  (508794, 509166, 47322),
  (134468, 134667, 54959),
  (1001533, 1002048, 58883)]

private def score3 (w : Nat) : Nat :=
  Nat.add (share w 507565 507963 26402) (Nat.add (share w 1005162 1005572 15974) (Nat.add (share w 813990 814765 21235) (Nat.add (share w 837699 838893 3771) (Nat.add (share w 816037 816752 10494) (Nat.add (share w 614969 615532 46657) (Nat.add (share w 995573 996058 28929) (Nat.add (share w 1209230 1210142 28580) (Nat.add (share w 1215098 1216224 30620) (Nat.add (share w 1223840 1225288 7478) (Nat.add (share w 845819 846749 29597) (Nat.add (share w 85687 87719 12290) (Nat.add (share w 91785 93587 17128) (Nat.add (share w 1206192 1206996 12548) (Nat.add (share w 73492 75982 9821) (Nat.add (share w 994428 994826 21115) (Nat.add (share w 1212075 1213093 18213) (Nat.add (share w 827774 828947 21893) (Nat.add (share w 103980 105324 14663) (Nat.add (share w 637456 637986 41911) (Nat.add (share w 851902 852631 25145) (Nat.add (share w 489698 489996 42214) (Nat.add (share w 620879 621630 15438) (Nat.add (share w 625320 626166 34394) (Nat.add (share w 508794 509166 47322) (Nat.add (share w 134468 134667 54959) (Nat.add (share w 1001533 1002048 58883) (0)))))))))))))))))))))))))))
private theorem score3_eq (w : Nat) : score3 w = partialSum w ps3 := rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws3_0 : testFn score3 (19999 * 19 * total ps3) 1 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws3_1 : testFn score3 (19999 * 19 * total ps3) 385 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws3_2 : testFn score3 (19999 * 19 * total ps3) 769 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws3_3 : testFn score3 (19999 * 19 * total ps3) 1153 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws3_4 : testFn score3 (19999 * 19 * total ps3) 1537 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws3_5 : testFn score3 (19999 * 19 * total ps3) 1921 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws3_6 : testFn score3 (19999 * 19 * total ps3) 2305 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws3_7 : testFn score3 (19999 * 19 * total ps3) 2689 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws3_8 : testFn score3 (19999 * 19 * total ps3) 3073 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws3_9 : testFn score3 (19999 * 19 * total ps3) 3457 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws3_10 : testFn score3 (19999 * 19 * total ps3) 3841 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws3_11 : testFn score3 (19999 * 19 * total ps3) 4225 59 = true := by
  decide +kernel

private theorem weights3 (w : Nat) (hw₁ : 1 ≤ w) (hw₂ : w < 1 + 4283) :
    100000 * partialSum w ps3 ≤ 19999 * (19 * w * total ps3) := by
  by_cases hsplit : w < 2305
  · by_cases hsplit : w < 1153
    · by_cases hsplit : w < 385
      · exact windowFn ps3 score3 (total ps3) score3_eq 1 384 w ws3_0 (by omega) (by omega)
      · by_cases hsplit : w < 769
        · exact windowFn ps3 score3 (total ps3) score3_eq 385 384 w ws3_1 (by omega) (by omega)
        · exact windowFn ps3 score3 (total ps3) score3_eq 769 384 w ws3_2 (by omega) (by omega)
    · by_cases hsplit : w < 1537
      · exact windowFn ps3 score3 (total ps3) score3_eq 1153 384 w ws3_3 (by omega) (by omega)
      · by_cases hsplit : w < 1921
        · exact windowFn ps3 score3 (total ps3) score3_eq 1537 384 w ws3_4 (by omega) (by omega)
        · exact windowFn ps3 score3 (total ps3) score3_eq 1921 384 w ws3_5 (by omega) (by omega)
  · by_cases hsplit : w < 3457
    · by_cases hsplit : w < 2689
      · exact windowFn ps3 score3 (total ps3) score3_eq 2305 384 w ws3_6 (by omega) (by omega)
      · by_cases hsplit : w < 3073
        · exact windowFn ps3 score3 (total ps3) score3_eq 2689 384 w ws3_7 (by omega) (by omega)
        · exact windowFn ps3 score3 (total ps3) score3_eq 3073 384 w ws3_8 (by omega) (by omega)
    · by_cases hsplit : w < 3841
      · exact windowFn ps3 score3 (total ps3) score3_eq 3457 384 w ws3_9 (by omega) (by omega)
      · by_cases hsplit : w < 4225
        · exact windowFn ps3 score3 (total ps3) score3_eq 3841 384 w ws3_10 (by omega) (by omega)
        · exact windowFn ps3 score3 (total ps3) score3_eq 4225 59 w ws3_11 (by omega) (by omega)

private theorem group3 {M : Nat} (hlo : 416 ≤ M) (hhi : M ≤ 420) : Target M := by
  have hpieces : checkPieces 410 17 ps3 = true := by decide +kernel
  refine assemble (W := 4283) (by decide) (by decide +kernel) hpieces ?_ ?_ weights3 ?_
  · omega
  · omega
  · decide +kernel

private def ps4 : Pieces :=
  [(619467, 620164, 24121),
  (837667, 838854, 11828),
  (1206802, 1207616, 30043),
  (992185, 992508, 30573),
  (66583, 69300, 11545),
  (1221237, 1222574, 12180),
  (818171, 818960, 18731),
  (821986, 823001, 10647),
  (989770, 990139, 66041),
  (823972, 824984, 22035),
  (1212603, 1213626, 24359),
  (502708, 503204, 38081),
  (102727, 104103, 15312),
  (640267, 640718, 35029),
  (820074, 821027, 13488),
  (132848, 133105, 63878),
  (1209609, 1210526, 13754),
  (634287, 634891, 18650),
  (490962, 491291, 28004),
  (1003923, 1004365, 36398),
  (1203795, 1204502, 30732),
  (814260, 815032, 32669),
  (635808, 636374, 26869),
  (999140, 999682, 39790),
  (623850, 624683, 29571),
  (78631, 80901, 14932),
  (84655, 86701, 6680)]

private def score4 (w : Nat) : Nat :=
  Nat.add (share w 619467 620164 24121) (Nat.add (share w 837667 838854 11828) (Nat.add (share w 1206802 1207616 30043) (Nat.add (share w 992185 992508 30573) (Nat.add (share w 66583 69300 11545) (Nat.add (share w 1221237 1222574 12180) (Nat.add (share w 818171 818960 18731) (Nat.add (share w 821986 823001 10647) (Nat.add (share w 989770 990139 66041) (Nat.add (share w 823972 824984 22035) (Nat.add (share w 1212603 1213626 24359) (Nat.add (share w 502708 503204 38081) (Nat.add (share w 102727 104103 15312) (Nat.add (share w 640267 640718 35029) (Nat.add (share w 820074 821027 13488) (Nat.add (share w 132848 133105 63878) (Nat.add (share w 1209609 1210526 13754) (Nat.add (share w 634287 634891 18650) (Nat.add (share w 490962 491291 28004) (Nat.add (share w 1003923 1004365 36398) (Nat.add (share w 1203795 1204502 30732) (Nat.add (share w 814260 815032 32669) (Nat.add (share w 635808 636374 26869) (Nat.add (share w 999140 999682 39790) (Nat.add (share w 623850 624683 29571) (Nat.add (share w 78631 80901 14932) (Nat.add (share w 84655 86701 6680) (0)))))))))))))))))))))))))))
private theorem score4_eq (w : Nat) : score4 w = partialSum w ps4 := rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws4_0 : testFn score4 (19999 * 19 * total ps4) 1 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws4_1 : testFn score4 (19999 * 19 * total ps4) 385 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws4_2 : testFn score4 (19999 * 19 * total ps4) 769 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws4_3 : testFn score4 (19999 * 19 * total ps4) 1153 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws4_4 : testFn score4 (19999 * 19 * total ps4) 1537 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws4_5 : testFn score4 (19999 * 19 * total ps4) 1921 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws4_6 : testFn score4 (19999 * 19 * total ps4) 2305 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws4_7 : testFn score4 (19999 * 19 * total ps4) 2689 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws4_8 : testFn score4 (19999 * 19 * total ps4) 3073 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws4_9 : testFn score4 (19999 * 19 * total ps4) 3457 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws4_10 : testFn score4 (19999 * 19 * total ps4) 3841 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws4_11 : testFn score4 (19999 * 19 * total ps4) 4225 110 = true := by
  decide +kernel

private theorem weights4 (w : Nat) (hw₁ : 1 ≤ w) (hw₂ : w < 1 + 4334) :
    100000 * partialSum w ps4 ≤ 19999 * (19 * w * total ps4) := by
  by_cases hsplit : w < 2305
  · by_cases hsplit : w < 1153
    · by_cases hsplit : w < 385
      · exact windowFn ps4 score4 (total ps4) score4_eq 1 384 w ws4_0 (by omega) (by omega)
      · by_cases hsplit : w < 769
        · exact windowFn ps4 score4 (total ps4) score4_eq 385 384 w ws4_1 (by omega) (by omega)
        · exact windowFn ps4 score4 (total ps4) score4_eq 769 384 w ws4_2 (by omega) (by omega)
    · by_cases hsplit : w < 1537
      · exact windowFn ps4 score4 (total ps4) score4_eq 1153 384 w ws4_3 (by omega) (by omega)
      · by_cases hsplit : w < 1921
        · exact windowFn ps4 score4 (total ps4) score4_eq 1537 384 w ws4_4 (by omega) (by omega)
        · exact windowFn ps4 score4 (total ps4) score4_eq 1921 384 w ws4_5 (by omega) (by omega)
  · by_cases hsplit : w < 3457
    · by_cases hsplit : w < 2689
      · exact windowFn ps4 score4 (total ps4) score4_eq 2305 384 w ws4_6 (by omega) (by omega)
      · by_cases hsplit : w < 3073
        · exact windowFn ps4 score4 (total ps4) score4_eq 2689 384 w ws4_7 (by omega) (by omega)
        · exact windowFn ps4 score4 (total ps4) score4_eq 3073 384 w ws4_8 (by omega) (by omega)
    · by_cases hsplit : w < 3841
      · exact windowFn ps4 score4 (total ps4) score4_eq 3457 384 w ws4_9 (by omega) (by omega)
      · by_cases hsplit : w < 4225
        · exact windowFn ps4 score4 (total ps4) score4_eq 3841 384 w ws4_10 (by omega) (by omega)
        · exact windowFn ps4 score4 (total ps4) score4_eq 4225 110 w ws4_11 (by omega) (by omega)

private theorem group4 {M : Nat} (hlo : 421 ≤ M) (hhi : M ≤ 425) : Target M := by
  have hpieces : checkPieces 415 17 ps4 = true := by decide +kernel
  refine assemble (W := 4334) (by decide) (by decide +kernel) hpieces ?_ ?_ weights4 ?_
  · omega
  · omega
  · decide +kernel

private def ps5 : Pieces :=
  [(1204431, 1205150, 9596),
  (843543, 844525, 34459),
  (806755, 807288, 23148),
  (628274, 629026, 44613),
  (358291, 358491, 57392),
  (1003876, 1004315, 39287),
  (620993, 621726, 18185),
  (1207200, 1208020, 23308),
  (851504, 852231, 5341),
  (818276, 819164, 10360),
  (1005040, 1005444, 36173),
  (508586, 508954, 65285),
  (1215899, 1217027, 25337),
  (638609, 639097, 54387),
  (89599, 91441, 13154),
  (634199, 634800, 25428),
  (499155, 499686, 40039),
  (1221633, 1222965, 8483),
  (820256, 821115, 15284),
  (101504, 102909, 10482),
  (849482, 850272, 3336),
  (507386, 507779, 58152),
  (816395, 817223, 20738),
  (837605, 838777, 6661),
  (77695, 79973, 12840),
  (95552, 97175, 19589),
  (1212947, 1213972, 33277)]

private def score5 (w : Nat) : Nat :=
  Nat.add (share w 1204431 1205150 9596) (Nat.add (share w 843543 844525 34459) (Nat.add (share w 806755 807288 23148) (Nat.add (share w 628274 629026 44613) (Nat.add (share w 358291 358491 57392) (Nat.add (share w 1003876 1004315 39287) (Nat.add (share w 620993 621726 18185) (Nat.add (share w 1207200 1208020 23308) (Nat.add (share w 851504 852231 5341) (Nat.add (share w 818276 819164 10360) (Nat.add (share w 1005040 1005444 36173) (Nat.add (share w 508586 508954 65285) (Nat.add (share w 1215899 1217027 25337) (Nat.add (share w 638609 639097 54387) (Nat.add (share w 89599 91441 13154) (Nat.add (share w 634199 634800 25428) (Nat.add (share w 499155 499686 40039) (Nat.add (share w 1221633 1222965 8483) (Nat.add (share w 820256 821115 15284) (Nat.add (share w 101504 102909 10482) (Nat.add (share w 849482 850272 3336) (Nat.add (share w 507386 507779 58152) (Nat.add (share w 816395 817223 20738) (Nat.add (share w 837605 838777 6661) (Nat.add (share w 77695 79973 12840) (Nat.add (share w 95552 97175 19589) (Nat.add (share w 1212947 1213972 33277) (0)))))))))))))))))))))))))))
private theorem score5_eq (w : Nat) : score5 w = partialSum w ps5 := rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws5_0 : testFn score5 (19999 * 19 * total ps5) 1 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws5_1 : testFn score5 (19999 * 19 * total ps5) 385 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws5_2 : testFn score5 (19999 * 19 * total ps5) 769 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws5_3 : testFn score5 (19999 * 19 * total ps5) 1153 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws5_4 : testFn score5 (19999 * 19 * total ps5) 1537 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws5_5 : testFn score5 (19999 * 19 * total ps5) 1921 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws5_6 : testFn score5 (19999 * 19 * total ps5) 2305 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws5_7 : testFn score5 (19999 * 19 * total ps5) 2689 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws5_8 : testFn score5 (19999 * 19 * total ps5) 3073 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws5_9 : testFn score5 (19999 * 19 * total ps5) 3457 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws5_10 : testFn score5 (19999 * 19 * total ps5) 3841 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws5_11 : testFn score5 (19999 * 19 * total ps5) 4225 161 = true := by
  decide +kernel

private theorem weights5 (w : Nat) (hw₁ : 1 ≤ w) (hw₂ : w < 1 + 4385) :
    100000 * partialSum w ps5 ≤ 19999 * (19 * w * total ps5) := by
  by_cases hsplit : w < 2305
  · by_cases hsplit : w < 1153
    · by_cases hsplit : w < 385
      · exact windowFn ps5 score5 (total ps5) score5_eq 1 384 w ws5_0 (by omega) (by omega)
      · by_cases hsplit : w < 769
        · exact windowFn ps5 score5 (total ps5) score5_eq 385 384 w ws5_1 (by omega) (by omega)
        · exact windowFn ps5 score5 (total ps5) score5_eq 769 384 w ws5_2 (by omega) (by omega)
    · by_cases hsplit : w < 1537
      · exact windowFn ps5 score5 (total ps5) score5_eq 1153 384 w ws5_3 (by omega) (by omega)
      · by_cases hsplit : w < 1921
        · exact windowFn ps5 score5 (total ps5) score5_eq 1537 384 w ws5_4 (by omega) (by omega)
        · exact windowFn ps5 score5 (total ps5) score5_eq 1921 384 w ws5_5 (by omega) (by omega)
  · by_cases hsplit : w < 3457
    · by_cases hsplit : w < 2689
      · exact windowFn ps5 score5 (total ps5) score5_eq 2305 384 w ws5_6 (by omega) (by omega)
      · by_cases hsplit : w < 3073
        · exact windowFn ps5 score5 (total ps5) score5_eq 2689 384 w ws5_7 (by omega) (by omega)
        · exact windowFn ps5 score5 (total ps5) score5_eq 3073 384 w ws5_8 (by omega) (by omega)
    · by_cases hsplit : w < 3841
      · exact windowFn ps5 score5 (total ps5) score5_eq 3457 384 w ws5_9 (by omega) (by omega)
      · by_cases hsplit : w < 4225
        · exact windowFn ps5 score5 (total ps5) score5_eq 3841 384 w ws5_10 (by omega) (by omega)
        · exact windowFn ps5 score5 (total ps5) score5_eq 4225 161 w ws5_11 (by omega) (by omega)

private theorem group5 {M : Nat} (hlo : 426 ≤ M) (hhi : M ≤ 430) : Target M := by
  have hpieces : checkPieces 420 17 ps5 = true := by decide +kernel
  refine assemble (W := 4385) (by decide) (by decide +kernel) hpieces ?_ ?_ weights5 ?_
  · omega
  · omega
  · decide +kernel

private def ps6 : Pieces :=
  [(628244, 628953, 31788),
  (990004, 990369, 35346),
  (508485, 508852, 36833),
  (1213451, 1214479, 28091),
  (1207782, 1208611, 30819),
  (851248, 851973, 20320),
  (995725, 996196, 32967),
  (1216209, 1217337, 24459),
  (82663, 84735, 4084),
  (837545, 838703, 17156),
  (88545, 90404, 16806),
  (636990, 637513, 34830),
  (1000310, 1000843, 36617),
  (808956, 809550, 16955),
  (1210527, 1211455, 14094),
  (818481, 819363, 11024),
  (507300, 507690, 36401),
  (94428, 96073, 20003),
  (1003830, 1004265, 46722),
  (847369, 848219, 28458),
  (623882, 624692, 27277),
  (416976, 417319, 13189),
  (712947, 713151, 53615),
  (76781, 79066, 11987),
  (632627, 633261, 48861),
  (845380, 846291, 23511)]

private def score6 (w : Nat) : Nat :=
  Nat.add (share w 628244 628953 31788) (Nat.add (share w 990004 990369 35346) (Nat.add (share w 508485 508852 36833) (Nat.add (share w 1213451 1214479 28091) (Nat.add (share w 1207782 1208611 30819) (Nat.add (share w 851248 851973 20320) (Nat.add (share w 995725 996196 32967) (Nat.add (share w 1216209 1217337 24459) (Nat.add (share w 82663 84735 4084) (Nat.add (share w 837545 838703 17156) (Nat.add (share w 88545 90404 16806) (Nat.add (share w 636990 637513 34830) (Nat.add (share w 1000310 1000843 36617) (Nat.add (share w 808956 809550 16955) (Nat.add (share w 1210527 1211455 14094) (Nat.add (share w 818481 819363 11024) (Nat.add (share w 507300 507690 36401) (Nat.add (share w 94428 96073 20003) (Nat.add (share w 1003830 1004265 46722) (Nat.add (share w 847369 848219 28458) (Nat.add (share w 623882 624692 27277) (Nat.add (share w 416976 417319 13189) (Nat.add (share w 712947 713151 53615) (Nat.add (share w 76781 79066 11987) (Nat.add (share w 632627 633261 48861) (Nat.add (share w 845380 846291 23511) (0))))))))))))))))))))))))))
private theorem score6_eq (w : Nat) : score6 w = partialSum w ps6 := rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws6_0 : testFn score6 (19999 * 19 * total ps6) 1 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws6_1 : testFn score6 (19999 * 19 * total ps6) 385 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws6_2 : testFn score6 (19999 * 19 * total ps6) 769 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws6_3 : testFn score6 (19999 * 19 * total ps6) 1153 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws6_4 : testFn score6 (19999 * 19 * total ps6) 1537 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws6_5 : testFn score6 (19999 * 19 * total ps6) 1921 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws6_6 : testFn score6 (19999 * 19 * total ps6) 2305 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws6_7 : testFn score6 (19999 * 19 * total ps6) 2689 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws6_8 : testFn score6 (19999 * 19 * total ps6) 3073 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws6_9 : testFn score6 (19999 * 19 * total ps6) 3457 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws6_10 : testFn score6 (19999 * 19 * total ps6) 3841 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws6_11 : testFn score6 (19999 * 19 * total ps6) 4225 85 = true := by
  decide +kernel

private theorem weights6 (w : Nat) (hw₁ : 1 ≤ w) (hw₂ : w < 1 + 4309) :
    100000 * partialSum w ps6 ≤ 19999 * (19 * w * total ps6) := by
  by_cases hsplit : w < 2305
  · by_cases hsplit : w < 1153
    · by_cases hsplit : w < 385
      · exact windowFn ps6 score6 (total ps6) score6_eq 1 384 w ws6_0 (by omega) (by omega)
      · by_cases hsplit : w < 769
        · exact windowFn ps6 score6 (total ps6) score6_eq 385 384 w ws6_1 (by omega) (by omega)
        · exact windowFn ps6 score6 (total ps6) score6_eq 769 384 w ws6_2 (by omega) (by omega)
    · by_cases hsplit : w < 1537
      · exact windowFn ps6 score6 (total ps6) score6_eq 1153 384 w ws6_3 (by omega) (by omega)
      · by_cases hsplit : w < 1921
        · exact windowFn ps6 score6 (total ps6) score6_eq 1537 384 w ws6_4 (by omega) (by omega)
        · exact windowFn ps6 score6 (total ps6) score6_eq 1921 384 w ws6_5 (by omega) (by omega)
  · by_cases hsplit : w < 3457
    · by_cases hsplit : w < 2689
      · exact windowFn ps6 score6 (total ps6) score6_eq 2305 384 w ws6_6 (by omega) (by omega)
      · by_cases hsplit : w < 3073
        · exact windowFn ps6 score6 (total ps6) score6_eq 2689 384 w ws6_7 (by omega) (by omega)
        · exact windowFn ps6 score6 (total ps6) score6_eq 3073 384 w ws6_8 (by omega) (by omega)
    · by_cases hsplit : w < 3841
      · exact windowFn ps6 score6 (total ps6) score6_eq 3457 384 w ws6_9 (by omega) (by omega)
      · by_cases hsplit : w < 4225
        · exact windowFn ps6 score6 (total ps6) score6_eq 3841 384 w ws6_10 (by omega) (by omega)
        · exact windowFn ps6 score6 (total ps6) score6_eq 4225 85 w ws6_11 (by omega) (by omega)

private theorem group6 {M : Nat} (hlo : 431 ≤ M) (hhi : M ≤ 435) : Target M := by
  have hpieces : checkPieces 425 17 ps6 = true := by decide +kernel
  refine assemble (W := 4309) (by decide) (by decide +kernel) hpieces ?_ ?_ weights6 ?_
  · omega
  · omega
  · decide +kernel

private def ps7 : Pieces :=
  [(851000, 851722, 38783),
  (990117, 990480, 22080),
  (501456, 501960, 9739),
  (818681, 819461, 5726),
  (75888, 78180, 7589),
  (820521, 821454, 27059),
  (507216, 507603, 50821),
  (87516, 89391, 23082),
  (847174, 848018, 31349),
  (496912, 497380, 13510),
  (1205452, 1206191, 12816),
  (615422, 615973, 19714),
  (1211058, 1211991, 27195),
  (636879, 637400, 41229),
  (618274, 618908, 21049),
  (999169, 999694, 28285),
  (1007250, 1007586, 36376),
  (93330, 94996, 23606),
  (1222269, 1223592, 9340),
  (845212, 846117, 17490),
  (134027, 134234, 60639),
  (1208161, 1208996, 30325),
  (635408, 635964, 23558),
  (628213, 628917, 40991),
  (503777, 504189, 41455),
  (1213779, 1214810, 26652),
  (1003786, 1004217, 39291)]

private def score7 (w : Nat) : Nat :=
  Nat.add (share w 851000 851722 38783) (Nat.add (share w 990117 990480 22080) (Nat.add (share w 501456 501960 9739) (Nat.add (share w 818681 819461 5726) (Nat.add (share w 75888 78180 7589) (Nat.add (share w 820521 821454 27059) (Nat.add (share w 507216 507603 50821) (Nat.add (share w 87516 89391 23082) (Nat.add (share w 847174 848018 31349) (Nat.add (share w 496912 497380 13510) (Nat.add (share w 1205452 1206191 12816) (Nat.add (share w 615422 615973 19714) (Nat.add (share w 1211058 1211991 27195) (Nat.add (share w 636879 637400 41229) (Nat.add (share w 618274 618908 21049) (Nat.add (share w 999169 999694 28285) (Nat.add (share w 1007250 1007586 36376) (Nat.add (share w 93330 94996 23606) (Nat.add (share w 1222269 1223592 9340) (Nat.add (share w 845212 846117 17490) (Nat.add (share w 134027 134234 60639) (Nat.add (share w 1208161 1208996 30325) (Nat.add (share w 635408 635964 23558) (Nat.add (share w 628213 628917 40991) (Nat.add (share w 503777 504189 41455) (Nat.add (share w 1213779 1214810 26652) (Nat.add (share w 1003786 1004217 39291) (0)))))))))))))))))))))))))))
private theorem score7_eq (w : Nat) : score7 w = partialSum w ps7 := rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws7_0 : testFn score7 (19999 * 19 * total ps7) 1 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws7_1 : testFn score7 (19999 * 19 * total ps7) 385 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws7_2 : testFn score7 (19999 * 19 * total ps7) 769 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws7_3 : testFn score7 (19999 * 19 * total ps7) 1153 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws7_4 : testFn score7 (19999 * 19 * total ps7) 1537 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws7_5 : testFn score7 (19999 * 19 * total ps7) 1921 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws7_6 : testFn score7 (19999 * 19 * total ps7) 2305 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws7_7 : testFn score7 (19999 * 19 * total ps7) 2689 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws7_8 : testFn score7 (19999 * 19 * total ps7) 3073 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws7_9 : testFn score7 (19999 * 19 * total ps7) 3457 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws7_10 : testFn score7 (19999 * 19 * total ps7) 3841 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws7_11 : testFn score7 (19999 * 19 * total ps7) 4225 255 = true := by
  decide +kernel

private theorem weights7 (w : Nat) (hw₁ : 1 ≤ w) (hw₂ : w < 1 + 4479) :
    100000 * partialSum w ps7 ≤ 19999 * (19 * w * total ps7) := by
  by_cases hsplit : w < 2305
  · by_cases hsplit : w < 1153
    · by_cases hsplit : w < 385
      · exact windowFn ps7 score7 (total ps7) score7_eq 1 384 w ws7_0 (by omega) (by omega)
      · by_cases hsplit : w < 769
        · exact windowFn ps7 score7 (total ps7) score7_eq 385 384 w ws7_1 (by omega) (by omega)
        · exact windowFn ps7 score7 (total ps7) score7_eq 769 384 w ws7_2 (by omega) (by omega)
    · by_cases hsplit : w < 1537
      · exact windowFn ps7 score7 (total ps7) score7_eq 1153 384 w ws7_3 (by omega) (by omega)
      · by_cases hsplit : w < 1921
        · exact windowFn ps7 score7 (total ps7) score7_eq 1537 384 w ws7_4 (by omega) (by omega)
        · exact windowFn ps7 score7 (total ps7) score7_eq 1921 384 w ws7_5 (by omega) (by omega)
  · by_cases hsplit : w < 3457
    · by_cases hsplit : w < 2689
      · exact windowFn ps7 score7 (total ps7) score7_eq 2305 384 w ws7_6 (by omega) (by omega)
      · by_cases hsplit : w < 3073
        · exact windowFn ps7 score7 (total ps7) score7_eq 2689 384 w ws7_7 (by omega) (by omega)
        · exact windowFn ps7 score7 (total ps7) score7_eq 3073 384 w ws7_8 (by omega) (by omega)
    · by_cases hsplit : w < 3841
      · exact windowFn ps7 score7 (total ps7) score7_eq 3457 384 w ws7_9 (by omega) (by omega)
      · by_cases hsplit : w < 4225
        · exact windowFn ps7 score7 (total ps7) score7_eq 3841 384 w ws7_10 (by omega) (by omega)
        · exact windowFn ps7 score7 (total ps7) score7_eq 4225 255 w ws7_11 (by omega) (by omega)

private theorem group7 {M : Nat} (hlo : 436 ≤ M) (hhi : M ≤ 440) : Target M := by
  have hpieces : checkPieces 430 17 ps7 = true := by decide +kernel
  refine assemble (W := 4479) (by decide) (by decide +kernel) hpieces ?_ ?_ weights7 ?_
  · omega
  · omega
  · decide +kernel

private def ps8 : Pieces :=
  [(1222515, 1223835, 7843),
  (626740, 627485, 4542),
  (86510, 88400, 14328),
  (494737, 495144, 16598),
  (1219804, 1221028, 7360),
  (1216960, 1218088, 6453),
  (619714, 620387, 20821),
  (1214261, 1215294, 35623),
  (996953, 997404, 21981),
  (848926, 849707, 22539),
  (507134, 507518, 28694),
  (1205848, 1206594, 16691),
  (132487, 132745, 101172),
  (75016, 77313, 13158),
  (843192, 844152, 26774),
  (492465, 492817, 29761),
  (999178, 999697, 36116),
  (846984, 847823, 11471),
  (633863, 634450, 21202),
  (632487, 633040, 39878),
  (820691, 821536, 25816),
  (621135, 621845, 31553),
  (92257, 93943, 25324),
  (990228, 990588, 50844),
  (818779, 819652, 28929),
  (504889, 505263, 32206),
  (995821, 996283, 27584),
  (1211404, 1212341, 25730)]

private def score8 (w : Nat) : Nat :=
  Nat.add (share w 1222515 1223835 7843) (Nat.add (share w 626740 627485 4542) (Nat.add (share w 86510 88400 14328) (Nat.add (share w 494737 495144 16598) (Nat.add (share w 1219804 1221028 7360) (Nat.add (share w 1216960 1218088 6453) (Nat.add (share w 619714 620387 20821) (Nat.add (share w 1214261 1215294 35623) (Nat.add (share w 996953 997404 21981) (Nat.add (share w 848926 849707 22539) (Nat.add (share w 507134 507518 28694) (Nat.add (share w 1205848 1206594 16691) (Nat.add (share w 132487 132745 101172) (Nat.add (share w 75016 77313 13158) (Nat.add (share w 843192 844152 26774) (Nat.add (share w 492465 492817 29761) (Nat.add (share w 999178 999697 36116) (Nat.add (share w 846984 847823 11471) (Nat.add (share w 633863 634450 21202) (Nat.add (share w 632487 633040 39878) (Nat.add (share w 820691 821536 25816) (Nat.add (share w 621135 621845 31553) (Nat.add (share w 92257 93943 25324) (Nat.add (share w 990228 990588 50844) (Nat.add (share w 818779 819652 28929) (Nat.add (share w 504889 505263 32206) (Nat.add (share w 995821 996283 27584) (Nat.add (share w 1211404 1212341 25730) (0))))))))))))))))))))))))))))
private theorem score8_eq (w : Nat) : score8 w = partialSum w ps8 := rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws8_0 : testFn score8 (19999 * 19 * total ps8) 1 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws8_1 : testFn score8 (19999 * 19 * total ps8) 385 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws8_2 : testFn score8 (19999 * 19 * total ps8) 769 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws8_3 : testFn score8 (19999 * 19 * total ps8) 1153 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws8_4 : testFn score8 (19999 * 19 * total ps8) 1537 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws8_5 : testFn score8 (19999 * 19 * total ps8) 1921 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws8_6 : testFn score8 (19999 * 19 * total ps8) 2305 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws8_7 : testFn score8 (19999 * 19 * total ps8) 2689 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws8_8 : testFn score8 (19999 * 19 * total ps8) 3073 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws8_9 : testFn score8 (19999 * 19 * total ps8) 3457 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws8_10 : testFn score8 (19999 * 19 * total ps8) 3841 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws8_11 : testFn score8 (19999 * 19 * total ps8) 4225 261 = true := by
  decide +kernel

private theorem weights8 (w : Nat) (hw₁ : 1 ≤ w) (hw₂ : w < 1 + 4485) :
    100000 * partialSum w ps8 ≤ 19999 * (19 * w * total ps8) := by
  by_cases hsplit : w < 2305
  · by_cases hsplit : w < 1153
    · by_cases hsplit : w < 385
      · exact windowFn ps8 score8 (total ps8) score8_eq 1 384 w ws8_0 (by omega) (by omega)
      · by_cases hsplit : w < 769
        · exact windowFn ps8 score8 (total ps8) score8_eq 385 384 w ws8_1 (by omega) (by omega)
        · exact windowFn ps8 score8 (total ps8) score8_eq 769 384 w ws8_2 (by omega) (by omega)
    · by_cases hsplit : w < 1537
      · exact windowFn ps8 score8 (total ps8) score8_eq 1153 384 w ws8_3 (by omega) (by omega)
      · by_cases hsplit : w < 1921
        · exact windowFn ps8 score8 (total ps8) score8_eq 1537 384 w ws8_4 (by omega) (by omega)
        · exact windowFn ps8 score8 (total ps8) score8_eq 1921 384 w ws8_5 (by omega) (by omega)
  · by_cases hsplit : w < 3457
    · by_cases hsplit : w < 2689
      · exact windowFn ps8 score8 (total ps8) score8_eq 2305 384 w ws8_6 (by omega) (by omega)
      · by_cases hsplit : w < 3073
        · exact windowFn ps8 score8 (total ps8) score8_eq 2689 384 w ws8_7 (by omega) (by omega)
        · exact windowFn ps8 score8 (total ps8) score8_eq 3073 384 w ws8_8 (by omega) (by omega)
    · by_cases hsplit : w < 3841
      · exact windowFn ps8 score8 (total ps8) score8_eq 3457 384 w ws8_9 (by omega) (by omega)
      · by_cases hsplit : w < 4225
        · exact windowFn ps8 score8 (total ps8) score8_eq 3841 384 w ws8_10 (by omega) (by omega)
        · exact windowFn ps8 score8 (total ps8) score8_eq 4225 261 w ws8_11 (by omega) (by omega)

private theorem group8 {M : Nat} (hlo : 441 ≤ M) (hhi : M ≤ 445) : Target M := by
  have hpieces : checkPieces 435 17 ps8 = true := by decide +kernel
  refine assemble (W := 4485) (by decide) (by decide +kernel) hpieces ?_ ?_ weights8 ?_
  · omega
  · omega
  · decide +kernel

private def ps9 : Pieces :=
  [(79845, 81948, 17657),
  (1004812, 1005205, 26559),
  (418850, 419135, 55618),
  (807982, 808525, 30248),
  (632352, 632970, 44192),
  (831788, 833034, 12297),
  (619807, 620470, 32147),
  (1225564, 1226973, 11226),
  (1214575, 1215610, 37060),
  (1211912, 1212853, 22014),
  (96890, 98395, 14698),
  (501423, 501917, 29224),
  (102572, 103878, 14275),
  (846890, 847727, 31136),
  (990336, 990694, 48091),
  (817175, 817882, 19618),
  (999187, 999700, 32456),
  (74163, 76465, 9602),
  (505981, 506318, 46291),
  (850639, 851359, 23558),
  (633782, 634367, 34534),
  (1206429, 1207184, 33259),
  (992614, 992930, 27175),
  (612874, 613337, 33166),
  (508198, 508558, 47421),
  (818971, 819838, 13103)]

private def score9 (w : Nat) : Nat :=
  Nat.add (share w 79845 81948 17657) (Nat.add (share w 1004812 1005205 26559) (Nat.add (share w 418850 419135 55618) (Nat.add (share w 807982 808525 30248) (Nat.add (share w 632352 632970 44192) (Nat.add (share w 831788 833034 12297) (Nat.add (share w 619807 620470 32147) (Nat.add (share w 1225564 1226973 11226) (Nat.add (share w 1214575 1215610 37060) (Nat.add (share w 1211912 1212853 22014) (Nat.add (share w 96890 98395 14698) (Nat.add (share w 501423 501917 29224) (Nat.add (share w 102572 103878 14275) (Nat.add (share w 846890 847727 31136) (Nat.add (share w 990336 990694 48091) (Nat.add (share w 817175 817882 19618) (Nat.add (share w 999187 999700 32456) (Nat.add (share w 74163 76465 9602) (Nat.add (share w 505981 506318 46291) (Nat.add (share w 850639 851359 23558) (Nat.add (share w 633782 634367 34534) (Nat.add (share w 1206429 1207184 33259) (Nat.add (share w 992614 992930 27175) (Nat.add (share w 612874 613337 33166) (Nat.add (share w 508198 508558 47421) (Nat.add (share w 818971 819838 13103) (0))))))))))))))))))))))))))
private theorem score9_eq (w : Nat) : score9 w = partialSum w ps9 := rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws9_0 : testFn score9 (19999 * 19 * total ps9) 1 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws9_1 : testFn score9 (19999 * 19 * total ps9) 385 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws9_2 : testFn score9 (19999 * 19 * total ps9) 769 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws9_3 : testFn score9 (19999 * 19 * total ps9) 1153 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws9_4 : testFn score9 (19999 * 19 * total ps9) 1537 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws9_5 : testFn score9 (19999 * 19 * total ps9) 1921 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws9_6 : testFn score9 (19999 * 19 * total ps9) 2305 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws9_7 : testFn score9 (19999 * 19 * total ps9) 2689 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws9_8 : testFn score9 (19999 * 19 * total ps9) 3073 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws9_9 : testFn score9 (19999 * 19 * total ps9) 3457 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws9_10 : testFn score9 (19999 * 19 * total ps9) 3841 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws9_11 : testFn score9 (19999 * 19 * total ps9) 4225 360 = true := by
  decide +kernel

private theorem weights9 (w : Nat) (hw₁ : 1 ≤ w) (hw₂ : w < 1 + 4584) :
    100000 * partialSum w ps9 ≤ 19999 * (19 * w * total ps9) := by
  by_cases hsplit : w < 2305
  · by_cases hsplit : w < 1153
    · by_cases hsplit : w < 385
      · exact windowFn ps9 score9 (total ps9) score9_eq 1 384 w ws9_0 (by omega) (by omega)
      · by_cases hsplit : w < 769
        · exact windowFn ps9 score9 (total ps9) score9_eq 385 384 w ws9_1 (by omega) (by omega)
        · exact windowFn ps9 score9 (total ps9) score9_eq 769 384 w ws9_2 (by omega) (by omega)
    · by_cases hsplit : w < 1537
      · exact windowFn ps9 score9 (total ps9) score9_eq 1153 384 w ws9_3 (by omega) (by omega)
      · by_cases hsplit : w < 1921
        · exact windowFn ps9 score9 (total ps9) score9_eq 1537 384 w ws9_4 (by omega) (by omega)
        · exact windowFn ps9 score9 (total ps9) score9_eq 1921 384 w ws9_5 (by omega) (by omega)
  · by_cases hsplit : w < 3457
    · by_cases hsplit : w < 2689
      · exact windowFn ps9 score9 (total ps9) score9_eq 2305 384 w ws9_6 (by omega) (by omega)
      · by_cases hsplit : w < 3073
        · exact windowFn ps9 score9 (total ps9) score9_eq 2689 384 w ws9_7 (by omega) (by omega)
        · exact windowFn ps9 score9 (total ps9) score9_eq 3073 384 w ws9_8 (by omega) (by omega)
    · by_cases hsplit : w < 3841
      · exact windowFn ps9 score9 (total ps9) score9_eq 3457 384 w ws9_9 (by omega) (by omega)
      · by_cases hsplit : w < 4225
        · exact windowFn ps9 score9 (total ps9) score9_eq 3841 384 w ws9_10 (by omega) (by omega)
        · exact windowFn ps9 score9 (total ps9) score9_eq 4225 360 w ws9_11 (by omega) (by omega)

private theorem group9 {M : Nat} (hlo : 446 ≤ M) (hhi : M ≤ 450) : Target M := by
  have hpieces : checkPieces 440 17 ps9 = true := by decide +kernel
  refine assemble (W := 4584) (by decide) (by decide +kernel) hpieces ?_ ?_ weights9 ?_
  · omega
  · omega
  · decide +kernel

private def ps10 : Pieces :=
  [(626693, 627441, 29161),
  (1007006, 1007338, 23461),
  (417888, 418192, 32794),
  (848611, 849386, 23432),
  (998117, 998590, 11952),
  (73330, 75636, 19832),
  (508107, 508464, 21429),
  (1217678, 1218805, 8765),
  (78948, 81059, 13392),
  (1004758, 1005148, 60536),
  (628098, 628781, 25964),
  (844814, 845701, 22933),
  (810069, 810667, 16671),
  (817281, 818090, 24412),
  (1215036, 1216072, 42082),
  (610309, 610691, 33704),
  (828174, 829301, 11344),
  (990442, 990798, 53091),
  (1003659, 1004079, 23447),
  (506975, 507354, 41343),
  (495930, 496358, 25424),
  (819158, 819929, 24637),
  (632286, 632900, 26245),
  (118274, 119020, 17468),
  (1206808, 1207569, 35042),
  (1204190, 1204861, 29594),
  (617100, 617681, 37153),
  (95802, 97328, 8497)]

private def score10 (w : Nat) : Nat :=
  Nat.add (share w 626693 627441 29161) (Nat.add (share w 1007006 1007338 23461) (Nat.add (share w 417888 418192 32794) (Nat.add (share w 848611 849386 23432) (Nat.add (share w 998117 998590 11952) (Nat.add (share w 73330 75636 19832) (Nat.add (share w 508107 508464 21429) (Nat.add (share w 1217678 1218805 8765) (Nat.add (share w 78948 81059 13392) (Nat.add (share w 1004758 1005148 60536) (Nat.add (share w 628098 628781 25964) (Nat.add (share w 844814 845701 22933) (Nat.add (share w 810069 810667 16671) (Nat.add (share w 817281 818090 24412) (Nat.add (share w 1215036 1216072 42082) (Nat.add (share w 610309 610691 33704) (Nat.add (share w 828174 829301 11344) (Nat.add (share w 990442 990798 53091) (Nat.add (share w 1003659 1004079 23447) (Nat.add (share w 506975 507354 41343) (Nat.add (share w 495930 496358 25424) (Nat.add (share w 819158 819929 24637) (Nat.add (share w 632286 632900 26245) (Nat.add (share w 118274 119020 17468) (Nat.add (share w 1206808 1207569 35042) (Nat.add (share w 1204190 1204861 29594) (Nat.add (share w 617100 617681 37153) (Nat.add (share w 95802 97328 8497) (0))))))))))))))))))))))))))))
private theorem score10_eq (w : Nat) : score10 w = partialSum w ps10 := rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws10_0 : testFn score10 (19999 * 19 * total ps10) 1 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws10_1 : testFn score10 (19999 * 19 * total ps10) 385 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws10_2 : testFn score10 (19999 * 19 * total ps10) 769 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws10_3 : testFn score10 (19999 * 19 * total ps10) 1153 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws10_4 : testFn score10 (19999 * 19 * total ps10) 1537 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws10_5 : testFn score10 (19999 * 19 * total ps10) 1921 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws10_6 : testFn score10 (19999 * 19 * total ps10) 2305 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws10_7 : testFn score10 (19999 * 19 * total ps10) 2689 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws10_8 : testFn score10 (19999 * 19 * total ps10) 3073 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws10_9 : testFn score10 (19999 * 19 * total ps10) 3457 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws10_10 : testFn score10 (19999 * 19 * total ps10) 3841 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws10_11 : testFn score10 (19999 * 19 * total ps10) 4225 342 = true := by
  decide +kernel

private theorem weights10 (w : Nat) (hw₁ : 1 ≤ w) (hw₂ : w < 1 + 4566) :
    100000 * partialSum w ps10 ≤ 19999 * (19 * w * total ps10) := by
  by_cases hsplit : w < 2305
  · by_cases hsplit : w < 1153
    · by_cases hsplit : w < 385
      · exact windowFn ps10 score10 (total ps10) score10_eq 1 384 w ws10_0 (by omega) (by omega)
      · by_cases hsplit : w < 769
        · exact windowFn ps10 score10 (total ps10) score10_eq 385 384 w ws10_1 (by omega) (by omega)
        · exact windowFn ps10 score10 (total ps10) score10_eq 769 384 w ws10_2 (by omega) (by omega)
    · by_cases hsplit : w < 1537
      · exact windowFn ps10 score10 (total ps10) score10_eq 1153 384 w ws10_3 (by omega) (by omega)
      · by_cases hsplit : w < 1921
        · exact windowFn ps10 score10 (total ps10) score10_eq 1537 384 w ws10_4 (by omega) (by omega)
        · exact windowFn ps10 score10 (total ps10) score10_eq 1921 384 w ws10_5 (by omega) (by omega)
  · by_cases hsplit : w < 3457
    · by_cases hsplit : w < 2689
      · exact windowFn ps10 score10 (total ps10) score10_eq 2305 384 w ws10_6 (by omega) (by omega)
      · by_cases hsplit : w < 3073
        · exact windowFn ps10 score10 (total ps10) score10_eq 2689 384 w ws10_7 (by omega) (by omega)
        · exact windowFn ps10 score10 (total ps10) score10_eq 3073 384 w ws10_8 (by omega) (by omega)
    · by_cases hsplit : w < 3841
      · exact windowFn ps10 score10 (total ps10) score10_eq 3457 384 w ws10_9 (by omega) (by omega)
      · by_cases hsplit : w < 4225
        · exact windowFn ps10 score10 (total ps10) score10_eq 3841 384 w ws10_10 (by omega) (by omega)
        · exact windowFn ps10 score10 (total ps10) score10_eq 4225 342 w ws10_11 (by omega) (by omega)

private theorem group10 {M : Nat} (hlo : 451 ≤ M) (hhi : M ≤ 455) : Target M := by
  have hpieces : checkPieces 445 17 ps10 = true := by decide +kernel
  refine assemble (W := 4566) (by decide) (by decide +kernel) hpieces ?_ ?_ weights10 ?_
  · omega
  · omega
  · decide +kernel

private def ps11 : Pieces :=
  [(636354, 636864, 31957),
  (839182, 840233, 10438),
  (1006929, 1007259, 13720),
  (416051, 416374, 21377),
  (821098, 821929, 24938),
  (78071, 80189, 2062),
  (490586, 490879, 54850),
  (999205, 999707, 35951),
  (89182, 90919, 18697),
  (846531, 847357, 11964),
  (94737, 96284, 20244),
  (617236, 617811, 45084),
  (83626, 85554, 16514),
  (1212729, 1213677, 31878),
  (618563, 619177, 28336),
  (817488, 818292, 17479),
  (1009161, 1009435, 77053),
  (1215337, 1216374, 26422),
  (508017, 508373, 30176),
  (503610, 504009, 13473),
  (852062, 852721, 16161),
  (995956, 996406, 31980),
  (844737, 845621, 14493),
  (632221, 632764, 15364),
  (1207364, 1208133, 22770),
  (997051, 997490, 22169),
  (1209961, 1210818, 25022),
  (808474, 809020, 10240),
  (819250, 820107, 16341),
  (621235, 621929, 43892)]

private def score11 (w : Nat) : Nat :=
  Nat.add (share w 636354 636864 31957) (Nat.add (share w 839182 840233 10438) (Nat.add (share w 1006929 1007259 13720) (Nat.add (share w 416051 416374 21377) (Nat.add (share w 821098 821929 24938) (Nat.add (share w 78071 80189 2062) (Nat.add (share w 490586 490879 54850) (Nat.add (share w 999205 999707 35951) (Nat.add (share w 89182 90919 18697) (Nat.add (share w 846531 847357 11964) (Nat.add (share w 94737 96284 20244) (Nat.add (share w 617236 617811 45084) (Nat.add (share w 83626 85554 16514) (Nat.add (share w 1212729 1213677 31878) (Nat.add (share w 618563 619177 28336) (Nat.add (share w 817488 818292 17479) (Nat.add (share w 1009161 1009435 77053) (Nat.add (share w 1215337 1216374 26422) (Nat.add (share w 508017 508373 30176) (Nat.add (share w 503610 504009 13473) (Nat.add (share w 852062 852721 16161) (Nat.add (share w 995956 996406 31980) (Nat.add (share w 844737 845621 14493) (Nat.add (share w 632221 632764 15364) (Nat.add (share w 1207364 1208133 22770) (Nat.add (share w 997051 997490 22169) (Nat.add (share w 1209961 1210818 25022) (Nat.add (share w 808474 809020 10240) (Nat.add (share w 819250 820107 16341) (Nat.add (share w 621235 621929 43892) (0))))))))))))))))))))))))))))))
private theorem score11_eq (w : Nat) : score11 w = partialSum w ps11 := rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws11_0 : testFn score11 (19999 * 19 * total ps11) 1 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws11_1 : testFn score11 (19999 * 19 * total ps11) 385 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws11_2 : testFn score11 (19999 * 19 * total ps11) 769 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws11_3 : testFn score11 (19999 * 19 * total ps11) 1153 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws11_4 : testFn score11 (19999 * 19 * total ps11) 1537 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws11_5 : testFn score11 (19999 * 19 * total ps11) 1921 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws11_6 : testFn score11 (19999 * 19 * total ps11) 2305 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws11_7 : testFn score11 (19999 * 19 * total ps11) 2689 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws11_8 : testFn score11 (19999 * 19 * total ps11) 3073 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws11_9 : testFn score11 (19999 * 19 * total ps11) 3457 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws11_10 : testFn score11 (19999 * 19 * total ps11) 3841 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws11_11 : testFn score11 (19999 * 19 * total ps11) 4225 382 = true := by
  decide +kernel

private theorem weights11 (w : Nat) (hw₁ : 1 ≤ w) (hw₂ : w < 1 + 4606) :
    100000 * partialSum w ps11 ≤ 19999 * (19 * w * total ps11) := by
  by_cases hsplit : w < 2305
  · by_cases hsplit : w < 1153
    · by_cases hsplit : w < 385
      · exact windowFn ps11 score11 (total ps11) score11_eq 1 384 w ws11_0 (by omega) (by omega)
      · by_cases hsplit : w < 769
        · exact windowFn ps11 score11 (total ps11) score11_eq 385 384 w ws11_1 (by omega) (by omega)
        · exact windowFn ps11 score11 (total ps11) score11_eq 769 384 w ws11_2 (by omega) (by omega)
    · by_cases hsplit : w < 1537
      · exact windowFn ps11 score11 (total ps11) score11_eq 1153 384 w ws11_3 (by omega) (by omega)
      · by_cases hsplit : w < 1921
        · exact windowFn ps11 score11 (total ps11) score11_eq 1537 384 w ws11_4 (by omega) (by omega)
        · exact windowFn ps11 score11 (total ps11) score11_eq 1921 384 w ws11_5 (by omega) (by omega)
  · by_cases hsplit : w < 3457
    · by_cases hsplit : w < 2689
      · exact windowFn ps11 score11 (total ps11) score11_eq 2305 384 w ws11_6 (by omega) (by omega)
      · by_cases hsplit : w < 3073
        · exact windowFn ps11 score11 (total ps11) score11_eq 2689 384 w ws11_7 (by omega) (by omega)
        · exact windowFn ps11 score11 (total ps11) score11_eq 3073 384 w ws11_8 (by omega) (by omega)
    · by_cases hsplit : w < 3841
      · exact windowFn ps11 score11 (total ps11) score11_eq 3457 384 w ws11_9 (by omega) (by omega)
      · by_cases hsplit : w < 4225
        · exact windowFn ps11 score11 (total ps11) score11_eq 3841 384 w ws11_10 (by omega) (by omega)
        · exact windowFn ps11 score11 (total ps11) score11_eq 4225 382 w ws11_11 (by omega) (by omega)

private theorem group11 {M : Nat} (hlo : 456 ≤ M) (hhi : M ≤ 460) : Target M := by
  have hpieces : checkPieces 450 17 ps11 = true := by decide +kernel
  refine assemble (W := 4606) (by decide) (by decide +kernel) hpieces ?_ ?_ weights11 ?_
  · omega
  · omega
  · decide +kernel

private def ps12 : Pieces :=
  [(1001383, 1001851, 38478),
  (844587, 845464, 10954),
  (625289, 626047, 8654),
  (839105, 840145, 8777),
  (504675, 505039, 17809),
  (499218, 499710, 13025),
  (1213046, 1213996, 35160),
  (833622, 834826, 6977),
  (492788, 493132, 62727),
  (1009061, 1009334, 54907),
  (93696, 95262, 10164),
  (496017, 496437, 71419),
  (99191, 100569, 6791),
  (613287, 613746, 21528),
  (621299, 621983, 27008),
  (610683, 611066, 30084),
  (132158, 132417, 64880),
  (850070, 850783, 18678),
  (851938, 852597, 23765),
  (1218366, 1219491, 8993),
  (842739, 843669, 15046),
  (821177, 822079, 15915),
  (1202408, 1203007, 40750),
  (77213, 79338, 20908),
  (618618, 619228, 23070),
  (1215779, 1216816, 27151),
  (88202, 89954, 17291),
  (848210, 848977, 20259),
  (617302, 617874, 51353)]

private def score12 (w : Nat) : Nat :=
  Nat.add (share w 1001383 1001851 38478) (Nat.add (share w 844587 845464 10954) (Nat.add (share w 625289 626047 8654) (Nat.add (share w 839105 840145 8777) (Nat.add (share w 504675 505039 17809) (Nat.add (share w 499218 499710 13025) (Nat.add (share w 1213046 1213996 35160) (Nat.add (share w 833622 834826 6977) (Nat.add (share w 492788 493132 62727) (Nat.add (share w 1009061 1009334 54907) (Nat.add (share w 93696 95262 10164) (Nat.add (share w 496017 496437 71419) (Nat.add (share w 99191 100569 6791) (Nat.add (share w 613287 613746 21528) (Nat.add (share w 621299 621983 27008) (Nat.add (share w 610683 611066 30084) (Nat.add (share w 132158 132417 64880) (Nat.add (share w 850070 850783 18678) (Nat.add (share w 851938 852597 23765) (Nat.add (share w 1218366 1219491 8993) (Nat.add (share w 842739 843669 15046) (Nat.add (share w 821177 822079 15915) (Nat.add (share w 1202408 1203007 40750) (Nat.add (share w 77213 79338 20908) (Nat.add (share w 618618 619228 23070) (Nat.add (share w 1215779 1216816 27151) (Nat.add (share w 88202 89954 17291) (Nat.add (share w 848210 848977 20259) (Nat.add (share w 617302 617874 51353) (0)))))))))))))))))))))))))))))
private theorem score12_eq (w : Nat) : score12 w = partialSum w ps12 := rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws12_0 : testFn score12 (19999 * 19 * total ps12) 1 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws12_1 : testFn score12 (19999 * 19 * total ps12) 385 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws12_2 : testFn score12 (19999 * 19 * total ps12) 769 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws12_3 : testFn score12 (19999 * 19 * total ps12) 1153 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws12_4 : testFn score12 (19999 * 19 * total ps12) 1537 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws12_5 : testFn score12 (19999 * 19 * total ps12) 1921 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws12_6 : testFn score12 (19999 * 19 * total ps12) 2305 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws12_7 : testFn score12 (19999 * 19 * total ps12) 2689 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws12_8 : testFn score12 (19999 * 19 * total ps12) 3073 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws12_9 : testFn score12 (19999 * 19 * total ps12) 3457 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws12_10 : testFn score12 (19999 * 19 * total ps12) 3841 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws12_11 : testFn score12 (19999 * 19 * total ps12) 4225 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws12_12 : testFn score12 (19999 * 19 * total ps12) 4609 133 = true := by
  decide +kernel

private theorem weights12 (w : Nat) (hw₁ : 1 ≤ w) (hw₂ : w < 1 + 4741) :
    100000 * partialSum w ps12 ≤ 19999 * (19 * w * total ps12) := by
  by_cases hsplit : w < 2305
  · by_cases hsplit : w < 1153
    · by_cases hsplit : w < 385
      · exact windowFn ps12 score12 (total ps12) score12_eq 1 384 w ws12_0 (by omega) (by omega)
      · by_cases hsplit : w < 769
        · exact windowFn ps12 score12 (total ps12) score12_eq 385 384 w ws12_1 (by omega) (by omega)
        · exact windowFn ps12 score12 (total ps12) score12_eq 769 384 w ws12_2 (by omega) (by omega)
    · by_cases hsplit : w < 1537
      · exact windowFn ps12 score12 (total ps12) score12_eq 1153 384 w ws12_3 (by omega) (by omega)
      · by_cases hsplit : w < 1921
        · exact windowFn ps12 score12 (total ps12) score12_eq 1537 384 w ws12_4 (by omega) (by omega)
        · exact windowFn ps12 score12 (total ps12) score12_eq 1921 384 w ws12_5 (by omega) (by omega)
  · by_cases hsplit : w < 3457
    · by_cases hsplit : w < 2689
      · exact windowFn ps12 score12 (total ps12) score12_eq 2305 384 w ws12_6 (by omega) (by omega)
      · by_cases hsplit : w < 3073
        · exact windowFn ps12 score12 (total ps12) score12_eq 2689 384 w ws12_7 (by omega) (by omega)
        · exact windowFn ps12 score12 (total ps12) score12_eq 3073 384 w ws12_8 (by omega) (by omega)
    · by_cases hsplit : w < 4225
      · by_cases hsplit : w < 3841
        · exact windowFn ps12 score12 (total ps12) score12_eq 3457 384 w ws12_9 (by omega) (by omega)
        · exact windowFn ps12 score12 (total ps12) score12_eq 3841 384 w ws12_10 (by omega) (by omega)
      · by_cases hsplit : w < 4609
        · exact windowFn ps12 score12 (total ps12) score12_eq 4225 384 w ws12_11 (by omega) (by omega)
        · exact windowFn ps12 score12 (total ps12) score12_eq 4609 133 w ws12_12 (by omega) (by omega)

private theorem group12 {M : Nat} (hlo : 461 ≤ M) (hhi : M ≤ 465) : Target M := by
  have hpieces : checkPieces 455 17 ps12 = true := by decide +kernel
  refine assemble (W := 4741) (by decide) (by decide +kernel) hpieces ?_ ?_ weights12 ?_
  · omega
  · omega
  · decide +kernel

private def ps13 : Pieces :=
  [(1004604, 1004986, 28437),
  (637434, 637908, 14483),
  (627991, 628685, 27729),
  (849852, 850563, 14043),
  (993936, 994279, 35516),
  (1010004, 1010249, 32513),
  (990745, 991095, 50908),
  (992924, 993236, 46598),
  (502445, 502899, 6179),
  (70939, 73252, 15030),
  (632034, 632633, 34517),
  (609521, 609867, 38589),
  (824857, 825800, 13064),
  (831856, 833048, 10625),
  (1210804, 1211670, 18421),
  (76373, 78505, 10032),
  (995014, 995386, 27682),
  (612092, 612512, 11879),
  (92678, 94261, 15242),
  (1213512, 1214465, 13680),
  (103547, 104765, 16189),
  (810804, 811403, 27329),
  (626635, 627359, 35672),
  (416952, 417269, 29242),
  (507844, 508195, 37376),
  (495014, 495406, 26560),
  (1216067, 1217105, 32216),
  (848113, 848878, 8847),
  (1224016, 1225311, 6987),
  (816067, 816814, 28010),
  (1205541, 1206235, 41099),
  (817789, 818586, 26312)]

private def score13 (w : Nat) : Nat :=
  Nat.add (share w 1004604 1004986 28437) (Nat.add (share w 637434 637908 14483) (Nat.add (share w 627991 628685 27729) (Nat.add (share w 849852 850563 14043) (Nat.add (share w 993936 994279 35516) (Nat.add (share w 1010004 1010249 32513) (Nat.add (share w 990745 991095 50908) (Nat.add (share w 992924 993236 46598) (Nat.add (share w 502445 502899 6179) (Nat.add (share w 70939 73252 15030) (Nat.add (share w 632034 632633 34517) (Nat.add (share w 609521 609867 38589) (Nat.add (share w 824857 825800 13064) (Nat.add (share w 831856 833048 10625) (Nat.add (share w 1210804 1211670 18421) (Nat.add (share w 76373 78505 10032) (Nat.add (share w 995014 995386 27682) (Nat.add (share w 612092 612512 11879) (Nat.add (share w 92678 94261 15242) (Nat.add (share w 1213512 1214465 13680) (Nat.add (share w 103547 104765 16189) (Nat.add (share w 810804 811403 27329) (Nat.add (share w 626635 627359 35672) (Nat.add (share w 416952 417269 29242) (Nat.add (share w 507844 508195 37376) (Nat.add (share w 495014 495406 26560) (Nat.add (share w 1216067 1217105 32216) (Nat.add (share w 848113 848878 8847) (Nat.add (share w 1224016 1225311 6987) (Nat.add (share w 816067 816814 28010) (Nat.add (share w 1205541 1206235 41099) (Nat.add (share w 817789 818586 26312) (0))))))))))))))))))))))))))))))))
private theorem score13_eq (w : Nat) : score13 w = partialSum w ps13 := rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws13_0 : testFn score13 (19999 * 19 * total ps13) 1 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws13_1 : testFn score13 (19999 * 19 * total ps13) 385 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws13_2 : testFn score13 (19999 * 19 * total ps13) 769 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws13_3 : testFn score13 (19999 * 19 * total ps13) 1153 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws13_4 : testFn score13 (19999 * 19 * total ps13) 1537 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws13_5 : testFn score13 (19999 * 19 * total ps13) 1921 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws13_6 : testFn score13 (19999 * 19 * total ps13) 2305 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws13_7 : testFn score13 (19999 * 19 * total ps13) 2689 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws13_8 : testFn score13 (19999 * 19 * total ps13) 3073 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws13_9 : testFn score13 (19999 * 19 * total ps13) 3457 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws13_10 : testFn score13 (19999 * 19 * total ps13) 3841 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws13_11 : testFn score13 (19999 * 19 * total ps13) 4225 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws13_12 : testFn score13 (19999 * 19 * total ps13) 4609 186 = true := by
  decide +kernel

private theorem weights13 (w : Nat) (hw₁ : 1 ≤ w) (hw₂ : w < 1 + 4794) :
    100000 * partialSum w ps13 ≤ 19999 * (19 * w * total ps13) := by
  by_cases hsplit : w < 2305
  · by_cases hsplit : w < 1153
    · by_cases hsplit : w < 385
      · exact windowFn ps13 score13 (total ps13) score13_eq 1 384 w ws13_0 (by omega) (by omega)
      · by_cases hsplit : w < 769
        · exact windowFn ps13 score13 (total ps13) score13_eq 385 384 w ws13_1 (by omega) (by omega)
        · exact windowFn ps13 score13 (total ps13) score13_eq 769 384 w ws13_2 (by omega) (by omega)
    · by_cases hsplit : w < 1537
      · exact windowFn ps13 score13 (total ps13) score13_eq 1153 384 w ws13_3 (by omega) (by omega)
      · by_cases hsplit : w < 1921
        · exact windowFn ps13 score13 (total ps13) score13_eq 1537 384 w ws13_4 (by omega) (by omega)
        · exact windowFn ps13 score13 (total ps13) score13_eq 1921 384 w ws13_5 (by omega) (by omega)
  · by_cases hsplit : w < 3457
    · by_cases hsplit : w < 2689
      · exact windowFn ps13 score13 (total ps13) score13_eq 2305 384 w ws13_6 (by omega) (by omega)
      · by_cases hsplit : w < 3073
        · exact windowFn ps13 score13 (total ps13) score13_eq 2689 384 w ws13_7 (by omega) (by omega)
        · exact windowFn ps13 score13 (total ps13) score13_eq 3073 384 w ws13_8 (by omega) (by omega)
    · by_cases hsplit : w < 4225
      · by_cases hsplit : w < 3841
        · exact windowFn ps13 score13 (total ps13) score13_eq 3457 384 w ws13_9 (by omega) (by omega)
        · exact windowFn ps13 score13 (total ps13) score13_eq 3841 384 w ws13_10 (by omega) (by omega)
      · by_cases hsplit : w < 4609
        · exact windowFn ps13 score13 (total ps13) score13_eq 4225 384 w ws13_11 (by omega) (by omega)
        · exact windowFn ps13 score13 (total ps13) score13_eq 4609 186 w ws13_12 (by omega) (by omega)

private theorem group13 {M : Nat} (hlo : 466 ≤ M) (hhi : M ≤ 470) : Target M := by
  have hpieces : checkPieces 460 17 ps13 = true := by decide +kernel
  refine assemble (W := 4794) (by decide) (by decide +kernel) hpieces ?_ ?_ weights13 ?_
  · omega
  · omega
  · decide +kernel

private def ps14 : Pieces :=
  [(835400, 836524, 17207),
  (804033, 804438, 3302),
  (1208608, 1209394, 34972),
  (812775, 813422, 29541),
  (497138, 497576, 13016),
  (622661, 623372, 5590),
  (633330, 633822, 28038),
  (1211293, 1212163, 26712),
  (492939, 493279, 41723),
  (823191, 824129, 26690),
  (819691, 820533, 18731),
  (502418, 502868, 32953),
  (500283, 500769, 37240),
  (612200, 612620, 26256),
  (504575, 504934, 17435),
  (625282, 626030, 23649),
  (613580, 614035, 49897),
  (107810, 108874, 13443),
  (1004555, 1004934, 24178),
  (356670, 356862, 51483),
  (489858, 490124, 29742),
  (821480, 822297, 12931),
  (842558, 843475, 9637),
  (86305, 88084, 29417),
  (102434, 103676, 26863),
  (1213816, 1214770, 29609),
  (637327, 637800, 20520),
  (1203400, 1204018, 18201),
  (990842, 991190, 32844),
  (621361, 622035, 16807),
  (1226885, 1228258, 7121),
  (506678, 507046, 33757)]

private def score14 (w : Nat) : Nat :=
  Nat.add (share w 835400 836524 17207) (Nat.add (share w 804033 804438 3302) (Nat.add (share w 1208608 1209394 34972) (Nat.add (share w 812775 813422 29541) (Nat.add (share w 497138 497576 13016) (Nat.add (share w 622661 623372 5590) (Nat.add (share w 633330 633822 28038) (Nat.add (share w 1211293 1212163 26712) (Nat.add (share w 492939 493279 41723) (Nat.add (share w 823191 824129 26690) (Nat.add (share w 819691 820533 18731) (Nat.add (share w 502418 502868 32953) (Nat.add (share w 500283 500769 37240) (Nat.add (share w 612200 612620 26256) (Nat.add (share w 504575 504934 17435) (Nat.add (share w 625282 626030 23649) (Nat.add (share w 613580 614035 49897) (Nat.add (share w 107810 108874 13443) (Nat.add (share w 1004555 1004934 24178) (Nat.add (share w 356670 356862 51483) (Nat.add (share w 489858 490124 29742) (Nat.add (share w 821480 822297 12931) (Nat.add (share w 842558 843475 9637) (Nat.add (share w 86305 88084 29417) (Nat.add (share w 102434 103676 26863) (Nat.add (share w 1213816 1214770 29609) (Nat.add (share w 637327 637800 20520) (Nat.add (share w 1203400 1204018 18201) (Nat.add (share w 990842 991190 32844) (Nat.add (share w 621361 622035 16807) (Nat.add (share w 1226885 1228258 7121) (Nat.add (share w 506678 507046 33757) (0))))))))))))))))))))))))))))))))
private theorem score14_eq (w : Nat) : score14 w = partialSum w ps14 := rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws14_0 : testFn score14 (19999 * 19 * total ps14) 1 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws14_1 : testFn score14 (19999 * 19 * total ps14) 385 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws14_2 : testFn score14 (19999 * 19 * total ps14) 769 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws14_3 : testFn score14 (19999 * 19 * total ps14) 1153 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws14_4 : testFn score14 (19999 * 19 * total ps14) 1537 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws14_5 : testFn score14 (19999 * 19 * total ps14) 1921 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws14_6 : testFn score14 (19999 * 19 * total ps14) 2305 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws14_7 : testFn score14 (19999 * 19 * total ps14) 2689 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws14_8 : testFn score14 (19999 * 19 * total ps14) 3073 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws14_9 : testFn score14 (19999 * 19 * total ps14) 3457 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws14_10 : testFn score14 (19999 * 19 * total ps14) 3841 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws14_11 : testFn score14 (19999 * 19 * total ps14) 4225 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws14_12 : testFn score14 (19999 * 19 * total ps14) 4609 239 = true := by
  decide +kernel

private theorem weights14 (w : Nat) (hw₁ : 1 ≤ w) (hw₂ : w < 1 + 4847) :
    100000 * partialSum w ps14 ≤ 19999 * (19 * w * total ps14) := by
  by_cases hsplit : w < 2305
  · by_cases hsplit : w < 1153
    · by_cases hsplit : w < 385
      · exact windowFn ps14 score14 (total ps14) score14_eq 1 384 w ws14_0 (by omega) (by omega)
      · by_cases hsplit : w < 769
        · exact windowFn ps14 score14 (total ps14) score14_eq 385 384 w ws14_1 (by omega) (by omega)
        · exact windowFn ps14 score14 (total ps14) score14_eq 769 384 w ws14_2 (by omega) (by omega)
    · by_cases hsplit : w < 1537
      · exact windowFn ps14 score14 (total ps14) score14_eq 1153 384 w ws14_3 (by omega) (by omega)
      · by_cases hsplit : w < 1921
        · exact windowFn ps14 score14 (total ps14) score14_eq 1537 384 w ws14_4 (by omega) (by omega)
        · exact windowFn ps14 score14 (total ps14) score14_eq 1921 384 w ws14_5 (by omega) (by omega)
  · by_cases hsplit : w < 3457
    · by_cases hsplit : w < 2689
      · exact windowFn ps14 score14 (total ps14) score14_eq 2305 384 w ws14_6 (by omega) (by omega)
      · by_cases hsplit : w < 3073
        · exact windowFn ps14 score14 (total ps14) score14_eq 2689 384 w ws14_7 (by omega) (by omega)
        · exact windowFn ps14 score14 (total ps14) score14_eq 3073 384 w ws14_8 (by omega) (by omega)
    · by_cases hsplit : w < 4225
      · by_cases hsplit : w < 3841
        · exact windowFn ps14 score14 (total ps14) score14_eq 3457 384 w ws14_9 (by omega) (by omega)
        · exact windowFn ps14 score14 (total ps14) score14_eq 3841 384 w ws14_10 (by omega) (by omega)
      · by_cases hsplit : w < 4609
        · exact windowFn ps14 score14 (total ps14) score14_eq 4225 384 w ws14_11 (by omega) (by omega)
        · exact windowFn ps14 score14 (total ps14) score14_eq 4609 239 w ws14_12 (by omega) (by omega)

private theorem group14 {M : Nat} (hlo : 471 ≤ M) (hhi : M ≤ 475) : Target M := by
  have hpieces : checkPieces 465 17 ps14 = true := by decide +kernel
  refine assemble (W := 4847) (by decide) (by decide +kernel) hpieces ?_ ?_ weights14 ?_
  · omega
  · omega
  · decide +kernel

private def ps15 : Pieces :=
  [(69429, 71745, 4942),
  (1006635, 1006959, 39510),
  (1211612, 1212486, 31180),
  (80068, 82033, 17921),
  (627940, 628594, 13529),
  (833613, 834780, 14688),
  (713816, 714009, 47867),
  (618828, 619424, 21217),
  (614942, 615431, 10507),
  (1203975, 1204603, 40110),
  (106663, 107753, 18471),
  (629243, 629893, 47588),
  (819859, 820695, 17124),
  (849537, 850244, 28583),
  (999238, 999720, 29956),
  (990937, 991283, 53208),
  (616215, 616741, 19516),
  (1209119, 1209911, 12542),
  (1216767, 1217805, 10504),
  (851344, 852000, 27620),
  (612411, 612829, 31783),
  (993070, 993379, 31731),
  (506607, 506973, 48420),
  (85387, 87177, 18551),
  (847737, 848494, 15572),
  (635872, 636373, 23025),
  (1214263, 1215219, 27953),
  (507678, 508025, 72537),
  (844229, 845089, 21429)]

private def score15 (w : Nat) : Nat :=
  Nat.add (share w 69429 71745 4942) (Nat.add (share w 1006635 1006959 39510) (Nat.add (share w 1211612 1212486 31180) (Nat.add (share w 80068 82033 17921) (Nat.add (share w 627940 628594 13529) (Nat.add (share w 833613 834780 14688) (Nat.add (share w 713816 714009 47867) (Nat.add (share w 618828 619424 21217) (Nat.add (share w 614942 615431 10507) (Nat.add (share w 1203975 1204603 40110) (Nat.add (share w 106663 107753 18471) (Nat.add (share w 629243 629893 47588) (Nat.add (share w 819859 820695 17124) (Nat.add (share w 849537 850244 28583) (Nat.add (share w 999238 999720 29956) (Nat.add (share w 990937 991283 53208) (Nat.add (share w 616215 616741 19516) (Nat.add (share w 1209119 1209911 12542) (Nat.add (share w 1216767 1217805 10504) (Nat.add (share w 851344 852000 27620) (Nat.add (share w 612411 612829 31783) (Nat.add (share w 993070 993379 31731) (Nat.add (share w 506607 506973 48420) (Nat.add (share w 85387 87177 18551) (Nat.add (share w 847737 848494 15572) (Nat.add (share w 635872 636373 23025) (Nat.add (share w 1214263 1215219 27953) (Nat.add (share w 507678 508025 72537) (Nat.add (share w 844229 845089 21429) (0)))))))))))))))))))))))))))))
private theorem score15_eq (w : Nat) : score15 w = partialSum w ps15 := rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws15_0 : testFn score15 (19999 * 19 * total ps15) 1 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws15_1 : testFn score15 (19999 * 19 * total ps15) 385 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws15_2 : testFn score15 (19999 * 19 * total ps15) 769 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws15_3 : testFn score15 (19999 * 19 * total ps15) 1153 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws15_4 : testFn score15 (19999 * 19 * total ps15) 1537 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws15_5 : testFn score15 (19999 * 19 * total ps15) 1921 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws15_6 : testFn score15 (19999 * 19 * total ps15) 2305 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws15_7 : testFn score15 (19999 * 19 * total ps15) 2689 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws15_8 : testFn score15 (19999 * 19 * total ps15) 3073 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws15_9 : testFn score15 (19999 * 19 * total ps15) 3457 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws15_10 : testFn score15 (19999 * 19 * total ps15) 3841 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws15_11 : testFn score15 (19999 * 19 * total ps15) 4225 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws15_12 : testFn score15 (19999 * 19 * total ps15) 4609 287 = true := by
  decide +kernel

private theorem weights15 (w : Nat) (hw₁ : 1 ≤ w) (hw₂ : w < 1 + 4895) :
    100000 * partialSum w ps15 ≤ 19999 * (19 * w * total ps15) := by
  by_cases hsplit : w < 2305
  · by_cases hsplit : w < 1153
    · by_cases hsplit : w < 385
      · exact windowFn ps15 score15 (total ps15) score15_eq 1 384 w ws15_0 (by omega) (by omega)
      · by_cases hsplit : w < 769
        · exact windowFn ps15 score15 (total ps15) score15_eq 385 384 w ws15_1 (by omega) (by omega)
        · exact windowFn ps15 score15 (total ps15) score15_eq 769 384 w ws15_2 (by omega) (by omega)
    · by_cases hsplit : w < 1537
      · exact windowFn ps15 score15 (total ps15) score15_eq 1153 384 w ws15_3 (by omega) (by omega)
      · by_cases hsplit : w < 1921
        · exact windowFn ps15 score15 (total ps15) score15_eq 1537 384 w ws15_4 (by omega) (by omega)
        · exact windowFn ps15 score15 (total ps15) score15_eq 1921 384 w ws15_5 (by omega) (by omega)
  · by_cases hsplit : w < 3457
    · by_cases hsplit : w < 2689
      · exact windowFn ps15 score15 (total ps15) score15_eq 2305 384 w ws15_6 (by omega) (by omega)
      · by_cases hsplit : w < 3073
        · exact windowFn ps15 score15 (total ps15) score15_eq 2689 384 w ws15_7 (by omega) (by omega)
        · exact windowFn ps15 score15 (total ps15) score15_eq 3073 384 w ws15_8 (by omega) (by omega)
    · by_cases hsplit : w < 4225
      · by_cases hsplit : w < 3841
        · exact windowFn ps15 score15 (total ps15) score15_eq 3457 384 w ws15_9 (by omega) (by omega)
        · exact windowFn ps15 score15 (total ps15) score15_eq 3841 384 w ws15_10 (by omega) (by omega)
      · by_cases hsplit : w < 4609
        · exact windowFn ps15 score15 (total ps15) score15_eq 4225 384 w ws15_11 (by omega) (by omega)
        · exact windowFn ps15 score15 (total ps15) score15_eq 4609 287 w ws15_12 (by omega) (by omega)

private theorem group15 {M : Nat} (hlo : 476 ≤ M) (hhi : M ≤ 480) : Target M := by
  have hpieces : checkPieces 470 17 ps15 = true := by decide +kernel
  refine assemble (W := 4895) (by decide) (by decide +kernel) hpieces ?_ ?_ weights15 ?_
  · omega
  · omega
  · decide +kernel

private def ps16 : Pieces :=
  [(110804, 111748, 10856),
  (617616, 618172, 30798),
  (1008680, 1008951, 61632),
  (612514, 612931, 26015),
  (999246, 999722, 21221),
  (845865, 846670, 18331),
  (823378, 824303, 18337),
  (89751, 91381, 13377),
  (1201898, 1202454, 37871),
  (1214555, 1215512, 20665),
  (825116, 826038, 14786),
  (991030, 991374, 48746),
  (996164, 996593, 22966),
  (1209453, 1210249, 37897),
  (95014, 96473, 14220),
  (500278, 500753, 30095),
  (84488, 86290, 19542),
  (830207, 831301, 8046),
  (1219657, 1220775, 11038),
  (1002363, 1002787, 51262),
  (620147, 620775, 30528),
  (818265, 819051, 22443),
  (68699, 71015, 5176),
  (820024, 820775, 26015),
  (131856, 132114, 119823),
  (506538, 506902, 24181),
  (623991, 624723, 32589),
  (1217173, 1218210, 16068),
  (847646, 848401, 11484)]

private def score16 (w : Nat) : Nat :=
  Nat.add (share w 110804 111748 10856) (Nat.add (share w 617616 618172 30798) (Nat.add (share w 1008680 1008951 61632) (Nat.add (share w 612514 612931 26015) (Nat.add (share w 999246 999722 21221) (Nat.add (share w 845865 846670 18331) (Nat.add (share w 823378 824303 18337) (Nat.add (share w 89751 91381 13377) (Nat.add (share w 1201898 1202454 37871) (Nat.add (share w 1214555 1215512 20665) (Nat.add (share w 825116 826038 14786) (Nat.add (share w 991030 991374 48746) (Nat.add (share w 996164 996593 22966) (Nat.add (share w 1209453 1210249 37897) (Nat.add (share w 95014 96473 14220) (Nat.add (share w 500278 500753 30095) (Nat.add (share w 84488 86290 19542) (Nat.add (share w 830207 831301 8046) (Nat.add (share w 1219657 1220775 11038) (Nat.add (share w 1002363 1002787 51262) (Nat.add (share w 620147 620775 30528) (Nat.add (share w 818265 819051 22443) (Nat.add (share w 68699 71015 5176) (Nat.add (share w 820024 820775 26015) (Nat.add (share w 131856 132114 119823) (Nat.add (share w 506538 506902 24181) (Nat.add (share w 623991 624723 32589) (Nat.add (share w 1217173 1218210 16068) (Nat.add (share w 847646 848401 11484) (0)))))))))))))))))))))))))))))
private theorem score16_eq (w : Nat) : score16 w = partialSum w ps16 := rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws16_0 : testFn score16 (19999 * 19 * total ps16) 1 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws16_1 : testFn score16 (19999 * 19 * total ps16) 385 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws16_2 : testFn score16 (19999 * 19 * total ps16) 769 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws16_3 : testFn score16 (19999 * 19 * total ps16) 1153 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws16_4 : testFn score16 (19999 * 19 * total ps16) 1537 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws16_5 : testFn score16 (19999 * 19 * total ps16) 1921 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws16_6 : testFn score16 (19999 * 19 * total ps16) 2305 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws16_7 : testFn score16 (19999 * 19 * total ps16) 2689 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws16_8 : testFn score16 (19999 * 19 * total ps16) 3073 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws16_9 : testFn score16 (19999 * 19 * total ps16) 3457 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws16_10 : testFn score16 (19999 * 19 * total ps16) 3841 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws16_11 : testFn score16 (19999 * 19 * total ps16) 4225 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws16_12 : testFn score16 (19999 * 19 * total ps16) 4609 339 = true := by
  decide +kernel

private theorem weights16 (w : Nat) (hw₁ : 1 ≤ w) (hw₂ : w < 1 + 4947) :
    100000 * partialSum w ps16 ≤ 19999 * (19 * w * total ps16) := by
  by_cases hsplit : w < 2305
  · by_cases hsplit : w < 1153
    · by_cases hsplit : w < 385
      · exact windowFn ps16 score16 (total ps16) score16_eq 1 384 w ws16_0 (by omega) (by omega)
      · by_cases hsplit : w < 769
        · exact windowFn ps16 score16 (total ps16) score16_eq 385 384 w ws16_1 (by omega) (by omega)
        · exact windowFn ps16 score16 (total ps16) score16_eq 769 384 w ws16_2 (by omega) (by omega)
    · by_cases hsplit : w < 1537
      · exact windowFn ps16 score16 (total ps16) score16_eq 1153 384 w ws16_3 (by omega) (by omega)
      · by_cases hsplit : w < 1921
        · exact windowFn ps16 score16 (total ps16) score16_eq 1537 384 w ws16_4 (by omega) (by omega)
        · exact windowFn ps16 score16 (total ps16) score16_eq 1921 384 w ws16_5 (by omega) (by omega)
  · by_cases hsplit : w < 3457
    · by_cases hsplit : w < 2689
      · exact windowFn ps16 score16 (total ps16) score16_eq 2305 384 w ws16_6 (by omega) (by omega)
      · by_cases hsplit : w < 3073
        · exact windowFn ps16 score16 (total ps16) score16_eq 2689 384 w ws16_7 (by omega) (by omega)
        · exact windowFn ps16 score16 (total ps16) score16_eq 3073 384 w ws16_8 (by omega) (by omega)
    · by_cases hsplit : w < 4225
      · by_cases hsplit : w < 3841
        · exact windowFn ps16 score16 (total ps16) score16_eq 3457 384 w ws16_9 (by omega) (by omega)
        · exact windowFn ps16 score16 (total ps16) score16_eq 3841 384 w ws16_10 (by omega) (by omega)
      · by_cases hsplit : w < 4609
        · exact windowFn ps16 score16 (total ps16) score16_eq 4225 384 w ws16_11 (by omega) (by omega)
        · exact windowFn ps16 score16 (total ps16) score16_eq 4609 339 w ws16_12 (by omega) (by omega)

private theorem group16 {M : Nat} (hlo : 481 ≤ M) (hhi : M ≤ 485) : Target M := by
  have hpieces : checkPieces 475 17 ps16 = true := by decide +kernel
  refine assemble (W := 4947) (by decide) (by decide +kernel) hpieces ?_ ?_ weights16 ?_
  · omega
  · omega
  · decide +kernel

private def ps17 : Pieces :=
  [(845709, 846508, 25986),
  (1222489, 1223684, 3314),
  (504432, 504784, 13072),
  (621478, 622133, 28152),
  (88816, 90460, 18976),
  (842270, 843168, 29460),
  (627867, 628536, 34595),
  (1209943, 1210745, 33301),
  (850896, 851549, 31186),
  (492154, 492465, 41133),
  (416089, 416392, 15980),
  (849233, 849936, 12354),
  (1214984, 1215942, 23363),
  (1008590, 1008860, 31050),
  (808347, 808855, 27998),
  (506471, 506832, 54792),
  (1004414, 1004784, 53981),
  (94025, 95500, 13278),
  (104441, 105581, 11625),
  (991122, 991463, 58251),
  (1212388, 1213267, 22473),
  (500275, 500745, 21953),
  (1207337, 1208059, 23556),
  (638240, 638678, 29662),
  (491158, 491446, 14890),
  (636919, 637385, 49562),
  (1202287, 1202850, 18098),
  (67983, 70299, 15529),
  (837072, 838118, 9092),
  (625275, 625996, 24423)]

private def score17 (w : Nat) : Nat :=
  Nat.add (share w 845709 846508 25986) (Nat.add (share w 1222489 1223684 3314) (Nat.add (share w 504432 504784 13072) (Nat.add (share w 621478 622133 28152) (Nat.add (share w 88816 90460 18976) (Nat.add (share w 842270 843168 29460) (Nat.add (share w 627867 628536 34595) (Nat.add (share w 1209943 1210745 33301) (Nat.add (share w 850896 851549 31186) (Nat.add (share w 492154 492465 41133) (Nat.add (share w 416089 416392 15980) (Nat.add (share w 849233 849936 12354) (Nat.add (share w 1214984 1215942 23363) (Nat.add (share w 1008590 1008860 31050) (Nat.add (share w 808347 808855 27998) (Nat.add (share w 506471 506832 54792) (Nat.add (share w 1004414 1004784 53981) (Nat.add (share w 94025 95500 13278) (Nat.add (share w 104441 105581 11625) (Nat.add (share w 991122 991463 58251) (Nat.add (share w 1212388 1213267 22473) (Nat.add (share w 500275 500745 21953) (Nat.add (share w 1207337 1208059 23556) (Nat.add (share w 638240 638678 29662) (Nat.add (share w 491158 491446 14890) (Nat.add (share w 636919 637385 49562) (Nat.add (share w 1202287 1202850 18098) (Nat.add (share w 67983 70299 15529) (Nat.add (share w 837072 838118 9092) (Nat.add (share w 625275 625996 24423) (0))))))))))))))))))))))))))))))
private theorem score17_eq (w : Nat) : score17 w = partialSum w ps17 := rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws17_0 : testFn score17 (19999 * 19 * total ps17) 1 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws17_1 : testFn score17 (19999 * 19 * total ps17) 385 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws17_2 : testFn score17 (19999 * 19 * total ps17) 769 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws17_3 : testFn score17 (19999 * 19 * total ps17) 1153 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws17_4 : testFn score17 (19999 * 19 * total ps17) 1537 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws17_5 : testFn score17 (19999 * 19 * total ps17) 1921 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws17_6 : testFn score17 (19999 * 19 * total ps17) 2305 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws17_7 : testFn score17 (19999 * 19 * total ps17) 2689 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws17_8 : testFn score17 (19999 * 19 * total ps17) 3073 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws17_9 : testFn score17 (19999 * 19 * total ps17) 3457 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws17_10 : testFn score17 (19999 * 19 * total ps17) 3841 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws17_11 : testFn score17 (19999 * 19 * total ps17) 4225 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws17_12 : testFn score17 (19999 * 19 * total ps17) 4609 248 = true := by
  decide +kernel

private theorem weights17 (w : Nat) (hw₁ : 1 ≤ w) (hw₂ : w < 1 + 4856) :
    100000 * partialSum w ps17 ≤ 19999 * (19 * w * total ps17) := by
  by_cases hsplit : w < 2305
  · by_cases hsplit : w < 1153
    · by_cases hsplit : w < 385
      · exact windowFn ps17 score17 (total ps17) score17_eq 1 384 w ws17_0 (by omega) (by omega)
      · by_cases hsplit : w < 769
        · exact windowFn ps17 score17 (total ps17) score17_eq 385 384 w ws17_1 (by omega) (by omega)
        · exact windowFn ps17 score17 (total ps17) score17_eq 769 384 w ws17_2 (by omega) (by omega)
    · by_cases hsplit : w < 1537
      · exact windowFn ps17 score17 (total ps17) score17_eq 1153 384 w ws17_3 (by omega) (by omega)
      · by_cases hsplit : w < 1921
        · exact windowFn ps17 score17 (total ps17) score17_eq 1537 384 w ws17_4 (by omega) (by omega)
        · exact windowFn ps17 score17 (total ps17) score17_eq 1921 384 w ws17_5 (by omega) (by omega)
  · by_cases hsplit : w < 3457
    · by_cases hsplit : w < 2689
      · exact windowFn ps17 score17 (total ps17) score17_eq 2305 384 w ws17_6 (by omega) (by omega)
      · by_cases hsplit : w < 3073
        · exact windowFn ps17 score17 (total ps17) score17_eq 2689 384 w ws17_7 (by omega) (by omega)
        · exact windowFn ps17 score17 (total ps17) score17_eq 3073 384 w ws17_8 (by omega) (by omega)
    · by_cases hsplit : w < 4225
      · by_cases hsplit : w < 3841
        · exact windowFn ps17 score17 (total ps17) score17_eq 3457 384 w ws17_9 (by omega) (by omega)
        · exact windowFn ps17 score17 (total ps17) score17_eq 3841 384 w ws17_10 (by omega) (by omega)
      · by_cases hsplit : w < 4609
        · exact windowFn ps17 score17 (total ps17) score17_eq 4225 384 w ws17_11 (by omega) (by omega)
        · exact windowFn ps17 score17 (total ps17) score17_eq 4609 248 w ws17_12 (by omega) (by omega)

private theorem group17 {M : Nat} (hlo : 486 ≤ M) (hhi : M ≤ 490) : Target M := by
  have hpieces : checkPieces 480 17 ps17 = true := by decide +kernel
  refine assemble (W := 4856) (by decide) (by decide +kernel) hpieces ?_ ?_ weights17 ?_
  · omega
  · omega
  · decide +kernel

private def ps18 : Pieces :=
  [(1210264, 1211068, 12266),
  (1212838, 1213721, 24208),
  (810264, 810818, 24988),
  (87901, 89557, 13408),
  (991211, 991550, 57224),
  (624016, 624730, 29223),
  (615264, 615746, 24569),
  (821907, 822774, 26297),
  (493223, 493556, 31478),
  (627843, 628479, 32164),
  (1225264, 1226532, 12916),
  (1207848, 1208576, 41957),
  (98210, 99537, 19982),
  (1215264, 1216223, 22775),
  (631688, 632265, 33934),
  (1003358, 1003751, 37521),
  (847293, 848040, 26748),
  (511517, 511783, 58980),
  (495264, 495640, 11413),
  (999261, 999728, 52445),
  (77591, 79577, 8815),
  (93055, 94547, 22636),
  (818626, 819316, 14570),
  (845633, 846429, 24932),
  (833605, 834736, 11917),
  (134292, 134467, 95118),
  (636821, 637285, 23446),
  (1002315, 1002731, 26205)]

private def score18 (w : Nat) : Nat :=
  Nat.add (share w 1210264 1211068 12266) (Nat.add (share w 1212838 1213721 24208) (Nat.add (share w 810264 810818 24988) (Nat.add (share w 87901 89557 13408) (Nat.add (share w 991211 991550 57224) (Nat.add (share w 624016 624730 29223) (Nat.add (share w 615264 615746 24569) (Nat.add (share w 821907 822774 26297) (Nat.add (share w 493223 493556 31478) (Nat.add (share w 627843 628479 32164) (Nat.add (share w 1225264 1226532 12916) (Nat.add (share w 1207848 1208576 41957) (Nat.add (share w 98210 99537 19982) (Nat.add (share w 1215264 1216223 22775) (Nat.add (share w 631688 632265 33934) (Nat.add (share w 1003358 1003751 37521) (Nat.add (share w 847293 848040 26748) (Nat.add (share w 511517 511783 58980) (Nat.add (share w 495264 495640 11413) (Nat.add (share w 999261 999728 52445) (Nat.add (share w 77591 79577 8815) (Nat.add (share w 93055 94547 22636) (Nat.add (share w 818626 819316 14570) (Nat.add (share w 845633 846429 24932) (Nat.add (share w 833605 834736 11917) (Nat.add (share w 134292 134467 95118) (Nat.add (share w 636821 637285 23446) (Nat.add (share w 1002315 1002731 26205) (0))))))))))))))))))))))))))))
private theorem score18_eq (w : Nat) : score18 w = partialSum w ps18 := rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws18_0 : testFn score18 (19999 * 19 * total ps18) 1 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws18_1 : testFn score18 (19999 * 19 * total ps18) 385 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws18_2 : testFn score18 (19999 * 19 * total ps18) 769 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws18_3 : testFn score18 (19999 * 19 * total ps18) 1153 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws18_4 : testFn score18 (19999 * 19 * total ps18) 1537 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws18_5 : testFn score18 (19999 * 19 * total ps18) 1921 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws18_6 : testFn score18 (19999 * 19 * total ps18) 2305 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws18_7 : testFn score18 (19999 * 19 * total ps18) 2689 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws18_8 : testFn score18 (19999 * 19 * total ps18) 3073 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws18_9 : testFn score18 (19999 * 19 * total ps18) 3457 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws18_10 : testFn score18 (19999 * 19 * total ps18) 3841 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws18_11 : testFn score18 (19999 * 19 * total ps18) 4225 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws18_12 : testFn score18 (19999 * 19 * total ps18) 4609 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws18_13 : testFn score18 (19999 * 19 * total ps18) 4993 54 = true := by
  decide +kernel

private theorem weights18 (w : Nat) (hw₁ : 1 ≤ w) (hw₂ : w < 1 + 5046) :
    100000 * partialSum w ps18 ≤ 19999 * (19 * w * total ps18) := by
  by_cases hsplit : w < 2689
  · by_cases hsplit : w < 1153
    · by_cases hsplit : w < 385
      · exact windowFn ps18 score18 (total ps18) score18_eq 1 384 w ws18_0 (by omega) (by omega)
      · by_cases hsplit : w < 769
        · exact windowFn ps18 score18 (total ps18) score18_eq 385 384 w ws18_1 (by omega) (by omega)
        · exact windowFn ps18 score18 (total ps18) score18_eq 769 384 w ws18_2 (by omega) (by omega)
    · by_cases hsplit : w < 1921
      · by_cases hsplit : w < 1537
        · exact windowFn ps18 score18 (total ps18) score18_eq 1153 384 w ws18_3 (by omega) (by omega)
        · exact windowFn ps18 score18 (total ps18) score18_eq 1537 384 w ws18_4 (by omega) (by omega)
      · by_cases hsplit : w < 2305
        · exact windowFn ps18 score18 (total ps18) score18_eq 1921 384 w ws18_5 (by omega) (by omega)
        · exact windowFn ps18 score18 (total ps18) score18_eq 2305 384 w ws18_6 (by omega) (by omega)
  · by_cases hsplit : w < 3841
    · by_cases hsplit : w < 3073
      · exact windowFn ps18 score18 (total ps18) score18_eq 2689 384 w ws18_7 (by omega) (by omega)
      · by_cases hsplit : w < 3457
        · exact windowFn ps18 score18 (total ps18) score18_eq 3073 384 w ws18_8 (by omega) (by omega)
        · exact windowFn ps18 score18 (total ps18) score18_eq 3457 384 w ws18_9 (by omega) (by omega)
    · by_cases hsplit : w < 4609
      · by_cases hsplit : w < 4225
        · exact windowFn ps18 score18 (total ps18) score18_eq 3841 384 w ws18_10 (by omega) (by omega)
        · exact windowFn ps18 score18 (total ps18) score18_eq 4225 384 w ws18_11 (by omega) (by omega)
      · by_cases hsplit : w < 4993
        · exact windowFn ps18 score18 (total ps18) score18_eq 4609 384 w ws18_12 (by omega) (by omega)
        · exact windowFn ps18 score18 (total ps18) score18_eq 4993 54 w ws18_13 (by omega) (by omega)

private theorem group18 {M : Nat} (hlo : 491 ≤ M) (hhi : M ≤ 495) : Target M := by
  have hpieces : checkPieces 485 17 ps18 = true := by decide +kernel
  refine assemble (W := 5046) (by decide) (by decide +kernel) hpieces ?_ ?_ weights18 ?_
  · omega
  · omega
  · decide +kernel

private def ps19 : Pieces :=
  [(1205794, 1206452, 37095),
  (611594, 611976, 26178),
  (507367, 507706, 31879),
  (843764, 844601, 23212),
  (92106, 93613, 18998),
  (81902, 83732, 9857),
  (820419, 821160, 19952),
  (132922, 133139, 98537),
  (499272, 499731, 33925),
  (615341, 615821, 11451),
  (850574, 851224, 8048),
  (495311, 495685, 19313),
  (71698, 73850, 15867),
  (634142, 634659, 17581),
  (996279, 996697, 21806),
  (1004324, 1004689, 24809),
  (1203231, 1203813, 22338),
  (501279, 501726, 28257),
  (87004, 88672, 11503),
  (842106, 842992, 19440),
  (493290, 493622, 32451),
  (632922, 633402, 41634),
  (818714, 819487, 18046),
  (991298, 991636, 50427),
  (845482, 846274, 37099),
  (1208182, 1208915, 17580),
  (620301, 620913, 32868),
  (629071, 629699, 22529),
  (511400, 511666, 29248),
  (1215676, 1216636, 29727),
  (1225557, 1226819, 16772)]

private def score19 (w : Nat) : Nat :=
  Nat.add (share w 1205794 1206452 37095) (Nat.add (share w 611594 611976 26178) (Nat.add (share w 507367 507706 31879) (Nat.add (share w 843764 844601 23212) (Nat.add (share w 92106 93613 18998) (Nat.add (share w 81902 83732 9857) (Nat.add (share w 820419 821160 19952) (Nat.add (share w 132922 133139 98537) (Nat.add (share w 499272 499731 33925) (Nat.add (share w 615341 615821 11451) (Nat.add (share w 850574 851224 8048) (Nat.add (share w 495311 495685 19313) (Nat.add (share w 71698 73850 15867) (Nat.add (share w 634142 634659 17581) (Nat.add (share w 996279 996697 21806) (Nat.add (share w 1004324 1004689 24809) (Nat.add (share w 1203231 1203813 22338) (Nat.add (share w 501279 501726 28257) (Nat.add (share w 87004 88672 11503) (Nat.add (share w 842106 842992 19440) (Nat.add (share w 493290 493622 32451) (Nat.add (share w 632922 633402 41634) (Nat.add (share w 818714 819487 18046) (Nat.add (share w 991298 991636 50427) (Nat.add (share w 845482 846274 37099) (Nat.add (share w 1208182 1208915 17580) (Nat.add (share w 620301 620913 32868) (Nat.add (share w 629071 629699 22529) (Nat.add (share w 511400 511666 29248) (Nat.add (share w 1215676 1216636 29727) (Nat.add (share w 1225557 1226819 16772) (0)))))))))))))))))))))))))))))))
private theorem score19_eq (w : Nat) : score19 w = partialSum w ps19 := rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws19_0 : testFn score19 (19999 * 19 * total ps19) 1 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws19_1 : testFn score19 (19999 * 19 * total ps19) 385 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws19_2 : testFn score19 (19999 * 19 * total ps19) 769 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws19_3 : testFn score19 (19999 * 19 * total ps19) 1153 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws19_4 : testFn score19 (19999 * 19 * total ps19) 1537 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws19_5 : testFn score19 (19999 * 19 * total ps19) 1921 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws19_6 : testFn score19 (19999 * 19 * total ps19) 2305 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws19_7 : testFn score19 (19999 * 19 * total ps19) 2689 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws19_8 : testFn score19 (19999 * 19 * total ps19) 3073 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws19_9 : testFn score19 (19999 * 19 * total ps19) 3457 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws19_10 : testFn score19 (19999 * 19 * total ps19) 3841 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws19_11 : testFn score19 (19999 * 19 * total ps19) 4225 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws19_12 : testFn score19 (19999 * 19 * total ps19) 4609 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws19_13 : testFn score19 (19999 * 19 * total ps19) 4993 93 = true := by
  decide +kernel

private theorem weights19 (w : Nat) (hw₁ : 1 ≤ w) (hw₂ : w < 1 + 5085) :
    100000 * partialSum w ps19 ≤ 19999 * (19 * w * total ps19) := by
  by_cases hsplit : w < 2689
  · by_cases hsplit : w < 1153
    · by_cases hsplit : w < 385
      · exact windowFn ps19 score19 (total ps19) score19_eq 1 384 w ws19_0 (by omega) (by omega)
      · by_cases hsplit : w < 769
        · exact windowFn ps19 score19 (total ps19) score19_eq 385 384 w ws19_1 (by omega) (by omega)
        · exact windowFn ps19 score19 (total ps19) score19_eq 769 384 w ws19_2 (by omega) (by omega)
    · by_cases hsplit : w < 1921
      · by_cases hsplit : w < 1537
        · exact windowFn ps19 score19 (total ps19) score19_eq 1153 384 w ws19_3 (by omega) (by omega)
        · exact windowFn ps19 score19 (total ps19) score19_eq 1537 384 w ws19_4 (by omega) (by omega)
      · by_cases hsplit : w < 2305
        · exact windowFn ps19 score19 (total ps19) score19_eq 1921 384 w ws19_5 (by omega) (by omega)
        · exact windowFn ps19 score19 (total ps19) score19_eq 2305 384 w ws19_6 (by omega) (by omega)
  · by_cases hsplit : w < 3841
    · by_cases hsplit : w < 3073
      · exact windowFn ps19 score19 (total ps19) score19_eq 2689 384 w ws19_7 (by omega) (by omega)
      · by_cases hsplit : w < 3457
        · exact windowFn ps19 score19 (total ps19) score19_eq 3073 384 w ws19_8 (by omega) (by omega)
        · exact windowFn ps19 score19 (total ps19) score19_eq 3457 384 w ws19_9 (by omega) (by omega)
    · by_cases hsplit : w < 4609
      · by_cases hsplit : w < 4225
        · exact windowFn ps19 score19 (total ps19) score19_eq 3841 384 w ws19_10 (by omega) (by omega)
        · exact windowFn ps19 score19 (total ps19) score19_eq 4225 384 w ws19_11 (by omega) (by omega)
      · by_cases hsplit : w < 4993
        · exact windowFn ps19 score19 (total ps19) score19_eq 4609 384 w ws19_12 (by omega) (by omega)
        · exact windowFn ps19 score19 (total ps19) score19_eq 4993 93 w ws19_13 (by omega) (by omega)

private theorem group19 {M : Nat} (hlo : 496 ≤ M) (hhi : M ≤ 500) : Target M := by
  have hpieces : checkPieces 490 17 ps19 = true := by decide +kernel
  refine assemble (W := 5085) (by decide) (by decide +kernel) hpieces ?_ ?_ weights19 ?_
  · omega
  · omega
  · decide +kernel

private def ps20 : Pieces :=
  [(845336, 846122, 16659),
  (1220847, 1221956, 9540),
  (818886, 819654, 37179),
  (1001271, 1001706, 21875),
  (625266, 625965, 12158),
  (1215945, 1216905, 9632),
  (1208673, 1209412, 22272),
  (131579, 131836, 41392),
  (634068, 634583, 24960),
  (495357, 495728, 42071),
  (995357, 995711, 54640),
  (632795, 633336, 22690),
  (507293, 507630, 39313),
  (986453, 986710, 55986),
  (96226, 97589, 11316),
  (65923, 68235, 19974),
  (91175, 92697, 25228),
  (1213565, 1214452, 38259),
  (639098, 639504, 42599),
  (820495, 821307, 27045),
  (629038, 629662, 30250),
  (1000266, 1000726, 18561),
  (1206141, 1206804, 44914),
  (836959, 837977, 17480),
  (1009301, 1009545, 79339),
  (630306, 630857, 35609),
  (852080, 852683, 30842)]

private def score20 (w : Nat) : Nat :=
  Nat.add (share w 845336 846122 16659) (Nat.add (share w 1220847 1221956 9540) (Nat.add (share w 818886 819654 37179) (Nat.add (share w 1001271 1001706 21875) (Nat.add (share w 625266 625965 12158) (Nat.add (share w 1215945 1216905 9632) (Nat.add (share w 1208673 1209412 22272) (Nat.add (share w 131579 131836 41392) (Nat.add (share w 634068 634583 24960) (Nat.add (share w 495357 495728 42071) (Nat.add (share w 995357 995711 54640) (Nat.add (share w 632795 633336 22690) (Nat.add (share w 507293 507630 39313) (Nat.add (share w 986453 986710 55986) (Nat.add (share w 96226 97589 11316) (Nat.add (share w 65923 68235 19974) (Nat.add (share w 91175 92697 25228) (Nat.add (share w 1213565 1214452 38259) (Nat.add (share w 639098 639504 42599) (Nat.add (share w 820495 821307 27045) (Nat.add (share w 629038 629662 30250) (Nat.add (share w 1000266 1000726 18561) (Nat.add (share w 1206141 1206804 44914) (Nat.add (share w 836959 837977 17480) (Nat.add (share w 1009301 1009545 79339) (Nat.add (share w 630306 630857 35609) (Nat.add (share w 852080 852683 30842) (0)))))))))))))))))))))))))))
private theorem score20_eq (w : Nat) : score20 w = partialSum w ps20 := rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws20_0 : testFn score20 (19999 * 19 * total ps20) 1 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws20_1 : testFn score20 (19999 * 19 * total ps20) 385 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws20_2 : testFn score20 (19999 * 19 * total ps20) 769 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws20_3 : testFn score20 (19999 * 19 * total ps20) 1153 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws20_4 : testFn score20 (19999 * 19 * total ps20) 1537 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws20_5 : testFn score20 (19999 * 19 * total ps20) 1921 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws20_6 : testFn score20 (19999 * 19 * total ps20) 2305 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws20_7 : testFn score20 (19999 * 19 * total ps20) 2689 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws20_8 : testFn score20 (19999 * 19 * total ps20) 3073 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws20_9 : testFn score20 (19999 * 19 * total ps20) 3457 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws20_10 : testFn score20 (19999 * 19 * total ps20) 3841 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws20_11 : testFn score20 (19999 * 19 * total ps20) 4225 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws20_12 : testFn score20 (19999 * 19 * total ps20) 4609 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws20_13 : testFn score20 (19999 * 19 * total ps20) 4993 115 = true := by
  decide +kernel

private theorem weights20 (w : Nat) (hw₁ : 1 ≤ w) (hw₂ : w < 1 + 5107) :
    100000 * partialSum w ps20 ≤ 19999 * (19 * w * total ps20) := by
  by_cases hsplit : w < 2689
  · by_cases hsplit : w < 1153
    · by_cases hsplit : w < 385
      · exact windowFn ps20 score20 (total ps20) score20_eq 1 384 w ws20_0 (by omega) (by omega)
      · by_cases hsplit : w < 769
        · exact windowFn ps20 score20 (total ps20) score20_eq 385 384 w ws20_1 (by omega) (by omega)
        · exact windowFn ps20 score20 (total ps20) score20_eq 769 384 w ws20_2 (by omega) (by omega)
    · by_cases hsplit : w < 1921
      · by_cases hsplit : w < 1537
        · exact windowFn ps20 score20 (total ps20) score20_eq 1153 384 w ws20_3 (by omega) (by omega)
        · exact windowFn ps20 score20 (total ps20) score20_eq 1537 384 w ws20_4 (by omega) (by omega)
      · by_cases hsplit : w < 2305
        · exact windowFn ps20 score20 (total ps20) score20_eq 1921 384 w ws20_5 (by omega) (by omega)
        · exact windowFn ps20 score20 (total ps20) score20_eq 2305 384 w ws20_6 (by omega) (by omega)
  · by_cases hsplit : w < 3841
    · by_cases hsplit : w < 3073
      · exact windowFn ps20 score20 (total ps20) score20_eq 2689 384 w ws20_7 (by omega) (by omega)
      · by_cases hsplit : w < 3457
        · exact windowFn ps20 score20 (total ps20) score20_eq 3073 384 w ws20_8 (by omega) (by omega)
        · exact windowFn ps20 score20 (total ps20) score20_eq 3457 384 w ws20_9 (by omega) (by omega)
    · by_cases hsplit : w < 4609
      · by_cases hsplit : w < 4225
        · exact windowFn ps20 score20 (total ps20) score20_eq 3841 384 w ws20_10 (by omega) (by omega)
        · exact windowFn ps20 score20 (total ps20) score20_eq 4225 384 w ws20_11 (by omega) (by omega)
      · by_cases hsplit : w < 4993
        · exact windowFn ps20 score20 (total ps20) score20_eq 4609 384 w ws20_12 (by omega) (by omega)
        · exact windowFn ps20 score20 (total ps20) score20_eq 4993 115 w ws20_13 (by omega) (by omega)

private theorem group20 {M : Nat} (hlo : 501 ≤ M) (hhi : M ≤ 505) : Target M := by
  have hpieces : checkPieces 495 17 ps20 = true := by decide +kernel
  refine assemble (W := 5107) (by decide) (by decide +kernel) hpieces ?_ ?_ weights20 ?_
  · omega
  · omega
  · decide +kernel

private def ps21 : Pieces :=
  [(1208994, 1209736, 42799),
  (841896, 842768, 4460),
  (495402, 495770, 40056),
  (626505, 627175, 20162),
  (501254, 501692, 16537),
  (820644, 821451, 35009),
  (621615, 622247, 46669),
  (994409, 994736, 51675),
  (100264, 101489, 28248),
  (617961, 618499, 16260),
  (632733, 633271, 23652),
  (356703, 356881, 41402),
  (1213848, 1214736, 19135),
  (95264, 96644, 25636),
  (636445, 636903, 26333),
  (851856, 852458, 20395),
  (1206651, 1207322, 31162),
  (843577, 844404, 35495),
  (992474, 992751, 59939),
  (70264, 72419, 13930),
  (631475, 632039, 10700),
  (1001259, 1001689, 18686),
  (815790, 816470, 38568),
  (1216341, 1217302, 31573),
  (1007206, 1007496, 33500),
  (1008247, 1008515, 56615),
  (991468, 991802, 31914),
  (613097, 613509, 27227)]

private def score21 (w : Nat) : Nat :=
  Nat.add (share w 1208994 1209736 42799) (Nat.add (share w 841896 842768 4460) (Nat.add (share w 495402 495770 40056) (Nat.add (share w 626505 627175 20162) (Nat.add (share w 501254 501692 16537) (Nat.add (share w 820644 821451 35009) (Nat.add (share w 621615 622247 46669) (Nat.add (share w 994409 994736 51675) (Nat.add (share w 100264 101489 28248) (Nat.add (share w 617961 618499 16260) (Nat.add (share w 632733 633271 23652) (Nat.add (share w 356703 356881 41402) (Nat.add (share w 1213848 1214736 19135) (Nat.add (share w 95264 96644 25636) (Nat.add (share w 636445 636903 26333) (Nat.add (share w 851856 852458 20395) (Nat.add (share w 1206651 1207322 31162) (Nat.add (share w 843577 844404 35495) (Nat.add (share w 992474 992751 59939) (Nat.add (share w 70264 72419 13930) (Nat.add (share w 631475 632039 10700) (Nat.add (share w 1001259 1001689 18686) (Nat.add (share w 815790 816470 38568) (Nat.add (share w 1216341 1217302 31573) (Nat.add (share w 1007206 1007496 33500) (Nat.add (share w 1008247 1008515 56615) (Nat.add (share w 991468 991802 31914) (Nat.add (share w 613097 613509 27227) (0))))))))))))))))))))))))))))
private theorem score21_eq (w : Nat) : score21 w = partialSum w ps21 := rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws21_0 : testFn score21 (19999 * 19 * total ps21) 1 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws21_1 : testFn score21 (19999 * 19 * total ps21) 385 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws21_2 : testFn score21 (19999 * 19 * total ps21) 769 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws21_3 : testFn score21 (19999 * 19 * total ps21) 1153 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws21_4 : testFn score21 (19999 * 19 * total ps21) 1537 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws21_5 : testFn score21 (19999 * 19 * total ps21) 1921 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws21_6 : testFn score21 (19999 * 19 * total ps21) 2305 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws21_7 : testFn score21 (19999 * 19 * total ps21) 2689 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws21_8 : testFn score21 (19999 * 19 * total ps21) 3073 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws21_9 : testFn score21 (19999 * 19 * total ps21) 3457 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws21_10 : testFn score21 (19999 * 19 * total ps21) 3841 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws21_11 : testFn score21 (19999 * 19 * total ps21) 4225 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws21_12 : testFn score21 (19999 * 19 * total ps21) 4609 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws21_13 : testFn score21 (19999 * 19 * total ps21) 4993 211 = true := by
  decide +kernel

private theorem weights21 (w : Nat) (hw₁ : 1 ≤ w) (hw₂ : w < 1 + 5203) :
    100000 * partialSum w ps21 ≤ 19999 * (19 * w * total ps21) := by
  by_cases hsplit : w < 2689
  · by_cases hsplit : w < 1153
    · by_cases hsplit : w < 385
      · exact windowFn ps21 score21 (total ps21) score21_eq 1 384 w ws21_0 (by omega) (by omega)
      · by_cases hsplit : w < 769
        · exact windowFn ps21 score21 (total ps21) score21_eq 385 384 w ws21_1 (by omega) (by omega)
        · exact windowFn ps21 score21 (total ps21) score21_eq 769 384 w ws21_2 (by omega) (by omega)
    · by_cases hsplit : w < 1921
      · by_cases hsplit : w < 1537
        · exact windowFn ps21 score21 (total ps21) score21_eq 1153 384 w ws21_3 (by omega) (by omega)
        · exact windowFn ps21 score21 (total ps21) score21_eq 1537 384 w ws21_4 (by omega) (by omega)
      · by_cases hsplit : w < 2305
        · exact windowFn ps21 score21 (total ps21) score21_eq 1921 384 w ws21_5 (by omega) (by omega)
        · exact windowFn ps21 score21 (total ps21) score21_eq 2305 384 w ws21_6 (by omega) (by omega)
  · by_cases hsplit : w < 3841
    · by_cases hsplit : w < 3073
      · exact windowFn ps21 score21 (total ps21) score21_eq 2689 384 w ws21_7 (by omega) (by omega)
      · by_cases hsplit : w < 3457
        · exact windowFn ps21 score21 (total ps21) score21_eq 3073 384 w ws21_8 (by omega) (by omega)
        · exact windowFn ps21 score21 (total ps21) score21_eq 3457 384 w ws21_9 (by omega) (by omega)
    · by_cases hsplit : w < 4609
      · by_cases hsplit : w < 4225
        · exact windowFn ps21 score21 (total ps21) score21_eq 3841 384 w ws21_10 (by omega) (by omega)
        · exact windowFn ps21 score21 (total ps21) score21_eq 4225 384 w ws21_11 (by omega) (by omega)
      · by_cases hsplit : w < 4993
        · exact windowFn ps21 score21 (total ps21) score21_eq 4609 384 w ws21_12 (by omega) (by omega)
        · exact windowFn ps21 score21 (total ps21) score21_eq 4993 211 w ws21_13 (by omega) (by omega)

private theorem group21 {M : Nat} (hlo : 506 ≤ M) (hhi : M ≤ 510) : Target M := by
  have hpieces : checkPieces 500 17 ps21 = true := by decide +kernel
  refine assemble (W := 5203) (by decide) (by decide +kernel) hpieces ?_ ?_ weights21 ?_
  · omega
  · omega
  · decide +kernel

private def ps22 : Pieces :=
  [(825589, 826472, 12136),
  (1004197, 1004554, 21189),
  (497359, 497768, 10495),
  (500261, 500709, 48480),
  (104221, 105313, 11038),
  (619255, 619819, 37466),
  (819136, 819898, 36024),
  (636355, 636811, 23515),
  (846796, 847530, 19695),
  (133924, 134104, 33285),
  (994463, 994788, 18665),
  (1007135, 1007424, 24373),
  (79469, 81321, 13653),
  (490638, 490900, 26129),
  (1214265, 1215154, 32742),
  (89370, 90918, 9568),
  (84419, 86119, 9148),
  (991551, 991882, 24965),
  (627731, 628346, 17403),
  (995446, 995795, 39774),
  (807946, 808418, 28085),
  (74518, 76522, 16117),
  (848386, 849075, 27763),
  (1209466, 1210214, 32016),
  (417744, 418016, 39675),
  (615638, 616111, 15730),
  (850063, 850708, 23244),
  (625260, 625950, 21222),
  (1204668, 1205273, 20628),
  (507149, 507482, 40371),
  (986715, 986971, 42500),
  (1216600, 1217561, 35466),
  (635102, 635584, 39827)]

private def score22 (w : Nat) : Nat :=
  Nat.add (share w 825589 826472 12136) (Nat.add (share w 1004197 1004554 21189) (Nat.add (share w 497359 497768 10495) (Nat.add (share w 500261 500709 48480) (Nat.add (share w 104221 105313 11038) (Nat.add (share w 619255 619819 37466) (Nat.add (share w 819136 819898 36024) (Nat.add (share w 636355 636811 23515) (Nat.add (share w 846796 847530 19695) (Nat.add (share w 133924 134104 33285) (Nat.add (share w 994463 994788 18665) (Nat.add (share w 1007135 1007424 24373) (Nat.add (share w 79469 81321 13653) (Nat.add (share w 490638 490900 26129) (Nat.add (share w 1214265 1215154 32742) (Nat.add (share w 89370 90918 9568) (Nat.add (share w 84419 86119 9148) (Nat.add (share w 991551 991882 24965) (Nat.add (share w 627731 628346 17403) (Nat.add (share w 995446 995795 39774) (Nat.add (share w 807946 808418 28085) (Nat.add (share w 74518 76522 16117) (Nat.add (share w 848386 849075 27763) (Nat.add (share w 1209466 1210214 32016) (Nat.add (share w 417744 418016 39675) (Nat.add (share w 615638 616111 15730) (Nat.add (share w 850063 850708 23244) (Nat.add (share w 625260 625950 21222) (Nat.add (share w 1204668 1205273 20628) (Nat.add (share w 507149 507482 40371) (Nat.add (share w 986715 986971 42500) (Nat.add (share w 1216600 1217561 35466) (Nat.add (share w 635102 635584 39827) (0)))))))))))))))))))))))))))))))))
private theorem score22_eq (w : Nat) : score22 w = partialSum w ps22 := rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws22_0 : testFn score22 (19999 * 19 * total ps22) 1 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws22_1 : testFn score22 (19999 * 19 * total ps22) 385 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws22_2 : testFn score22 (19999 * 19 * total ps22) 769 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws22_3 : testFn score22 (19999 * 19 * total ps22) 1153 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws22_4 : testFn score22 (19999 * 19 * total ps22) 1537 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws22_5 : testFn score22 (19999 * 19 * total ps22) 1921 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws22_6 : testFn score22 (19999 * 19 * total ps22) 2305 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws22_7 : testFn score22 (19999 * 19 * total ps22) 2689 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws22_8 : testFn score22 (19999 * 19 * total ps22) 3073 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws22_9 : testFn score22 (19999 * 19 * total ps22) 3457 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws22_10 : testFn score22 (19999 * 19 * total ps22) 3841 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws22_11 : testFn score22 (19999 * 19 * total ps22) 4225 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws22_12 : testFn score22 (19999 * 19 * total ps22) 4609 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws22_13 : testFn score22 (19999 * 19 * total ps22) 4993 240 = true := by
  decide +kernel

private theorem weights22 (w : Nat) (hw₁ : 1 ≤ w) (hw₂ : w < 1 + 5232) :
    100000 * partialSum w ps22 ≤ 19999 * (19 * w * total ps22) := by
  by_cases hsplit : w < 2689
  · by_cases hsplit : w < 1153
    · by_cases hsplit : w < 385
      · exact windowFn ps22 score22 (total ps22) score22_eq 1 384 w ws22_0 (by omega) (by omega)
      · by_cases hsplit : w < 769
        · exact windowFn ps22 score22 (total ps22) score22_eq 385 384 w ws22_1 (by omega) (by omega)
        · exact windowFn ps22 score22 (total ps22) score22_eq 769 384 w ws22_2 (by omega) (by omega)
    · by_cases hsplit : w < 1921
      · by_cases hsplit : w < 1537
        · exact windowFn ps22 score22 (total ps22) score22_eq 1153 384 w ws22_3 (by omega) (by omega)
        · exact windowFn ps22 score22 (total ps22) score22_eq 1537 384 w ws22_4 (by omega) (by omega)
      · by_cases hsplit : w < 2305
        · exact windowFn ps22 score22 (total ps22) score22_eq 1921 384 w ws22_5 (by omega) (by omega)
        · exact windowFn ps22 score22 (total ps22) score22_eq 2305 384 w ws22_6 (by omega) (by omega)
  · by_cases hsplit : w < 3841
    · by_cases hsplit : w < 3073
      · exact windowFn ps22 score22 (total ps22) score22_eq 2689 384 w ws22_7 (by omega) (by omega)
      · by_cases hsplit : w < 3457
        · exact windowFn ps22 score22 (total ps22) score22_eq 3073 384 w ws22_8 (by omega) (by omega)
        · exact windowFn ps22 score22 (total ps22) score22_eq 3457 384 w ws22_9 (by omega) (by omega)
    · by_cases hsplit : w < 4609
      · by_cases hsplit : w < 4225
        · exact windowFn ps22 score22 (total ps22) score22_eq 3841 384 w ws22_10 (by omega) (by omega)
        · exact windowFn ps22 score22 (total ps22) score22_eq 4225 384 w ws22_11 (by omega) (by omega)
      · by_cases hsplit : w < 4993
        · exact windowFn ps22 score22 (total ps22) score22_eq 4609 384 w ws22_12 (by omega) (by omega)
        · exact windowFn ps22 score22 (total ps22) score22_eq 4993 240 w ws22_13 (by omega) (by omega)

private theorem group22 {M : Nat} (hlo : 511 ≤ M) (hhi : M ≤ 515) : Target M := by
  have hpieces : checkPieces 505 17 ps22 = true := by decide +kernel
  refine assemble (W := 5232) (by decide) (by decide +kernel) hpieces ?_ ?_ weights22 ?_
  · omega
  · omega
  · decide +kernel

private def ps23 : Pieces :=
  [(1005160, 1005495, 51002),
  (490727, 490989, 44349),
  (817741, 818369, 47272),
  (1224061, 1225232, 18781),
  (613369, 613778, 21626),
  (1214537, 1215428, 7958),
  (1003193, 1003572, 28289),
  (502206, 502621, 31664),
  (633785, 634290, 24754),
  (132611, 132829, 101505),
  (1209775, 1210526, 28492),
  (833592, 834672, 10119),
  (616887, 617389, 41234),
  (841745, 842606, 23123),
  (88494, 90054, 8435),
  (1207475, 1208157, 64004),
  (991632, 991961, 41687),
  (820862, 821660, 31530),
  (624061, 624743, 35111),
  (846638, 847368, 19609),
  (93396, 94806, 13050),
  (986843, 987098, 43833),
  (73788, 75795, 14925),
  (497384, 497789, 55655),
  (1212228, 1213049, 7148),
  (618121, 618651, 22673),
  (78690, 80548, 11480),
  (98298, 99559, 13606)]

private def score23 (w : Nat) : Nat :=
  Nat.add (share w 1005160 1005495 51002) (Nat.add (share w 490727 490989 44349) (Nat.add (share w 817741 818369 47272) (Nat.add (share w 1224061 1225232 18781) (Nat.add (share w 613369 613778 21626) (Nat.add (share w 1214537 1215428 7958) (Nat.add (share w 1003193 1003572 28289) (Nat.add (share w 502206 502621 31664) (Nat.add (share w 633785 634290 24754) (Nat.add (share w 132611 132829 101505) (Nat.add (share w 1209775 1210526 28492) (Nat.add (share w 833592 834672 10119) (Nat.add (share w 616887 617389 41234) (Nat.add (share w 841745 842606 23123) (Nat.add (share w 88494 90054 8435) (Nat.add (share w 1207475 1208157 64004) (Nat.add (share w 991632 991961 41687) (Nat.add (share w 820862 821660 31530) (Nat.add (share w 624061 624743 35111) (Nat.add (share w 846638 847368 19609) (Nat.add (share w 93396 94806 13050) (Nat.add (share w 986843 987098 43833) (Nat.add (share w 73788 75795 14925) (Nat.add (share w 497384 497789 55655) (Nat.add (share w 1212228 1213049 7148) (Nat.add (share w 618121 618651 22673) (Nat.add (share w 78690 80548 11480) (Nat.add (share w 98298 99559 13606) (0))))))))))))))))))))))))))))
private theorem score23_eq (w : Nat) : score23 w = partialSum w ps23 := rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws23_0 : testFn score23 (19999 * 19 * total ps23) 1 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws23_1 : testFn score23 (19999 * 19 * total ps23) 385 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws23_2 : testFn score23 (19999 * 19 * total ps23) 769 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws23_3 : testFn score23 (19999 * 19 * total ps23) 1153 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws23_4 : testFn score23 (19999 * 19 * total ps23) 1537 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws23_5 : testFn score23 (19999 * 19 * total ps23) 1921 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws23_6 : testFn score23 (19999 * 19 * total ps23) 2305 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws23_7 : testFn score23 (19999 * 19 * total ps23) 2689 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws23_8 : testFn score23 (19999 * 19 * total ps23) 3073 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws23_9 : testFn score23 (19999 * 19 * total ps23) 3457 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws23_10 : testFn score23 (19999 * 19 * total ps23) 3841 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws23_11 : testFn score23 (19999 * 19 * total ps23) 4225 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws23_12 : testFn score23 (19999 * 19 * total ps23) 4609 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws23_13 : testFn score23 (19999 * 19 * total ps23) 4993 305 = true := by
  decide +kernel

private theorem weights23 (w : Nat) (hw₁ : 1 ≤ w) (hw₂ : w < 1 + 5297) :
    100000 * partialSum w ps23 ≤ 19999 * (19 * w * total ps23) := by
  by_cases hsplit : w < 2689
  · by_cases hsplit : w < 1153
    · by_cases hsplit : w < 385
      · exact windowFn ps23 score23 (total ps23) score23_eq 1 384 w ws23_0 (by omega) (by omega)
      · by_cases hsplit : w < 769
        · exact windowFn ps23 score23 (total ps23) score23_eq 385 384 w ws23_1 (by omega) (by omega)
        · exact windowFn ps23 score23 (total ps23) score23_eq 769 384 w ws23_2 (by omega) (by omega)
    · by_cases hsplit : w < 1921
      · by_cases hsplit : w < 1537
        · exact windowFn ps23 score23 (total ps23) score23_eq 1153 384 w ws23_3 (by omega) (by omega)
        · exact windowFn ps23 score23 (total ps23) score23_eq 1537 384 w ws23_4 (by omega) (by omega)
      · by_cases hsplit : w < 2305
        · exact windowFn ps23 score23 (total ps23) score23_eq 1921 384 w ws23_5 (by omega) (by omega)
        · exact windowFn ps23 score23 (total ps23) score23_eq 2305 384 w ws23_6 (by omega) (by omega)
  · by_cases hsplit : w < 3841
    · by_cases hsplit : w < 3073
      · exact windowFn ps23 score23 (total ps23) score23_eq 2689 384 w ws23_7 (by omega) (by omega)
      · by_cases hsplit : w < 3457
        · exact windowFn ps23 score23 (total ps23) score23_eq 3073 384 w ws23_8 (by omega) (by omega)
        · exact windowFn ps23 score23 (total ps23) score23_eq 3457 384 w ws23_9 (by omega) (by omega)
    · by_cases hsplit : w < 4609
      · by_cases hsplit : w < 4225
        · exact windowFn ps23 score23 (total ps23) score23_eq 3841 384 w ws23_10 (by omega) (by omega)
        · exact windowFn ps23 score23 (total ps23) score23_eq 4225 384 w ws23_11 (by omega) (by omega)
      · by_cases hsplit : w < 4993
        · exact windowFn ps23 score23 (total ps23) score23_eq 4609 384 w ws23_12 (by omega) (by omega)
        · exact windowFn ps23 score23 (total ps23) score23_eq 4993 305 w ws23_13 (by omega) (by omega)

private theorem group23 {M : Nat} (hlo : 516 ≤ M) (hhi : M ≤ 520) : Target M := by
  have hpieces : checkPieces 510 17 ps23 = true := by decide +kernel
  refine assemble (W := 5297) (by decide) (by decide +kernel) hpieces ?_ ?_ weights23 ?_
  · omega
  · omega
  · decide +kernel

private def ps24 : Pieces :=
  [(82780, 84497, 19282),
  (825720, 826631, 4914),
  (817830, 818543, 15164),
  (613456, 613865, 26495),
  (849771, 850412, 37652),
  (844916, 845686, 27138),
  (97343, 98622, 9775),
  (630100, 630637, 28091),
  (1008942, 1009185, 91985),
  (495532, 495892, 63232),
  (618173, 618701, 45997),
  (846483, 847209, 35767),
  (1212513, 1213336, 34179),
  (1214938, 1215830, 38746),
  (111906, 112746, 6935),
  (808378, 808853, 14637),
  (1224354, 1225520, 5859),
  (617009, 617506, 39654),
  (824165, 824987, 8225),
  (1210229, 1210985, 26007),
  (77926, 79789, 6521),
  (612301, 612680, 31512),
  (87635, 89206, 23180),
  (996455, 996856, 30518),
  (507011, 507340, 51425),
  (1203079, 1203628, 19701),
  (506034, 506379, 37386),
  (499307, 499744, 29358),
  (628882, 629485, 18756),
  (416922, 417207, 24394)]

private def score24 (w : Nat) : Nat :=
  Nat.add (share w 82780 84497 19282) (Nat.add (share w 825720 826631 4914) (Nat.add (share w 817830 818543 15164) (Nat.add (share w 613456 613865 26495) (Nat.add (share w 849771 850412 37652) (Nat.add (share w 844916 845686 27138) (Nat.add (share w 97343 98622 9775) (Nat.add (share w 630100 630637 28091) (Nat.add (share w 1008942 1009185 91985) (Nat.add (share w 495532 495892 63232) (Nat.add (share w 618173 618701 45997) (Nat.add (share w 846483 847209 35767) (Nat.add (share w 1212513 1213336 34179) (Nat.add (share w 1214938 1215830 38746) (Nat.add (share w 111906 112746 6935) (Nat.add (share w 808378 808853 14637) (Nat.add (share w 1224354 1225520 5859) (Nat.add (share w 617009 617506 39654) (Nat.add (share w 824165 824987 8225) (Nat.add (share w 1210229 1210985 26007) (Nat.add (share w 77926 79789 6521) (Nat.add (share w 612301 612680 31512) (Nat.add (share w 87635 89206 23180) (Nat.add (share w 996455 996856 30518) (Nat.add (share w 507011 507340 51425) (Nat.add (share w 1203079 1203628 19701) (Nat.add (share w 506034 506379 37386) (Nat.add (share w 499307 499744 29358) (Nat.add (share w 628882 629485 18756) (Nat.add (share w 416922 417207 24394) (0))))))))))))))))))))))))))))))
private theorem score24_eq (w : Nat) : score24 w = partialSum w ps24 := rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws24_0 : testFn score24 (19999 * 19 * total ps24) 1 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws24_1 : testFn score24 (19999 * 19 * total ps24) 385 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws24_2 : testFn score24 (19999 * 19 * total ps24) 769 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws24_3 : testFn score24 (19999 * 19 * total ps24) 1153 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws24_4 : testFn score24 (19999 * 19 * total ps24) 1537 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws24_5 : testFn score24 (19999 * 19 * total ps24) 1921 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws24_6 : testFn score24 (19999 * 19 * total ps24) 2305 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws24_7 : testFn score24 (19999 * 19 * total ps24) 2689 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws24_8 : testFn score24 (19999 * 19 * total ps24) 3073 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws24_9 : testFn score24 (19999 * 19 * total ps24) 3457 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws24_10 : testFn score24 (19999 * 19 * total ps24) 3841 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws24_11 : testFn score24 (19999 * 19 * total ps24) 4225 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws24_12 : testFn score24 (19999 * 19 * total ps24) 4609 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws24_13 : testFn score24 (19999 * 19 * total ps24) 4993 241 = true := by
  decide +kernel

private theorem weights24 (w : Nat) (hw₁ : 1 ≤ w) (hw₂ : w < 1 + 5233) :
    100000 * partialSum w ps24 ≤ 19999 * (19 * w * total ps24) := by
  by_cases hsplit : w < 2689
  · by_cases hsplit : w < 1153
    · by_cases hsplit : w < 385
      · exact windowFn ps24 score24 (total ps24) score24_eq 1 384 w ws24_0 (by omega) (by omega)
      · by_cases hsplit : w < 769
        · exact windowFn ps24 score24 (total ps24) score24_eq 385 384 w ws24_1 (by omega) (by omega)
        · exact windowFn ps24 score24 (total ps24) score24_eq 769 384 w ws24_2 (by omega) (by omega)
    · by_cases hsplit : w < 1921
      · by_cases hsplit : w < 1537
        · exact windowFn ps24 score24 (total ps24) score24_eq 1153 384 w ws24_3 (by omega) (by omega)
        · exact windowFn ps24 score24 (total ps24) score24_eq 1537 384 w ws24_4 (by omega) (by omega)
      · by_cases hsplit : w < 2305
        · exact windowFn ps24 score24 (total ps24) score24_eq 1921 384 w ws24_5 (by omega) (by omega)
        · exact windowFn ps24 score24 (total ps24) score24_eq 2305 384 w ws24_6 (by omega) (by omega)
  · by_cases hsplit : w < 3841
    · by_cases hsplit : w < 3073
      · exact windowFn ps24 score24 (total ps24) score24_eq 2689 384 w ws24_7 (by omega) (by omega)
      · by_cases hsplit : w < 3457
        · exact windowFn ps24 score24 (total ps24) score24_eq 3073 384 w ws24_8 (by omega) (by omega)
        · exact windowFn ps24 score24 (total ps24) score24_eq 3457 384 w ws24_9 (by omega) (by omega)
    · by_cases hsplit : w < 4609
      · by_cases hsplit : w < 4225
        · exact windowFn ps24 score24 (total ps24) score24_eq 3841 384 w ws24_10 (by omega) (by omega)
        · exact windowFn ps24 score24 (total ps24) score24_eq 4225 384 w ws24_11 (by omega) (by omega)
      · by_cases hsplit : w < 4993
        · exact windowFn ps24 score24 (total ps24) score24_eq 4609 384 w ws24_12 (by omega) (by omega)
        · exact windowFn ps24 score24 (total ps24) score24_eq 4993 241 w ws24_13 (by omega) (by omega)

private theorem group24 {M : Nat} (hlo : 521 ≤ M) (hhi : M ≤ 525) : Target M := by
  have hpieces : checkPieces 515 17 ps24 = true := by decide +kernel
  refine assemble (W := 5233) (by decide) (by decide +kernel) hpieces ?_ ?_ weights24 ?_
  · omega
  · omega
  · decide +kernel

private def ps25 : Pieces :=
  [(67561, 69717, 4848),
  (357394, 357567, 74727),
  (81984, 83709, 12803),
  (492743, 493042, 25660),
  (637226, 637651, 40687),
  (828899, 829881, 10249),
  (1226925, 1228154, 10419),
  (808658, 809134, 14490),
  (625254, 625922, 17379),
  (813331, 813924, 17611),
  (1000254, 1000692, 40380),
  (631227, 631776, 53832),
  (490901, 491161, 59942),
  (1004076, 1004426, 25030),
  (86792, 88373, 13548),
  (1212933, 1213758, 36062),
  (101215, 102366, 12429),
  (620582, 621163, 28843),
  (636007, 636457, 26626),
  (1208268, 1208960, 28480),
  (504092, 504426, 30103),
  (844783, 845548, 30728),
  (1205854, 1206477, 23894),
  (510748, 511010, 58580),
  (843164, 843970, 13829),
  (833586, 834642, 19761),
  (91600, 93038, 22072),
  (1215200, 1216093, 25587),
  (847954, 848635, 25071),
  (493669, 493989, 47873),
  (506944, 507271, 29279)]

private def score25 (w : Nat) : Nat :=
  Nat.add (share w 67561 69717 4848) (Nat.add (share w 357394 357567 74727) (Nat.add (share w 81984 83709 12803) (Nat.add (share w 492743 493042 25660) (Nat.add (share w 637226 637651 40687) (Nat.add (share w 828899 829881 10249) (Nat.add (share w 1226925 1228154 10419) (Nat.add (share w 808658 809134 14490) (Nat.add (share w 625254 625922 17379) (Nat.add (share w 813331 813924 17611) (Nat.add (share w 1000254 1000692 40380) (Nat.add (share w 631227 631776 53832) (Nat.add (share w 490901 491161 59942) (Nat.add (share w 1004076 1004426 25030) (Nat.add (share w 86792 88373 13548) (Nat.add (share w 1212933 1213758 36062) (Nat.add (share w 101215 102366 12429) (Nat.add (share w 620582 621163 28843) (Nat.add (share w 636007 636457 26626) (Nat.add (share w 1208268 1208960 28480) (Nat.add (share w 504092 504426 30103) (Nat.add (share w 844783 845548 30728) (Nat.add (share w 1205854 1206477 23894) (Nat.add (share w 510748 511010 58580) (Nat.add (share w 843164 843970 13829) (Nat.add (share w 833586 834642 19761) (Nat.add (share w 91600 93038 22072) (Nat.add (share w 1215200 1216093 25587) (Nat.add (share w 847954 848635 25071) (Nat.add (share w 493669 493989 47873) (Nat.add (share w 506944 507271 29279) (0)))))))))))))))))))))))))))))))
private theorem score25_eq (w : Nat) : score25 w = partialSum w ps25 := rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws25_0 : testFn score25 (19999 * 19 * total ps25) 1 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws25_1 : testFn score25 (19999 * 19 * total ps25) 385 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws25_2 : testFn score25 (19999 * 19 * total ps25) 769 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws25_3 : testFn score25 (19999 * 19 * total ps25) 1153 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws25_4 : testFn score25 (19999 * 19 * total ps25) 1537 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws25_5 : testFn score25 (19999 * 19 * total ps25) 1921 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws25_6 : testFn score25 (19999 * 19 * total ps25) 2305 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws25_7 : testFn score25 (19999 * 19 * total ps25) 2689 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws25_8 : testFn score25 (19999 * 19 * total ps25) 3073 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws25_9 : testFn score25 (19999 * 19 * total ps25) 3457 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws25_10 : testFn score25 (19999 * 19 * total ps25) 3841 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws25_11 : testFn score25 (19999 * 19 * total ps25) 4225 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws25_12 : testFn score25 (19999 * 19 * total ps25) 4609 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws25_13 : testFn score25 (19999 * 19 * total ps25) 4993 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws25_14 : testFn score25 (19999 * 19 * total ps25) 5377 31 = true := by
  decide +kernel

private theorem weights25 (w : Nat) (hw₁ : 1 ≤ w) (hw₂ : w < 1 + 5407) :
    100000 * partialSum w ps25 ≤ 19999 * (19 * w * total ps25) := by
  by_cases hsplit : w < 2689
  · by_cases hsplit : w < 1153
    · by_cases hsplit : w < 385
      · exact windowFn ps25 score25 (total ps25) score25_eq 1 384 w ws25_0 (by omega) (by omega)
      · by_cases hsplit : w < 769
        · exact windowFn ps25 score25 (total ps25) score25_eq 385 384 w ws25_1 (by omega) (by omega)
        · exact windowFn ps25 score25 (total ps25) score25_eq 769 384 w ws25_2 (by omega) (by omega)
    · by_cases hsplit : w < 1921
      · by_cases hsplit : w < 1537
        · exact windowFn ps25 score25 (total ps25) score25_eq 1153 384 w ws25_3 (by omega) (by omega)
        · exact windowFn ps25 score25 (total ps25) score25_eq 1537 384 w ws25_4 (by omega) (by omega)
      · by_cases hsplit : w < 2305
        · exact windowFn ps25 score25 (total ps25) score25_eq 1921 384 w ws25_5 (by omega) (by omega)
        · exact windowFn ps25 score25 (total ps25) score25_eq 2305 384 w ws25_6 (by omega) (by omega)
  · by_cases hsplit : w < 4225
    · by_cases hsplit : w < 3457
      · by_cases hsplit : w < 3073
        · exact windowFn ps25 score25 (total ps25) score25_eq 2689 384 w ws25_7 (by omega) (by omega)
        · exact windowFn ps25 score25 (total ps25) score25_eq 3073 384 w ws25_8 (by omega) (by omega)
      · by_cases hsplit : w < 3841
        · exact windowFn ps25 score25 (total ps25) score25_eq 3457 384 w ws25_9 (by omega) (by omega)
        · exact windowFn ps25 score25 (total ps25) score25_eq 3841 384 w ws25_10 (by omega) (by omega)
    · by_cases hsplit : w < 4993
      · by_cases hsplit : w < 4609
        · exact windowFn ps25 score25 (total ps25) score25_eq 4225 384 w ws25_11 (by omega) (by omega)
        · exact windowFn ps25 score25 (total ps25) score25_eq 4609 384 w ws25_12 (by omega) (by omega)
      · by_cases hsplit : w < 5377
        · exact windowFn ps25 score25 (total ps25) score25_eq 4993 384 w ws25_13 (by omega) (by omega)
        · exact windowFn ps25 score25 (total ps25) score25_eq 5377 31 w ws25_14 (by omega) (by omega)

private theorem group25 {M : Nat} (hlo : 526 ≤ M) (hhi : M ≤ 530) : Target M := by
  have hpieces : checkPieces 520 17 ps25 = true := by decide +kernel
  refine assemble (W := 5407) (by decide) (by decide +kernel) hpieces ?_ ?_ weights25 ?_
  · omega
  · omega
  · decide +kernel

private def ps26 : Pieces :=
  [(109775, 110662, 7088),
  (805800, 806201, 17286),
  (617128, 617620, 36896),
  (504053, 504385, 36756),
  (495615, 495970, 40769),
  (996521, 996915, 33882),
  (490985, 491244, 38065),
  (815059, 815689, 11820),
  (851011, 851608, 30123),
  (818173, 818796, 11847),
  (85965, 87557, 22629),
  (1210965, 1211727, 26624),
  (1208577, 1209273, 42371),
  (510646, 510907, 45325),
  (1206344, 1206974, 14848),
  (618275, 618796, 17221),
  (66918, 69072, 26782),
  (622922, 623558, 31440),
  (846258, 846978, 26336),
  (1213207, 1214035, 34774),
  (1004038, 1004385, 32293),
  (621766, 622373, 36764),
  (825848, 826746, 22410),
  (506878, 507203, 83324),
  (849396, 850034, 21121),
  (613628, 614035, 58062),
  (133584, 133767, 66729),
  (1229449, 1230738, 5378),
  (819689, 820433, 10344)]

private def score26 (w : Nat) : Nat :=
  Nat.add (share w 109775 110662 7088) (Nat.add (share w 805800 806201 17286) (Nat.add (share w 617128 617620 36896) (Nat.add (share w 504053 504385 36756) (Nat.add (share w 495615 495970 40769) (Nat.add (share w 996521 996915 33882) (Nat.add (share w 490985 491244 38065) (Nat.add (share w 815059 815689 11820) (Nat.add (share w 851011 851608 30123) (Nat.add (share w 818173 818796 11847) (Nat.add (share w 85965 87557 22629) (Nat.add (share w 1210965 1211727 26624) (Nat.add (share w 1208577 1209273 42371) (Nat.add (share w 510646 510907 45325) (Nat.add (share w 1206344 1206974 14848) (Nat.add (share w 618275 618796 17221) (Nat.add (share w 66918 69072 26782) (Nat.add (share w 622922 623558 31440) (Nat.add (share w 846258 846978 26336) (Nat.add (share w 1213207 1214035 34774) (Nat.add (share w 1004038 1004385 32293) (Nat.add (share w 621766 622373 36764) (Nat.add (share w 825848 826746 22410) (Nat.add (share w 506878 507203 83324) (Nat.add (share w 849396 850034 21121) (Nat.add (share w 613628 614035 58062) (Nat.add (share w 133584 133767 66729) (Nat.add (share w 1229449 1230738 5378) (Nat.add (share w 819689 820433 10344) (0)))))))))))))))))))))))))))))
private theorem score26_eq (w : Nat) : score26 w = partialSum w ps26 := rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws26_0 : testFn score26 (19999 * 19 * total ps26) 1 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws26_1 : testFn score26 (19999 * 19 * total ps26) 385 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws26_2 : testFn score26 (19999 * 19 * total ps26) 769 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws26_3 : testFn score26 (19999 * 19 * total ps26) 1153 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws26_4 : testFn score26 (19999 * 19 * total ps26) 1537 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws26_5 : testFn score26 (19999 * 19 * total ps26) 1921 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws26_6 : testFn score26 (19999 * 19 * total ps26) 2305 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws26_7 : testFn score26 (19999 * 19 * total ps26) 2689 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws26_8 : testFn score26 (19999 * 19 * total ps26) 3073 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws26_9 : testFn score26 (19999 * 19 * total ps26) 3457 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws26_10 : testFn score26 (19999 * 19 * total ps26) 3841 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws26_11 : testFn score26 (19999 * 19 * total ps26) 4225 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws26_12 : testFn score26 (19999 * 19 * total ps26) 4609 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws26_13 : testFn score26 (19999 * 19 * total ps26) 4993 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws26_14 : testFn score26 (19999 * 19 * total ps26) 5377 83 = true := by
  decide +kernel

private theorem weights26 (w : Nat) (hw₁ : 1 ≤ w) (hw₂ : w < 1 + 5459) :
    100000 * partialSum w ps26 ≤ 19999 * (19 * w * total ps26) := by
  by_cases hsplit : w < 2689
  · by_cases hsplit : w < 1153
    · by_cases hsplit : w < 385
      · exact windowFn ps26 score26 (total ps26) score26_eq 1 384 w ws26_0 (by omega) (by omega)
      · by_cases hsplit : w < 769
        · exact windowFn ps26 score26 (total ps26) score26_eq 385 384 w ws26_1 (by omega) (by omega)
        · exact windowFn ps26 score26 (total ps26) score26_eq 769 384 w ws26_2 (by omega) (by omega)
    · by_cases hsplit : w < 1921
      · by_cases hsplit : w < 1537
        · exact windowFn ps26 score26 (total ps26) score26_eq 1153 384 w ws26_3 (by omega) (by omega)
        · exact windowFn ps26 score26 (total ps26) score26_eq 1537 384 w ws26_4 (by omega) (by omega)
      · by_cases hsplit : w < 2305
        · exact windowFn ps26 score26 (total ps26) score26_eq 1921 384 w ws26_5 (by omega) (by omega)
        · exact windowFn ps26 score26 (total ps26) score26_eq 2305 384 w ws26_6 (by omega) (by omega)
  · by_cases hsplit : w < 4225
    · by_cases hsplit : w < 3457
      · by_cases hsplit : w < 3073
        · exact windowFn ps26 score26 (total ps26) score26_eq 2689 384 w ws26_7 (by omega) (by omega)
        · exact windowFn ps26 score26 (total ps26) score26_eq 3073 384 w ws26_8 (by omega) (by omega)
      · by_cases hsplit : w < 3841
        · exact windowFn ps26 score26 (total ps26) score26_eq 3457 384 w ws26_9 (by omega) (by omega)
        · exact windowFn ps26 score26 (total ps26) score26_eq 3841 384 w ws26_10 (by omega) (by omega)
    · by_cases hsplit : w < 4993
      · by_cases hsplit : w < 4609
        · exact windowFn ps26 score26 (total ps26) score26_eq 4225 384 w ws26_11 (by omega) (by omega)
        · exact windowFn ps26 score26 (total ps26) score26_eq 4609 384 w ws26_12 (by omega) (by omega)
      · by_cases hsplit : w < 5377
        · exact windowFn ps26 score26 (total ps26) score26_eq 4993 384 w ws26_13 (by omega) (by omega)
        · exact windowFn ps26 score26 (total ps26) score26_eq 5377 83 w ws26_14 (by omega) (by omega)

private theorem group26 {M : Nat} (hlo : 531 ≤ M) (hhi : M ≤ 535) : Target M := by
  have hpieces : checkPieces 525 17 ps26 = true := by decide +kernel
  refine assemble (W := 5459) (by decide) (by decide +kernel) hpieces ?_ ?_ weights26 ?_
  · omega
  · omega
  · decide +kernel

private def ps27 : Pieces :=
  [(819839, 820506, 30646),
  (822853, 823669, 5330),
  (1213611, 1214441, 13262),
  (628765, 629353, 37000),
  (991941, 992262, 41712),
  (1225013, 1226166, 9485),
  (1204454, 1205025, 20337),
  (495655, 496008, 27960),
  (833582, 834620, 16212),
  (1206664, 1207298, 16196),
  (616051, 616513, 50723),
  (510547, 510807, 65908),
  (821343, 822121, 23941),
  (502124, 502524, 46193),
  (612582, 612959, 28208),
  (827448, 828377, 13430),
  (75720, 77597, 13310),
  (498398, 498810, 31354),
  (987328, 987581, 48097),
  (132324, 132542, 108121),
  (1215838, 1216732, 33940),
  (618373, 618890, 40922),
  (1209033, 1209733, 36905),
  (85154, 86755, 14934),
  (108739, 109649, 26196),
  (499326, 499751, 37743),
  (89871, 91334, 18639),
  (847706, 848382, 40354)]

private def score27 (w : Nat) : Nat :=
  Nat.add (share w 819839 820506 30646) (Nat.add (share w 822853 823669 5330) (Nat.add (share w 1213611 1214441 13262) (Nat.add (share w 628765 629353 37000) (Nat.add (share w 991941 992262 41712) (Nat.add (share w 1225013 1226166 9485) (Nat.add (share w 1204454 1205025 20337) (Nat.add (share w 495655 496008 27960) (Nat.add (share w 833582 834620 16212) (Nat.add (share w 1206664 1207298 16196) (Nat.add (share w 616051 616513 50723) (Nat.add (share w 510547 510807 65908) (Nat.add (share w 821343 822121 23941) (Nat.add (share w 502124 502524 46193) (Nat.add (share w 612582 612959 28208) (Nat.add (share w 827448 828377 13430) (Nat.add (share w 75720 77597 13310) (Nat.add (share w 498398 498810 31354) (Nat.add (share w 987328 987581 48097) (Nat.add (share w 132324 132542 108121) (Nat.add (share w 1215838 1216732 33940) (Nat.add (share w 618373 618890 40922) (Nat.add (share w 1209033 1209733 36905) (Nat.add (share w 85154 86755 14934) (Nat.add (share w 108739 109649 26196) (Nat.add (share w 499326 499751 37743) (Nat.add (share w 89871 91334 18639) (Nat.add (share w 847706 848382 40354) (0))))))))))))))))))))))))))))
private theorem score27_eq (w : Nat) : score27 w = partialSum w ps27 := rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws27_0 : testFn score27 (19999 * 19 * total ps27) 1 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws27_1 : testFn score27 (19999 * 19 * total ps27) 385 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws27_2 : testFn score27 (19999 * 19 * total ps27) 769 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws27_3 : testFn score27 (19999 * 19 * total ps27) 1153 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws27_4 : testFn score27 (19999 * 19 * total ps27) 1537 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws27_5 : testFn score27 (19999 * 19 * total ps27) 1921 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws27_6 : testFn score27 (19999 * 19 * total ps27) 2305 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws27_7 : testFn score27 (19999 * 19 * total ps27) 2689 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws27_8 : testFn score27 (19999 * 19 * total ps27) 3073 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws27_9 : testFn score27 (19999 * 19 * total ps27) 3457 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws27_10 : testFn score27 (19999 * 19 * total ps27) 3841 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws27_11 : testFn score27 (19999 * 19 * total ps27) 4225 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws27_12 : testFn score27 (19999 * 19 * total ps27) 4609 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws27_13 : testFn score27 (19999 * 19 * total ps27) 4993 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws27_14 : testFn score27 (19999 * 19 * total ps27) 5377 126 = true := by
  decide +kernel

private theorem weights27 (w : Nat) (hw₁ : 1 ≤ w) (hw₂ : w < 1 + 5502) :
    100000 * partialSum w ps27 ≤ 19999 * (19 * w * total ps27) := by
  by_cases hsplit : w < 2689
  · by_cases hsplit : w < 1153
    · by_cases hsplit : w < 385
      · exact windowFn ps27 score27 (total ps27) score27_eq 1 384 w ws27_0 (by omega) (by omega)
      · by_cases hsplit : w < 769
        · exact windowFn ps27 score27 (total ps27) score27_eq 385 384 w ws27_1 (by omega) (by omega)
        · exact windowFn ps27 score27 (total ps27) score27_eq 769 384 w ws27_2 (by omega) (by omega)
    · by_cases hsplit : w < 1921
      · by_cases hsplit : w < 1537
        · exact windowFn ps27 score27 (total ps27) score27_eq 1153 384 w ws27_3 (by omega) (by omega)
        · exact windowFn ps27 score27 (total ps27) score27_eq 1537 384 w ws27_4 (by omega) (by omega)
      · by_cases hsplit : w < 2305
        · exact windowFn ps27 score27 (total ps27) score27_eq 1921 384 w ws27_5 (by omega) (by omega)
        · exact windowFn ps27 score27 (total ps27) score27_eq 2305 384 w ws27_6 (by omega) (by omega)
  · by_cases hsplit : w < 4225
    · by_cases hsplit : w < 3457
      · by_cases hsplit : w < 3073
        · exact windowFn ps27 score27 (total ps27) score27_eq 2689 384 w ws27_7 (by omega) (by omega)
        · exact windowFn ps27 score27 (total ps27) score27_eq 3073 384 w ws27_8 (by omega) (by omega)
      · by_cases hsplit : w < 3841
        · exact windowFn ps27 score27 (total ps27) score27_eq 3457 384 w ws27_9 (by omega) (by omega)
        · exact windowFn ps27 score27 (total ps27) score27_eq 3841 384 w ws27_10 (by omega) (by omega)
    · by_cases hsplit : w < 4993
      · by_cases hsplit : w < 4609
        · exact windowFn ps27 score27 (total ps27) score27_eq 4225 384 w ws27_11 (by omega) (by omega)
        · exact windowFn ps27 score27 (total ps27) score27_eq 4609 384 w ws27_12 (by omega) (by omega)
      · by_cases hsplit : w < 5377
        · exact windowFn ps27 score27 (total ps27) score27_eq 4993 384 w ws27_13 (by omega) (by omega)
        · exact windowFn ps27 score27 (total ps27) score27_eq 5377 126 w ws27_14 (by omega) (by omega)

private theorem group27 {M : Nat} (hlo : 536 ≤ M) (hhi : M ≤ 540) : Target M := by
  have hpieces : checkPieces 530 17 ps27 = true := by decide +kernel
  refine assemble (W := 5502) (by decide) (by decide +kernel) hpieces ?_ ?_ weights27 ?_
  · omega
  · omega
  · decide +kernel

private def ps28 : Pieces :=
  [(93704, 95042, 15429),
  (815359, 815985, 32225),
  (1204785, 1205361, 27231),
  (849127, 849760, 13324),
  (1006738, 1007020, 41729),
  (624102, 624754, 24553),
  (1225285, 1226433, 6357),
  (1213876, 1214707, 34111),
  (1005832, 1006135, 8617),
  (1209331, 1210034, 24809),
  (1007709, 1007971, 43269),
  (506751, 507072, 31415),
  (75013, 76893, 7291),
  (65667, 67819, 13673),
  (636862, 637283, 30816),
  (819912, 820650, 28324),
  (612762, 613138, 34978),
  (103050, 104116, 10771),
  (1211673, 1212441, 38485),
  (98377, 99579, 20585),
  (809331, 809810, 18811),
  (613876, 614280, 19341),
  (500246, 500671, 56315),
  (816936, 817511, 24331),
  (822967, 823777, 33938),
  (627568, 628175, 48601),
  (503977, 504306, 44656),
  (628737, 629321, 22695),
  (489272, 489493, 80232),
  (510449, 510708, 30285),
  (416146, 416423, 32529)]

private def score28 (w : Nat) : Nat :=
  Nat.add (share w 93704 95042 15429) (Nat.add (share w 815359 815985 32225) (Nat.add (share w 1204785 1205361 27231) (Nat.add (share w 849127 849760 13324) (Nat.add (share w 1006738 1007020 41729) (Nat.add (share w 624102 624754 24553) (Nat.add (share w 1225285 1226433 6357) (Nat.add (share w 1213876 1214707 34111) (Nat.add (share w 1005832 1006135 8617) (Nat.add (share w 1209331 1210034 24809) (Nat.add (share w 1007709 1007971 43269) (Nat.add (share w 506751 507072 31415) (Nat.add (share w 75013 76893 7291) (Nat.add (share w 65667 67819 13673) (Nat.add (share w 636862 637283 30816) (Nat.add (share w 819912 820650 28324) (Nat.add (share w 612762 613138 34978) (Nat.add (share w 103050 104116 10771) (Nat.add (share w 1211673 1212441 38485) (Nat.add (share w 98377 99579 20585) (Nat.add (share w 809331 809810 18811) (Nat.add (share w 613876 614280 19341) (Nat.add (share w 500246 500671 56315) (Nat.add (share w 816936 817511 24331) (Nat.add (share w 822967 823777 33938) (Nat.add (share w 627568 628175 48601) (Nat.add (share w 503977 504306 44656) (Nat.add (share w 628737 629321 22695) (Nat.add (share w 489272 489493 80232) (Nat.add (share w 510449 510708 30285) (Nat.add (share w 416146 416423 32529) (0)))))))))))))))))))))))))))))))
private theorem score28_eq (w : Nat) : score28 w = partialSum w ps28 := rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws28_0 : testFn score28 (19999 * 19 * total ps28) 1 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws28_1 : testFn score28 (19999 * 19 * total ps28) 385 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws28_2 : testFn score28 (19999 * 19 * total ps28) 769 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws28_3 : testFn score28 (19999 * 19 * total ps28) 1153 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws28_4 : testFn score28 (19999 * 19 * total ps28) 1537 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws28_5 : testFn score28 (19999 * 19 * total ps28) 1921 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws28_6 : testFn score28 (19999 * 19 * total ps28) 2305 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws28_7 : testFn score28 (19999 * 19 * total ps28) 2689 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws28_8 : testFn score28 (19999 * 19 * total ps28) 3073 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws28_9 : testFn score28 (19999 * 19 * total ps28) 3457 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws28_10 : testFn score28 (19999 * 19 * total ps28) 3841 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws28_11 : testFn score28 (19999 * 19 * total ps28) 4225 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws28_12 : testFn score28 (19999 * 19 * total ps28) 4609 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws28_13 : testFn score28 (19999 * 19 * total ps28) 4993 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws28_14 : testFn score28 (19999 * 19 * total ps28) 5377 148 = true := by
  decide +kernel

private theorem weights28 (w : Nat) (hw₁ : 1 ≤ w) (hw₂ : w < 1 + 5524) :
    100000 * partialSum w ps28 ≤ 19999 * (19 * w * total ps28) := by
  by_cases hsplit : w < 2689
  · by_cases hsplit : w < 1153
    · by_cases hsplit : w < 385
      · exact windowFn ps28 score28 (total ps28) score28_eq 1 384 w ws28_0 (by omega) (by omega)
      · by_cases hsplit : w < 769
        · exact windowFn ps28 score28 (total ps28) score28_eq 385 384 w ws28_1 (by omega) (by omega)
        · exact windowFn ps28 score28 (total ps28) score28_eq 769 384 w ws28_2 (by omega) (by omega)
    · by_cases hsplit : w < 1921
      · by_cases hsplit : w < 1537
        · exact windowFn ps28 score28 (total ps28) score28_eq 1153 384 w ws28_3 (by omega) (by omega)
        · exact windowFn ps28 score28 (total ps28) score28_eq 1537 384 w ws28_4 (by omega) (by omega)
      · by_cases hsplit : w < 2305
        · exact windowFn ps28 score28 (total ps28) score28_eq 1921 384 w ws28_5 (by omega) (by omega)
        · exact windowFn ps28 score28 (total ps28) score28_eq 2305 384 w ws28_6 (by omega) (by omega)
  · by_cases hsplit : w < 4225
    · by_cases hsplit : w < 3457
      · by_cases hsplit : w < 3073
        · exact windowFn ps28 score28 (total ps28) score28_eq 2689 384 w ws28_7 (by omega) (by omega)
        · exact windowFn ps28 score28 (total ps28) score28_eq 3073 384 w ws28_8 (by omega) (by omega)
      · by_cases hsplit : w < 3841
        · exact windowFn ps28 score28 (total ps28) score28_eq 3457 384 w ws28_9 (by omega) (by omega)
        · exact windowFn ps28 score28 (total ps28) score28_eq 3841 384 w ws28_10 (by omega) (by omega)
    · by_cases hsplit : w < 4993
      · by_cases hsplit : w < 4609
        · exact windowFn ps28 score28 (total ps28) score28_eq 4225 384 w ws28_11 (by omega) (by omega)
        · exact windowFn ps28 score28 (total ps28) score28_eq 4609 384 w ws28_12 (by omega) (by omega)
      · by_cases hsplit : w < 5377
        · exact windowFn ps28 score28 (total ps28) score28_eq 4993 384 w ws28_13 (by omega) (by omega)
        · exact windowFn ps28 score28 (total ps28) score28_eq 5377 148 w ws28_14 (by omega) (by omega)

private theorem group28 {M : Nat} (hlo : 541 ≤ M) (hhi : M ≤ 545) : Target M := by
  have hpieces : checkPieces 535 17 ps28 = true := by decide +kernel
  refine assemble (W := 5524) (by decide) (by decide +kernel) hpieces ?_ ?_ weights28 ?_
  · omega
  · omega
  · decide +kernel

private def ps29 : Pieces :=
  [(92837, 94187, 29011),
  (502084, 502479, 17454),
  (1008530, 1008771, 85164),
  (74318, 76202, 6643),
  (829066, 830015, 14291),
  (1211949, 1212719, 34052),
  (815553, 816177, 22584),
  (506688, 507008, 35192),
  (1005778, 1006080, 19904),
  (821538, 822307, 42468),
  (88207, 89691, 14386),
  (612850, 613225, 27810),
  (416152, 416423, 34375),
  (1209770, 1210477, 14940),
  (818582, 819200, 22628),
  (134503, 134655, 32854),
  (844339, 845087, 14497),
  (987558, 987809, 41441),
  (620741, 621304, 41317),
  (1004874, 1005196, 49078),
  (617355, 617838, 28073),
  (1207445, 1208089, 36316),
  (500244, 500665, 22847),
  (621859, 622450, 37372),
  (97466, 98684, 22145),
  (998439, 998836, 41119),
  (811048, 811565, 28741),
  (636775, 637194, 25248),
  (632162, 632673, 35645),
  (1214266, 1215098, 36949)]

private def score29 (w : Nat) : Nat :=
  Nat.add (share w 92837 94187 29011) (Nat.add (share w 502084 502479 17454) (Nat.add (share w 1008530 1008771 85164) (Nat.add (share w 74318 76202 6643) (Nat.add (share w 829066 830015 14291) (Nat.add (share w 1211949 1212719 34052) (Nat.add (share w 815553 816177 22584) (Nat.add (share w 506688 507008 35192) (Nat.add (share w 1005778 1006080 19904) (Nat.add (share w 821538 822307 42468) (Nat.add (share w 88207 89691 14386) (Nat.add (share w 612850 613225 27810) (Nat.add (share w 416152 416423 34375) (Nat.add (share w 1209770 1210477 14940) (Nat.add (share w 818582 819200 22628) (Nat.add (share w 134503 134655 32854) (Nat.add (share w 844339 845087 14497) (Nat.add (share w 987558 987809 41441) (Nat.add (share w 620741 621304 41317) (Nat.add (share w 1004874 1005196 49078) (Nat.add (share w 617355 617838 28073) (Nat.add (share w 1207445 1208089 36316) (Nat.add (share w 500244 500665 22847) (Nat.add (share w 621859 622450 37372) (Nat.add (share w 97466 98684 22145) (Nat.add (share w 998439 998836 41119) (Nat.add (share w 811048 811565 28741) (Nat.add (share w 636775 637194 25248) (Nat.add (share w 632162 632673 35645) (Nat.add (share w 1214266 1215098 36949) (0))))))))))))))))))))))))))))))
private theorem score29_eq (w : Nat) : score29 w = partialSum w ps29 := rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws29_0 : testFn score29 (19999 * 19 * total ps29) 1 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws29_1 : testFn score29 (19999 * 19 * total ps29) 385 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws29_2 : testFn score29 (19999 * 19 * total ps29) 769 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws29_3 : testFn score29 (19999 * 19 * total ps29) 1153 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws29_4 : testFn score29 (19999 * 19 * total ps29) 1537 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws29_5 : testFn score29 (19999 * 19 * total ps29) 1921 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws29_6 : testFn score29 (19999 * 19 * total ps29) 2305 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws29_7 : testFn score29 (19999 * 19 * total ps29) 2689 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws29_8 : testFn score29 (19999 * 19 * total ps29) 3073 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws29_9 : testFn score29 (19999 * 19 * total ps29) 3457 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws29_10 : testFn score29 (19999 * 19 * total ps29) 3841 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws29_11 : testFn score29 (19999 * 19 * total ps29) 4225 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws29_12 : testFn score29 (19999 * 19 * total ps29) 4609 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws29_13 : testFn score29 (19999 * 19 * total ps29) 4993 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws29_14 : testFn score29 (19999 * 19 * total ps29) 5377 238 = true := by
  decide +kernel

private theorem weights29 (w : Nat) (hw₁ : 1 ≤ w) (hw₂ : w < 1 + 5614) :
    100000 * partialSum w ps29 ≤ 19999 * (19 * w * total ps29) := by
  by_cases hsplit : w < 2689
  · by_cases hsplit : w < 1153
    · by_cases hsplit : w < 385
      · exact windowFn ps29 score29 (total ps29) score29_eq 1 384 w ws29_0 (by omega) (by omega)
      · by_cases hsplit : w < 769
        · exact windowFn ps29 score29 (total ps29) score29_eq 385 384 w ws29_1 (by omega) (by omega)
        · exact windowFn ps29 score29 (total ps29) score29_eq 769 384 w ws29_2 (by omega) (by omega)
    · by_cases hsplit : w < 1921
      · by_cases hsplit : w < 1537
        · exact windowFn ps29 score29 (total ps29) score29_eq 1153 384 w ws29_3 (by omega) (by omega)
        · exact windowFn ps29 score29 (total ps29) score29_eq 1537 384 w ws29_4 (by omega) (by omega)
      · by_cases hsplit : w < 2305
        · exact windowFn ps29 score29 (total ps29) score29_eq 1921 384 w ws29_5 (by omega) (by omega)
        · exact windowFn ps29 score29 (total ps29) score29_eq 2305 384 w ws29_6 (by omega) (by omega)
  · by_cases hsplit : w < 4225
    · by_cases hsplit : w < 3457
      · by_cases hsplit : w < 3073
        · exact windowFn ps29 score29 (total ps29) score29_eq 2689 384 w ws29_7 (by omega) (by omega)
        · exact windowFn ps29 score29 (total ps29) score29_eq 3073 384 w ws29_8 (by omega) (by omega)
      · by_cases hsplit : w < 3841
        · exact windowFn ps29 score29 (total ps29) score29_eq 3457 384 w ws29_9 (by omega) (by omega)
        · exact windowFn ps29 score29 (total ps29) score29_eq 3841 384 w ws29_10 (by omega) (by omega)
    · by_cases hsplit : w < 4993
      · by_cases hsplit : w < 4609
        · exact windowFn ps29 score29 (total ps29) score29_eq 4225 384 w ws29_11 (by omega) (by omega)
        · exact windowFn ps29 score29 (total ps29) score29_eq 4609 384 w ws29_12 (by omega) (by omega)
      · by_cases hsplit : w < 5377
        · exact windowFn ps29 score29 (total ps29) score29_eq 4993 384 w ws29_13 (by omega) (by omega)
        · exact windowFn ps29 score29 (total ps29) score29_eq 5377 238 w ws29_14 (by omega) (by omega)

private theorem group29 {M : Nat} (hlo : 546 ≤ M) (hhi : M ≤ 550) : Target M := by
  have hpieces : checkPieces 540 17 ps29 = true := by decide +kernel
  refine assemble (W := 5614) (by decide) (by decide +kernel) hpieces ?_ ?_ weights29 ?_
  · omega
  · omega
  · decide +kernel

private def ps30 : Pieces :=
  [(850332, 850924, 10751),
  (1218985, 1219942, 23657),
  (848866, 849496, 28051),
  (844279, 845024, 17643),
  (78224, 79979, 7583),
  (996646, 997028, 31463),
  (1210057, 1210767, 22988),
  (82811, 84435, 16293),
  (1205593, 1206180, 14670),
  (91985, 93348, 12500),
  (624121, 624759, 11932),
  (821664, 822428, 24988),
  (1212356, 1213128, 43033),
  (992158, 992474, 72125),
  (133269, 133455, 122424),
  (998453, 998847, 33225),
  (1214521, 1215354, 23056),
  (497548, 497931, 44206),
  (818662, 819356, 16007),
  (493068, 493360, 50816),
  (620771, 621331, 53603),
  (617409, 617890, 37926),
  (96572, 97804, 23206),
  (861047, 861372, 20361),
  (1003890, 1004229, 59971),
  (105747, 106717, 15056),
  (847311, 847979, 38925),
  (634365, 634827, 46511)]

private def score30 (w : Nat) : Nat :=
  Nat.add (share w 850332 850924 10751) (Nat.add (share w 1218985 1219942 23657) (Nat.add (share w 848866 849496 28051) (Nat.add (share w 844279 845024 17643) (Nat.add (share w 78224 79979 7583) (Nat.add (share w 996646 997028 31463) (Nat.add (share w 1210057 1210767 22988) (Nat.add (share w 82811 84435 16293) (Nat.add (share w 1205593 1206180 14670) (Nat.add (share w 91985 93348 12500) (Nat.add (share w 624121 624759 11932) (Nat.add (share w 821664 822428 24988) (Nat.add (share w 1212356 1213128 43033) (Nat.add (share w 992158 992474 72125) (Nat.add (share w 133269 133455 122424) (Nat.add (share w 998453 998847 33225) (Nat.add (share w 1214521 1215354 23056) (Nat.add (share w 497548 497931 44206) (Nat.add (share w 818662 819356 16007) (Nat.add (share w 493068 493360 50816) (Nat.add (share w 620771 621331 53603) (Nat.add (share w 617409 617890 37926) (Nat.add (share w 96572 97804 23206) (Nat.add (share w 861047 861372 20361) (Nat.add (share w 1003890 1004229 59971) (Nat.add (share w 105747 106717 15056) (Nat.add (share w 847311 847979 38925) (Nat.add (share w 634365 634827 46511) (0))))))))))))))))))))))))))))
private theorem score30_eq (w : Nat) : score30 w = partialSum w ps30 := rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws30_0 : testFn score30 (19999 * 19 * total ps30) 1 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws30_1 : testFn score30 (19999 * 19 * total ps30) 385 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws30_2 : testFn score30 (19999 * 19 * total ps30) 769 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws30_3 : testFn score30 (19999 * 19 * total ps30) 1153 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws30_4 : testFn score30 (19999 * 19 * total ps30) 1537 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws30_5 : testFn score30 (19999 * 19 * total ps30) 1921 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws30_6 : testFn score30 (19999 * 19 * total ps30) 2305 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws30_7 : testFn score30 (19999 * 19 * total ps30) 2689 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws30_8 : testFn score30 (19999 * 19 * total ps30) 3073 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws30_9 : testFn score30 (19999 * 19 * total ps30) 3457 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws30_10 : testFn score30 (19999 * 19 * total ps30) 3841 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws30_11 : testFn score30 (19999 * 19 * total ps30) 4225 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws30_12 : testFn score30 (19999 * 19 * total ps30) 4609 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws30_13 : testFn score30 (19999 * 19 * total ps30) 4993 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws30_14 : testFn score30 (19999 * 19 * total ps30) 5377 290 = true := by
  decide +kernel

private theorem weights30 (w : Nat) (hw₁ : 1 ≤ w) (hw₂ : w < 1 + 5666) :
    100000 * partialSum w ps30 ≤ 19999 * (19 * w * total ps30) := by
  by_cases hsplit : w < 2689
  · by_cases hsplit : w < 1153
    · by_cases hsplit : w < 385
      · exact windowFn ps30 score30 (total ps30) score30_eq 1 384 w ws30_0 (by omega) (by omega)
      · by_cases hsplit : w < 769
        · exact windowFn ps30 score30 (total ps30) score30_eq 385 384 w ws30_1 (by omega) (by omega)
        · exact windowFn ps30 score30 (total ps30) score30_eq 769 384 w ws30_2 (by omega) (by omega)
    · by_cases hsplit : w < 1921
      · by_cases hsplit : w < 1537
        · exact windowFn ps30 score30 (total ps30) score30_eq 1153 384 w ws30_3 (by omega) (by omega)
        · exact windowFn ps30 score30 (total ps30) score30_eq 1537 384 w ws30_4 (by omega) (by omega)
      · by_cases hsplit : w < 2305
        · exact windowFn ps30 score30 (total ps30) score30_eq 1921 384 w ws30_5 (by omega) (by omega)
        · exact windowFn ps30 score30 (total ps30) score30_eq 2305 384 w ws30_6 (by omega) (by omega)
  · by_cases hsplit : w < 4225
    · by_cases hsplit : w < 3457
      · by_cases hsplit : w < 3073
        · exact windowFn ps30 score30 (total ps30) score30_eq 2689 384 w ws30_7 (by omega) (by omega)
        · exact windowFn ps30 score30 (total ps30) score30_eq 3073 384 w ws30_8 (by omega) (by omega)
      · by_cases hsplit : w < 3841
        · exact windowFn ps30 score30 (total ps30) score30_eq 3457 384 w ws30_9 (by omega) (by omega)
        · exact windowFn ps30 score30 (total ps30) score30_eq 3841 384 w ws30_10 (by omega) (by omega)
    · by_cases hsplit : w < 4993
      · by_cases hsplit : w < 4609
        · exact windowFn ps30 score30 (total ps30) score30_eq 4225 384 w ws30_11 (by omega) (by omega)
        · exact windowFn ps30 score30 (total ps30) score30_eq 4609 384 w ws30_12 (by omega) (by omega)
      · by_cases hsplit : w < 5377
        · exact windowFn ps30 score30 (total ps30) score30_eq 4993 384 w ws30_13 (by omega) (by omega)
        · exact windowFn ps30 score30 (total ps30) score30_eq 5377 290 w ws30_14 (by omega) (by omega)

private theorem group30 {M : Nat} (hlo : 551 ≤ M) (hhi : M ≤ 555) : Target M := by
  have hpieces : checkPieces 545 17 ps30 = true := by decide +kernel
  refine assemble (W := 5666) (by decide) (by decide +kernel) hpieces ?_ ?_ weights30 ?_
  · omega
  · omega
  · decide +kernel

private def ps31 : Pieces :=
  [(95694, 96940, 13071),
  (493129, 493421, 71674),
  (491384, 491639, 44207),
  (1210480, 1211194, 22104),
  (820269, 820995, 30412),
  (987779, 988029, 62977),
  (637671, 638064, 51474),
  (132058, 132276, 45982),
  (1001145, 1001539, 43035),
  (623024, 623631, 20646),
  (417662, 417915, 37503),
  (1214897, 1215732, 26107),
  (1003855, 1004191, 40410),
  (842630, 843407, 20148),
  (1208198, 1208851, 20430),
  (809968, 810450, 31040),
  (1221472, 1222488, 18906),
  (632058, 632510, 27913),
  (817371, 817942, 37456),
  (100240, 101357, 20552),
  (629768, 630316, 27009),
  (104785, 105774, 18200),
  (624127, 624761, 32511),
  (848697, 849324, 18537),
  (86603, 88106, 11118),
  (995809, 996138, 65413),
  (1212623, 1213397, 38590),
  (82058, 83689, 15970),
  (841149, 841965, 17517)]

private def score31 (w : Nat) : Nat :=
  Nat.add (share w 95694 96940 13071) (Nat.add (share w 493129 493421 71674) (Nat.add (share w 491384 491639 44207) (Nat.add (share w 1210480 1211194 22104) (Nat.add (share w 820269 820995 30412) (Nat.add (share w 987779 988029 62977) (Nat.add (share w 637671 638064 51474) (Nat.add (share w 132058 132276 45982) (Nat.add (share w 1001145 1001539 43035) (Nat.add (share w 623024 623631 20646) (Nat.add (share w 417662 417915 37503) (Nat.add (share w 1214897 1215732 26107) (Nat.add (share w 1003855 1004191 40410) (Nat.add (share w 842630 843407 20148) (Nat.add (share w 1208198 1208851 20430) (Nat.add (share w 809968 810450 31040) (Nat.add (share w 1221472 1222488 18906) (Nat.add (share w 632058 632510 27913) (Nat.add (share w 817371 817942 37456) (Nat.add (share w 100240 101357 20552) (Nat.add (share w 629768 630316 27009) (Nat.add (share w 104785 105774 18200) (Nat.add (share w 624127 624761 32511) (Nat.add (share w 848697 849324 18537) (Nat.add (share w 86603 88106 11118) (Nat.add (share w 995809 996138 65413) (Nat.add (share w 1212623 1213397 38590) (Nat.add (share w 82058 83689 15970) (Nat.add (share w 841149 841965 17517) (0)))))))))))))))))))))))))))))
private theorem score31_eq (w : Nat) : score31 w = partialSum w ps31 := rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws31_0 : testFn score31 (19999 * 19 * total ps31) 1 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws31_1 : testFn score31 (19999 * 19 * total ps31) 385 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws31_2 : testFn score31 (19999 * 19 * total ps31) 769 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws31_3 : testFn score31 (19999 * 19 * total ps31) 1153 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws31_4 : testFn score31 (19999 * 19 * total ps31) 1537 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws31_5 : testFn score31 (19999 * 19 * total ps31) 1921 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws31_6 : testFn score31 (19999 * 19 * total ps31) 2305 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws31_7 : testFn score31 (19999 * 19 * total ps31) 2689 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws31_8 : testFn score31 (19999 * 19 * total ps31) 3073 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws31_9 : testFn score31 (19999 * 19 * total ps31) 3457 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws31_10 : testFn score31 (19999 * 19 * total ps31) 3841 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws31_11 : testFn score31 (19999 * 19 * total ps31) 4225 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws31_12 : testFn score31 (19999 * 19 * total ps31) 4609 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws31_13 : testFn score31 (19999 * 19 * total ps31) 4993 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws31_14 : testFn score31 (19999 * 19 * total ps31) 5377 337 = true := by
  decide +kernel

private theorem weights31 (w : Nat) (hw₁ : 1 ≤ w) (hw₂ : w < 1 + 5713) :
    100000 * partialSum w ps31 ≤ 19999 * (19 * w * total ps31) := by
  by_cases hsplit : w < 2689
  · by_cases hsplit : w < 1153
    · by_cases hsplit : w < 385
      · exact windowFn ps31 score31 (total ps31) score31_eq 1 384 w ws31_0 (by omega) (by omega)
      · by_cases hsplit : w < 769
        · exact windowFn ps31 score31 (total ps31) score31_eq 385 384 w ws31_1 (by omega) (by omega)
        · exact windowFn ps31 score31 (total ps31) score31_eq 769 384 w ws31_2 (by omega) (by omega)
    · by_cases hsplit : w < 1921
      · by_cases hsplit : w < 1537
        · exact windowFn ps31 score31 (total ps31) score31_eq 1153 384 w ws31_3 (by omega) (by omega)
        · exact windowFn ps31 score31 (total ps31) score31_eq 1537 384 w ws31_4 (by omega) (by omega)
      · by_cases hsplit : w < 2305
        · exact windowFn ps31 score31 (total ps31) score31_eq 1921 384 w ws31_5 (by omega) (by omega)
        · exact windowFn ps31 score31 (total ps31) score31_eq 2305 384 w ws31_6 (by omega) (by omega)
  · by_cases hsplit : w < 4225
    · by_cases hsplit : w < 3457
      · by_cases hsplit : w < 3073
        · exact windowFn ps31 score31 (total ps31) score31_eq 2689 384 w ws31_7 (by omega) (by omega)
        · exact windowFn ps31 score31 (total ps31) score31_eq 3073 384 w ws31_8 (by omega) (by omega)
      · by_cases hsplit : w < 3841
        · exact windowFn ps31 score31 (total ps31) score31_eq 3457 384 w ws31_9 (by omega) (by omega)
        · exact windowFn ps31 score31 (total ps31) score31_eq 3841 384 w ws31_10 (by omega) (by omega)
    · by_cases hsplit : w < 4993
      · by_cases hsplit : w < 4609
        · exact windowFn ps31 score31 (total ps31) score31_eq 4225 384 w ws31_11 (by omega) (by omega)
        · exact windowFn ps31 score31 (total ps31) score31_eq 4609 384 w ws31_12 (by omega) (by omega)
      · by_cases hsplit : w < 5377
        · exact windowFn ps31 score31 (total ps31) score31_eq 4993 384 w ws31_13 (by omega) (by omega)
        · exact windowFn ps31 score31 (total ps31) score31_eq 5377 337 w ws31_14 (by omega) (by omega)

private theorem group31 {M : Nat} (hlo : 556 ≤ M) (hhi : M ≤ 560) : Target M := by
  have hpieces : checkPieces 550 17 ps31 = true := by decide +kernel
  refine assemble (W := 5713) (by decide) (by decide +kernel) hpieces ?_ ?_ weights31 ?_
  · omega
  · omega
  · decide +kernel

private def ps32 : Pieces :=
  [(627476, 628064, 31218),
  (1003821, 1004155, 33616),
  (1005623, 1005919, 21907),
  (416168, 416430, 66141),
  (624133, 624763, 31502),
  (491459, 491714, 60081),
  (631957, 632457, 51522),
  (987887, 988136, 27935),
  (81319, 82956, 7365),
  (1201986, 1202465, 46512),
  (613191, 613563, 10121),
  (76814, 78578, 12528),
  (499355, 499762, 34224),
  (85823, 87335, 13689),
  (1226150, 1227281, 22552),
  (807249, 807663, 61982),
  (1215144, 1215979, 33738),
  (994101, 994387, 31981),
  (817455, 818108, 40457),
  (506509, 506822, 65524),
  (820407, 821128, 34487),
  (842580, 843353, 13423),
  (415427, 415685, 32294),
  (818970, 819582, 20719),
  (497591, 497968, 43573),
  (1213016, 1213792, 30983),
  (612028, 612375, 19496),
  (72310, 74200, 4766),
  (99337, 100470, 31895)]

private def score32 (w : Nat) : Nat :=
  Nat.add (share w 627476 628064 31218) (Nat.add (share w 1003821 1004155 33616) (Nat.add (share w 1005623 1005919 21907) (Nat.add (share w 416168 416430 66141) (Nat.add (share w 624133 624763 31502) (Nat.add (share w 491459 491714 60081) (Nat.add (share w 631957 632457 51522) (Nat.add (share w 987887 988136 27935) (Nat.add (share w 81319 82956 7365) (Nat.add (share w 1201986 1202465 46512) (Nat.add (share w 613191 613563 10121) (Nat.add (share w 76814 78578 12528) (Nat.add (share w 499355 499762 34224) (Nat.add (share w 85823 87335 13689) (Nat.add (share w 1226150 1227281 22552) (Nat.add (share w 807249 807663 61982) (Nat.add (share w 1215144 1215979 33738) (Nat.add (share w 994101 994387 31981) (Nat.add (share w 817455 818108 40457) (Nat.add (share w 506509 506822 65524) (Nat.add (share w 820407 821128 34487) (Nat.add (share w 842580 843353 13423) (Nat.add (share w 415427 415685 32294) (Nat.add (share w 818970 819582 20719) (Nat.add (share w 497591 497968 43573) (Nat.add (share w 1213016 1213792 30983) (Nat.add (share w 612028 612375 19496) (Nat.add (share w 72310 74200 4766) (Nat.add (share w 99337 100470 31895) (0)))))))))))))))))))))))))))))
private theorem score32_eq (w : Nat) : score32 w = partialSum w ps32 := rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws32_0 : testFn score32 (19999 * 19 * total ps32) 1 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws32_1 : testFn score32 (19999 * 19 * total ps32) 385 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws32_2 : testFn score32 (19999 * 19 * total ps32) 769 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws32_3 : testFn score32 (19999 * 19 * total ps32) 1153 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws32_4 : testFn score32 (19999 * 19 * total ps32) 1537 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws32_5 : testFn score32 (19999 * 19 * total ps32) 1921 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws32_6 : testFn score32 (19999 * 19 * total ps32) 2305 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws32_7 : testFn score32 (19999 * 19 * total ps32) 2689 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws32_8 : testFn score32 (19999 * 19 * total ps32) 3073 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws32_9 : testFn score32 (19999 * 19 * total ps32) 3457 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws32_10 : testFn score32 (19999 * 19 * total ps32) 3841 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws32_11 : testFn score32 (19999 * 19 * total ps32) 4225 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws32_12 : testFn score32 (19999 * 19 * total ps32) 4609 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws32_13 : testFn score32 (19999 * 19 * total ps32) 4993 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws32_14 : testFn score32 (19999 * 19 * total ps32) 5377 371 = true := by
  decide +kernel

private theorem weights32 (w : Nat) (hw₁ : 1 ≤ w) (hw₂ : w < 1 + 5747) :
    100000 * partialSum w ps32 ≤ 19999 * (19 * w * total ps32) := by
  by_cases hsplit : w < 2689
  · by_cases hsplit : w < 1153
    · by_cases hsplit : w < 385
      · exact windowFn ps32 score32 (total ps32) score32_eq 1 384 w ws32_0 (by omega) (by omega)
      · by_cases hsplit : w < 769
        · exact windowFn ps32 score32 (total ps32) score32_eq 385 384 w ws32_1 (by omega) (by omega)
        · exact windowFn ps32 score32 (total ps32) score32_eq 769 384 w ws32_2 (by omega) (by omega)
    · by_cases hsplit : w < 1921
      · by_cases hsplit : w < 1537
        · exact windowFn ps32 score32 (total ps32) score32_eq 1153 384 w ws32_3 (by omega) (by omega)
        · exact windowFn ps32 score32 (total ps32) score32_eq 1537 384 w ws32_4 (by omega) (by omega)
      · by_cases hsplit : w < 2305
        · exact windowFn ps32 score32 (total ps32) score32_eq 1921 384 w ws32_5 (by omega) (by omega)
        · exact windowFn ps32 score32 (total ps32) score32_eq 2305 384 w ws32_6 (by omega) (by omega)
  · by_cases hsplit : w < 4225
    · by_cases hsplit : w < 3457
      · by_cases hsplit : w < 3073
        · exact windowFn ps32 score32 (total ps32) score32_eq 2689 384 w ws32_7 (by omega) (by omega)
        · exact windowFn ps32 score32 (total ps32) score32_eq 3073 384 w ws32_8 (by omega) (by omega)
      · by_cases hsplit : w < 3841
        · exact windowFn ps32 score32 (total ps32) score32_eq 3457 384 w ws32_9 (by omega) (by omega)
        · exact windowFn ps32 score32 (total ps32) score32_eq 3841 384 w ws32_10 (by omega) (by omega)
    · by_cases hsplit : w < 4993
      · by_cases hsplit : w < 4609
        · exact windowFn ps32 score32 (total ps32) score32_eq 4225 384 w ws32_11 (by omega) (by omega)
        · exact windowFn ps32 score32 (total ps32) score32_eq 4609 384 w ws32_12 (by omega) (by omega)
      · by_cases hsplit : w < 5377
        · exact windowFn ps32 score32 (total ps32) score32_eq 4993 384 w ws32_13 (by omega) (by omega)
        · exact windowFn ps32 score32 (total ps32) score32_eq 5377 371 w ws32_14 (by omega) (by omega)

private theorem group32 {M : Nat} (hlo : 561 ≤ M) (hhi : M ≤ 565) : Target M := by
  have hpieces : checkPieces 555 17 ps32 = true := by decide +kernel
  refine assemble (W := 5747) (by decide) (by decide +kernel) hpieces ?_ ?_ weights32 ?_
  · omega
  · omega
  · decide +kernel

private def ps33 : Pieces :=
  [(102914, 103938, 18942),
  (1007365, 1007623, 45243),
  (813273, 813822, 24802),
  (625235, 625858, 23109),
  (1232868, 1234168, 6897),
  (1003787, 1004118, 58985),
  (505553, 505878, 42869),
  (1213273, 1214050, 25956),
  (987993, 988241, 68265),
  (845430, 846125, 35697),
  (89521, 90917, 21602),
  (134164, 134320, 58230),
  (999358, 999765, 44087),
  (808925, 809374, 19969),
  (503800, 504118, 24651),
  (116307, 116959, 19717),
  (617621, 618093, 34049),
  (504700, 504997, 40938),
  (631907, 632405, 50047),
  (1211166, 1211886, 38304),
  (635225, 635659, 46739),
  (85057, 86577, 24731),
  (843985, 844718, 12586),
  (851394, 851945, 37844),
  (819045, 819729, 32940),
  (1208925, 1209586, 22412),
  (616548, 616995, 34357),
  (1215507, 1216342, 34099)]

private def score33 (w : Nat) : Nat :=
  Nat.add (share w 102914 103938 18942) (Nat.add (share w 1007365 1007623 45243) (Nat.add (share w 813273 813822 24802) (Nat.add (share w 625235 625858 23109) (Nat.add (share w 1232868 1234168 6897) (Nat.add (share w 1003787 1004118 58985) (Nat.add (share w 505553 505878 42869) (Nat.add (share w 1213273 1214050 25956) (Nat.add (share w 987993 988241 68265) (Nat.add (share w 845430 846125 35697) (Nat.add (share w 89521 90917 21602) (Nat.add (share w 134164 134320 58230) (Nat.add (share w 999358 999765 44087) (Nat.add (share w 808925 809374 19969) (Nat.add (share w 503800 504118 24651) (Nat.add (share w 116307 116959 19717) (Nat.add (share w 617621 618093 34049) (Nat.add (share w 504700 504997 40938) (Nat.add (share w 631907 632405 50047) (Nat.add (share w 1211166 1211886 38304) (Nat.add (share w 635225 635659 46739) (Nat.add (share w 85057 86577 24731) (Nat.add (share w 843985 844718 12586) (Nat.add (share w 851394 851945 37844) (Nat.add (share w 819045 819729 32940) (Nat.add (share w 1208925 1209586 22412) (Nat.add (share w 616548 616995 34357) (Nat.add (share w 1215507 1216342 34099) (0))))))))))))))))))))))))))))
private theorem score33_eq (w : Nat) : score33 w = partialSum w ps33 := rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws33_0 : testFn score33 (19999 * 19 * total ps33) 1 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws33_1 : testFn score33 (19999 * 19 * total ps33) 385 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws33_2 : testFn score33 (19999 * 19 * total ps33) 769 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws33_3 : testFn score33 (19999 * 19 * total ps33) 1153 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws33_4 : testFn score33 (19999 * 19 * total ps33) 1537 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws33_5 : testFn score33 (19999 * 19 * total ps33) 1921 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws33_6 : testFn score33 (19999 * 19 * total ps33) 2305 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws33_7 : testFn score33 (19999 * 19 * total ps33) 2689 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws33_8 : testFn score33 (19999 * 19 * total ps33) 3073 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws33_9 : testFn score33 (19999 * 19 * total ps33) 3457 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws33_10 : testFn score33 (19999 * 19 * total ps33) 3841 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws33_11 : testFn score33 (19999 * 19 * total ps33) 4225 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws33_12 : testFn score33 (19999 * 19 * total ps33) 4609 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws33_13 : testFn score33 (19999 * 19 * total ps33) 4993 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws33_14 : testFn score33 (19999 * 19 * total ps33) 5377 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws33_15 : testFn score33 (19999 * 19 * total ps33) 5761 60 = true := by
  decide +kernel

private theorem weights33 (w : Nat) (hw₁ : 1 ≤ w) (hw₂ : w < 1 + 5820) :
    100000 * partialSum w ps33 ≤ 19999 * (19 * w * total ps33) := by
  by_cases hsplit : w < 3073
  · by_cases hsplit : w < 1537
    · by_cases hsplit : w < 769
      · by_cases hsplit : w < 385
        · exact windowFn ps33 score33 (total ps33) score33_eq 1 384 w ws33_0 (by omega) (by omega)
        · exact windowFn ps33 score33 (total ps33) score33_eq 385 384 w ws33_1 (by omega) (by omega)
      · by_cases hsplit : w < 1153
        · exact windowFn ps33 score33 (total ps33) score33_eq 769 384 w ws33_2 (by omega) (by omega)
        · exact windowFn ps33 score33 (total ps33) score33_eq 1153 384 w ws33_3 (by omega) (by omega)
    · by_cases hsplit : w < 2305
      · by_cases hsplit : w < 1921
        · exact windowFn ps33 score33 (total ps33) score33_eq 1537 384 w ws33_4 (by omega) (by omega)
        · exact windowFn ps33 score33 (total ps33) score33_eq 1921 384 w ws33_5 (by omega) (by omega)
      · by_cases hsplit : w < 2689
        · exact windowFn ps33 score33 (total ps33) score33_eq 2305 384 w ws33_6 (by omega) (by omega)
        · exact windowFn ps33 score33 (total ps33) score33_eq 2689 384 w ws33_7 (by omega) (by omega)
  · by_cases hsplit : w < 4609
    · by_cases hsplit : w < 3841
      · by_cases hsplit : w < 3457
        · exact windowFn ps33 score33 (total ps33) score33_eq 3073 384 w ws33_8 (by omega) (by omega)
        · exact windowFn ps33 score33 (total ps33) score33_eq 3457 384 w ws33_9 (by omega) (by omega)
      · by_cases hsplit : w < 4225
        · exact windowFn ps33 score33 (total ps33) score33_eq 3841 384 w ws33_10 (by omega) (by omega)
        · exact windowFn ps33 score33 (total ps33) score33_eq 4225 384 w ws33_11 (by omega) (by omega)
    · by_cases hsplit : w < 5377
      · by_cases hsplit : w < 4993
        · exact windowFn ps33 score33 (total ps33) score33_eq 4609 384 w ws33_12 (by omega) (by omega)
        · exact windowFn ps33 score33 (total ps33) score33_eq 4993 384 w ws33_13 (by omega) (by omega)
      · by_cases hsplit : w < 5761
        · exact windowFn ps33 score33 (total ps33) score33_eq 5377 384 w ws33_14 (by omega) (by omega)
        · exact windowFn ps33 score33 (total ps33) score33_eq 5761 60 w ws33_15 (by omega) (by omega)

private theorem group33 {M : Nat} (hlo : 566 ≤ M) (hhi : M ≤ 570) : Target M := by
  have hpieces : checkPieces 560 17 ps33 = true := by decide +kernel
  refine assemble (W := 5820) (by decide) (by decide +kernel) hpieces ?_ ?_ weights33 ?_
  · omega
  · omega
  · decide +kernel

private def ps34 : Pieces :=
  [(610090, 610386, 32566),
  (992430, 992738, 34019),
  (820608, 821322, 21518),
  (88729, 90134, 23746),
  (810572, 811055, 31984),
  (504658, 504954, 81911),
  (842384, 843147, 46212),
  (417631, 417876, 63054),
  (632977, 633393, 38446),
  (79879, 81529, 11682),
  (503767, 504083, 45786),
  (1001989, 1002355, 54384),
  (845366, 846059, 22440),
  (501110, 501502, 27743),
  (75455, 77226, 17153),
  (110853, 111649, 21338),
  (132977, 133164, 53447),
  (623066, 623660, 7202),
  (819193, 819873, 27025),
  (1213652, 1214431, 37340),
  (617672, 618142, 25768),
  (1207124, 1207731, 19768),
  (1220055, 1221006, 26617),
  (615545, 615965, 29775),
  (638436, 638805, 54631),
  (1003753, 1004083, 60692),
  (1215745, 1216581, 40158)]

private def score34 (w : Nat) : Nat :=
  Nat.add (share w 610090 610386 32566) (Nat.add (share w 992430 992738 34019) (Nat.add (share w 820608 821322 21518) (Nat.add (share w 88729 90134 23746) (Nat.add (share w 810572 811055 31984) (Nat.add (share w 504658 504954 81911) (Nat.add (share w 842384 843147 46212) (Nat.add (share w 417631 417876 63054) (Nat.add (share w 632977 633393 38446) (Nat.add (share w 79879 81529 11682) (Nat.add (share w 503767 504083 45786) (Nat.add (share w 1001989 1002355 54384) (Nat.add (share w 845366 846059 22440) (Nat.add (share w 501110 501502 27743) (Nat.add (share w 75455 77226 17153) (Nat.add (share w 110853 111649 21338) (Nat.add (share w 132977 133164 53447) (Nat.add (share w 623066 623660 7202) (Nat.add (share w 819193 819873 27025) (Nat.add (share w 1213652 1214431 37340) (Nat.add (share w 617672 618142 25768) (Nat.add (share w 1207124 1207731 19768) (Nat.add (share w 1220055 1221006 26617) (Nat.add (share w 615545 615965 29775) (Nat.add (share w 638436 638805 54631) (Nat.add (share w 1003753 1004083 60692) (Nat.add (share w 1215745 1216581 40158) (0)))))))))))))))))))))))))))
private theorem score34_eq (w : Nat) : score34 w = partialSum w ps34 := rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws34_0 : testFn score34 (19999 * 19 * total ps34) 1 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws34_1 : testFn score34 (19999 * 19 * total ps34) 385 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws34_2 : testFn score34 (19999 * 19 * total ps34) 769 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws34_3 : testFn score34 (19999 * 19 * total ps34) 1153 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws34_4 : testFn score34 (19999 * 19 * total ps34) 1537 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws34_5 : testFn score34 (19999 * 19 * total ps34) 1921 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws34_6 : testFn score34 (19999 * 19 * total ps34) 2305 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws34_7 : testFn score34 (19999 * 19 * total ps34) 2689 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws34_8 : testFn score34 (19999 * 19 * total ps34) 3073 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws34_9 : testFn score34 (19999 * 19 * total ps34) 3457 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws34_10 : testFn score34 (19999 * 19 * total ps34) 3841 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws34_11 : testFn score34 (19999 * 19 * total ps34) 4225 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws34_12 : testFn score34 (19999 * 19 * total ps34) 4609 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws34_13 : testFn score34 (19999 * 19 * total ps34) 4993 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws34_14 : testFn score34 (19999 * 19 * total ps34) 5377 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws34_15 : testFn score34 (19999 * 19 * total ps34) 5761 112 = true := by
  decide +kernel

private theorem weights34 (w : Nat) (hw₁ : 1 ≤ w) (hw₂ : w < 1 + 5872) :
    100000 * partialSum w ps34 ≤ 19999 * (19 * w * total ps34) := by
  by_cases hsplit : w < 3073
  · by_cases hsplit : w < 1537
    · by_cases hsplit : w < 769
      · by_cases hsplit : w < 385
        · exact windowFn ps34 score34 (total ps34) score34_eq 1 384 w ws34_0 (by omega) (by omega)
        · exact windowFn ps34 score34 (total ps34) score34_eq 385 384 w ws34_1 (by omega) (by omega)
      · by_cases hsplit : w < 1153
        · exact windowFn ps34 score34 (total ps34) score34_eq 769 384 w ws34_2 (by omega) (by omega)
        · exact windowFn ps34 score34 (total ps34) score34_eq 1153 384 w ws34_3 (by omega) (by omega)
    · by_cases hsplit : w < 2305
      · by_cases hsplit : w < 1921
        · exact windowFn ps34 score34 (total ps34) score34_eq 1537 384 w ws34_4 (by omega) (by omega)
        · exact windowFn ps34 score34 (total ps34) score34_eq 1921 384 w ws34_5 (by omega) (by omega)
      · by_cases hsplit : w < 2689
        · exact windowFn ps34 score34 (total ps34) score34_eq 2305 384 w ws34_6 (by omega) (by omega)
        · exact windowFn ps34 score34 (total ps34) score34_eq 2689 384 w ws34_7 (by omega) (by omega)
  · by_cases hsplit : w < 4609
    · by_cases hsplit : w < 3841
      · by_cases hsplit : w < 3457
        · exact windowFn ps34 score34 (total ps34) score34_eq 3073 384 w ws34_8 (by omega) (by omega)
        · exact windowFn ps34 score34 (total ps34) score34_eq 3457 384 w ws34_9 (by omega) (by omega)
      · by_cases hsplit : w < 4225
        · exact windowFn ps34 score34 (total ps34) score34_eq 3841 384 w ws34_10 (by omega) (by omega)
        · exact windowFn ps34 score34 (total ps34) score34_eq 4225 384 w ws34_11 (by omega) (by omega)
    · by_cases hsplit : w < 5377
      · by_cases hsplit : w < 4993
        · exact windowFn ps34 score34 (total ps34) score34_eq 4609 384 w ws34_12 (by omega) (by omega)
        · exact windowFn ps34 score34 (total ps34) score34_eq 4993 384 w ws34_13 (by omega) (by omega)
      · by_cases hsplit : w < 5761
        · exact windowFn ps34 score34 (total ps34) score34_eq 5377 384 w ws34_14 (by omega) (by omega)
        · exact windowFn ps34 score34 (total ps34) score34_eq 5761 112 w ws34_15 (by omega) (by omega)

private theorem group34 {M : Nat} (hlo : 571 ≤ M) (hhi : M ≤ 575) : Target M := by
  have hpieces : checkPieces 565 17 ps34 = true := by decide +kernel
  refine assemble (W := 5872) (by decide) (by decide +kernel) hpieces ?_ ?_ weights34 ?_
  · omega
  · omega
  · decide +kernel

end RunnerCertificate

theorem OMA.solution : OMA.R_LonelyRunnerConjecture_lonely_runner_conjecture_R2_H3_R1_H1_R1_H4_R1_H3_R1_H3_R1.H1 := by
  intro M hlo hhi _h750
  by_cases hsplit : M < 486
  · by_cases hsplit : M < 441
    · by_cases hsplit : M < 421
      · by_cases hsplit : M < 411
        · by_cases hsplit : M < 406
          · exact RunnerCertificate.group0 (by omega) (by omega)
          · exact RunnerCertificate.group1 (by omega) (by omega)
        · by_cases hsplit : M < 416
          · exact RunnerCertificate.group2 (by omega) (by omega)
          · exact RunnerCertificate.group3 (by omega) (by omega)
      · by_cases hsplit : M < 431
        · by_cases hsplit : M < 426
          · exact RunnerCertificate.group4 (by omega) (by omega)
          · exact RunnerCertificate.group5 (by omega) (by omega)
        · by_cases hsplit : M < 436
          · exact RunnerCertificate.group6 (by omega) (by omega)
          · exact RunnerCertificate.group7 (by omega) (by omega)
    · by_cases hsplit : M < 461
      · by_cases hsplit : M < 451
        · by_cases hsplit : M < 446
          · exact RunnerCertificate.group8 (by omega) (by omega)
          · exact RunnerCertificate.group9 (by omega) (by omega)
        · by_cases hsplit : M < 456
          · exact RunnerCertificate.group10 (by omega) (by omega)
          · exact RunnerCertificate.group11 (by omega) (by omega)
      · by_cases hsplit : M < 471
        · by_cases hsplit : M < 466
          · exact RunnerCertificate.group12 (by omega) (by omega)
          · exact RunnerCertificate.group13 (by omega) (by omega)
        · by_cases hsplit : M < 476
          · exact RunnerCertificate.group14 (by omega) (by omega)
          · by_cases hsplit : M < 481
            · exact RunnerCertificate.group15 (by omega) (by omega)
            · exact RunnerCertificate.group16 (by omega) (by omega)
  · by_cases hsplit : M < 531
    · by_cases hsplit : M < 506
      · by_cases hsplit : M < 496
        · by_cases hsplit : M < 491
          · exact RunnerCertificate.group17 (by omega) (by omega)
          · exact RunnerCertificate.group18 (by omega) (by omega)
        · by_cases hsplit : M < 501
          · exact RunnerCertificate.group19 (by omega) (by omega)
          · exact RunnerCertificate.group20 (by omega) (by omega)
      · by_cases hsplit : M < 516
        · by_cases hsplit : M < 511
          · exact RunnerCertificate.group21 (by omega) (by omega)
          · exact RunnerCertificate.group22 (by omega) (by omega)
        · by_cases hsplit : M < 521
          · exact RunnerCertificate.group23 (by omega) (by omega)
          · by_cases hsplit : M < 526
            · exact RunnerCertificate.group24 (by omega) (by omega)
            · exact RunnerCertificate.group25 (by omega) (by omega)
    · by_cases hsplit : M < 551
      · by_cases hsplit : M < 541
        · by_cases hsplit : M < 536
          · exact RunnerCertificate.group26 (by omega) (by omega)
          · exact RunnerCertificate.group27 (by omega) (by omega)
        · by_cases hsplit : M < 546
          · exact RunnerCertificate.group28 (by omega) (by omega)
          · exact RunnerCertificate.group29 (by omega) (by omega)
      · by_cases hsplit : M < 561
        · by_cases hsplit : M < 556
          · exact RunnerCertificate.group30 (by omega) (by omega)
          · exact RunnerCertificate.group31 (by omega) (by omega)
        · by_cases hsplit : M < 566
          · exact RunnerCertificate.group32 (by omega) (by omega)
          · by_cases hsplit : M < 571
            · exact RunnerCertificate.group33 (by omega) (by omega)
            · exact RunnerCertificate.group34 (by omega) (by omega)



