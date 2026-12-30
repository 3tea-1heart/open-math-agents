import OMAReductions.R_mo_211315_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
mo-211315.R1.H3: Optimal 1000000 2000083 and Optimal 10000000 20000161.

Covering is proved by showing every half-cell [k / (2D), (k + 1) / (2D)] for 1 <= k <= 2D - 2
contains a prime quotient p / q with q <= Q. The kernel runs a bitwise Sieve of Eratosthenes
over Nat bitmasks and covers blocks of 16384 or 65536 half-cells at a time via shifted bitwise ORs,
closing the few remaining cells with pre-sieved prime boxes and a small fallback witness list.
Minimality uses x = 1 - (D + 1) / D^2, which forces a twin prime pair (q - 2, q) with 2D - 1 <= q < Q.
-/

namespace OMA.P_mo_211315_R1_H3
open OMA.S_mo_211315

/-! Core kernel checkers -/

def force {α : Sort _} (x : ℕ) (k : ℕ → α) : α :=
  Nat.rec (motive := fun _ => α) (k 0) (fun n _ => k (Nat.succ n)) x

theorem force_eq {α : Sort _} (x : ℕ) (k : ℕ → α) : force x k = k x := by
  cases x <;> rfl

def SP67 : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67]

def S1423 : ℕ := 0x200800020208200000000828008a20a08a00008020020a08220020208200808028000020820208228800020a00a00828028220020808208800208220200808800008a20008a20008028a00a00200800220220808820808020200808220028208a00800a20828208020a08200820000a00208808808008a20208828028020220208820808228020800228800200a20a08208028228800800a28028208820a00a08800228a20208828828208a20a08a28ac

def P1423 : List ℕ :=
[
  2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71,
  73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173,
  179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281,
  283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409,
  419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541,
  547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659,
  661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809,
  811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941,
  947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069,
  1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223,
  1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373,
  1381, 1399, 1409
]

def S4482 : ℕ := 0x200008208820000a00200208000200820200a00800000020208028028200a00a00a08020000020000a20008228000800828008200020a00000828208a00200000800008800a08a08800020220008028800200a00008220008028200000820808020220800228008000820808220800200a00800a00828228020800808000028a20200020000208000a00028028008800a08820828000000800a28000020220208008820028800000200028020000208800820020220008808028000000a08220008008020208200808000220808220008000a20a00200800220200a00828808228820808a00800200220200028008000020a08808020000800000220808008220008208008220a20800208828200000a00220820228000808a00020208800000800020200a20a00028008028a00208020008028020808a20808200000a00028000208200200a28820008000808008020028820000820820200a00200a20000028820000200828228220008808808220800808008008228a00800828808228800200800020208200000000828008a20a08a00008020020a08220020208200808028000020820208228800020a00a00828028220020808208800208220200808800008a20008a20008028a00a00200800220220808820808020200808220028208a00800a20828208020a08200820000a00208808808008a20208828028020220208820808228020800228800200a20a08208028228800800a28028208820a00a08800228a20208828828208a20a08a28ac

def P4482 : List ℕ :=
[
  2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71,
  73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173,
  179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281,
  283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409,
  419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541,
  547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659,
  661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809,
  811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941,
  947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069,
  1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223,
  1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373,
  1381, 1399, 1409, 1423, 1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511,
  1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619, 1621, 1627, 1637, 1657,
  1663, 1667, 1669, 1693, 1697, 1699, 1709, 1721, 1723, 1733, 1741, 1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811,
  1823, 1831, 1847, 1861, 1867, 1871, 1873, 1877, 1879, 1889, 1901, 1907, 1913, 1931, 1933, 1949, 1951, 1973, 1979, 1987,
  1993, 1997, 1999, 2003, 2011, 2017, 2027, 2029, 2039, 2053, 2063, 2069, 2081, 2083, 2087, 2089, 2099, 2111, 2113, 2129,
  2131, 2137, 2141, 2143, 2153, 2161, 2179, 2203, 2207, 2213, 2221, 2237, 2239, 2243, 2251, 2267, 2269, 2273, 2281, 2287,
  2293, 2297, 2309, 2311, 2333, 2339, 2341, 2347, 2351, 2357, 2371, 2377, 2381, 2383, 2389, 2393, 2399, 2411, 2417, 2423,
  2437, 2441, 2447, 2459, 2467, 2473, 2477, 2503, 2521, 2531, 2539, 2543, 2549, 2551, 2557, 2579, 2591, 2593, 2609, 2617,
  2621, 2633, 2647, 2657, 2659, 2663, 2671, 2677, 2683, 2687, 2689, 2693, 2699, 2707, 2711, 2713, 2719, 2729, 2731, 2741,
  2749, 2753, 2767, 2777, 2789, 2791, 2797, 2801, 2803, 2819, 2833, 2837, 2843, 2851, 2857, 2861, 2879, 2887, 2897, 2903,
  2909, 2917, 2927, 2939, 2953, 2957, 2963, 2969, 2971, 2999, 3001, 3011, 3019, 3023, 3037, 3041, 3049, 3061, 3067, 3079,
  3083, 3089, 3109, 3119, 3121, 3137, 3163, 3167, 3169, 3181, 3187, 3191, 3203, 3209, 3217, 3221, 3229, 3251, 3253, 3257,
  3259, 3271, 3299, 3301, 3307, 3313, 3319, 3323, 3329, 3331, 3343, 3347, 3359, 3361, 3371, 3373, 3389, 3391, 3407, 3413,
  3433, 3449, 3457, 3461, 3463, 3467, 3469, 3491, 3499, 3511, 3517, 3527, 3529, 3533, 3539, 3541, 3547, 3557, 3559, 3571,
  3581, 3583, 3593, 3607, 3613, 3617, 3623, 3631, 3637, 3643, 3659, 3671, 3673, 3677, 3691, 3697, 3701, 3709, 3719, 3727,
  3733, 3739, 3761, 3767, 3769, 3779, 3793, 3797, 3803, 3821, 3823, 3833, 3847, 3851, 3853, 3863, 3877, 3881, 3889, 3907,
  3911, 3917, 3919, 3923, 3929, 3931, 3943, 3947, 3967, 3989, 4001, 4003, 4007, 4013, 4019, 4021, 4027, 4049, 4051, 4057,
  4073, 4079, 4091, 4093, 4099, 4111, 4127, 4129, 4133, 4139, 4153, 4157, 4159, 4177, 4201, 4211, 4217, 4219, 4229, 4231,
  4241, 4243, 4253, 4259, 4261, 4271, 4273, 4283, 4289, 4297, 4327, 4337, 4339, 4349, 4357, 4363, 4373, 4391, 4397, 4409,
  4421, 4423, 4441, 4447, 4451, 4457, 4463, 4481
]

def trial (n : ℕ) (l : List ℕ) : Bool :=
  List.rec (motive := fun _ => Bool) true
    (fun d _ ih => Nat.blt n (d * d) || (!(Nat.beq (n % d) 0) && ih)) l

def isSorted : List ℕ → Bool
  | [] => true
  | [_] => true
  | a :: b :: t => Nat.ble a b && isSorted (b :: t)

def allGe2 (l : List ℕ) : Bool :=
  List.rec (motive := fun _ => Bool) true (fun d _ ih => Nat.ble 2 d && ih) l

def listToBM (l : List ℕ) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun d _ ih => ih ||| (1 <<< d)) l

def smallDiv (n : ℕ) (l : List ℕ) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun d _ ih => (Nat.blt d n && Nat.beq (n % d) 0) || ih) l

def allB (n : ℕ) (f : ℕ → Bool) : Bool :=
  Nat.rec (motive := fun _ => Bool) true (fun i ih => f i && ih) n

def repMask (k : ℕ) (mask : ℕ) : ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ)
    (fun _ acc => acc)
    (fun _ ih step acc =>
      force (step + step) fun step2 =>
      force ((acc ||| (acc <<< step)) &&& mask) fun acc' =>
      ih step2 acc') k

def log2Step (W d : ℕ) : ℕ :=
  if W ≤ d then 0
  else if W ≤ 2 * d then 1
  else if W ≤ 4 * d then 2
  else if W ≤ 8 * d then 3
  else if W ≤ 16 * d then 4
  else if W ≤ 32 * d then 5
  else if W ≤ 64 * d then 6
  else if W ≤ 128 * d then 7
  else if W ≤ 256 * d then 8
  else if W ≤ 512 * d then 9
  else if W ≤ 1024 * d then 10
  else if W ≤ 2048 * d then 11
  else if W ≤ 4096 * d then 12
  else if W ≤ 8192 * d then 13
  else if W ≤ 16384 * d then 14
  else if W ≤ 32768 * d then 15
  else if W ≤ 65536 * d then 16
  else 17

def precompMasks {α : Sort _} (W : ℕ) (ps : List ℕ) (k : List (ℕ × ℕ) → α) : α :=
  force ((1 <<< W) - 1) fun mask =>
  List.rec (motive := fun _ => List (ℕ × ℕ) → α) k
    (fun d _ ih acc =>
      force (repMask (log2Step W d) mask d 1) fun m => ih ((d, m) :: acc)) ps []

def precompMasksList (W : ℕ) (ps : List ℕ) : List (ℕ × ℕ) :=
  precompMasks W ps id

def sieveBlockPre (mask lo : ℕ) (ms : List (ℕ × ℕ)) : ℕ :=
  (List.rec (motive := fun _ => ℕ → ℕ) (fun c => c)
    (fun dm _ ih c =>
      force ((dm.1 - lo % dm.1) % dm.1) fun r =>
      force (c ||| ((dm.2 <<< r) &&& mask)) ih) ms 0) ^^^ mask

def sieveMulti (W nblocks lo : ℕ) (ms : List (ℕ × ℕ)) : ℕ :=
  force ((1 <<< W) - 1) fun maskW =>
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ) (fun _ _ acc => acc)
    (fun _ ih cur shift acc =>
      force (sieveBlockPre maskW cur ms) fun blk =>
      force (acc ||| (blk <<< shift)) fun acc' =>
      force (cur + W) fun cur' =>
      force (shift + W) fun shift' =>
      ih cur' shift' acc') nblocks lo 0 0

def sieveFrom0 (W B smallBM len : ℕ) (ms : List (ℕ × ℕ)) : ℕ :=
  force ((1 <<< len) - 1) fun maskL =>
  force ((1 <<< B) - 1) fun maskB =>
  force ((len - B + W - 1) / W) fun nb =>
  force (sieveMulti W nb B ms) fun hi =>
  ((smallBM &&& maskB) ||| (hi <<< B)) &&& maskL

def extractOffsets {α : Sort _} (bm R : ℕ) (k : List ℕ → α) : α :=
  Nat.rec (motive := fun _ => List ℕ → α) k
    (fun i ih acc =>
      force (R - 1 - i) fun idx =>
      cond (bm.testBit idx)
        (force (i + 1) fun r => ih (r :: acc))
        (ih acc)) R []

def extractOffsetsStride {α : Sort _} (bm R stride : ℕ) (k : List ℕ → α) : α :=
  extractOffsets bm R fun rs =>
    List.rec (motive := fun _ => ℕ → List ℕ → α) (fun _ acc => k acc)
      (fun r _ ih idx acc =>
        force (idx + 1) fun idx' =>
        cond (Nat.beq (idx % stride) 0)
          (ih idx' (r :: acc))
          (ih idx' acc)) rs 0 []

def applyOneR (M K KEnd W maskW Smax P_ext r : ℕ) (cov : ℕ) : ℕ :=
  force ((K * r) / M) fun s_lo =>
  force (((KEnd - 1) * r) / M) fun s_hi =>
  force (s_hi + 1 - s_lo) fun cnt =>
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ) (fun _ _ c => c)
    (fun _ ih s ms c =>
      force (ms + M) fun ms1 =>
      force ((ms + r - 1) / r) fun k1r =>
      force (cond (Nat.ble k1r K) K k1r) fun k1 =>
      force (ms1 / r) fun k2r =>
      force (cond (Nat.ble KEnd k2r) KEnd k2r) fun k2 =>
      force (s + 1) fun s' =>
      cond (Nat.blt k1 k2)
        (force (c ||| ((P_ext >>> (Smax - s)) &&& ((maskW >>> (W - (k2 - k1))) <<< (k1 - K)))) fun c' =>
         ih s' ms1 c')
        (ih s' ms1 c)) cnt s_lo (M * s_lo) cov

def applyOneR0 (M W maskW P0 r : ℕ) (cov : ℕ) : ℕ :=
  force (((W - 1) * r) / M) fun s_hi =>
  force (s_hi + 1) fun cnt =>
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ) (fun _ _ c => c)
    (fun _ ih s ms c =>
      force (ms + M) fun ms1 =>
      force ((ms + r - 1) / r) fun k1r =>
      force (cond (Nat.ble k1r 1) 1 k1r) fun k1 =>
      force (ms1 / r) fun k2r =>
      force (cond (Nat.ble W k2r) W k2r) fun k2 =>
      force (s + 1) fun s' =>
      cond (Nat.blt k1 k2)
        (force (c ||| ((P0 <<< s) &&& ((maskW >>> (W - (k2 - k1))) <<< k1))) fun c' =>
         ih s' ms1 c')
        (ih s' ms1 c)) cnt 0 0 cov

def coverBlock (M K KEnd W maskW Smax P_ext : ℕ) (rs : List ℕ) : ℕ :=
  List.rec (motive := fun _ => ℕ → ℕ) (fun c => c)
    (fun r _ ih c =>
      cond (Nat.beq c maskW) c
        (force (applyOneR M K KEnd W maskW Smax P_ext r c) ih)) rs 0

def coverBlock0 (M W maskW P0 : ℕ) (rs : List ℕ) : ℕ :=
  List.rec (motive := fun _ => ℕ → ℕ) (fun c => c)
    (fun r _ ih c =>
      cond (Nat.beq c maskW) c
        (force (applyOneR0 M W maskW P0 r c) ih)) rs 0

def applyFB (K W : ℕ) (fb : List (ℕ × ℕ × ℕ)) (cov : ℕ) : ℕ :=
  List.rec (motive := fun _ => ℕ → ℕ) (fun c => c)
    (fun t _ ih c =>
      cond (Nat.ble K t.1 && Nat.blt t.1 (K + W))
        (force (c ||| (1 <<< (t.1 - K))) ih)
        (ih c)) fb cov

def checkFBList (M Q : ℕ) (ps : List ℕ) (fb : List (ℕ × ℕ × ℕ)) : Bool :=
  List.rec (motive := fun _ => Bool) true
    (fun t _ ih =>
      Nat.ble 2 t.2.1 && Nat.ble t.2.1 Q && Nat.ble 2 t.2.2 && Nat.ble t.2.2 Q &&
      Nat.ble (t.1 * t.2.2) (M * t.2.1) && Nat.ble (M * t.2.1) ((t.1 + 1) * t.2.2) &&
      trial t.2.1 ps && trial t.2.2 ps && ih) fb

def checkBox (M Q k pBM pLo pLen qBM qLo qLen : ℕ) : Bool :=
  force ((k * qLo + M - 1) / M) fun p1a =>
  force (cond (Nat.ble p1a pLo) pLo p1a) fun p1b =>
  force (cond (Nat.ble p1b 2) 2 p1b) fun p1 =>
  force (((k + 1) * (qLo + qLen - 1)) / M) fun p2a =>
  force (pLo + pLen - 1) fun pMax =>
  force (cond (Nat.ble pMax p2a) pMax p2a) fun p2 =>
  cond (Nat.ble p1 p2 && Nat.blt 0 k)
    (force (p2 + 1 - p1) fun span =>
     force (cond (Nat.ble 400 span) 400 span) fun cnt =>
     force ((pBM >>> (p1 - pLo)) &&& ((1 <<< cnt) - 1)) fun pSlice =>
     force (cond (Nat.ble Q (qLo + qLen - 1)) Q (qLo + qLen - 1)) fun qHiCap =>
     force ((M * p1 + k) / (k + 1)) fun qMinA =>
     force (cond (Nat.ble qMinA qLo) qLo qMinA) fun qMin =>
     force ((M * (p1 + cnt - 1)) / k) fun qMaxA =>
     force (cond (Nat.ble qHiCap qMaxA) qHiCap qMaxA) fun qMax =>
     cond (Nat.ble qMin qMax)
       (force ((qBM >>> (qMin - qLo)) &&& ((1 <<< (qMax + 1 - qMin)) - 1)) fun qSlice =>
        Nat.rec (motive := fun _ => ℕ → ℕ → Bool) (fun _ _ => false)
          (fun _ ih p ps =>
            cond (Nat.beq ps 0) false
              (cond (Nat.beq (ps &&& 1) 1)
                (force ((M * p + k) / (k + 1)) fun q1a =>
                 force (cond (Nat.ble q1a qMin) qMin q1a) fun q1 =>
                 force ((M * p) / k) fun q2a =>
                 force (cond (Nat.ble qMax q2a) qMax q2a) fun q2 =>
                 cond (Nat.ble q1 q2)
                   (force ((qSlice >>> (q1 - qMin)) &&& ((1 <<< (q2 + 1 - q1)) - 1)) fun hit =>
                    cond (Nat.beq hit 0)
                      (force (p + 1) fun p' => force (ps >>> 1) fun ps' => ih p' ps')
                      true)
                   (force (p + 1) fun p' => force (ps >>> 1) fun ps' => ih p' ps'))
                (force (p + 1) fun p' => force (ps >>> 1) fun ps' => ih p' ps')))
          cnt p1 pSlice)
       false)
    false

def checkMissHalf (depth : ℕ) : ℕ → ℕ → (ℕ → Bool) → Bool :=
  Nat.rec (motive := fun _ => ℕ → ℕ → (ℕ → Bool) → Bool)
    (fun K miss f => Nat.beq miss 0 || f K)
    (fun d ih K miss f =>
      Nat.beq miss 0 ||
        (force (1 <<< d) fun h =>
         force ((1 <<< h) - 1) fun mh =>
         force (miss &&& mh) fun lo =>
         force (miss >>> h) fun hi =>
         force (K + h) fun Kh =>
         ih K lo f && ih Kh hi f))
    depth

def runBlock0 (M depth W B smallBM Rlo stride : ℕ) (ms : List (ℕ × ℕ))
    (fb : List (ℕ × ℕ × ℕ)) (checkK : ℕ → Bool) : Bool :=
  force ((1 <<< W) - 1) fun maskW =>
  force (sieveFrom0 W B smallBM W ms) fun P0 =>
  force ((Rlo + W - 1) / W) fun nbR =>
  force (sieveMulti W nbR (M - Rlo) ms) fun qbm =>
  extractOffsetsStride qbm Rlo stride fun rs =>
  force (applyFB 0 W fb (coverBlock0 M W maskW P0 rs ||| 1)) fun cov =>
  force ((cov &&& maskW) ^^^ maskW) fun miss =>
  checkMissHalf depth 0 miss checkK

def runChunk (M depth W R K0 nblocks : ℕ) (ms : List (ℕ × ℕ))
    (fb : List (ℕ × ℕ × ℕ)) (checkK : ℕ → Bool) : Bool :=
  force ((1 <<< W) - 1) fun maskW =>
  force ((1 <<< R) - 1) fun maskR =>
  force (sieveBlockPre maskR (M - R) ms) fun qbm =>
  extractOffsets qbm R fun rs =>
  force (sieveBlockPre maskR (K0 - R) ms) fun initTail =>
  Nat.rec (motive := fun _ => ℕ → ℕ → Bool) (fun _ _ => true)
    (fun _ ih K tail =>
      force (cond (Nat.ble (M - 1) (K + W)) (M - 1) (K + W)) fun KEnd =>
      cond (Nat.ble (M - 1) K) true
        (force (sieveBlockPre maskW K ms) fun curP =>
         force (tail ||| (curP <<< R)) fun P_ext =>
         force (coverBlock M K KEnd W maskW R P_ext rs) fun cov0 =>
         force (cond (Nat.beq (KEnd - K) W) maskW ((1 <<< (KEnd - K)) - 1)) fun activeMask =>
         force ((cov0 &&& activeMask) ^^^ activeMask) fun miss0 =>
         cond (Nat.beq miss0 0)
           (force (curP >>> (W - R)) fun nextTail =>
            force (K + W) fun K' => ih K' nextTail)
           (force (applyFB K W fb cov0) fun cov1 =>
            force ((cov1 &&& activeMask) ^^^ activeMask) fun miss1 =>
            cond (checkMissHalf depth K miss1 checkK)
              (force (curP >>> (W - R)) fun nextTail =>
               force (K + W) fun K' => ih K' nextTail)
              false)))
    nblocks K0 initTail

/-! Basic soundness lemmas -/

theorem ble_true_le {a b : ℕ} (h : Nat.ble a b = true) : a ≤ b := Nat.ble_eq.mp h

theorem ble_false_lt {a b : ℕ} (h : Nat.ble a b = false) : b < a := by
  by_contra hle
  push Not at hle
  rw [Nat.ble_eq.mpr hle] at h
  simp at h

theorem ble_eq_false_of_lt {a b : ℕ} (h : b < a) : Nat.ble a b = false := by
  cases hb : Nat.ble a b
  · rfl
  · have := Nat.ble_eq.mp hb; omega

def HalfCellCov (M Q k : ℕ) : Prop :=
  ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q ≤ Q ∧ k * q ≤ M * p ∧ M * p ≤ (k + 1) * q

theorem covers_of_halfCells (D Q : ℕ) (hD : 0 < D)
    (h : ∀ k, 1 ≤ k → k ≤ 2 * D - 2 → HalfCellCov (2 * D) Q k) :
    Covers ((1 : ℝ) / (D : ℝ)) Q := by
  intro x hx hx1
  have hDpos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
  have h2Dpos : (0 : ℝ) < 2 * (D : ℝ) := by linarith
  set k : ℕ := Nat.ceil (2 * (D : ℝ) * x) with hk_def
  have hkx : 2 * (D : ℝ) * x ≤ (k : ℝ) := Nat.le_ceil _
  have hkx_lt : (k : ℝ) < 2 * (D : ℝ) * x + 1 := Nat.ceil_lt_add_one (by positivity)
  have hk1 : 1 ≤ k := by
    by_contra hlt
    have hk0 : k = 0 := by omega
    rw [hk0] at hkx
    push_cast at hkx
    have : (0 : ℝ) < 2 * (D : ℝ) * x := by positivity
    linarith
  have hk2 : k ≤ 2 * D - 2 := by
    have hlt : 2 * (D : ℝ) * x < ((2 * D - 2 : ℕ) : ℝ) := by
      have h1 : (D : ℝ) * (x + 1 / (D : ℝ)) < (D : ℝ) * 1 := mul_lt_mul_of_pos_left hx1 hDpos
      have h2 : (D : ℝ) * (1 / (D : ℝ)) = 1 := by field_simp
      have h3 : 2 * (D : ℝ) * x + 2 < 2 * (D : ℝ) := by linarith
      have h4 : 2 ≤ 2 * D := by omega
      rw [Nat.cast_sub h4]
      push_cast
      linarith
    exact Nat.ceil_le.mpr (le_of_lt hlt)
  obtain ⟨p, q, hp, hq, hqQ, hlo, hhi⟩ := h k hk1 hk2
  refine ⟨p, q, hp, hq, hqQ, ?_, ?_⟩
  · have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq.pos
    rw [le_div_iff₀ hqpos]
    have hloR : (k : ℝ) * (q : ℝ) ≤ (2 * (D : ℝ)) * (p : ℝ) := by exact_mod_cast hlo
    have hxq : 2 * (D : ℝ) * x * (q : ℝ) ≤ (k : ℝ) * (q : ℝ) :=
      mul_le_mul_of_nonneg_right hkx (le_of_lt hqpos)
    nlinarith
  · have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq.pos
    rw [div_le_iff₀ hqpos]
    have hhiR : (2 * (D : ℝ)) * (p : ℝ) ≤ ((k : ℝ) + 1) * (q : ℝ) := by exact_mod_cast hhi
    have h1 : ((k : ℝ) + 1) * (q : ℝ) ≤ (2 * (D : ℝ) * x + 2) * (q : ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith) (le_of_lt hqpos)
    have h2 : (2 * (D : ℝ)) * (x + 1 / (D : ℝ)) = 2 * (D : ℝ) * x + 2 := by field_simp
    nlinarith

theorem isSorted_head_le : ∀ (a : ℕ) (t : List ℕ), isSorted (a :: t) = true → ∀ d ∈ t, a ≤ d
  | _, [], _, _, hd => by simp at hd
  | a, b :: t, h, d, hd => by
    simp only [isSorted, Bool.and_eq_true, Nat.ble_eq] at h
    rcases List.mem_cons.mp hd with rfl | hd
    · exact h.1
    · exact le_trans h.1 (isSorted_head_le b t h.2 d hd)

theorem isSorted_tail : ∀ (a : ℕ) (t : List ℕ), isSorted (a :: t) = true → isSorted t = true
  | _, [], _ => rfl
  | _, _ :: _, h => by simp only [isSorted, Bool.and_eq_true] at h; exact h.2

theorem trial_sound (n : ℕ) : ∀ l : List ℕ, isSorted l = true → trial n l = true → ∀ d ∈ l, n < d * d ∨ ¬ d ∣ n
  | [], _, _ => by simp
  | a :: t, hs, h => by
    have e : trial n (a :: t) = (Nat.blt n (a * a) || (!(Nat.beq (n % a) 0) && trial n t)) := rfl
    rw [e, Bool.or_eq_true] at h
    intro d hd
    rcases h with hlt | hrest
    · rw [Nat.blt_eq] at hlt
      rcases List.mem_cons.mp hd with rfl | hd
      · exact Or.inl hlt
      · have hale : a ≤ d := isSorted_head_le a t hs d hd
        exact Or.inl (lt_of_lt_of_le hlt (Nat.mul_le_mul hale hale))
    · rw [Bool.and_eq_true] at hrest
      rcases List.mem_cons.mp hd with rfl | hd
      · right
        intro hdv
        rw [Nat.mod_eq_zero_of_dvd hdv] at hrest
        simp at hrest
      · exact trial_sound n t (isSorted_tail a t hs) hrest.2 d hd

theorem allGe2_sound : ∀ l : List ℕ, allGe2 l = true → ∀ d ∈ l, 2 ≤ d
  | [], _ => by simp
  | a :: t, h => by
    have e : allGe2 (a :: t) = (Nat.ble 2 a && allGe2 t) := rfl
    rw [e, Bool.and_eq_true, Nat.ble_eq] at h
    intro d hd
    rcases List.mem_cons.mp hd with rfl | hd
    · exact h.1
    · exact allGe2_sound t h.2 d hd

theorem listToBM_mem : ∀ (l : List ℕ) (m : ℕ), (listToBM l).testBit m = true → m ∈ l
  | [], m, h => by simp [listToBM] at h
  | a :: t, m, h => by
    have e : listToBM (a :: t) = (listToBM t ||| (1 <<< a)) := rfl
    rw [e, Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with ht | ha
    · exact List.mem_cons_of_mem _ (listToBM_mem t m ht)
    · rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at ha
      have h0 : m - a = 0 := by
        by_contra hne
        cases hsub : m - a with
        | zero => exact absurd hsub hne
        | succ k => rw [hsub, Nat.testBit_succ] at ha; simp at ha
      have : m = a := by omega
      subst this
      exact List.mem_cons_self

theorem smallDiv_sound (n : ℕ) (l : List ℕ) (hl : ∀ e ∈ l, 2 ≤ e) (h : smallDiv n l = true) :
    ¬ n.Prime := by
  have key : ∀ xs : List ℕ, smallDiv n xs = true → ∃ d ∈ xs, d < n ∧ d ∣ n := by
    intro xs
    induction xs with
    | nil => intro h; simp [smallDiv] at h
    | cons a t ih =>
      intro h
      have e : smallDiv n (a :: t) = ((Nat.blt a n && Nat.beq (n % a) 0) || smallDiv n t) := rfl
      rw [e, Bool.or_eq_true, Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq] at h
      rcases h with ⟨h1, h2⟩ | h
      · exact ⟨a, List.mem_cons_self, h1, Nat.dvd_of_mod_eq_zero h2⟩
      · obtain ⟨d, hd, h3⟩ := ih h
        exact ⟨d, List.mem_cons_of_mem _ hd, h3⟩
  obtain ⟨d, hd, hlt, hdv⟩ := key l h
  have h2 := hl d hd
  intro hp
  rcases hp.eq_one_or_self_of_dvd d hdv with rfl | rfl <;> omega

theorem allB_sound (f : ℕ → Bool) : ∀ n, allB n f = true → ∀ i < n, f i = true
  | 0, _ => by intro i hi; omega
  | n + 1, h => by
    have e : allB (n + 1) f = (f n && allB n f) := rfl
    rw [e, Bool.and_eq_true] at h
    intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
    · exact allB_sound f n h.2 i hi
    · exact h.1

theorem prime_of_trial (B : ℕ) (ps : List ℕ) (hs : isSorted ps = true)
    (hPS : ∀ m < B, m.Prime → m ∈ ps)
    (n : ℕ) (h2 : 2 ≤ n) (hn : n < B * B) (ht : trial n ps = true) : n.Prime := by
  by_contra hp
  have hm := Nat.minFac_prime (show n ≠ 1 by omega)
  have hsq := Nat.minFac_sq_le_self (show 0 < n by omega) hp
  have hlt : n.minFac < B := by
    by_contra hge
    push Not at hge
    have : B * B ≤ n.minFac * n.minFac := Nat.mul_le_mul hge hge
    nlinarith
  rcases trial_sound n ps hs ht _ (hPS _ hlt hm) with h | h
  · nlinarith
  · exact h (Nat.minFac_dvd n)

theorem exists_testBit_of_ne_zero : ∀ x : ℕ, x ≠ 0 → ∃ j, x.testBit j = true := by
  intro x
  induction x using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases hodd : n % 2 = 1
    · exact ⟨0, by rw [Nat.testBit_zero]; simp [hodd]⟩
    · have hdiv_ne : n / 2 ≠ 0 := by omega
      have hdiv_lt : n / 2 < n := by omega
      obtain ⟨j, hj⟩ := ih (n / 2) hdiv_lt hdiv_ne
      exact ⟨j + 1, by rw [Nat.testBit_succ]; exact hj⟩

theorem testBit_mask (W i : ℕ) : (((1 <<< W) - 1).testBit i) = decide (i < W) := by
  rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one]

theorem testBit_mask_eq_true {W i : ℕ} : (((1 <<< W) - 1).testBit i = true) ↔ i < W := by
  rw [testBit_mask, decide_eq_true_eq]

theorem ceil_div_le_iff (a b c : ℕ) (hb : 0 < b) : (a + b - 1) / b ≤ c → a ≤ c * b := by
  intro h
  by_contra hlt
  push Not at hlt
  have hmul : (c + 1) * b = c * b + b := by ring
  have h1 : (c + 1) * b ≤ a + b - 1 := by omega
  have h2 : c + 1 ≤ (a + b - 1) / b := (Nat.le_div_iff_mul_le hb).mpr h1
  omega

theorem lt_div_imp_mul_le (a b c : ℕ) (hb : 0 < b) (h : c < a / b) : (c + 1) * b ≤ a :=
  (Nat.le_div_iff_mul_le hb).mp h

/-! Sieve soundness -/

theorem repMask_testBit (W : ℕ) : ∀ k step acc r,
    acc.testBit r = true → ∀ j < 2 ^ k, r + j * step < W →
    (repMask k ((1 <<< W) - 1) step acc).testBit (r + j * step) = true
  | 0, step, acc, r, hr, j, hj, _ => by
    have hj0 : j = 0 := by omega
    subst hj0
    simpa [repMask] using hr
  | k + 1, step, acc, r, hr, j, hj, hlt => by
    have e : repMask (k + 1) ((1 <<< W) - 1) step acc =
        repMask k ((1 <<< W) - 1) (step + step) ((acc ||| (acc <<< step)) &&& ((1 <<< W) - 1)) := by
      simp [repMask, force_eq]
    rw [e]
    set q := j / 2
    have hq : q < 2 ^ k := by
      have : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
      omega
    by_cases hpar : j % 2 = 0
    · have hjq : j = 2 * q := by omega
      have hrew : r + j * step = r + q * (step + step) := by rw [hjq]; ring
      have hrW : r < W := by omega
      rw [hrew]
      apply repMask_testBit W k (step + step) _ r _ q hq (by omega)
      rw [Nat.testBit_and, Nat.testBit_or, hr, testBit_mask_eq_true.mpr hrW]
      rfl
    · have hjq : j = 2 * q + 1 := by omega
      have hrew : r + j * step = (r + step) + q * (step + step) := by rw [hjq]; ring
      have hrsW : r + step < W := by
        have hstep_le : step ≤ j * step := by
          have : 1 ≤ j := by omega
          nlinarith
        omega
      rw [hrew]
      apply repMask_testBit W k (step + step) _ (r + step) _ q hq (by omega)
      rw [Nat.testBit_and, Nat.testBit_or, Nat.testBit_shiftLeft]
      have hge : step ≤ r + step := by omega
      have hsub : r + step - step = r := by omega
      simp [hge, hsub, hr, testBit_mask_eq_true.mpr hrsW]

theorem log2Step_spec (W d : ℕ) (hW : W ≤ 65536) (hd : 2 ≤ d) : W ≤ d * 2 ^ (log2Step W d) := by
  unfold log2Step
  by_cases h0 : W ≤ d; · simp only [if_pos h0]; norm_num; omega
  simp only [if_neg h0]
  by_cases h1 : W ≤ 2 * d; · simp only [if_pos h1]; norm_num; omega
  simp only [if_neg h1]
  by_cases h2 : W ≤ 4 * d; · simp only [if_pos h2]; norm_num; omega
  simp only [if_neg h2]
  by_cases h3 : W ≤ 8 * d; · simp only [if_pos h3]; norm_num; omega
  simp only [if_neg h3]
  by_cases h4 : W ≤ 16 * d; · simp only [if_pos h4]; norm_num; omega
  simp only [if_neg h4]
  by_cases h5 : W ≤ 32 * d; · simp only [if_pos h5]; norm_num; omega
  simp only [if_neg h5]
  by_cases h6 : W ≤ 64 * d; · simp only [if_pos h6]; norm_num; omega
  simp only [if_neg h6]
  by_cases h7 : W ≤ 128 * d; · simp only [if_pos h7]; norm_num; omega
  simp only [if_neg h7]
  by_cases h8 : W ≤ 256 * d; · simp only [if_pos h8]; norm_num; omega
  simp only [if_neg h8]
  by_cases h9 : W ≤ 512 * d; · simp only [if_pos h9]; norm_num; omega
  simp only [if_neg h9]
  by_cases h10 : W ≤ 1024 * d; · simp only [if_pos h10]; norm_num; omega
  simp only [if_neg h10]
  by_cases h11 : W ≤ 2048 * d; · simp only [if_pos h11]; norm_num; omega
  simp only [if_neg h11]
  by_cases h12 : W ≤ 4096 * d; · simp only [if_pos h12]; norm_num; omega
  simp only [if_neg h12]
  by_cases h13 : W ≤ 8192 * d; · simp only [if_pos h13]; norm_num; omega
  simp only [if_neg h13]
  by_cases h14 : W ≤ 16384 * d; · simp only [if_pos h14]; norm_num; omega
  simp only [if_neg h14]
  by_cases h15 : W ≤ 32768 * d; · simp only [if_pos h15]; norm_num; omega
  simp only [if_neg h15]
  by_cases h16 : W ≤ 65536 * d; · simp only [if_pos h16]; norm_num; omega
  simp only [if_neg h16]; norm_num; omega

theorem precompMasks_eq {α : Sort _} (W : ℕ) (ps : List ℕ) (k : List (ℕ × ℕ) → α) :
    precompMasks W ps k = k (precompMasksList W ps) := by
  unfold precompMasksList precompMasks
  rw [force_eq, force_eq]
  have aux : ∀ (l : List ℕ) (acc : List (ℕ × ℕ)) (f : List (ℕ × ℕ) → α),
      List.rec (motive := fun _ => List (ℕ × ℕ) → α) f
        (fun d _ ih a => force (repMask (log2Step W d) ((1 <<< W) - 1) d 1) fun m => ih ((d, m) :: a)) l acc =
      f (List.rec (motive := fun _ => List (ℕ × ℕ) → List (ℕ × ℕ)) id
        (fun d _ ih a => force (repMask (log2Step W d) ((1 <<< W) - 1) d 1) fun m => ih ((d, m) :: a)) l acc) := by
    intro l
    induction l with
    | nil => intro acc f; rfl
    | cons d t ih =>
      intro acc f
      change force _ (fun m => _) = f (force _ (fun m => _))
      rw [force_eq, force_eq]
      exact ih _ f
  exact aux ps [] k

theorem precompMasksList_spec (W : ℕ) (hW : W ≤ 65536) (ps : List ℕ) (hps : ∀ d ∈ ps, 2 ≤ d) :
    ∀ d ∈ ps, ∃ m, (d, m) ∈ precompMasksList W ps ∧ ∀ j, j * d < W → m.testBit (j * d) = true := by
  have stay : ∀ (ys : List ℕ) (a : List (ℕ × ℕ)) (p : ℕ × ℕ), p ∈ a →
      p ∈ List.rec (motive := fun _ => List (ℕ × ℕ) → List (ℕ × ℕ)) id
        (fun y _ ih' b => force (repMask (log2Step W y) ((1 <<< W) - 1) y 1) fun m => ih' ((y, m) :: b)) ys a := by
    intro ys
    induction ys with
    | nil => intro a p hp; exact hp
    | cons y yt ihy =>
      intro a p hp
      change p ∈ force _ (fun m => _)
      rw [force_eq]
      exact ihy _ p (List.mem_cons_of_mem _ hp)
  have aux : ∀ (l : List ℕ) (acc : List (ℕ × ℕ)),
      (∀ d ∈ l, 2 ≤ d) →
      ∀ d ∈ l, ∃ m, (d, m) ∈ List.rec (motive := fun _ => List (ℕ × ℕ) → List (ℕ × ℕ)) id
        (fun x _ ih a => force (repMask (log2Step W x) ((1 <<< W) - 1) x 1) fun m => ih ((x, m) :: a)) l acc ∧
        ∀ j, j * d < W → m.testBit (j * d) = true := by
    intro l
    induction l with
    | nil => intro acc _ d hd; simp at hd
    | cons x t ih =>
      intro acc hl d hd
      change ∃ m, (d, m) ∈ force _ (fun m => _) ∧ _
      have hx2 : 2 ≤ x := hl x List.mem_cons_self
      have hm_spec : ∀ j, j * x < W →
          (repMask (log2Step W x) ((1 <<< W) - 1) x 1).testBit (j * x) = true := by
        intro j hj
        have hpow := log2Step_spec W x hW hx2
        have hjlt : j < 2 ^ (log2Step W x) := by nlinarith
        have h0 : (1 : ℕ).testBit 0 = true := by decide
        have := repMask_testBit W (log2Step W x) x 1 0 h0 j hjlt (by omega)
        simpa using this
      rw [force_eq]
      rcases List.mem_cons.mp hd with rfl | hd
      · exact ⟨repMask (log2Step W d) ((1 <<< W) - 1) d 1, stay t _ _ List.mem_cons_self, hm_spec⟩
      · exact ih _ (fun y hy => hl y (List.mem_cons_of_mem _ hy)) d hd
  intro d hd
  unfold precompMasksList precompMasks
  rw [force_eq]
  exact aux ps [] hps d hd

theorem sieveLoop_mono (mask lo : ℕ) : ∀ (ms : List (ℕ × ℕ)) (c i : ℕ),
    c.testBit i = true →
    (List.rec (motive := fun _ => ℕ → ℕ) (fun x => x)
      (fun dm _ ih x => force ((dm.1 - lo % dm.1) % dm.1) fun r =>
        force (x ||| ((dm.2 <<< r) &&& mask)) ih) ms c).testBit i = true
  | [], c, i, hc => hc
  | dm :: t, c, i, hc => by
    change Nat.testBit (force _ fun r => force _ _) i = true
    rw [force_eq, force_eq]
    apply sieveLoop_mono mask lo t _ i
    rw [Nat.testBit_or, hc]
    rfl

theorem sieveLoop_hits (mask lo : ℕ) : ∀ (ms : List (ℕ × ℕ)) (c i : ℕ) (d m : ℕ),
    (d, m) ∈ ms →
    (((m <<< ((d - lo % d) % d)) &&& mask).testBit i = true) →
    (List.rec (motive := fun _ => ℕ → ℕ) (fun x => x)
      (fun dm _ ih x => force ((dm.1 - lo % dm.1) % dm.1) fun r =>
        force (x ||| ((dm.2 <<< r) &&& mask)) ih) ms c).testBit i = true
  | [], _, _, _, _, hmem, _ => by simp at hmem
  | dm :: t, c, i, d, m, hmem, hbit => by
    change Nat.testBit (force _ fun r => force _ _) i = true
    rw [force_eq, force_eq]
    rcases List.mem_cons.mp hmem with rfl | hmem
    · apply sieveLoop_mono mask lo t _ i
      rw [Nat.testBit_or, hbit]
      simp
    · exact sieveLoop_hits mask lo t _ i d m hmem hbit

theorem sieveBlockPre_zero_ge (L lo : ℕ) (ms : List (ℕ × ℕ)) (i : ℕ) (hi : L ≤ i) :
    (sieveBlockPre ((1 <<< L) - 1) lo ms).testBit i = false := by
  unfold sieveBlockPre
  rw [Nat.testBit_xor, testBit_mask, decide_eq_false (by omega), Bool.xor_false]
  have aux : ∀ (xs : List (ℕ × ℕ)) (c : ℕ), c.testBit i = false →
      (List.rec (motive := fun _ => ℕ → ℕ) (fun x => x)
        (fun dm _ ih x => force ((dm.1 - lo % dm.1) % dm.1) fun r =>
          force (x ||| ((dm.2 <<< r) &&& ((1 <<< L) - 1))) ih) xs c).testBit i = false := by
    intro xs
    induction xs with
    | nil => intro c hc; exact hc
    | cons dm t ih =>
      intro c hc
      change Nat.testBit (force _ fun r => force _ _) i = false
      rw [force_eq, force_eq]
      apply ih
      rw [Nat.testBit_or, hc, Nat.testBit_and, testBit_mask, decide_eq_false (by omega)]
      simp
  exact aux ms 0 (by simp)

theorem sieveBlockPre_sound (W L B lo : ℕ) (ps : List ℕ)
    (hPS : ∀ m < B, m.Prime → m ∈ ps) (hps2 : ∀ d ∈ ps, 2 ≤ d)
    (hW : W ≤ 65536) (hLW : L ≤ W) (hB : 2 ≤ B) (hlo : B ≤ lo) (hhi : lo + L ≤ B * B) :
    ∀ i < L, (sieveBlockPre ((1 <<< L) - 1) lo (precompMasksList W ps)).testBit i = true →
    (lo + i).Prime := by
  intro i hi hbit
  unfold sieveBlockPre at hbit
  rw [Nat.testBit_xor, testBit_mask_eq_true.mpr hi] at hbit
  have hfalse : (List.rec (motive := fun _ => ℕ → ℕ) (fun x => x)
      (fun dm _ ih x => force ((dm.1 - lo % dm.1) % dm.1) fun r =>
        force (x ||| ((dm.2 <<< r) &&& ((1 <<< L) - 1))) ih)
      (precompMasksList W ps) 0).testBit i = false := by
    cases h : (List.rec (motive := fun _ => ℕ → ℕ) (fun x => x)
      (fun dm _ ih x => force ((dm.1 - lo % dm.1) % dm.1) fun r =>
        force (x ||| ((dm.2 <<< r) &&& ((1 <<< L) - 1))) ih)
      (precompMasksList W ps) 0).testBit i
    · rfl
    · rw [h] at hbit; simp at hbit
  by_contra hnp
  have hm := Nat.minFac_prime (show lo + i ≠ 1 by omega)
  have hsq := Nat.minFac_sq_le_self (show 0 < lo + i by omega) hnp
  set d := (lo + i).minFac
  have hd_lt : d < B := by
    by_contra hge
    push Not at hge
    have : B * B ≤ d * d := Nat.mul_le_mul hge hge
    nlinarith
  have hd_mem : d ∈ ps := hPS d hd_lt hm
  obtain ⟨m, hm_mem, hm_spec⟩ := precompMasksList_spec W hW ps hps2 d hd_mem
  have hd_pos : 0 < d := hm.pos
  have hd_dvd : d ∣ lo + i := Nat.minFac_dvd (lo + i)
  set r := (d - lo % d) % d
  have hr_dvd : d ∣ lo + r := by
    have hmod : lo % d < d := Nat.mod_lt _ hd_pos
    by_cases h0 : lo % d = 0
    · have hr0 : r = 0 := by simp [r, h0]
      rw [hr0, add_zero]
      exact Nat.dvd_of_mod_eq_zero h0
    · have hreq : r = d - lo % d := Nat.mod_eq_of_lt (by omega)
      rw [hreq]
      have : (lo + (d - lo % d)) % d = 0 := by
        have h1 : lo = d * (lo / d) + lo % d := (Nat.div_add_mod lo d).symm
        have h2 : lo + (d - lo % d) = d * (lo / d + 1) := by rw [Nat.mul_add, Nat.mul_one]; omega
        rw [h2, Nat.mul_mod_right]
      exact Nat.dvd_of_mod_eq_zero this
  have hr_le : r ≤ i := by
    by_contra hlt
    push Not at hlt
    have hmod : lo % d < d := Nat.mod_lt _ hd_pos
    have hlo_ne : lo % d ≠ 0 := by
      intro h0
      have : r = 0 := by simp [r, h0]
      omega
    have hreq : r = d - lo % d := Nat.mod_eq_of_lt (by omega)
    have : (lo + i) % d = lo % d + i := by
      have h1 : lo = d * (lo / d) + lo % d := (Nat.div_add_mod lo d).symm
      have h2 : lo + i = d * (lo / d) + (lo % d + i) := by omega
      rw [h2, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    have h0 : (lo + i) % d = 0 := Nat.mod_eq_zero_of_dvd hd_dvd
    omega
  have hsub_dvd : d ∣ i - r := by
    have hsum : (lo + r) + (i - r) = lo + i := by omega
    rw [← hsum] at hd_dvd
    exact (Nat.dvd_add_right hr_dvd).mp hd_dvd
  obtain ⟨j, hj⟩ := hsub_dvd
  have hjd : j * d = i - r := by linarith
  have htrue : (((m <<< r) &&& ((1 <<< L) - 1)).testBit i) = true := by
    rw [Nat.testBit_and, Nat.testBit_shiftLeft, testBit_mask_eq_true.mpr hi]
    simp only [decide_eq_true hr_le, Bool.true_and, Bool.and_true]
    rw [← hjd]
    exact hm_spec j (by omega)
  have hhit := sieveLoop_hits ((1 <<< L) - 1) lo (precompMasksList W ps) 0 i d m hm_mem htrue
  rw [hfalse] at hhit
  simp at hhit

theorem sieveMulti_sound (W nblocks lo B : ℕ) (ps : List ℕ)
    (hPS : ∀ m < B, m.Prime → m ∈ ps) (hps2 : ∀ d ∈ ps, 2 ≤ d)
    (hW : W ≤ 65536) (hB : 2 ≤ B) (hlo : B ≤ lo) (hhi : lo + nblocks * W ≤ B * B) :
    ∀ i < nblocks * W, (sieveMulti W nblocks lo (precompMasksList W ps)).testBit i = true →
    (lo + i).Prime := by
  have aux : ∀ nb cur shift acc,
      B ≤ cur → cur + nb * W ≤ B * B →
      (∀ i < shift, acc.testBit i = true → (cur - shift + i).Prime) →
      (∀ i ≥ shift, acc.testBit i = false) →
      shift ≤ cur →
      ∀ i < shift + nb * W,
      (Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ) (fun _ _ a => a)
        (fun _ ih c sh a =>
          force (sieveBlockPre ((1 <<< W) - 1) c (precompMasksList W ps)) fun blk =>
          force (a ||| (blk <<< sh)) fun a' =>
          force (c + W) fun c' =>
          force (sh + W) fun sh' =>
          ih c' sh' a') nb cur shift acc).testBit i = true →
      (cur - shift + i).Prime := by
    intro nb
    induction nb with
    | zero =>
      intro cur shift acc _ _ hacc _ _ i hi hbit
      exact hacc i (by omega) hbit
    | succ nb ih =>
      intro cur shift acc hcur hlim hacc hacc0 hsc i hi hbit
      change Nat.testBit (force _ fun blk => force _ fun a' => force _ fun c' => force _ fun sh' => _) i = true at hbit
      rw [force_eq, force_eq, force_eq, force_eq] at hbit
      have hblk_hi : cur + W ≤ B * B := by
        have : 1 * W ≤ (nb + 1) * W := Nat.mul_le_mul_right W (by omega)
        omega
      have hcur_eq : cur + W - (shift + W) = cur - shift := by omega
      have hstep_lim : cur + W + nb * W = cur + (nb + 1) * W := by ring
      have hstep_i : shift + W + nb * W = shift + (nb + 1) * W := by ring
      rw [← hcur_eq]
      apply ih (cur + W) (shift + W) _ (by omega) (by omega) _ _ (by omega) i (by omega) hbit
      · intro j hj hbj
        rw [Nat.testBit_or, Bool.or_eq_true] at hbj
        rcases hbj with hbj | hbj
        · have hjlt : j < shift := by
            by_contra hge
            push Not at hge
            rw [hacc0 j hge] at hbj; simp at hbj
          rw [hcur_eq]
          exact hacc j hjlt hbj
        · rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at hbj
          have hsub : j - shift < W := by omega
          have hp := sieveBlockPre_sound W W B cur ps hPS hps2 hW (le_refl W) hB hcur hblk_hi (j - shift) hsub hbj.2
          have heq : cur + (j - shift) = cur + W - (shift + W) + j := by omega
          rwa [heq] at hp
      · intro j hj
        rw [Nat.testBit_or, hacc0 j (by omega), Bool.false_or, Nat.testBit_shiftLeft]
        have hge : shift ≤ j := by omega
        simp only [decide_eq_true hge, Bool.true_and]
        exact sieveBlockPre_zero_ge W cur _ (j - shift) (by omega)
  unfold sieveMulti
  rw [force_eq]
  intro i hi hbit
  have := aux nblocks lo 0 0 hlo hhi (fun _ h => by omega) (fun _ _ => by simp) (by omega) i (by omega) hbit
  simpa using this

theorem sieveFrom0_sound (W B smallBM len : ℕ) (ps : List ℕ)
    (hSmall : ∀ n < B, smallBM.testBit n = true → n.Prime)
    (hPS : ∀ m < B, m.Prime → m ∈ ps) (hps2 : ∀ d ∈ ps, 2 ≤ d)
    (hWpos : 0 < W) (hW : W ≤ 65536) (hB : 2 ≤ B) (hBl : B ≤ len)
    (hhi : B + ((len - B + W - 1) / W) * W ≤ B * B) :
    ∀ i < len, (sieveFrom0 W B smallBM len (precompMasksList W ps)).testBit i = true → i.Prime := by
  intro i hi hbit
  unfold sieveFrom0 at hbit
  rw [force_eq, force_eq, force_eq, force_eq] at hbit
  rw [Nat.testBit_and, Nat.testBit_or, Bool.and_eq_true, Bool.or_eq_true] at hbit
  rcases hbit.1 with h1 | h2
  · rw [Nat.testBit_and, Bool.and_eq_true, testBit_mask_eq_true] at h1
    exact hSmall i h1.2 h1.1
  · rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at h2
    have hceil : len - B ≤ ((len - B + W - 1) / W) * W := ceil_div_le_iff (len - B) W _ hWpos (le_refl _)
    have hsub : i - B < ((len - B + W - 1) / W) * W := by omega
    have hp := sieveMulti_sound W ((len - B + W - 1) / W) B B ps hPS hps2 hW hB (le_refl B) hhi (i - B) hsub h2.2
    rwa [show B + (i - B) = i by omega] at hp

/-! Shift-OR, Box, FB, and Chunk soundness -/

theorem extractOffsets_spec {α : Sort _} (bm R : ℕ) (k : List ℕ → α) :
    ∃ rs, extractOffsets bm R k = k rs ∧ ∀ r ∈ rs, 1 ≤ r ∧ r ≤ R ∧ bm.testBit (R - r) = true := by
  have aux : ∀ n acc,
      (∀ r ∈ acc, 1 ≤ r ∧ r ≤ R ∧ bm.testBit (R - r) = true) →
      n ≤ R →
      ∃ rs, Nat.rec (motive := fun _ => List ℕ → α) k
        (fun i ih a => force (R - 1 - i) fun idx =>
          cond (bm.testBit idx) (force (i + 1) fun r => ih (r :: a)) (ih a)) n acc = k rs ∧
        ∀ r ∈ rs, 1 ≤ r ∧ r ≤ R ∧ bm.testBit (R - r) = true := by
    intro n
    induction n with
    | zero => intro acc hacc _; exact ⟨acc, rfl, hacc⟩
    | succ n ih =>
      intro acc hacc hle
      change ∃ rs, (force _ fun idx => cond (bm.testBit idx) (force _ fun r => _) _) = k rs ∧ _
      rw [force_eq]
      cases hb : bm.testBit (R - 1 - n)
      · simp only [cond_false]
        exact ih acc hacc (by omega)
      · simp only [cond_true]
        rw [force_eq]
        apply ih ((n + 1) :: acc) _ (by omega)
        intro r hr
        rcases List.mem_cons.mp hr with rfl | hr
        · refine ⟨by omega, by omega, ?_⟩
          have : R - (n + 1) = R - 1 - n := by omega
          rwa [this]
        · exact hacc r hr
  exact aux R [] (by simp) (le_refl R)

theorem extractOffsetsStride_spec {α : Sort _} (bm R stride : ℕ) (k : List ℕ → α) :
    ∃ rs, extractOffsetsStride bm R stride k = k rs ∧
      ∀ r ∈ rs, 1 ≤ r ∧ r ≤ R ∧ bm.testBit (R - r) = true := by
  unfold extractOffsetsStride
  obtain ⟨rs0, hrs0_eq, hrs0_spec⟩ := extractOffsets_spec bm R _
  rw [hrs0_eq]
  have aux : ∀ (l : List ℕ) (idx : ℕ) (acc : List ℕ),
      (∀ r ∈ l, 1 ≤ r ∧ r ≤ R ∧ bm.testBit (R - r) = true) →
      (∀ r ∈ acc, 1 ≤ r ∧ r ≤ R ∧ bm.testBit (R - r) = true) →
      ∃ rs, List.rec (motive := fun _ => ℕ → List ℕ → α) (fun _ a => k a)
        (fun r _ ih i a => force (i + 1) fun i' =>
          cond (Nat.beq (i % stride) 0) (ih i' (r :: a)) (ih i' a)) l idx acc = k rs ∧
        ∀ r ∈ rs, 1 ≤ r ∧ r ≤ R ∧ bm.testBit (R - r) = true := by
    intro l
    induction l with
    | nil => intro _ acc _ hacc; exact ⟨acc, rfl, hacc⟩
    | cons r t ih =>
      intro idx acc hl hacc
      change ∃ rs, (force _ fun i' => cond (Nat.beq (idx % stride) 0) _ _) = k rs ∧ _
      rw [force_eq]
      cases hb : Nat.beq (idx % stride) 0
      · simp only [cond_false]
        exact ih (idx + 1) acc (fun x hx => hl x (List.mem_cons_of_mem _ hx)) hacc
      · simp only [cond_true]
        apply ih (idx + 1) (r :: acc) (fun x hx => hl x (List.mem_cons_of_mem _ hx))
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hl x List.mem_cons_self
        · exact hacc x hx
  exact aux rs0 0 [] hrs0_spec (by simp)

set_option maxHeartbeats 0 in
theorem applyOneR_sound (M Q K KEnd W Smax P_ext r cov : ℕ)
    (_hM : 0 < M) (hKEnd_le : KEnd ≤ M) (hKEnd_hi : KEnd ≤ K + W) (hK_lt : K < KEnd)
    (hSK : Smax ≤ K) (hr0 : 0 < r) (hrS : r ≤ Smax) (hrM : r < M)
    (hqP : (M - r).Prime) (hqQ : M - r ≤ Q)
    (hPext : ∀ j, P_ext.testBit j = true → (K - Smax + j).Prime)
    (hcov : ∀ i < W, cov.testBit i = true → HalfCellCov M Q (K + i)) :
    ∀ i < W, (applyOneR M K KEnd W ((1 <<< W) - 1) Smax P_ext r cov).testBit i = true →
    HalfCellCov M Q (K + i) := by
  unfold applyOneR
  rw [force_eq, force_eq, force_eq]
  have aux : ∀ cnt s ms c,
      ms = M * s →
      s + cnt ≤ ((KEnd - 1) * r) / M + 1 →
      (∀ i < W, c.testBit i = true → HalfCellCov M Q (K + i)) →
      ∀ i < W,
      (Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ) (fun _ _ x => x)
        (fun _ ih s0 ms0 c0 =>
          force (ms0 + M) fun ms1 =>
          force ((ms0 + r - 1) / r) fun k1r =>
          force (cond (Nat.ble k1r K) K k1r) fun k1 =>
          force (ms1 / r) fun k2r =>
          force (cond (Nat.ble KEnd k2r) KEnd k2r) fun k2 =>
          force (s0 + 1) fun s' =>
          cond (Nat.blt k1 k2)
            (force (c0 ||| ((P_ext >>> (Smax - s0)) &&& ((((1 <<< W) - 1) >>> (W - (k2 - k1))) <<< (k1 - K)))) fun c' =>
             ih s' ms1 c')
            (ih s' ms1 c0)) cnt s ms c).testBit i = true →
      HalfCellCov M Q (K + i) := by
    intro cnt
    induction cnt with
    | zero => intro s ms c _ _ hc i hi hbit; exact hc i hi hbit
    | succ cnt ih =>
      intro s ms c hms hslim hc i hi hbit
      change Nat.testBit (force _ fun ms1 => force _ fun k1r => force _ fun k1 => force _ fun k2r => force _ fun k2 => force _ fun s' => _) i = true at hbit
      rw [force_eq, force_eq, force_eq, force_eq, force_eq, force_eq] at hbit
      set k1r := (ms + r - 1) / r
      set k1 := cond (Nat.ble k1r K) K k1r
      set k2r := (ms + M) / r
      set k2 := cond (Nat.ble KEnd k2r) KEnd k2r
      have hms1 : ms + M = M * (s + 1) := by rw [hms]; ring
      cases hlt : Nat.blt k1 k2
      · rw [hlt, cond_false] at hbit
        exact ih (s + 1) (ms + M) c hms1 (by omega) hc i hi hbit
      · rw [hlt, cond_true, force_eq] at hbit
        apply ih (s + 1) (ms + M) _ hms1 (by omega) _ i hi hbit
        intro j hj hbj
        rw [Nat.testBit_or, Bool.or_eq_true] at hbj
        rcases hbj with hbj | hbj
        · exact hc j hj hbj
        · rw [Nat.testBit_and, Bool.and_eq_true] at hbj
          obtain ⟨hpbit, hmbit⟩ := hbj
          rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at hmbit
          obtain ⟨hj1, hmbit2⟩ := hmbit
          rw [Nat.testBit_shiftRight, testBit_mask_eq_true] at hmbit2
          have hk1_ge_K : K ≤ k1 := by
            simp only [k1]; cases hb : Nat.ble k1r K
            · simp only [cond_false]; exact le_of_lt (ble_false_lt hb)
            · simp only [cond_true]; exact le_refl K
          have hk1_ge_r : k1r ≤ k1 := by
            simp only [k1]; cases hb : Nat.ble k1r K
            · simp only [cond_false]; exact le_refl k1r
            · simp only [cond_true]; exact ble_true_le hb
          have hk2_le_E : k2 ≤ KEnd := by
            simp only [k2]; cases hb : Nat.ble KEnd k2r
            · simp only [cond_false]; exact le_of_lt (ble_false_lt hb)
            · simp only [cond_true]; exact le_refl KEnd
          have hk2_le_r : k2 ≤ k2r := by
            simp only [k2]; cases hb : Nat.ble KEnd k2r
            · simp only [cond_false]; exact le_refl k2r
            · simp only [cond_true]; exact ble_true_le hb
          have hlen_le_W : k2 - k1 ≤ W := by omega
          have hk_ge_k1 : k1 ≤ K + j := by omega
          have hk_lt_k2 : K + j < k2 := by omega
          have hs_le_S : s ≤ Smax := by
            have h1 : ((KEnd - 1) * r) / M ≤ r := by
              apply Nat.div_le_of_le_mul
              have : KEnd - 1 ≤ M := by omega
              nlinarith
            omega
          rw [Nat.testBit_shiftRight] at hpbit
          have hprime : (K - Smax + (Smax - s + j)).Prime := hPext _ hpbit
          have hp_eq : K - Smax + (Smax - s + j) = K + j - s := by omega
          rw [hp_eq] at hprime
          have hms_le : M * s ≤ (K + j) * r := by
            have h1 : (M * s + r - 1) / r ≤ K + j := by rw [← hms]; exact le_trans hk1_ge_r hk_ge_k1
            exact ceil_div_le_iff (M * s) r (K + j) hr0 h1
          have hkr_le : (K + j + 1) * r ≤ M * (s + 1) := by
            have h1 : K + j < (M * (s + 1)) / r := by rw [← hms1]; exact lt_of_lt_of_le hk_lt_k2 hk2_le_r
            exact lt_div_imp_mul_le (M * (s + 1)) r (K + j) hr0 h1
          refine ⟨K + j - s, M - r, hprime, hqP, hqQ, ?_, ?_⟩
          · have hs_le_kj : s ≤ K + j := by omega
            have h1 : (K + j) * (M - r) + (K + j) * r = (K + j) * M := by
              rw [← Nat.mul_add, Nat.sub_add_cancel (le_of_lt hrM)]
            have h2 : M * (K + j - s) + M * s = M * (K + j) := by
              rw [← Nat.mul_add, Nat.sub_add_cancel hs_le_kj]
            nlinarith
          · have hs_le_kj : s ≤ K + j := by omega
            have h1 : (K + j + 1) * (M - r) + (K + j + 1) * r = (K + j + 1) * M := by
              rw [← Nat.mul_add, Nat.sub_add_cancel (le_of_lt hrM)]
            have h2 : M * (K + j - s) + M * s = M * (K + j) := by
              rw [← Nat.mul_add, Nat.sub_add_cancel hs_le_kj]
            nlinarith
  have hle_s : (K * r) / M ≤ ((KEnd - 1) * r) / M :=
    Nat.div_le_div_right (Nat.mul_le_mul_right r (by omega))
  exact aux _ _ _ cov rfl (by omega) hcov

set_option maxHeartbeats 0 in
theorem applyOneR0_sound (M Q W P0 r cov : ℕ)
    (hr0 : 0 < r) (hrM : r < M) (hqP : (M - r).Prime) (hqQ : M - r ≤ Q)
    (hP0 : ∀ j < W, P0.testBit j = true → j.Prime)
    (hcov : ∀ i < W, 1 ≤ i → cov.testBit i = true → HalfCellCov M Q i) :
    ∀ i < W, 1 ≤ i → (applyOneR0 M W ((1 <<< W) - 1) P0 r cov).testBit i = true →
    HalfCellCov M Q i := by
  unfold applyOneR0
  rw [force_eq, force_eq]
  have aux : ∀ cnt s ms c,
      ms = M * s →
      (∀ i < W, 1 ≤ i → c.testBit i = true → HalfCellCov M Q i) →
      ∀ i < W, 1 ≤ i →
      (Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ) (fun _ _ x => x)
        (fun _ ih s0 ms0 c0 =>
          force (ms0 + M) fun ms1 =>
          force ((ms0 + r - 1) / r) fun k1r =>
          force (cond (Nat.ble k1r 1) 1 k1r) fun k1 =>
          force (ms1 / r) fun k2r =>
          force (cond (Nat.ble W k2r) W k2r) fun k2 =>
          force (s0 + 1) fun s' =>
          cond (Nat.blt k1 k2)
            (force (c0 ||| ((P0 <<< s0) &&& ((((1 <<< W) - 1) >>> (W - (k2 - k1))) <<< k1))) fun c' =>
             ih s' ms1 c')
            (ih s' ms1 c0)) cnt s ms c).testBit i = true →
      HalfCellCov M Q i := by
    intro cnt
    induction cnt with
    | zero => intro s ms c _ hc i hi hi1 hbit; exact hc i hi hi1 hbit
    | succ cnt ih =>
      intro s ms c hms hc i hi hi1 hbit
      change Nat.testBit (force _ fun ms1 => force _ fun k1r => force _ fun k1 => force _ fun k2r => force _ fun k2 => force _ fun s' => _) i = true at hbit
      rw [force_eq, force_eq, force_eq, force_eq, force_eq, force_eq] at hbit
      set k1r := (ms + r - 1) / r
      set k1 := cond (Nat.ble k1r 1) 1 k1r
      set k2r := (ms + M) / r
      set k2 := cond (Nat.ble W k2r) W k2r
      have hms1 : ms + M = M * (s + 1) := by rw [hms]; ring
      cases hlt : Nat.blt k1 k2
      · rw [hlt, cond_false] at hbit
        exact ih (s + 1) (ms + M) c hms1 hc i hi hi1 hbit
      · rw [hlt, cond_true, force_eq] at hbit
        apply ih (s + 1) (ms + M) _ hms1 _ i hi hi1 hbit
        intro j hj hj1 hbj
        rw [Nat.testBit_or, Bool.or_eq_true] at hbj
        rcases hbj with hbj | hbj
        · exact hc j hj hj1 hbj
        · rw [Nat.testBit_and, Bool.and_eq_true] at hbj
          obtain ⟨hpbit, hmbit⟩ := hbj
          rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at hpbit
          obtain ⟨hsj, hpbit2⟩ := hpbit
          rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at hmbit
          obtain ⟨hj1', hmbit2⟩ := hmbit
          rw [Nat.testBit_shiftRight, testBit_mask_eq_true] at hmbit2
          have hk1_ge_r : k1r ≤ k1 := by
            simp only [k1]; cases hb : Nat.ble k1r 1
            · simp only [cond_false]; exact le_refl k1r
            · simp only [cond_true]; exact ble_true_le hb
          have hk2_le_W : k2 ≤ W := by
            simp only [k2]; cases hb : Nat.ble W k2r
            · simp only [cond_false]; exact le_of_lt (ble_false_lt hb)
            · simp only [cond_true]; exact le_refl W
          have hk2_le_r : k2 ≤ k2r := by
            simp only [k2]; cases hb : Nat.ble W k2r
            · simp only [cond_false]; exact le_refl k2r
            · simp only [cond_true]; exact ble_true_le hb
          have hlen_le_W : k2 - k1 ≤ W := by omega
          have hj_lt_k2 : j < k2 := by omega
          have hprime : (j - s).Prime := hP0 (j - s) (by omega) hpbit2
          have hms_le : M * s ≤ j * r := by
            have h1 : (M * s + r - 1) / r ≤ j := by rw [← hms]; exact le_trans hk1_ge_r hj1'
            exact ceil_div_le_iff (M * s) r j hr0 h1
          have hkr_le : (j + 1) * r ≤ M * (s + 1) := by
            have h1 : j < (M * (s + 1)) / r := by rw [← hms1]; exact lt_of_lt_of_le hj_lt_k2 hk2_le_r
            exact lt_div_imp_mul_le (M * (s + 1)) r j hr0 h1
          refine ⟨j - s, M - r, hprime, hqP, hqQ, ?_, ?_⟩
          · have h1 : j * (M - r) + j * r = j * M := by
              rw [← Nat.mul_add, Nat.sub_add_cancel (le_of_lt hrM)]
            have h2 : M * (j - s) + M * s = M * j := by
              rw [← Nat.mul_add, Nat.sub_add_cancel hsj]
            nlinarith
          · have h1 : (j + 1) * (M - r) + (j + 1) * r = (j + 1) * M := by
              rw [← Nat.mul_add, Nat.sub_add_cancel (le_of_lt hrM)]
            have h2 : M * (j - s) + M * s = M * j := by
              rw [← Nat.mul_add, Nat.sub_add_cancel hsj]
            nlinarith
  exact aux (((W - 1) * r) / M + 1) 0 0 cov rfl hcov

theorem coverBlock_sound (M Q K KEnd W Smax P_ext : ℕ) (rs : List ℕ)
    (hM : 0 < M) (hKEnd_le : KEnd ≤ M) (hKEnd_hi : KEnd ≤ K + W) (hK_lt : K < KEnd)
    (hSK : Smax ≤ K)
    (hrs : ∀ r ∈ rs, 0 < r ∧ r ≤ Smax ∧ r < M ∧ (M - r).Prime ∧ M - r ≤ Q)
    (hPext : ∀ j, P_ext.testBit j = true → (K - Smax + j).Prime) :
    ∀ i < W, (coverBlock M K KEnd W ((1 <<< W) - 1) Smax P_ext rs).testBit i = true →
    HalfCellCov M Q (K + i) := by
  have aux : ∀ (l : List ℕ) (c : ℕ),
      (∀ r ∈ l, 0 < r ∧ r ≤ Smax ∧ r < M ∧ (M - r).Prime ∧ M - r ≤ Q) →
      (∀ i < W, c.testBit i = true → HalfCellCov M Q (K + i)) →
      ∀ i < W, (List.rec (motive := fun _ => ℕ → ℕ) (fun x => x)
        (fun r _ ih x => cond (Nat.beq x ((1 <<< W) - 1)) x
          (force (applyOneR M K KEnd W ((1 <<< W) - 1) Smax P_ext r x) ih)) l c).testBit i = true →
      HalfCellCov M Q (K + i) := by
    intro l
    induction l with
    | nil => intro c _ hc i hi hbit; exact hc i hi hbit
    | cons r t ih =>
      intro c hl hc i hi hbit
      change (cond (Nat.beq c ((1 <<< W) - 1)) c (force _ _)).testBit i = true at hbit
      cases hb : Nat.beq c ((1 <<< W) - 1)
      · rw [hb, cond_false, force_eq] at hbit
        obtain ⟨hr0, hrS, hrM, hqP, hqQ⟩ := hl r List.mem_cons_self
        apply ih _ (fun x hx => hl x (List.mem_cons_of_mem _ hx)) _ i hi hbit
        exact applyOneR_sound M Q K KEnd W Smax P_ext r c hM hKEnd_le hKEnd_hi hK_lt hSK hr0 hrS hrM hqP hqQ hPext hc
      · rw [hb, cond_true] at hbit
        exact hc i hi hbit
  exact aux rs 0 hrs (fun _ _ h => by simp at h)

theorem coverBlock0_sound (M Q W P0 : ℕ) (rs : List ℕ)
    (hrs : ∀ r ∈ rs, 0 < r ∧ r < M ∧ (M - r).Prime ∧ M - r ≤ Q)
    (hP0 : ∀ j < W, P0.testBit j = true → j.Prime) :
    ∀ i < W, 1 ≤ i → (coverBlock0 M W ((1 <<< W) - 1) P0 rs).testBit i = true →
    HalfCellCov M Q i := by
  have aux : ∀ (l : List ℕ) (c : ℕ),
      (∀ r ∈ l, 0 < r ∧ r < M ∧ (M - r).Prime ∧ M - r ≤ Q) →
      (∀ i < W, 1 ≤ i → c.testBit i = true → HalfCellCov M Q i) →
      ∀ i < W, 1 ≤ i → (List.rec (motive := fun _ => ℕ → ℕ) (fun x => x)
        (fun r _ ih x => cond (Nat.beq x ((1 <<< W) - 1)) x
          (force (applyOneR0 M W ((1 <<< W) - 1) P0 r x) ih)) l c).testBit i = true →
      HalfCellCov M Q i := by
    intro l
    induction l with
    | nil => intro c _ hc i hi hi1 hbit; exact hc i hi hi1 hbit
    | cons r t ih =>
      intro c hl hc i hi hi1 hbit
      change (cond (Nat.beq c ((1 <<< W) - 1)) c (force _ _)).testBit i = true at hbit
      cases hb : Nat.beq c ((1 <<< W) - 1)
      · rw [hb, cond_false, force_eq] at hbit
        obtain ⟨hr0, hrM, hqP, hqQ⟩ := hl r List.mem_cons_self
        apply ih _ (fun x hx => hl x (List.mem_cons_of_mem _ hx)) _ i hi hi1 hbit
        exact applyOneR0_sound M Q W P0 r c hr0 hrM hqP hqQ hP0 hc
      · rw [hb, cond_true] at hbit
        exact hc i hi hi1 hbit
  exact aux rs 0 hrs (fun _ _ _ h => by simp at h)

theorem applyFB_sound (M Q K W : ℕ) (fb : List (ℕ × ℕ × ℕ)) (cov : ℕ)
    (hfb : ∀ t ∈ fb, HalfCellCov M Q t.1)
    (hcov : ∀ i < W, (K + i ≥ 1) → cov.testBit i = true → HalfCellCov M Q (K + i)) :
    ∀ i < W, (K + i ≥ 1) → (applyFB K W fb cov).testBit i = true → HalfCellCov M Q (K + i) := by
  have aux : ∀ (l : List (ℕ × ℕ × ℕ)) (c : ℕ),
      (∀ t ∈ l, HalfCellCov M Q t.1) →
      (∀ i < W, (K + i ≥ 1) → c.testBit i = true → HalfCellCov M Q (K + i)) →
      ∀ i < W, (K + i ≥ 1) → (applyFB K W l c).testBit i = true → HalfCellCov M Q (K + i) := by
    intro l
    induction l with
    | nil => intro c _ hc i hi h1 hbit; exact hc i hi h1 hbit
    | cons t ts ih =>
      intro c hl hc i hi h1 hbit
      change Nat.testBit (cond (Nat.ble K t.1 && Nat.blt t.1 (K + W)) (force _ _) _) i = true at hbit
      cases hb : (Nat.ble K t.1 && Nat.blt t.1 (K + W))
      · rw [hb, cond_false] at hbit
        exact ih c (fun x hx => hl x (List.mem_cons_of_mem _ hx)) hc i hi h1 hbit
      · rw [hb, cond_true, force_eq] at hbit
        rw [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at hb
        apply ih _ (fun x hx => hl x (List.mem_cons_of_mem _ hx)) _ i hi h1 hbit
        intro j hj hj1 hbj
        rw [Nat.testBit_or, Bool.or_eq_true] at hbj
        rcases hbj with hbj | hbj
        · exact hc j hj hj1 hbj
        · rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at hbj
          have hj0 : j - (t.1 - K) = 0 := by
            by_contra hne
            have : (1 : ℕ).testBit (j - (t.1 - K)) = false := by
              cases hsub : j - (t.1 - K) with
              | zero => exact absurd hsub hne
              | succ m => rw [Nat.testBit_succ]; simp
            rw [this] at hbj; simp at hbj
          have heq : K + j = t.1 := by omega
          rw [heq]
          exact hl t List.mem_cons_self
  exact aux fb cov hfb hcov

theorem checkFBList_sound (M Q B : ℕ) (ps : List ℕ) (hs : isSorted ps = true)
    (hPS : ∀ m < B, m.Prime → m ∈ ps) (hQB : Q < B * B) :
    ∀ fb, checkFBList M Q ps fb = true → ∀ t ∈ fb, HalfCellCov M Q t.1
  | [], _, _, ht => by simp at ht
  | t :: ts, h, x, hx => by
    change (Nat.ble 2 t.2.1 && Nat.ble t.2.1 Q && Nat.ble 2 t.2.2 && Nat.ble t.2.2 Q &&
      Nat.ble (t.1 * t.2.2) (M * t.2.1) && Nat.ble (M * t.2.1) ((t.1 + 1) * t.2.2) &&
      trial t.2.1 ps && trial t.2.2 ps && checkFBList M Q ps ts) = true at h
    simp only [Bool.and_eq_true, Nat.ble_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨hp2, hpQ⟩, hq2⟩, hqQ⟩, hlo⟩, hhi⟩, htp⟩, htq⟩, hts⟩ := h
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨x.2.1, x.2.2,
        prime_of_trial B ps hs hPS x.2.1 hp2 (by omega) htp,
        prime_of_trial B ps hs hPS x.2.2 hq2 (by omega) htq,
        hqQ, hlo, hhi⟩
    · exact checkFBList_sound M Q B ps hs hPS hQB ts hts x hx

theorem checkMissHalf_sound (f : ℕ → Bool) : ∀ depth K miss,
    checkMissHalf depth K miss f = true →
    ∀ i < 2 ^ depth, miss.testBit i = true → f (K + i) = true
  | 0, K, miss, h, i, hi, hbit => by
    have hi0 : i = 0 := by omega
    subst hi0
    change (Nat.beq miss 0 || f K) = true at h
    rw [Bool.or_eq_true, Nat.beq_eq] at h
    rcases h with rfl | hf
    · simp at hbit
    · simpa using hf
  | d + 1, K, miss, h, i, hi, hbit => by
    change (Nat.beq miss 0 || (force _ fun h' => force _ fun mh => force _ fun lo => force _ fun hi' => force _ fun Kh => _)) = true at h
    rw [force_eq, force_eq, force_eq, force_eq, force_eq, Bool.or_eq_true, Nat.beq_eq] at h
    rcases h with rfl | hrec
    · simp at hbit
    · rw [Bool.and_eq_true] at hrec
      have hpow : 1 <<< d = 2 ^ d := by rw [Nat.shiftLeft_eq, one_mul]
      rw [hpow] at hrec
      by_cases hlt : i < 2 ^ d
      · apply checkMissHalf_sound f d K (miss &&& ((1 <<< (2 ^ d)) - 1)) hrec.1 i hlt
        rw [Nat.testBit_and, hbit, testBit_mask_eq_true.mpr hlt]
        rfl
      · have hge : 2 ^ d ≤ i := by omega
        have hsub : i - 2 ^ d < 2 ^ d := by
          have : 2 ^ (d + 1) = 2 * 2 ^ d := by ring
          omega
        have hres := checkMissHalf_sound f d (K + 2 ^ d) (miss >>> (2 ^ d)) hrec.2 (i - 2 ^ d) hsub (by
          rw [Nat.testBit_shiftRight]
          have : 2 ^ d + (i - 2 ^ d) = i := by omega
          rwa [this])
        rwa [show K + 2 ^ d + (i - 2 ^ d) = K + i by omega] at hres

set_option maxHeartbeats 0 in
theorem checkBox_sound (M Q k pBM pLo pLen qBM qLo qLen : ℕ)
    (hP : ∀ i < pLen, pBM.testBit i = true → (pLo + i).Prime)
    (hQ : ∀ i < qLen, qBM.testBit i = true → (qLo + i).Prime)
    (hPLen : 0 < pLen) (hQLen : 0 < qLen)
    (h : checkBox M Q k pBM pLo pLen qBM qLo qLen = true) :
    HalfCellCov M Q k := by
  unfold checkBox at h
  rw [force_eq, force_eq, force_eq, force_eq, force_eq, force_eq] at h
  set p1a := (k * qLo + M - 1) / M
  set p1b := cond (Nat.ble p1a pLo) pLo p1a
  set p1 := cond (Nat.ble p1b 2) 2 p1b
  set p2a := ((k + 1) * (qLo + qLen - 1)) / M
  set pMax := pLo + pLen - 1
  set p2 := cond (Nat.ble pMax p2a) pMax p2a
  have hp1_ge : pLo ≤ p1 := by
    have h1 : pLo ≤ p1b := by
      simp only [p1b]; cases hb : Nat.ble p1a pLo
      · simp only [cond_false]; exact le_of_lt (ble_false_lt hb)
      · simp only [cond_true]; exact le_refl pLo
    simp only [p1]; cases hb : Nat.ble p1b 2
    · simp only [cond_false]; exact h1
    · simp only [cond_true]; have := ble_true_le hb; omega
  have hp2_le : p2 ≤ pLo + pLen - 1 := by
    simp only [p2]; cases hb : Nat.ble pMax p2a
    · simp only [cond_false]; exact le_of_lt (ble_false_lt hb)
    · simp only [cond_true]; exact le_refl pMax
  cases hcond : (Nat.ble p1 p2 && Nat.blt 0 k)
  · rw [hcond, cond_false] at h; simp at h
  · rw [hcond, cond_true, force_eq, force_eq, force_eq, force_eq] at h
    rw [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at hcond
    obtain ⟨hp12, hkpos⟩ := hcond
    set span := p2 + 1 - p1
    set cnt := cond (Nat.ble 400 span) 400 span
    set qHiCap := cond (Nat.ble Q (qLo + qLen - 1)) Q (qLo + qLen - 1)
    have hcnt_le : cnt ≤ span := by
      simp only [cnt]; cases hb : Nat.ble 400 span
      · simp only [cond_false]; exact le_refl span
      · simp only [cond_true]; exact ble_true_le hb
    have hqHi_Q : qHiCap ≤ Q := by
      simp only [qHiCap]; cases hb : Nat.ble Q (qLo + qLen - 1)
      · simp only [cond_false]; exact le_of_lt (ble_false_lt hb)
      · simp only [cond_true]; exact le_refl Q
    have hqHi_len : qHiCap ≤ qLo + qLen - 1 := by
      simp only [qHiCap]; cases hb : Nat.ble Q (qLo + qLen - 1)
      · simp only [cond_false]; exact le_refl _
      · simp only [cond_true]; exact ble_true_le hb
    rw [force_eq, force_eq, force_eq, force_eq] at h
    set qMinA := (M * p1 + k) / (k + 1)
    set qMin := cond (Nat.ble qMinA qLo) qLo qMinA
    set qMaxA := (M * (p1 + cnt - 1)) / k
    set qMax := cond (Nat.ble qHiCap qMaxA) qHiCap qMaxA
    have hqMin_lo : qLo ≤ qMin := by
      simp only [qMin]; cases hb : Nat.ble qMinA qLo
      · simp only [cond_false]; exact le_of_lt (ble_false_lt hb)
      · simp only [cond_true]; exact le_refl qLo
    have hqMax_cap : qMax ≤ qHiCap := by
      simp only [qMax]; cases hb : Nat.ble qHiCap qMaxA
      · simp only [cond_false]; exact le_of_lt (ble_false_lt hb)
      · simp only [cond_true]; exact le_refl qHiCap
    cases hqmm : Nat.ble qMin qMax
    · rw [hqmm, cond_false] at h; simp at h
    · rw [hqmm, cond_true, force_eq] at h
      set qSlice := (qBM >>> (qMin - qLo)) &&& ((1 <<< (qMax + 1 - qMin)) - 1)
      have aux : ∀ n p ps,
          pLo ≤ p → p + n ≤ pLo + pLen →
          (∀ j < n, ps.testBit j = true → pBM.testBit (p - pLo + j) = true) →
          Nat.rec (motive := fun _ => ℕ → ℕ → Bool) (fun _ _ => false)
            (fun _ ih p0 ps0 =>
              cond (Nat.beq ps0 0) false
                (cond (Nat.beq (ps0 &&& 1) 1)
                  (force ((M * p0 + k) / (k + 1)) fun q1a =>
                   force (cond (Nat.ble q1a qMin) qMin q1a) fun q1 =>
                   force ((M * p0) / k) fun q2a =>
                   force (cond (Nat.ble qMax q2a) qMax q2a) fun q2 =>
                   cond (Nat.ble q1 q2)
                     (force ((qSlice >>> (q1 - qMin)) &&& ((1 <<< (q2 + 1 - q1)) - 1)) fun hit =>
                      cond (Nat.beq hit 0)
                        (force (p0 + 1) fun p' => force (ps0 >>> 1) fun ps' => ih p' ps')
                        true)
                     (force (p0 + 1) fun p' => force (ps0 >>> 1) fun ps' => ih p' ps'))
                  (force (p0 + 1) fun p' => force (ps0 >>> 1) fun ps' => ih p' ps')))
            n p ps = true →
          HalfCellCov M Q k := by
        intro n
        induction n with
        | zero => intro _ _ _ _ _ h'; simp at h'
        | succ n ih =>
          intro p ps hpLo hpn hps h'
          change cond (Nat.beq ps 0) false _ = true at h'
          cases hz : Nat.beq ps 0
          · rw [hz, cond_false] at h'
            have hps_next : ∀ j < n, (ps >>> 1).testBit j = true → pBM.testBit (p + 1 - pLo + j) = true := by
              intro j hj hbj
              rw [Nat.testBit_shiftRight] at hbj
              have := hps (1 + j) (by omega) hbj
              rwa [show p - pLo + (1 + j) = p + 1 - pLo + j by omega] at this
            cases hodd : Nat.beq (ps &&& 1) 1
            · rw [hodd, cond_false, force_eq, force_eq] at h'
              exact ih (p + 1) (ps >>> 1) (by omega) (by omega) hps_next h'
            · rw [hodd, cond_true, force_eq, force_eq, force_eq, force_eq] at h'
              set q1a := (M * p + k) / (k + 1)
              set q1 := cond (Nat.ble q1a qMin) qMin q1a
              set q2a := (M * p) / k
              set q2 := cond (Nat.ble qMax q2a) qMax q2a
              cases hq12 : Nat.ble q1 q2
              · rw [hq12, cond_false, force_eq, force_eq] at h'
                exact ih (p + 1) (ps >>> 1) (by omega) (by omega) hps_next h'
              · rw [hq12, cond_true, force_eq] at h'
                set hit := (qSlice >>> (q1 - qMin)) &&& ((1 <<< (q2 + 1 - q1)) - 1)
                cases hhit : Nat.beq hit 0
                · have hhit_ne : hit ≠ 0 := by intro heq; rw [heq] at hhit; simp at hhit
                  obtain ⟨j, hj⟩ := exists_testBit_of_ne_zero hit hhit_ne
                  rw [Nat.testBit_and, Bool.and_eq_true, Nat.testBit_shiftRight, testBit_mask_eq_true] at hj
                  obtain ⟨hqbit, hjlt⟩ := hj
                  simp only [qSlice] at hqbit
                  rw [Nat.testBit_and, Bool.and_eq_true, Nat.testBit_shiftRight] at hqbit
                  have hq1_le_q2 : q1 ≤ q2 := ble_true_le hq12
                  have hq1_ge_min : qMin ≤ q1 := by
                    simp only [q1]; cases hb : Nat.ble q1a qMin
                    · simp only [cond_false]; exact le_of_lt (ble_false_lt hb)
                    · simp only [cond_true]; exact le_refl qMin
                  have hq1_ge_a : q1a ≤ q1 := by
                    simp only [q1]; cases hb : Nat.ble q1a qMin
                    · simp only [cond_false]; exact le_refl q1a
                    · simp only [cond_true]; exact ble_true_le hb
                  have hq2_le_max : q2 ≤ qMax := by
                    simp only [q2]; cases hb : Nat.ble qMax q2a
                    · simp only [cond_false]; exact le_of_lt (ble_false_lt hb)
                    · simp only [cond_true]; exact le_refl qMax
                  have hq2_le_a : q2 ≤ q2a := by
                    simp only [q2]; cases hb : Nat.ble qMax q2a
                    · simp only [cond_false]; exact le_refl q2a
                    · simp only [cond_true]; exact ble_true_le hb
                  set q := q1 + j
                  have hq_le_q2 : q ≤ q2 := by omega
                  have hq_sub : qMin - qLo + (q1 - qMin + j) < qLen := by omega
                  have hq_prime : q.Prime := by
                    have hp' := hQ (qMin - qLo + (q1 - qMin + j)) hq_sub hqbit.1
                    rwa [show qLo + (qMin - qLo + (q1 - qMin + j)) = q by omega] at hp'
                  have hp_bit0 : ps.testBit 0 = true := by
                    have h1 : ps &&& 1 = 1 := by simpa [Nat.beq_eq] using hodd
                    have h2 := congrArg (fun x => x.testBit 0) h1
                    rw [Nat.testBit_and] at h2
                    simpa using h2
                  have hp_prime : p.Prime := by
                    have hb0 := hps 0 (by omega) hp_bit0
                    have hp' := hP (p - pLo) (by omega) (by simpa using hb0)
                    rwa [show pLo + (p - pLo) = p by omega] at hp'
                  have hkq : k * q ≤ M * p := by
                    have : q ≤ (M * p) / k := le_trans hq_le_q2 hq2_le_a
                    have := (Nat.le_div_iff_mul_le hkpos).mp this
                    linarith
                  have hmp : M * p ≤ (k + 1) * q := by
                    have h1 : (M * p + (k + 1) - 1) / (k + 1) ≤ q := by
                      have : M * p + (k + 1) - 1 = M * p + k := by omega
                      rw [this]
                      exact le_trans hq1_ge_a (by omega)
                    have := ceil_div_le_iff (M * p) (k + 1) q (by omega) h1
                    linarith
                  exact ⟨p, q, hp_prime, hq_prime, by omega, hkq, hmp⟩
                · rw [hhit, cond_true, force_eq, force_eq] at h'
                  exact ih (p + 1) (ps >>> 1) (by omega) (by omega) hps_next h'
          · rw [hz, cond_true] at h'; simp at h'
      apply aux cnt p1 ((pBM >>> (p1 - pLo)) &&& ((1 <<< cnt) - 1)) hp1_ge (by omega) _ h
      intro j hj hbj
      rw [Nat.testBit_and, Nat.testBit_shiftRight, Bool.and_eq_true] at hbj
      exact hbj.1

set_option maxHeartbeats 0 in
theorem runBlock0_sound (M Q depth W B smallBM Rlo stride : ℕ) (ps : List ℕ)
    (hSmall : ∀ n < B, smallBM.testBit n = true → n.Prime)
    (hPS : ∀ m < B, m.Prime → m ∈ ps) (hps2 : ∀ d ∈ ps, 2 ≤ d)
    (hW : W = 2 ^ depth) (hWpos : 0 < W) (hW65 : W ≤ 65536)
    (hB : 2 ≤ B) (hBW : B ≤ W) (hW_hi : B + ((W - B + W - 1) / W) * W ≤ B * B)
    (hRlo_M : Rlo < M) (hMQ : M ≤ Q) (hMlo : B ≤ M - Rlo)
    (hMhi : M - Rlo + ((Rlo + W - 1) / W) * W ≤ B * B)
    (fb : List (ℕ × ℕ × ℕ)) (hfb : ∀ t ∈ fb, HalfCellCov M Q t.1)
    (checkK : ℕ → Bool) (hcheck : ∀ k, checkK k = true → HalfCellCov M Q k)
    (hrun : runBlock0 M depth W B smallBM Rlo stride (precompMasksList W ps) fb checkK = true) :
    ∀ k, 1 ≤ k → k < W → HalfCellCov M Q k := by
  unfold runBlock0 at hrun
  rw [force_eq, force_eq, force_eq, force_eq] at hrun
  obtain ⟨rs, hrs_eq, hrs_spec⟩ := extractOffsetsStride_spec
    (sieveMulti W ((Rlo + W - 1) / W) (M - Rlo) (precompMasksList W ps)) Rlo stride
    (fun rs0 => force (applyFB 0 W fb (coverBlock0 M W ((1 <<< W) - 1) (sieveFrom0 W B smallBM W (precompMasksList W ps)) rs0 ||| 1))
      fun cov => force ((cov &&& ((1 <<< W) - 1)) ^^^ ((1 <<< W) - 1)) fun miss => checkMissHalf depth 0 miss checkK)
  rw [hrs_eq, force_eq, force_eq] at hrun
  set P0 := sieveFrom0 W B smallBM W (precompMasksList W ps)
  set cov := applyFB 0 W fb (coverBlock0 M W ((1 <<< W) - 1) P0 rs ||| 1)
  set miss := (cov &&& ((1 <<< W) - 1)) ^^^ ((1 <<< W) - 1)
  have hP0 : ∀ j < W, P0.testBit j = true → j.Prime :=
    sieveFrom0_sound W B smallBM W ps hSmall hPS hps2 hWpos hW65 hB hBW hW_hi
  have hrs : ∀ r ∈ rs, 0 < r ∧ r < M ∧ (M - r).Prime ∧ M - r ≤ Q := by
    intro r hr
    obtain ⟨hr1, hrR, hbit⟩ := hrs_spec r hr
    have hceil : Rlo ≤ ((Rlo + W - 1) / W) * W := ceil_div_le_iff Rlo W _ hWpos (le_refl _)
    have hsub : Rlo - r < ((Rlo + W - 1) / W) * W := by omega
    have hp := sieveMulti_sound W ((Rlo + W - 1) / W) (M - Rlo) B ps hPS hps2 hW65 hB hMlo hMhi (Rlo - r) hsub hbit
    have heq : M - Rlo + (Rlo - r) = M - r := by omega
    rw [heq] at hp
    exact ⟨by omega, by omega, hp, by omega⟩
  have hcov_sound : ∀ i < W, 1 ≤ i → cov.testBit i = true → HalfCellCov M Q i := by
    intro i hi hi1 hbit
    have := applyFB_sound M Q 0 W fb (coverBlock0 M W ((1 <<< W) - 1) P0 rs ||| 1) hfb
      (fun j hj hj1 hbj => by
        rw [Nat.testBit_or, Bool.or_eq_true] at hbj
        rcases hbj with hbj | hbj
        · simpa using coverBlock0_sound M Q W P0 rs hrs hP0 j hj (by omega) hbj
        · have : (1 : ℕ).testBit j = false := by
            cases j with
            | zero => omega
            | succ m => rw [Nat.testBit_succ]; simp
          rw [this] at hbj; simp at hbj)
      i hi (by omega) hbit
    simpa using this
  intro k hk1 hkW
  by_cases hcb : cov.testBit k = true
  · exact hcov_sound k hkW hk1 hcb
  · have hcf : cov.testBit k = false := by cases h : cov.testBit k <;> simp_all
    have hmb : miss.testBit k = true := by
      simp only [miss]
      rw [Nat.testBit_xor, Nat.testBit_and, hcf, testBit_mask_eq_true.mpr hkW]
      rfl
    have hf := checkMissHalf_sound checkK depth 0 miss hrun k (by omega) hmb
    simpa using hcheck k (by simpa using hf)

set_option maxHeartbeats 0 in
theorem runChunk_sound (M Q depth W R K0 nblocks B : ℕ) (ps : List ℕ)
    (hPS : ∀ m < B, m.Prime → m ∈ ps) (hps2 : ∀ d ∈ ps, 2 ≤ d)
    (hM : 2 ≤ M) (hMQ : M ≤ Q) (hMhi : M ≤ B * B) (hW : W = 2 ^ depth) (hW65 : W ≤ 65536)
    (hRW : R ≤ W) (hRM : R < M) (hB : 2 ≤ B) (hK0_lo : B + R ≤ K0)
    (hM_lo : B + R ≤ M) (hhi : K0 + nblocks * W ≤ B * B)
    (fb : List (ℕ × ℕ × ℕ)) (hfb : ∀ t ∈ fb, HalfCellCov M Q t.1)
    (checkK : ℕ → Bool) (hcheck : ∀ k, checkK k = true → HalfCellCov M Q k)
    (hrun : runChunk M depth W R K0 nblocks (precompMasksList W ps) fb checkK = true) :
    ∀ k, K0 ≤ k → k < K0 + nblocks * W → k < M - 1 → HalfCellCov M Q k := by
  unfold runChunk at hrun
  rw [force_eq, force_eq, force_eq] at hrun
  obtain ⟨rs, hrs_eq, hrs_spec⟩ := extractOffsets_spec
    (sieveBlockPre ((1 <<< R) - 1) (M - R) (precompMasksList W ps)) R
    (fun rs0 => force (sieveBlockPre ((1 <<< R) - 1) (K0 - R) (precompMasksList W ps)) fun initTail =>
      Nat.rec (motive := fun _ => ℕ → ℕ → Bool) (fun _ _ => true)
        (fun _ ih K tail =>
          force (cond (Nat.ble (M - 1) (K + W)) (M - 1) (K + W)) fun KEnd =>
          cond (Nat.ble (M - 1) K) true
            (force (sieveBlockPre ((1 <<< W) - 1) K (precompMasksList W ps)) fun curP =>
             force (tail ||| (curP <<< R)) fun P_ext =>
             force (coverBlock M K KEnd W ((1 <<< W) - 1) R P_ext rs0) fun cov0 =>
             force (cond (Nat.beq (KEnd - K) W) ((1 <<< W) - 1) ((1 <<< (KEnd - K)) - 1)) fun activeMask =>
             force ((cov0 &&& activeMask) ^^^ activeMask) fun miss0 =>
             cond (Nat.beq miss0 0)
               (force (curP >>> (W - R)) fun nextTail =>
                force (K + W) fun K' => ih K' nextTail)
               (force (applyFB K W fb cov0) fun cov1 =>
                force ((cov1 &&& activeMask) ^^^ activeMask) fun miss1 =>
                cond (checkMissHalf depth K miss1 checkK)
                  (force (curP >>> (W - R)) fun nextTail =>
                   force (K + W) fun K' => ih K' nextTail)
                  false)))
        nblocks K0 initTail)
  rw [hrs_eq, force_eq] at hrun
  have hrs : ∀ r ∈ rs, 0 < r ∧ r ≤ R ∧ r < M ∧ (M - r).Prime ∧ M - r ≤ Q := by
    intro r hr
    obtain ⟨hr1, hrR, hbit⟩ := hrs_spec r hr
    have hp := sieveBlockPre_sound W R B (M - R) ps hPS hps2 hW65 hRW hB (by omega) (by omega) (R - r) (by omega) hbit
    have heq : M - R + (R - r) = M - r := by omega
    rw [heq] at hp
    exact ⟨by omega, hrR, by omega, hp, by omega⟩
  have aux : ∀ nb K tail,
      B + R ≤ K → K + nb * W ≤ B * B →
      (∀ i < R, tail.testBit i = true → (K - R + i).Prime) →
      (∀ i ≥ R, tail.testBit i = false) →
      Nat.rec (motive := fun _ => ℕ → ℕ → Bool) (fun _ _ => true)
        (fun _ ih K' tail' =>
          force (cond (Nat.ble (M - 1) (K' + W)) (M - 1) (K' + W)) fun KEnd =>
          cond (Nat.ble (M - 1) K') true
            (force (sieveBlockPre ((1 <<< W) - 1) K' (precompMasksList W ps)) fun curP =>
             force (tail' ||| (curP <<< R)) fun P_ext =>
             force (coverBlock M K' KEnd W ((1 <<< W) - 1) R P_ext rs) fun cov0 =>
             force (cond (Nat.beq (KEnd - K') W) ((1 <<< W) - 1) ((1 <<< (KEnd - K')) - 1)) fun activeMask =>
             force ((cov0 &&& activeMask) ^^^ activeMask) fun miss0 =>
             cond (Nat.beq miss0 0)
               (force (curP >>> (W - R)) fun nextTail =>
                force (K' + W) fun K'' => ih K'' nextTail)
               (force (applyFB K' W fb cov0) fun cov1 =>
                force ((cov1 &&& activeMask) ^^^ activeMask) fun miss1 =>
                cond (checkMissHalf depth K' miss1 checkK)
                  (force (curP >>> (W - R)) fun nextTail =>
                   force (K' + W) fun K'' => ih K'' nextTail)
                  false)))
        nb K tail = true →
      ∀ k, K ≤ k → k < K + nb * W → k < M - 1 → HalfCellCov M Q k := by
    intro nb
    induction nb with
    | zero => intro K tail _ _ _ _ _ k hk1 hk2 _; omega
    | succ nb ih =>
      intro K tail hKlo hKhi htail htail0 hrec k hk1 hk2 hkM
      change (force _ fun KEnd => cond (Nat.ble (M - 1) K) true _ ) = true at hrec
      rw [force_eq] at hrec
      have hKM_false : Nat.ble (M - 1) K = false := ble_eq_false_of_lt (by omega)
      rw [hKM_false, cond_false] at hrec
      rw [force_eq, force_eq, force_eq, force_eq, force_eq] at hrec
      set KEnd := cond (Nat.ble (M - 1) (K + W)) (M - 1) (K + W)
      set curP := sieveBlockPre ((1 <<< W) - 1) K (precompMasksList W ps)
      set P_ext := tail ||| (curP <<< R)
      set cov0 := coverBlock M K KEnd W ((1 <<< W) - 1) R P_ext rs
      set activeMask := cond (Nat.beq (KEnd - K) W) ((1 <<< W) - 1) ((1 <<< (KEnd - K)) - 1)
      set miss0 := (cov0 &&& activeMask) ^^^ activeMask
      have hKEnd_eq : KEnd = min (M - 1) (K + W) := by
        simp only [KEnd]
        cases hb : Nat.ble (M - 1) (K + W)
        · simp only [cond_false]
          have := ble_false_lt hb
          omega
        · simp only [cond_true]
          have := ble_true_le hb
          omega
      have hact_eq : activeMask = (1 <<< (KEnd - K)) - 1 := by
        simp only [activeMask]
        cases hb : Nat.beq (KEnd - K) W
        · rfl
        · have heq : KEnd - K = W := by simpa [Nat.beq_eq] using hb
          simp [heq]
      have hstep_K : K + W + nb * W = K + (nb + 1) * W := by ring
      have hcurP_hi : K + W ≤ B * B := by
        have : 1 * W ≤ (nb + 1) * W := Nat.mul_le_mul_right W (by omega)
        omega
      have hcurP_sound : ∀ i < W, curP.testBit i = true → (K + i).Prime :=
        sieveBlockPre_sound W W B K ps hPS hps2 hW65 (le_refl W) hB (by omega) hcurP_hi
      have hcurP0 : ∀ i ≥ W, curP.testBit i = false :=
        sieveBlockPre_zero_ge W K _
      have hPext : ∀ j, P_ext.testBit j = true → (K - R + j).Prime := by
        intro j hbj
        rw [Nat.testBit_or, Bool.or_eq_true] at hbj
        rcases hbj with h1 | h2
        · have hjR : j < R := by
            by_contra hge
            push Not at hge
            rw [htail0 j hge] at h1; simp at h1
          exact htail j hjR h1
        · rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at h2
          have hjW : j - R < W := by
            by_contra hge
            push Not at hge
            rw [hcurP0 (j - R) hge] at h2; simp at h2
          have hp := hcurP_sound (j - R) hjW h2.2
          rwa [show K + (j - R) = K - R + j by omega] at hp
      have hnextTail : ∀ i < R, (curP >>> (W - R)).testBit i = true → (K + W - R + i).Prime := by
        intro i hi hbi
        rw [Nat.testBit_shiftRight] at hbi
        have hp := hcurP_sound (W - R + i) (by omega) hbi
        rwa [show K + (W - R + i) = K + W - R + i by omega] at hp
      have hnextTail0 : ∀ i ≥ R, (curP >>> (W - R)).testBit i = false := by
        intro i hi
        rw [Nat.testBit_shiftRight]
        exact hcurP0 (W - R + i) (by omega)
      have hW_pos : 0 < W := by rw [hW]; positivity
      have hcov0_sound : ∀ i < W, cov0.testBit i = true → HalfCellCov M Q (K + i) :=
        coverBlock_sound M Q K KEnd W R P_ext rs (by omega) (by omega) (by omega) (by omega) (by omega) hrs hPext
      cases hm0 : Nat.beq miss0 0
      · rw [hm0, cond_false, force_eq, force_eq] at hrec
        set cov1 := applyFB K W fb cov0
        set miss1 := (cov1 &&& activeMask) ^^^ activeMask
        cases hcm : checkMissHalf depth K miss1 checkK
        · rw [hcm, cond_false] at hrec; simp at hrec
        · rw [hcm, cond_true, force_eq, force_eq] at hrec
          by_cases hlt : k < K + W
          · have hk_sub : k - K < KEnd - K := by omega
            have hcov1_sound : ∀ i < W, cov1.testBit i = true → HalfCellCov M Q (K + i) := by
              intro i hi hbi
              exact applyFB_sound M Q K W fb cov0 hfb (fun j hj _ => hcov0_sound j hj) i hi (by omega) hbi
            by_cases hcb : cov1.testBit (k - K) = true
            · have := hcov1_sound (k - K) (by omega) hcb
              rwa [show K + (k - K) = k by omega] at this
            · have hcf : cov1.testBit (k - K) = false := by cases h : cov1.testBit (k - K) <;> simp_all
              have hmb : miss1.testBit (k - K) = true := by
                simp only [miss1, hact_eq]
                rw [Nat.testBit_xor, Nat.testBit_and, hcf, testBit_mask_eq_true.mpr hk_sub]
                rfl
              have hf := checkMissHalf_sound checkK depth K miss1 hcm (k - K) (by omega) hmb
              have := hcheck (K + (k - K)) hf
              rwa [show K + (k - K) = k by omega] at this
          · exact ih (K + W) (curP >>> (W - R)) (by omega) (by omega) hnextTail hnextTail0 hrec k (by omega) (by omega) hkM
      · rw [hm0, cond_true, force_eq, force_eq] at hrec
        by_cases hlt : k < K + W
        · have hk_sub : k - K < KEnd - K := by omega
          have hm0_eq : miss0 = 0 := by simpa [Nat.beq_eq] using hm0
          have hcb : cov0.testBit (k - K) = true := by
            have hbit0 : miss0.testBit (k - K) = false := by rw [hm0_eq]; simp
            simp only [miss0, hact_eq] at hbit0
            rw [Nat.testBit_xor, Nat.testBit_and, testBit_mask_eq_true.mpr hk_sub] at hbit0
            cases hc : cov0.testBit (k - K)
            · rw [hc] at hbit0; simp at hbit0
            · rfl
          have := hcov0_sound (k - K) (by omega) hcb
          rwa [show K + (k - K) = k by omega] at this
        · exact ih (K + W) (curP >>> (W - R)) (by omega) (by omega) hnextTail hnextTail0 hrec k (by omega) (by omega) hkM
  have hinit : ∀ i < R, (sieveBlockPre ((1 <<< R) - 1) (K0 - R) (precompMasksList W ps)).testBit i = true → (K0 - R + i).Prime :=
    sieveBlockPre_sound W R B (K0 - R) ps hPS hps2 hW65 hRW hB (by omega) (by omega)
  have hinit0 : ∀ i ≥ R, (sieveBlockPre ((1 <<< R) - 1) (K0 - R) (precompMasksList W ps)).testBit i = false :=
    sieveBlockPre_zero_ge R (K0 - R) _
  exact aux nblocks K0 _ hK0_lo hhi hinit hinit0 hrun

/-! Small-prime verification (SP67, S1423/P1423, S4482/P4482) -/

def gSP67_ge2 : {_u : Unit // allGe2 SP67 = true} := ⟨(), by decide +kernel⟩
def gSP67_sorted : {_u : Unit // isSorted SP67 = true} := ⟨(), by decide +kernel⟩
def gSP67_complete : {_u : Unit // allB 71 (fun m => Nat.blt m 2 || smallDiv m SP67 || (listToBM SP67).testBit m) = true} :=
  ⟨(), by decide +kernel⟩

private theorem SP67_ge2 : ∀ d ∈ SP67, 2 ≤ d := allGe2_sound SP67 gSP67_ge2.2

private theorem SP67_complete : ∀ m < 71, m.Prime → m ∈ SP67 := by
  intro m hm hp
  have h := allB_sound _ 71 gSP67_complete.2 m hm
  simp only [Bool.or_eq_true, Nat.blt_eq] at h
  rcases h with (h | h) | h
  · exact absurd hp.two_le (by omega)
  · exact absurd hp (smallDiv_sound m SP67 SP67_ge2 h)
  · exact listToBM_mem SP67 m h

set_option maxHeartbeats 0 in
def gS1423_sound : {_u : Unit // allB 1423 (fun m => !(S1423.testBit m) || (Nat.ble 2 m && trial m SP67)) = true} :=
  ⟨(), by decide +kernel⟩

set_option maxHeartbeats 0 in
def gS1423_complete : {_u : Unit // allB 1423 (fun m => Nat.blt m 2 || smallDiv m SP67 || S1423.testBit m) = true} :=
  ⟨(), by decide +kernel⟩

set_option maxHeartbeats 0 in
def gP1423_bm : {_u : Unit // Nat.beq (listToBM P1423) S1423 = true} := ⟨(), by decide +kernel⟩
def gP1423_ge2 : {_u : Unit // allGe2 P1423 = true} := ⟨(), by decide +kernel⟩
def gP1423_sorted : {_u : Unit // isSorted P1423 = true} := ⟨(), by decide +kernel⟩

private theorem S1423_sound : ∀ m < 1423, S1423.testBit m = true → m.Prime := by
  intro m hm hbit
  have h := allB_sound _ 1423 gS1423_sound.2 m hm
  rw [hbit] at h
  simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true, Nat.ble_eq] at h
  exact prime_of_trial 71 SP67 gSP67_sorted.2 SP67_complete m h.1 (by omega) h.2

private theorem P1423_complete : ∀ m < 1423, m.Prime → m ∈ P1423 := by
  intro m hm hp
  have h := allB_sound _ 1423 gS1423_complete.2 m hm
  simp only [Bool.or_eq_true, Nat.blt_eq] at h
  rcases h with (h | h) | h
  · exact absurd hp.two_le (by omega)
  · exact absurd hp (smallDiv_sound m SP67 SP67_ge2 h)
  · have hbm : listToBM P1423 = S1423 := Nat.eq_of_beq_eq_true gP1423_bm.2
    exact listToBM_mem P1423 m (by rwa [hbm])

private theorem P1423_ge2 : ∀ d ∈ P1423, 2 ≤ d := allGe2_sound P1423 gP1423_ge2.2

set_option maxHeartbeats 0 in
def gS4482_sound : {_u : Unit // allB 4482 (fun m => !(S4482.testBit m) || (Nat.ble 2 m && trial m SP67)) = true} :=
  ⟨(), by decide +kernel⟩

set_option maxHeartbeats 0 in
def gS4482_complete : {_u : Unit // allB 4482 (fun m => Nat.blt m 2 || smallDiv m SP67 || S4482.testBit m) = true} :=
  ⟨(), by decide +kernel⟩

set_option maxHeartbeats 0 in
def gP4482_bm : {_u : Unit // Nat.beq (listToBM P4482) S4482 = true} := ⟨(), by decide +kernel⟩
def gP4482_ge2 : {_u : Unit // allGe2 P4482 = true} := ⟨(), by decide +kernel⟩
def gP4482_sorted : {_u : Unit // isSorted P4482 = true} := ⟨(), by decide +kernel⟩

private theorem S4482_sound : ∀ m < 4482, S4482.testBit m = true → m.Prime := by
  intro m hm hbit
  have h := allB_sound _ 4482 gS4482_sound.2 m hm
  rw [hbit] at h
  simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true, Nat.ble_eq] at h
  exact prime_of_trial 71 SP67 gSP67_sorted.2 SP67_complete m h.1 (by omega) h.2

private theorem P4482_complete : ∀ m < 4482, m.Prime → m ∈ P4482 := by
  intro m hm hp
  have h := allB_sound _ 4482 gS4482_complete.2 m hm
  simp only [Bool.or_eq_true, Nat.blt_eq] at h
  rcases h with (h | h) | h
  · exact absurd hp.two_le (by omega)
  · exact absurd hp (smallDiv_sound m SP67 SP67_ge2 h)
  · have hbm : listToBM P4482 = S4482 := Nat.eq_of_beq_eq_true gP4482_bm.2
    exact listToBM_mem P4482 m (by rwa [hbm])

private theorem P4482_ge2 : ∀ d ∈ P4482, 2 ≤ d := allGe2_sound P4482 gP4482_ge2.2

/-! Lower bounds (minimality) -/

set_option maxHeartbeats 0 in
def gT1000000 : {_u : Unit // allB 84 (fun k => smallDiv (1999999 + k) P1423 || smallDiv (1999999 + k - 2) P1423) = true} :=
  ⟨(), by decide +kernel⟩

set_option maxHeartbeats 0 in
def gT10000000 : {_u : Unit // allB 162 (fun k => smallDiv (19999999 + k) P4482 || smallDiv (19999999 + k - 2) P4482) = true} :=
  ⟨(), by decide +kernel⟩

theorem lower1000000 (N : ℕ) (hN : Covers ((1 : ℝ) / ((1000000 : ℕ) : ℝ)) N) : 2000083 ≤ N := by
  by_contra hlt
  push Not at hlt
  obtain ⟨p, q, hp, hq, hqN, h1, h2⟩ := hN (999998999999 / 1000000000000) (by norm_num) (by norm_num)
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq.pos
  rw [le_div_iff₀ hq0] at h1
  rw [div_le_iff₀ hq0] at h2
  push_cast at h2
  have a1 : 999998999999 * q ≤ 1000000000000 * p := by
    have : (999998999999 : ℝ) * q ≤ 1000000000000 * p := by linarith
    exact_mod_cast this
  have a2 : 1000000000000 * p ≤ 999999999999 * q := by
    have : (1000000000000 : ℝ) * p ≤ 999999999999 * q := by linarith
    exact_mod_cast this
  have hp2 := hp.two_le
  have hd : q = p + 1 ∨ q = p + 2 := by omega
  rcases hd with rfl | rfl
  · rcases hp.eq_two_or_odd with h | h <;> rcases hq.eq_two_or_odd with h' | h' <;> omega
  · have hr := allB_sound _ 84 gT1000000.2 (p + 2 - 1999999) (by omega)
    rw [show 1999999 + (p + 2 - 1999999) = p + 2 by omega,
        show p + 2 - 2 = p by omega, Bool.or_eq_true] at hr
    rcases hr with h | h
    · exact smallDiv_sound _ P1423 P1423_ge2 h hq
    · exact smallDiv_sound _ P1423 P1423_ge2 h hp

theorem lower10000000 (N : ℕ) (hN : Covers ((1 : ℝ) / ((10000000 : ℕ) : ℝ)) N) : 20000161 ≤ N := by
  by_contra hlt
  push Not at hlt
  obtain ⟨p, q, hp, hq, hqN, h1, h2⟩ := hN (99999989999999 / 100000000000000) (by norm_num) (by norm_num)
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq.pos
  rw [le_div_iff₀ hq0] at h1
  rw [div_le_iff₀ hq0] at h2
  push_cast at h2
  have a1 : 99999989999999 * q ≤ 100000000000000 * p := by
    have : (99999989999999 : ℝ) * q ≤ 100000000000000 * p := by linarith
    exact_mod_cast this
  have a2 : 100000000000000 * p ≤ 99999999999999 * q := by
    have : (100000000000000 : ℝ) * p ≤ 99999999999999 * q := by linarith
    exact_mod_cast this
  have hp2 := hp.two_le
  have hd : q = p + 1 ∨ q = p + 2 := by omega
  rcases hd with rfl | rfl
  · rcases hp.eq_two_or_odd with h | h <;> rcases hq.eq_two_or_odd with h' | h' <;> omega
  · have hr := allB_sound _ 162 gT10000000.2 (p + 2 - 19999999) (by omega)
    rw [show 19999999 + (p + 2 - 19999999) = p + 2 by omega,
        show p + 2 - 2 = p by omega, Bool.or_eq_true] at hr
    rcases hr with h | h
    · exact smallDiv_sound _ P4482 P4482_ge2 h hq
    · exact smallDiv_sound _ P4482 P4482_ge2 h hp

/-! D = 1000000, Q = 2000083: covering checks -/

def FB6 : List (ℕ × ℕ × ℕ) :=
[
  (1,2,2000083), (4,5,2000083), (9,7,1555553), (10,11,2000083), (12,13,2000083), (14,13,1857139),
  (18,19,2000083), (24,23,1916653), (25,23,1839997), (26,23,1769227), (30,31,2000083), (32,31,1937491),
  (33,31,1878781), (39,37,1897429), (40,41,2000083), (42,43,2000083), (46,47,2000083), (54,53,1962959),
  (55,53,1927271), (60,61,2000083), (62,61,1967741), (66,67,2000083), (69,67,1942027), (76,73,1921037),
  (77,73,1896101), (78,79,2000083), (91,89,1956029), (92,89,1934773), (93,89,1913969), (105,103,1961903),
  (111,109,1963921), (112,113,2000083), (142,139,1957729), (143,139,1944053), (144,139,1930553), (145,139,1917239),
  (146,139,1904099), (147,139,1891147), (148,149,2000083), (176,173,1965893), (248,241,1943537), (249,241,1935707),
  (250,251,2000083), (365,359,1967107), (666378,665419,1997119), (666408,665507,1997293), (666418,666431,2000039), (666428,665447,1997053),
  (666430,666431,2000003), (666440,666467,2000081), (666450,665419,1996903), (666460,666461,2000003), (666470,665239,1996303), (666480,666493,2000039),
  (666490,665201,1996129), (666500,666527,2000081), (666502,666529,2000081), (666512,665029,1995547), (666522,664973,1995349), (666532,666559,2000081),
  (666542,664619,1994227), (666552,664571,1994053), (666562,664369,1993417), (666572,666599,2000081), (666574,664133,1992673), (666582,663893,1991929),
  (666584,663821,1991707), (666594,666607,2000039), (666604,662941,1989007), (666614,662309,1987081), (666624,666637,2000039), (666634,666647,2000039),
  (666644,666671,2000081), (666646,666647,2000003), (666654,666667,2000039), (666656,666683,2000081), (666664,533189,1599571), (666666,666667,2000003),
  (1200356,1198669,1997189), (1200434,1198669,1997059), (1333334,666353,999529), (1333344,1291603,1937389), (1333354,1333357,2000003), (1333364,1318831,1978201),
  (1333374,1322389,1983523), (1333376,1322927,1984327), (1333384,1333411,2000039), (1333386,1324913,1987291), (1333394,1325761,1988551), (1333396,1326151,1989133),
  (1333406,1327201,1990693), (1333416,1328003,1991881), (1333426,1328521,1992643), (1333432,1328923,1993237), (1333436,1329091,1993483), (1333446,1329353,1993861),
  (1333456,1333511,2000081), (1333458,1329733,1994413), (1333466,1330073,1994911), (1333468,1330103,1994953), (1333478,1330337,1995289), (1333488,1333543,2000081),
  (1333498,1330789,1995937), (1333508,1333511,2000003), (1333518,1331093,1996363), (1333528,1333583,2000081), (1333538,1331093,1996333), (1333540,1333567,2000039),
  (1333550,1331249,1996549), (1333560,1331579,1997029), (1333570,1333597,2000039), (1333580,1333583,2000003), (1333590,1331761,1997257), (1333600,1331779,1997269),
  (1333620,1331711,1997137), (1555482,1553413,1997339), (1999168,1996481,1997311), (1999198,1996301,1997101), (1999226,1999307,2000081), (1999228,1996487,1997257),
  (1999240,1999243,2000003), (1999248,1999331,2000083), (1999250,1999331,2000081), (1999270,1999273,2000003), (1999290,1996471,1997179), (1999298,1999379,2000081),
  (1999300,1999339,2000039), (1999308,1996411,1997101), (1999312,1996343,1997029), (1999350,1999379,2000029), (1999352,1996171,1996817), (1999358,1999441,2000083),
  (1999370,1995661,1996289), (1999372,1996097,1996723), (1999380,1995991,1996609), (1999402,1999441,2000039), (1999414,1995989,1996573), (1999422,1995883,1996459),
  (1999424,1995913,1996487), (1999430,1999513,2000083), (1999432,1999513,2000081), (1999474,1999513,2000039), (1999482,1999511,2000029), (1999494,1995473,1995977),
  (1999496,1999499,2000003), (1999502,1995187,1995683), (1999504,1995293,1995787), (1999538,1999619,2000081), (1999546,1999549,2000003), (1999548,1999631,2000083),
  (1999554,1994977,1995421), (1999556,1999559,2000003), (1999606,1994477,1994869), (1999618,1994087,1994467), (1999620,1999703,2000083), (1999626,1994227,1994599),
  (1999628,1999667,2000039), (1999656,1993759,1994101), (1999662,1999691,2000029), (1999670,1993273,1993601), (1999676,1993441,1993763), (1999678,1999681,2000003),
  (1999690,1999771,2000081), (1999692,1999721,2000029), (1999698,1993039,1993339), (1999728,1992257,1992527), (1999730,1999733,2000003), (1999742,1999771,2000029),
  (1999750,1991681,1991929), (1999752,1991617,1991863), (1999786,1999867,2000081), (1999792,1990031,1990237), (1999794,1990039,1990243), (1999800,1989721,1989919),
  (1999802,1989217,1989413), (1999810,1999891,2000081), (1999814,1999853,2000039), (1999846,1986629,1986781), (1999852,1999891,2000039), (1999854,1985989,1986133),
  (1999866,1984727,1984859), (1999872,1984057,1984183), (1999874,1999957,2000083), (1999876,1999957,2000081), (1999912,1999993,2000081), (1999916,1975819,1975901),
  (1999924,1973129,1973203), (1999926,1972511,1972583), (1999934,1968919,1968983), (1999938,1967047,1967107), (1999974,2000003,2000029), (1999976,1999979,2000003),
  (1999978,1904741,1904761), (1999984,1866437,1866451), (1999996,1333289,1333291), (1999998,2000081,2000083)
]

set_option maxHeartbeats 0 in
def gFB6 : {_u : Unit // checkFBList 2000000 2000083 P1423 FB6 = true} := ⟨(), by decide +kernel⟩

private theorem fb6_cov : ∀ t ∈ FB6, HalfCellCov 2000000 2000083 t.1 :=
  checkFBList_sound 2000000 2000083 1423 P1423 gP1423_sorted.2 P1423_complete (by norm_num) FB6 gFB6.2

def runD6Block0 : Bool :=
  precompMasks 16384 P1423 fun ms =>
  force (sieveFrom0 16384 1423 S1423 65536 ms) fun pBM0 =>
  force (sieveMulti 16384 4 1610000 ms) fun qBM0 =>
  runBlock0 2000000 14 16384 1423 S1423 32000 8 ms FB6
    (fun k => checkBox 2000000 2000083 k pBM0 0 65536 qBM0 1610000 65536)

set_option maxHeartbeats 0 in
def gD6_b0 : {_u : Unit // runD6Block0 = true} := ⟨(), by decide +kernel⟩

def runD6Chunk1 : Bool :=
  precompMasks 16384 P1423 fun ms =>
  force (sieveFrom0 16384 1423 S1423 65536 ms) fun pBM0 =>
  force (sieveMulti 16384 4 1610000 ms) fun qBM0 =>
  runChunk 2000000 14 16384 2600 16384 20 ms FB6
    (fun k => checkBox 2000000 2000083 k pBM0 0 65536 qBM0 1610000 65536)

set_option maxHeartbeats 0 in
def gD6_c1 : {_u : Unit // runD6Chunk1 = true} := ⟨(), by decide +kernel⟩

def runD6Chunk2 : Bool :=
  precompMasks 16384 P1423 fun ms =>
  force (sieveMulti 16384 4 530000 ms) fun pBM1 =>
  force (sieveMulti 16384 4 1610000 ms) fun qBM0 =>
  runChunk 2000000 14 16384 2600 344064 21 ms FB6
    (fun k => checkBox 2000000 2000083 k pBM1 530000 65536 qBM0 1610000 65536)

set_option maxHeartbeats 0 in
def gD6_c2 : {_u : Unit // runD6Chunk2 = true} := ⟨(), by decide +kernel⟩

def runD6Chunk3 : Bool :=
  precompMasks 16384 P1423 fun ms =>
  runChunk 2000000 14 16384 2600 688128 21 ms FB6 (fun _ => false)

set_option maxHeartbeats 0 in
def gD6_c3 : {_u : Unit // runD6Chunk3 = true} := ⟨(), by decide +kernel⟩

def runD6Chunk4 : Bool :=
  precompMasks 16384 P1423 fun ms =>
  force (sieveMulti 16384 4 1065000 ms) fun pBM2 =>
  force (sieveMulti 16384 4 1610000 ms) fun qBM0 =>
  runChunk 2000000 14 16384 2600 1032192 21 ms FB6
    (fun k => checkBox 2000000 2000083 k pBM2 1065000 65536 qBM0 1610000 65536)

set_option maxHeartbeats 0 in
def gD6_c4 : {_u : Unit // runD6Chunk4 = true} := ⟨(), by decide +kernel⟩

def runD6Chunk5 : Bool :=
  precompMasks 16384 P1423 fun ms =>
  runChunk 2000000 14 16384 2600 1376256 21 ms FB6 (fun _ => false)

set_option maxHeartbeats 0 in
def gD6_c5 : {_u : Unit // runD6Chunk5 = true} := ⟨(), by decide +kernel⟩

def runD6Chunk6 : Bool :=
  precompMasks 16384 P1423 fun ms =>
  force (sieveMulti 16384 4 1590000 ms) fun pBM3 =>
  force (sieveMulti 16384 4 1610000 ms) fun qBM0 =>
  force (sieveMulti 16384 4 1430000 ms) fun pBM4 =>
  force (sieveMulti 16384 4 1450000 ms) fun qBM4 =>
  force (sieveMulti 16384 4 1934548 ms) fun pBM5 =>
  runChunk 2000000 14 16384 2600 1720320 18 ms FB6
    (fun k =>
      checkBox 2000000 2000083 k pBM3 1590000 65536 qBM0 1610000 65536 ||
      checkBox 2000000 2000083 k pBM4 1430000 65536 qBM4 1450000 65536 ||
      checkBox 2000000 2000083 k pBM5 1934548 65536 pBM5 1934548 65536)

set_option maxHeartbeats 0 in
def gD6_c6 : {_u : Unit // runD6Chunk6 = true} := ⟨(), by decide +kernel⟩

theorem covers1000000 : Covers ((1 : ℝ) / ((1000000 : ℕ) : ℝ)) 2000083 := by
  apply covers_of_halfCells 1000000 2000083 (by norm_num)
  intro k hk1 hk2
  have hP0 : ∀ i < 65536, (sieveFrom0 16384 1423 S1423 65536 (precompMasksList 16384 P1423)).testBit i = true → i.Prime :=
    sieveFrom0_sound 16384 1423 S1423 65536 P1423 S1423_sound P1423_complete P1423_ge2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hQ0 : ∀ i < 65536, (sieveMulti 16384 4 1610000 (precompMasksList 16384 P1423)).testBit i = true → (1610000 + i).Prime :=
    sieveMulti_sound 16384 4 1610000 1423 P1423 P1423_complete P1423_ge2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  by_cases h0 : k < 16384
  · have hrun := gD6_b0.2; unfold runD6Block0 at hrun; rw [precompMasks_eq, force_eq, force_eq] at hrun
    exact runBlock0_sound 2000000 2000083 14 16384 1423 S1423 32000 8 P1423 S1423_sound P1423_complete P1423_ge2
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      FB6 fb6_cov _ (fun m hm => checkBox_sound 2000000 2000083 m _ 0 65536 _ 1610000 65536 (fun i hi h => by simpa using hP0 i hi h) hQ0 (by norm_num) (by norm_num) hm) hrun k hk1 h0
  · by_cases h1 : k < 344064
    · have hrun := gD6_c1.2; unfold runD6Chunk1 at hrun; rw [precompMasks_eq, force_eq, force_eq] at hrun
      exact runChunk_sound 2000000 2000083 14 16384 2600 16384 20 1423 P1423 P1423_complete P1423_ge2
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        FB6 fb6_cov _ (fun m hm => checkBox_sound 2000000 2000083 m _ 0 65536 _ 1610000 65536 (fun i hi h => by simpa using hP0 i hi h) hQ0 (by norm_num) (by norm_num) hm) hrun k (by omega) (by omega) (by omega)
    · by_cases h2 : k < 688128
      · have hrun := gD6_c2.2; unfold runD6Chunk2 at hrun; rw [precompMasks_eq, force_eq, force_eq] at hrun
        have hP1 : ∀ i < 65536, (sieveMulti 16384 4 530000 (precompMasksList 16384 P1423)).testBit i = true → (530000 + i).Prime :=
          sieveMulti_sound 16384 4 530000 1423 P1423 P1423_complete P1423_ge2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        exact runChunk_sound 2000000 2000083 14 16384 2600 344064 21 1423 P1423 P1423_complete P1423_ge2
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          FB6 fb6_cov _ (fun m hm => checkBox_sound 2000000 2000083 m _ 530000 65536 _ 1610000 65536 hP1 hQ0 (by norm_num) (by norm_num) hm) hrun k (by omega) (by omega) (by omega)
      · by_cases h3 : k < 1032192
        · have hrun := gD6_c3.2; unfold runD6Chunk3 at hrun; rw [precompMasks_eq] at hrun
          exact runChunk_sound 2000000 2000083 14 16384 2600 688128 21 1423 P1423 P1423_complete P1423_ge2
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            FB6 fb6_cov _ (fun _ hm => by simp at hm) hrun k (by omega) (by omega) (by omega)
        · by_cases h4 : k < 1376256
          · have hrun := gD6_c4.2; unfold runD6Chunk4 at hrun; rw [precompMasks_eq, force_eq, force_eq] at hrun
            have hP2 : ∀ i < 65536, (sieveMulti 16384 4 1065000 (precompMasksList 16384 P1423)).testBit i = true → (1065000 + i).Prime :=
              sieveMulti_sound 16384 4 1065000 1423 P1423 P1423_complete P1423_ge2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            exact runChunk_sound 2000000 2000083 14 16384 2600 1032192 21 1423 P1423 P1423_complete P1423_ge2
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              FB6 fb6_cov _ (fun m hm => checkBox_sound 2000000 2000083 m _ 1065000 65536 _ 1610000 65536 hP2 hQ0 (by norm_num) (by norm_num) hm) hrun k (by omega) (by omega) (by omega)
          · by_cases h5 : k < 1720320
            · have hrun := gD6_c5.2; unfold runD6Chunk5 at hrun; rw [precompMasks_eq] at hrun
              exact runChunk_sound 2000000 2000083 14 16384 2600 1376256 21 1423 P1423 P1423_complete P1423_ge2
                (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                FB6 fb6_cov _ (fun _ hm => by simp at hm) hrun k (by omega) (by omega) (by omega)
            · have hrun := gD6_c6.2; unfold runD6Chunk6 at hrun; rw [precompMasks_eq, force_eq, force_eq, force_eq, force_eq, force_eq] at hrun
              have hP3 : ∀ i < 65536, (sieveMulti 16384 4 1590000 (precompMasksList 16384 P1423)).testBit i = true → (1590000 + i).Prime :=
                sieveMulti_sound 16384 4 1590000 1423 P1423 P1423_complete P1423_ge2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              have hP4 : ∀ i < 65536, (sieveMulti 16384 4 1430000 (precompMasksList 16384 P1423)).testBit i = true → (1430000 + i).Prime :=
                sieveMulti_sound 16384 4 1430000 1423 P1423 P1423_complete P1423_ge2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              have hQ4 : ∀ i < 65536, (sieveMulti 16384 4 1450000 (precompMasksList 16384 P1423)).testBit i = true → (1450000 + i).Prime :=
                sieveMulti_sound 16384 4 1450000 1423 P1423 P1423_complete P1423_ge2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              have hP5 : ∀ i < 65536, (sieveMulti 16384 4 1934548 (precompMasksList 16384 P1423)).testBit i = true → (1934548 + i).Prime :=
                sieveMulti_sound 16384 4 1934548 1423 P1423 P1423_complete P1423_ge2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              exact runChunk_sound 2000000 2000083 14 16384 2600 1720320 18 1423 P1423 P1423_complete P1423_ge2
                (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                FB6 fb6_cov _ (fun m hm => by
                  simp only [Bool.or_eq_true] at hm
                  rcases hm with (hm | hm) | hm
                  · exact checkBox_sound 2000000 2000083 m _ 1590000 65536 _ 1610000 65536 hP3 hQ0 (by norm_num) (by norm_num) hm
                  · exact checkBox_sound 2000000 2000083 m _ 1430000 65536 _ 1450000 65536 hP4 hQ4 (by norm_num) (by norm_num) hm
                  · exact checkBox_sound 2000000 2000083 m _ 1934548 65536 _ 1934548 65536 hP5 hP5 (by norm_num) (by norm_num) hm)
                hrun k (by omega) (by omega) (by omega)

/-! D = 10000000, Q = 20000161: covering checks -/

def FB7_0 : List (ℕ × ℕ × ℕ) :=
[
  (1,2,20000161), (4,5,20000161), (9,7,15555541), (10,11,20000161), (12,13,20000161), (14,13,18571409),
  (18,19,20000161), (22,23,20000161), (24,23,19166657), (25,23,18399973), (26,23,17692303), (27,23,17037037),
  (30,31,20000161), (32,31,19374967), (33,31,18787871), (34,31,18235291), (39,37,18974357), (40,41,20000161),
  (42,43,20000161), (44,43,19545443), (46,47,20000161), (48,47,19583261), (49,47,19183669), (51,47,18431353),
  (54,53,19629619), (55,53,19272709), (56,53,18928549), (60,61,20000161), (62,61,19677419), (63,61,19365067),
  (66,67,20000161), (68,67,19705859), (69,67,19420283), (70,71,20000161), (76,73,19210523), (77,73,18961009),
  (78,79,20000161), (80,79,19749991), (84,83,19761901), (85,83,19529399), (91,89,19560433), (92,89,19347821),
  (93,89,19139737), (94,89,18936161), (95,89,18736841), (99,97,19595941), (100,101,20000161), (104,103,19807673),
  (105,103,19619027), (106,107,20000161), (111,109,19639639), (112,113,20000161), (114,113,19824559), (115,113,19652147),
  (116,113,19482739), (117,113,19316237), (121,113,18677683), (122,113,18524581), (128,127,19843739), (129,127,19689919),
  (136,137,20000161), (141,139,19716299), (142,139,19577449), (143,139,19440539), (144,139,19305553), (145,139,19172411),
  (146,139,19041067), (147,139,18911549), (148,149,20000161), (150,151,20000161), (152,151,19868399), (153,151,19738561),
  (154,151,19610387), (158,157,19873409), (159,157,19748419), (164,163,19878043), (165,163,19757561), (166,167,20000161),
  (174,173,19885037), (175,173,19771387), (176,173,19659077), (177,173,19547989), (178,179,20000161), (180,181,20000161),
  (188,181,19255319), (189,181,19153417), (190,191,20000161), (196,197,20000161), (198,199,20000161), (203,199,19605907),
  (208,199,19134611), (209,199,19043047), (210,211,20000161), (215,211,19627897), (216,211,19537031), (217,211,19446989),
  (225,223,19822217), (226,227,20000161), (228,229,20000161), (230,229,19913041), (231,229,19826839), (232,233,20000161),
  (248,241,19435453), (249,241,19357427), (250,251,20000161), (252,251,19920613), (253,251,19841869), (254,251,19763767),
  (255,251,19686259), (256,257,20000161), (264,263,19924231), (265,263,19849051), (266,263,19774429), (267,263,19700363),
  (268,269,20000161), (270,271,20000161), (290,283,19517231), (291,283,19450153), (300,293,19533331), (301,293,19468429),
  (302,293,19403963), (303,293,19339933), (304,293,19276291), (305,293,19213093), (320,317,19812493), (327,317,19388359),
  (352,353,20000161), (355,353,19887323), (356,353,19831457), (357,353,19775909), (364,359,19725271), (365,359,19671229),
  (366,367,20000161), (369,367,19891579), (370,367,19837819), (371,367,19784357), (372,373,20000161), (394,389,19746143),
  (395,389,19696177), (396,397,20000161), (399,397,19899749), (400,401,20000161), (403,401,19900739), (423,421,19905437),
  (446,443,19865453), (447,443,19821013), (484,479,19793387), (511,509,19921721), (525,523,19923803), (581,577,19862287),
  (582,577,19828169), (583,577,19794167), (584,577,19760269), (634,631,19905359), (635,631,19874011), (650,647,19907683),
  (651,647,19877101), (652,653,20000161), (656,653,19908481), (657,653,19878197), (658,659,20000161), (1102,1103,20000161),
  (1107,1103,19927717), (1404,1399,19928773), (1405,1399,19914589), (1649,1637,19854437), (1650,1637,19842391), (1651,1637,19830401),
  (1652,1637,19818389), (1653,1637,19806401), (1654,1637,19794427), (1655,1637,19782467), (1656,1657,20000161), (492207,492083,19994959),
  (6665004,6663329,19994971), (6665146,6665167,20000063), (6665148,6665201,20000159), (6665158,6665179,20000063), (6665188,6665237,20000147), (6665208,6665261,20000159),
  (6665218,6665249,20000093), (6665220,6665231,20000033), (6665230,6665261,20000093), (6665240,6665261,20000063), (6665250,6665261,20000033), (6665260,6665261,20000003),
  (6665270,6665297,20000081), (6665278,6663647,19995103), (6665280,6663431,19994449), (6665290,6665339,20000147), (6665300,6665353,20000159), (6665302,6665353,20000153),
  (6665312,6665363,20000153), (6665322,6665353,20000093), (6665332,6665383,20000153), (6665342,6665369,20000081), (6665352,6665383,20000093), (6665362,6665413,20000153),
  (6665372,6665383,20000033), (6665382,6665413,20000093), (6665384,6665437,20000159), (6665394,6663611,19994647), (6665404,6663599,19994581), (6665414,6665437,20000069),
  (6665424,6663593,19994503), (6665434,6663451,19994047), (6665444,6665497,20000159), (6665446,6665497,20000153), (6665454,6663593,19994413), (6665456,6663611,19994461),
  (6665464,6663229,19993291), (6665466,6665497,20000093), (6665476,6665497,20000063), (6665486,6665539,20000159), (6665496,6665497,20000003), (6665506,6665537,20000093),
  (6665516,6665567,20000153), (6665526,6665537,20000033), (6665536,6665567,20000093), (6665538,6665591,20000159), (6665546,6665597,20000153), (6665548,6665597,20000147),
  (6665558,6665611,20000159), (6665568,6665591,20000069), (6665578,6665627,20000147), (6665588,6665639,20000153), (6665598,6663487,19993663), (6665608,6665639,20000093),
  (6665618,6665671,20000159), (6665620,6665671,20000153), (6665628,6665639,20000033), (6665630,6663407,19993327), (6665640,6665689,20000147), (6665650,6665671,20000063),
  (6665660,6665671,20000033), (6665670,6665719,20000147), (6665680,6665707,20000081), (6665690,6665741,20000153), (6665692,6665741,20000147), (6665700,6663347,19992937),
  (6665702,6663329,19992877), (6665712,6663311,19992793), (6665722,6665773,20000153), (6665732,6663089,19992067), (6665742,6665773,20000093), (6665752,6665803,20000153),
  (6665762,6665773,20000033), (6665772,6665803,20000093), (6665774,6665801,20000081), (6665782,6665831,20000147), (6665784,6663089,19991911), (6665794,6665843,20000147),
  (6665804,6665831,20000081), (6665814,6663103,19991863), (6665824,6665873,20000147), (6665834,6665861,20000081), (6665844,6663089,19991731), (6665854,6665881,20000081),
  (6665856,6665909,20000159), (6665864,6665917,20000159), (6665866,6665917,20000153)
]

def FB7_1 : List (ℕ × ℕ × ℕ) :=
[
  (6665876,6665927,20000153), (6665886,6665917,20000093), (6665896,6665947,20000153), (6665906,6665959,20000159), (6665916,6665947,20000093), (6665926,6665947,20000063),
  (6665936,6665987,20000153), (6665938,6665987,20000147), (6665946,6665947,20000003), (6665948,6666001,20000159), (6665958,6665959,20000003), (6665968,6662707,19990213),
  (6665978,6666029,20000153), (6665988,6662707,19990153), (6665998,6666047,20000147), (6666008,6666061,20000159), (6666010,6666061,20000153), (6666018,6666029,20000033),
  (6666020,6666047,20000081), (6666030,6666061,20000093), (6666040,6666061,20000063), (6666050,6666061,20000033), (6666060,6666061,20000003), (6666070,6666097,20000081),
  (6666080,6666133,20000159), (6666090,6662177,19988257), (6666092,6662209,19988347), (6666100,6662101,19987999), (6666102,6666133,20000093), (6666112,6666133,20000063),
  (6666122,6666173,20000153), (6666132,6666133,20000003), (6666142,6666173,20000093), (6666152,6666203,20000153), (6666162,6666173,20000033), (6666172,6666223,20000153),
  (6666174,6666223,20000147), (6666182,6666203,20000063), (6666184,6661549,19986091), (6666194,6661423,19985683), (6666204,6661379,19985521), (6666214,6666241,20000081),
  (6666224,6661189,19984891), (6666234,6661069,19984501), (6666244,6660763,19983553), (6666246,6666269,20000069), (6666254,6660799,19983631), (6666256,6660557,19982899),
  (6666264,6660649,19983151), (6666266,6660587,19982959), (6666276,6660427,19982449), (6666286,6666337,20000153), (6666296,6666347,20000153), (6666306,6666337,20000093),
  (6666316,6666347,20000093), (6666326,6666379,20000159), (6666328,6666379,20000153), (6666336,6666347,20000033), (6666338,6666391,20000159), (6666348,6666379,20000093),
  (6666358,6666379,20000063), (6666368,6666391,20000069), (6666378,6666379,20000003), (6666388,6666437,20000147), (6666398,6666449,20000153), (6666408,6657773,19974091),
  (6666410,6666437,20000081), (6666418,6666467,20000147), (6666420,6657367,19972837), (6666430,6666479,20000147), (6666440,6666467,20000081), (6666450,6656077,19968877),
  (6666460,6666509,20000147), (6666470,6666523,20000159), (6666480,6654331,19963549), (6666482,6666509,20000081), (6666490,6653839,19962043), (6666492,6666523,20000093),
  (6666500,6666551,20000153), (6666502,6666551,20000147), (6666512,6666563,20000153), (6666522,6666523,20000003), (6666532,6666563,20000093), (6666542,6666593,20000153),
  (6666552,6666563,20000033), (6666562,6666613,20000153), (6666564,6666617,20000159), (6666572,6666599,20000081), (6666574,6642319,19927231), (6666582,6666613,20000093),
  (6666584,6639349,19918291), (6666594,6666617,20000069), (6666604,6630319,19891141), (6666614,6623411,19870387), (6666624,6613151,19839577), (6666634,6666683,20000147),
  (6666644,6563981,19692007), (6666646,6553567,19660759), (6666654,6476161,19428517), (6666656,6666683,20000081), (6666664,5333269,15999811), (6666666,6666719,20000159),
  (12153355,12153397,20000069), (13333334,13333433,20000147), (13333340,13333403,20000093), (13333344,13333391,20000069), (13333354,13333409,20000081), (13333364,13333427,20000093),
  (13333374,13333429,20000081), (13333376,13229143,19843651), (13333384,13333427,20000063), (13333386,13333433,20000069), (13333394,13333501,20000159), (13333396,13333499,20000153),
  (13333406,13333513,20000159), (13333416,13279631,19919323), (13333420,13281967,19922821), (13333426,13333429,20000003), (13333436,13333543,20000159), (13333444,13333543,20000147),
  (13333446,13333553,20000159), (13333456,13333511,20000081), (13333458,13333561,20000153), (13333464,13333511,20000069), (13333466,13333513,20000069), (13333468,13333511,20000063),
  (13333476,13333499,20000033), (13333478,13333577,20000147), (13333488,13333543,20000081), (13333494,13333601,20000159), (13333498,13333601,20000153), (13333500,13333543,20000063),
  (13333508,13333511,20000003), (13333512,13308619,19962661), (13333514,13333613,20000147), (13333518,13333561,20000063), (13333528,13310603,19965613), (13333538,13333601,20000093),
  (13333540,13333543,20000003), (13333548,13312807,19968889), (13333550,13333657,20000159), (13333560,13313939,19970569), (13333570,13333633,20000093), (13333580,13333679,20000147),
  (13333590,13333693,20000153), (13333600,13316911,19974967), (13333610,13333709,20000147), (13333620,13318051,19976647), (13333622,13318141,19976779), (13333628,13318307,19977019),
  (13333630,13333693,20000093), (13333632,13333739,20000159), (13333640,13333739,20000147), (13333642,13318897,19977883), (13333652,13319611,19978939), (13333662,13333709,20000069),
  (13333672,13320479,19980211), (13333682,13320617,19980403), (13333686,13333709,20000033), (13333690,13333693,20000003), (13333692,13333739,20000069), (13333694,13333757,20000093),
  (13333702,13333757,20000081), (13333704,13333811,20000159), (13333712,13333811,20000147), (13333714,13333757,20000063), (13333724,13333787,20000093), (13333734,13333841,20000159),
  (13333744,13333787,20000063), (13333752,13323119,19984051), (13333754,13333757,20000003), (13333762,13323377,19984423), (13333764,13333811,20000069), (13333774,13333829,20000081),
  (13333776,13333883,20000159), (13333784,13333883,20000147), (13333786,13333849,20000093), (13333794,13333849,20000081), (13333796,13324151,19985533), (13333806,13333909,20000153),
  (13333812,13324151,19985509), (13333816,13324523,19986061), (13333826,13333849,20000033), (13333836,13333883,20000069), (13333846,13333909,20000093), (13333856,13325243,19987081),
  (13333858,13333921,20000093), (13333866,13333973,20000159), (13333868,13325519,19987477), (13333870,13333973,20000153), (13333876,13325591,19987573), (13333878,13333981,20000153),
  (13333880,13333883,20000003), (13333888,13325623,19987603), (13333898,13333921,20000033), (13333908,13334011,20000153), (13333918,13334021,20000153), (13333928,13326263,19988503),
  (13333938,13333981,20000063), (13333940,13326587,19988971), (13333948,13334011,20000093), (13333950,13334053,20000153), (13333958,13334021,20000093), (13333960,13326791,19989247),
  (13333970,13334017,20000069), (13333974,13334081,20000159), (13333978,13334081,20000153), (13333980,13326811,19989247), (13333988,13334011,20000033), (13333990,13334093,20000153),
  (13334000,13334099,20000147), (13334010,13334117,20000159), (13334012,13327343,19989997), (13334020,13327471,19990177), (13334022,13334129,20000159), (13334024,13327543,19990279),
  (13334030,13334129,20000147), (13334032,13327403,19990057), (13334042,13327709,19990501), (13334044,13334147,20000153), (13334052,13334099,20000069), (13334058,13334081,20000033),
  (13334062,13334117,20000081), (13334072,13334179,20000159), (13334078,13334081,20000003), (13334082,13334129,20000069), (13334092,13334147,20000081), (13334094,13334201,20000159),
  (13334102,13334201,20000147), (13334104,13334203,20000147), (13334112,13328207,19991143), (13334114,13334221,20000159), (13334120,13328179,19991089), (13334124,13334231,20000159),
  (13334134,13334197,20000093), (13334144,13334147,20000003), (13334154,13334261,20000159), (13334164,13334267,20000153), (13334174,13334281,20000159), (13334176,13334231,20000081),
  (13334184,13334291,20000159), (13334186,13334249,20000093), (13334194,13334249,20000081), (13334196,13334303,20000159), (13334206,13334261,20000081), (13334216,13334263,20000069),
  (13334226,13334329,20000153), (13334236,13334291,20000081), (13334246,13334249,20000003), (13334256,13334311,20000081), (13334258,13334281,20000033), (13334266,13334329,20000093),
  (13334268,13334311,20000063), (13334278,13334381,20000153), (13334288,13334351,20000093), (13334298,13334401,20000153), (13334308,13334351,20000063), (13334314,13334317,20000003),
  (13334318,13334381,20000093), (13334328,13334383,20000081), (13334338,13334437,20000147)
]

def FB7_2 : List (ℕ × ℕ × ℕ) :=
[
  (13334340,13334383,20000063), (13334346,13334401,20000081), (13334348,13334351,20000003), (13334350,13329829,19993219), (13334360,13334459,20000147), (13334370,13334473,20000153),
  (13334380,13334479,20000147), (13334388,13334491,20000153), (13334390,13334437,20000069), (13334394,13334437,20000063), (13334400,13334507,20000159), (13334410,13334513,20000153),
  (13334420,13334423,20000003), (13334422,13334521,20000147), (13334430,13334537,20000159), (13334432,13334479,20000069), (13334442,13330073,19993447), (13334450,13334513,20000093),
  (13334452,13334551,20000147), (13334456,13334479,20000033), (13334462,13334569,20000159), (13334464,13334507,20000063), (13334472,13330531,19994089), (13334482,13334537,20000081),
  (13334492,13330579,19994131), (13334494,13334597,20000153), (13334502,13334609,20000159), (13334504,13334611,20000159), (13334512,13334611,20000147), (13334514,13334569,20000081),
  (13334524,13334623,20000147), (13334532,13330531,19993999), (13334534,13334597,20000093), (13334542,13334597,20000081), (13334544,13330843,19994449), (13334554,13334653,20000147),
  (13334564,13334663,20000147), (13334574,13334597,20000033), (13334576,13334683,20000159), (13334584,13334683,20000147), (13334586,13334609,20000033), (13334596,13330987,19994587),
  (13334606,13334653,20000069), (13334608,13334663,20000081), (13334616,13334719,20000153), (13334618,13331117,19994749), (13334626,13331093,19994701), (13334636,13334683,20000069),
  (13334646,13334701,20000081), (13334656,13334719,20000093), (13334658,13334701,20000063), (13334666,13330973,19994461), (13334668,13331287,19994929), (13334678,13334701,20000033),
  (13334684,13330943,19994389), (13334688,13331299,19994917), (13334698,13334801,20000153), (13334700,13334807,20000159), (13334702,13334801,20000147), (13334708,13334807,20000147),
  (13334718,13334821,20000153), (13334728,13334831,20000153), (13334730,13331509,19995169), (13334740,13334843,20000153), (13334748,13331287,19994809), (13334750,13334857,20000159),
  (13334756,13334819,20000093), (13334760,13334807,20000069), (13334766,13334821,20000081), (13334780,13334843,20000093), (13334820,13334927,20000159), (13334894,13335001,20000159),
  (13335046,13331797,19995127), (13335138,13335181,20000063), (19994990,19995149,20000159), (19995272,19995433,20000161), (19995430,19995583,20000153), (19995482,19995643,20000161),
  (19995596,19995673,20000077), (19995712,19990673,19994959), (19995728,19995889,20000161), (19995752,19990783,19995029), (19995758,19995919,20000161), (19995770,19995929,20000159),
  (19995772,19995919,20000147), (19995780,19990931,19995149), (19995792,19995953,20000161), (19995794,19995953,20000159), (19995800,19995959,20000159), (19995802,19995883,20000081),
  (19995822,19995929,20000107), (19995844,19996003,20000159), (19995890,19996049,20000159), (19995894,19996001,20000107), (19995896,19996049,20000153), (19995902,19996061,20000159),
  (19995904,19995973,20000069), (19995910,19996003,20000093), (19995912,19996073,20000161), (19995916,19995979,20000063), (19995924,19996001,20000077), (19995926,19996073,20000147),
  (19995934,19996003,20000069), (19995938,19996099,20000161), (19995946,19996099,20000153), (19995948,19996007,20000059), (19995954,19996061,20000107), (19995956,19996049,20000093),
  (19995968,19996129,20000161), (19996048,19996201,20000153), (19996050,19996073,20000023), (19996056,19996133,20000077), (19996066,19996219,20000153), (19996070,19996139,20000069),
  (19996076,19996139,20000063), (19996078,19990811,19994731), (19996090,19990673,19994581), (19996098,19996121,20000023), (19996100,19996261,20000161), (19996108,19996261,20000153),
  (19996112,19996219,20000107), (19996120,19996279,20000159), (19996202,19996279,20000077), (19996210,19996357,20000147), (19996214,19996321,20000107), (19996222,19990811,19994587),
  (19996224,19996331,20000107), (19996230,19990879,19994647), (19996232,19996393,20000161), (19996240,19996393,20000153), (19996244,19996321,20000077), (19996246,19996393,20000147),
  (19996252,19996411,20000159), (19996254,19996331,20000077), (19996256,19996409,20000153), (19996266,19996343,20000077), (19996272,19996331,20000059), (19996274,19996421,20000147),
  (19996276,19996429,20000153), (19996368,19990783,19994413), (19996374,19996451,20000077), (19996376,19996469,20000093), (19996378,19996447,20000069), (19996384,19996447,20000063),
  (19996396,19996489,20000093), (19996398,19996421,20000023), (19996406,19996567,20000161), (19996410,19996469,20000059), (19996418,19996579,20000161), (19996420,19996579,20000159),
  (19996426,19996579,20000153), (19996428,19996451,20000023), (19996430,19996583,20000153), (19996478,19996547,20000069), (19996520,19996597,20000077), (19996522,19990637,19994113),
  (19996528,19996621,20000093), (19996530,19990609,19994077), (19996542,19996649,20000107), (19996550,19996597,20000047), (19996552,19996621,20000069), (19996558,19996651,20000093),
  (19996570,19996663,20000093), (19996572,19996733,20000161), (19996574,19996733,20000159), (19996580,19996733,20000153), (19996592,19996751,20000159), (19996594,19996663,20000069),
  (19996600,19996663,20000063), (19996630,19996789,20000159), (19996676,19996783,20000107), (19996682,19996789,20000107), (19996694,19996853,20000159), (19996696,19996789,20000093),
  (19996702,19996861,20000159), (19996704,19996751,20000047), (19996712,19996871,20000159), (19996716,19996793,20000077), (19996724,19996871,20000147), (19996726,19996789,20000063),
  (19996734,19996793,20000059), (19996738,19996831,20000093), (19996746,19996853,20000107), (19996748,19996771,20000023), (19996756,19996789,20000033), (19996836,19996859,20000023),
  (19996840,19996993,20000153), (19996848,19996871,20000023), (19996850,19997011,20000161), (19996856,19997017,20000161), (19996858,19997017,20000159), (19996870,19997023,20000153),
  (19996876,19997023,20000147), (19996878,19990457,19993577), (19996890,19990409,19993517), (19996892,19996969,20000077), (19996898,19996961,20000063), (19996900,19996993,20000093),
  (19996902,19996961,20000059), (19996908,19997069,20000161), (19996938,19997099,20000161), (19996982,19997129,20000147), (19996992,19997099,20000107), (19996994,19997147,20000153),
  (19997000,19997161,20000161), (19997002,19997161,20000159), (19997010,19997171,20000161), (19997014,19997161,20000147), (19997022,19997183,20000161), (19997024,19997183,20000159),
  (19997030,19997183,20000153), (19997032,19997179,20000147), (19997044,19989839,19992793), (19997052,19997129,20000077), (19997054,19997161,20000107), (19997146,19997227,20000081),
  (19997148,19997171,20000023), (19997154,19990093,19992937), (19997156,19997317,20000161), (19997158,19997317,20000159), (19997166,19990049,19992881), (19997168,19997227,20000059),
  (19997174,19997333,20000159), (19997176,19997209,20000033), (19997178,19997339,20000161), (19997184,19989887,19992701), (19997196,19997357,20000161), (19997198,19997357,20000159),
  (19997206,19997209,20000003), (19997210,19997357,20000147), (19997218,19997251,20000033), (19997228,19997297,20000069), (19997250,19997357,20000107), (19997298,19997459,20000161),
  (19997300,19997459,20000159), (19997308,19989839,19992529), (19997312,19997473,20000161), (19997320,19997473,20000153), (19997322,19997399,20000077), (19997328,19997489,20000161),
  (19997330,19997489,20000159), (19997336,19997489,20000153), (19997338,19989707,19992367), (19997340,19997399,20000059), (19997342,19997489,20000147), (19997348,19997441,20000093),
  (19997350,19997413,20000063), (19997352,19997459,20000107), (19997358,19989743,19992383), (19997370,19997531,20000161), (19997372,19997533,20000161), (19997374,19997533,20000159),
  (19997454,19997531,20000077), (19997466,19997489,20000023), (19997472,19997531,20000059), (19997474,19997581,20000107), (19997476,19989341,19991863), (19997482,19997641,20000159),
  (19997494,19997641,20000147), (19997496,19997657,20000161), (19997502,19997609,20000107)
]

def FB7_3 : List (ℕ × ℕ × ℕ) :=
[
  (19997504,19997657,20000153), (19997512,19997581,20000069), (19997516,19997609,20000093), (19997524,19997683,20000159), (19997526,19989391,19991863), (19997618,19997779,20000161),
  (19997620,19997779,20000159), (19997626,19997779,20000153), (19997628,19989113,19991483), (19997636,19997743,20000107), (19997640,19997717,20000077), (19997646,19997807,20000161),
  (19997648,19997807,20000159), (19997650,19997743,20000093), (19997656,19997689,20000033), (19997658,19997717,20000059), (19997670,19997717,20000047), (19997676,19997837,20000161),
  (19997678,19997837,20000159), (19997722,19997869,20000147), (19997770,19988783,19991011), (19997772,19988783,19991009), (19997774,19997867,20000093), (19997780,19997827,20000047),
  (19997792,19997953,20000161), (19997794,19997953,20000159), (19997800,19997953,20000153), (19997802,19997963,20000161), (19997810,19997963,20000153), (19997814,19997837,20000023),
  (19997822,19997869,20000047), (19997824,19997893,20000069), (19997830,19997911,20000081), (19997832,19997993,20000161), (19997874,19997897,20000023), (19997876,19998029,20000153),
  (19997924,19998031,20000107), (19997926,19988099,19990171), (19997934,19997993,20000059), (19997938,19998031,20000093), (19997946,19997993,20000047), (19997948,19998029,20000081),
  (19997954,19998047,20000093), (19997956,19987769,19989811), (19997968,19998031,20000063), (19997974,19987949,19989973), (19997976,19988009,19990031), (19997978,19998047,20000069),
  (19997984,19998047,20000063), (19997994,19987993,19989997), (19997996,19998149,20000153), (19998078,19987573,19989493), (19998090,19998149,20000059), (19998092,19998169,20000077),
  (19998098,19998161,20000063), (19998100,19998169,20000069), (19998102,19998263,20000161), (19998108,19987523,19989413), (19998112,19987403,19989289), (19998120,19987379,19989257),
  (19998122,19998229,20000107), (19998128,19998221,20000093), (19998130,19998163,20000033), (19998138,19998161,20000023), (19998142,19987367,19989223), (19998150,19987309,19989157),
  (19998152,19998229,20000077), (19998232,19986737,19988503), (19998242,19998403,20000161), (19998244,19998403,20000159), (19998246,19998353,20000107), (19998252,19998413,20000161),
  (19998254,19998413,20000159), (19998266,19998427,20000161), (19998272,19998353,20000081), (19998274,19998427,20000153), (19998276,19998383,20000107), (19998282,19986541,19988257),
  (19998292,19998373,20000081), (19998294,19998353,20000059), (19998296,19998403,20000107), (19998302,19998383,20000081), (19998304,19998373,20000069), (19998396,19985831,19987433),
  (19998398,19998551,20000153), (19998406,19998553,20000147), (19998410,19998571,20000161), (19998416,19998577,20000161), (19998418,19998577,20000159), (19998420,19998497,20000077),
  (19998426,19998533,20000107), (19998428,19998521,20000093), (19998436,19984931,19986493), (19998440,19998599,20000159), (19998448,19998607,20000159), (19998450,19998497,20000047),
  (19998456,19998617,20000161), (19998458,19998617,20000159), (19998542,19998701,20000159), (19998548,19998701,20000153), (19998550,19998553,20000003), (19998552,19998599,20000047),
  (19998558,19998617,20000059), (19998570,19998677,20000107), (19998572,19998733,20000161), (19998574,19998733,20000159), (19998580,19998733,20000153), (19998592,19984361,19985767),
  (19998594,19998701,20000107), (19998600,19998677,20000077), (19998602,19998683,20000081), (19998610,19998757,20000147), (19998614,19998721,20000107), (19998646,19998679,20000033),
  (19998676,19998757,20000081), (19998696,19998743,20000047), (19998702,19998809,20000107), (19998704,19983043,19984337), (19998712,19998859,20000147), (19998716,19998877,20000161),
  (19998724,19998877,20000153), (19998726,19982969,19984241), (19998734,19998841,20000107), (19998738,19998899,20000161), (19998746,19998899,20000153), (19998748,19998841,20000093),
  (19998754,19998757,20000003), (19998756,19998917,20000161), (19998768,19982449,19983679), (19998848,19998917,20000069), (19998850,19998943,20000093), (19998856,19998949,20000093),
  (19998858,19999019,20000161), (19998870,19998977,20000107), (19998876,19998899,20000023), (19998878,19981021,19982141), (19998884,19998991,20000107), (19998890,19998949,20000059),
  (19998892,19980293,19981399), (19998898,19998991,20000093), (19998900,19998977,20000077), (19998908,19999069,20000161), (19998912,19999019,20000107), (19998920,19999027,20000107),
  (19998922,19999069,20000147), (19998928,19998991,20000063), (19998930,19998989,20000059), (19998964,19999117,20000153), (19998970,19999117,20000147), (19998980,19999127,20000147),
  (19999010,19999117,20000107), (19999014,19978649,19979633), (19999022,19999069,20000047), (19999024,19999117,20000093), (19999030,19978319,19979287), (19999032,19999193,20000161),
  (19999044,19978037,19978991), (19999046,19999207,20000161), (19999052,19999159,20000107), (19999054,19999207,20000153), (19999066,19999219,20000153), (19999072,19999219,20000147),
  (19999074,19977427,19978351), (19999076,19999237,20000161), (19999168,19999321,20000153), (19999174,19999333,20000159), (19999176,19999283,20000107), (19999178,19999339,20000161),
  (19999184,19999261,20000077), (19999196,19999303,20000107), (19999198,19999261,20000063), (19999206,19999283,20000077), (19999210,19999303,20000093), (19999218,19999379,20000161),
  (19999220,19999379,20000159), (19999226,19999387,20000161), (19999228,19999387,20000159), (19999248,19999307,20000059), (19999308,19970351,19971041), (19999312,19999471,20000159),
  (19999320,19999481,20000161), (19999322,19999481,20000159), (19999328,19999481,20000153), (19999330,19999423,20000093), (19999334,19999481,20000147), (19999338,19968973,19969633),
  (19999342,19999501,20000159), (19999350,19999373,20000023), (19999352,19999411,20000059), (19999358,19999519,20000161), (19999364,19999471,20000107), (19999370,19999439,20000069),
  (19999372,19999519,20000147), (19999374,19999481,20000107), (19999380,19999439,20000059), (19999384,19999543,20000159), (19999394,19999547,20000153), (19999466,19999547,20000081),
  (19999472,19999631,20000159), (19999474,19999543,20000069), (19999476,19999583,20000107), (19999482,19960687,19961203), (19999484,19999631,20000147), (19999494,19959857,19960361),
  (19999496,19999543,20000047), (19999502,19999663,20000161), (19999504,19999663,20000159), (19999512,19958443,19958929), (19999516,19999663,20000147), (19999524,19999631,20000107),
  (19999526,19999549,20000023), (19999534,19999537,20000003), (19999538,19999697,20000159), (19999618,19946501,19946881), (19999620,19999697,20000077), (19999626,19945901,19946273),
  (19999628,19999789,20000161), (19999636,19999789,20000153), (19999640,19999663,20000023), (19999648,19999729,20000081), (19999650,19999697,20000047), (19999656,19999817,20000161),
  (19999658,19999817,20000159), (19999670,19999831,20000161), (19999676,19999739,20000063), (19999678,19999831,20000153), (19999690,19999843,20000153), (19999692,19999739,20000047),
  (19999700,19932673,19932971), (19999728,19925749,19926019), (19999770,19999817,20000047), (19999772,19999831,20000059), (19999774,19999927,20000153), (19999780,19999927,20000147),
  (19999792,19999873,20000081), (19999794,19999817,20000023), (19999800,19898971,19899169), (19999802,19999963,20000161), (19999810,19999963,20000153), (19999814,19999891,20000077),
  (19999822,19999981,20000159), (19999824,19885507,19885681), (19999830,19881461,19881629), (19999832,19999909,20000077), (19999844,20000003,20000159), (19999846,19999999,20000153),
  (19999924,20000077,20000153), (19999926,20000033,20000107), (19999934,20000093,20000159), (19999938,19671979,19672039), (19999946,20000107,20000161), (19999948,20000107,20000159),
  (19999954,20000107,20000153), (19999956,20000063,20000107), (19999968,19354693,19354723), (19999974,20000081,20000107), (19999976,20000069,20000093), (19999978,20000059,20000081),
  (19999984,20000077,20000093), (19999996,20000077,20000081), (19999998,20000159,20000161)
]

def FB7 : List (ℕ × ℕ × ℕ) := FB7_0 ++ FB7_1 ++ FB7_2 ++ FB7_3

set_option maxHeartbeats 0 in
def gFB7_0 : {_u : Unit // checkFBList 20000000 20000161 P4482 FB7_0 = true} := ⟨(), by decide +kernel⟩

set_option maxHeartbeats 0 in
def gFB7_1 : {_u : Unit // checkFBList 20000000 20000161 P4482 FB7_1 = true} := ⟨(), by decide +kernel⟩

set_option maxHeartbeats 0 in
def gFB7_2 : {_u : Unit // checkFBList 20000000 20000161 P4482 FB7_2 = true} := ⟨(), by decide +kernel⟩

set_option maxHeartbeats 0 in
def gFB7_3 : {_u : Unit // checkFBList 20000000 20000161 P4482 FB7_3 = true} := ⟨(), by decide +kernel⟩

private theorem fb7_cov : ∀ t ∈ FB7, HalfCellCov 20000000 20000161 t.1 := by
  intro t ht
  simp only [FB7, List.mem_append] at ht
  rcases ht with ((h | h) | h) | h
  · exact checkFBList_sound 20000000 20000161 4482 P4482 gP4482_sorted.2 P4482_complete (by norm_num) FB7_0 gFB7_0.2 t h
  · exact checkFBList_sound 20000000 20000161 4482 P4482 gP4482_sorted.2 P4482_complete (by norm_num) FB7_1 gFB7_1.2 t h
  · exact checkFBList_sound 20000000 20000161 4482 P4482 gP4482_sorted.2 P4482_complete (by norm_num) FB7_2 gFB7_2.2 t h
  · exact checkFBList_sound 20000000 20000161 4482 P4482 gP4482_sorted.2 P4482_complete (by norm_num) FB7_3 gFB7_3.2 t h

def runD7Block0 : Bool :=
  precompMasks 65536 P4482 fun ms =>
  force (sieveFrom0 65536 4482 S4482 393216 ms) fun pBM0 =>
  force (sieveMulti 65536 4 16100000 ms) fun qBM0 =>
  runBlock0 20000000 16 65536 4482 S4482 65536 16 ms FB7
    (fun k => checkBox 20000000 20000161 k pBM0 0 393216 qBM0 16100000 262144)

set_option maxHeartbeats 0 in
def gD7_b0 : {_u : Unit // runD7Block0 = true} := ⟨(), by decide +kernel⟩

def runD7Chunk1 : Bool :=
  precompMasks 65536 P4482 fun ms =>
  force (sieveFrom0 65536 4482 S4482 393216 ms) fun pBM0 =>
  force (sieveMulti 65536 4 16100000 ms) fun qBM0 =>
  runChunk 20000000 16 65536 4800 65536 1 ms FB7
    (fun k => checkBox 20000000 20000161 k pBM0 0 393216 qBM0 16100000 262144)

set_option maxHeartbeats 0 in
def gD7_c1 : {_u : Unit // runD7Chunk1 = true} := ⟨(), by decide +kernel⟩

def runD7Chunk2 : Bool :=
  precompMasks 65536 P4482 fun ms =>
  force (sieveFrom0 65536 4482 S4482 393216 ms) fun pBM0 =>
  force (sieveMulti 65536 4 16100000 ms) fun qBM0 =>
  runChunk 20000000 16 65536 4800 131072 9 ms FB7
    (fun k => checkBox 20000000 20000161 k pBM0 0 393216 qBM0 16100000 262144)

set_option maxHeartbeats 0 in
def gD7_c2 : {_u : Unit // runD7Chunk2 = true} := ⟨(), by decide +kernel⟩

def runD7Chunk3 : Bool :=
  precompMasks 65536 P4482 fun ms =>
  runChunk 20000000 16 65536 4800 720896 20 ms FB7 (fun _ => false)

set_option maxHeartbeats 0 in
def gD7_c3 : {_u : Unit // runD7Chunk3 = true} := ⟨(), by decide +kernel⟩

def runD7Chunk4 : Bool :=
  precompMasks 65536 P4482 fun ms =>
  runChunk 20000000 16 65536 4800 2031616 20 ms FB7 (fun _ => false)

set_option maxHeartbeats 0 in
def gD7_c4 : {_u : Unit // runD7Chunk4 = true} := ⟨(), by decide +kernel⟩

def runD7Chunk5 : Bool :=
  precompMasks 65536 P4482 fun ms =>
  runChunk 20000000 16 65536 4800 3342336 20 ms FB7 (fun _ => false)

set_option maxHeartbeats 0 in
def gD7_c5 : {_u : Unit // runD7Chunk5 = true} := ⟨(), by decide +kernel⟩

def runD7Chunk6 : Bool :=
  precompMasks 65536 P4482 fun ms =>
  runChunk 20000000 16 65536 4800 4653056 20 ms FB7 (fun _ => false)

set_option maxHeartbeats 0 in
def gD7_c6 : {_u : Unit // runD7Chunk6 = true} := ⟨(), by decide +kernel⟩

def runD7Chunk7 : Bool :=
  precompMasks 65536 P4482 fun ms =>
  force (sieveMulti 65536 2 5350000 ms) fun pBM1 =>
  force (sieveMulti 65536 4 16100000 ms) fun qBM0 =>
  runChunk 20000000 16 65536 4800 5963776 20 ms FB7
    (fun k => checkBox 20000000 20000161 k pBM1 5350000 131072 qBM0 16100000 262144)

set_option maxHeartbeats 0 in
def gD7_c7 : {_u : Unit // runD7Chunk7 = true} := ⟨(), by decide +kernel⟩

def runD7Chunk8 : Bool :=
  precompMasks 65536 P4482 fun ms =>
  runChunk 20000000 16 65536 4800 7274496 20 ms FB7 (fun _ => false)

set_option maxHeartbeats 0 in
def gD7_c8 : {_u : Unit // runD7Chunk8 = true} := ⟨(), by decide +kernel⟩

def runD7Chunk9 : Bool :=
  precompMasks 65536 P4482 fun ms =>
  runChunk 20000000 16 65536 4800 8585216 20 ms FB7 (fun _ => false)

set_option maxHeartbeats 0 in
def gD7_c9 : {_u : Unit // runD7Chunk9 = true} := ⟨(), by decide +kernel⟩

def runD7Chunk10 : Bool :=
  precompMasks 65536 P4482 fun ms =>
  runChunk 20000000 16 65536 4800 9895936 20 ms FB7 (fun _ => false)

set_option maxHeartbeats 0 in
def gD7_c10 : {_u : Unit // runD7Chunk10 = true} := ⟨(), by decide +kernel⟩

def runD7Chunk11 : Bool :=
  precompMasks 65536 P4482 fun ms =>
  runChunk 20000000 16 65536 4800 11206656 20 ms FB7 (fun _ => false)

set_option maxHeartbeats 0 in
def gD7_c11 : {_u : Unit // runD7Chunk11 = true} := ⟨(), by decide +kernel⟩

def runD7Chunk12 : Bool :=
  precompMasks 65536 P4482 fun ms =>
  force (sieveMulti 65536 4 10700000 ms) fun pBM2 =>
  force (sieveMulti 65536 4 16100000 ms) fun qBM0 =>
  runChunk 20000000 16 65536 4800 12517376 20 ms FB7
    (fun k => checkBox 20000000 20000161 k pBM2 10700000 262144 qBM0 16100000 262144)

set_option maxHeartbeats 0 in
def gD7_c12 : {_u : Unit // runD7Chunk12 = true} := ⟨(), by decide +kernel⟩

def runD7Chunk13 : Bool :=
  precompMasks 65536 P4482 fun ms =>
  runChunk 20000000 16 65536 4800 13828096 20 ms FB7 (fun _ => false)

set_option maxHeartbeats 0 in
def gD7_c13 : {_u : Unit // runD7Chunk13 = true} := ⟨(), by decide +kernel⟩

def runD7Chunk14 : Bool :=
  precompMasks 65536 P4482 fun ms =>
  runChunk 20000000 16 65536 4800 15138816 20 ms FB7 (fun _ => false)

set_option maxHeartbeats 0 in
def gD7_c14 : {_u : Unit // runD7Chunk14 = true} := ⟨(), by decide +kernel⟩

def runD7Chunk15 : Bool :=
  precompMasks 65536 P4482 fun ms =>
  runChunk 20000000 16 65536 4800 16449536 20 ms FB7 (fun _ => false)

set_option maxHeartbeats 0 in
def gD7_c15 : {_u : Unit // runD7Chunk15 = true} := ⟨(), by decide +kernel⟩

def runD7Chunk16 : Bool :=
  precompMasks 65536 P4482 fun ms =>
  runChunk 20000000 16 65536 4800 17760256 25 ms FB7 (fun _ => false)

set_option maxHeartbeats 0 in
def gD7_c16 : {_u : Unit // runD7Chunk16 = true} := ⟨(), by decide +kernel⟩

def runD7Chunk17 : Bool :=
  precompMasks 65536 P4482 fun ms =>
  runChunk 20000000 16 65536 4800 19398656 9 ms FB7 (fun _ => false)

set_option maxHeartbeats 0 in
def gD7_c17 : {_u : Unit // runD7Chunk17 = true} := ⟨(), by decide +kernel⟩

def runD7Chunk18 : Bool :=
  precompMasks 65536 P4482 fun ms =>
  force (sieveMulti 65536 6 15950000 ms) fun pBM3 =>
  force (sieveMulti 65536 4 16100000 ms) fun qBM0 =>
  force (sieveMulti 65536 6 14400000 ms) fun pBM4 =>
  force (sieveMulti 65536 4 14500000 ms) fun qBM4 =>
  force (sieveMulti 65536 4 19738018 ms) fun pBM5 =>
  runChunk 20000000 16 65536 4800 19988480 1 ms FB7
    (fun k =>
      checkBox 20000000 20000161 k pBM3 15950000 393216 qBM0 16100000 262144 ||
      checkBox 20000000 20000161 k pBM4 14400000 393216 qBM4 14500000 262144 ||
      checkBox 20000000 20000161 k pBM5 19738018 262144 pBM5 19738018 262144)

set_option maxHeartbeats 0 in
def gD7_c18 : {_u : Unit // runD7Chunk18 = true} := ⟨(), by decide +kernel⟩

private theorem covD7_c1 : ∀ k, 65536 ≤ k → k < 131072 → k < 19999999 → HalfCellCov 20000000 20000161 k := by
  have hP0 : ∀ i < 393216, (sieveFrom0 65536 4482 S4482 393216 (precompMasksList 65536 P4482)).testBit i = true → i.Prime :=
    sieveFrom0_sound 65536 4482 S4482 393216 P4482 S4482_sound P4482_complete P4482_ge2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hQ0 : ∀ i < 262144, (sieveMulti 65536 4 16100000 (precompMasksList 65536 P4482)).testBit i = true → (16100000 + i).Prime :=
    sieveMulti_sound 65536 4 16100000 4482 P4482 P4482_complete P4482_ge2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hrun := gD7_c1.2; unfold runD7Chunk1 at hrun; rw [precompMasks_eq, force_eq, force_eq] at hrun
  exact runChunk_sound 20000000 20000161 16 65536 4800 65536 1 4482 P4482 P4482_complete P4482_ge2
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    FB7 fb7_cov _ (fun m hm => checkBox_sound 20000000 20000161 m _ 0 393216 _ 16100000 262144 (fun i hi h => by simpa using hP0 i hi h) hQ0 (by norm_num) (by norm_num) hm) hrun

private theorem covD7_c2 : ∀ k, 131072 ≤ k → k < 720896 → k < 19999999 → HalfCellCov 20000000 20000161 k := by
  have hP0 : ∀ i < 393216, (sieveFrom0 65536 4482 S4482 393216 (precompMasksList 65536 P4482)).testBit i = true → i.Prime :=
    sieveFrom0_sound 65536 4482 S4482 393216 P4482 S4482_sound P4482_complete P4482_ge2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hQ0 : ∀ i < 262144, (sieveMulti 65536 4 16100000 (precompMasksList 65536 P4482)).testBit i = true → (16100000 + i).Prime :=
    sieveMulti_sound 65536 4 16100000 4482 P4482 P4482_complete P4482_ge2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hrun := gD7_c2.2; unfold runD7Chunk2 at hrun; rw [precompMasks_eq, force_eq, force_eq] at hrun
  exact runChunk_sound 20000000 20000161 16 65536 4800 131072 9 4482 P4482 P4482_complete P4482_ge2
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    FB7 fb7_cov _ (fun m hm => checkBox_sound 20000000 20000161 m _ 0 393216 _ 16100000 262144 (fun i hi h => by simpa using hP0 i hi h) hQ0 (by norm_num) (by norm_num) hm) hrun

private theorem covD7_c3 : ∀ k, 720896 ≤ k → k < 2031616 → k < 19999999 → HalfCellCov 20000000 20000161 k := by
  have hrun := gD7_c3.2; unfold runD7Chunk3 at hrun; rw [precompMasks_eq] at hrun
  exact runChunk_sound 20000000 20000161 16 65536 4800 720896 20 4482 P4482 P4482_complete P4482_ge2
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    FB7 fb7_cov _ (fun _ hm => by simp at hm) hrun

private theorem covD7_c4 : ∀ k, 2031616 ≤ k → k < 3342336 → k < 19999999 → HalfCellCov 20000000 20000161 k := by
  have hrun := gD7_c4.2; unfold runD7Chunk4 at hrun; rw [precompMasks_eq] at hrun
  exact runChunk_sound 20000000 20000161 16 65536 4800 2031616 20 4482 P4482 P4482_complete P4482_ge2
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    FB7 fb7_cov _ (fun _ hm => by simp at hm) hrun

private theorem covD7_c5 : ∀ k, 3342336 ≤ k → k < 4653056 → k < 19999999 → HalfCellCov 20000000 20000161 k := by
  have hrun := gD7_c5.2; unfold runD7Chunk5 at hrun; rw [precompMasks_eq] at hrun
  exact runChunk_sound 20000000 20000161 16 65536 4800 3342336 20 4482 P4482 P4482_complete P4482_ge2
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    FB7 fb7_cov _ (fun _ hm => by simp at hm) hrun

private theorem covD7_c6 : ∀ k, 4653056 ≤ k → k < 5963776 → k < 19999999 → HalfCellCov 20000000 20000161 k := by
  have hrun := gD7_c6.2; unfold runD7Chunk6 at hrun; rw [precompMasks_eq] at hrun
  exact runChunk_sound 20000000 20000161 16 65536 4800 4653056 20 4482 P4482 P4482_complete P4482_ge2
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    FB7 fb7_cov _ (fun _ hm => by simp at hm) hrun

private theorem covD7_c7 : ∀ k, 5963776 ≤ k → k < 7274496 → k < 19999999 → HalfCellCov 20000000 20000161 k := by
  have hP1 : ∀ i < 131072, (sieveMulti 65536 2 5350000 (precompMasksList 65536 P4482)).testBit i = true → (5350000 + i).Prime :=
    sieveMulti_sound 65536 2 5350000 4482 P4482 P4482_complete P4482_ge2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hQ0 : ∀ i < 262144, (sieveMulti 65536 4 16100000 (precompMasksList 65536 P4482)).testBit i = true → (16100000 + i).Prime :=
    sieveMulti_sound 65536 4 16100000 4482 P4482 P4482_complete P4482_ge2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hrun := gD7_c7.2; unfold runD7Chunk7 at hrun; rw [precompMasks_eq, force_eq, force_eq] at hrun
  exact runChunk_sound 20000000 20000161 16 65536 4800 5963776 20 4482 P4482 P4482_complete P4482_ge2
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    FB7 fb7_cov _ (fun m hm => checkBox_sound 20000000 20000161 m _ 5350000 131072 _ 16100000 262144 hP1 hQ0 (by norm_num) (by norm_num) hm) hrun

private theorem covD7_c8 : ∀ k, 7274496 ≤ k → k < 8585216 → k < 19999999 → HalfCellCov 20000000 20000161 k := by
  have hrun := gD7_c8.2; unfold runD7Chunk8 at hrun; rw [precompMasks_eq] at hrun
  exact runChunk_sound 20000000 20000161 16 65536 4800 7274496 20 4482 P4482 P4482_complete P4482_ge2
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    FB7 fb7_cov _ (fun _ hm => by simp at hm) hrun

private theorem covD7_c9 : ∀ k, 8585216 ≤ k → k < 9895936 → k < 19999999 → HalfCellCov 20000000 20000161 k := by
  have hrun := gD7_c9.2; unfold runD7Chunk9 at hrun; rw [precompMasks_eq] at hrun
  exact runChunk_sound 20000000 20000161 16 65536 4800 8585216 20 4482 P4482 P4482_complete P4482_ge2
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    FB7 fb7_cov _ (fun _ hm => by simp at hm) hrun

private theorem covD7_c10 : ∀ k, 9895936 ≤ k → k < 11206656 → k < 19999999 → HalfCellCov 20000000 20000161 k := by
  have hrun := gD7_c10.2; unfold runD7Chunk10 at hrun; rw [precompMasks_eq] at hrun
  exact runChunk_sound 20000000 20000161 16 65536 4800 9895936 20 4482 P4482 P4482_complete P4482_ge2
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    FB7 fb7_cov _ (fun _ hm => by simp at hm) hrun

private theorem covD7_c11 : ∀ k, 11206656 ≤ k → k < 12517376 → k < 19999999 → HalfCellCov 20000000 20000161 k := by
  have hrun := gD7_c11.2; unfold runD7Chunk11 at hrun; rw [precompMasks_eq] at hrun
  exact runChunk_sound 20000000 20000161 16 65536 4800 11206656 20 4482 P4482 P4482_complete P4482_ge2
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    FB7 fb7_cov _ (fun _ hm => by simp at hm) hrun

private theorem covD7_c12 : ∀ k, 12517376 ≤ k → k < 13828096 → k < 19999999 → HalfCellCov 20000000 20000161 k := by
  have hP2 : ∀ i < 262144, (sieveMulti 65536 4 10700000 (precompMasksList 65536 P4482)).testBit i = true → (10700000 + i).Prime :=
    sieveMulti_sound 65536 4 10700000 4482 P4482 P4482_complete P4482_ge2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hQ0 : ∀ i < 262144, (sieveMulti 65536 4 16100000 (precompMasksList 65536 P4482)).testBit i = true → (16100000 + i).Prime :=
    sieveMulti_sound 65536 4 16100000 4482 P4482 P4482_complete P4482_ge2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hrun := gD7_c12.2; unfold runD7Chunk12 at hrun; rw [precompMasks_eq, force_eq, force_eq] at hrun
  exact runChunk_sound 20000000 20000161 16 65536 4800 12517376 20 4482 P4482 P4482_complete P4482_ge2
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    FB7 fb7_cov _ (fun m hm => checkBox_sound 20000000 20000161 m _ 10700000 262144 _ 16100000 262144 hP2 hQ0 (by norm_num) (by norm_num) hm) hrun

private theorem covD7_c13 : ∀ k, 13828096 ≤ k → k < 15138816 → k < 19999999 → HalfCellCov 20000000 20000161 k := by
  have hrun := gD7_c13.2; unfold runD7Chunk13 at hrun; rw [precompMasks_eq] at hrun
  exact runChunk_sound 20000000 20000161 16 65536 4800 13828096 20 4482 P4482 P4482_complete P4482_ge2
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    FB7 fb7_cov _ (fun _ hm => by simp at hm) hrun

private theorem covD7_c14 : ∀ k, 15138816 ≤ k → k < 16449536 → k < 19999999 → HalfCellCov 20000000 20000161 k := by
  have hrun := gD7_c14.2; unfold runD7Chunk14 at hrun; rw [precompMasks_eq] at hrun
  exact runChunk_sound 20000000 20000161 16 65536 4800 15138816 20 4482 P4482 P4482_complete P4482_ge2
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    FB7 fb7_cov _ (fun _ hm => by simp at hm) hrun

private theorem covD7_c15 : ∀ k, 16449536 ≤ k → k < 17760256 → k < 19999999 → HalfCellCov 20000000 20000161 k := by
  have hrun := gD7_c15.2; unfold runD7Chunk15 at hrun; rw [precompMasks_eq] at hrun
  exact runChunk_sound 20000000 20000161 16 65536 4800 16449536 20 4482 P4482 P4482_complete P4482_ge2
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    FB7 fb7_cov _ (fun _ hm => by simp at hm) hrun

private theorem covD7_c16 : ∀ k, 17760256 ≤ k → k < 19398656 → k < 19999999 → HalfCellCov 20000000 20000161 k := by
  have hrun := gD7_c16.2; unfold runD7Chunk16 at hrun; rw [precompMasks_eq] at hrun
  exact runChunk_sound 20000000 20000161 16 65536 4800 17760256 25 4482 P4482 P4482_complete P4482_ge2
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    FB7 fb7_cov _ (fun _ hm => by simp at hm) hrun

private theorem covD7_c17 : ∀ k, 19398656 ≤ k → k < 19988480 → k < 19999999 → HalfCellCov 20000000 20000161 k := by
  have hrun := gD7_c17.2; unfold runD7Chunk17 at hrun; rw [precompMasks_eq] at hrun
  exact runChunk_sound 20000000 20000161 16 65536 4800 19398656 9 4482 P4482 P4482_complete P4482_ge2
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    FB7 fb7_cov _ (fun _ hm => by simp at hm) hrun

private theorem covD7_c18 : ∀ k, 19988480 ≤ k → k < 20054016 → k < 19999999 → HalfCellCov 20000000 20000161 k := by
  have hP3 : ∀ i < 393216, (sieveMulti 65536 6 15950000 (precompMasksList 65536 P4482)).testBit i = true → (15950000 + i).Prime :=
    sieveMulti_sound 65536 6 15950000 4482 P4482 P4482_complete P4482_ge2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hQ0 : ∀ i < 262144, (sieveMulti 65536 4 16100000 (precompMasksList 65536 P4482)).testBit i = true → (16100000 + i).Prime :=
    sieveMulti_sound 65536 4 16100000 4482 P4482 P4482_complete P4482_ge2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP4 : ∀ i < 393216, (sieveMulti 65536 6 14400000 (precompMasksList 65536 P4482)).testBit i = true → (14400000 + i).Prime :=
    sieveMulti_sound 65536 6 14400000 4482 P4482 P4482_complete P4482_ge2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hQ4 : ∀ i < 262144, (sieveMulti 65536 4 14500000 (precompMasksList 65536 P4482)).testBit i = true → (14500000 + i).Prime :=
    sieveMulti_sound 65536 4 14500000 4482 P4482 P4482_complete P4482_ge2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP5 : ∀ i < 262144, (sieveMulti 65536 4 19738018 (precompMasksList 65536 P4482)).testBit i = true → (19738018 + i).Prime :=
    sieveMulti_sound 65536 4 19738018 4482 P4482 P4482_complete P4482_ge2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hrun := gD7_c18.2; unfold runD7Chunk18 at hrun; rw [precompMasks_eq, force_eq, force_eq, force_eq, force_eq, force_eq] at hrun
  exact runChunk_sound 20000000 20000161 16 65536 4800 19988480 1 4482 P4482 P4482_complete P4482_ge2
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    FB7 fb7_cov _ (fun m hm => by
      simp only [Bool.or_eq_true] at hm
      rcases hm with (hm | hm) | hm
      · exact checkBox_sound 20000000 20000161 m _ 15950000 393216 _ 16100000 262144 hP3 hQ0 (by norm_num) (by norm_num) hm
      · exact checkBox_sound 20000000 20000161 m _ 14400000 393216 _ 14500000 262144 hP4 hQ4 (by norm_num) (by norm_num) hm
      · exact checkBox_sound 20000000 20000161 m _ 19738018 262144 _ 19738018 262144 hP5 hP5 (by norm_num) (by norm_num) hm)
    hrun

theorem covers10000000 : Covers ((1 : ℝ) / ((10000000 : ℕ) : ℝ)) 20000161 := by
  apply covers_of_halfCells 10000000 20000161 (by norm_num)
  intro k hk1 hk2
  by_cases h0 : k < 65536
  · have hP0 : ∀ i < 393216, (sieveFrom0 65536 4482 S4482 393216 (precompMasksList 65536 P4482)).testBit i = true → i.Prime :=
      sieveFrom0_sound 65536 4482 S4482 393216 P4482 S4482_sound P4482_complete P4482_ge2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hQ0 : ∀ i < 262144, (sieveMulti 65536 4 16100000 (precompMasksList 65536 P4482)).testBit i = true → (16100000 + i).Prime :=
      sieveMulti_sound 65536 4 16100000 4482 P4482 P4482_complete P4482_ge2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hrun := gD7_b0.2; unfold runD7Block0 at hrun; rw [precompMasks_eq, force_eq, force_eq] at hrun
    exact runBlock0_sound 20000000 20000161 16 65536 4482 S4482 65536 16 P4482 S4482_sound P4482_complete P4482_ge2
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      FB7 fb7_cov _ (fun m hm => checkBox_sound 20000000 20000161 m _ 0 393216 _ 16100000 262144 (fun i hi h => by simpa using hP0 i hi h) hQ0 (by norm_num) (by norm_num) hm) hrun k hk1 h0
  · by_cases hc1 : k < 131072
    · exact covD7_c1 k (by omega) hc1 (by omega)
    · by_cases hc2 : k < 720896
      · exact covD7_c2 k (by omega) hc2 (by omega)
      · by_cases hc3 : k < 2031616
        · exact covD7_c3 k (by omega) hc3 (by omega)
        · by_cases hc4 : k < 3342336
          · exact covD7_c4 k (by omega) hc4 (by omega)
          · by_cases hc5 : k < 4653056
            · exact covD7_c5 k (by omega) hc5 (by omega)
            · by_cases hc6 : k < 5963776
              · exact covD7_c6 k (by omega) hc6 (by omega)
              · by_cases hc7 : k < 7274496
                · exact covD7_c7 k (by omega) hc7 (by omega)
                · by_cases hc8 : k < 8585216
                  · exact covD7_c8 k (by omega) hc8 (by omega)
                  · by_cases hc9 : k < 9895936
                    · exact covD7_c9 k (by omega) hc9 (by omega)
                    · by_cases hc10 : k < 11206656
                      · exact covD7_c10 k (by omega) hc10 (by omega)
                      · by_cases hc11 : k < 12517376
                        · exact covD7_c11 k (by omega) hc11 (by omega)
                        · by_cases hc12 : k < 13828096
                          · exact covD7_c12 k (by omega) hc12 (by omega)
                          · by_cases hc13 : k < 15138816
                            · exact covD7_c13 k (by omega) hc13 (by omega)
                            · by_cases hc14 : k < 16449536
                              · exact covD7_c14 k (by omega) hc14 (by omega)
                              · by_cases hc15 : k < 17760256
                                · exact covD7_c15 k (by omega) hc15 (by omega)
                                · by_cases hc16 : k < 19398656
                                  · exact covD7_c16 k (by omega) hc16 (by omega)
                                  · by_cases hc17 : k < 19988480
                                    · exact covD7_c17 k (by omega) hc17 (by omega)
                                    · exact covD7_c18 k (by omega) (by omega) (by omega)

theorem main : OMA.R_mo_211315_R1.H3 := by
  unfold OMA.R_mo_211315_R1.H3 Optimal
  exact ⟨⟨covers1000000, fun N hN => lower1000000 N hN⟩,
         ⟨covers10000000, fun N hN => lower10000000 N hN⟩⟩

end OMA.P_mo_211315_R1_H3

theorem OMA.solution : OMA.R_mo_211315_R1.H3 := OMA.P_mo_211315_R1_H3.main
