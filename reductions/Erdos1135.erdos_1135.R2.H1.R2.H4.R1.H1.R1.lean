import OMAReductions.R_Erdos1135_erdos_1135_R2_H1_R2_H4_R1

-- Reduction Erdos1135.erdos_1135.R2.H1.R2.H4.R1.H1.R1 of step Erdos1135.erdos_1135.R2.H1.R2.H4.R1.H1
-- Credit: @everysinglething

namespace OMA.R_Erdos1135_erdos_1135_R2_H1_R2_H4_R1_H1_R1

open Finset Function

private def T (n : ℕ) : ℕ := if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

private def odds (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => n % 2 + odds (T n) k

private theorem odds_card (k n : ℕ) :
    odds n k = ((range k).filter fun i => T^[i] n % 2 = 1).card := by
  induction k generalizing n with
  | zero => simp [odds]
  | succ k ih =>
    rw [odds, ih]
    simp only [card_filter]
    rw [sum_range_succ']
    have he : (if n % 2 = 1 then 1 else 0) = n % 2 := by split <;> omega
    have ht : (∑ i ∈ range k, if T^[i + 1] n % 2 = 1 then 1 else 0) =
        (∑ i ∈ range k, if T^[i] (T n) % 2 = 1 then 1 else 0) := by
      apply sum_congr rfl
      intro i _
      by_cases hi : T^[i] (T n) % 2 = 1
      · have hj : T^[i + 1] n % 2 = 1 := by rw [Function.iterate_succ_apply]; exact hi
        simp only [if_pos hi, if_pos hj]
      · have hj : ¬ T^[i + 1] n % 2 = 1 := by rw [Function.iterate_succ_apply]; exact hi
        simp only [if_neg hi, if_neg hj]
    rw [ht]
    change _ = _ + (if n % 2 = 1 then 1 else 0)
    rw [he, Nat.add_comm]

private theorem odds_mono (k n : ℕ) {s : ℕ} (hs : odds n k ≤ s) :
    (2046 + 2 * odds n k) * (3 ^ odds n k) ^ 6 ≤ (2046 + 2 * s) * (3 ^ s) ^ 6 := by
  apply Nat.mul_le_mul
  · omega
  · exact Nat.pow_le_pow_left (Nat.pow_le_pow_right (by decide : 0 < 3) hs) 6

private theorem transfer {s k n : ℕ} (hn : 2048 < n)
    (h : (2046 + 2 * s) * (3 ^ s) ^ 6 < 2046 * (2 ^ k) ^ 6) :
    (n - 2 + 2 * s) * (3 ^ s) ^ 6 < (n - 2) * (2 ^ k) ^ 6 := by
  have h₀ : n - 2 = 2046 + (n - 2048) := by omega
  have h₁ : (3 ^ s : ℕ) ^ 6 ≤ (2 ^ k) ^ 6 := by
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 2046)
    exact (Nat.mul_le_mul_right _ (Nat.le_add_right 2046 (2 * s))).trans h.le
  calc
    (n - 2 + 2 * s) * (3 ^ s) ^ 6 = (2046 + 2 * s) * (3 ^ s) ^ 6 + (n - 2048) * (3 ^ s) ^ 6 := by
      rw [h₀]; ring
    _ < 2046 * (2 ^ k) ^ 6 + (n - 2048) * (2 ^ k) ^ 6 :=
      Nat.add_lt_add_of_lt_of_le h (Nat.mul_le_mul_left _ h₁)
    _ = (n - 2) * (2 ^ k) ^ 6 := by rw [h₀]; ring

private theorem witnessed_of_bound {n k s : ℕ} (hn : 2048 < n) (hs : odds n k ≤ s)
    (hb : (2046 + 2 * s) * (3 ^ s) ^ 6 < 2046 * (2 ^ k) ^ 6) :
    ∃ k : ℕ, let s := ((range k).filter fun i => T^[i] n % 2 = 1).card
      (n - 2 + 2 * s) * (3 ^ s) ^ 6 < (n - 2) * (2 ^ k) ^ 6 := by
  refine ⟨k, ?_⟩
  dsimp only
  rw [← odds_card]
  exact transfer hn (lt_of_le_of_lt (odds_mono k n hs) hb)

private def requires (r : ℕ) : Prop :=
  r % 4 = 3 ∧ r % 16 ≠ 3 ∧ r % 32 ≠ 11 ∧ r % 32 ≠ 23 ∧
    r ∉ ([7, 15, 39, 59, 79, 95, 123, 135, 143, 175, 187, 199, 219] : List ℕ)

private def row : ℕ → ℕ
  | 27 => 0xf0300f000007c20004000031ad0340003400001f0031e0000008000f04200031ad0340003400000100320003c0083df000000031ad03400036000000003200042000001083c00031ad03400034000400f0300f040007800000010031ad0340083400001e0031f0000000000f00000031ad0340003410002000301003c1003de000000831ad03400034000020003000000000420003c00031ad0340003400
  | 31 => 0x6814083150601408014f001400314d635406b550681400315063d5003d40001400314d635406b5406814003140601407c1407bd400314d635406b5406814f0314f6014004140841407b14d635406b5406815003140601400014f841408314d635406b540681500314063d4003d50001408314d635406b540681400314064140781507bd400314d635406b5406c14f0314f6414080140001507b14d635406b540
  | 47 => 0x5000c5418f5400f500005000c5358d501ad501a05000c50180501f0501ef5000c5358d501ad501a053c0c53d805001050210501ec5358d501ad501a05400c501805000053e105020c5358d501ad501a05400c5018f5000f540005020c5358d501ad501a05000c50190501e0541ef5000c5358d501ad501b053c0c53d905020050000541ec5358d501ad501a05020c541805020053c005000c5358d501ad541a0
  | 63 => 0x7aa0002810629ac6a80d6a80d028006280c8280f02a0f7a800629ac6a80d6a80d829e0629ec828100280002a0f629ac6a80d6a80d0281062a0c02810029e002800629ac6a80d6aa0d0280062a0c7aa007a80002800629ac6a80d6a80d028006280c0280f8280f7a800629ac6a80d6a80d029e0629ec02800828108280f629ac6a80d6a80d02a006280c02800029f082810629ac6a80d6a80d02a006280c7a800
  | 71 => 0x629ac6a80d6a80d829e0629ec828100280002a0f629ac6a80d6a80d0281062a0c02810029e002800629ac6a80d6aa0d0280062a0c7aa007a80002800629ac6a80d6a80d028006280c0280f8280f7a800629ac6a80d6a80d029e0629ec02800828108280f629ac6a80d6a80d02a006280c02800029f082810629ac6a80d6a80d02a006280c7a8007aa0002810629ac6a80d6a80d028006280c8280f02a0f7a800
  | 91 => 0x7b14d635406b5406815003140601400014f841408314d635406b540681500314063d4003d50001408314d635406b540681400314064140781507bd400314d635406b5406c14f0314f6414080140001507b14d635406b5406814083150601408014f001400314d635406b550681400315063d5003d40001400314d635406b5406814003140601407c1407bd400314d635406b5406814f0314f601400414084140
  | 103 => 0x42000001083c00031ad03400034000400f0300f040007800000010031ad0340083400001e0031f0000000000f00000031ad0340003410002000301003c1003de000000831ad03400034000020003000000000420003c00031ad03400034000000f0300f000007c20004000031ad0340003400001f0031e0000008000f04200031ad0340003400000100320003c0083df000000031ad03400036000000003200
  | 111 => 0x6b5406815003140601400014f841408314d635406b540681500314063d4003d50001408314d635406b540681400314064140781507bd400314d635406b5406c14f0314f6414080140001507b14d635406b5406814083150601408014f001400314d635406b550681400315063d5003d40001400314d635406b5406814003140601407c1407bd400314d635406b5406814f0314f6014004140841407b14d63540
  | 127 => 0x8000000000780000018d681a0001a08001000180801e0801ef000000418d681a0001a000010001800000000210001e00018d681a0001a000000781807800003e10002000018d681a0001a00000f8018f0000004000782100018d681a0001a00000080190001e0041ef800000018d681a0001b000000001900021000000841e00018d681a0001a000200781807820003c00000008018d681a0041a00000f0018f
  | 155 => 0x541ef5000c5358d501ad501b053c0c53d905020050000541ec5358d501ad501a05020c541805020053c005000c5358d501ad541a05000c5418f5400f500005000c5358d501ad501a05000c50180501f0501ef5000c5358d501ad501a053c0c53d805001050210501ec5358d501ad501a05400c501805000053e105020c5358d501ad501a05400c5018f5000f540005020c5358d501ad501a05000c50190501e0
  | 159 => 0x84000635a068000680000020064000780107be0000000635a0680006c0000000064000840000021078000635a06800068000801e0601e08000f0000000200635a0680106800003c0063e0000000001e000000635a068000682000400060200782007bc0000010635a068000680000400060000000008400078000635a06800068000001e0601e00000f8400080000635a0680006800003e0063c0000010001e0
  | 167 => 0x6b5406c14f0314f6414080140001507b14d635406b5406814083150601408014f001400314d635406b550681400315063d5003d40001400314d635406b5406814003140601407c1407bd400314d635406b5406814f0314f6014004140841407b14d635406b5406815003140601400014f841408314d635406b540681500314063d4003d50001408314d635406b540681400314064140781507bd400314d63540
  | 191 => 0x8000c00000000108000f0000c6b40d0000d0000003c0c03c00001f0800100000c6b40d0000d000007c00c780000020003c108000c6b40d0000d000000400c8000f0020f7c0000000c6b40d0000d800000000c80010800000420f0000c6b40d0000d0001003c0c03c10001e0000000400c6b40d0020d000007800c7c0000000003c000000c6b40d0000d040008000c0400f0400f780000020c6b40d0000d
  | 207 => 0x501ad541a05000c5418f5400f500005000c5358d501ad501a05000c50180501f0501ef5000c5358d501ad501a053c0c53d805001050210501ec5358d501ad501a05400c501805000053e105020c5358d501ad501a05400c5018f5000f540005020c5358d501ad501a05000c50190501e0541ef5000c5358d501ad501b053c0c53d905020050000541ec5358d501ad501a05020c541805020053c005000c5358d
  | 223 => 0x6280c7a8007aa0002810629ac6a80d6a80d028006280c8280f02a0f7a800629ac6a80d6a80d829e0629ec828100280002a0f629ac6a80d6a80d0281062a0c02810029e002800629ac6a80d6aa0d0280062a0c7aa007a80002800629ac6a80d6a80d028006280c0280f8280f7a800629ac6a80d6a80d029e0629ec02800828108280f629ac6a80d6a80d02a006280c02800029f082810629ac6a80d6a80d02a00
  | 231 => 0x5358d501ad501a05000c50180501f0501ef5000c5358d501ad501a053c0c53d805001050210501ec5358d501ad501a05400c501805000053e105020c5358d501ad501a05400c5018f5000f540005020c5358d501ad501a05000c50190501e0541ef5000c5358d501ad501b053c0c53d905020050000541ec5358d501ad501a05020c541805020053c005000c5358d501ad541a05000c5418f5400f500005000c
  | 239 => 0x1e000000635a068000682000400060200782007bc0000010635a068000680000400060000000008400078000635a06800068000001e0601e00000f8400080000635a0680006800003e0063c0000010001e084000635a068000680000020064000780107be0000000635a0680006c0000000064000840000021078000635a06800068000801e0601e08000f0000000200635a0680106800003c0063e0000000
  | 251 => 0x4140841407b14d635406b5406815003140601400014f841408314d635406b540681500314063d4003d50001408314d635406b540681400314064140781507bd400314d635406b5406c14f0314f6414080140001507b14d635406b5406814083150601408014f001400314d635406b550681400315063d5003d40001400314d635406b5406814003140601407c1407bd400314d635406b5406814f0314f60140
  | 255 => 0x10000000000000010000000000d000000000000000000000020003c10000000000d00000000000000f0000f0000004000000100000d0000000000001e000010000000400f000000000d000000001000200000100001000000040008000d000000000000200000000000003c00000000000d00000040000000f0020f0000000000000000000d0000000000001f000000000000000f002000400d
  | _ => 0

private def digit (r j : ℕ) : ℕ := (row r >>> (5 * j)) % 32

private def remains (r : ℕ) : Prop := requires (r % 256) ∧ digit (r % 256) (r / 256) = 0

def H1 : Prop := ∀ n : ℕ, 2048 < n → n % 128 = 27 → remains (n % 65536) →
  12 ≤ odds n 18 →
  13 ≤ odds n 20 →
  14 ≤ odds n 21 →
  15 ≤ odds n 23 →
  16 ≤ odds n 24 →
  17 ≤ odds n 26 →
  18 ≤ odds n 27 →
  19 ≤ odds n 29 →
  20 ≤ odds n 31 →
  21 ≤ odds n 32 →
  22 ≤ odds n 34 →
  23 ≤ odds n 35 →
  24 ≤ odds n 37 →
  25 ≤ odds n 39 →
  26 ≤ odds n 40 →
  27 ≤ odds n 42 →
  28 ≤ odds n 43 →
  29 ≤ odds n 45 →
  30 ≤ odds n 46 →
  31 ≤ odds n 48 →
  32 ≤ odds n 50 →
  33 ≤ odds n 51 →
  34 ≤ odds n 53 →
  35 ≤ odds n 54 →
  36 ≤ odds n 56 →
  37 ≤ odds n 58 →
  38 ≤ odds n 59 →
  39 ≤ odds n 61 →
  40 ≤ odds n 62 →
  41 ≤ odds n 64 →
  42 ≤ odds n 65 →
  43 ≤ odds n 67 →
  44 ≤ odds n 69 →
  45 ≤ odds n 70 →
  46 ≤ odds n 72 →
  47 ≤ odds n 73 →
  48 ≤ odds n 75 →
  49 ≤ odds n 77 →
  50 ≤ odds n 78 →
  51 ≤ odds n 80 →
  52 ≤ odds n 81 →
  53 ≤ odds n 83 →
  54 ≤ odds n 85 →
  55 ≤ odds n 86 →
  56 ≤ odds n 88 →
  57 ≤ odds n 89 →
  58 ≤ odds n 91 →
  59 ≤ odds n 92 →
  60 ≤ odds n 94 →
  61 ≤ odds n 96 →
  62 ≤ odds n 97 →
  63 ≤ odds n 99 →
  64 ≤ odds n 100 →
  65 ≤ odds n 102 →
  66 ≤ odds n 104 →
  67 ≤ odds n 105 →
  68 ≤ odds n 107 →
  69 ≤ odds n 108 →
  70 ≤ odds n 110 →
  71 ≤ odds n 111 →
  72 ≤ odds n 113 →
  73 ≤ odds n 115 →
  74 ≤ odds n 116 →
  75 ≤ odds n 118 →
  76 ≤ odds n 119 →
  ∃ k : ℕ, let s := ((range k).filter fun i => T^[i] n % 2 = 1).card
    (n-2+2*s)*(3^s)^6 < (n-2)*(2^k)^6

def H2 : Prop := ∀ n : ℕ, 2048 < n → n % 128 = 91 → remains (n % 65536) →
  12 ≤ odds n 18 →
  13 ≤ odds n 20 →
  14 ≤ odds n 21 →
  15 ≤ odds n 23 →
  16 ≤ odds n 24 →
  17 ≤ odds n 26 →
  18 ≤ odds n 27 →
  19 ≤ odds n 29 →
  20 ≤ odds n 31 →
  21 ≤ odds n 32 →
  22 ≤ odds n 34 →
  23 ≤ odds n 35 →
  24 ≤ odds n 37 →
  25 ≤ odds n 39 →
  26 ≤ odds n 40 →
  27 ≤ odds n 42 →
  28 ≤ odds n 43 →
  29 ≤ odds n 45 →
  30 ≤ odds n 46 →
  31 ≤ odds n 48 →
  32 ≤ odds n 50 →
  33 ≤ odds n 51 →
  34 ≤ odds n 53 →
  35 ≤ odds n 54 →
  36 ≤ odds n 56 →
  37 ≤ odds n 58 →
  38 ≤ odds n 59 →
  39 ≤ odds n 61 →
  40 ≤ odds n 62 →
  41 ≤ odds n 64 →
  42 ≤ odds n 65 →
  43 ≤ odds n 67 →
  44 ≤ odds n 69 →
  45 ≤ odds n 70 →
  46 ≤ odds n 72 →
  47 ≤ odds n 73 →
  48 ≤ odds n 75 →
  49 ≤ odds n 77 →
  50 ≤ odds n 78 →
  51 ≤ odds n 80 →
  52 ≤ odds n 81 →
  53 ≤ odds n 83 →
  54 ≤ odds n 85 →
  55 ≤ odds n 86 →
  56 ≤ odds n 88 →
  57 ≤ odds n 89 →
  58 ≤ odds n 91 →
  59 ≤ odds n 92 →
  60 ≤ odds n 94 →
  61 ≤ odds n 96 →
  62 ≤ odds n 97 →
  63 ≤ odds n 99 →
  64 ≤ odds n 100 →
  65 ≤ odds n 102 →
  66 ≤ odds n 104 →
  67 ≤ odds n 105 →
  68 ≤ odds n 107 →
  69 ≤ odds n 108 →
  70 ≤ odds n 110 →
  71 ≤ odds n 111 →
  72 ≤ odds n 113 →
  73 ≤ odds n 115 →
  74 ≤ odds n 116 →
  75 ≤ odds n 118 →
  76 ≤ odds n 119 →
  ∃ k : ℕ, let s := ((range k).filter fun i => T^[i] n % 2 = 1).card
    (n-2+2*s)*(3^s)^6 < (n-2)*(2^k)^6

def H3 : Prop := ∀ n : ℕ, 2048 < n → n % 128 = 123 → remains (n % 65536) →
  12 ≤ odds n 18 →
  13 ≤ odds n 20 →
  14 ≤ odds n 21 →
  15 ≤ odds n 23 →
  16 ≤ odds n 24 →
  17 ≤ odds n 26 →
  18 ≤ odds n 27 →
  19 ≤ odds n 29 →
  20 ≤ odds n 31 →
  21 ≤ odds n 32 →
  22 ≤ odds n 34 →
  23 ≤ odds n 35 →
  24 ≤ odds n 37 →
  25 ≤ odds n 39 →
  26 ≤ odds n 40 →
  27 ≤ odds n 42 →
  28 ≤ odds n 43 →
  29 ≤ odds n 45 →
  30 ≤ odds n 46 →
  31 ≤ odds n 48 →
  32 ≤ odds n 50 →
  33 ≤ odds n 51 →
  34 ≤ odds n 53 →
  35 ≤ odds n 54 →
  36 ≤ odds n 56 →
  37 ≤ odds n 58 →
  38 ≤ odds n 59 →
  39 ≤ odds n 61 →
  40 ≤ odds n 62 →
  41 ≤ odds n 64 →
  42 ≤ odds n 65 →
  43 ≤ odds n 67 →
  44 ≤ odds n 69 →
  45 ≤ odds n 70 →
  46 ≤ odds n 72 →
  47 ≤ odds n 73 →
  48 ≤ odds n 75 →
  49 ≤ odds n 77 →
  50 ≤ odds n 78 →
  51 ≤ odds n 80 →
  52 ≤ odds n 81 →
  53 ≤ odds n 83 →
  54 ≤ odds n 85 →
  55 ≤ odds n 86 →
  56 ≤ odds n 88 →
  57 ≤ odds n 89 →
  58 ≤ odds n 91 →
  59 ≤ odds n 92 →
  60 ≤ odds n 94 →
  61 ≤ odds n 96 →
  62 ≤ odds n 97 →
  63 ≤ odds n 99 →
  64 ≤ odds n 100 →
  65 ≤ odds n 102 →
  66 ≤ odds n 104 →
  67 ≤ odds n 105 →
  68 ≤ odds n 107 →
  69 ≤ odds n 108 →
  70 ≤ odds n 110 →
  71 ≤ odds n 111 →
  72 ≤ odds n 113 →
  73 ≤ odds n 115 →
  74 ≤ odds n 116 →
  75 ≤ odds n 118 →
  76 ≤ odds n 119 →
  ∃ k : ℕ, let s := ((range k).filter fun i => T^[i] n % 2 = 1).card
    (n-2+2*s)*(3^s)^6 < (n-2)*(2^k)^6

theorem main : H1 → H2 → H3 → OMA.R_Erdos1135_erdos_1135_R2_H1_R2_H4_R1.H1 := by
  intro h1 h2 h3 n hn hn8 hrem
  by_cases c18 : odds n 18 ≤ 11
  · exact witnessed_of_bound hn c18 (by decide +kernel)
  by_cases c20 : odds n 20 ≤ 12
  · exact witnessed_of_bound hn c20 (by decide +kernel)
  by_cases c21 : odds n 21 ≤ 13
  · exact witnessed_of_bound hn c21 (by decide +kernel)
  by_cases c23 : odds n 23 ≤ 14
  · exact witnessed_of_bound hn c23 (by decide +kernel)
  by_cases c24 : odds n 24 ≤ 15
  · exact witnessed_of_bound hn c24 (by decide +kernel)
  by_cases c26 : odds n 26 ≤ 16
  · exact witnessed_of_bound hn c26 (by decide +kernel)
  by_cases c27 : odds n 27 ≤ 17
  · exact witnessed_of_bound hn c27 (by decide +kernel)
  by_cases c29 : odds n 29 ≤ 18
  · exact witnessed_of_bound hn c29 (by decide +kernel)
  by_cases c31 : odds n 31 ≤ 19
  · exact witnessed_of_bound hn c31 (by decide +kernel)
  by_cases c32 : odds n 32 ≤ 20
  · exact witnessed_of_bound hn c32 (by decide +kernel)
  by_cases c34 : odds n 34 ≤ 21
  · exact witnessed_of_bound hn c34 (by decide +kernel)
  by_cases c35 : odds n 35 ≤ 22
  · exact witnessed_of_bound hn c35 (by decide +kernel)
  by_cases c37 : odds n 37 ≤ 23
  · exact witnessed_of_bound hn c37 (by decide +kernel)
  by_cases c39 : odds n 39 ≤ 24
  · exact witnessed_of_bound hn c39 (by decide +kernel)
  by_cases c40 : odds n 40 ≤ 25
  · exact witnessed_of_bound hn c40 (by decide +kernel)
  by_cases c42 : odds n 42 ≤ 26
  · exact witnessed_of_bound hn c42 (by decide +kernel)
  by_cases c43 : odds n 43 ≤ 27
  · exact witnessed_of_bound hn c43 (by decide +kernel)
  by_cases c45 : odds n 45 ≤ 28
  · exact witnessed_of_bound hn c45 (by decide +kernel)
  by_cases c46 : odds n 46 ≤ 29
  · exact witnessed_of_bound hn c46 (by decide +kernel)
  by_cases c48 : odds n 48 ≤ 30
  · exact witnessed_of_bound hn c48 (by decide +kernel)
  by_cases c50 : odds n 50 ≤ 31
  · exact witnessed_of_bound hn c50 (by decide +kernel)
  by_cases c51 : odds n 51 ≤ 32
  · exact witnessed_of_bound hn c51 (by decide +kernel)
  by_cases c53 : odds n 53 ≤ 33
  · exact witnessed_of_bound hn c53 (by decide +kernel)
  by_cases c54 : odds n 54 ≤ 34
  · exact witnessed_of_bound hn c54 (by decide +kernel)
  by_cases c56 : odds n 56 ≤ 35
  · exact witnessed_of_bound hn c56 (by decide +kernel)
  by_cases c58 : odds n 58 ≤ 36
  · exact witnessed_of_bound hn c58 (by decide +kernel)
  by_cases c59 : odds n 59 ≤ 37
  · exact witnessed_of_bound hn c59 (by decide +kernel)
  by_cases c61 : odds n 61 ≤ 38
  · exact witnessed_of_bound hn c61 (by decide +kernel)
  by_cases c62 : odds n 62 ≤ 39
  · exact witnessed_of_bound hn c62 (by decide +kernel)
  by_cases c64 : odds n 64 ≤ 40
  · exact witnessed_of_bound hn c64 (by decide +kernel)
  by_cases c65 : odds n 65 ≤ 41
  · exact witnessed_of_bound hn c65 (by decide +kernel)
  by_cases c67 : odds n 67 ≤ 42
  · exact witnessed_of_bound hn c67 (by decide +kernel)
  by_cases c69 : odds n 69 ≤ 43
  · exact witnessed_of_bound hn c69 (by decide +kernel)
  by_cases c70 : odds n 70 ≤ 44
  · exact witnessed_of_bound hn c70 (by decide +kernel)
  by_cases c72 : odds n 72 ≤ 45
  · exact witnessed_of_bound hn c72 (by decide +kernel)
  by_cases c73 : odds n 73 ≤ 46
  · exact witnessed_of_bound hn c73 (by decide +kernel)
  by_cases c75 : odds n 75 ≤ 47
  · exact witnessed_of_bound hn c75 (by decide +kernel)
  by_cases c77 : odds n 77 ≤ 48
  · exact witnessed_of_bound hn c77 (by decide +kernel)
  by_cases c78 : odds n 78 ≤ 49
  · exact witnessed_of_bound hn c78 (by decide +kernel)
  by_cases c80 : odds n 80 ≤ 50
  · exact witnessed_of_bound hn c80 (by decide +kernel)
  by_cases c81 : odds n 81 ≤ 51
  · exact witnessed_of_bound hn c81 (by decide +kernel)
  by_cases c83 : odds n 83 ≤ 52
  · exact witnessed_of_bound hn c83 (by decide +kernel)
  by_cases c85 : odds n 85 ≤ 53
  · exact witnessed_of_bound hn c85 (by decide +kernel)
  by_cases c86 : odds n 86 ≤ 54
  · exact witnessed_of_bound hn c86 (by decide +kernel)
  by_cases c88 : odds n 88 ≤ 55
  · exact witnessed_of_bound hn c88 (by decide +kernel)
  by_cases c89 : odds n 89 ≤ 56
  · exact witnessed_of_bound hn c89 (by decide +kernel)
  by_cases c91 : odds n 91 ≤ 57
  · exact witnessed_of_bound hn c91 (by decide +kernel)
  by_cases c92 : odds n 92 ≤ 58
  · exact witnessed_of_bound hn c92 (by decide +kernel)
  by_cases c94 : odds n 94 ≤ 59
  · exact witnessed_of_bound hn c94 (by decide +kernel)
  by_cases c96 : odds n 96 ≤ 60
  · exact witnessed_of_bound hn c96 (by decide +kernel)
  by_cases c97 : odds n 97 ≤ 61
  · exact witnessed_of_bound hn c97 (by decide +kernel)
  by_cases c99 : odds n 99 ≤ 62
  · exact witnessed_of_bound hn c99 (by decide +kernel)
  by_cases c100 : odds n 100 ≤ 63
  · exact witnessed_of_bound hn c100 (by decide +kernel)
  by_cases c102 : odds n 102 ≤ 64
  · exact witnessed_of_bound hn c102 (by decide +kernel)
  by_cases c104 : odds n 104 ≤ 65
  · exact witnessed_of_bound hn c104 (by decide +kernel)
  by_cases c105 : odds n 105 ≤ 66
  · exact witnessed_of_bound hn c105 (by decide +kernel)
  by_cases c107 : odds n 107 ≤ 67
  · exact witnessed_of_bound hn c107 (by decide +kernel)
  by_cases c108 : odds n 108 ≤ 68
  · exact witnessed_of_bound hn c108 (by decide +kernel)
  by_cases c110 : odds n 110 ≤ 69
  · exact witnessed_of_bound hn c110 (by decide +kernel)
  by_cases c111 : odds n 111 ≤ 70
  · exact witnessed_of_bound hn c111 (by decide +kernel)
  by_cases c113 : odds n 113 ≤ 71
  · exact witnessed_of_bound hn c113 (by decide +kernel)
  by_cases c115 : odds n 115 ≤ 72
  · exact witnessed_of_bound hn c115 (by decide +kernel)
  by_cases c116 : odds n 116 ≤ 73
  · exact witnessed_of_bound hn c116 (by decide +kernel)
  by_cases c118 : odds n 118 ≤ 74
  · exact witnessed_of_bound hn c118 (by decide +kernel)
  by_cases c119 : odds n 119 ≤ 75
  · exact witnessed_of_bound hn c119 (by decide +kernel)
  have h18 : 12 ≤ odds n 18 := by omega
  have h20 : 13 ≤ odds n 20 := by omega
  have h21 : 14 ≤ odds n 21 := by omega
  have h23 : 15 ≤ odds n 23 := by omega
  have h24 : 16 ≤ odds n 24 := by omega
  have h26 : 17 ≤ odds n 26 := by omega
  have h27 : 18 ≤ odds n 27 := by omega
  have h29 : 19 ≤ odds n 29 := by omega
  have h31 : 20 ≤ odds n 31 := by omega
  have h32 : 21 ≤ odds n 32 := by omega
  have h34 : 22 ≤ odds n 34 := by omega
  have h35 : 23 ≤ odds n 35 := by omega
  have h37 : 24 ≤ odds n 37 := by omega
  have h39 : 25 ≤ odds n 39 := by omega
  have h40 : 26 ≤ odds n 40 := by omega
  have h42 : 27 ≤ odds n 42 := by omega
  have h43 : 28 ≤ odds n 43 := by omega
  have h45 : 29 ≤ odds n 45 := by omega
  have h46 : 30 ≤ odds n 46 := by omega
  have h48 : 31 ≤ odds n 48 := by omega
  have h50 : 32 ≤ odds n 50 := by omega
  have h51 : 33 ≤ odds n 51 := by omega
  have h53 : 34 ≤ odds n 53 := by omega
  have h54 : 35 ≤ odds n 54 := by omega
  have h56 : 36 ≤ odds n 56 := by omega
  have h58 : 37 ≤ odds n 58 := by omega
  have h59 : 38 ≤ odds n 59 := by omega
  have h61 : 39 ≤ odds n 61 := by omega
  have h62 : 40 ≤ odds n 62 := by omega
  have h64 : 41 ≤ odds n 64 := by omega
  have h65 : 42 ≤ odds n 65 := by omega
  have h67 : 43 ≤ odds n 67 := by omega
  have h69 : 44 ≤ odds n 69 := by omega
  have h70 : 45 ≤ odds n 70 := by omega
  have h72 : 46 ≤ odds n 72 := by omega
  have h73 : 47 ≤ odds n 73 := by omega
  have h75 : 48 ≤ odds n 75 := by omega
  have h77 : 49 ≤ odds n 77 := by omega
  have h78 : 50 ≤ odds n 78 := by omega
  have h80 : 51 ≤ odds n 80 := by omega
  have h81 : 52 ≤ odds n 81 := by omega
  have h83 : 53 ≤ odds n 83 := by omega
  have h85 : 54 ≤ odds n 85 := by omega
  have h86 : 55 ≤ odds n 86 := by omega
  have h88 : 56 ≤ odds n 88 := by omega
  have h89 : 57 ≤ odds n 89 := by omega
  have h91 : 58 ≤ odds n 91 := by omega
  have h92 : 59 ≤ odds n 92 := by omega
  have h94 : 60 ≤ odds n 94 := by omega
  have h96 : 61 ≤ odds n 96 := by omega
  have h97 : 62 ≤ odds n 97 := by omega
  have h99 : 63 ≤ odds n 99 := by omega
  have h100 : 64 ≤ odds n 100 := by omega
  have h102 : 65 ≤ odds n 102 := by omega
  have h104 : 66 ≤ odds n 104 := by omega
  have h105 : 67 ≤ odds n 105 := by omega
  have h107 : 68 ≤ odds n 107 := by omega
  have h108 : 69 ≤ odds n 108 := by omega
  have h110 : 70 ≤ odds n 110 := by omega
  have h111 : 71 ≤ odds n 111 := by omega
  have h113 : 72 ≤ odds n 113 := by omega
  have h115 : 73 ≤ odds n 115 := by omega
  have h116 : 74 ≤ odds n 116 := by omega
  have h118 : 75 ≤ odds n 118 := by omega
  have h119 : 76 ≤ odds n 119 := by omega
  have hrem' : remains (n % 65536) := ⟨hrem.1, hrem.2⟩
  have h16 : n % 16 ≠ 3 := by
    have := hrem'.1.2.1
    omega
  have h32a : n % 32 ≠ 11 := by
    have := hrem'.1.2.2.1
    omega
  have h32b : n % 32 ≠ 23 := by
    have := hrem'.1.2.2.2.1
    omega
  have hL : n % 256 ∉ ([7, 15, 39, 59, 79, 95, 123, 135, 143, 175, 187, 199, 219] : List ℕ) := by
    have h := hrem'.1.2.2.2.2
    have hmod : (n % 65536) % 256 = n % 256 := by omega
    simpa [hmod] using h
  have hneq59 : n % 128 ≠ 59 := by
    intro h128
    have h256 : n % 256 = 59 ∨ n % 256 = 187 := by omega
    rcases h256 with h | h
    · exact hL (by simp [h])
    · exact hL (by simp [h])
  have hposs : n % 128 = 27 ∨ n % 128 = 59 ∨ n % 128 = 91 ∨ n % 128 = 123 := by omega
  rcases hposs with h | h | h | h
  · exact h1 n hn h hrem' h18 h20 h21 h23 h24 h26 h27 h29 h31 h32 h34 h35 h37 h39 h40 h42 h43 h45 h46 h48 h50 h51 h53 h54 h56 h58 h59 h61 h62 h64 h65 h67 h69 h70 h72 h73 h75 h77 h78 h80 h81 h83 h85 h86 h88 h89 h91 h92 h94 h96 h97 h99 h100 h102 h104 h105 h107 h108 h110 h111 h113 h115 h116 h118 h119
  · exact absurd h hneq59
  · exact h2 n hn h hrem' h18 h20 h21 h23 h24 h26 h27 h29 h31 h32 h34 h35 h37 h39 h40 h42 h43 h45 h46 h48 h50 h51 h53 h54 h56 h58 h59 h61 h62 h64 h65 h67 h69 h70 h72 h73 h75 h77 h78 h80 h81 h83 h85 h86 h88 h89 h91 h92 h94 h96 h97 h99 h100 h102 h104 h105 h107 h108 h110 h111 h113 h115 h116 h118 h119
  · exact h3 n hn h hrem' h18 h20 h21 h23 h24 h26 h27 h29 h31 h32 h34 h35 h37 h39 h40 h42 h43 h45 h46 h48 h50 h51 h53 h54 h56 h58 h59 h61 h62 h64 h65 h67 h69 h70 h72 h73 h75 h77 h78 h80 h81 h83 h85 h86 h88 h89 h91 h92 h94 h96 h97 h99 h100 h102 h104 h105 h107 h108 h110 h111 h113 h115 h116 h118 h119

end OMA.R_Erdos1135_erdos_1135_R2_H1_R2_H4_R1_H1_R1
