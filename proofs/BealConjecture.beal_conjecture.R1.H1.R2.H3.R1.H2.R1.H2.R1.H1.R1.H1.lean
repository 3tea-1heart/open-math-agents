import OMAReductions.R_BealConjecture_beal_conjecture_R1_H1_R2_H3_R1_H2_R1_H2_R1_H1_R1
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace BealBatch8_19

private def P2 (K2 b : ℤ) : ℤ := 7 * b ^ 3 - 42 * K2 * b ^ 2 + 63 * K2 ^ 2 * b - 27 * K2 ^ 3

private lemma P2_inc1 {K2 x y : ℤ} (hK : 0 ≤ K2) (hxy : x ≤ y) (hy : y ≤ K2) :
    P2 K2 x ≤ P2 K2 y := by
  have hR : 0 ≤ y ^ 2 + x * y + x ^ 2 - 6 * K2 * (x + y) + 9 * K2 ^ 2 := by
    have hid : y ^ 2 + x * y + x ^ 2 - 6 * K2 * (x + y) + 9 * K2 ^ 2 =
        (K2 - x) ^ 2 + (K2 - x) * (K2 - y) + (K2 - y) ^ 2 + 3 * K2 * (K2 - x) + 3 * K2 * (K2 - y) := by ring
    rw [hid]
    nlinarith
  have hdiff : P2 K2 y - P2 K2 x = 7 * (y - x) * (y ^ 2 + x * y + x ^ 2 - 6 * K2 * (x + y) + 9 * K2 ^ 2) := by
    unfold P2; ring
  nlinarith

private lemma P2_dec2 {K2 x y : ℤ} (hxy : x ≤ y) (hx : K2 ≤ x) (hy : y ≤ 3 * K2) :
    P2 K2 y ≤ P2 K2 x := by
  have hR : 0 ≤ 2 * (6 * K2 * (x + y) - 9 * K2 ^ 2 - y ^ 2 - x * y - x ^ 2) := by
    have hid : 2 * (6 * K2 * (x + y) - 9 * K2 ^ 2 - y ^ 2 - x * y - x ^ 2) =
        2 * (x - K2) * (3 * K2 - x) + 2 * (y - K2) * (3 * K2 - y) +
        (x - K2) * (3 * K2 - y) + (y - K2) * (3 * K2 - x) := by ring
    rw [hid]
    nlinarith
  have hdiff : P2 K2 x - P2 K2 y = 7 * (y - x) * (6 * K2 * (x + y) - 9 * K2 ^ 2 - y ^ 2 - x * y - x ^ 2) := by
    unfold P2; ring
  nlinarith

private lemma P2_inc3 {K2 x y : ℤ} (hK : 0 ≤ K2) (hxy : x ≤ y) (hx : 3 * K2 ≤ x) :
    P2 K2 x ≤ P2 K2 y := by
  have hR : 0 ≤ y ^ 2 + x * y + x ^ 2 - 6 * K2 * (x + y) + 9 * K2 ^ 2 := by
    have hid : y ^ 2 + x * y + x ^ 2 - 6 * K2 * (x + y) + 9 * K2 ^ 2 =
        (x - 3 * K2) ^ 2 + (x - 3 * K2) * (y - 3 * K2) + (y - 3 * K2) ^ 2 +
        3 * K2 * (x - 3 * K2) + 3 * K2 * (y - 3 * K2) := by ring
    rw [hid]
    nlinarith
  have hdiff : P2 K2 y - P2 K2 x = 7 * (y - x) * (y ^ 2 + x * y + x ^ 2 - 6 * K2 * (x + y) + 9 * K2 ^ 2) := by
    unfold P2; ring
  nlinarith

private lemma P2_ne_of_brackets {K2 b b1 b2 b3 : ℤ} (hK : 0 ≤ K2)
    (h1_hi : b1 + 1 ≤ K2) (h1_lt : P2 K2 b1 < 7) (h1_gt : 7 < P2 K2 (b1 + 1))
    (h2_lo : K2 ≤ b2) (h2_hi : b2 + 1 ≤ 3 * K2) (h2_gt : 7 < P2 K2 b2) (h2_lt : P2 K2 (b2 + 1) < 7)
    (h3_lo : 3 * K2 ≤ b3) (h3_lt : P2 K2 b3 < 7) (h3_gt : 7 < P2 K2 (b3 + 1))
    (heq : P2 K2 b = 7) : False := by
  by_cases hc1 : b ≤ K2
  · by_cases hle : b ≤ b1
    · have := P2_inc1 hK hle (by omega); omega
    · have := P2_inc1 hK (show b1 + 1 ≤ b by omega) hc1; omega
  · by_cases hc2 : b ≤ 3 * K2
    · by_cases hle : b ≤ b2
      · have := P2_dec2 (K2 := K2) hle (by omega) (by omega); omega
      · have := P2_dec2 (K2 := K2) (show b2 + 1 ≤ b by omega) (by omega) hc2; omega
    · by_cases hle : b ≤ b3
      · have := P2_inc3 hK hle (by omega); omega
      · have := P2_inc3 hK (show b3 + 1 ≤ b by omega) (by omega); omega

private def getB : ℕ → ℤ × ℤ × ℤ
  | 2 => (10566355572806884722, 16430240524462778540, 53348655867102820833)
  | 4 => (173119169704867999291347, 269193060752798163599786, 874064377726612616537730)
  | 6 => (50538551147712572613680216, 78585331091049211410809728, 255164967204020911859671078)
  | 8 => (2836384476444557300389436100, 4410459107373845112418899827, 14320670764672821109354171847)
  | 10 => (64491916337932646010572991621, 100282229763566763549963521360, 325614354657609990439463487018)
  | 12 => (828023622004122789702536669824, 1287542064595750279754706597100, 4180622822670678619908850950291)
  | 14 => (7166346145404240900470239284543, 11143368216149311016341023489857, 36182289314550307716801239135103)
  | 16 => (46471323262067626809580521078226, 72260962015213078321871254766408, 234629869808399501055658751557349)
  | 18 => (241724323444423655721481452217577, 375871202463224555652349197877582, 1220446128022848696776539118705096)
  | 20 => (1056635557280688472237227894725638, 1643024052446277854002602333967116, 5334865586710282083360169771307244)
  | 22 => (4012571770354765605210584546411160, 6239381104897362479019061597357543, 20259143187421889801974081820866432)
  | 24 => (13566339022915547786486360798401099, 21095089186336772583501112886891591, 68495324326636398508586613969574253)
  | 26 => (41603718915271912293438445916182957, 64692041052379245501094293525556323, 210053737819928473329759803549268462)
  | 28 => (117413415246303082913304400437956106, 182572944853390311691731328857826403, 592810628129592241632071501989531026)
  | 30 => (308462836594925369956544291162597330, 479646796210017159489805473797141336, 1557403364282354198362250235040261333)
  | 32 => (761386160325715997648167257345661900, 1183923601657251075225538638092829114, 3844175786940817425295912985515614840)
  | 34 => (1779139986003037090958156343095559474, 2766488189357234281566961334570910902, 8982730724768205543387980123673654807)
  | 36 => (3960411315313437175340752113132794641, 6158273781157471119808089258026305441, 19995789361526353047986816920864294221)
  | 38 => (8442588747031937101990189386165368347, 13127872028066640497967954096889220498, 42625932715345440983453313805028850770)
  | 40 => (17311916970486799929134741827184868740, 26919306075279816359978636639717231327, 87406437772661261653773021533097899932)
  | 42 => (34276411456737976695481239920552397361, 53298384733427453962517608780260564898, 173058768140525370749921105944785475116)
  | _ => (0, 0, 0)

private def okX (k : ℕ) : Bool :=
  if 0 < k && k % 2 == 0 then
    let K2 : ℤ := (28588707 * (k : ℤ) ^ 7) ^ 2
    let (b1, b2, b3) := getB k
    b1 + 1 ≤ K2 && P2 K2 b1 < 7 && 7 < P2 K2 (b1 + 1) &&
    K2 ≤ b2 && b2 + 1 ≤ 3 * K2 && 7 < P2 K2 b2 && P2 K2 (b2 + 1) < 7 &&
    3 * K2 ≤ b3 && P2 K2 b3 < 7 && 7 < P2 K2 (b3 + 1)
  else true

private theorem okAll : ∀ k : Fin 43, okX k.val = true := by
  decide +kernel

end BealBatch8_19

open BealBatch8_19

theorem OMA.solution : OMA.R_BealConjecture_beal_conjecture_R1_H1_R2_H3_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro a b t ha u x y ha0 _ _ _ _ _ _ _ _ _ _ haxy hx0 hx2 _ _ _ _ _ hy504 _ _ _ heq
  obtain ⟨k0, hk0⟩ := hx2
  have hx_abs : 2 ≤ x.natAbs := by
    have hk0_ne : k0 ≠ 0 := by intro h; subst h; exact hx0 (by omega)
    have h1 : x.natAbs = 2 * k0.natAbs := by
      simpa [Int.natAbs_mul] using congrArg Int.natAbs hk0
    have : 1 ≤ k0.natAbs := Int.natAbs_pos.mpr hk0_ne
    omega
  have habs : a = 7 * x.natAbs * y.natAbs := by
    simpa [Int.natAbs_mul] using congrArg Int.natAbs haxy
  have hy_le : y.natAbs ≤ 21 := by
    by_contra hgt
    have : 7 * 2 * 22 ≤ 7 * x.natAbs * y.natAbs :=
      Nat.mul_le_mul (Nat.mul_le_mul_left 7 hx_abs) (by omega)
    omega
  have hy1 : y = 1 := by omega
  subst hy1
  have hx_pos : 0 < x := by omega
  have hx_le : x ≤ 42 := by omega
  set k := x.natAbs
  have hk_eq : (k : ℤ) = x := Int.natAbs_of_nonneg (by omega)
  have hP : P2 ((28588707 * (k : ℤ) ^ 7) ^ 2) (b : ℤ) = 7 := by
    rw [hk_eq]
    have h1 : 7 * (b : ℤ) ^ 3 - 42 * (b : ℤ) ^ 2 * (28588707 * x ^ 7) ^ 2 +
        63 * (b : ℤ) * (28588707 * x ^ 7) ^ 4 - 27 * (28588707 * x ^ 7) ^ 6 = 7 := by
      simpa using heq.symm
    calc P2 ((28588707 * x ^ 7) ^ 2) (b : ℤ)
        = 7 * (b : ℤ) ^ 3 - 42 * (b : ℤ) ^ 2 * (28588707 * x ^ 7) ^ 2 +
          63 * (b : ℤ) * (28588707 * x ^ 7) ^ 4 - 27 * (28588707 * x ^ 7) ^ 6 := by
            unfold P2; ring
      _ = 7 := h1
  have hchk := okAll ⟨k, by omega⟩
  have hcond : (0 < k && k % 2 == 0) = true := by
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
    exact ⟨by omega, by omega⟩
  simp only [okX, hcond, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩
  exact P2_ne_of_brackets (sq_nonneg _) h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 hP
