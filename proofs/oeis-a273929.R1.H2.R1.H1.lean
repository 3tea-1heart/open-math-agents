import OMAReductions.R_oeis_a273929_R1_H2_R1
import Mathlib

-- Credit: @jmillertasirio
/-
A273929: all areas < 400 congruent to 6 modulo 8, without squarefreeness.
PARI/GP 2.19.1 (ellrank and ellheegner) suggested rational points; Lean
checks the cleared cubic at every row. The coordinates are a/b² and c/b³.
The parent reduction turns these points into positive rational triangles.
-/
namespace AreaSix

private def triple : ℕ → ℤ × ℤ × ℤ
  | 6 => (-3, 1, 9)
  | 14 => (18, 1, 48)
  | 22 => (2178, 1, 101640)
  | 30 => (-20, 1, 100)
  | 38 => (-1922, 9, 105400)
  | 46 => (242, 1, 3696)
  | 54 => (-27, 1, 243)
  | 62 => (124002, 23, 42110880)
  | 70 => (-20, 1, 300)
  | 78 => (-3, 1, 135)
  | 86 => (-578, 3, 12376)
  | 94 => (29282, 17, 1870176)
  | 102 => (-98, 1, 280)
  | 110 => (-90, 1, 600)
  | 118 => (-1394025602, 3531, 17559310380200)
  | 126 => (162, 1, 1296)
  | 134 => (-4141442, 177, 1398696488)
  | 142 => (10164813362, 8183, 362271381745680)
  | 150 => (-75, 1, 1125)
  | 158 => (2695842, 49, 4382264160)
  | 166 => (-203253122, 1881, 7856071604632)
  | 174 => (-150, 1, 1080)
  | 182 => (5054, 5, 156408)
  | 190 => (-171, 1, 1083)
  | 198 => (19602, 1, 2744280)
  | 206 => (10206162, 161, 27787181904)
  | 214 => (-227138, 51, 242184376)
  | 222 => (-10443, 13, 3682485)
  | 230 => (-7220, 7, 735300)
  | 238 => (6962, 1, 580560)
  | 246 => (-98, 3, 21896)
  | 254 => (347778, 31, 146090112)
  | 262 => (-33276482, 1233, 2289682528120)
  | 270 => (-180, 1, 2700)
  | 278 => (-3204961922, 118899, 222491022818899960)
  | 286 => (-198, 1, 2904)
  | 294 => (-147, 1, 3087)
  | 302 => (36848139591631152402, 49715543, 223632142589436918461192727120)
  | 310 => (490, 1, 8400)
  | 318 => (-5046, 5, 436392)
  | 326 => (-4531329602, 3729, 8703313028648)
  | 334 => (8804978801042, 113393, 22808698593319082256)
  | 342 => (-1922, 3, 105400)
  | 350 => (450, 1, 6000)
  | 358 => (-1073011243666562, 2772681, 83020045410541539175400)
  | 366 => (-363, 1, 891)
  | 374 => (-3362, 3, 9512)
  | 382 => (82353864482, 11543, 18579303481540320)
  | 390 => (-90, 1, 3600)
  | 398 => (3022509415122, 32431, 5204103430768054800)
  | _ => (0, 0, 0)

private def good (n : ℕ) : Bool :=
  let (a,b,c) := triple n
  decide (0 < b ∧ 0 < c ∧ c^2 = a^3 - (n : ℤ)^2 * a * b^4)

private theorem checked : (List.range 50).all (fun k => good (8*k + 6)) = true := by
  decide +kernel

private theorem point {n : ℕ} (hn : n < 400) (hr : n % 8 = 6) :
    ∃ x y : ℚ, y ≠ 0 ∧ y ^ 2 = x ^ 3 - (n : ℚ) ^ 2 * x := by
  have h := List.all_eq_true.mp checked (n/8) (List.mem_range.mpr (by omega))
  change good (8 * (n / 8) + 6) = true at h
  rw [show 8 * (n / 8) + 6 = n by omega] at h
  unfold good at h
  generalize triple n = t at h
  obtain ⟨a,b,c⟩ := t
  simp only [decide_eq_true_eq] at h
  obtain ⟨hb,hc,e⟩ := h
  have hb' : (0 : ℚ) < b := by exact_mod_cast hb
  have hc' : (0 : ℚ) < c := by exact_mod_cast hc
  have eq : (c : ℚ)^2 = (a : ℚ)^3 - (n : ℚ)^2 * a * (b : ℚ)^4 := by exact_mod_cast e
  refine ⟨a / (b : ℚ)^2, c / (b : ℚ)^3, by positivity, ?_⟩
  field_simp
  linear_combination eq

private theorem triangle {n : ℕ} (hn : n < 400) (hr : n % 8 = 6) :
    OMA.S_oeis_a273929.IsCongruentNumber n := by
  obtain ⟨x,y,hy,e⟩ := point hn hr
  exact OMA.R_oeis_a273929_R1.congruent_of_elliptic_point n (by omega) x y hy e

end AreaSix

theorem OMA.solution : OMA.R_oeis_a273929_R1_H2_R1.H1 := by
  intro n hn _ hr
  exact AreaSix.point (by omega) hr
