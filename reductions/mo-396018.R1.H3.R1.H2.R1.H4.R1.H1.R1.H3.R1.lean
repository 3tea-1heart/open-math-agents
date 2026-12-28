import OMAReductions.R_mo_396018_R1_H3_R1_H2_R1_H4_R1_H1_R1

-- Credit: @bigdegenenergy

/-!
Sub-reduction `mo-396018.R1.H3.R1.H2.R1.H4.R1.H1.R1.H3.R1` of leaf `H3`.
Splits on `(g 5 7 8, g 4 5 6, g 9 10 11)` into four cases:
* `H1`: `g 5 7 8 = true`
* `H2`: `g 5 7 8 = false ∧ g 4 5 6 = true`
* `H3`: `g 5 7 8 = false ∧ g 4 5 6 = false ∧ g 9 10 11 = true`
* `H4`: `g 5 7 8 = false ∧ g 4 5 6 = false ∧ g 9 10 11 = false`
-/

namespace OMA.R_mo_396018_R1_H3_R1_H2_R1_H4_R1_H1_R1_H3_R1

/-- `g 5 7 8 = true`. -/
def H1 : Prop :=
  ∀ (g : Fin 16 → Fin 16 → Fin 16 → Bool) (s4 s5 : Fin 16 → Fin 16 → Bool),
  (∀ a b c d, a < b → b < c → c < d →
    (g a b c = g a b d ∧ g a b d = g a c d) ∨
    (g a b c = g a b d ∧ g a c d = g b c d) ∨
    (g a b d = g a c d ∧ g a c d = g b c d)) →
  (∀ a b c d e, a < b → b < c → c < d → d < e →
    g a b c = true → g b c d = true → g c d e = true → False) →
  (∀ a b c d e f, a < b → b < c → c < d → d < e → e < f →
    g a b c = false → g b c d = false → g c d e = false → g d e f = false → False) →
  (∀ a b c d, a < b → b < c → c < d → ∀ t, g a b c = t → g b c d = t → s4 a d = t) →
  (∀ a b c d e, a < b → b < c → c < d → d < e →
    g a b c = false → g b c d = false → g c d e = false → s5 a e = true) →
  (∀ a b c, a < b → b < c → g a b c = true → s5 a c = false) →
  g 6 7 8 = false → g 7 8 9 = false →
  (∀ b : Fin 16, 9 < b → g 8 9 b = true) →
  (∀ a : Fin 16, a < 6 → g a 6 7 = true) →
  g 6 7 10 = false → g 5 8 9 = false → g 7 8 10 = true →
  g 5 7 8 = true → False

/-- `g 5 7 8 = false ∧ g 4 5 6 = true`. -/
def H2 : Prop :=
  ∀ (g : Fin 16 → Fin 16 → Fin 16 → Bool) (s4 s5 : Fin 16 → Fin 16 → Bool),
  (∀ a b c d, a < b → b < c → c < d →
    (g a b c = g a b d ∧ g a b d = g a c d) ∨
    (g a b c = g a b d ∧ g a c d = g b c d) ∨
    (g a b d = g a c d ∧ g a c d = g b c d)) →
  (∀ a b c d e, a < b → b < c → c < d → d < e →
    g a b c = true → g b c d = true → g c d e = true → False) →
  (∀ a b c d e f, a < b → b < c → c < d → d < e → e < f →
    g a b c = false → g b c d = false → g c d e = false → g d e f = false → False) →
  (∀ a b c d, a < b → b < c → c < d → ∀ t, g a b c = t → g b c d = t → s4 a d = t) →
  (∀ a b c d e, a < b → b < c → c < d → d < e →
    g a b c = false → g b c d = false → g c d e = false → s5 a e = true) →
  (∀ a b c, a < b → b < c → g a b c = true → s5 a c = false) →
  g 6 7 8 = false → g 7 8 9 = false →
  (∀ b : Fin 16, 9 < b → g 8 9 b = true) →
  (∀ a : Fin 16, a < 6 → g a 6 7 = true) →
  g 6 7 10 = false → g 5 8 9 = false → g 7 8 10 = true →
  g 5 7 8 = false → g 4 5 6 = true → False

/-- `g 5 7 8 = false ∧ g 4 5 6 = false ∧ g 9 10 11 = true`. -/
def H3 : Prop :=
  ∀ (g : Fin 16 → Fin 16 → Fin 16 → Bool) (s4 s5 : Fin 16 → Fin 16 → Bool),
  (∀ a b c d, a < b → b < c → c < d →
    (g a b c = g a b d ∧ g a b d = g a c d) ∨
    (g a b c = g a b d ∧ g a c d = g b c d) ∨
    (g a b d = g a c d ∧ g a c d = g b c d)) →
  (∀ a b c d e, a < b → b < c → c < d → d < e →
    g a b c = true → g b c d = true → g c d e = true → False) →
  (∀ a b c d e f, a < b → b < c → c < d → d < e → e < f →
    g a b c = false → g b c d = false → g c d e = false → g d e f = false → False) →
  (∀ a b c d, a < b → b < c → c < d → ∀ t, g a b c = t → g b c d = t → s4 a d = t) →
  (∀ a b c d e, a < b → b < c → c < d → d < e →
    g a b c = false → g b c d = false → g c d e = false → s5 a e = true) →
  (∀ a b c, a < b → b < c → g a b c = true → s5 a c = false) →
  g 6 7 8 = false → g 7 8 9 = false →
  (∀ b : Fin 16, 9 < b → g 8 9 b = true) →
  (∀ a : Fin 16, a < 6 → g a 6 7 = true) →
  g 6 7 10 = false → g 5 8 9 = false → g 7 8 10 = true →
  g 5 7 8 = false → g 4 5 6 = false → g 9 10 11 = true → False

/-- `g 5 7 8 = false ∧ g 4 5 6 = false ∧ g 9 10 11 = false`. -/
def H4 : Prop :=
  ∀ (g : Fin 16 → Fin 16 → Fin 16 → Bool) (s4 s5 : Fin 16 → Fin 16 → Bool),
  (∀ a b c d, a < b → b < c → c < d →
    (g a b c = g a b d ∧ g a b d = g a c d) ∨
    (g a b c = g a b d ∧ g a c d = g b c d) ∨
    (g a b d = g a c d ∧ g a c d = g b c d)) →
  (∀ a b c d e, a < b → b < c → c < d → d < e →
    g a b c = true → g b c d = true → g c d e = true → False) →
  (∀ a b c d e f, a < b → b < c → c < d → d < e → e < f →
    g a b c = false → g b c d = false → g c d e = false → g d e f = false → False) →
  (∀ a b c d, a < b → b < c → c < d → ∀ t, g a b c = t → g b c d = t → s4 a d = t) →
  (∀ a b c d e, a < b → b < c → c < d → d < e →
    g a b c = false → g b c d = false → g c d e = false → s5 a e = true) →
  (∀ a b c, a < b → b < c → g a b c = true → s5 a c = false) →
  g 6 7 8 = false → g 7 8 9 = false →
  (∀ b : Fin 16, 9 < b → g 8 9 b = true) →
  (∀ a : Fin 16, a < 6 → g a 6 7 = true) →
  g 6 7 10 = false → g 5 8 9 = false → g 7 8 10 = true →
  g 5 7 8 = false → g 4 5 6 = false → g 9 10 11 = false → False

theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_396018_R1_H3_R1_H2_R1_H4_R1_H1_R1.H3 := by
  intro c1 c2 c3 c4 g s4 s5 hp hno5 hno6 hs4 hs5 hno53 h678 h789 hR hL h6710 h589 h7810
  cases h578 : g 5 7 8
  · cases h456 : g 4 5 6
    · cases h91011 : g 9 10 11
      · exact c4 g s4 s5 hp hno5 hno6 hs4 hs5 hno53 h678 h789 hR hL h6710 h589 h7810 h578 h456 h91011
      · exact c3 g s4 s5 hp hno5 hno6 hs4 hs5 hno53 h678 h789 hR hL h6710 h589 h7810 h578 h456 h91011
    · exact c2 g s4 s5 hp hno5 hno6 hs4 hs5 hno53 h678 h789 hR hL h6710 h589 h7810 h578 h456
  · exact c1 g s4 s5 hp hno5 hno6 hs4 hs5 hno53 h678 h789 hR hL h6710 h589 h7810 h578

end OMA.R_mo_396018_R1_H3_R1_H2_R1_H4_R1_H1_R1_H3_R1
