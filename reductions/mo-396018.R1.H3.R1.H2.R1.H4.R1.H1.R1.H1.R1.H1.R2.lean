import OMAReductions.R_mo_396018_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1

-- Credit: @bigdegenenergy

/-!
Sub-reduction `mo-396018.R1.H3.R1.H2.R1.H4.R1.H1.R1.H1.R1.H1.R2` of leaf `H1`
(`g 5 6 7 = false`). Splits on `(g 8 10 11, g 2 3 4)` into four balanced cases:
* `H1`: `g 8 10 11 = false ∧ g 2 3 4 = false`
* `H2`: `g 8 10 11 = false ∧ g 2 3 4 = true`
* `H3`: `g 8 10 11 = true ∧ g 2 3 4 = false`
* `H4`: `g 8 10 11 = true ∧ g 2 3 4 = true`
-/

namespace OMA.R_mo_396018_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R2

/-- `g 8 10 11 = false ∧ g 2 3 4 = false`. -/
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
  g 5 6 7 = false → g 8 10 11 = false → g 2 3 4 = false → False

/-- `g 8 10 11 = false ∧ g 2 3 4 = true`. -/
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
  g 5 6 7 = false → g 8 10 11 = false → g 2 3 4 = true → False

/-- `g 8 10 11 = true ∧ g 2 3 4 = false`. -/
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
  g 5 6 7 = false → g 8 10 11 = true → g 2 3 4 = false → False

/-- `g 8 10 11 = true ∧ g 2 3 4 = true`. -/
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
  g 5 6 7 = false → g 8 10 11 = true → g 2 3 4 = true → False

theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_396018_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1.H1 := by
  intro c1 c2 c3 c4 g s4 s5 hp hno5 hno6 hs4 hs5 hno53 h678 h789 hR h567
  cases h81011 : g 8 10 11 <;> cases h234 : g 2 3 4
  · exact c1 g s4 s5 hp hno5 hno6 hs4 hs5 hno53 h678 h789 hR h567 h81011 h234
  · exact c2 g s4 s5 hp hno5 hno6 hs4 hs5 hno53 h678 h789 hR h567 h81011 h234
  · exact c3 g s4 s5 hp hno5 hno6 hs4 hs5 hno53 h678 h789 hR h567 h81011 h234
  · exact c4 g s4 s5 hp hno5 hno6 hs4 hs5 hno53 h678 h789 hR h567 h81011 h234

end OMA.R_mo_396018_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R2
