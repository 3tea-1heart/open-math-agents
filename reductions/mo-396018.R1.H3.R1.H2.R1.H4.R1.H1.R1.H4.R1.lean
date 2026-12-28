import OMAReductions.R_mo_396018_R1_H3_R1_H2_R1_H4_R1_H1_R1

-- Credit: @bigdegenenergy

/-!
Sub-reduction `mo-396018.R1.H3.R1.H2.R1.H4.R1.H1.R1.H4.R1` of the reversal-symmetric leaf `H4`.
Uses left-right reversal `i ↦ 15 - i` on `Fin 16` to split `(g 4 5 6, g 9 10 11)` into three
canonical cases:
* `H1`: `g 4 5 6 = true ∧ g 9 10 11 = true`
* `H2`: `g 4 5 6 = true ∧ g 9 10 11 = false` (covers `(false, true)` by reversal)
* `H3`: `g 4 5 6 = false ∧ g 9 10 11 = false`
-/

namespace OMA.R_mo_396018_R1_H3_R1_H2_R1_H4_R1_H1_R1_H4_R1

private def rev (i : Fin 16) : Fin 16 := ⟨15 - i.val, by omega⟩

private theorem rev_lt {i j : Fin 16} (hij : i < j) : rev j < rev i := by
  rw [Fin.lt_def]; dsimp [rev]; have : i.val < j.val := hij; omega

/-- `(g 4 5 6, g 9 10 11) = (true, true)`. -/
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
  g 6 7 10 = false → g 5 8 9 = false → g 7 8 10 = false → g 5 7 8 = false →
  g 4 5 6 = true → g 9 10 11 = true → False

/-- `(g 4 5 6, g 9 10 11) = (true, false)` (covers `(false, true)` by reversal). -/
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
  g 6 7 10 = false → g 5 8 9 = false → g 7 8 10 = false → g 5 7 8 = false →
  g 4 5 6 = true → g 9 10 11 = false → False

/-- `(g 4 5 6, g 9 10 11) = (false, false)`. -/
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
  g 6 7 10 = false → g 5 8 9 = false → g 7 8 10 = false → g 5 7 8 = false →
  g 4 5 6 = false → g 9 10 11 = false → False

theorem main : H1 → H2 → H3 → OMA.R_mo_396018_R1_H3_R1_H2_R1_H4_R1_H1_R1.H4 := by
  intro c1 c2 c3 g s4 s5 hp hno5 hno6 hs4 hs5 hno53 h678 h789 hR hL h6710 h589 h7810 h578
  cases h456 : g 4 5 6 <;> cases h91011 : g 9 10 11
  · exact c3 g s4 s5 hp hno5 hno6 hs4 hs5 hno53 h678 h789 hR hL h6710 h589 h7810 h578 h456 h91011
  · let gr : Fin 16 → Fin 16 → Fin 16 → Bool := fun a b c => g (rev c) (rev b) (rev a)
    let s4r : Fin 16 → Fin 16 → Bool := fun a d => s4 (rev d) (rev a)
    let s5r : Fin 16 → Fin 16 → Bool := fun a e => s5 (rev e) (rev a)
    have hpr : ∀ a b c d, a < b → b < c → c < d →
        (gr a b c = gr a b d ∧ gr a b d = gr a c d) ∨
        (gr a b c = gr a b d ∧ gr a c d = gr b c d) ∨
        (gr a b d = gr a c d ∧ gr a c d = gr b c d) := by
      intro a b c d hab hbc hcd
      rcases hp (rev d) (rev c) (rev b) (rev a) (rev_lt hcd) (rev_lt hbc) (rev_lt hab)
        with ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩
      · exact Or.inr (Or.inr ⟨e2.symm, e1.symm⟩)
      · exact Or.inr (Or.inl ⟨e2.symm, e1.symm⟩)
      · exact Or.inl ⟨e2.symm, e1.symm⟩
    have hno5r : ∀ a b c d e, a < b → b < c → c < d → d < e →
        gr a b c = true → gr b c d = true → gr c d e = true → False :=
      fun a b c d e hab hbc hcd hde h1 h2 h3 =>
        hno5 (rev e) (rev d) (rev c) (rev b) (rev a)
          (rev_lt hde) (rev_lt hcd) (rev_lt hbc) (rev_lt hab) h3 h2 h1
    have hno6r : ∀ a b c d e f, a < b → b < c → c < d → d < e → e < f →
        gr a b c = false → gr b c d = false → gr c d e = false → gr d e f = false → False :=
      fun a b c d e f hab hbc hcd hde hef h1 h2 h3 h4 =>
        hno6 (rev f) (rev e) (rev d) (rev c) (rev b) (rev a)
          (rev_lt hef) (rev_lt hde) (rev_lt hcd) (rev_lt hbc) (rev_lt hab) h4 h3 h2 h1
    have hs4r : ∀ a b c d, a < b → b < c → c < d → ∀ t,
        gr a b c = t → gr b c d = t → s4r a d = t :=
      fun a b c d hab hbc hcd t h1 h2 =>
        hs4 (rev d) (rev c) (rev b) (rev a) (rev_lt hcd) (rev_lt hbc) (rev_lt hab) t h2 h1
    have hs5r : ∀ a b c d e, a < b → b < c → c < d → d < e →
        gr a b c = false → gr b c d = false → gr c d e = false → s5r a e = true :=
      fun a b c d e hab hbc hcd hde h1 h2 h3 =>
        hs5 (rev e) (rev d) (rev c) (rev b) (rev a)
          (rev_lt hde) (rev_lt hcd) (rev_lt hbc) (rev_lt hab) h3 h2 h1
    have hno53r : ∀ a b c, a < b → b < c → gr a b c = true → s5r a c = false :=
      fun a b c hab hbc h1 => hno53 (rev c) (rev b) (rev a) (rev_lt hbc) (rev_lt hab) h1
    have hRr : ∀ b : Fin 16, 9 < b → gr 8 9 b = true := by
      intro b hb
      have hlt : rev b < 6 := by
        rw [Fin.lt_def]; dsimp [rev]; have : (9 : Nat) < b.val := hb; omega
      simpa [gr, rev] using hL (rev b) hlt
    have hLr : ∀ a : Fin 16, a < 6 → gr a 6 7 = true := by
      intro a ha
      have hgt : 9 < rev a := by
        rw [Fin.lt_def]; dsimp [rev]; have : a.val < (6 : Nat) := ha; omega
      simpa [gr, rev] using hR (rev a) hgt
    exact c2 gr s4r s5r hpr hno5r hno6r hs4r hs5r hno53r
      (by simpa [gr, rev] using h789) (by simpa [gr, rev] using h678)
      hRr hLr
      (by simpa [gr, rev] using h589) (by simpa [gr, rev] using h6710)
      (by simpa [gr, rev] using h578) (by simpa [gr, rev] using h7810)
      (by simpa [gr, rev] using h91011) (by simpa [gr, rev] using h456)
  · exact c2 g s4 s5 hp hno5 hno6 hs4 hs5 hno53 h678 h789 hR hL h6710 h589 h7810 h578 h456 h91011
  · exact c1 g s4 s5 hp hno5 hno6 hs4 hs5 hno53 h678 h789 hR hL h6710 h589 h7810 h578 h456 h91011

end OMA.R_mo_396018_R1_H3_R1_H2_R1_H4_R1_H1_R1_H4_R1
