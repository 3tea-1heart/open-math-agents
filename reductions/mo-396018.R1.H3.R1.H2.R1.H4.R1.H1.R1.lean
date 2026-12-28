import OMAReductions.R_mo_396018_R1_H3_R1_H2_R1_H4_R1

-- Credit: @bigdegenenergy

/-!
Sub-reduction `mo-396018.R1.H3.R1.H2.R1.H4.R1.H1.R1` of the central-`0000` branch (`H4.R1.H1`).
Translates `¬ mono true 5`, `¬ mono false 6`, `¬ joined 4 4`, `¬ joined 5 3` into first-order
Boolean refutation axioms over `(g, s4, s5)` on `Fin 16`, then applies `¬ mono false 6` and
left-right reversal `i ↦ 15 - i` to normalize `∀ b > 9, g 8 9 b = true` and split into four
Boolean refutation subcases:
* `H1`: `∀ b > 9, g 8 9 b = true` and `∃ a < 6, g a 6 7 = false`.
* `H2`: `∀ b > 9, g 8 9 b = true`, `∀ a < 6, g a 6 7 = true`, and `g 6 7 10 = true`
  (covers `g 5 8 9 = true` by reversal).
* `H3`: `∀ b > 9, g 8 9 b = true`, `∀ a < 6, g a 6 7 = true`, `g 6 7 10 = false`,
  `g 5 8 9 = false`, and `g 7 8 10 = true` (covers `g 5 7 8 = true` by reversal).
* `H4`: `∀ b > 9, g 8 9 b = true`, `∀ a < 6, g a 6 7 = true`, `g 6 7 10 = false`,
  `g 5 8 9 = false`, `g 7 8 10 = false`, and `g 5 7 8 = false` (reversal-symmetric).
-/

namespace OMA.R_mo_396018_R1_H3_R1_H2_R1_H4_R1_H1_R1

private def rev (i : Fin 16) : Fin 16 := ⟨15 - i.val, by omega⟩

private theorem rev_lt {i j : Fin 16} (hij : i < j) : rev j < rev i := by
  rw [Fin.lt_def]; dsimp [rev]; have : i.val < j.val := hij; omega

private theorem rev_rev (i : Fin 16) : rev (rev i) = i := by
  apply Fin.ext; dsimp [rev]; omega

private theorem packet_middle {g : Fin 16 → Fin 16 → Fin 16 → Bool}
    (hp : ∀ a b c d, a < b → b < c → c < d →
      (g a b c = g a b d ∧ g a b d = g a c d) ∨
      (g a b c = g a b d ∧ g a c d = g b c d) ∨
      (g a b d = g a c d ∧ g a c d = g b c d))
    {a b c d : Fin 16} {t : Bool}
    (ab : a < b) (bc : b < c) (cd : c < d) (left : g a b c = t) (right : g b c d = t) :
    g a b d = t ∧ g a c d = t := by
  rcases hp a b c d ab bc cd with h | h | h <;> grind

private theorem chain_triple {g : Fin 16 → Fin 16 → Fin 16 → Bool}
    (hp : ∀ a b c d, a < b → b < c → c < d →
      (g a b c = g a b d ∧ g a b d = g a c d) ∨
      (g a b c = g a b d ∧ g a c d = g b c d) ∨
      (g a b d = g a c d ∧ g a c d = g b c d))
    {S : Finset (Fin 16)} {t : Bool}
    (ch : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a < b → b < c →
      (∀ x ∈ S, a < x → x < c → x = b) → g a b c = t)
    (a b c : Fin 16) (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S)
    (ab : a < b) (bc : b < c) : g a b c = t := by
  classical
  by_cases consecutive : ∀ x ∈ S, a < x → x < c → x = b
  · exact ch a ha b hb c hc ab bc consecutive
  · push Not at consecutive
    obtain ⟨x, hx, ax, xc, ne⟩ := consecutive
    rcases lt_or_gt_of_ne ne with xb | bx
    · exact (packet_middle hp ax xb bc
        (chain_triple hp ch a x b ha hx hb ax xb)
        (chain_triple hp ch x b c hx hb hc xb bc)).2
    · exact (packet_middle hp ab bx xc
        (chain_triple hp ch a b x ha hb hx ab bx)
        (chain_triple hp ch b x c hb hx hc bx xc)).1
termination_by c.val - a.val
decreasing_by all_goals omega

private theorem next_eq {S : Finset (Fin 16)} {x y z v : Fin 16}
    (hy : y ∈ S) (hv : v ∈ S) (hxy : x < y) (hyz : y < z)
    (hcon : ∀ w ∈ S, x < w → w < z → w = y)
    (hxv : x < v) (hmin : ∀ w ∈ S, x < w → v ≤ w) : y = v := by
  have hvy : v ≤ y := hmin y hy hxy
  exact (hcon v hv hxv (lt_of_le_of_lt hvy hyz)).symm

private theorem next2_eq {S : Finset (Fin 16)} {x y z v : Fin 16}
    (hz : z ∈ S) (hv : v ∈ S) (hxy : x < y) (hyz : y < z)
    (hcon : ∀ w ∈ S, x < w → w < z → w = y)
    (hyv : y < v) (hmin : ∀ w ∈ S, y < w → v ≤ w) : z = v := by
  have hvz : v ≤ z := hmin z hz hyz
  by_contra hne
  have hlt : v < z := lt_of_le_of_ne hvz (Ne.symm hne)
  have := hcon v hv (hxy.trans hyv) hlt
  omega

private theorem chain3_of_triple {g : Fin 16 → Fin 16 → Fin 16 → Bool}
    {a b c : Fin 16} {t : Bool} (hab : a < b) (hbc : b < c) (h1 : g a b c = t) :
    ∀ x ∈ ({a, b, c} : Finset (Fin 16)), ∀ y ∈ ({a, b, c} : Finset (Fin 16)),
      ∀ z ∈ ({a, b, c} : Finset (Fin 16)), x < y → y < z →
      (∀ w ∈ ({a, b, c} : Finset (Fin 16)), x < w → w < z → w = y) → g x y z = t := by
  intro x hx y hy z hz hxy hyz hcon
  have hx' := hx
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx'
  rcases hx' with rfl | rfl | rfl
  · have hyb : y = b := next_eq hy (by simp) hxy hyz hcon hab (by
      intro w hw h; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl <;> omega)
    subst hyb
    have hzc : z = c := next2_eq hz (by simp) hxy hyz hcon hbc (by
      intro w hw h; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl <;> omega)
    subst hzc; exact h1
  · have hyc : y = c := next_eq hy (by simp) hxy hyz hcon hbc (by
      intro w hw h; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl <;> omega)
    subst hyc
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl <;> omega
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl | rfl <;> omega

private theorem chain4_of_pair {g : Fin 16 → Fin 16 → Fin 16 → Bool}
    {a b c d : Fin 16} {t : Bool} (hab : a < b) (hbc : b < c) (hcd : c < d)
    (h1 : g a b c = t) (h2 : g b c d = t) :
    ∀ x ∈ ({a, b, c, d} : Finset (Fin 16)), ∀ y ∈ ({a, b, c, d} : Finset (Fin 16)),
      ∀ z ∈ ({a, b, c, d} : Finset (Fin 16)), x < y → y < z →
      (∀ w ∈ ({a, b, c, d} : Finset (Fin 16)), x < w → w < z → w = y) → g x y z = t := by
  intro x hx y hy z hz hxy hyz hcon
  have hx' := hx
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx'
  rcases hx' with rfl | rfl | rfl | rfl
  · have hyb : y = b := next_eq hy (by simp) hxy hyz hcon hab (by
      intro w hw h; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl | rfl <;> omega)
    subst hyb
    have hzc : z = c := next2_eq hz (by simp) hxy hyz hcon hbc (by
      intro w hw h; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl | rfl <;> omega)
    subst hzc; exact h1
  · have hyc : y = c := next_eq hy (by simp) hxy hyz hcon hbc (by
      intro w hw h; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl | rfl <;> omega)
    subst hyc
    have hzd : z = d := next2_eq hz (by simp) hxy hyz hcon hcd (by
      intro w hw h; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl | rfl <;> omega)
    subst hzd; exact h2
  · have hyd : y = d := next_eq hy (by simp) hxy hyz hcon hcd (by
      intro w hw h; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl | rfl <;> omega)
    subst hyd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> omega
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl | rfl | rfl <;> omega

private theorem chain5_of_triple {g : Fin 16 → Fin 16 → Fin 16 → Bool}
    {a b c d e : Fin 16} {t : Bool} (hab : a < b) (hbc : b < c) (hcd : c < d) (hde : d < e)
    (h1 : g a b c = t) (h2 : g b c d = t) (h3 : g c d e = t) :
    ∀ x ∈ ({a, b, c, d, e} : Finset (Fin 16)), ∀ y ∈ ({a, b, c, d, e} : Finset (Fin 16)),
      ∀ z ∈ ({a, b, c, d, e} : Finset (Fin 16)), x < y → y < z →
      (∀ w ∈ ({a, b, c, d, e} : Finset (Fin 16)), x < w → w < z → w = y) → g x y z = t := by
  intro x hx y hy z hz hxy hyz hcon
  have hx' := hx
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx'
  rcases hx' with rfl | rfl | rfl | rfl | rfl
  · have hyb : y = b := next_eq hy (by simp) hxy hyz hcon hab (by
      intro w hw h; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl <;> omega)
    subst hyb
    have hzc : z = c := next2_eq hz (by simp) hxy hyz hcon hbc (by
      intro w hw h; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl <;> omega)
    subst hzc; exact h1
  · have hyc : y = c := next_eq hy (by simp) hxy hyz hcon hbc (by
      intro w hw h; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl <;> omega)
    subst hyc
    have hzd : z = d := next2_eq hz (by simp) hxy hyz hcon hcd (by
      intro w hw h; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl <;> omega)
    subst hzd; exact h2
  · have hyd : y = d := next_eq hy (by simp) hxy hyz hcon hcd (by
      intro w hw h; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl <;> omega)
    subst hyd
    have hze : z = e := next2_eq hz (by simp) hxy hyz hcon hde (by
      intro w hw h; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl <;> omega)
    subst hze; exact h3
  · have hye : y = e := next_eq hy (by simp) hxy hyz hcon hde (by
      intro w hw h; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl <;> omega)
    subst hye
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl <;> omega
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl | rfl | rfl | rfl <;> omega

private theorem chain6_of_quad {g : Fin 16 → Fin 16 → Fin 16 → Bool}
    {a b c d e f : Fin 16} {t : Bool}
    (hab : a < b) (hbc : b < c) (hcd : c < d) (hde : d < e) (hef : e < f)
    (h1 : g a b c = t) (h2 : g b c d = t) (h3 : g c d e = t) (h4 : g d e f = t) :
    ∀ x ∈ ({a, b, c, d, e, f} : Finset (Fin 16)), ∀ y ∈ ({a, b, c, d, e, f} : Finset (Fin 16)),
      ∀ z ∈ ({a, b, c, d, e, f} : Finset (Fin 16)), x < y → y < z →
      (∀ w ∈ ({a, b, c, d, e, f} : Finset (Fin 16)), x < w → w < z → w = y) → g x y z = t := by
  intro x hx y hy z hz hxy hyz hcon
  have hx' := hx
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx'
  rcases hx' with rfl | rfl | rfl | rfl | rfl | rfl
  · have hyb : y = b := next_eq hy (by simp) hxy hyz hcon hab (by
      intro w hw h; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl | rfl <;> omega)
    subst hyb
    have hzc : z = c := next2_eq hz (by simp) hxy hyz hcon hbc (by
      intro w hw h; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl | rfl <;> omega)
    subst hzc; exact h1
  · have hyc : y = c := next_eq hy (by simp) hxy hyz hcon hbc (by
      intro w hw h; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl | rfl <;> omega)
    subst hyc
    have hzd : z = d := next2_eq hz (by simp) hxy hyz hcon hcd (by
      intro w hw h; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl | rfl <;> omega)
    subst hzd; exact h2
  · have hyd : y = d := next_eq hy (by simp) hxy hyz hcon hcd (by
      intro w hw h; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl | rfl <;> omega)
    subst hyd
    have hze : z = e := next2_eq hz (by simp) hxy hyz hcon hde (by
      intro w hw h; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl | rfl <;> omega)
    subst hze; exact h3
  · have hye : y = e := next_eq hy (by simp) hxy hyz hcon hde (by
      intro w hw h; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl | rfl <;> omega)
    subst hye
    have hzf : z = f := next2_eq hz (by simp) hxy hyz hcon hef (by
      intro w hw h; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl | rfl <;> omega)
    subst hzf; exact h4
  · have hyf : y = f := next_eq hy (by simp) hxy hyz hcon hef (by
      intro w hw h; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl | rfl <;> omega)
    subst hyf
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl | rfl | rfl | rfl | rfl <;> omega

/-- `∀ b > 9, g 8 9 b = true` and `∃ a < 6, g a 6 7 = false`. -/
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
  (∃ a : Fin 16, a < 6 ∧ g a 6 7 = false) → False

/-- `∀ b > 9, g 8 9 b = true`, `∀ a < 6, g a 6 7 = true`, and `g 6 7 10 = true`. -/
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
  g 6 7 10 = true → False

/-- `∀ b > 9, g 8 9 b = true`, `∀ a < 6, g a 6 7 = true`, `g 6 7 10 = false`, `g 5 8 9 = false`,
and `g 7 8 10 = true`. -/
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
  g 6 7 10 = false → g 5 8 9 = false → g 7 8 10 = true → False

/-- `∀ b > 9, g 8 9 b = true`, `∀ a < 6, g a 6 7 = true`, `g 6 7 10 = false`, `g 5 8 9 = false`,
`g 7 8 10 = false`, and `g 5 7 8 = false`. -/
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
  g 6 7 10 = false → g 5 8 9 = false → g 7 8 10 = false → g 5 7 8 = false → False

theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_396018_R1_H3_R1_H2_R1_H4_R1.H1 := by
  classical
  intro c1 c2 c3 c4 g
  dsimp only
  intro hp noPos _ noSix h678 h789
  by_contra hjoin
  obtain ⟨no44, no53⟩ := not_or.mp hjoin
  have hno5 : ∀ a b c d e : Fin 16, a < b → b < c → c < d → d < e →
      g a b c = true → g b c d = true → g c d e = true → False := by
    intro a b c d e hab hbc hcd hde h1 h2 h3
    apply noPos
    refine ⟨{a, b, c, d, e}, ?_, ?_⟩
    · simp [hab.ne, (hab.trans hbc).ne, ((hab.trans hbc).trans hcd).ne,
        (((hab.trans hbc).trans hcd).trans hde).ne,
        hbc.ne, (hbc.trans hcd).ne, ((hbc.trans hcd).trans hde).ne,
        hcd.ne, (hcd.trans hde).ne, hde.ne]
    · intro x hx y hy z hz hxy hyz
      exact chain_triple hp (chain5_of_triple hab hbc hcd hde h1 h2 h3) x y z hx hy hz hxy hyz
  have hno6 : ∀ a b c d e f : Fin 16, a < b → b < c → c < d → d < e → e < f →
      g a b c = false → g b c d = false → g c d e = false → g d e f = false → False := by
    intro a b c d e f hab hbc hcd hde hef h1 h2 h3 h4
    apply noSix
    refine ⟨{a, b, c, d, e, f}, ?_, ?_⟩
    · simp [hab.ne, (hab.trans hbc).ne, ((hab.trans hbc).trans hcd).ne,
        (((hab.trans hbc).trans hcd).trans hde).ne,
        ((((hab.trans hbc).trans hcd).trans hde).trans hef).ne,
        hbc.ne, (hbc.trans hcd).ne, ((hbc.trans hcd).trans hde).ne,
        (((hbc.trans hcd).trans hde).trans hef).ne,
        hcd.ne, (hcd.trans hde).ne, ((hcd.trans hde).trans hef).ne,
        hde.ne, (hde.trans hef).ne, hef.ne]
    · intro x hx y hy z hz hxy hyz
      exact chain_triple hp (chain6_of_quad hab hbc hcd hde hef h1 h2 h3 h4) x y z hx hy hz hxy hyz
  let s4 : Fin 16 → Fin 16 → Bool := fun a d =>
    decide (∃ b c : Fin 16, a < b ∧ b < c ∧ c < d ∧ g a b c = true ∧ g b c d = true)
  have hs4 : ∀ a b c d : Fin 16, a < b → b < c → c < d →
      ∀ t : Bool, g a b c = t → g b c d = t → s4 a d = t := by
    intro a b c d hab hbc hcd t h1 h2
    cases t
    · apply decide_eq_false
      rintro ⟨b', c', hab', hb'c', hc'd, ht1, ht2⟩
      apply no44
      refine ⟨a, d, {a, b, c, d}, {a, b', c', d}, (hab.trans hbc).trans hcd,
        by simp, by simp, by simp, by simp, ?_,
        chain4_of_pair hab hbc hcd h1 h2, chain4_of_pair hab' hb'c' hc'd ht1 ht2, ?_, ?_⟩
      · intro x hx
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with (rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl) <;>
          exact ⟨by omega, by omega⟩
      · simp [hab.ne, (hab.trans hbc).ne, ((hab.trans hbc).trans hcd).ne,
          hbc.ne, (hbc.trans hcd).ne, hcd.ne]
      · simp [hab'.ne, (hab'.trans hb'c').ne, ((hab'.trans hb'c').trans hc'd).ne,
          hb'c'.ne, (hb'c'.trans hc'd).ne, hc'd.ne]
    · exact decide_eq_true ⟨b, c, hab, hbc, hcd, h1, h2⟩
  let s5 : Fin 16 → Fin 16 → Bool := fun a e =>
    decide (∃ b c d : Fin 16, a < b ∧ b < c ∧ c < d ∧ d < e ∧
      g a b c = false ∧ g b c d = false ∧ g c d e = false)
  have hs5 : ∀ a b c d e : Fin 16, a < b → b < c → c < d → d < e →
      g a b c = false → g b c d = false → g c d e = false → s5 a e = true := by
    intro a b c d e hab hbc hcd hde h1 h2 h3
    exact decide_eq_true ⟨b, c, d, hab, hbc, hcd, hde, h1, h2, h3⟩
  have hno53 : ∀ a b c : Fin 16, a < b → b < c → g a b c = true → s5 a c = false := by
    intro a b c hab hbc ht
    apply decide_eq_false
    rintro ⟨b', c', d', h1, h2, h3, h4, hf1, hf2, hf3⟩
    apply no53
    refine ⟨a, c, {a, b', c', d', c}, {a, b, c}, hab.trans hbc,
      by simp, by simp, by simp, by simp, ?_,
      chain5_of_triple h1 h2 h3 h4 hf1 hf2 hf3, chain3_of_triple hab hbc ht, ?_, ?_⟩
    · intro x hx
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with (rfl | rfl | rfl | rfl | rfl) | (rfl | rfl | rfl) <;>
        exact ⟨by omega, by omega⟩
    · simp [h1.ne, (h1.trans h2).ne, ((h1.trans h2).trans h3).ne,
        (((h1.trans h2).trans h3).trans h4).ne,
        h2.ne, (h2.trans h3).ne, ((h2.trans h3).trans h4).ne,
        h3.ne, (h3.trans h4).ne, h4.ne]
    · simp [hab.ne, (hab.trans hbc).ne, hbc.ne]
  have solve_wlogR :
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
      (∀ b : Fin 16, 9 < b → g 8 9 b = true) → False := by
    intro g s4 s5 hp hno5 hno6 hs4 hs5 hno53 h678 h789 hR
    by_cases hL : ∀ a : Fin 16, a < 6 → g a 6 7 = true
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
      have hr678 : gr 6 7 8 = false := by simpa [gr, rev] using h789
      have hr789 : gr 7 8 9 = false := by simpa [gr, rev] using h678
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
      cases h6710 : g 6 7 10
      · cases h589 : g 5 8 9
        · cases h7810 : g 7 8 10
          · cases h578 : g 5 7 8
            · exact c4 g s4 s5 hp hno5 hno6 hs4 hs5 hno53 h678 h789 hR hL h6710 h589 h7810 h578
            · exact c3 gr s4r s5r hpr hno5r hno6r hs4r hs5r hno53r hr678 hr789 hRr hLr
                (by simpa [gr, rev] using h589) (by simpa [gr, rev] using h6710)
                (by simpa [gr, rev] using h578)
          · exact c3 g s4 s5 hp hno5 hno6 hs4 hs5 hno53 h678 h789 hR hL h6710 h589 h7810
        · exact c2 gr s4r s5r hpr hno5r hno6r hs4r hs5r hno53r hr678 hr789 hRr hLr
            (by simpa [gr, rev] using h589)
      · exact c2 g s4 s5 hp hno5 hno6 hs4 hs5 hno53 h678 h789 hR hL h6710
    · push Not at hL
      obtain ⟨a, ha, haf⟩ := hL
      exact c1 g s4 s5 hp hno5 hno6 hs4 hs5 hno53 h678 h789 hR
        ⟨a, ha, Bool.eq_false_iff.mpr haf⟩
  by_cases hR : ∀ b : Fin 16, 9 < b → g 8 9 b = true
  · exact solve_wlogR g s4 s5 hp hno5 hno6 hs4 hs5 hno53 h678 h789 hR
  · push Not at hR
    obtain ⟨b, hb, hbf⟩ := hR
    have hbf' : g 8 9 b = false := Bool.eq_false_iff.mpr hbf
    have hL : ∀ a : Fin 16, a < 6 → g a 6 7 = true := by
      intro a ha
      cases hga : g a 6 7
      · exfalso
        exact hno6 a 6 7 8 9 b ha (by decide) (by decide) (by decide) hb hga h678 h789 hbf'
      · rfl
    let gr : Fin 16 → Fin 16 → Fin 16 → Bool := fun a b c => g (rev c) (rev b) (rev a)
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
    have hRr : ∀ b' : Fin 16, 9 < b' → gr 8 9 b' = true := by
      intro b' hb'
      have hlt : rev b' < 6 := by
        rw [Fin.lt_def]; dsimp [rev]; have : (9 : Nat) < b'.val := hb'; omega
      simpa [gr, rev] using hL (rev b') hlt
    exact solve_wlogR gr s4r s5r hpr hno5r hno6r hs4r hs5r hno53r
      (by simpa [gr, rev] using h789) (by simpa [gr, rev] using h678) hRr

end OMA.R_mo_396018_R1_H3_R1_H2_R1_H4_R1_H1_R1
