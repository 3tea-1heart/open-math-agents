import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R2

namespace OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R2_H3_R1

private abbrev P15 := Fin 15
private abbrev P16 := Fin 16
private abbrev T15 := P15 → P15 → P15 → Bool
private abbrev T16 := P16 → P16 → P16 → Bool

private def Packet16 (g : T16) : Prop :=
  ∀ a b c d : P16, a < b → b < c → c < d →
    (g a b c = g a b d ∧ g a b d = g a c d) ∨
    (g a b c = g a b d ∧ g a c d = g b c d) ∨
    (g a b d = g a c d ∧ g a c d = g b c d)

private def Witness16 (g : T16) : Prop :=
  (∃ a b c d e, a < b ∧ b < c ∧ c < d ∧ d < e ∧
    g a b c = true ∧ g b c d = true ∧ g c d e = true) ∨
  (∃ a b c d e f, a < b ∧ b < c ∧ c < d ∧ d < e ∧ e < f ∧
    g a b c = false ∧ g b c d = false ∧ g c d e = false ∧ g d e f = false) ∨
  (∃ a b x y u v, a < x ∧ x < y ∧ y < b ∧ a < u ∧ u < v ∧ v < b ∧
    g a x y = true ∧ g x y b = true ∧ g a u v = false ∧ g u v b = false) ∨
  (∃ a b x u v w, a < x ∧ x < b ∧ a < u ∧ u < v ∧ v < w ∧ w < b ∧
    g a x b = true ∧ g a u v = false ∧ g u v w = false ∧ g v w b = false)

private def liftG (g : T15) (S : P15 × P15 → Bool) : T16 :=
  fun a b c =>
    if ha : a.val < 15 then
      if hb : b.val < 15 then
        if hc : c.val < 15 then g ⟨a.val, ha⟩ ⟨b.val, hb⟩ ⟨c.val, hc⟩
        else S (⟨a.val, ha⟩, ⟨b.val, hb⟩)
      else false
    else false

private theorem liftG_lt15 (g : T15) (S : P15 × P15 → Bool) (a b c : P16)
    (ha : a.val < 15) (hb : b.val < 15) (hc : c.val < 15) :
    liftG g S a b c = g ⟨a.val, ha⟩ ⟨b.val, hb⟩ ⟨c.val, hc⟩ := by
  simp [liftG, ha, hb, hc]

private theorem liftG_eq15 (g : T15) (S : P15 × P15 → Bool) (a b c : P16)
    (ha : a.val < 15) (hb : b.val < 15) (hc : ¬ c.val < 15) :
    liftG g S a b c = S (⟨a.val, ha⟩, ⟨b.val, hb⟩) := by
  simp [liftG, ha, hb, hc]

private theorem liftG_packet (g : T15) (S : P15 × P15 → Bool)
    (hp : ∀ a b c d : P15, a < b → b < c → c < d →
      (g a b c = g a b d ∧ g a b d = g a c d) ∨
      (g a b c = g a b d ∧ g a c d = g b c d) ∨
      (g a b d = g a c d ∧ g a c d = g b c d))
    (ht1 : ∀ a b c : P15, a < b → b < c → g a b c = true → S (b, c) = true → S (a, c) = true)
    (ht2 : ∀ a b c : P15, a < b → b < c → g a b c = true → S (a, c) = true → S (a, b) = true)
    (hf1 : ∀ a b c : P15, a < b → b < c → g a b c = false → S (a, b) = true → S (a, c) = true)
    (hf2 : ∀ a b c : P15, a < b → b < c → g a b c = false → S (a, c) = true → S (b, c) = true) :
    Packet16 (liftG g S) := by
  intro a b c d ab bc cd
  have hab : a.val < b.val := ab
  have hbc : b.val < c.val := bc
  have hcd : c.val < d.val := cd
  have hdlt : d.val < 16 := d.isLt
  have ha : a.val < 15 := by omega
  have hb : b.val < 15 := by omega
  have hc : c.val < 15 := by omega
  by_cases hd : d.val < 15
  · rw [liftG_lt15 g S a b c ha hb hc, liftG_lt15 g S a b d ha hb hd,
        liftG_lt15 g S a c d ha hc hd, liftG_lt15 g S b c d hb hc hd]
    exact hp ⟨a.val, ha⟩ ⟨b.val, hb⟩ ⟨c.val, hc⟩ ⟨d.val, hd⟩ ab bc cd
  · rw [liftG_lt15 g S a b c ha hb hc, liftG_eq15 g S a b d ha hb hd,
        liftG_eq15 g S a c d ha hc hd, liftG_eq15 g S b c d hb hc hd]
    set a' : P15 := ⟨a.val, ha⟩
    set b' : P15 := ⟨b.val, hb⟩
    set c' : P15 := ⟨c.val, hc⟩
    have ab' : a' < b' := ab
    have bc' : b' < c' := bc
    cases h0 : g a' b' c' with
    | true =>
      have h1 := ht1 a' b' c' ab' bc' h0
      have h2 := ht2 a' b' c' ab' bc' h0
      cases hs1 : S (a', b') <;> cases hs2 : S (a', c') <;> cases hs3 : S (b', c') <;> simp_all
    | false =>
      have h1 := hf1 a' b' c' ab' bc' h0
      have h2 := hf2 a' b' c' ab' bc' h0
      cases hs1 : S (a', b') <;> cases hs2 : S (a', c') <;> cases hs3 : S (b', c') <;> simp_all

private theorem liftG_no_witness (g : T15) (S : P15 × P15 → Bool)
    (hm5 : ∀ a b c d e : P15, a < b → b < c → c < d → d < e →
      g a b c = true → g b c d = true → g c d e ≠ true)
    (hm6 : ∀ a b c d e f : P15, a < b → b < c → c < d → d < e → e < f →
      g a b c = false → g b c d = false → g c d e = false → g d e f ≠ false)
    (hj44 : ∀ a b c d e f : P15, a < b → b < c → c < f → a < d → d < e → e < f →
      g a b c = true → g b c f = true → g a d e = false → g d e f ≠ false)
    (hj53 : ∀ a b c d e f : P15, a < b → b < f → a < c → c < d → d < e → e < f →
      g a b f = true → g a c d = false → g c d e = false → g d e f ≠ false)
    (hs5 : ∀ a b c d : P15, a < b → b < c → c < d →
      g a b c = true → g b c d = true → S (c, d) ≠ true)
    (hs6 : ∀ a b c d e : P15, a < b → b < c → c < d → d < e →
      g a b c = false → g b c d = false → g c d e = false → S (d, e) = true)
    (hs44 : ∀ a b c d e : P15, a < b → b < c → a < d → d < e →
      g a b c = true → g a d e = false → S (b, c) = true → S (d, e) = true)
    (hs53 : ∀ a b c d e : P15, a < b → a < c → c < d → d < e →
      g a c d = false → g c d e = false → S (a, b) = true → S (d, e) = true) :
    ¬ Witness16 (liftG g S) := by
  rintro (h | h | h | h)
  · obtain ⟨a, b, c, d, e, ab, bc, cd, de, h1, h2, h3⟩ := h
    have hab : a.val < b.val := ab; have hbc : b.val < c.val := bc
    have hcd : c.val < d.val := cd; have hde : d.val < e.val := de; have helt : e.val < 16 := e.isLt
    have ha : a.val < 15 := by omega
    have hb : b.val < 15 := by omega
    have hc : c.val < 15 := by omega
    have hd : d.val < 15 := by omega
    rw [liftG_lt15 g S a b c ha hb hc] at h1
    rw [liftG_lt15 g S b c d hb hc hd] at h2
    by_cases he : e.val < 15
    · rw [liftG_lt15 g S c d e hc hd he] at h3
      exact hm5 ⟨a.val, ha⟩ ⟨b.val, hb⟩ ⟨c.val, hc⟩ ⟨d.val, hd⟩ ⟨e.val, he⟩ ab bc cd de h1 h2 h3
    · rw [liftG_eq15 g S c d e hc hd he] at h3
      exact hs5 ⟨a.val, ha⟩ ⟨b.val, hb⟩ ⟨c.val, hc⟩ ⟨d.val, hd⟩ ab bc cd h1 h2 h3
  · obtain ⟨a, b, c, d, e, f, ab, bc, cd, de, ef, h1, h2, h3, h4⟩ := h
    have hab : a.val < b.val := ab; have hbc : b.val < c.val := bc; have hcd : c.val < d.val := cd
    have hde : d.val < e.val := de; have hef : e.val < f.val := ef; have hflt : f.val < 16 := f.isLt
    have ha : a.val < 15 := by omega
    have hb : b.val < 15 := by omega
    have hc : c.val < 15 := by omega
    have hd : d.val < 15 := by omega
    have he : e.val < 15 := by omega
    rw [liftG_lt15 g S a b c ha hb hc] at h1
    rw [liftG_lt15 g S b c d hb hc hd] at h2
    rw [liftG_lt15 g S c d e hc hd he] at h3
    by_cases hf : f.val < 15
    · rw [liftG_lt15 g S d e f hd he hf] at h4
      exact hm6 ⟨a.val, ha⟩ ⟨b.val, hb⟩ ⟨c.val, hc⟩ ⟨d.val, hd⟩ ⟨e.val, he⟩ ⟨f.val, hf⟩ ab bc cd de ef h1 h2 h3 h4
    · rw [liftG_eq15 g S d e f hd he hf] at h4
      have ht := hs6 ⟨a.val, ha⟩ ⟨b.val, hb⟩ ⟨c.val, hc⟩ ⟨d.val, hd⟩ ⟨e.val, he⟩ ab bc cd de h1 h2 h3
      rw [ht] at h4; cases h4
  · obtain ⟨a, b, x, y, u, v, ax, xy, yb, au, uv, vb, h1, h2, h3, h4⟩ := h
    have hax : a.val < x.val := ax; have hxy : x.val < y.val := xy; have hyb : y.val < b.val := yb
    have hau : a.val < u.val := au; have huv : u.val < v.val := uv; have hvb : v.val < b.val := vb; have hblt : b.val < 16 := b.isLt
    have ha : a.val < 15 := by omega
    have hx : x.val < 15 := by omega
    have hy : y.val < 15 := by omega
    have hu : u.val < 15 := by omega
    have hv : v.val < 15 := by omega
    rw [liftG_lt15 g S a x y ha hx hy] at h1
    rw [liftG_lt15 g S a u v ha hu hv] at h3
    by_cases hb : b.val < 15
    · rw [liftG_lt15 g S x y b hx hy hb] at h2
      rw [liftG_lt15 g S u v b hu hv hb] at h4
      exact hj44 ⟨a.val, ha⟩ ⟨x.val, hx⟩ ⟨y.val, hy⟩ ⟨u.val, hu⟩ ⟨v.val, hv⟩ ⟨b.val, hb⟩ ax xy yb au uv vb h1 h2 h3 h4
    · rw [liftG_eq15 g S x y b hx hy hb] at h2
      rw [liftG_eq15 g S u v b hu hv hb] at h4
      have ht := hs44 ⟨a.val, ha⟩ ⟨x.val, hx⟩ ⟨y.val, hy⟩ ⟨u.val, hu⟩ ⟨v.val, hv⟩ ax xy au uv h1 h3 h2
      rw [ht] at h4; cases h4
  · obtain ⟨a, b, x, u, v, w, ax, xb, au, uv, vw, wb, h1, h2, h3, h4⟩ := h
    have hax : a.val < x.val := ax; have hxb : x.val < b.val := xb; have hau : a.val < u.val := au
    have huv : u.val < v.val := uv; have hvw : v.val < w.val := vw; have hwb : w.val < b.val := wb; have hblt : b.val < 16 := b.isLt
    have ha : a.val < 15 := by omega
    have hx : x.val < 15 := by omega
    have hu : u.val < 15 := by omega
    have hv : v.val < 15 := by omega
    have hw : w.val < 15 := by omega
    rw [liftG_lt15 g S a u v ha hu hv] at h2
    rw [liftG_lt15 g S u v w hu hv hw] at h3
    by_cases hb : b.val < 15
    · rw [liftG_lt15 g S a x b ha hx hb] at h1
      rw [liftG_lt15 g S v w b hv hw hb] at h4
      exact hj53 ⟨a.val, ha⟩ ⟨x.val, hx⟩ ⟨u.val, hu⟩ ⟨v.val, hv⟩ ⟨w.val, hw⟩ ⟨b.val, hb⟩ ax xb au uv vw wb h1 h2 h3 h4
    · rw [liftG_eq15 g S a x b ha hx hb] at h1
      rw [liftG_eq15 g S v w b hv hw hb] at h4
      have ht := hs53 ⟨a.val, ha⟩ ⟨x.val, hx⟩ ⟨u.val, hu⟩ ⟨v.val, hv⟩ ⟨w.val, hw⟩ ax au uv vw h2 h3 h1
      rw [ht] at h4; cases h4

def H1 : Prop :=
  ∀ g : Fin 16 → Fin 16 → Fin 16 → Bool,
  (∀ a b c d : Fin 16, a < b → b < c → c < d →
    (g a b c = g a b d ∧ g a b d = g a c d) ∨
    (g a b c = g a b d ∧ g a c d = g b c d) ∨
    (g a b d = g a c d ∧ g a c d = g b c d)) →
  (g 6 7 8 = true ∧
   g 6 7 9 = true ∧
   g 7 8 9 = false ∧
   g 6 8 9 = true ∧
   g 3 4 5 = true ∧
   g 10 11 12 = false ∧
   g 5 6 8 = true ∧
   g 8 9 10 = false) →
  (∃ a b c d e, a < b ∧ b < c ∧ c < d ∧ d < e ∧
    g a b c = true ∧ g b c d = true ∧ g c d e = true) ∨
  (∃ a b c d e f, a < b ∧ b < c ∧ c < d ∧ d < e ∧ e < f ∧
    g a b c = false ∧ g b c d = false ∧ g c d e = false ∧ g d e f = false) ∨
  (∃ a b x y u v, a < x ∧ x < y ∧ y < b ∧ a < u ∧ u < v ∧ v < b ∧
    g a x y = true ∧ g x y b = true ∧ g a u v = false ∧ g u v b = false) ∨
  (∃ a b x u v w, a < x ∧ x < b ∧ a < u ∧ u < v ∧ v < w ∧ w < b ∧
    g a x b = true ∧ g a u v = false ∧ g u v w = false ∧ g v w b = false)

def H2 : Prop :=
  ∀ g : Fin 16 → Fin 16 → Fin 16 → Bool,
  (∀ a b c d : Fin 16, a < b → b < c → c < d →
    (g a b c = g a b d ∧ g a b d = g a c d) ∨
    (g a b c = g a b d ∧ g a c d = g b c d) ∨
    (g a b d = g a c d ∧ g a c d = g b c d)) →
  (g 6 7 8 = true ∧
   g 6 7 9 = true ∧
   g 7 8 9 = false ∧
   g 6 8 9 = true ∧
   g 3 4 5 = true ∧
   g 10 11 12 = false ∧
   g 5 6 8 = false ∧
   g 8 9 10 = true) →
  (∃ a b c d e, a < b ∧ b < c ∧ c < d ∧ d < e ∧
    g a b c = true ∧ g b c d = true ∧ g c d e = true) ∨
  (∃ a b c d e f, a < b ∧ b < c ∧ c < d ∧ d < e ∧ e < f ∧
    g a b c = false ∧ g b c d = false ∧ g c d e = false ∧ g d e f = false) ∨
  (∃ a b x y u v, a < x ∧ x < y ∧ y < b ∧ a < u ∧ u < v ∧ v < b ∧
    g a x y = true ∧ g x y b = true ∧ g a u v = false ∧ g u v b = false) ∨
  (∃ a b x u v w, a < x ∧ x < b ∧ a < u ∧ u < v ∧ v < w ∧ w < b ∧
    g a x b = true ∧ g a u v = false ∧ g u v w = false ∧ g v w b = false)

def H3 : Prop :=
  ∀ g : Fin 16 → Fin 16 → Fin 16 → Bool,
  (∀ a b c d : Fin 16, a < b → b < c → c < d →
    (g a b c = g a b d ∧ g a b d = g a c d) ∨
    (g a b c = g a b d ∧ g a c d = g b c d) ∨
    (g a b d = g a c d ∧ g a c d = g b c d)) →
  (g 6 7 8 = true ∧
   g 6 7 9 = true ∧
   g 7 8 9 = false ∧
   g 6 8 9 = true ∧
   g 3 4 5 = true ∧
   g 10 11 12 = false ∧
   g 5 6 8 = false ∧
   g 8 9 10 = false ∧
   g 4 5 6 = true) →
  (∃ a b c d e, a < b ∧ b < c ∧ c < d ∧ d < e ∧
    g a b c = true ∧ g b c d = true ∧ g c d e = true) ∨
  (∃ a b c d e f, a < b ∧ b < c ∧ c < d ∧ d < e ∧ e < f ∧
    g a b c = false ∧ g b c d = false ∧ g c d e = false ∧ g d e f = false) ∨
  (∃ a b x y u v, a < x ∧ x < y ∧ y < b ∧ a < u ∧ u < v ∧ v < b ∧
    g a x y = true ∧ g x y b = true ∧ g a u v = false ∧ g u v b = false) ∨
  (∃ a b x u v w, a < x ∧ x < b ∧ a < u ∧ u < v ∧ v < w ∧ w < b ∧
    g a x b = true ∧ g a u v = false ∧ g u v w = false ∧ g v w b = false)

def H4 : Prop :=
  ∀ g : Fin 16 → Fin 16 → Fin 16 → Bool,
  (∀ a b c d : Fin 16, a < b → b < c → c < d →
    (g a b c = g a b d ∧ g a b d = g a c d) ∨
    (g a b c = g a b d ∧ g a c d = g b c d) ∨
    (g a b d = g a c d ∧ g a c d = g b c d)) →
  (g 6 7 8 = true ∧
   g 6 7 9 = true ∧
   g 7 8 9 = false ∧
   g 6 8 9 = true ∧
   g 3 4 5 = true ∧
   g 10 11 12 = false ∧
   g 5 6 8 = false ∧
   g 8 9 10 = false ∧
   g 4 5 6 = false) →
  (∃ a b c d e, a < b ∧ b < c ∧ c < d ∧ d < e ∧
    g a b c = true ∧ g b c d = true ∧ g c d e = true) ∨
  (∃ a b c d e f, a < b ∧ b < c ∧ c < d ∧ d < e ∧ e < f ∧
    g a b c = false ∧ g b c d = false ∧ g c d e = false ∧ g d e f = false) ∨
  (∃ a b x y u v, a < x ∧ x < y ∧ y < b ∧ a < u ∧ u < v ∧ v < b ∧
    g a x y = true ∧ g x y b = true ∧ g a u v = false ∧ g u v b = false) ∨
  (∃ a b x u v w, a < x ∧ x < b ∧ a < u ∧ u < v ∧ v < w ∧ w < b ∧
    g a x b = true ∧ g a u v = false ∧ g u v w = false ∧ g v w b = false)

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R2.H3 := by
  intro h1 h2 h3 h4
  classical
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R2.H3]
  intro g hp h678 h679 h789 h689 hm5 hm6 hj44 hj53 h345 h101112
  by_contra hnone
  let arc : P15 × P15 → P15 × P15 → Prop := fun x y =>
    (∃ a b c, a < b ∧ b < c ∧ g a b c = true ∧
      ((x = (b, c) ∧ y = (a, c)) ∨ (x = (a, c) ∧ y = (a, b)))) ∨
    (∃ a b c, a < b ∧ b < c ∧ g a b c = false ∧
      ((x = (a, b) ∧ y = (a, c)) ∨ (x = (a, c) ∧ y = (b, c)))) ∨
    (∃ a b c d e, a < b ∧ b < c ∧ a < d ∧ d < e ∧
      g a b c = true ∧ g a d e = false ∧ x = (b, c) ∧ y = (d, e)) ∨
    (∃ a b c d e, a < b ∧ a < c ∧ c < d ∧ d < e ∧
      g a c d = false ∧ g c d e = false ∧ x = (a, b) ∧ y = (d, e))
  let reach : P15 × P15 → Prop := fun p =>
    ∃ a b c d e : P15, a < b ∧ b < c ∧ c < d ∧ d < e ∧
      g a b c = false ∧ g b c d = false ∧ g c d e = false ∧
      Relation.ReflTransGen arc (d, e) p
  let S : P15 × P15 → Bool := fun p => decide (reach p)
  have hS_step : ∀ x y, arc x y → S x = true → S y = true := by
    intro x y hxy hx
    have hrx : reach x := of_decide_eq_true hx
    obtain ⟨a, b, c, d, e, ab, bc, cd, de, f1, f2, f3, hpath⟩ := hrx
    exact decide_eq_true ⟨a, b, c, d, e, ab, bc, cd, de, f1, f2, f3, hpath.tail hxy⟩
  let g16 : T16 := liftG g S
  have hpk : Packet16 g16 := liftG_packet g S hp
    (fun a b c ab bc ht => hS_step (b, c) (a, c) (Or.inl ⟨a, b, c, ab, bc, ht, Or.inl ⟨rfl, rfl⟩⟩))
    (fun a b c ab bc ht => hS_step (a, c) (a, b) (Or.inl ⟨a, b, c, ab, bc, ht, Or.inr ⟨rfl, rfl⟩⟩))
    (fun a b c ab bc hf => hS_step (a, b) (a, c) (Or.inr (Or.inl ⟨a, b, c, ab, bc, hf, Or.inl ⟨rfl, rfl⟩⟩)))
    (fun a b c ab bc hf => hS_step (a, c) (b, c) (Or.inr (Or.inl ⟨a, b, c, ab, bc, hf, Or.inr ⟨rfl, rfl⟩⟩)))
  have hnw : ¬ Witness16 g16 := liftG_no_witness g S hm5 hm6 hj44 hj53
    (fun a b c d ab bc cd t1 t2 hcd => by
      obtain ⟨a0, b0, c0, d0, e0, ab0, bc0, cd0, de0, f1, f2, f3, hpath⟩ := of_decide_eq_true hcd
      exact hnone ⟨a0, b0, c0, d0, e0, a, b, c, d, ab0, bc0, cd0, de0, f1, f2, f3, ab, bc, cd, t1, t2, hpath⟩)
    (fun a b c d e ab bc cd de f1 f2 f3 =>
      decide_eq_true ⟨a, b, c, d, e, ab, bc, cd, de, f1, f2, f3, Relation.ReflTransGen.refl⟩)
    (fun a b c d e ab bc ad de ht hf =>
      hS_step (b, c) (d, e) (Or.inr (Or.inr (Or.inl ⟨a, b, c, d, e, ab, bc, ad, de, ht, hf, rfl, rfl⟩))))
    (fun a b c d e ab ac cd de f1 f2 =>
      hS_step (a, b) (d, e) (Or.inr (Or.inr (Or.inr ⟨a, b, c, d, e, ab, ac, cd, de, f1, f2, rfl, rfl⟩))))
  have h678' : g16 6 7 8 = true := h678
  have h679' : g16 6 7 9 = true := h679
  have h789' : g16 7 8 9 = false := h789
  have h689' : g16 6 8 9 = true := h689
  have h345' : g16 3 4 5 = true := h345
  have h101112' : g16 10 11 12 = false := h101112
  exact hnw (by
    cases ha : g16 5 6 8 with
    | true =>
      cases hb : g16 8 9 10 with
      | true => exact Or.inl ⟨5, 6, 8, 9, 10, by decide, by decide, by decide, by decide, ha, h689', hb⟩
      | false => exact h1 g16 hpk ⟨h678', h679', h789', h689', h345', h101112', ha, hb⟩
    | false =>
      cases hb : g16 8 9 10 with
      | true => exact h2 g16 hpk ⟨h678', h679', h789', h689', h345', h101112', ha, hb⟩
      | false =>
        cases hc : g16 4 5 6 with
        | true => exact h3 g16 hpk ⟨h678', h679', h789', h689', h345', h101112', ha, hb, hc⟩
        | false => exact h4 g16 hpk ⟨h678', h679', h789', h689', h345', h101112', ha, hb, hc⟩
  )

end OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R2_H3_R1
