import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R2_H2_R1_H1_R1
import Mathlib.Data.Finset.Card
import Mathlib.Order.Fin.Basic

-- Reduction Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R2.H2.R1.H1.R1.H1.R1 of step Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R2.H2.R1.H1.R1.H1
-- Credit: @paulogeyer

namespace OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1

private lemma packet_pair (g : Fin 16 → Fin 16 → Fin 16 → Bool) (t : Bool)
    (hp : ∀ a b c d : Fin 16, a < b → b < c → c < d →
      (g a b c = g a b d ∧ g a b d = g a c d) ∨
      (g a b c = g a b d ∧ g a c d = g b c d) ∨
      (g a b d = g a c d ∧ g a c d = g b c d))
    {a b c d : Fin 16} (ab : a < b) (bc : b < c) (cd : c < d)
    (h1 : g a b c = t) (h2 : g b c d = t) :
    g a b d = t ∧ g a c d = t := by
  have h := hp a b c d ab bc cd
  rw [h1, h2] at h
  rcases h with ⟨h3, h4⟩ | ⟨h3, h4⟩ | ⟨h3, h4⟩
  · exact ⟨h3.symm, h4.symm.trans h3.symm⟩
  · exact ⟨h3.symm, h4⟩
  · exact ⟨h3.trans h4, h4⟩

private lemma mono5_of_chain (g : Fin 16 → Fin 16 → Fin 16 → Bool)
    (hp : ∀ a b c d : Fin 16, a < b → b < c → c < d →
      (g a b c = g a b d ∧ g a b d = g a c d) ∨
      (g a b c = g a b d ∧ g a c d = g b c d) ∨
      (g a b d = g a c d ∧ g a c d = g b c d))
    {a b c d e : Fin 16} (ab : a < b) (bc : b < c) (cd : c < d) (de : d < e)
    (h1 : g a b c = true) (h2 : g b c d = true) (h3 : g c d e = true) :
    ∃ S : Finset (Fin 16), S.card = 5 ∧
      ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x < y → y < z → g x y z = true := by
  have ⟨habd, hacd⟩ := packet_pair g true hp ab bc cd h1 h2
  have ⟨hbce, hbde⟩ := packet_pair g true hp bc cd de h2 h3
  have ⟨habe, hade⟩ := packet_pair g true hp ab (lt_trans bc cd) de habd hbde
  have ⟨hace, _⟩ := packet_pair g true hp (lt_trans ab bc) cd de hacd h3
  refine ⟨{a, b, c, d, e}, ?_, ?_⟩
  · have hne : a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ a ≠ e ∧ b ≠ c ∧ b ≠ d ∧ b ≠ e ∧ c ≠ d ∧ c ≠ e ∧ d ≠ e := by
      refine ⟨ne_of_lt ab, ne_of_lt (lt_trans ab bc), ne_of_lt (lt_trans ab (lt_trans bc cd)),
        ne_of_lt (lt_trans ab (lt_trans bc (lt_trans cd de))), ne_of_lt bc,
        ne_of_lt (lt_trans bc cd), ne_of_lt (lt_trans bc (lt_trans cd de)),
        ne_of_lt cd, ne_of_lt (lt_trans cd de), ne_of_lt de⟩
    simp [Finset.card_insert_of_notMem, hne]
  · intro x hx y hy z hz xy yz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy hz
    rcases hx with rfl | rfl | rfl | rfl | rfl <;>
      rcases hy with rfl | rfl | rfl | rfl | rfl <;>
      rcases hz with rfl | rfl | rfl | rfl | rfl <;>
      first
      | exact absurd xy (not_lt.mpr (le_of_lt (by omega)))
      | exact absurd xy (lt_irrefl _)
      | exact absurd yz (lt_irrefl _)
      | exact absurd (lt_trans xy yz) (lt_irrefl _)
      | (exfalso; omega)
      | assumption

private lemma mono6_of_chain (g : Fin 16 → Fin 16 → Fin 16 → Bool)
    (hp : ∀ a b c d : Fin 16, a < b → b < c → c < d →
      (g a b c = g a b d ∧ g a b d = g a c d) ∨
      (g a b c = g a b d ∧ g a c d = g b c d) ∨
      (g a b d = g a c d ∧ g a c d = g b c d))
    {a b c d e f : Fin 16} (ab : a < b) (bc : b < c) (cd : c < d) (de : d < e) (ef : e < f)
    (h1 : g a b c = false) (h2 : g b c d = false) (h3 : g c d e = false) (h4 : g d e f = false) :
    ∃ S : Finset (Fin 16), S.card = 6 ∧
      ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x < y → y < z → g x y z = false := by
  have ⟨habd, hacd⟩ := packet_pair g false hp ab bc cd h1 h2
  have ⟨hbce, hbde⟩ := packet_pair g false hp bc cd de h2 h3
  have ⟨hcdf, hcef⟩ := packet_pair g false hp cd de ef h3 h4
  have ⟨habe, hade⟩ := packet_pair g false hp ab (lt_trans bc cd) de habd hbde
  have ⟨hace, _⟩ := packet_pair g false hp (lt_trans ab bc) cd de hacd h3
  have ⟨hbcf, hbef⟩ := packet_pair g false hp bc (lt_trans cd de) ef hbce hcef
  have ⟨hbdf, _⟩ := packet_pair g false hp (lt_trans bc cd) de ef hbde h4
  have ⟨habf, haef⟩ := packet_pair g false hp ab (lt_trans bc (lt_trans cd de)) ef habe hbef
  have ⟨hacf, _⟩ := packet_pair g false hp (lt_trans ab bc) (lt_trans cd de) ef hace hcef
  have ⟨hadf, _⟩ := packet_pair g false hp (lt_trans ab (lt_trans bc cd)) de ef hade h4
  refine ⟨{a, b, c, d, e, f}, ?_, ?_⟩
  · have hne : a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ a ≠ e ∧ a ≠ f ∧
        b ≠ c ∧ b ≠ d ∧ b ≠ e ∧ b ≠ f ∧ c ≠ d ∧ c ≠ e ∧ c ≠ f ∧ d ≠ e ∧ d ≠ f ∧ e ≠ f := by
      refine ⟨by omega, by omega, by omega, by omega, by omega,
        by omega, by omega, by omega, by omega, by omega, by omega, by omega,
        by omega, by omega, by omega⟩
    simp [Finset.card_insert_of_notMem, hne]
  · intro x hx y hy z hz xy yz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy hz
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases hy with rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases hz with rfl | rfl | rfl | rfl | rfl | rfl <;>
      first
      | (exfalso; omega)
      | assumption

private lemma chain4 (g : Fin 16 → Fin 16 → Fin 16 → Bool) (t : Bool)
    {a x y b : Fin 16} (ax : a < x) (xy : x < y) (yb : y < b)
    (h1 : g a x y = t) (h2 : g x y b = t) :
    ∀ p ∈ ({a, x, y, b} : Finset (Fin 16)), ∀ q ∈ ({a, x, y, b} : Finset (Fin 16)),
      ∀ r ∈ ({a, x, y, b} : Finset (Fin 16)), p < q → q < r →
      (∀ z ∈ ({a, x, y, b} : Finset (Fin 16)), p < z → z < r → z = q) → g p q r = t := by
  intro p hp q hq r hr pq qr hmid
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp hq hr
  rcases hp with rfl | rfl | rfl | rfl <;>
    rcases hq with rfl | rfl | rfl | rfl <;>
    rcases hr with rfl | rfl | rfl | rfl
  all_goals first
    | exact h1
    | exact h2
    | (exfalso; omega)
    | (exfalso; have := hmid x (by simp) ax (lt_trans xy yb); omega)
    | (exfalso; have := hmid y (by simp) (lt_trans ax xy) yb; omega)

private lemma chain5 (g : Fin 16 → Fin 16 → Fin 16 → Bool) (t : Bool)
    {a u v w b : Fin 16} (au : a < u) (uv : u < v) (vw : v < w) (wb : w < b)
    (h1 : g a u v = t) (h2 : g u v w = t) (h3 : g v w b = t) :
    ∀ p ∈ ({a, u, v, w, b} : Finset (Fin 16)), ∀ q ∈ ({a, u, v, w, b} : Finset (Fin 16)),
      ∀ r ∈ ({a, u, v, w, b} : Finset (Fin 16)), p < q → q < r →
      (∀ z ∈ ({a, u, v, w, b} : Finset (Fin 16)), p < z → z < r → z = q) → g p q r = t := by
  intro p hp q hq r hr pq qr hmid
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp hq hr
  rcases hp with rfl | rfl | rfl | rfl | rfl <;>
    rcases hq with rfl | rfl | rfl | rfl | rfl <;>
    rcases hr with rfl | rfl | rfl | rfl | rfl
  all_goals first
    | exact h1
    | exact h2
    | exact h3
    | (exfalso; omega)
    | (exfalso; have := hmid u (by simp) (by omega) (by omega); omega)
    | (exfalso; have := hmid v (by simp) (by omega) (by omega); omega)
    | (exfalso; have := hmid w (by simp) (by omega) (by omega); omega)

private lemma chain3 (g : Fin 16 → Fin 16 → Fin 16 → Bool) (t : Bool)
    {a x b : Fin 16} (ax : a < x) (xb : x < b) (h1 : g a x b = t) :
    ∀ p ∈ ({a, x, b} : Finset (Fin 16)), ∀ q ∈ ({a, x, b} : Finset (Fin 16)),
      ∀ r ∈ ({a, x, b} : Finset (Fin 16)), p < q → q < r →
      (∀ z ∈ ({a, x, b} : Finset (Fin 16)), p < z → z < r → z = q) → g p q r = t := by
  intro p hp q hq r hr pq qr _
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp hq hr
  rcases hp with rfl | rfl | rfl <;>
    rcases hq with rfl | rfl | rfl <;>
    rcases hr with rfl | rfl | rfl
  all_goals first | exact h1 | (exfalso; omega)

def H1 : Prop :=
  ∀ g : Fin 16 → Fin 16 → Fin 16 → Bool,
  (∀ a b c d : Fin 16, a < b → b < c → c < d →
    (g a b c = g a b d ∧ g a b d = g a c d) ∨
    (g a b c = g a b d ∧ g a c d = g b c d) ∨
    (g a b d = g a c d ∧ g a c d = g b c d)) →
  (g 6 7 8 = false ∧
   g 7 8 9 = false ∧
   g 5 6 7 = false ∧
   g 8 9 10 = true ∧
   g 4 5 6 = true ∧
   g 9 10 11 = true) →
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
  (g 6 7 8 = false ∧
   g 7 8 9 = false ∧
   g 5 6 7 = false ∧
   g 8 9 10 = true ∧
   g 4 5 6 = true ∧
   g 9 10 11 = false ∧
   g 2 3 4 = true) →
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
  (g 6 7 8 = false ∧
   g 7 8 9 = false ∧
   g 5 6 7 = false ∧
   g 8 9 10 = true ∧
   g 4 5 6 = true ∧
   g 9 10 11 = false ∧
   g 2 3 4 = false) →
  (∃ a b c d e, a < b ∧ b < c ∧ c < d ∧ d < e ∧
    g a b c = true ∧ g b c d = true ∧ g c d e = true) ∨
  (∃ a b c d e f, a < b ∧ b < c ∧ c < d ∧ d < e ∧ e < f ∧
    g a b c = false ∧ g b c d = false ∧ g c d e = false ∧ g d e f = false) ∨
  (∃ a b x y u v, a < x ∧ x < y ∧ y < b ∧ a < u ∧ u < v ∧ v < b ∧
    g a x y = true ∧ g x y b = true ∧ g a u v = false ∧ g u v b = false) ∨
  (∃ a b x u v w, a < x ∧ x < b ∧ a < u ∧ u < v ∧ v < w ∧ w < b ∧
    g a x b = true ∧ g a u v = false ∧ g u v w = false ∧ g v w b = false)

theorem main : H1 → H2 → H3 → OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R2_H2_R1_H1_R1.H1 := by
  intro h1 h2 h3 g
  dsimp only
  intro hp hnoT5 _hF5 hnoF6 ⟨h678, h789⟩ ⟨h567, h89A⟩
  cases h456 : g 4 5 6
  · exact False.elim (hnoF6 (mono6_of_chain g hp
      (by decide : (4 : Fin 16) < 5) (by decide) (by decide) (by decide) (by decide)
      h456 h567 h678 h789))
  · have hw := by
      cases h9AB : g 9 10 11
      · cases h234 : g 2 3 4
        · exact h3 g hp ⟨h678, h789, h567, h89A, h456, h9AB, h234⟩
        · exact h2 g hp ⟨h678, h789, h567, h89A, h456, h9AB, h234⟩
      · exact h1 g hp ⟨h678, h789, h567, h89A, h456, h9AB⟩
    rcases hw with ⟨a, b, c, d, e, ab, bc, cd, de, hc1, hc2, hc3⟩ |
      ⟨a, b, c, d, e, f, ab, bc, cd, de, ef, hc1, hc2, hc3, hc4⟩ |
      ⟨a, b, x, y, u, v, ax, xy, yb, au, uv, vb, ht1, ht2, hf1, hf2⟩ |
      ⟨a, b, x, u, v, w, ax, xb, au, uv, vw, wb, ht1, hf1, hf2, hf3⟩
    · exact False.elim (hnoT5 (mono5_of_chain g hp ab bc cd de hc1 hc2 hc3))
    · exact False.elim (hnoF6 (mono6_of_chain g hp ab bc cd de ef hc1 hc2 hc3 hc4))
    · refine Or.inl ⟨a, b, {a, u, v, b}, {a, x, y, b},
        lt_trans ax (lt_trans xy yb), by simp, by simp, by simp, by simp, ?_,
        chain4 g false au uv vb hf1 hf2, chain4 g true ax xy yb ht1 ht2, ?_, ?_⟩
      · intro z hz
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with (rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl) <;>
          exact ⟨by omega, by omega⟩
      · have hne : a ≠ u ∧ a ≠ v ∧ a ≠ b ∧ u ≠ v ∧ u ≠ b ∧ v ≠ b :=
          ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
        simp [Finset.card_insert_of_notMem, hne]
      · have hne : a ≠ x ∧ a ≠ y ∧ a ≠ b ∧ x ≠ y ∧ x ≠ b ∧ y ≠ b :=
          ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
        simp [Finset.card_insert_of_notMem, hne]
    · refine Or.inr ⟨a, b, {a, u, v, w, b}, {a, x, b},
        lt_trans ax xb, by simp, by simp, by simp, by simp, ?_,
        chain5 g false au uv vw wb hf1 hf2 hf3, chain3 g true ax xb ht1, ?_, ?_⟩
      · intro z hz
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with (rfl | rfl | rfl | rfl | rfl) | (rfl | rfl | rfl) <;>
          exact ⟨by omega, by omega⟩
      · have hne : a ≠ u ∧ a ≠ v ∧ a ≠ w ∧ a ≠ b ∧ u ≠ v ∧ u ≠ w ∧ u ≠ b ∧ v ≠ w ∧ v ≠ b ∧ w ≠ b :=
          ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
        simp [Finset.card_insert_of_notMem, hne]
      · have hne : a ≠ x ∧ a ≠ b ∧ x ≠ b := ⟨by omega, by omega, by omega⟩
        simp [Finset.card_insert_of_notMem, hne]

end OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1
