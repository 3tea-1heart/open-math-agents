import OMAReductions.R_extremal_square_free_four_letters_R1_H1_R2
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.R_extremal_square_free_four_letters_R1_H1_R2_H2_R1

open OMA.S_extremal_square_free_four_letters (SquareFree)
open OMA.R_extremal_square_free_four_letters_R1 (sq_iff ins_get)
open OMA.R_extremal_square_free_four_letters_R1_H1_R2 (kill)

-- This finite step uses 128 gaps and half-lengths at most 1024.
-- Trimming limits the ambient word to 4224 letters.
def H1 : Prop := by
  classical
  let Hit (w : List (Fin 4)) (p : ℕ × Fin 4) (l : ℕ) : Prop :=
    ∃ i : ℕ, i + 2 * l ≤ w.length + 1 ∧
      ∀ t, t < l →
        (w.take p.1 ++ p.2 :: w.drop p.1)[i + t]? =
          (w.take p.1 ++ p.2 :: w.drop p.1)[i + l + t]?
  let events (w : List (Fin 4)) (a width low high : ℕ) : Finset (ℕ × Fin 4) :=
    ((Finset.range (w.length + 1) ×ˢ (Finset.univ : Finset (Fin 4))).filter
      (fun p => a ≤ p.1 ∧ p.1 < a + width ∧
        (∀ l, 1 ≤ l → l ≤ 32 → ¬ Hit w p l) ∧
        ∃ l, low < l ∧ l ≤ high ∧ Hit w p l))
  exact
  ∀ w : List (Fin 4), SquareFree w → w.length ≤ 4224 →
    ∀ a : ℕ, a + 128 ≤ w.length + 1 → (events w a 128 32 1024).card ≤ 19

def H2 : Prop := by
  classical
  let Hit (w : List (Fin 4)) (p : ℕ × Fin 4) (l : ℕ) : Prop :=
    ∃ i : ℕ, i + 2 * l ≤ w.length + 1 ∧
      ∀ t, t < l →
        (w.take p.1 ++ p.2 :: w.drop p.1)[i + t]? =
          (w.take p.1 ++ p.2 :: w.drop p.1)[i + l + t]?
  let events (w : List (Fin 4)) (a width low high : ℕ) : Finset (ℕ × Fin 4) :=
    ((Finset.range (w.length + 1) ×ˢ (Finset.univ : Finset (Fin 4))).filter
      (fun p => a ≤ p.1 ∧ p.1 < a + width ∧
        (∀ l, 1 ≤ l → l ≤ 32 → ¬ Hit w p l) ∧
        ∃ l, low < l ∧ l ≤ high ∧ Hit w p l))
  exact
  ∀ w : List (Fin 4), SquareFree w →
    ∀ a : ℕ, a + 4096 ≤ w.length + 1 → (events w a 4096 1024 32768).card ≤ 372

lemma tilesUpper (S : Finset (ℕ × Fin 4)) (a width k cap : ℕ)
    (hS : ∀ p ∈ S, a ≤ p.1 ∧ p.1 < a + k * width)
    (hcap : ∀ j < k,
      (S.filter fun p => a + j * width ≤ p.1 ∧ p.1 < a + (j + 1) * width).card ≤ cap) :
    S.card ≤ k * cap := by
  classical
  induction k generalizing S with
  | zero =>
    have h : S = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun p hp => by
      have := hS p hp
      omega
    simp [h]
  | succ k ih =>
    let left := S.filter fun p => p.1 < a + k * width
    let right := S.filter fun p => a + k * width ≤ p.1
    have hsub (j : ℕ) (hj : j < k) :
        (left.filter fun p => a + j * width ≤ p.1 ∧
          p.1 < a + (j + 1) * width).card ≤ cap :=
      (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.filter_subset _ _))).trans
        (hcap j (by omega))
    have hl := ih left (fun p hp =>
      ⟨(hS p (Finset.mem_filter.mp hp).1).1, (Finset.mem_filter.mp hp).2⟩) hsub
    have hr : right.card ≤ cap := by
      apply le_trans (Finset.card_le_card ?_) (hcap k (by omega))
      intro p hp
      obtain ⟨hpS, hpL⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_filter.mpr ⟨hpS, hpL, (hS p hpS).2⟩
    have hcover : S ⊆ left ∪ right := by
      intro p hp
      by_cases h : p.1 < a + k * width
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp, h⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp, by omega⟩)
    have hsum := (Finset.card_le_card hcover).trans (Finset.card_union_le _ _)
    rw [Nat.succ_mul]
    omega

lemma avoidSquare (w : List (Fin 4)) (hw : SquareFree w) (i l : ℕ)
    (hl : 1 ≤ l) (hi : i + 2 * l ≤ w.length) :
    ¬ (∀ t, t < l → w[i + t]? = w[i + l + t]?) :=
  fun hs => hw i (Finset.mem_range.mpr (by omega)) l
    (Finset.mem_Icc.mpr ⟨hl, by omega⟩) hi ((sq_iff w i l).mpr hs)

lemma hitContains (w : List (Fin 4)) (hw : SquareFree w) (b : ℕ) (c : Fin 4)
    (hb : b ≤ w.length) (i l : ℕ) (hl : 1 ≤ l) (hi : i + 2 * l ≤ w.length + 1)
    (hs : ∀ t, t < l → (w.take b ++ c :: w.drop b)[i + t]? =
      (w.take b ++ c :: w.drop b)[i + l + t]?) :
    i ≤ b ∧ b < i + 2 * l := by
  constructor
  · by_contra! h
    apply avoidSquare w hw (i - 1) l hl (by omega)
    intro t ht
    have e := hs t ht
    rw [ins_get w b c hb, ins_get w b c hb, if_neg (by omega), if_neg (by omega),
      if_neg (by omega), if_neg (by omega)] at e
    convert e using 2 <;> omega
  · by_contra! h
    apply avoidSquare w hw i l hl (by omega)
    intro t ht
    have e := hs t ht
    rwa [ins_get w b c hb, ins_get w b c hb, if_pos (by omega), if_pos (by omega)] at e

lemma sliceGet (w : List (Fin 4)) (o size j : ℕ) (hj : j < size) :
    ((w.drop o).take size)[j]? = w[o + j]? := by
  rw [List.getElem?_take_of_lt hj, List.getElem?_drop]

lemma sliceFree (w : List (Fin 4)) (hw : SquareFree w) (o size : ℕ) :
    SquareFree ((w.drop o).take size) := by
  intro i _ l hl hi hs
  have hlen : ((w.drop o).take size).length = min size (w.length - o) := by simp
  have hpos := (Finset.mem_Icc.mp hl).1
  apply avoidSquare w hw (o + i) l hpos (by omega)
  intro t ht
  have e := (sq_iff _ _ _).mp hs t ht
  rw [sliceGet w o size _ (by omega), sliceGet w o size _ (by omega)] at e
  simpa [Nat.add_assoc] using e

lemma sliceInsertGet (w : List (Fin 4)) (o size b : ℕ) (c : Fin 4)
    (hlo : o ≤ b) (hhi : b ≤ w.length)
    (hb : b - o ≤ ((w.drop o).take size).length)
    (j : ℕ) (hj : j ≤ ((w.drop o).take size).length) :
    (((w.drop o).take size).take (b - o) ++
      c :: ((w.drop o).take size).drop (b - o))[j]? =
    (w.take b ++ c :: w.drop b)[o + j]? := by
  have hlen : ((w.drop o).take size).length ≤ size := by simp
  rw [ins_get _ _ _ hb, ins_get _ _ _ hhi]
  by_cases h₁ : j < b - o
  · rw [if_pos h₁, if_pos (by omega), sliceGet w o size j (by omega)]
  have h₁' : ¬ o + j < b := by omega
  rw [if_neg h₁, if_neg h₁']
  by_cases h₂ : j = b - o
  · have h₂' : o + j = b := by omega
    rw [if_pos h₂, if_pos h₂']
  · have h₂' : o + j ≠ b := by omega
    rw [if_neg h₂, if_neg h₂',
      sliceGet w o size _ (by omega), show o + (j - 1) = o + j - 1 by omega]

theorem packing : (H1 → H2 → OMA.R_extremal_square_free_four_letters_R1_H1_R2.H2) ∧ H2 := by

  classical
  let Hit (w : List (Fin 4)) (p : ℕ × Fin 4) (l : ℕ) : Prop :=
    ∃ i : ℕ, i + 2 * l ≤ w.length + 1 ∧
      ∀ t, t < l →
        (w.take p.1 ++ p.2 :: w.drop p.1)[i + t]? =
          (w.take p.1 ++ p.2 :: w.drop p.1)[i + l + t]?
  let events (w : List (Fin 4)) (a width low high : ℕ) : Finset (ℕ × Fin 4) :=
    ((Finset.range (w.length + 1) ×ˢ (Finset.univ : Finset (Fin 4))).filter
      (fun p => a ≤ p.1 ∧ p.1 < a + width ∧
        (∀ l, 1 ≤ l → l ≤ 32 → ¬ Hit w p l) ∧
        ∃ l, low < l ∧ l ≤ high ∧ Hit w p l))

  have memEvents {w : List (Fin 4)} {a width low high : ℕ} {p : ℕ × Fin 4} :
      p ∈ events w a width low high ↔
        p ∈ (Finset.range (w.length + 1) ×ˢ (Finset.univ : Finset (Fin 4))) ∧
        a ≤ p.1 ∧ p.1 < a + width ∧
        (∀ l, 1 ≤ l → l ≤ 32 → ¬ Hit w p l) ∧
        ∃ l, low < l ∧ l ≤ high ∧ Hit w p l := by
    simp only [events, Finset.mem_filter]

  have splitScale (w : List (Fin 4)) (a width low mid high : ℕ) :
      (events w a width low high).card ≤
        (events w a width low mid).card + (events w a width mid high).card := by
    classical
    apply le_trans (Finset.card_le_card ?_) (Finset.card_union_le _ _)
    intro p hp
    rw [memEvents] at hp
    obtain ⟨hbase, ha, hb, hs, l, hl, hh, he⟩ := hp
    by_cases hm : l ≤ mid
    · apply Finset.mem_union_left
      exact memEvents.mpr ⟨hbase, ha, hb, hs, l, hl, hm, he⟩
    · apply Finset.mem_union_right
      exact memEvents.mpr ⟨hbase, ha, hb, hs, l, by omega, hh, he⟩

  have dyadicTail (w : List (Fin 4)) (hw : SquareFree w) (a m k : ℕ)
      (hm : 1 ≤ m) (hwidth : k * (2 * m) = 4096) (ha : a + 4096 ≤ w.length + 1) :
      (events w a 4096 (8 * m) (16 * m)).card ≤ k * 12 := by
    classical
    apply tilesUpper _ a (2 * m) k 12
    · intro p hp
      rw [hwidth]
      exact ⟨(memEvents.mp hp).2.1, (memEvents.mp hp).2.2.1⟩
    · intro j hj
      have hj' : (j + 1) * (2 * m) ≤ 4096 := by
        rw [← hwidth]
        exact Nat.mul_le_mul_right _ (by omega)
      rw [Nat.add_mul, one_mul] at hj'
      rw [Nat.add_mul, one_mul]
      apply kill w hw (a + j * (2 * m)) m hm (by omega)
      intro p hp
      obtain ⟨hp', hlo, hhi⟩ := Finset.mem_filter.mp hp
      obtain ⟨_, _, _, _, l, hloL, hhiL, i, hi, hrep⟩ := memEvents.mp hp'
      exact ⟨hlo, by omega, i, l, hloL, hhiL, hi, hrep⟩

  have sliceHit (w : List (Fin 4)) (hw : SquareFree w) (a b : ℕ) (c : Fin 4)
      (ha : a + 128 ≤ w.length + 1) (hab : a ≤ b) (hba : b < a + 128)
      (l : ℕ) (hl : 1 ≤ l) (hL : l ≤ 1024) :
      Hit w (b, c) l ↔ Hit ((w.drop (a - 2048)).take 4224) (b - (a - 2048), c) l := by
    let o := a - 2048
    let v := (w.drop o).take 4224
    have hlen : v.length = min 4224 (w.length - o) := by simp [v]
    have ho : o ≤ a := by dsimp [o]; omega
    have hb : b - o ≤ v.length := by dsimp [o] at *; omega
    have e (j : ℕ) (hj : j ≤ v.length) :
        (v.take (b - o) ++ c :: v.drop (b - o))[j]? =
          (w.take b ++ c :: w.drop b)[o + j]? :=
      sliceInsertGet w o 4224 b c (by omega) (by omega) hb j hj
    change Hit w (b, c) l ↔ Hit v (b - o, c) l
    constructor
    · rintro ⟨i, hi, hs⟩
      have hci := hitContains w hw b c (by omega) i l hl hi hs
      have hlo : o ≤ i := by dsimp [o]; omega
      have hhi : i + 2 * l ≤ o + v.length + 1 := by dsimp [o] at *; omega
      refine ⟨i - o, by omega, fun t ht => ?_⟩
      change (v.take (b - o) ++ c :: v.drop (b - o))[i - o + t]? =
        (v.take (b - o) ++ c :: v.drop (b - o))[i - o + l + t]?
      rw [e (i - o + t) (by omega), e (i - o + l + t) (by omega)]
      rw [show o + (i - o + t) = i + t by omega,
        show o + (i - o + l + t) = i + l + t by omega]
      exact hs t ht
    · rintro ⟨i, hi, hs⟩
      refine ⟨o + i, by omega, fun t ht => ?_⟩
      have eq := hs t ht
      change (v.take (b - o) ++ c :: v.drop (b - o))[i + t]? =
        (v.take (b - o) ++ c :: v.drop (b - o))[i + l + t]? at eq
      have hi' : i + 2 * l ≤ v.length + 1 := hi
      rw [e (i + t) (by omega), e (i + l + t) (by omega)] at eq
      simpa [Nat.add_assoc] using eq

  have compareMiddle (w v : List (Fin 4)) (a o : ℕ) (ho : o ≤ a)
      (hav : a - o + 128 ≤ v.length + 1)
      (hh : ∀ b, a ≤ b → b < a + 128 → ∀ c l, 1 ≤ l → l ≤ 1024 →
        (Hit w (b, c) l ↔ Hit v (b - o, c) l)) :
      (events w a 128 32 1024).card ≤ (events v (a - o) 128 32 1024).card := by
    let shift : ℕ × Fin 4 → ℕ × Fin 4 := fun p => (p.1 - o, p.2)
    refine Finset.card_le_card_of_injOn shift ?_ ?_
    · intro p hp
      change p ∈ events w a 128 32 1024 at hp
      change shift p ∈ events v (a - o) 128 32 1024
      have hp' := (@memEvents w a 128 32 1024 p).mp hp
      have hpa := hp'.2.1
      have hpb := hp'.2.2.1
      have hs := hp'.2.2.2.1
      have hlt : (shift p).1 < a - o + 128 := by
        change p.1 - o < a - o + 128
        omega
      have hr : (shift p).1 < v.length + 1 := hlt.trans_le hav
      have hbase : shift p ∈ Finset.range (v.length + 1) ×ˢ (Finset.univ : Finset (Fin 4)) :=
        Finset.mem_product.mpr ⟨Finset.mem_range.mpr hr, Finset.mem_univ _⟩
      refine (@memEvents v (a - o) 128 32 1024 (shift p)).mpr
        ⟨hbase, Nat.sub_le_sub_right hpa o, hlt, ?_, ?_⟩
      · intro k hk hK e
        exact hs k hk hK ((hh p.1 hpa hpb p.2 k hk (by omega)).mpr e)
      · exact hp'.2.2.2.2.elim fun l hl =>
          ⟨l, hl.1, hl.2.1, (hh p.1 hpa hpb p.2 l (by omega) hl.2.1).mp hl.2.2⟩
    · intro p hp q hq eq
      change p ∈ events w a 128 32 1024 at hp
      change q ∈ events w a 128 32 1024 at hq
      change (p.1 - o, p.2) = (q.1 - o, q.2) at eq
      have hp' := ((@memEvents w a 128 32 1024 p).mp hp).2.1
      have hq' := ((@memEvents w a 128 32 1024 q).mp hq).2.1
      obtain ⟨e1, e2⟩ := Prod.mk.inj eq
      exact Prod.ext (by omega) e2

  have localMiddle (h : H1) (w : List (Fin 4)) (hw : SquareFree w)
      (a : ℕ) (ha : a + 128 ≤ w.length + 1) : (events w a 128 32 1024).card ≤ 19 := by
    let o := a - 2048
    let v := (w.drop o).take 4224
    have hlen : v.length = min 4224 (w.length - o) := by simp [v]
    have hav : a - o + 128 ≤ v.length + 1 := by dsimp [o] at *; omega
    have hlocal := h v (sliceFree _ hw _ _) (by omega) (a - o) hav
    refine (compareMiddle w v a o (by dsimp [o]; omega) hav ?_).trans hlocal
    intro b hab hba c l hl hL
    exact sliceHit w hw a b c ha hab hba l hl hL

  have middle (h : H1) (w : List (Fin 4)) (hw : SquareFree w)
      (a : ℕ) (ha : a + 4096 ≤ w.length + 1) :
      (events w a 4096 32 1024).card ≤ 608 := by
    classical
    have ht : (events w a 4096 32 1024).card ≤ 32 * 19 := by
      apply tilesUpper _ a 128 32 19
      · intro p hp
        exact ⟨(memEvents.mp hp).2.1, (memEvents.mp hp).2.2.1⟩
      · intro j hj
        refine le_trans (Finset.card_le_card ?_) (localMiddle h w hw (a + j * 128) (by omega))
        intro p hp
        obtain ⟨hbase, _, _, hs, he⟩ := memEvents.mp (Finset.mem_filter.mp hp).1
        have htile := (Finset.mem_filter.mp hp).2
        exact memEvents.mpr ⟨hbase, htile.1, by omega, hs, he⟩
    exact ht

  constructor
  · intro hmid htail w hw a ha
    have hsum := splitScale w a 4096 32 1024 32768
    have hm := middle hmid w hw a ha
    have ht : (events w a 4096 1024 32768).card ≤ 372 := htail w hw a ha
    refine le_trans (Finset.card_le_card (t := events w a 4096 32 32768) ?_) ?_
    · intro p hp
      simp only [Finset.mem_filter] at hp
      obtain ⟨hbase, hleft, hright, hshort, i, l, hl, hL, hi, he⟩ := hp
      refine memEvents.mpr ⟨hbase, hleft, hright, ?_, l, hl, hL, i, hi, he⟩
      rintro k hk hK ⟨j, hj, eq⟩
      exact hshort j k hk hK hj eq
    · omega
  · intro w hw a ha
    change (events w a 4096 1024 32768).card ≤ 372
    have b1 := dyadicTail w hw a 128 16 (by norm_num) (by norm_num) ha
    have b2 := dyadicTail w hw a 256 8 (by norm_num) (by norm_num) ha
    have b3 := dyadicTail w hw a 512 4 (by norm_num) (by norm_num) ha
    have b4 := dyadicTail w hw a 1024 2 (by norm_num) (by norm_num) ha
    have b5 := dyadicTail w hw a 2048 1 (by norm_num) (by norm_num) ha
    have s1 := splitScale w a 4096 1024 2048 32768
    have s2 := splitScale w a 4096 2048 4096 32768
    have s3 := splitScale w a 4096 4096 8192 32768
    have s4 := splitScale w a 4096 8192 16384 32768
    norm_num at b1 b2 b3 b4 b5
    omega

theorem main : H1 → H2 → OMA.R_extremal_square_free_four_letters_R1_H1_R2.H2 := packing.1

end OMA.R_extremal_square_free_four_letters_R1_H1_R2_H2_R1
