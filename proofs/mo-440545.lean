import OMAStatements.S_mo_440545
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_440545

variable {O : Type} [CommRing O] (m : O)

lemma mem2 (x : O × O) : x ∈ heckePair m ↔ m ∣ x.1 - x.2 := by
  rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq]
  rfl

lemma mem3 (x : O × O × O) :
    x ∈ heckeTriple m ↔ m ∣ x.1 - x.2.1 ∧ m ∣ x.1 - x.2.2 := by
  rw [← Ideal.mem_span_singleton, ← Ideal.mem_span_singleton, ← Ideal.Quotient.eq,
    ← Ideal.Quotient.eq]
  rfl

lemma ker2 (x : heckePair m) : x ∈ RingHom.ker (lam2 m) ↔ x.val.1 = 0 ∧ m ∣ x.val.2 := by
  have h := (mem2 m x.val).1 x.2
  change x.val.1 = 0 ↔ _
  constructor
  · intro h0
    rw [h0, zero_sub, dvd_neg] at h
    exact ⟨h0, h⟩
  · exact fun h => h.1

lemma ker3 (x : heckeTriple m) : x ∈ RingHom.ker (lam3 m) ↔
    x.val.1 = 0 ∧ m ∣ x.val.2.1 ∧ m ∣ x.val.2.2 := by
  have h := (mem3 m x.val).1 x.2
  change x.val.1 = 0 ↔ _
  constructor
  · intro h0
    rw [h0, zero_sub, dvd_neg, zero_sub, dvd_neg] at h
    exact ⟨h0, h⟩
  · exact fun h => h.1

lemma sq2 (x : heckePair m) :
    x ∈ RingHom.ker (lam2 m) ^ 2 ↔ x.val.1 = 0 ∧ m ^ 2 ∣ x.val.2 := by
  rw [pow_two (RingHom.ker (lam2 m))]
  constructor
  · intro hx
    refine Submodule.mul_induction_on hx ?_ ?_
    · intro a ha b hb
      rw [ker2] at ha hb
      refine ⟨?_, ?_⟩
      · change a.val.1 * b.val.1 = 0
        rw [ha.1, zero_mul]
      · change m ^ 2 ∣ a.val.2 * b.val.2
        rw [pow_two]
        exact mul_dvd_mul ha.2 hb.2
    · intro a b ha hb
      refine ⟨?_, dvd_add ha.2 hb.2⟩
      change a.val.1 + b.val.1 = 0
      rw [ha.1, hb.1, zero_add]
  · rintro ⟨h0, c, hc⟩
    have h1 : ((0, m) : O × O) ∈ heckePair m := by rw [mem2]; simp
    have h2 : ((0, m * c) : O × O) ∈ heckePair m := by rw [mem2]; simp
    have e : x = (⟨_, h1⟩ : heckePair m) * ⟨_, h2⟩ := by
      apply Subtype.ext
      apply Prod.ext
      · change x.val.1 = 0 * 0
        rw [h0, zero_mul]
      · change x.val.2 = m * (m * c)
        rw [hc]; ring
    rw [e]
    exact Ideal.mul_mem_mul ((ker2 m _).2 ⟨rfl, dvd_rfl⟩) ((ker2 m _).2 ⟨rfl, dvd_mul_right _ _⟩)

lemma sq3 (x : heckeTriple m) : x ∈ RingHom.ker (lam3 m) ^ 2 ↔
    x.val.1 = 0 ∧ m ^ 2 ∣ x.val.2.1 ∧ m ^ 2 ∣ x.val.2.2 := by
  rw [pow_two (RingHom.ker (lam3 m))]
  constructor
  · intro hx
    refine Submodule.mul_induction_on hx ?_ ?_
    · intro a ha b hb
      rw [ker3] at ha hb
      refine ⟨?_, ?_, ?_⟩
      · change a.val.1 * b.val.1 = 0
        rw [ha.1, zero_mul]
      · change m ^ 2 ∣ a.val.2.1 * b.val.2.1
        rw [pow_two]
        exact mul_dvd_mul ha.2.1 hb.2.1
      · change m ^ 2 ∣ a.val.2.2 * b.val.2.2
        rw [pow_two]
        exact mul_dvd_mul ha.2.2 hb.2.2
    · intro a b ha hb
      refine ⟨?_, dvd_add ha.2.1 hb.2.1, dvd_add ha.2.2 hb.2.2⟩
      change a.val.1 + b.val.1 = 0
      rw [ha.1, hb.1, zero_add]
  · rintro ⟨h0, ⟨c, hc⟩, ⟨d, hd⟩⟩
    have h1 : ((0, m, m) : O × O × O) ∈ heckeTriple m := by rw [mem3]; simp
    have h2 : ((0, m * c, m * d) : O × O × O) ∈ heckeTriple m := by rw [mem3]; simp
    have e : x = (⟨_, h1⟩ : heckeTriple m) * ⟨_, h2⟩ := by
      apply Subtype.ext
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · change x.val.1 = 0 * 0
        rw [h0, zero_mul]
      · change x.val.2.1 = m * (m * c)
        rw [hc]; ring
      · change x.val.2.2 = m * (m * d)
        rw [hd]; ring
    rw [e]
    exact Ideal.mul_mem_mul ((ker3 m _).2 ⟨rfl, dvd_rfl, dvd_rfl⟩)
      ((ker3 m _).2 ⟨rfl, dvd_mul_right _ _, dvd_mul_right _ _⟩)

end OMA_Helpers

open OMA.S_mo_440545 OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_440545.main := by
  intro O _ m hm
  refine ⟨ker2 m, sq2 m, ?_, ker3 m, sq3 m, ?_⟩
  · intro a
    constructor
    · rintro ⟨y, hy, rfl⟩
      have h1 : ((0, m) : O × O) ∈ heckePair m := by rw [mem2]; simp
      have h := hy ⟨_, h1⟩ ((ker2 m _).2 ⟨rfl, dvd_rfl⟩)
      have h2 : y.val.2 * m = 0 := congrArg (fun t : heckePair m => t.val.2) h
      have h3 := hm _ ((mul_comm _ _).trans h2)
      have h4 := (mem2 m y.val).1 y.2
      rw [h3, sub_zero] at h4
      exact h4
    · intro ha
      have h1 : ((a, 0) : O × O) ∈ heckePair m := by rw [mem2]; simpa using ha
      refine ⟨⟨_, h1⟩, ?_, rfl⟩
      intro z hz
      rw [ker2] at hz
      apply Subtype.ext
      apply Prod.ext
      · change a * z.val.1 = 0
        rw [hz.1, mul_zero]
      · change 0 * z.val.2 = 0
        rw [zero_mul]
  · intro a
    constructor
    · rintro ⟨y, hy, rfl⟩
      have h1 : ((0, m, m) : O × O × O) ∈ heckeTriple m := by rw [mem3]; simp
      have h := hy ⟨_, h1⟩ ((ker3 m _).2 ⟨rfl, dvd_rfl, dvd_rfl⟩)
      have h2 : y.val.2.1 * m = 0 := congrArg (fun t : heckeTriple m => t.val.2.1) h
      have h3 := hm _ ((mul_comm _ _).trans h2)
      have h4 := ((mem3 m y.val).1 y.2).1
      rw [h3, sub_zero] at h4
      exact h4
    · intro ha
      have h1 : ((a, 0, 0) : O × O × O) ∈ heckeTriple m := by rw [mem3]; simpa using ha
      refine ⟨⟨_, h1⟩, ?_, rfl⟩
      intro z hz
      rw [ker3] at hz
      apply Subtype.ext
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · change a * z.val.1 = 0
        rw [hz.1, mul_zero]
      · change 0 * z.val.2.1 = 0
        rw [zero_mul]
      · change 0 * z.val.2.2 = 0
        rw [zero_mul]
