import OMAReductions.R_Erdos52_erdos_52_R2_H2_R1
import Mathlib

/-!
# Simultaneous representatives for sums and products

Each ordered pair carries two labels, its sum and its product, tagged
separately. We seek t distinct representatives for each label, with no
pair used twice even across the two operations.

Maximizing the number of pairs less t times the number of labels gives
a subrelation with this property. Deleting the neighborhood of any set
of requests saves the charge on every label requested. Optimality thus
gives the marriage inequalities, with the cost of the discarded pairs
controlled by the original number of labels.

The extraction in H1 is proved below for arbitrary finite label sets.
H2 asks for arithmetic structure on the resulting almost complete relation.
-/

namespace OMA.R_Erdos52_erdos_52_R2_H2_R1_H2_R4

open Finset
open scoped Pointwise

/-- A simultaneous choice of representatives with an explicit deletion budget. -/
def H1 : Prop :=
  ∀ (α β : Type) [DecidableEq α] [DecidableEq β] (U : Finset α)
    (L : α → Finset β) (t : ℕ), ∃ E ⊆ U,
      U.card ≤ E.card + t * (U.biUnion L).card ∧
      ∃ f : (↥(E.biUnion L) × Fin t) → α, Function.Injective f ∧
        ∀ i, f i ∈ E ∧ i.1.val ∈ L (f i)

/-- Inverse problem with a local certificate. A nearly complete relation
supports disjoint systems of representatives of multiplicity at least
the kth root of the size of the set. Seek many nonzero multiples of one
integer with polynomially bounded signed quotients. -/
def H2 : Prop :=
  let L (p : ℤ × ℤ) : Finset (Bool × ℤ) :=
    {(true, p.1 + p.2), (false, p.1 * p.2)}
  ∀ k : ℕ, 3 ≤ k → ∃ K C : ℕ, 1 ≤ C ∧
    ∀ (A : Finset ℤ) (E : Finset (ℤ × ℤ)) (t : ℕ), 2 ≤ A.card →
      E ⊆ A ×ˢ A → A.card ≤ t ^ k →
      C * t * (A.card ^ 2 - E.card) ≤ A.card ^ 2 →
      (∃ f : (↥(E.biUnion L) × Fin t) → ℤ × ℤ, Function.Injective f ∧
        ∀ i, f i ∈ E ∧ i.1.val ∈ L (f i)) →
      ∃ (J : Finset ℤ) (d : ℤ), d ≠ 0 ∧
        (∀ j ∈ J, |j| ≤ (A.card ^ K : ℕ) ∧ d * j ∈ A ∧ d * j ≠ 0) ∧
        A.card ^ (2*k-1) ≤ (J.card ^ 2) ^ k

theorem representatives : H1 := by
  intro α β _ _ U L t
  let score (D : Finset α) : ℤ := (D.card : ℤ) - (t : ℤ) * (D.biUnion L).card
  obtain ⟨E, hE, best⟩ := U.powerset.exists_max_image score
    ⟨U, mem_powerset.mpr (by rfl)⟩
  have sub := mem_powerset.mp hE
  refine ⟨E, sub, ?_, ?_⟩
  · have h := best U (mem_powerset.mpr (by rfl))
    unfold score at h
    exact_mod_cast (show (U.card : ℤ) ≤ (E.card : ℤ) + (t : ℤ) * (U.biUnion L).card by
      linarith only [h, show (0 : ℤ) ≤ (t : ℤ) * (E.biUnion L).card by positivity])
  let W := E.biUnion L
  let F (i : ↥W × Fin t) := E.filter fun a => i.1.val ∈ L a
  suffices h : ∀ s : Finset (↥W × Fin t), s.card ≤ (s.biUnion F).card by
    obtain ⟨f, hf, hit⟩ := (all_card_le_biUnion_card_iff_exists_injective F).mp h
    exact ⟨f, hf, fun i => mem_filter.mp (hit i)⟩
  intro s
  let D := s.image fun i => i.1.val
  let N := s.biUnion F
  have req : s.card ≤ t * D.card := by
    have inj : Function.Injective (fun i : ↥W × Fin t => (i.2, i.1.val)) := by
      rintro ⟨x, i⟩ ⟨y, j⟩ h
      exact Prod.ext (Subtype.ext (congrArg Prod.snd h)) (congrArg Prod.fst h)
    calc
      s.card ≤ ((univ : Finset (Fin t)) ×ˢ D).card :=
        card_le_card_of_injOn _ (fun i hi => mem_product.mpr
          ⟨mem_univ _, mem_image_of_mem (fun i : ↥W × Fin t => i.1.val) hi⟩) inj.injOn
      _ = t * D.card := by simp
  have hN : N ⊆ E := by
    intro x hx
    obtain ⟨i, _, hi⟩ := mem_biUnion.mp hx
    exact (mem_filter.mp hi).1
  have drop : D.card + ((E \ N).biUnion L).card ≤ W.card := by
    have dis : Disjoint D ((E \ N).biUnion L) := by
      rw [disjoint_left]
      intro b hb hb'
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hb
      obtain ⟨x, hx, hL⟩ := mem_biUnion.mp hb'
      obtain ⟨he, hn⟩ := mem_sdiff.mp hx
      exact hn (mem_biUnion.mpr ⟨i, hi, mem_filter.mpr ⟨he, hL⟩⟩)
    rw [← card_union_of_disjoint dis]
    apply card_le_card
    intro b hb
    rcases mem_union.mp hb with h | h
    · obtain ⟨i, _, rfl⟩ := mem_image.mp h
      exact i.1.property
    · obtain ⟨x, hx, hL⟩ := mem_biUnion.mp h
      exact mem_biUnion.mpr ⟨x, (mem_sdiff.mp hx).1, hL⟩
  have opt := best (E \ N) (mem_powerset.mpr (sdiff_subset.trans sub))
  unfold score at opt
  have lost : (E \ N).card + N.card = E.card := by
    rw [card_sdiff_of_subset hN, Nat.sub_add_cancel (card_le_card hN)]
  have pay := Nat.mul_le_mul_left t drop
  rw [Nat.mul_add] at pay
  unfold W at pay
  apply req.trans
  change t * D.card ≤ N.card
  exact_mod_cast (show (t : ℤ) * D.card ≤ (N.card : ℤ) by
    have hc : ((E \ N).card : ℤ) + N.card = E.card := by exact_mod_cast lost
    have hp : (t : ℤ) * D.card + (t : ℤ) * ((E \ N).biUnion L).card ≤
        (t : ℤ) * (E.biUnion L).card := by exact_mod_cast pay
    linarith only [opt, hc, hp])

private lemma root_bound (k n : ℕ) (hk : 3 ≤ k) (hn : 2 ≤ n) :
    ∃ t : ℕ, n ≤ t^k ∧ t^k ≤ 2^k * n := by
  have ex : ∃ t : ℕ, n ≤ t^k := ⟨n, Nat.le_self_pow (by omega) n⟩
  let t := Nat.find ex
  have ht : n ≤ t^k := Nat.find_spec ex
  have ht1 : 1 < t := by
    by_contra! h
    have h' := Nat.pow_le_pow_left h k
    rw [one_pow] at h'
    omega
  have low : (t-1)^k < n := by
    by_contra! h
    have : t ≤ t-1 := Nat.find_min' ex h
    omega
  refine ⟨t, ht, ?_⟩
  calc
    t^k ≤ (2 * (t-1))^k := Nat.pow_le_pow_left (by omega) k
    _ ≤ 2^k * n := by rw [mul_pow]; exact Nat.mul_le_mul_left _ low.le

private lemma budget (k n C t m : ℕ) (hk : 3 ≤ k)
    (ht : t^k ≤ 2^k * n) (hm : (8 * C * m)^k < n^(2*k-2)) :
    C * t * (t * (2*m)) ≤ n^2 := by
  apply (Nat.pow_le_pow_iff_left (show k ≠ 0 by omega)).mp
  calc
    (C * t * (t * (2*m)))^k = (2*C*m)^k * (t^k)^2 := by
      rw [show C * t * (t * (2*m)) = 2*C*m * (t*t) by ring, mul_pow, mul_pow t t, sq]
    _ ≤ (2*C*m)^k * (2^k * n)^2 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ht 2)
    _ = (8*C*m)^k * n^2 := by
      rw [mul_pow (2^k) n, sq (2^k), ← mul_pow, ← mul_assoc, ← mul_pow,
        show 2*C*m * (2*2) = 8*C*m by ring]
    _ ≤ n^(2*k-2) * n^2 := Nat.mul_le_mul_right _ hm.le
    _ = (n^2)^k := by rw [← pow_add, Nat.sub_add_cancel (by omega), pow_mul]

theorem main : H1 → H2 → OMA.R_Erdos52_erdos_52_R2_H2_R1.H2 := by
  intro extract inverse k hk
  obtain ⟨K, C, hC, hInv⟩ := inverse k hk
  refine ⟨K+1, 8*C, by omega, ?_⟩
  intro A hn hm
  let m := max (A + A).card (A * A).card
  let L (p : ℤ × ℤ) : Finset (Bool × ℤ) :=
    {(true, p.1 + p.2), (false, p.1 * p.2)}
  have labels : ((A ×ˢ A).biUnion L).card ≤ 2*m := by
    have sub : (A ×ˢ A).biUnion L ⊆
        (A + A).image (Prod.mk true) ∪ (A * A).image (Prod.mk false) := by
      intro b hb
      obtain ⟨⟨x,y⟩, hxy, h⟩ := mem_biUnion.mp hb
      obtain ⟨hx, hy⟩ := mem_product.mp hxy
      rcases mem_insert.mp h with rfl | h
      · exact mem_union_left _ (mem_image_of_mem _ (mem_add.mpr ⟨x,hx,y,hy,rfl⟩))
      · rw [mem_singleton.mp h]
        exact mem_union_right _ (mem_image_of_mem _ (mem_mul.mpr ⟨x,hx,y,hy,rfl⟩))
    rw [two_mul]
    exact (card_le_card sub).trans ((card_union_le _ _).trans
      (Nat.add_le_add (card_image_le.trans (le_max_left _ _))
        (card_image_le.trans (le_max_right _ _))))
  obtain ⟨t, ht, ht'⟩ := root_bound k A.card hk hn
  obtain ⟨E, he, hcost, hrep⟩ := extract _ _ (A ×ˢ A) L t
  have del : C*t * (A.card^2 - E.card) ≤ A.card^2 := by
    rw [card_product, ← sq] at hcost
    have hd : A.card^2 - E.card ≤ t * ((A ×ˢ A).biUnion L).card := by omega
    exact (Nat.mul_le_mul_left _ (hd.trans (Nat.mul_le_mul_left t labels))).trans
      (budget k A.card C t m hk ht' hm)
  obtain ⟨J, d, hd, hJ, hs⟩ := hInv A E t hn he ht del hrep
  let b : ℤ := (A.card ^ K : ℕ)
  refine ⟨J.image (fun j => j + b), -(d*b), d, hd, ?_, ?_⟩
  · intro i hi
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hi
    obtain ⟨hj', hjA, hj0⟩ := hJ j hj
    change |j| ≤ b at hj'
    obtain ⟨hl, hu⟩ := abs_le.mp hj'
    have hb : 2*b ≤ ((A.card^(K+1) : ℕ) : ℤ) := by
      unfold b
      rw [pow_succ, mul_comm (A.card^K)]
      exact_mod_cast Nat.mul_le_mul_right (A.card^K) hn
    rw [show -(d*b) + d * (j+b) = d*j by ring]
    exact ⟨by omega, by omega, hjA, hj0⟩
  · rw [card_image_of_injective _ (fun _ _ h => add_right_cancel h)]
    exact hs

end OMA.R_Erdos52_erdos_52_R2_H2_R1_H2_R4
