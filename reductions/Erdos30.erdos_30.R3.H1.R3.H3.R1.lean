import OMAReductions.R_Erdos30_erdos_30_R3_H1_R3

/-!
# Two parity packings at the first square attaining a given excess

Fix an integer excess r and stop at the first square m² supporting m+r marks.
Every translated interval of length s² for s<m misses at least m-s+1 marks.
In particular the two extreme strips of width 2m-1 must each contain two marks.
There is also a modular obstruction at each smaller square: even after erasing
any m-s marks, some two distinct integer sums agree modulo s². Thus the
supports of the modular collisions have transversal number at least m-s+1.

Write e,o for the parity counts. Mixed sums occupy eo distinct odd positions.
Within the two layers the nonzero signed differences occupy disjoint sets of
even positions, of combined size e²+o²-e-o. At least one of the two packings
must overflow its respective budget, with the choice determined by (e-o)².
The two remaining questions concern only integer scales m ≤ r^d.
-/

namespace OMA.R_Erdos30_erdos_30_R3_H1_R3_H3_R1

open Finset Filter

/-- Mixed sums in the regime of small parity discrepancy. -/
def H1 : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∃ R : ℕ, ∀ r m : ℕ, R ≤ r → m ≤ r ^ d →
    ∀ A : Finset ℕ, A ⊆ Icc 1 (m ^ 2) → IsSidon (A : Set ℕ) →
    (∀ s < m, ∀ u : ℕ,
      m - s + 1 ≤ (A.filter (fun a => a ≤ u ∨ u + s ^ 2 < a)).card) →
    (∀ s, 0 < s → s < m → ∀ D : Finset ℕ, D.card ≤ m - s →
      ∃ a ∈ A \ D, ∃ b ∈ A \ D, ∃ c ∈ A \ D, ∃ e ∈ A \ D,
        a + b ≠ c + e ∧ (a + b) % s ^ 2 = (c + e) % s ^ 2) →
    let E := A.filter (fun a => a % 2 = 0)
    let O := A.filter (fun a => a % 2 ≠ 0)
    (E.card + O.card) ^ 2 ≤ 4 * E.card * O.card + m * r →
      4 * ((E ×ˢ O).image (fun p => p.1 + p.2)).card ≤ m ^ 2 + m * r

/-- Joint packing of signed even differences in the high discrepancy regime. -/
def H2 : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∃ R : ℕ, ∀ r m : ℕ, R ≤ r → m ≤ r ^ d →
    ∀ A : Finset ℕ, A ⊆ Icc 1 (m ^ 2) → IsSidon (A : Set ℕ) →
    (∀ s < m, ∀ u : ℕ,
      m - s + 1 ≤ (A.filter (fun a => a ≤ u ∨ u + s ^ 2 < a)).card) →
    (∀ s, 0 < s → s < m → ∀ D : Finset ℕ, D.card ≤ m - s →
      ∃ a ∈ A \ D, ∃ b ∈ A \ D, ∃ c ∈ A \ D, ∃ e ∈ A \ D,
        a + b ≠ c + e ∧ (a + b) % s ^ 2 = (c + e) % s ^ 2) →
    let E := A.filter (fun a => a % 2 = 0)
    let O := A.filter (fun a => a % 2 ≠ 0)
    4 * E.card * O.card + m * r < (E.card + O.card) ^ 2 →
      2 * ((E.offDiag ∪ O.offDiag).image (fun p => (p.1 : ℤ) - p.2)).card ≤
        m ^ 2 + 2 * m * r

section Proof

private lemma mixed_card {A E O : Finset ℕ} (h : IsSidon (A : Set ℕ))
    (he : E ⊆ A) (ho : O ⊆ A) (dis : Disjoint E O) :
    ((E ×ˢ O).image (fun p => p.1 + p.2)).card = E.card * O.card := by
  rw [← card_product, card_image_of_injOn]
  intro p hp q hq eq
  obtain ⟨hp₁, hp₂⟩ := mem_product.mp hp
  obtain ⟨hq₁, hq₂⟩ := mem_product.mp hq
  rcases h _ (he hp₁) _ (he hq₁) _ (ho hp₂) _ (ho hq₂) eq with h' | h'
  · exact Prod.ext h'.1 h'.2
  · exact False.elim (disjoint_left.mp dis hp₁ (h'.1.symm ▸ hq₂))

private lemma even_card {A E O : Finset ℕ} (h : IsSidon (A : Set ℕ))
    (he : E ⊆ A) (ho : O ⊆ A) (dis : Disjoint E O) :
    ((E.offDiag ∪ O.offDiag).image (fun p => (p.1 : ℤ) - p.2)).card + (E.card + O.card) =
      E.card ^ 2 + O.card ^ 2 := by
  have sep : Disjoint E.offDiag O.offDiag := by
    exact disjoint_left.mpr fun _ hp hq =>
      disjoint_left.mp dis (mem_offDiag.mp hp).1 (mem_offDiag.mp hq).1
  have sub : E.offDiag ∪ O.offDiag ⊆ A.offDiag := by
    intro p hp
    rcases mem_union.mp hp with h' | h'
    · obtain ⟨a,b,c⟩ := mem_offDiag.mp h'
      exact mem_offDiag.mpr ⟨he a, he b, c⟩
    · obtain ⟨a,b,c⟩ := mem_offDiag.mp h'
      exact mem_offDiag.mpr ⟨ho a, ho b, c⟩
  rw [card_image_of_injOn, card_union_of_disjoint sep, offDiag_card, offDiag_card]
  · have sq (x : ℕ) : x ≤ x * x := by nlinarith
    have := sq E.card
    have := sq O.card
    rw [pow_two, pow_two]
    omega
  · intro p hp q hq eq
    obtain ⟨a,b,c⟩ := mem_offDiag.mp (sub hp)
    obtain ⟨a',b',_⟩ := mem_offDiag.mp (sub hq)
    change (p.1 : ℤ) - p.2 = (q.1 : ℤ) - q.2 at eq
    rcases h _ a _ a' _ b' _ b (by omega) with h' | h'
    · exact Prod.ext h'.1 h'.2.symm
    · exact False.elim (c h'.1)

/-- Translate any square window back to the initial segment before using minimality. -/
private lemma trim {m r : ℕ} {A : Finset ℕ} (hA : IsSidon (A : Set ℕ))
    (size : A.card = m + r)
    (first : ∀ s < m, ¬ ∃ B : Finset ℕ, B ⊆ Icc 1 (s ^ 2) ∧
      IsSidon (B : Set ℕ) ∧ s + r ≤ B.card) :
    ∀ s < m, ∀ u : ℕ,
      m - s + 1 ≤ (A.filter (fun a => a ≤ u ∨ u + s ^ 2 < a)).card := by
  intro s hs u
  let C := A.filter (fun a => a ≤ u ∨ u + s ^ 2 < a)
  let B := A \ C
  have info : ∀ a ∈ B, a ∈ A ∧ u < a ∧ a ≤ u + s ^ 2 := by
    intro a ha
    obtain ⟨ha', hn⟩ := mem_sdiff.mp ha
    simp only [C, mem_filter, ha', true_and, not_or, not_le, not_lt] at hn
    exact ⟨ha', hn⟩
  by_contra! small
  apply first s hs
  refine ⟨B.image (fun a => a - u), ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hx
    have := info a ha
    exact mem_Icc.mpr (by omega)
  · intro x hx y hy z hz w hw eq
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hx
    obtain ⟨b, hb, rfl⟩ := mem_image.mp hy
    obtain ⟨c, hc, rfl⟩ := mem_image.mp hz
    obtain ⟨e, he, rfl⟩ := mem_image.mp hw
    have i := info a ha
    have j := info b hb
    have k := info c hc
    have l := info e he
    rcases hA a i.1 b j.1 c k.1 e l.1 (by omega) with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp
  · rw [card_image_of_injOn]
    · have part : B.card + C.card = A.card := card_sdiff_add_card_eq_card (filter_subset _ _)
      change C.card < _ at small
      omega
    · intro a ha b hb eq
      have := (info a ha).2.1
      have := (info b hb).2.1
      change a - u = b - u at eq
      omega

/-- A small transversal for modular collisions would allow the remaining marks
to be folded injectively to a smaller square while preserving all pair relations. -/
private lemma fold_obstruction {m r : ℕ} {A : Finset ℕ} (hA : IsSidon (A : Set ℕ))
    (size : A.card = m + r)
    (first : ∀ s < m, ¬ ∃ B : Finset ℕ, B ⊆ Icc 1 (s ^ 2) ∧
      IsSidon (B : Set ℕ) ∧ s + r ≤ B.card) :
    ∀ s, 0 < s → s < m → ∀ D : Finset ℕ, D.card ≤ m - s →
      ∃ a ∈ A \ D, ∃ b ∈ A \ D, ∃ c ∈ A \ D, ∃ e ∈ A \ D,
        a + b ≠ c + e ∧ (a + b) % s ^ 2 = (c + e) % s ^ 2 := by
  intro s hs hsm D hd
  by_contra bad
  let B := A \ D
  let f (x : ℕ) := x % s ^ 2 + 1
  have liftSum : ∀ a ∈ B, ∀ b ∈ B, ∀ c ∈ B, ∀ e ∈ B,
      f a + f b = f c + f e → a + b = c + e := by
    intro a ha b hb c hc e he eq
    by_contra ne
    refine bad ⟨a, ha, b, hb, c, hc, e, he, ne, ?_⟩
    rw [Nat.add_mod a b, Nat.add_mod c e]
    unfold f at eq
    exact congrArg (fun x => x % s ^ 2) (show a % s ^ 2 + b % s ^ 2 =
      c % s ^ 2 + e % s ^ 2 by omega)
  have sub : B ⊆ A := sdiff_subset
  apply first s hsm
  refine ⟨B.image f, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨a, _, rfl⟩ := mem_image.mp hx
    have := Nat.mod_lt a (show 0 < s ^ 2 by positivity)
    unfold f
    exact mem_Icc.mpr ⟨Nat.succ_pos _, this⟩
  · intro x hx y hy z hz w hw eq
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hx
    obtain ⟨b, hb, rfl⟩ := mem_image.mp hy
    obtain ⟨c, hc, rfl⟩ := mem_image.mp hz
    obtain ⟨e, he, rfl⟩ := mem_image.mp hw
    have rel := liftSum a ha c hc b hb e he eq
    rcases hA a (sub ha) b (sub hb) c (sub hc) e (sub he) rel with
      ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp
  · rw [card_image_of_injOn]
    · have lower : A.card ≤ B.card + D.card := by
        have cover : A ⊆ B ∪ D := by
          intro x hx
          by_cases h : x ∈ D
          · exact mem_union_right _ h
          · exact mem_union_left _ (mem_sdiff.mpr ⟨hx, h⟩)
        exact (card_le_card cover).trans (card_union_le _ _)
      omega
    · intro a ha b hb eq
      exact Nat.add_right_cancel (liftSum a ha a ha b hb a ha (congrArg (· + f a) eq))

private lemma no_record (h₁ : H1) (h₂ : H2) (d : ℕ) (hd : 1 ≤ d) :
    ∃ R : ℕ, ∀ r n : ℕ, R ≤ r → n ≤ r ^ d →
      ¬ ∃ B : Finset ℕ, B ⊆ Icc 1 (n ^ 2) ∧ IsSidon (B : Set ℕ) ∧ n + r ≤ B.card := by
  classical
  obtain ⟨R₁, low⟩ := h₁ d hd
  obtain ⟨R₂, high⟩ := h₂ d hd
  refine ⟨max 3 (max R₁ R₂), ?_⟩
  intro r n hr hn bad
  let P (j : ℕ) := ∃ B : Finset ℕ, B ⊆ Icc 1 (j ^ 2) ∧ IsSidon (B : Set ℕ) ∧ j + r ≤ B.card
  have hex : ∃ j, P j := ⟨n, bad⟩
  let m := Nat.find hex
  have hm : m ≤ r ^ d := (Nat.find_min' hex (show P n from bad)).trans hn
  obtain ⟨B, sub, sid, large⟩ := show P m from Nat.find_spec hex
  obtain ⟨A, hAB, size⟩ := exists_subset_card_eq large
  have hA : IsSidon (A : Set ℕ) :=
    fun a ha b hb c hc e he => sid a (hAB ha) b (hAB hb) c (hAB hc) e (hAB he)
  have profile := trim hA size (fun _ hs => Nat.find_min hex hs)
  have folds := fold_obstruction hA size (fun _ hs => Nat.find_min hex hs)
  let E := A.filter (fun a => a % 2 = 0)
  let O := A.filter (fun a => a % 2 ≠ 0)
  have he : E ⊆ A := filter_subset _ _
  have ho : O ⊆ A := filter_subset _ _
  have sep : Disjoint E O := disjoint_left.mpr fun _ ha hb =>
    (mem_filter.mp hb).2 (mem_filter.mp ha).2
  have count : E.card + O.card = m + r :=
    (card_filter_add_card_filter_not (s := A) (fun a => a % 2 = 0)).trans size
  have hr3 : 3 ≤ r := by omega
  by_cases h : (E.card + O.card) ^ 2 ≤ 4 * E.card * O.card + m * r
  · have pack := low r m (by omega) hm A (hAB.trans sub) hA profile folds h
    change 4 * ((E ×ˢ O).image (fun p => p.1 + p.2)).card ≤ _ at pack
    rw [mixed_card hA he ho sep] at pack
    rw [count] at h
    nlinarith
  · have pack := high r m (by omega) hm A (hAB.trans sub) hA profile folds (lt_of_not_ge h)
    have eq := even_card hA he ho sep
    rw [count] at eq h
    change 2 * ((E.offDiag ∪ O.offDiag).image (fun p => (p.1 : ℤ) - p.2)).card ≤ _ at pack
    have sq := congrArg (fun t : ℕ => t ^ 2) count
    change (E.card + O.card) ^ 2 = (m + r) ^ 2 at sq
    nlinarith [Nat.mul_le_mul_left m hr3]

theorem main : H1 → H2 → OMA.R_Erdos30_erdos_30_R3_H1_R3.H3 := by
  intro low high η hη _
  obtain ⟨d, hd⟩ := exists_nat_gt (1 / η)
  have h₁ : 1 < η * (d : ℝ) := by rw [mul_comm]; exact (div_lt_iff₀ hη).mp hd
  have hd' : 1 ≤ d := Nat.one_le_iff_ne_zero.mpr fun h => by norm_num [h] at h₁
  obtain ⟨R, bound⟩ := no_record low high d hd'
  have growth : Tendsto (fun n : ℕ => (n : ℝ) ^ η) atTop atTop :=
    (tendsto_rpow_atTop hη).comp tendsto_natCast_atTop_atTop
  obtain ⟨K, hK⟩ := eventually_atTop.mp (growth.eventually_ge_atTop (R : ℝ))
  refine ⟨max 1 K, ?_⟩
  intro n hn
  let t := ⌊(n : ℝ) ^ η⌋₊
  have ht : R ≤ t := Nat.le_floor (hK n (by omega))
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have scale : n ≤ (t + 1) ^ d := by
    have hlt : (n : ℝ) ^ η < ↑(t + 1) := by
      push_cast
      exact Nat.lt_floor_add_one _
    have h : (n : ℝ) ≤ ((↑(t + 1) : ℝ) ^ d) := calc
      (n : ℝ) = (n : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (n : ℝ) ^ (η * (d : ℝ)) := Real.rpow_le_rpow_of_exponent_le hn' h₁.le
      _ = ((n : ℝ) ^ η) ^ d := Real.rpow_mul_natCast (by positivity) _ _
      _ ≤ _ := pow_le_pow_left₀ (by positivity) hlt.le _
    exact_mod_cast h
  have upper : Erdos30.h (n ^ 2) ≤ n + t := by
    dsimp [Erdos30.h, Finset.maxSidonSubsetCard]
    refine Finset.sup_le fun B hb => ?_
    obtain ⟨sub, sid⟩ := mem_filter.mp hb
    by_contra! bigger
    exact bound (t+1) n (by omega) scale ⟨B, mem_powerset.mp sub, sid, by omega⟩
  calc
    (Erdos30.h (n ^ 2) : ℝ) ≤ (n : ℝ) + t := by exact_mod_cast upper
    _ ≤ _ := add_le_add_right (Nat.floor_le (by positivity)) _

end Proof

end OMA.R_Erdos30_erdos_30_R3_H1_R3_H3_R1
