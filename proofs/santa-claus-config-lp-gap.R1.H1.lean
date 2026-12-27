import OMAReductions.R_santa_claus_config_lp_gap_R1

-- Step santa-claus-config-lp-gap.R1.H1: hypothesis H1 of reduction santa-claus-config-lp-gap.R1
-- Credit: @amp2600
-- H1 := ∀ (n : ℕ) (D : Finset (Fin n → ℤ)),     (∀ a ∈ D, ∀ j, -2 ≤ a j ∧ a j ≤ 1) →     (∀ L : List (Fin n → ℤ), L ≠ [] → L.length ≤ 3 ^ (2 ^ n - 1) →       (∀ a ∈ L, a ∈ D) → ∃ j, 0 < L.sum j) →     ∃ w : Fin n → ℝ, (∀ j, 0 ≤ w j) ∧ ∀ a ∈ D, 0 < ∑ j, (a j : ℝ) * w j

open Finset
namespace PriceBound
variable {n : ℕ}
private abbrev Vec (m : ℕ) := Fin m → ℤ
private lemma separate {α : Type} (s : Finset α) (a b : α → ℝ)
    (hn : ∀ y ∈ s, a y ≤ 0 → 0 < b y)
    (hp : ∀ x ∈ s, 0 < a x → ∀ y ∈ s, a y < 0 → 0 < -a y * b x + a x * b y) :
    ∃ t : ℝ, 0 ≤ t ∧ ∀ x ∈ s, 0 < b x + a x * t := by
  classical
  let f := fun x => -b x / a x
  let P := insert (0 : ℝ) ((s.filter (fun x => 0 < a x)).image f)
  obtain ⟨u, hu, hum⟩ := exists_max_image P id ⟨0, mem_insert_self ..⟩
  have hu0 : 0 ≤ u := hum 0 (mem_insert_self ..)
  have sep : ∀ y ∈ s, a y < 0 → u < f y := by
    intro y hy hy'
    apply (lt_div_iff_of_neg hy').2
    rcases mem_insert.mp hu with rfl | hu
    · linarith [hn y hy hy'.le]
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hu
    obtain ⟨hx, hx'⟩ := mem_filter.mp hx
    dsimp [f]
    rw [div_mul_eq_mul_div]
    apply (lt_div_iff₀ hx').2
    linarith [hp x hx hx' y hy hy']
  obtain ⟨t, ht, ht'⟩ : ∃ t, u < t ∧ ∀ y ∈ s, a y < 0 → t < f y := by
    by_cases h : (s.filter (fun x => a x < 0)).Nonempty
    · obtain ⟨y, hy, hym⟩ := exists_min_image _ f h
      obtain ⟨hy, hy'⟩ := mem_filter.mp hy
      refine ⟨(u + f y)/2, by linarith [sep y hy hy'], ?_⟩
      intro z hz hz'
      linarith [sep y hy hy', hym z (mem_filter.mpr ⟨hz,hz'⟩)]
    · exact ⟨u+1, by linarith, fun y hy hy' => (h ⟨y, mem_filter.mpr ⟨hy,hy'⟩⟩).elim⟩
  refine ⟨t, hu0.trans ht.le, ?_⟩
  intro x hx
  rcases lt_trichotomy (a x) 0 with h | h | h
  · linarith [(lt_div_iff_of_neg h).1 (ht' x hx h)]
  · rw [h, zero_mul, add_zero]
    exact hn x hx h.le
  · have hx' : f x ≤ u := hum _ (mem_insert_of_mem (mem_image.mpr ⟨x, mem_filter.mpr ⟨hx,h⟩,rfl⟩))
    linarith [(div_lt_iff₀ h).1 (hx'.trans_lt ht)]

private def cap (k : ℕ) : ℕ := 3 ^ (2 ^ k - 1 : ℕ)

private lemma cap_next (k : ℕ) : cap (k+1) = 2 * cap k * cap k + cap k * cap k := by
  unfold cap
  have hp : 0 < 2^k := by positivity
  rw [show 2^(k+1)-1 = (2^k-1) + (2^k-1) + 1 by rw [pow_succ]; omega,
      pow_succ, pow_add]
  ring

private def Valid (D : Finset (Vec n)) (S : Finset (Fin n)) (L : List (Vec n)) : Prop :=
  L ≠ [] ∧ L.length ≤ cap S.card ∧ (∀ a ∈ L, a ∈ D) ∧ ∀ j ∈ S, L.sum j ≤ 0

private lemma enumLists (D : Finset (Vec n)) (k : ℕ) :
    ∃ F : Finset (List (Vec n)), ∀ L : List (Vec n), L.length ≤ k → (∀ a ∈ L, a ∈ D) → L ∈ F := by
  classical
  induction k with
  | zero =>
    refine ⟨{[]}, fun L h _ => ?_⟩
    simpa using h
  | succ k ih =>
    obtain ⟨F,h⟩ := ih
    refine ⟨insert [] ((D ×ˢ F).image (fun p => p.1 :: p.2)), ?_⟩
    rintro (_ | ⟨a,L⟩) hl hd
    · exact mem_insert_self ..
    · exact mem_insert_of_mem (mem_image.mpr ⟨(a,L), mem_product.mpr
        ⟨hd a (by simp), h L (by simpa using hl) (fun b hb => hd b (by simp [hb]))⟩,rfl⟩)

private lemma sumBounds {D : Finset (Vec n)}
    (hd : ∀ a ∈ D, ∀ j, -2 ≤ a j ∧ a j ≤ 1)
    (L : List (Vec n)) (hl : ∀ a ∈ L, a ∈ D) (j : Fin n) :
    -2 * (L.length : ℤ) ≤ L.sum j ∧ L.sum j ≤ L.length := by
  induction L with
  | nil => simp
  | cons a L ih =>
    have hh := hd a (hl a (by simp)) j
    have hi := ih (fun b hb => hl b (by simp [hb]))
    simp only [List.length_cons, List.sum_cons, Pi.add_apply, Nat.cast_add, Nat.cast_one]
    omega

private def copies (k : ℕ) (L : List (Vec n)) := (List.replicate k L).flatten

private lemma joinRows (p q : ℕ) (L M : List (Vec n)) (j : Fin n) :
    (copies p L ++ copies q M).sum j = (p:ℤ) * L.sum j + (q:ℤ) * M.sum j := by
  simp [copies, List.sum_flatten, List.sum_replicate, nsmul_eq_mul]

private lemma copies_length (p : ℕ) (L : List (Vec n)) :
    (copies p L).length = p * L.length := by
  simp [copies, List.length_flatten, List.sum_replicate]

private lemma copies_mem (p : ℕ) (L : List (Vec n)) (a : Vec n) (ha : a ∈ copies p L) : a ∈ L := by
  obtain ⟨M,hm,h⟩ := List.mem_flatten.mp ha
  rwa [(List.mem_replicate.mp hm).2] at h

private lemma combine {D : Finset (Vec n)} {S : Finset (Fin n)}
    (hd : ∀ a ∈ D, ∀ j, -2 ≤ a j ∧ a j ≤ 1) {i : Fin n} (hi : i ∉ S)
    {L M : List (Vec n)} (hL : Valid D S L) (hM : Valid D S M)
    (hl : 0 < L.sum i) (hm : M.sum i < 0) :
    ∃ K, Valid D (insert i S) K ∧
      ∀ j, K.sum j = - M.sum i * L.sum j + L.sum i * M.sum j := by
  let p := (- M.sum i).toNat
  let q := (L.sum i).toNat
  let K := copies p L ++ copies q M
  have hp : (p:ℤ) = - M.sum i := Int.toNat_of_nonneg (by omega)
  have hq : (q:ℤ) = L.sum i := Int.toNat_of_nonneg hl.le
  have hlen : K.length = p * L.length + q * M.length := by
    unfold K
    rw [List.length_append, copies_length, copies_length]
  have he : ∀ j, K.sum j = -M.sum i * L.sum j + L.sum i * M.sum j := by
    intro j
    unfold K
    rw [joinRows, hp, hq]
  refine ⟨K, ⟨?_, ?_, ?_, ?_⟩, he⟩
  · have h₁ : 0 < p := by omega
    have h₂ := Nat.mul_pos h₁ (List.length_pos_iff.mpr hL.1)
    exact List.length_pos_iff.mp (by omega)
  · rw [hlen, card_insert_of_notMem hi, cap_next]
    have h₁ := (sumBounds hd M hM.2.2.1 i).1
    have h₂ := (sumBounds hd L hL.2.2.1 i).2
    have h₃ := hL.2.1
    have h₄ := hM.2.1
    exact Nat.add_le_add (Nat.mul_le_mul (by omega) h₃) (Nat.mul_le_mul (by omega) h₄)
  · intro a ha
    rcases List.mem_append.mp ha with h | h
    · exact hL.2.2.1 a (copies_mem p L a h)
    · exact hM.2.2.1 a (copies_mem q M a h)
  · intro j hj
    rw [he]
    rcases mem_insert.mp hj with rfl | hj
    · linarith
    exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos (neg_nonneg.mpr hm.le) (hL.2.2.2 j hj))
      (mul_nonpos_of_nonneg_of_nonpos hl.le (hM.2.2.2 j hj))

private noncomputable def bill (w : Fin n → ℝ) (L : List (Vec n)) : ℝ :=
  ∑ j, (L.sum j : ℝ) * w j

private lemma restore {D : Finset (Vec n)} {S : Finset (Fin n)}
    (hd : ∀ a ∈ D, ∀ j, -2 ≤ a j ∧ a j ≤ 1) {i : Fin n} (hi : i ∉ S)
    (w : Fin n → ℝ) (hw : ∀ j, 0 ≤ w j)
    (h : ∀ L, Valid D (insert i S) L → 0 < bill w L) :
    ∃ v : Fin n → ℝ, (∀ j, 0 ≤ v j) ∧ ∀ L, Valid D S L → 0 < bill v L := by
  classical
  obtain ⟨F,hF⟩ := enumLists D (cap S.card)
  let s := F.filter (Valid D S)
  have hs : ∀ L, L ∈ s ↔ Valid D S L := fun L =>
    ⟨fun hl => (mem_filter.mp hl).2, fun hl => mem_filter.mpr ⟨hF L hl.2.1 hl.2.2.1, hl⟩⟩
  obtain ⟨t, ht, ht'⟩ := separate s (fun L => (L.sum i : ℝ)) (bill w) (by
    intro L hL hi'
    have hl := (hs L).mp hL
    refine h L ⟨hl.1, ?_, hl.2.2.1, ?_⟩
    · rw [card_insert_of_notMem hi, cap_next]
      have hb : 0 < cap S.card := by unfold cap; positivity
      exact hl.2.1.trans ((Nat.le_mul_of_pos_right _ hb).trans (Nat.le_add_left _ _))
    · intro j hj
      rcases mem_insert.mp hj with rfl | hj
      · exact Int.cast_nonpos.mp hi'
      exact hl.2.2.2 j hj) (by
    intro L hL hl M hM hm
    obtain ⟨K, hk, he⟩ := combine hd hi ((hs L).mp hL) ((hs M).mp hM)
      (Int.cast_pos.mp hl) (Int.cast_lt_zero.mp hm)
    have heq : bill w K = -(M.sum i : ℝ) * bill w L + (L.sum i : ℝ) * bill w M := by
      unfold bill
      rw [mul_sum, mul_sum, ← sum_add_distrib]
      refine sum_congr rfl ?_
      intro j _
      rw [he]
      push_cast
      ring
    exact heq ▸ h K hk)
  refine ⟨fun j => w j + if j = i then t else 0, ?_, ?_⟩
  · intro j
    exact add_nonneg (hw j) (by split <;> simp [ht])
  · intro L hL
    have H := ht' L ((hs L).mpr hL)
    simpa [bill, mul_add, sum_add_distrib, mul_ite] using H

private lemma price (D : Finset (Vec n)) (hd : ∀ a ∈ D, ∀ j, -2 ≤ a j ∧ a j ≤ 1)
    (hh : ∀ L : List (Vec n), L ≠ [] → L.length ≤ cap n →
      (∀ a ∈ L, a ∈ D) → ∃ j, 0 < L.sum j)
    (k : ℕ) (S : Finset (Fin n)) (hk : S.card + k = n) :
    ∃ w : Fin n → ℝ, (∀ j, 0 ≤ w j) ∧ ∀ L, Valid D S L → 0 < bill w L := by
  induction k generalizing S with
  | zero =>
    have hc : S.card = n := by omega
    have hs : S = univ := (card_eq_iff_eq_univ _).mp (by simpa using hc)
    refine ⟨fun _ => 0, fun _ => le_rfl, ?_⟩
    intro L hl
    obtain ⟨j,hj⟩ := hh L hl.1 (hl.2.1.trans (le_of_eq (congrArg cap hc))) hl.2.2.1
    exact (hj.not_ge (hl.2.2.2 j (by simp [hs]))).elim
  | succ k ih =>
    obtain ⟨i,hi⟩ : ∃ i, i ∉ S := by
      by_contra h
      have hs : S = univ := by
        ext j
        simp only [mem_univ, iff_true]
        exact Classical.byContradiction (fun hj => h ⟨j,hj⟩)
      rw [hs, card_univ, Fintype.card_fin] at hk
      omega
    obtain ⟨w,hw,h⟩ := ih (insert i S) (by rw [card_insert_of_notMem hi]; omega)
    exact restore hd hi w hw h

end PriceBound
open PriceBound

theorem OMA.solution : OMA.R_santa_claus_config_lp_gap_R1.H1 := by
  intro n D hd hh
  obtain ⟨w,hw,h⟩ := price D hd hh n ∅ (by simp)
  refine ⟨w, hw, fun a ha => ?_⟩
  have hl : Valid D ∅ [a] := by simp [Valid, cap, ha]
  simpa [bill] using h [a] hl
