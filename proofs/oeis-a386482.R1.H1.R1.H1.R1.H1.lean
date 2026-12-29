import OMAReductions.R_oeis_a386482_R1_H1_R1_H1_R1
-- Credit: @Zac0dev

open OMA.S_oeis_a386482

namespace A386482

/- Bit k of used records whether k has already appeared. -/
def eligible (used p k : ℕ) : Bool :=
  decide (used.testBit k ≠ true ∧ 1 < Nat.gcd k p)

/- For a downward step only the gap above x matters. For an upward step
   every positive number below x must be ruled out, including the used p. -/
def checkStep (used p x : ℕ) : Bool :=
  let lo := if x < p then x + 1 else 1
  decide (0 < x ∧ x ≠ p) && eligible used p x &&
    (List.range' lo (max p x - lo)).all (fun k => !eligible used p k)

def checkChain (used p : ℕ) : List ℕ → Bool
  | [] => true
  | x :: xs => checkStep used p x && checkChain (used ||| 2 ^ x) x xs

def Records (used : ℕ) (L : List ℕ) : Prop :=
  ∀ k, used.testBit k = true ↔ k ∈ L

theorem Records.append {used : ℕ} {L : List ℕ} (h : Records used L) (x : ℕ) :
    Records (used ||| 2 ^ x) (L ++ [x]) := by
  intro k
  simp [Nat.testBit_two_pow, h k, eq_comm (a := x)]

theorem step_sound {used x : ℕ} {L : List ℕ} (h : Records used L)
    (step : checkStep used (L.getLastD 0) x = true) :
    OMA.S_oeis_a386482.next L = x := by
  let p := L.getLastD 0
  have good (k : ℕ) : eligible used p k = true ↔ k ∉ L ∧ 1 < Nat.gcd k p := by
    simp only [eligible, decide_eq_true_eq, Ne, h k]
  change checkStep used p x = true at step
  simp only [checkStep, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at step
  obtain ⟨⟨⟨hx, hne⟩, he⟩, gap⟩ := step
  have hxgood := (good x).mp he
  have ruleOut (k : ℕ) (hk : k ∉ L ∧ 1 < Nat.gcd k p)
      (hl : (if x < p then x + 1 else 1) ≤ k) (hu : k < max p x) : False := by
    have hg := gap k (List.mem_range'_1.mpr ⟨hl, by omega⟩)
    simp [(good k).mpr hk] at hg
  have mem (k : ℕ) : k ∈ below L ↔ k < p ∧ 0 < k ∧ k ∉ L ∧ 1 < Nat.gcd k p := by
    simp [below, p]
  unfold OMA.S_oeis_a386482.next
  by_cases hlt : x < p
  · have hmem := (mem x).mpr ⟨hlt, hx, hxgood⟩
    rw [if_pos (show (below L).Nonempty from ⟨x, hmem⟩)]
    apply le_antisymm _ (Finset.le_sup (f := id) hmem)
    refine Finset.sup_le fun k hk => ?_
    obtain ⟨hkp, _, hgood⟩ := (mem k).mp hk
    change k ≤ x
    by_contra! hgt
    exact ruleOut k hgood (by rw [if_pos hlt]; omega) (by omega)
  · have empty : ¬ (below L).Nonempty := by
      rintro ⟨k, hk⟩
      obtain ⟨hkp, hkpos, hgood⟩ := (mem k).mp hk
      exact ruleOut k hgood (by rw [if_neg hlt]; omega) (by omega)
    rw [if_neg empty]
    let S := {k : ℕ | p < k ∧ k ∉ L ∧ 1 < Nat.gcd k p}
    have hxS : x ∈ S := ⟨by omega, hxgood⟩
    change sInf S = x
    apply le_antisymm (Nat.sInf_le hxS)
    obtain ⟨hp, hs⟩ := Nat.sInf_mem (show S.Nonempty from ⟨x, hxS⟩)
    by_contra! hsmall
    exact ruleOut (sInf S) hs (by rw [if_neg hlt]; omega) (by omega)

theorem terms_length (n : ℕ) : (terms n).length = n + 2 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [terms, ih]

theorem a_next (n : ℕ) : a (n + 3) = OMA.S_oeis_a386482.next (terms n) := by
  change (terms (n + 2)).getD (n + 2) 0 = _
  rw [List.getD_eq_getElem?_getD, terms, List.getElem?_append_left (by
    rw [terms_length]; omega), terms, List.getElem?_append_right (by rw [terms_length])]
  simp [terms_length]

theorem chain_sound {xs : List ℕ} {n used : ℕ} (h : Records used (terms n))
    (hc : checkChain used ((terms n).getLastD 0) xs = true) :
    ∀ k ∈ xs, ∃ i : ℕ, 1 ≤ i ∧ a i = k := by
  induction xs generalizing n used with
  | nil => simp
  | cons x xs ih =>
    rw [checkChain, Bool.and_eq_true] at hc
    have hx := step_sound h hc.1
    intro k hk
    rcases List.mem_cons.mp hk with rfl | hk
    · exact ⟨n + 3, by omega, (a_next n).trans hx⟩
    · have ht : terms (n + 1) = terms n ++ [x] := by rw [terms, hx]
      refine ih (n := n + 1) (used := used ||| 2 ^ x) ?_ ?_ k hk
      · rw [ht]
        exact h.append x
      · rw [ht, List.getLastD_concat]
        exact hc.2

/- Entries 3 through 177. -/
def entries : List ℕ :=
  [4, 6, 3, 9, 12, 10, 8, 14, 7, 21, 18, 16, 20, 15, 5,
   25, 30, 28, 26, 24, 22, 11, 33, 27, 36, 34, 32, 38, 19, 57,
   54, 52, 50, 48, 46, 44, 42, 40, 35, 45, 39, 13, 65, 60, 58,
   56, 49, 63, 51, 17, 68, 66, 64, 62, 31, 93, 90, 88, 86, 84,
   82, 80, 78, 76, 74, 72, 70, 55, 75, 69, 23, 92, 94, 47, 141,
   138, 136, 134, 132, 130, 128, 126, 124, 122, 120, 118, 116, 114, 112, 110,
   108, 106, 104, 102, 100, 98, 96, 87, 81, 99, 77, 91, 105, 95, 85,
   115, 125, 135, 129, 123, 117, 111, 37, 148, 146, 144, 142, 140, 133, 119,
   147, 150, 145, 29, 174, 172, 170, 168, 166, 164, 162, 160, 158, 156, 154,
   152, 171, 165, 159, 153, 177, 59, 236, 234, 232, 230, 228, 226, 224, 222,
   220, 218, 216, 214, 212, 210, 208, 206, 204, 202, 200, 198, 196, 194, 192,
   190, 188, 186, 184, 182, 180, 178, 176, 143, 121]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem checked : checkChain 6 2 entries = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem covers : ∀ k : Fin 151, k.val % 2 = 1 → 1 < k.val → ¬ k.val.Prime →
    entries.contains k.val = true := by
  decide +kernel

end A386482

open A386482

theorem OMA.solution : OMA.R_oeis_a386482_R1_H1_R1_H1_R1.H1 := by
  intro k hle hodd hgt hcomp
  have h0 : Records 0 [] := by intro i; simp
  have h : Records 6 (terms 0) := (h0.append 1).append 2
  exact chain_sound h (xs := entries) checked k (List.contains_iff_mem.mp
    (covers ⟨k, by omega⟩ (Nat.odd_iff.mp hodd) hgt hcomp))
