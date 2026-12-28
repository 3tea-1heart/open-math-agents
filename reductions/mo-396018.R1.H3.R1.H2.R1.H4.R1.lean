import OMAReductions.R_mo_396018_R1_H3_R1_H2_R1

-- Credit: @bigdegenenergy

/-!
Sub-reduction `mo-396018.R1.H3.R1.H2.R1.H4.R1` of the negative-5-set branch `H4`.
Uses left-right reversal `i ↦ 15 - i` on `Fin 16` to reduce the eight signotope patterns
of the central 4-tuple `(6, 7, 8, 9)` to four canonical representatives:
* `H1`: `0000` (`g 6 7 8 = false ∧ g 7 8 9 = false`)
* `H2`: `1111` (`g 6 7 8 = true ∧ g 7 8 9 = true`)
* `H3`: `11*0` (`g 6 7 8 = true ∧ g 6 7 9 = true ∧ g 7 8 9 = false`, covers `0*11` by reversal)
* `H4`: `1000` (`g 6 7 8 = true ∧ g 6 7 9 = false ∧ g 7 8 9 = false`, covers `0001` by reversal)
-/

namespace OMA.R_mo_396018_R1_H3_R1_H2_R1_H4_R1

private def rev (i : Fin 16) : Fin 16 := ⟨15 - i.val, by omega⟩

private def revEmb : Fin 16 ↪ Fin 16 :=
  ⟨rev, fun a b h => Fin.ext (by
    have := congrArg Fin.val h
    dsimp [rev] at this
    omega)⟩

private theorem revEmb_apply (i : Fin 16) : revEmb i = rev i := rfl

private theorem rev_lt {i j : Fin 16} (hij : i < j) : rev j < rev i := by
  rw [Fin.lt_def]; dsimp [rev]; have : i.val < j.val := hij; omega

private theorem rev_le {i j : Fin 16} (hij : i ≤ j) : rev j ≤ rev i := by
  rw [Fin.le_def]; dsimp [rev]; have : i.val ≤ j.val := hij; omega

private theorem rev_rev (i : Fin 16) : rev (rev i) = i := by
  apply Fin.ext; dsimp [rev]; omega

/-- Central packet `0000`. -/
def H1 : Prop :=
  ∀ g : Fin 16 → Fin 16 → Fin 16 → Bool,
  let packet : Prop := ∀ a b c d, a < b → b < c → c < d →
    (g a b c = g a b d ∧ g a b d = g a c d) ∨
    (g a b c = g a b d ∧ g a c d = g b c d) ∨
    (g a b d = g a c d ∧ g a c d = g b c d)
  let mono (t : Bool) (n : Nat) : Prop := ∃ S : Finset (Fin 16), S.card = n ∧
    ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a < b → b < c → g a b c = t
  let chain (S : Finset (Fin 16)) (t : Bool) : Prop :=
    ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a < b → b < c →
      (∀ x ∈ S, a < x → x < c → x = b) → g a b c = t
  let joined (n m : Nat) : Prop := ∃ lo hi : Fin 16, ∃ A B : Finset (Fin 16),
    lo < hi ∧ lo ∈ A ∧ lo ∈ B ∧ hi ∈ A ∧ hi ∈ B ∧
    (∀ x ∈ A ∪ B, lo ≤ x ∧ x ≤ hi) ∧
    chain A false ∧ chain B true ∧ A.card = n ∧ B.card = m
  packet → ¬ mono true 5 → mono false 5 → ¬ mono false 6 →
  g 6 7 8 = false → g 7 8 9 = false → joined 4 4 ∨ joined 5 3

/-- Central packet `1111`. -/
def H2 : Prop :=
  ∀ g : Fin 16 → Fin 16 → Fin 16 → Bool,
  let packet : Prop := ∀ a b c d, a < b → b < c → c < d →
    (g a b c = g a b d ∧ g a b d = g a c d) ∨
    (g a b c = g a b d ∧ g a c d = g b c d) ∨
    (g a b d = g a c d ∧ g a c d = g b c d)
  let mono (t : Bool) (n : Nat) : Prop := ∃ S : Finset (Fin 16), S.card = n ∧
    ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a < b → b < c → g a b c = t
  let chain (S : Finset (Fin 16)) (t : Bool) : Prop :=
    ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a < b → b < c →
      (∀ x ∈ S, a < x → x < c → x = b) → g a b c = t
  let joined (n m : Nat) : Prop := ∃ lo hi : Fin 16, ∃ A B : Finset (Fin 16),
    lo < hi ∧ lo ∈ A ∧ lo ∈ B ∧ hi ∈ A ∧ hi ∈ B ∧
    (∀ x ∈ A ∪ B, lo ≤ x ∧ x ≤ hi) ∧
    chain A false ∧ chain B true ∧ A.card = n ∧ B.card = m
  packet → ¬ mono true 5 → mono false 5 → ¬ mono false 6 →
  g 6 7 8 = true → g 7 8 9 = true → joined 4 4 ∨ joined 5 3

/-- Central packet `11*0` (covers `0*11` by reversal). -/
def H3 : Prop :=
  ∀ g : Fin 16 → Fin 16 → Fin 16 → Bool,
  let packet : Prop := ∀ a b c d, a < b → b < c → c < d →
    (g a b c = g a b d ∧ g a b d = g a c d) ∨
    (g a b c = g a b d ∧ g a c d = g b c d) ∨
    (g a b d = g a c d ∧ g a c d = g b c d)
  let mono (t : Bool) (n : Nat) : Prop := ∃ S : Finset (Fin 16), S.card = n ∧
    ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a < b → b < c → g a b c = t
  let chain (S : Finset (Fin 16)) (t : Bool) : Prop :=
    ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a < b → b < c →
      (∀ x ∈ S, a < x → x < c → x = b) → g a b c = t
  let joined (n m : Nat) : Prop := ∃ lo hi : Fin 16, ∃ A B : Finset (Fin 16),
    lo < hi ∧ lo ∈ A ∧ lo ∈ B ∧ hi ∈ A ∧ hi ∈ B ∧
    (∀ x ∈ A ∪ B, lo ≤ x ∧ x ≤ hi) ∧
    chain A false ∧ chain B true ∧ A.card = n ∧ B.card = m
  packet → ¬ mono true 5 → mono false 5 → ¬ mono false 6 →
  g 6 7 8 = true → g 6 7 9 = true → g 7 8 9 = false → joined 4 4 ∨ joined 5 3

/-- Central packet `1000` (covers `0001` by reversal). -/
def H4 : Prop :=
  ∀ g : Fin 16 → Fin 16 → Fin 16 → Bool,
  let packet : Prop := ∀ a b c d, a < b → b < c → c < d →
    (g a b c = g a b d ∧ g a b d = g a c d) ∨
    (g a b c = g a b d ∧ g a c d = g b c d) ∨
    (g a b d = g a c d ∧ g a c d = g b c d)
  let mono (t : Bool) (n : Nat) : Prop := ∃ S : Finset (Fin 16), S.card = n ∧
    ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a < b → b < c → g a b c = t
  let chain (S : Finset (Fin 16)) (t : Bool) : Prop :=
    ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a < b → b < c →
      (∀ x ∈ S, a < x → x < c → x = b) → g a b c = t
  let joined (n m : Nat) : Prop := ∃ lo hi : Fin 16, ∃ A B : Finset (Fin 16),
    lo < hi ∧ lo ∈ A ∧ lo ∈ B ∧ hi ∈ A ∧ hi ∈ B ∧
    (∀ x ∈ A ∪ B, lo ≤ x ∧ x ≤ hi) ∧
    chain A false ∧ chain B true ∧ A.card = n ∧ B.card = m
  packet → ¬ mono true 5 → mono false 5 → ¬ mono false 6 →
  g 6 7 8 = true → g 6 7 9 = false → g 7 8 9 = false → joined 4 4 ∨ joined 5 3

theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_396018_R1_H3_R1_H2_R1.H4 := by
  intro c1 c2 c3 c4 g
  dsimp only
  intro hp noPos hasNeg noSix
  let gr : Fin 16 → Fin 16 → Fin 16 → Bool := fun a b c => g (rev c) (rev b) (rev a)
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
  have mono_rev {t : Bool} {n : Nat} :
      (∃ S : Finset (Fin 16), S.card = n ∧ ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a < b → b < c → gr a b c = t) ↔
      (∃ S : Finset (Fin 16), S.card = n ∧ ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a < b → b < c → g a b c = t) := by
    constructor
    · rintro ⟨S, hS, hturn⟩
      refine ⟨S.map revEmb, by simpa using hS, ?_⟩
      intro a ha b hb c hc hab hbc
      obtain ⟨a', ha', rfl⟩ := Finset.mem_map.mp ha
      obtain ⟨b', hb', rfl⟩ := Finset.mem_map.mp hb
      obtain ⟨c', hc', rfl⟩ := Finset.mem_map.mp hc
      have h1 : c' < b' := by simpa [revEmb_apply, rev_rev] using rev_lt hbc
      have h2 : b' < a' := by simpa [revEmb_apply, rev_rev] using rev_lt hab
      simpa [gr, revEmb_apply, rev_rev] using hturn c' hc' b' hb' a' ha' h1 h2
    · rintro ⟨S, hS, hturn⟩
      refine ⟨S.map revEmb, by simpa using hS, ?_⟩
      intro a ha b hb c hc hab hbc
      obtain ⟨a', ha', rfl⟩ := Finset.mem_map.mp ha
      obtain ⟨b', hb', rfl⟩ := Finset.mem_map.mp hb
      obtain ⟨c', hc', rfl⟩ := Finset.mem_map.mp hc
      have h1 : c' < b' := by simpa [revEmb_apply, rev_rev] using rev_lt hbc
      have h2 : b' < a' := by simpa [revEmb_apply, rev_rev] using rev_lt hab
      simpa [gr, revEmb_apply, rev_rev] using hturn c' hc' b' hb' a' ha' h1 h2
  have unrev_joined {n m : Nat}
      (h : ∃ lo hi : Fin 16, ∃ A B : Finset (Fin 16),
        lo < hi ∧ lo ∈ A ∧ lo ∈ B ∧ hi ∈ A ∧ hi ∈ B ∧
        (∀ x ∈ A ∪ B, lo ≤ x ∧ x ≤ hi) ∧
        (∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, a < b → b < c → (∀ x ∈ A, a < x → x < c → x = b) → gr a b c = false) ∧
        (∀ a ∈ B, ∀ b ∈ B, ∀ c ∈ B, a < b → b < c → (∀ x ∈ B, a < x → x < c → x = b) → gr a b c = true) ∧
        A.card = n ∧ B.card = m) :
      ∃ lo hi : Fin 16, ∃ A B : Finset (Fin 16),
        lo < hi ∧ lo ∈ A ∧ lo ∈ B ∧ hi ∈ A ∧ hi ∈ B ∧
        (∀ x ∈ A ∪ B, lo ≤ x ∧ x ≤ hi) ∧
        (∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, a < b → b < c → (∀ x ∈ A, a < x → x < c → x = b) → g a b c = false) ∧
        (∀ a ∈ B, ∀ b ∈ B, ∀ c ∈ B, a < b → b < c → (∀ x ∈ B, a < x → x < c → x = b) → g a b c = true) ∧
        A.card = n ∧ B.card = m := by
    obtain ⟨lo, hi, A, B, ord, la, lb, ha, hb, bounds, chA, chB, cA, cB⟩ := h
    refine ⟨rev hi, rev lo, A.map revEmb, B.map revEmb, rev_lt ord,
      Finset.mem_map.mpr ⟨hi, ha, rfl⟩, Finset.mem_map.mpr ⟨hi, hb, rfl⟩,
      Finset.mem_map.mpr ⟨lo, la, rfl⟩, Finset.mem_map.mpr ⟨lo, lb, rfl⟩,
      ?_, ?_, ?_, by simpa using cA, by simpa using cB⟩
    · intro x hx
      rcases Finset.mem_union.mp hx with hxA | hxB
      · obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hxA
        have hb' := bounds y (Finset.mem_union_left _ hy)
        exact ⟨rev_le hb'.2, rev_le hb'.1⟩
      · obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hxB
        have hb' := bounds y (Finset.mem_union_right _ hy)
        exact ⟨rev_le hb'.2, rev_le hb'.1⟩
    · intro a ha' b hb' c hc' hab hbc consec
      obtain ⟨a', ha1, rfl⟩ := Finset.mem_map.mp ha'
      obtain ⟨b', hb1, rfl⟩ := Finset.mem_map.mp hb'
      obtain ⟨c', hc1, rfl⟩ := Finset.mem_map.mp hc'
      have h1 : c' < b' := by simpa [revEmb_apply, rev_rev] using rev_lt hbc
      have h2 : b' < a' := by simpa [revEmb_apply, rev_rev] using rev_lt hab
      have hcon : ∀ x ∈ A, c' < x → x < a' → x = b' := by
        intro x hx hcx hxa
        have := consec (rev x) (Finset.mem_map.mpr ⟨x, hx, rfl⟩) (rev_lt hxa) (rev_lt hcx)
        exact revEmb.injective this
      simpa [gr, revEmb_apply, rev_rev] using chA c' hc1 b' hb1 a' ha1 h1 h2 hcon
    · intro a ha' b hb' c hc' hab hbc consec
      obtain ⟨a', ha1, rfl⟩ := Finset.mem_map.mp ha'
      obtain ⟨b', hb1, rfl⟩ := Finset.mem_map.mp hb'
      obtain ⟨c', hc1, rfl⟩ := Finset.mem_map.mp hc'
      have h1 : c' < b' := by simpa [revEmb_apply, rev_rev] using rev_lt hbc
      have h2 : b' < a' := by simpa [revEmb_apply, rev_rev] using rev_lt hab
      have hcon : ∀ x ∈ B, c' < x → x < a' → x = b' := by
        intro x hx hcx hxa
        have := consec (rev x) (Finset.mem_map.mpr ⟨x, hx, rfl⟩) (rev_lt hxa) (rev_lt hcx)
        exact revEmb.injective this
      simpa [gr, revEmb_apply, rev_rev] using chB c' hc1 b' hb1 a' ha1 h1 h2 hcon
  cases h678 : g 6 7 8 <;> cases h789 : g 7 8 9
  · exact c1 g hp noPos hasNeg noSix h678 h789
  · have hr678 : gr 6 7 8 = true := by simpa [gr, rev] using h789
    have hr789 : gr 7 8 9 = false := by simpa [gr, rev] using h678
    have hnoPosR : ¬ ∃ S : Finset (Fin 16), S.card = 5 ∧ ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a < b → b < c → gr a b c = true :=
      fun h => noPos (mono_rev.mp h)
    have hhasNegR : ∃ S : Finset (Fin 16), S.card = 5 ∧ ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a < b → b < c → gr a b c = false :=
      mono_rev.mpr hasNeg
    have hnoSixR : ¬ ∃ S : Finset (Fin 16), S.card = 6 ∧ ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a < b → b < c → gr a b c = false :=
      fun h => noSix (mono_rev.mp h)
    cases hr679 : gr 6 7 9
    · exact (c4 gr hpr hnoPosR hhasNegR hnoSixR hr678 hr679 hr789).elim
        (Or.inl ∘ unrev_joined) (Or.inr ∘ unrev_joined)
    · exact (c3 gr hpr hnoPosR hhasNegR hnoSixR hr678 hr679 hr789).elim
        (Or.inl ∘ unrev_joined) (Or.inr ∘ unrev_joined)
  · cases h679 : g 6 7 9
    · exact c4 g hp noPos hasNeg noSix h678 h679 h789
    · exact c3 g hp noPos hasNeg noSix h678 h679 h789
  · exact c2 g hp noPos hasNeg noSix h678 h789

end OMA.R_mo_396018_R1_H3_R1_H2_R1_H4_R1
