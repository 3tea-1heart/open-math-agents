import OMAReductions.R_oeis_a324250_R1_H2_R1_H2_R1

open OMA.S_oeis_a324250

private def markoffSet : Finset (ℕ × ℕ × ℕ) :=
  {(1, 1, 1), (1, 1, 2), (1, 2, 5), (1, 5, 13), (1, 13, 34),
   (1, 34, 89), (1, 89, 233), (2, 5, 29), (2, 29, 169),
   (5, 13, 194), (5, 29, 433)}

private lemma markoff_step1 {x y b c : ℕ} (hmem : (x, y, b) ∈ markoffSet) (hc : c ≤ 600)
    (h : x + c = 3 * y * b) : (y, b, c) ∈ markoffSet := by
  have hceq : c = 3 * y * b - x := by omega
  subst hceq
  simp only [markoffSet, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hmem
  rcases hmem with
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
    first | decide | omega

private lemma markoff_step2 {x y b c : ℕ} (hmem : (x, y, b) ∈ markoffSet) (hc : c ≤ 600)
    (h : y + c = 3 * x * b) : (x, b, c) ∈ markoffSet := by
  have hceq : c = 3 * x * b - y := by omega
  subst hceq
  simp only [markoffSet, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hmem
  rcases hmem with
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
    first | decide | omega

private lemma markoff_classify :
    ∀ c a b : ℕ, 0 < a → a ≤ b → b ≤ c → c ≤ 600 →
      a ^ 2 + b ^ 2 + c ^ 2 = 3 * a * b * c → (a, b, c) ∈ markoffSet := by
  intro c
  induction c using Nat.strongRecOn with
  | ind c ih =>
    intro a b ha hab hbc hc heq
    by_cases hbeq : b = c
    · subst hbeq
      have ha1 : a = 1 := by nlinarith
      subst ha1
      have hb1 : b = 1 := by nlinarith
      subst hb1
      decide
    · have hblt : b < c := lt_of_le_of_ne hbc hbeq
      have hlt : c < 3 * a * b := by nlinarith
      set z : ℕ := 3 * a * b - c with hz_def
      have hzc : z + c = 3 * a * b := Nat.sub_add_cancel (le_of_lt hlt)
      have hzpos : 0 < z := by omega
      have hzeq : a ^ 2 + b ^ 2 + z ^ 2 = 3 * a * b * z := by
        zify at heq hzc ⊢
        nlinarith
      have hzle : z ≤ b := by
        have h1 : ((c : ℤ) - (b : ℤ)) * ((b : ℤ) - (z : ℤ)) =
            (3 * (a : ℤ) - 2) * (b : ℤ) ^ 2 - (a : ℤ) ^ 2 := by
          zify at heq hzc
          nlinarith
        have h2 : (0 : ℤ) ≤ (3 * (a : ℤ) - 2) * (b : ℤ) ^ 2 - (a : ℤ) ^ 2 := by
          have : (1 : ℤ) ≤ (a : ℤ) := by omega
          have : (a : ℤ) ≤ (b : ℤ) := by omega
          nlinarith
        have h3 : (0 : ℤ) < (c : ℤ) - (b : ℤ) := by omega
        have h4 : (0 : ℤ) ≤ (b : ℤ) - (z : ℤ) := by nlinarith
        omega
      by_cases hza : z ≤ a
      · have hmem := ih b hblt z a hzpos hza hab (by omega) (by linarith)
        exact markoff_step1 hmem hc hzc
      · have haz : a ≤ z := by omega
        have hmem := ih b hblt a z ha haz hzle (by omega) (by linarith)
        exact markoff_step2 hmem hc hzc

theorem OMA.solution : OMA.R_oeis_a324250_R1_H2_R1_H2_R1.H1 := by
  intro m hlo hhi _ _ _ p q hp hq
  obtain ⟨hp1, hp12, hp2m, hFp⟩ := hp
  obtain ⟨hq1, hq12, hq2m, hFq⟩ := hq
  have heqp : p.1 ^ 2 + p.2 ^ 2 + m ^ 2 = 3 * p.1 * p.2 * m := by
    unfold F at hFp; zify; linarith
  have heqq : q.1 ^ 2 + q.2 ^ 2 + m ^ 2 = 3 * q.1 * q.2 * m := by
    unfold F at hFq; zify; linarith
  have hmp := markoff_classify m p.1 p.2 hp1 (le_of_lt hp12) (le_of_lt hp2m) hhi heqp
  have hmq := markoff_classify m q.1 q.2 hq1 (le_of_lt hq12) (le_of_lt hq2m) hhi heqq
  simp only [markoffSet, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hmp hmq
  have hp5 : p = (5, 29) := by
    rcases p with ⟨x, y⟩
    rcases hmp with
      ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ |
      ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ |
      ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨h1, h2, _⟩ <;> first | omega | (ext <;> omega)
  have hq5 : q = (5, 29) := by
    rcases q with ⟨x, y⟩
    rcases hmq with
      ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ |
      ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ |
      ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨h1, h2, _⟩ <;> first | omega | (ext <;> omega)
  rw [hp5, hq5]
