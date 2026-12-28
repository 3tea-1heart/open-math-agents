import OMAReductions.R_oeis_a084617_R2_H1_R1
import Mathlib

-- Credit: @Jane-zhou-code (Astra with Jane Zhou).
-- The discretized square-packing target is due to the authors of #384380.
namespace OMA.R_oeis_a084617_R2_H1_R1_H1_R1

private theorem diagonal_bounds (a b c d : ℕ)
    (hx : a / 33 = b / 33) (hy : c / 32 = d / 32)
    (hs : 1600 < (a - b + (b - a) + 1)^2 + (c - d + (d - c) + 1)^2) :
    25 ≤ a - b + (b - a) + 1 ∧ 23 ≤ c - d + (d - c) + 1 := by
  have ax : a - b + (b - a) + 1 ≤ 33 := by omega
  have ay : c - d + (d - c) + 1 ≤ 32 := by omega
  constructor
  · by_contra! ht
    have hu := Nat.pow_le_pow_left (show a - b + (b - a) + 1 ≤ 24 by omega) 2
    have hv := Nat.pow_le_pow_left ay 2
    omega
  · by_contra! ht
    have hu := Nat.pow_le_pow_left ax 2
    have hv := Nat.pow_le_pow_left (show c - d + (d - c) + 1 ≤ 22 by omega) 2
    omega

private theorem thinCollision (f : Fin 26 → Fin 5 × Fin 5) :
    ∃ i j : Fin 26, i < j ∧ f i = f j := by
  by_contra h
  have hf : Function.Injective f := by
    intro i j he
    by_contra hn
    rcases lt_or_gt_of_ne hn with hij | hji
    · exact h ⟨i, j, hij, he⟩
    · exact h ⟨j, i, hji, he.symm⟩
  have hcard := Fintype.card_le_of_injective f hf
  norm_num [Fintype.card_prod] at hcard

private theorem thinNarrowX (x : Fin 26 → Fin 161) (y : Fin 26 → Fin 160)
    (hx : ∀ i, (x i).val < 120) :
    ∃ i j : Fin 26, i < j ∧
      ((x i).val - (x j).val + ((x j).val - (x i).val) + 1)^2 +
      ((y j).val - (y i).val + 1)^2 ≤ 40^2 := by
  let f (i : Fin 26) : Fin 5 × Fin 5 :=
    (⟨(x i).val / 24, by have hi := hx i; omega⟩,
     ⟨(y i).val / 32, by have hi := (y i).isLt; omega⟩)
  obtain ⟨i, j, hij, he⟩ := thinCollision f
  have he₁ : (x i).val / 24 = (x j).val / 24 :=
    congrArg (fun p : Fin 5 × Fin 5 => p.1.val) he
  have he₂ : (y i).val / 32 = (y j).val / 32 :=
    congrArg (fun p : Fin 5 × Fin 5 => p.2.val) he
  have hd₁ : (x i).val - (x j).val + ((x j).val - (x i).val) + 1 ≤ 24 := by omega
  have hd₂ : (y j).val - (y i).val + 1 ≤ 32 := by omega
  refine ⟨i, j, hij, ?_⟩
  calc
    _ ≤ 24^2 + 32^2 := Nat.add_le_add (Nat.pow_le_pow_left hd₁ 2) (Nat.pow_le_pow_left hd₂ 2)
    _ ≤ 40^2 := by decide

private theorem thinNarrowY (x : Fin 26 → Fin 161) (y : Fin 26 → Fin 160)
    (lo : ℕ) (hy : ∀ i, lo ≤ (y i).val ∧ (y i).val < lo + 110) :
    ∃ i j : Fin 26, i < j ∧
      ((x i).val - (x j).val + ((x j).val - (x i).val) + 1)^2 +
      ((y j).val - (y i).val + 1)^2 ≤ 40^2 := by
  let f (i : Fin 26) : Fin 5 × Fin 5 :=
    (⟨(x i).val / 33, by have hi := (x i).isLt; omega⟩,
     ⟨((y i).val - lo) / 22, by obtain ⟨hl, hu⟩ := hy i; omega⟩)
  obtain ⟨i, j, hij, he⟩ := thinCollision f
  have he₁ : (x i).val / 33 = (x j).val / 33 :=
    congrArg (fun p : Fin 5 × Fin 5 => p.1.val) he
  have he₂ : ((y i).val - lo) / 22 = ((y j).val - lo) / 22 :=
    congrArg (fun p : Fin 5 × Fin 5 => p.2.val) he
  obtain ⟨hli, hui⟩ := hy i
  obtain ⟨hlj, huj⟩ := hy j
  have hd₁ : (x i).val - (x j).val + ((x j).val - (x i).val) + 1 ≤ 33 := by omega
  have hd₂ : (y j).val - (y i).val + 1 ≤ 22 := by omega
  refine ⟨i, j, hij, ?_⟩
  calc
    _ ≤ 33^2 + 22^2 := Nat.add_le_add (Nat.pow_le_pow_left hd₁ 2) (Nat.pow_le_pow_left hd₂ 2)
    _ ≤ 40^2 := by decide

def H1 : Prop :=
  let width (a b : ℕ) := a - b + (b-a) + 1
  let crowded (s : Finset (Fin 161 × Fin 160)) := ∀ p ∈ s, ∀ q ∈ s, p ≠ q →
    1600 < (width p.1.val q.1.val)^2 + (width p.2.val q.2.val)^2
  let wide (s : Finset (Fin 161 × Fin 160)) :=
    (∃ p ∈ s, 120 ≤ p.1.val) ∧ (∀ t : ℕ, ¬ ∀ p ∈ s, t ≤ p.2.val ∧ p.2.val < t + 110)
  let diagonal (s : Finset (Fin 161 × Fin 160)) :=
    ∀ p ∈ s, ∀ q ∈ s, p ≠ q → p.1.val / 33 = q.1.val / 33 → p.2.val / 32 = q.2.val / 32 →
      25 ≤ width p.1.val q.1.val ∧ 23 ≤ width p.2.val q.2.val
  let hitsAll (s : Finset (Fin 161 × Fin 160)) :=
    ∀ a b : Fin 5, ∃ p ∈ s, p.1.val / 33 = a.val ∧ p.2.val / 32 = b.val
  let candidate (s : Finset (Fin 161 × Fin 160)) :=
    s.card = 26 ∧ (∃ p ∈ s, p.1.val = 0) ∧ wide s ∧ diagonal s
  ∀ s, candidate s → hitsAll s → ¬ crowded s

def H2 : Prop :=
  let width (a b : ℕ) := a - b + (b-a) + 1
  let crowded (s : Finset (Fin 161 × Fin 160)) := ∀ p ∈ s, ∀ q ∈ s, p ≠ q →
    1600 < (width p.1.val q.1.val)^2 + (width p.2.val q.2.val)^2
  let wide (s : Finset (Fin 161 × Fin 160)) :=
    (∃ p ∈ s, 120 ≤ p.1.val) ∧ (∀ t : ℕ, ¬ ∀ p ∈ s, t ≤ p.2.val ∧ p.2.val < t + 110)
  let diagonal (s : Finset (Fin 161 × Fin 160)) :=
    ∀ p ∈ s, ∀ q ∈ s, p ≠ q → p.1.val / 33 = q.1.val / 33 → p.2.val / 32 = q.2.val / 32 →
      25 ≤ width p.1.val q.1.val ∧ 23 ≤ width p.2.val q.2.val
  let hitsAll (s : Finset (Fin 161 × Fin 160)) :=
    ∀ a b : Fin 5, ∃ p ∈ s, p.1.val / 33 = a.val ∧ p.2.val / 32 = b.val
  let candidate (s : Finset (Fin 161 × Fin 160)) :=
    s.card = 26 ∧ (∃ p ∈ s, p.1.val = 0) ∧ wide s ∧ diagonal s
  ∀ s, candidate s → ¬ hitsAll s → ¬ crowded s

theorem main : H1 → H2 → OMA.R_oeis_a084617_R2_H1_R1.H1 := by
  classical
  intro full vacant
  let width (a b : ℕ) := a - b + (b-a) + 1
  let crowded (s : Finset (Fin 161 × Fin 160)) := ∀ p ∈ s, ∀ q ∈ s, p ≠ q →
    1600 < (width p.1.val q.1.val)^2 + (width p.2.val q.2.val)^2
  let wide (s : Finset (Fin 161 × Fin 160)) :=
    (∃ p ∈ s, 120 ≤ p.1.val) ∧ (∀ t : ℕ, ¬ ∀ p ∈ s, t ≤ p.2.val ∧ p.2.val < t + 110)
  let diagonal (s : Finset (Fin 161 × Fin 160)) :=
    ∀ p ∈ s, ∀ q ∈ s, p ≠ q → p.1.val / 33 = q.1.val / 33 → p.2.val / 32 = q.2.val / 32 →
      25 ≤ width p.1.val q.1.val ∧ 23 ≤ width p.2.val q.2.val
  let hitsAll (s : Finset (Fin 161 × Fin 160)) :=
    ∀ a b : Fin 5, ∃ p ∈ s, p.1.val / 33 = a.val ∧ p.2.val / 32 = b.val
  let candidate (s : Finset (Fin 161 × Fin 160)) :=
    s.card = 26 ∧ (∃ p ∈ s, p.1.val = 0) ∧ wide s ∧ diagonal s
  change ∀ s, candidate s → hitsAll s → ¬ crowded s at full
  change ∀ s, candidate s → ¬ hitsAll s → ¬ crowded s at vacant
  have width_comm (a b : ℕ) : width a b = width b a := by
    dsimp [width]
    omega
  refine ⟨40, by decide, ?_⟩
  intro x hx _ y
  by_contra bad
  let f : Fin 26 → Fin 161 × Fin 160 := fun i => (x i,y i)
  let s := Finset.univ.image f
  have away (i j : Fin 26) (hij : i < j) :
      1600 < (width (x i).val (x j).val)^2 + (width (y i).val (y j).val)^2 := by
    have hb : 1600 < (width (x i).val (x j).val)^2 + ((y j).val - (y i).val + 1)^2 := by
      apply Nat.lt_of_not_ge
      intro h
      exact bad ⟨i,j,hij,h⟩
    have hv : (y j).val - (y i).val + 1 ≤ width (y i).val (y j).val := by
      unfold width
      omega
    exact lt_of_lt_of_le hb (Nat.add_le_add_left (Nat.pow_le_pow_left hv 2) _)
  have apart (i j : Fin 26) (hij : i ≠ j) :
      1600 < (width (x i).val (x j).val)^2 + (width (y i).val (y j).val)^2 := by
    rcases lt_or_gt_of_ne hij with h | h
    · exact away i j h
    · rw [width_comm (x i).val (x j).val, width_comm (y i).val (y j).val]
      exact away j i h
  have inj : Function.Injective f := by
    intro i j eq
    by_contra ne
    have ax : x i = x j := congrArg Prod.fst eq
    have ay : y i = y j := congrArg Prod.snd eq
    have h := apart i j ne
    simp [ax, ay, width] at h
  have mem (i : Fin 26) : f i ∈ s := Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
  have crowded_s : crowded s := by
    intro p hp q hq pq
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hq
    exact apart i j (fun h => pq (congrArg f h))
  have wide_s : wide s := by
    constructor
    · by_contra! short
      exact bad (thinNarrowX x y (fun i => short (f i) (mem i)))
    · intro t short
      exact bad (thinNarrowY x y t (fun i => short (f i) (mem i)))
  have cand : candidate s := by
    refine ⟨?_, ?_, wide_s, ?_⟩
    · change (Finset.univ.image f).card = 26
      rw [Finset.card_image_of_injective _ inj] <;> simp
    · obtain ⟨i,hi⟩ := hx
      exact ⟨f i, mem i,hi⟩
    · intro p hp q hq hne hx hy
      exact diagonal_bounds _ _ _ _ hx hy (crowded_s p hp q hq hne)
  by_cases allHit : hitsAll s
  · exact full s cand allHit crowded_s
  · exact vacant s cand allHit crowded_s

end OMA.R_oeis_a084617_R2_H1_R1_H1_R1
