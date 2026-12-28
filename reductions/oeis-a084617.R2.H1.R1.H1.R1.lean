import OMAReductions.R_oeis_a084617_R2_H1_R1
import Mathlib

-- Credit: @Jane-zhou-code (Astra with Jane Zhou).
-- The discretized square-packing target is due to the authors of #384380.
namespace OMA.R_oeis_a084617_R2_H1_R1_H1_R1

abbrev GridPoint := Fin 161 × Fin 160

def column (p : GridPoint) : ℕ := p.1.val / 33
def row (p : GridPoint) : ℕ := p.2.val / 32

def width (a b : ℕ) : ℕ := a - b + (b - a) + 1

def Crowded (s : Finset GridPoint) : Prop :=
  ∀ p ∈ s, ∀ q ∈ s, p ≠ q →
    1600 < (width p.1.val q.1.val)^2 + (width p.2.val q.2.val)^2

-- Only a pair spanning opposite parts of a box can coexist in it.
def Diagonal (s : Finset GridPoint) : Prop :=
  ∀ p ∈ s, ∀ q ∈ s, p ≠ q → column p = column q → row p = row q →
    25 ≤ width p.1.val q.1.val ∧ 23 ≤ width p.2.val q.2.val

def HitsAll (s : Finset GridPoint) : Prop :=
  ∀ a b : Fin 5, ∃ p ∈ s, column p = a.val ∧ row p = b.val

def Wide (s : Finset GridPoint) : Prop :=
  (∃ p ∈ s, 120 ≤ p.1.val) ∧
  (∀ t : ℕ, ¬ ∀ p ∈ s, t ≤ p.2.val ∧ p.2.val < t + 110)

def Candidate (s : Finset GridPoint) : Prop :=
  s.card = 26 ∧ (∃ p ∈ s, p.1.val = 0) ∧ Wide s ∧ Diagonal s

/-- A full set of twenty-five occupied boxes, with twenty-six positions. -/
def H1 : Prop := ∀ s : Finset GridPoint, Candidate s → HitsAll s → ¬ Crowded s

/-- A vacant box forces the twenty-six positions into at most twenty-four boxes. -/
def H2 : Prop := ∀ s : Finset GridPoint, Candidate s → ¬ HitsAll s → ¬ Crowded s

private theorem box_bound {a b w : ℕ} (hw : 0 < w) (h : a / w = b / w) :
    width a b ≤ w := by
  have ha := Nat.mod_add_div a w
  have hb := Nat.mod_add_div b w
  have ha' := Nat.mod_lt a hw
  have hb' := Nat.mod_lt b hw
  rw [h] at ha
  unfold width
  omega

private theorem mustDiagonal {s : Finset GridPoint} (hs : Crowded s) : Diagonal s := by
  intro p hp q hq hne hcol hrow
  have hx : width p.1.val q.1.val ≤ 33 := box_bound (by decide) hcol
  have hy : width p.2.val q.2.val ≤ 32 := box_bound (by decide) hrow
  have h := hs p hp q hq hne
  constructor
  · by_contra! ht
    have hu := Nat.pow_le_pow_left (show width p.1.val q.1.val ≤ 24 by omega) 2
    have hv := Nat.pow_le_pow_left hy 2
    omega
  · by_contra! ht
    have hu := Nat.pow_le_pow_left hx 2
    have hv := Nat.pow_le_pow_left (show width p.2.val q.2.val ≤ 22 by omega) 2
    omega

private theorem width_comm (a b : ℕ) : width a b = width b a := by
  unfold width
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

theorem main : H1 → H2 → OMA.R_oeis_a084617_R2_H1_R1.H1 := by
  classical
  intro full vacant
  refine ⟨40, by decide, ?_⟩
  intro x hx _ y
  by_contra bad
  let f : Fin 26 → GridPoint := fun i => (x i,y i)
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
  have crowded : Crowded s := by
    intro p hp q hq pq
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hq
    exact apart i j (fun h => pq (congrArg f h))
  have wide : Wide s := by
    constructor
    · by_contra! short
      exact bad (thinNarrowX x y (fun i => short (f i) (mem i)))
    · intro t short
      exact bad (thinNarrowY x y t (fun i => short (f i) (mem i)))
  have cand : Candidate s := by
    refine ⟨?_, ?_, wide, mustDiagonal crowded⟩
    · change (Finset.univ.image f).card = 26
      rw [Finset.card_image_of_injective _ inj] <;> simp
    · obtain ⟨i,hi⟩ := hx
      exact ⟨f i, mem i,hi⟩
  by_cases allHit : HitsAll s
  · exact full s cand allHit crowded
  · exact vacant s cand allHit crowded

end OMA.R_oeis_a084617_R2_H1_R1_H1_R1
