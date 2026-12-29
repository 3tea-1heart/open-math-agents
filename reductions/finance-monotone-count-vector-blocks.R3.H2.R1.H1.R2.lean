import OMAReductions.R_finance_monotone_count_vector_blocks_R3_H2_R1
import Mathlib

/-!
Unit repair for the two-column step of Denewade 2.27.
Liuning Peng (@Magicalliuning) with OpenAI Codex.
The pairing target and background come from @dataventurex, OMA PR 395298.
PR 396123 motivates considering the case of one repeated sum.
-/

open Finset
namespace OMA.R_finance_monotone_count_vector_blocks_R3_H2_R1_H1_R2

lemma smooth {a b : ℕ} (h : a < b) (f : ℕ → ℕ)
    (hf : ∀ i j, a ≤ i → i ≤ j → j < b → f i ≤ f j)
    (wide : f a + 2 ≤ f (b-1)) :
    ∃ (l r : ℕ) (g : ℕ → ℕ), a ≤ l ∧ l < r ∧ r < b ∧ f l = f a ∧ f r = f (b-1) ∧
      (∀ i, g i + (if i = r then 1 else 0) = f i + (if i = l then 1 else 0)) ∧
      (∀ i j, a ≤ i → i ≤ j → j < b → g i ≤ g j) ∧
      ((∀ i j, a ≤ i → i ≤ j → j < b → f j + i ≤ f i + j) →
        ∀ i j, a ≤ i → i ≤ j → j < b → g j + i ≤ g i + j) ∧
      (∑ i ∈ Ico a b, (g i)^2) < ∑ i ∈ Ico a b, (f i)^2 := by
  let S := (Ico a b).filter (fun i => f i = f a)
  let T := (Ico a b).filter (fun i => f i = f (b-1))
  have hs : S.Nonempty := ⟨a, by simp [S,h]⟩
  have ht : T.Nonempty := ⟨b-1, by simp [T]; omega⟩
  let l := S.max' hs
  let r := T.min' ht
  obtain ⟨hl,fl⟩ := mem_filter.mp (max'_mem S hs)
  obtain ⟨hr,fr⟩ := mem_filter.mp (min'_mem T ht)
  change l ∈ Ico a b at hl
  change r ∈ Ico a b at hr
  change f l = f a at fl
  change f r = f (b-1) at fr
  have ⟨al,lb⟩ := mem_Ico.mp hl
  have ⟨ar,rb⟩ := mem_Ico.mp hr
  have lr : l < r := by
    by_contra! bad
    have := hf r l ar bad lb
    omega
  have left (j) (lj : l < j) (jb : j < b) : f l < f j := by
    have := hf l j al lj.le jb
    by_contra! bad
    have jle : j ≤ l := le_max' S j (mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega,jb⟩,by omega⟩)
    omega
  have right (i) (ai : a ≤ i) (ir : i < r) : f i < f r := by
    have := hf i r ai ir.le rb
    by_contra! bad
    have rle : r ≤ i := min'_le T i (mem_filter.mpr ⟨mem_Ico.mpr ⟨ai,by omega⟩,by omega⟩)
    omega
  let g := fun i => if i = l then f i + 1 else if i = r then f i - 1 else f i
  have ge (i) : g i + (if i = r then 1 else 0) = f i + (if i = l then 1 else 0) := by
    dsimp [g]; split_ifs <;> subst_vars <;> omega
  refine ⟨l,r,g,al,lr,rb,fl,fr,ge,?_,?_,?_⟩
  · intro i j ai ij jb
    rcases ij.eq_or_lt with eq|ij
    · exact eq ▸ le_rfl
    have := hf i j ai ij.le jb
    have L : i = l → f i < f j := by rintro rfl; exact left j ij jb
    have R : j = r → f i < f j := by rintro rfl; exact right i ai ij
    have gi := ge i
    have gj := ge j
    split_ifs at gi gj <;> subst_vars <;> omega
  · intro step i j ai ij jb
    rcases ij.eq_or_lt with eq|ij
    · subst j; exact le_rfl
    have := step i j ai ij.le jb
    have L : j = l → f i = f j := by
      rintro rfl
      have := hf a i le_rfl ai (by omega)
      have := hf i l ai ij.le jb
      omega
    have R : i = r → f i = f j := by
      rintro rfl
      have := hf j (b-1) (by omega) (by omega) (by omega)
      have := hf r j ai ij.le jb
      omega
    have gi := ge i
    have gj := ge j
    split_ifs at gi gj <;> omega
  · have e : (∑ i ∈ Ico a b, (g i)^2) + (2*f r - 1) =
        (∑ i ∈ Ico a b, (f i)^2) + (2*f l + 1) := by
      have he (i) : (g i)^2 + (if i = r then 2*f r - 1 else 0) =
          (f i)^2 + (if i = l then 2*f l + 1 else 0) := by
        by_cases il : i = l
        · subst i; simp [g, lr.ne]; ring
        by_cases ir : i = r
        · subst i
          simp [g,lr.ne']
          have hfr : f r = (f r - 1) + 1 := by omega
          nlinarith [congrArg (fun x : ℕ => x^2) hfr, show 2*f r - 1 + 1 = 2*f r by omega]
        · simp [g,il,ir]
      simpa only [sum_add_distrib, sum_ite_eq', if_pos hl, if_pos hr] using
        sum_congr (s₁ := Ico a b) rfl (fun i _ => he i)
    omega

lemma delta {a b l r : ℕ} {f g : ℕ → ℕ} (al : a ≤ l) (lr : l < r) (rb : r < b)
    (he : ∀ i, g i + (if i = r then 1 else 0) = f i + (if i = l then 1 else 0)) :
    (∑ i ∈ Ico a b, g i) = ∑ i ∈ Ico a b, f i ∧
    ∀ k, (∑ i ∈ Ico a k, f i) ≤ ∑ i ∈ Ico a k, g i ∧
      (∑ i ∈ Ico a k, g i) ≤ (∑ i ∈ Ico a k, f i) + 1 := by
  have hd (k : ℕ) :
      (∑ i ∈ Ico a k, g i) + (if r < k then 1 else 0) =
      (∑ i ∈ Ico a k, f i) + (if l < k then 1 else 0) := by
    simpa only [sum_add_distrib, sum_ite_eq', mem_Ico, al, al.trans lr.le, true_and]
      using sum_congr (s₁ := Ico a k) rfl (fun i _ => he i)
  constructor
  · have := hd b
    rw [if_pos rb, if_pos (lr.trans rb)] at this
    omega
  · intro k
    have := hd k
    split_ifs at this <;> omega

lemma stays {a b : ℕ} {p : Equiv.Perm ℕ}
    (hp : ∀ i, i < a ∨ b ≤ i → p i = i) {i : ℕ} (hi : a ≤ i) (ib : i < b) :
    a ≤ p i ∧ p i < b := by
  by_contra! h
  have ho : p i < a ∨ b ≤ p i := by omega
  have := p.injective (hp _ ho)
  omega

lemma split_sum (f : ℕ → ℕ) {a k b : ℕ} (ak : a ≤ k) (kb : k ≤ b) :
    ∑ i ∈ Ico a b, f i = (∑ i ∈ Ico a k, f i) + ∑ i ∈ Ico k b, f i := by
  have e : Ico a b = Ico a k ∪ Ico k b := by ext; simp; omega
  rw [e, sum_union (by simp [disjoint_left]; intros; omega)]

lemma ends {a b t : ℕ} {x y u : ℕ → ℕ} (hab : a+1 < b)
    (tot : (∑ i ∈ Ico a b, (x i + y i + u i)) = ∑ i ∈ Ico a b, (t+i))
    (strict : ∀ k, a < k → k < b →
      (∑ i ∈ Ico a k, (x i + y i + u i)) < ∑ i ∈ Ico a k, (t+i)) :
    x a + y a + u a < t+a ∧ t+(b-1) < x (b-1)+y (b-1)+u (b-1) := by
  have e (i : ℕ) : Ico i (i+1) = {i} := by ext; simp
  have lo := strict (a+1) (by omega) hab
  have hi := strict (b-1) (by omega) (by omega)
  have be : Ico (b-1) b = {b-1} := by ext; simp; omega
  rw [split_sum _ (show a ≤ b-1 by omega) (show b-1 ≤ b by omega),
    split_sum (fun i => t+i) (show a ≤ b-1 by omega) (show b-1 ≤ b by omega),
    be, sum_singleton, sum_singleton] at tot
  rw [e, sum_singleton, sum_singleton] at lo
  exact ⟨lo,by omega⟩

/-- Restore two entries of the wider input after a one-unit transfer.
The remaining row sums are consecutive. The hypothesis supplies an
actual pairing for the smoothed inventory on the very same interval. -/
def H1 : Prop :=
  ∀ (a b t : ℕ) (x y u : ℕ → ℕ), a+1 < b →
    (∀ i j, a ≤ i → i ≤ j → j < b → x i ≤ x j ∧ x j + i ≤ x i + j) →
    (∀ i j, a ≤ i → i ≤ j → j < b → y i ≤ y j ∧ y j + i ≤ y i + j) →
    (∀ i j, a ≤ i → i ≤ j → j < b → u i ≤ u j) → u (b-1) = u a →
    x a + 2 ≤ x (b-1) → y (b-1) + x a ≤ x (b-1) + y a →
    (∑ i ∈ Ico a b, (x i + y i + u i)) = ∑ i ∈ Ico a b, (t+i) →
    (∀ k, a < k → k < b →
      (∑ i ∈ Ico a k, (x i + y i + u i)) < ∑ i ∈ Ico a k, (t+i)) →
    ∀ (l r : ℕ) (g : ℕ → ℕ), a ≤ l → l < r → r < b → x l = x a → x r = x (b-1) →
    (∀ i, g i + (if i = r then 1 else 0) = x i + (if i = l then 1 else 0)) →
    (∀ i j, a ≤ i → i ≤ j → j < b → g i ≤ g j ∧ g j + i ≤ g i + j) →
    (∃ p q : Equiv.Perm ℕ, (∀ i, i < a ∨ b ≤ i → p i = i ∧ q i = i) ∧
      ∀ i, a ≤ i → i < b → g (p i) + y (q i) + u i = t+i) →
    ∃ p q : Equiv.Perm ℕ, (∀ i, i < a ∨ b ≤ i → p i = i ∧ q i = i) ∧
      ∀ i, a ≤ i → i < b → x (p i) + y (q i) + u i = t+i

/-- The variant with one repeated target. -/
def H2 : Prop :=
  ∀ (a b t : ℕ) (x y u : ℕ → ℕ), a+1 < b →
    (∀ i j, a ≤ i → i ≤ j → j < b → x i ≤ x j ∧ x j + i ≤ x i + j) →
    (∀ i j, a ≤ i → i ≤ j → j < b → y i ≤ y j ∧ y j + i ≤ y i + j) →
    (∀ i j, a ≤ i → i ≤ j → j < b → u i ≤ u j) → u (b-1) = u a + 1 →
    x a + 2 ≤ x (b-1) → y (b-1) + x a ≤ x (b-1) + y a →
    (∑ i ∈ Ico a b, (x i + y i + u i)) = ∑ i ∈ Ico a b, (t+i) →
    (∀ k, a < k → k < b →
      (∑ i ∈ Ico a k, (x i + y i + u i)) < ∑ i ∈ Ico a k, (t+i)) →
    ∀ (l r : ℕ) (g : ℕ → ℕ), a ≤ l → l < r → r < b → x l = x a → x r = x (b-1) →
    (∀ i, g i + (if i = r then 1 else 0) = x i + (if i = l then 1 else 0)) →
    (∀ i j, a ≤ i → i ≤ j → j < b → g i ≤ g j ∧ g j + i ≤ g i + j) →
    (∃ p q : Equiv.Perm ℕ, (∀ i, i < a ∨ b ≤ i → p i = i ∧ q i = i) ∧
      ∀ i, a ≤ i → i < b → g (p i) + y (q i) + u i = t+i) →
    ∃ p q : Equiv.Perm ℕ, (∀ i, i < a ∨ b ≤ i → p i = i ∧ q i = i) ∧
      ∀ i, a ≤ i → i < b → x (p i) + y (q i) + u i = t+i

lemma from_exact {a b t : ℕ} {x y u : ℕ → ℕ} (hu : (∀ i j, a ≤ i → i ≤ j → j < b → u i ≤ u j))
    (narrow : u (b-1) ≤ u a + 1)
    (sol : ∃ p q : Equiv.Perm ℕ, (∀ i, i < a ∨ b ≤ i → p i = i ∧ q i = i) ∧
      ∀ i, a ≤ i → i < b → x (p i) + y (q i) + u i = t+i) :
    ∃ p q : Equiv.Perm ℕ, (∀ i, i < a ∨ b ≤ i → p i = i ∧ q i = i) ∧
      (∀ i j, a ≤ i → i ≤ j → j < b → x (p i) + y (q i) ≤ x (p j) + y (q j) ∧
        x (p j) + y (q j) + i ≤ x (p i) + y (q i) + j) ∧
      (∀ k, a ≤ k → k ≤ b →
        (∑ i ∈ Ico a k, (x (p i) + y (q i) + u i)) ≤ ∑ i ∈ Ico a k, (t+i)) ∧
      (u (b-1) ≤ u a + 1 → ∀ i, a ≤ i → i < b → x (p i) + y (q i) + u i = t+i) := by
  obtain ⟨p,q,out,h⟩ := sol
  refine ⟨p,q,out,?_,?_,fun _ => h⟩
  · intro i j ai ij jb
    rcases ij.eq_or_lt with eq|ij
    · subst j; exact ⟨le_rfl,le_rfl⟩
    have hi := h i ai (by omega)
    have hj := h j (by omega) jb
    have hai := hu a i le_rfl ai (by omega)
    have hij := hu i j ai ij.le jb
    have hjb := hu j (b-1) (by omega) (by omega) (by omega)
    omega
  · intro k _ kb
    apply le_of_eq
    exact sum_congr rfl fun i hi => h i (mem_Ico.mp hi).1 ((mem_Ico.mp hi).2.trans_le kb)


lemma wider (one : H1) (two : H2)
    {a b t : ℕ} {x y u : ℕ → ℕ} (hab : a+1 < b)
    (hx : (∀ i j, a ≤ i → i ≤ j → j < b → x i ≤ x j ∧ x j + i ≤ x i + j)) (hy : (∀ i j, a ≤ i → i ≤ j → j < b → y i ≤ y j ∧ y j + i ≤ y i + j))
    (hu : (∀ i j, a ≤ i → i ≤ j → j < b → u i ≤ u j)) (small : u (b-1) ≤ u a + 1)
    (wide : x a + 2 ≤ x (b-1)) (big : y (b-1) + x a ≤ x (b-1) + y a)
    (tot : (∑ i ∈ Ico a b, (x i + y i + u i)) = ∑ i ∈ Ico a b, (t+i))
    (strict : ∀ k, a < k → k < b →
      (∑ i ∈ Ico a k, (x i + y i + u i)) < ∑ i ∈ Ico a k, (t+i))
    (ih : ∀ g : ℕ → ℕ, (∀ i j, a ≤ i → i ≤ j → j < b → g i ≤ g j ∧ g j + i ≤ g i + j) →
      (∑ i ∈ Ico a b, (g i)^2) < ∑ i ∈ Ico a b, (x i)^2 →
      (∑ i ∈ Ico a b, (g i + y i + u i)) = ∑ i ∈ Ico a b, (t+i) →
      (∀ k, a ≤ k → k ≤ b →
      (∑ i ∈ Ico a k, (g i + y i + u i)) ≤ ∑ i ∈ Ico a k, (t+i)) →
      ∃ p q : Equiv.Perm ℕ, (∀ i, i < a ∨ b ≤ i → p i = i ∧ q i = i) ∧
      ∀ i, a ≤ i → i < b → g (p i) + y (q i) + u i = t+i) :
    ∃ p q : Equiv.Perm ℕ, (∀ i, i < a ∨ b ≤ i → p i = i ∧ q i = i) ∧
      ∀ i, a ≤ i → i < b → x (p i) + y (q i) + u i = t+i := by
  obtain ⟨l,r,g,al,lr,rb,xl,xr,he,hm,hg,en⟩ :=
    smooth (show a < b by omega) x (fun i j ai ij jb => (hx i j ai ij jb).1) wide
  have step : (∀ i j, a ≤ i → i ≤ j → j < b → g i ≤ g j ∧ g j + i ≤ g i + j) :=
    fun i j ai ij jb => ⟨hm i j ai ij jb,
      hg (fun i' j' w v z => (hx i' j' w v z).2) i j ai ij jb⟩
  obtain ⟨hfull,hd⟩ := delta al lr rb he
  have full : (∑ i ∈ Ico a b, (g i + y i + u i)) = ∑ i ∈ Ico a b, (t+i) := by
    simp only [sum_add_distrib] at tot ⊢
    rwa [hfull]
  have bound : ∀ k, a ≤ k → k ≤ b →
      (∑ i ∈ Ico a k, (g i + y i + u i)) ≤ ∑ i ∈ Ico a k, (t+i) := by
    intro k ak kb
    rcases ak.eq_or_lt with h|h
    · subst k; simp
    rcases kb.eq_or_lt with e|e
    · subst k; exact full.le
    have s := strict k h e
    have d := (hd k).2
    simp only [sum_add_distrib] at s ⊢
    omega
  have paired := ih g step en full bound
  have lower := hu a (b-1) le_rfl (by omega) (by omega)
  by_cases h : u (b-1) = u a
  · exact one a b t x y u hab hx hy hu h wide big tot strict l r g al lr rb xl xr he step paired
  · exact two a b t x y u hab hx hy hu (by omega) wide big tot strict l r g al lr rb xl xr he step paired

lemma short {a b t : ℕ} {x y u : ℕ → ℕ} (hab : a+1 < b)
    (nx : x (b-1) ≤ x a + 1) (ny : y (b-1) ≤ y a + 1) (nu : u (b-1) ≤ u a + 1)
    (tot : (∑ i ∈ Ico a b, (x i + y i + u i)) = ∑ i ∈ Ico a b, (t+i))
    (strict : ∀ k, a < k → k < b →
      (∑ i ∈ Ico a k, (x i + y i + u i)) < ∑ i ∈ Ico a k, (t+i)) :
    ∃ p q : Equiv.Perm ℕ, (∀ i, i < a ∨ b ≤ i → p i = i ∧ q i = i) ∧
      ∀ i, a ≤ i → i < b → x (p i) + y (q i) + u i = t+i := by
  have ⟨lo,hi⟩ := ends hab tot strict
  refine ⟨Equiv.swap a (b-1), Equiv.refl ℕ, ?_, ?_⟩
  · intro i out
    exact ⟨Equiv.swap_apply_of_ne_of_ne (by omega) (by omega),rfl⟩
  · intro i ai ib
    rcases show i = a ∨ i = b-1 by omega with h|h
    · subst i; rw [Equiv.swap_apply_left, Equiv.refl_apply]; omega
    · subst i; rw [Equiv.swap_apply_right, Equiv.refl_apply]; omega

lemma preserve {a b : ℕ} (p : Equiv.Perm ℕ) (f : ℕ → ℕ)
    (off : ∀ i, i < a ∨ b ≤ i → p i = i) :
    (∑ i ∈ Ico a b, f (p i)) = ∑ i ∈ Ico a b, f i := by
  apply sum_bij' (fun i _ => p i) (fun j _ => p.symm j)
  · intro i hi
    exact mem_Ico.mpr (stays off (mem_Ico.mp hi).1 (mem_Ico.mp hi).2)
  · intro j hj
    have inv (i) (hi : i < a ∨ b ≤ i) : p.symm i = i :=
      p.injective (by rw [p.apply_symm_apply,off i hi])
    exact mem_Ico.mpr (stays inv (mem_Ico.mp hj).1 (mem_Ico.mp hj).2)
  · exact fun i _ => p.symm_apply_apply i
  · exact fun j _ => p.apply_symm_apply j
  · exact fun _ _ => rfl

set_option maxHeartbeats 1200000 in
lemma join {a b c t : ℕ} {x y u : ℕ → ℕ} (ac : a < c) (cb : c < b)
    (cut : (∑ i ∈ Ico a c, (x i + y i + u i)) = ∑ i ∈ Ico a c, (t+i))
    (hx : (∀ i j, a ≤ i → i ≤ j → j < b → x i ≤ x j ∧ x j + i ≤ x i + j)) (hy : (∀ i j, a ≤ i → i ≤ j → j < b → y i ≤ y j ∧ y j + i ≤ y i + j))
    (hu : (∀ i j, a ≤ i → i ≤ j → j < b → u i ≤ u j))
    (left : ∃ p q : Equiv.Perm ℕ, (∀ i, i < a ∨ c ≤ i → p i = i ∧ q i = i) ∧
      (∀ i j, a ≤ i → i ≤ j → j < c → x (p i) + y (q i) ≤ x (p j) + y (q j) ∧
        x (p j) + y (q j) + i ≤ x (p i) + y (q i) + j) ∧
      (∀ k, a ≤ k → k ≤ c →
        (∑ i ∈ Ico a k, (x (p i) + y (q i) + u i)) ≤ ∑ i ∈ Ico a k, (t+i)) ∧
      (u (c-1) ≤ u a + 1 → ∀ i, a ≤ i → i < c → x (p i) + y (q i) + u i = t+i))
    (right : ∃ p q : Equiv.Perm ℕ, (∀ i, i < c ∨ b ≤ i → p i = i ∧ q i = i) ∧
      (∀ i j, c ≤ i → i ≤ j → j < b → x (p i) + y (q i) ≤ x (p j) + y (q j) ∧
        x (p j) + y (q j) + i ≤ x (p i) + y (q i) + j) ∧
      (∀ k, c ≤ k → k ≤ b →
        (∑ i ∈ Ico c k, (x (p i) + y (q i) + u i)) ≤ ∑ i ∈ Ico c k, (t+i)) ∧
      (u (b-1) ≤ u c + 1 → ∀ i, c ≤ i → i < b → x (p i) + y (q i) + u i = t+i)) :
    ∃ p q : Equiv.Perm ℕ, (∀ i, i < a ∨ b ≤ i → p i = i ∧ q i = i) ∧
      (∀ i j, a ≤ i → i ≤ j → j < b → x (p i) + y (q i) ≤ x (p j) + y (q j) ∧
        x (p j) + y (q j) + i ≤ x (p i) + y (q i) + j) ∧
      (∀ k, a ≤ k → k ≤ b →
        (∑ i ∈ Ico a k, (x (p i) + y (q i) + u i)) ≤ ∑ i ∈ Ico a k, (t+i)) ∧
      (u (b-1) ≤ u a + 1 → ∀ i, a ≤ i → i < b → x (p i) + y (q i) + u i = t+i) := by
  obtain ⟨p,q,off,gap,pre,ex⟩ := left
  obtain ⟨r,s,off',gap',pre',ex'⟩ := right
  have pl (i) (ai : a ≤ i) (ic : i < c) := stays (p := p) (fun j h => (off j h).1) ai ic
  have ql (i) (ai : a ≤ i) (ic : i < c) := stays (p := q) (fun j h => (off j h).2) ai ic
  have rr (i) (ci : c ≤ i) (ib : i < b) := stays (p := r) (fun j h => (off' j h).1) ci ib
  have sr (i) (ci : c ≤ i) (ib : i < b) := stays (p := s) (fun j h => (off' j h).2) ci ib
  let P := p.trans r
  let Q := q.trans s
  have L (i) (ai : a ≤ i) (ic : i < c) : P i = p i ∧ Q i = q i :=
    ⟨(off' _ (Or.inl (pl i ai ic).2)).1,(off' _ (Or.inl (ql i ai ic).2)).2⟩
  have R (i) (ci : c ≤ i) : P i = r i ∧ Q i = s i := by
    simp only [P,Q,Equiv.trans_apply,(off i (.inr ci)).1,(off i (.inr ci)).2,and_self]
  refine ⟨P,Q,?_,?_,?_,?_⟩
  · intro i out
    have h := off i (by omega)
    have h' := off' i (by omega)
    simp only [P,Q,Equiv.trans_apply,h.1,h.2,h'.1,h'.2,and_self]
  · intro i j ai ij jb
    by_cases jc : j < c
    · rw [(L i ai (by omega)).1,(L i ai (by omega)).2,(L j (by omega) jc).1,(L j (by omega) jc).2]
      exact gap i j ai ij jc
    by_cases ci : c ≤ i
    · rw [(R i ci).1,(R i ci).2,(R j (by omega)).1,(R j (by omega)).2]
      exact gap' i j ci ij jb
    have ic : i < c := by omega
    have cj : c ≤ j := by omega
    rw [(L i ai ic).1,(L i ai ic).2,(R j cj).1,(R j cj).2]
    have pi := pl i ai ic
    have qi := ql i ai ic
    have rj := rr j cj jb
    have sj := sr j cj jb
    have l := gap i (c-1) ai (by omega) (by omega)
    have v := gap' c j le_rfl cj jb
    constructor
    · exact Nat.add_le_add (hx _ _ pi.1 (pi.2.le.trans rj.1) rj.2).1
        (hy _ _ qi.1 (qi.2.le.trans sj.1) sj.2).1
    · have bridge : x (r c) + y (s c) ≤ x (p (c-1)) + y (q (c-1)) + 1 := by
        have ule := hu (c-1) c (by omega) (by omega) cb
        have ri := pre' (c+1) (by omega) (by omega)
        simp at ri
        have el : (∑ k ∈ Ico a c, (x (p k) + y (q k) + u k)) =
            ∑ k ∈ Ico a c, (t+k) := by
          simp only [sum_add_distrib] at cut ⊢
          rw [preserve p x (fun j h => (off j h).1),preserve q y (fun j h => (off j h).2)]
          exact cut
        have li := pre (c-1) (by omega) (by omega)
        have ec : Ico (c-1) c = {c-1} := by ext; simp; omega
        rw [split_sum _ (show a ≤ c-1 by omega) (show c-1 ≤ c by omega),
            split_sum (fun i => t+i) (show a ≤ c-1 by omega) (show c-1 ≤ c by omega),
            ec, sum_singleton, sum_singleton] at el
        omega
      omega
  · intro k ak kb
    have low (w) (aw : a ≤ w) (wc : w ≤ c) :
        (∑ i ∈ Ico a w, (x (P i) + y (Q i) + u i)) ≤ ∑ i ∈ Ico a w, (t+i) := by
      refine le_trans ?_ (pre w aw wc)
      apply le_of_eq
      apply sum_congr rfl
      intro i hi
      obtain ⟨ai,iw⟩ := mem_Ico.mp hi
      rw [(L i ai (iw.trans_le wc)).1,(L i ai (iw.trans_le wc)).2]
    rcases le_total k c with kc|ck
    · exact low k ak kc
    rw [split_sum _ ac.le ck,split_sum (fun i => t+i) ac.le ck]
    refine Nat.add_le_add (low c ac.le le_rfl) (le_trans ?_ (pre' k ck kb))
    apply le_of_eq
    apply sum_congr rfl
    intro i hi
    rw [(R i (mem_Ico.mp hi).1).1,(R i (mem_Ico.mp hi).1).2]
  · intro narrow i ai ib
    have le := hu (c-1) (b-1) (by omega) (by omega) (by omega)
    have ri := hu a c le_rfl ac.le cb
    rcases lt_or_ge i c with ic|ci
    · rw [(L i ai ic).1,(L i ai ic).2]
      exact ex (by omega) i ai ic
    · rw [(R i ci).1,(R i ci).2]
      exact ex' (by omega) i ci ib

lemma lower {a b : ℕ} (h : a < b) (x y u : ℕ → ℕ) :
    0 < (∑ i ∈ Ico a b, ((x i)^2 + (y i)^2 + (u i)^2 + 1)) := by
  exact sum_pos' (fun i _ => Nat.zero_le _) ⟨a, mem_Ico.mpr ⟨le_rfl,h⟩,Nat.succ_pos _⟩

set_option maxHeartbeats 2400000 in
lemma solve (one : H1) (two : H2) (t : ℕ) (M : ℕ)
    (a b : ℕ) (x y u : ℕ → ℕ) (ab : a < b)
    (hx : (∀ i j, a ≤ i → i ≤ j → j < b → x i ≤ x j ∧ x j + i ≤ x i + j))
    (hy : (∀ i j, a ≤ i → i ≤ j → j < b → y i ≤ y j ∧ y j + i ≤ y i + j))
    (hu : (∀ i j, a ≤ i → i ≤ j → j < b → u i ≤ u j))
    (tot : (∑ i ∈ Ico a b, (x i + y i + u i)) = ∑ i ∈ Ico a b, (t+i))
    (bd : ∀ k, a ≤ k → k ≤ b →
      (∑ i ∈ Ico a k, (x i + y i + u i)) ≤ ∑ i ∈ Ico a k, (t+i))
    (bound : (∑ i ∈ Ico a b, ((x i)^2 + (y i)^2 + (u i)^2 + 1)) ≤ M) :
    ∃ p q : Equiv.Perm ℕ, (∀ i, i < a ∨ b ≤ i → p i = i ∧ q i = i) ∧
      (∀ i j, a ≤ i → i ≤ j → j < b → x (p i) + y (q i) ≤ x (p j) + y (q j) ∧
        x (p j) + y (q j) + i ≤ x (p i) + y (q i) + j) ∧
      (∀ k, a ≤ k → k ≤ b →
        (∑ i ∈ Ico a k, (x (p i) + y (q i) + u i)) ≤ ∑ i ∈ Ico a k, (t+i)) ∧
      (u (b-1) ≤ u a + 1 → ∀ i, a ≤ i → i < b → x (p i) + y (q i) + u i = t+i) := by
  induction M using Nat.strong_induction_on generalizing a b x y u with
  | h M ih =>
    by_cases hcut : ∃ c, a < c ∧ c < b ∧ (∑ i ∈ Ico a c, (x i + y i + u i)) = ∑ i ∈ Ico a c, (t+i)
    · obtain ⟨c,ac,cb,hc⟩ := hcut
      rw [split_sum _ ac.le cb.le] at bound
      have el := lower ac x y u
      have er := lower cb x y u
      have bl : (∑ i ∈ Ico a c, ((x i)^2 + (y i)^2 + (u i)^2 + 1)) < M := by omega
      have br : (∑ i ∈ Ico c b, ((x i)^2 + (y i)^2 + (u i)^2 + 1)) < M := by omega
      have left := ih _ bl a c x y u ac
        (fun i j ai ij jc => hx i j ai ij (jc.trans cb))
        (fun i j ai ij jc => hy i j ai ij (jc.trans cb))
        (fun i j ai ij jc => hu i j ai ij (jc.trans cb))
        hc (fun k ak kc => bd k ak (kc.trans cb.le)) le_rfl
      have right := ih _ br c b x y u cb
        (fun i j ci ij jb => hx i j (ac.le.trans ci) ij jb)
        (fun i j ci ij jb => hy i j (ac.le.trans ci) ij jb)
        (fun i j ci ij jb => hu i j (ac.le.trans ci) ij jb)
        (by
          rw [split_sum _ ac.le cb.le,split_sum (fun i => t+i) ac.le cb.le,hc] at tot
          exact Nat.add_left_cancel tot)
        (by
          intro k ck kb
          have e := bd k (ac.le.trans ck) kb
          rw [split_sum _ ac.le ck,split_sum (fun i => t+i) ac.le ck,hc] at e
          exact Nat.le_of_add_le_add_left e) le_rfl
      exact join ac cb hc hx hy hu left right
    have strict : ∀ k, a < k → k < b →
      (∑ i ∈ Ico a k, (x i + y i + u i)) < ∑ i ∈ Ico a k, (t+i) := by
      intro k ak kb
      exact lt_of_le_of_ne (bd k ak.le kb.le) (fun e => hcut ⟨k,ak,kb,e⟩)
    by_cases small : u (b-1) ≤ u a + 1
    · apply from_exact hu small
      by_cases hab : a+1 < b
      · by_cases big : y (b-1) + x a ≤ x (b-1) + y a
        · by_cases wide : x a + 2 ≤ x (b-1)
          · apply wider one two hab hx hy hu small wide big tot strict
            intro g hg en gt gb
            have em : (∑ i ∈ Ico a b, ((g i)^2 + (y i)^2 + (u i)^2 + 1)) < M := by
              simp only [sum_add_distrib] at bound ⊢
              omega
            obtain ⟨p,q,off,_,_,ex⟩ := ih _ em a b g y u ab hg hy hu gt gb le_rfl
            exact ⟨p,q,off,ex small⟩
          · exact short hab (by omega) (by omega) small tot strict
        · by_cases wide : y a + 2 ≤ y (b-1)
          · have sw : ∃ p q : Equiv.Perm ℕ, (∀ i, i < a ∨ b ≤ i → p i = i ∧ q i = i) ∧
      ∀ i, a ≤ i → i < b → y (p i) + x (q i) + u i = t+i := by
              apply wider one two hab hy hx hu small wide (by omega)
              · simpa only [add_comm (y _) (x _)] using tot
              · simpa only [add_comm (y _) (x _)] using strict
              intro g hg en gt gb
              have em : (∑ i ∈ Ico a b, ((g i)^2 + (x i)^2 + (u i)^2 + 1)) < M := by
                simp only [sum_add_distrib] at bound ⊢
                omega
              obtain ⟨p,q,off,_,_,ex⟩ := ih _ em a b g x u ab hg hx hu gt gb le_rfl
              exact ⟨p,q,off,ex small⟩
            obtain ⟨p,q,off,ex⟩ := sw
            refine ⟨q,p,fun i hi => (off i hi).symm,fun i ai ib => ?_⟩
            rw [add_comm (x _) (y _)]
            exact ex i ai ib
          · exact short hab (by omega) (by omega) small tot strict
      · have eb : b = a+1 := by omega
        subst b
        simp at tot
        refine ⟨Equiv.refl ℕ,Equiv.refl ℕ,fun _ _ => ⟨rfl,rfl⟩,?_⟩
        intro i ai ib
        have : i = a := by omega
        subst i; exact tot
    · obtain ⟨l,r,g,al,lr,rb,_,_,he,hm,_,en⟩ :=
        smooth ab u hu (by omega)
      obtain ⟨hfull,hd⟩ := delta al lr rb he
      have full : (∑ i ∈ Ico a b, (x i + y i + g i)) = ∑ i ∈ Ico a b, (t+i) := by
        simp only [sum_add_distrib] at tot ⊢
        rwa [hfull]
      have pre : ∀ k, a ≤ k → k ≤ b →
      (∑ i ∈ Ico a k, (x i + y i + g i)) ≤ ∑ i ∈ Ico a k, (t+i) := by
        intro k ak kb
        rcases ak.eq_or_lt with h|h
        · subst k; simp
        rcases kb.eq_or_lt with e|e
        · subst k; exact full.le
        have s := strict k h e
        have d := (hd k).2
        simp only [sum_add_distrib] at s ⊢
        omega
      have em : (∑ i ∈ Ico a b, ((x i)^2 + (y i)^2 + (g i)^2 + 1)) < M := by
        simp only [sum_add_distrib] at bound ⊢
        omega
      obtain ⟨p,q,off,gap,pb,_⟩ := ih _ em a b x y g ab hx hy hm full pre le_rfl
      refine ⟨p,q,off,gap,?_,fun hh => (small hh).elim⟩
      intro k ak kb
      have h := pb k ak kb
      have le := (hd k).1
      simp only [sum_add_distrib] at h ⊢
      omega

lemma restr {m : ℕ} (p : Equiv.Perm ℕ) (off : ∀ i, i < 0 ∨ m ≤ i → p i = i) :
    ∃ P : Equiv.Perm (Fin m), ∀ i, (P i).val = p i.val := by
  let g := fun i : Fin m => (⟨p i.val,(stays off (Nat.zero_le i.val) i.isLt).2⟩ : Fin m)
  have inj : Function.Injective g := by
    intro i j e
    exact Fin.ext (p.injective (congrArg Fin.val e))
  exact ⟨Equiv.ofBijective g ((Finite.injective_iff_bijective).mp inj),fun _ => rfl⟩

lemma fin_pre {m k : ℕ} (f : ℕ → ℕ) (hk : k ≤ m) :
    (∑ i : Fin m with i.val < k, f i.val) = ∑ i ∈ Ico 0 k, f i := by
  rw [Nat.Ico_zero_eq_range, sum_filter, Fin.sum_univ_eq_sum_range
    (fun i => if i < k then f i else 0) m, ← sum_filter]
  have h : (range m).filter (fun i => i < k) = range k := by ext; simp; omega
  rw [h]

/-- A sufficient reduction to restoring the wider column on strict intervals.
This is the H1 target of OMA reduction R3.H2.R1. -/
theorem main : H1 → H2 → OMA.R_finance_monotone_count_vector_blocks_R3_H2_R1.H1 := by
  intro one two m t hm x y u hx hy hu total front
  let X (i : ℕ) := if h : i < m then x ⟨i,h⟩ else 0
  let Y (i : ℕ) := if h : i < m then y ⟨i,h⟩ else 0
  let U (i : ℕ) := if h : i < m then u ⟨i,h⟩ else 0
  have xe (i : Fin m) : X i.val = x i := by simp [X]
  have ye (i : Fin m) : Y i.val = y i := by simp [Y]
  have ue (i : Fin m) : U i.val = u i := by simp [U]
  have xs : ∀ i j, 0 ≤ i → i ≤ j → j < m → X i ≤ X j ∧ X j + i ≤ X i + j := by
    intro i j _ ij jm
    have w := hx ⟨i,ij.trans_lt jm⟩ ⟨j,jm⟩ ij
    simpa only [X,dif_pos jm,dif_pos (ij.trans_lt jm)] using w
  have ys : ∀ i j, 0 ≤ i → i ≤ j → j < m → Y i ≤ Y j ∧ Y j + i ≤ Y i + j := by
    intro i j _ ij jm
    have w := hy ⟨i,ij.trans_lt jm⟩ ⟨j,jm⟩ ij
    simpa only [Y,dif_pos jm,dif_pos (ij.trans_lt jm)] using w
  have us : ∀ i j, 0 ≤ i → i ≤ j → j < m → U i ≤ U j := by
    intro i j _ ij jm
    have w := hu (show (⟨i,ij.trans_lt jm⟩ : Fin m) ≤ ⟨j,jm⟩ from ij)
    simpa only [U,dif_pos jm,dif_pos (ij.trans_lt jm)] using w
  have tot : (∑ i ∈ Ico 0 m, (X i + Y i + U i)) = ∑ i ∈ Ico 0 m, (t+i) := by
    rw [Nat.Ico_zero_eq_range,← Fin.sum_univ_eq_sum_range,← Fin.sum_univ_eq_sum_range]
    simpa only [xe,ye,ue] using total
  have pre : ∀ k, 0 ≤ k → k ≤ m →
      (∑ i ∈ Ico 0 k, (X i + Y i + U i)) ≤ ∑ i ∈ Ico 0 k, (t+i) := by
    intro k _ km
    rw [← fin_pre _ km,← fin_pre _ km]
    simpa only [xe,ye,ue] using front k
  obtain ⟨p,q,out,gap,pb,_⟩ := solve one two t _ 0 m X Y U hm xs ys us tot pre le_rfl
  obtain ⟨P,ep⟩ := restr p fun i hi => (out i hi).1
  obtain ⟨Q,eq⟩ := restr q fun i hi => (out i hi).2
  have xp (i : Fin m) : X (p i.val) = x (P i) := by rw [← ep,xe]
  have yq (i : Fin m) : Y (q i.val) = y (Q i) := by rw [← eq,ye]
  refine ⟨P,Q,?_,?_⟩
  · intro i j ij
    simpa only [xp,yq] using gap i.val j.val (Nat.zero_le _) ij j.isLt
  · intro k
    let l := min k m
    have lm : l ≤ m := min_le_right _ _
    have f : (univ.filter fun i : Fin m => i.val < k) =
        (univ.filter fun i : Fin m => i.val < l) := by
      ext i; simp [l]
    have w := pb l (Nat.zero_le _) lm
    rw [← fin_pre _ lm,← fin_pre _ lm] at w
    dsimp only
    rw [f]
    simpa only [xp,yq,ue] using w

end OMA.R_finance_monotone_count_vector_blocks_R3_H2_R1_H1_R2
