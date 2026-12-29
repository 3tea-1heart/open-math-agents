import OMAReductions.R_arxiv_2008_00573_R3_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.R_arxiv_2008_00573_R3_H2_R1_H2_R1

open OMA.S_arxiv_2008_00573 Finset

def H1 : Prop :=
  ∀ (n m : ℕ),
    let W := fun (e : ℕ) (d : Fin n → ℕ) (t : Fin m → ℕ) =>
      ∃ (p q : Flag e → Flag e) (v : Flag e → Fin n) (f : Flag e → Fin m),
        Function.Involutive p ∧ Function.Involutive q ∧
        (∀ x, p x ≠ x ∧ q x ≠ x ∧ p (q x) = q (p x) ∧ p (q x) ≠ x) ∧
        (∀ x, v (p x) = v x ∧ f (q x) = f x) ∧
        (∀ i, #{x | v x = i} = 2 * d i) ∧ (∀ j, #{x | f x = j} = 2 * t j) ∧
        (∀ c : Fin n × Fin m, Even #{x | (v x, f x) = c}) ∧
        (∀ u : Flag e → Bool, (∀ x y, (v x,f x) = (v y,f y) → u x = u y) →
          ((∀ x, u (p x) = u x) → ∀ x y, v x = v y → u x = u y) ∧
          ((∀ x, u (q x) = u x) → ∀ x y, f x = f y → u x = u y)) ∧
        (∀ u : Flag e → Bool, (∀ x y, v x = v y → u x = u y) →
          (∀ x y, f x = f y → u x = u y) → ∀ x y, u x = u y) ∧
        ∃ x, (v (p (q x)), f (p (q x))) = (v x, f x)
    ∀ (k e : ℕ) (a d : Fin n → ℕ) (b t : Fin m → ℕ),
      (∑ i, a i) = 2 * k → (∑ j, b j) = 2 * k →
      (∑ i, d i) = 2 * e → (∑ j, t j) = 2 * e →
      (∀ i, a i ≤ d i ∧ Even (d i - a i)) →
      (∀ j, b j ≤ t j ∧ Even (t j - b j)) →
      (∀ (I : Finset (Fin n)) (J : Finset (Fin m)),
        (∑ i ∈ I, a i) ≤ (∑ j ∈ J, b j) →
        (∑ i ∈ I, d i) + (∑ j ∈ J, b j) ≤ (∑ j ∈ J, t j) + (∑ i ∈ I, a i)) →
      W k a b → W e d t

-- Only finitely many minimal inputs occur at fixed n and m. Degree coordinates,
-- parities, and signs and magnitudes of subset-sum gaps form a finite-dimensional
-- Dickson order. A comparable smaller input satisfies every inequality below.
def H2 : Prop :=
  ∀ (e n m : ℕ), 0 < n → 0 < m → n ≤ m →
    ∀ (d : Fin n → ℕ) (t : Fin m → ℕ), (∀ i, 0 < d i) → (∀ j, 0 < t j) →
    (∑ i, d i) = 2 * e → (∑ j, t j) = 2 * e → n + m < e → Even (n + m + e) →
    (∀ (k : ℕ) (a : Fin n → ℕ) (b : Fin m → ℕ), k < e → n + m < k →
      Even (n + m + k) → (∑ i, a i) = 2 * k → (∑ j, b j) = 2 * k →
      (∀ i, 0 < a i ∧ a i ≤ d i ∧ Even (d i - a i)) →
      (∀ j, 0 < b j ∧ b j ≤ t j ∧ Even (t j - b j)) →
      (∀ (I : Finset (Fin n)) (J : Finset (Fin m)),
        (∑ i ∈ I, a i) ≤ (∑ j ∈ J, b j) →
        (∑ i ∈ I, d i) + (∑ j ∈ J, b j) ≤ (∑ j ∈ J, t j) + (∑ i ∈ I, a i)) → False) →
    ∃ (p q : Flag e → Flag e) (v : Flag e → Fin n) (f : Flag e → Fin m),
      Function.Involutive p ∧ Function.Involutive q ∧
      (∀ x, p x ≠ x ∧ q x ≠ x ∧ p (q x) = q (p x) ∧ p (q x) ≠ x) ∧
      (∀ x, v (p x) = v x ∧ f (q x) = f x) ∧
      (∀ i, #{x | v x = i} = 2 * d i) ∧ (∀ j, #{x | f x = j} = 2 * t j) ∧
      (∀ c : Fin n × Fin m, Even #{x | (v x, f x) = c}) ∧
      (∀ u : Flag e → Bool, (∀ x y, (v x,f x) = (v y,f y) → u x = u y) →
        ((∀ x, u (p x) = u x) → ∀ x y, v x = v y → u x = u y) ∧
        ((∀ x, u (q x) = u x) → ∀ x y, f x = f y → u x = u y)) ∧
      (∀ u : Flag e → Bool, (∀ x y, v x = v y → u x = u y) →
        (∀ x y, f x = f y → u x = u y) → ∀ x y, u x = u y) ∧
      ∃ x, (v (p (q x)), f (p (q x))) = (v x, f x)

theorem ncard_label {A L : Type} [Fintype A] [DecidableEq L] (g : A → L) (y : L) :
    {x | g x = y}.ncard = (univ.filter (fun x => g x = y)).card := by
  rw [← Set.ncard_coe_finset]
  congr 1
  ext x
  simp


theorem extend_even {x y z : ℕ} (h₁ : y ≤ x ∧ Even (x - y))
    (h₂ : z ≤ y ∧ Even (y - z)) : z ≤ x ∧ Even (x - z) := by
  refine ⟨h₂.1.trans h₁.1, ?_⟩
  have heq : x - z = (x - y) + (y - z) := by omega
  rw [heq]
  exact h₁.2.add h₂.2

-- This bound needs no choice of a witness. Above it, an admissible smaller
-- input always exists with the subset inequalities needed by H1.
theorem profiles_bounded (n m : ℕ) :
    ∃ B : ℕ, ∀ (e : ℕ) (d : Fin n → ℕ) (t : Fin m → ℕ), B < e →
      n + m < e → Even (n + m + e) → (∑ i, d i) = 2 * e → (∑ j, t j) = 2 * e →
      (∀ i, 0 < d i) → (∀ j, 0 < t j) →
      ∃ (k : ℕ) (a : Fin n → ℕ) (b : Fin m → ℕ), k < e ∧ n + m < k ∧
        Even (n + m + k) ∧ (∑ i, a i) = 2 * k ∧ (∑ j, b j) = 2 * k ∧
        (∀ i, 0 < a i ∧ a i ≤ d i ∧ Even (d i - a i)) ∧
        (∀ j, 0 < b j ∧ b j ≤ t j ∧ Even (t j - b j)) ∧
        (∀ (I : Finset (Fin n)) (J : Finset (Fin m)),
          (∑ i ∈ I, a i) ≤ (∑ j ∈ J, b j) →
          (∑ i ∈ I, d i) + (∑ j ∈ J, b j) ≤ (∑ j ∈ J, t j) + (∑ i ∈ I, a i)) := by
  classical
  let A : Set (ℕ × (Fin n → ℕ) × (Fin m → ℕ)) := {X |
    n + m < X.1 ∧ Even (n + m + X.1) ∧
    (∑ i, X.2.1 i) = 2 * X.1 ∧ (∑ j, X.2.2 j) = 2 * X.1 ∧
    (∀ i, 0 < X.2.1 i) ∧ (∀ j, 0 < X.2.2 j)}
  let digit (a : ℕ) : ℕ × ℕ × ℕ := (a, a % 2, 1 - a % 2)
  let gap (a b : ℕ) : ℕ × ℕ × ℕ :=
    if a ≤ b then (0, 1, b - a) else (1, 0, a - b)
  let F (X : ℕ × (Fin n → ℕ) × (Fin m → ℕ)) :
      ℕ × (Fin n → ℕ × ℕ × ℕ) × (Fin m → ℕ × ℕ × ℕ) ×
        (Finset (Fin n) × Finset (Fin m) → ℕ × ℕ × ℕ) :=
    (X.1, fun i => digit (X.2.1 i), fun j => digit (X.2.2 j),
      fun s => gap (∑ i ∈ s.1, X.2.1 i) (∑ j ∈ s.2, X.2.2 j))
  let S := F '' A
  let M := {p | Minimal (· ∈ S) p}
  have hM : IsAntichain (· ≤ ·) M := by
    intro p hp q hq hn hle
    exact hn (le_antisymm hle (hq.le_of_le hp.prop hle))
  obtain ⟨B, hB⟩ := ((WellQuasiOrderedLE.finite_of_isAntichain hM).image Prod.fst).bddAbove
  refine ⟨B, ?_⟩
  intro e d t hBe hgt hp ds ts hd ht
  have hs : F (e, d, t) ∈ S := ⟨(e, d, t), ⟨hgt, hp, ds, ts, hd, ht⟩, rfl⟩
  obtain ⟨q, hle, hmin⟩ := (Set.isPWO_of_wellQuasiOrderedLE S).exists_le_minimal hs
  obtain ⟨⟨k, a, b⟩, ⟨hkg, hkp, has, hbs, ha, hb⟩, rfl⟩ := hmin.prop
  have hk : k ≤ B := hB ⟨F (k, a, b), hmin, rfl⟩
  have hdigit {x y : ℕ} (h : digit x ≤ digit y) : x ≤ y ∧ Even (y - x) := by
    have h₁ : x ≤ y := h.1
    have h₂ : x % 2 ≤ y % 2 := h.2.1
    have h₃ : 1 - x % 2 ≤ 1 - y % 2 := h.2.2
    refine ⟨h₁, (Nat.even_iff).mpr ?_⟩
    omega
  refine ⟨k, a, b, hk.trans_lt hBe, hkg, hkp, has, hbs,
    fun i => ⟨ha i, hdigit (hle.2.1 i)⟩, fun j => ⟨hb j, hdigit (hle.2.2.1 j)⟩, ?_⟩
  intro I J hij
  have h := hle.2.2.2 (I, J)
  change gap (∑ i ∈ I, a i) (∑ j ∈ J, b j) ≤
    gap (∑ i ∈ I, d i) (∑ j ∈ J, t j) at h
  unfold gap at h
  rw [if_pos hij] at h
  split at h
  · have hg : (∑ j ∈ J, b j) - (∑ i ∈ I, a i) ≤
        (∑ j ∈ J, t j) - (∑ i ∈ I, d i) := h.2.2
    omega
  · have hbad : 1 ≤ (0 : ℕ) := h.2.1
    omega

theorem main : H1 → H2 → OMA.R_arxiv_2008_00573_R3_H2_R1.H2 := by
  classical
  intro lift base e n m hn hm hnm d t hd ht ds ts hgt hp
  let C (k : ℕ) := ∃ (a : Fin n → ℕ) (b : Fin m → ℕ), n + m < k ∧
    Even (n + m + k) ∧ (∑ i, a i) = 2 * k ∧ (∑ j, b j) = 2 * k ∧
    (∀ i, 0 < a i ∧ a i ≤ d i ∧ Even (d i - a i)) ∧
    (∀ j, 0 < b j ∧ b j ≤ t j ∧ Even (t j - b j)) ∧
    (∀ (I : Finset (Fin n)) (J : Finset (Fin m)),
      (∑ i ∈ I, a i) ≤ (∑ j ∈ J, b j) →
      (∑ i ∈ I, d i) + (∑ j ∈ J, b j) ≤ (∑ j ∈ J, t j) + (∑ i ∈ I, a i))
  have hC : ∃ k, C k := ⟨e, d, t, hgt, hp, ds, ts,
    fun i => ⟨hd i, le_rfl, by simp⟩, fun j => ⟨ht j, le_rfl, by simp⟩,
    fun _ _ _ => by omega⟩
  obtain ⟨a, b, hkg, hkp, has, hbs, ha, hb, hab⟩ := Nat.find_spec hC
  have hmin :
    (∀ (k : ℕ) (a' : Fin n → ℕ) (b' : Fin m → ℕ), k < Nat.find hC → n + m < k →
      Even (n + m + k) → (∑ i, a' i) = 2 * k → (∑ j, b' j) = 2 * k →
      (∀ i, 0 < a' i ∧ a' i ≤ a i ∧ Even (a i - a' i)) →
      (∀ j, 0 < b' j ∧ b' j ≤ b j ∧ Even (b j - b' j)) →
      (∀ (I : Finset (Fin n)) (J : Finset (Fin m)),
        (∑ i ∈ I, a' i) ≤ (∑ j ∈ J, b' j) →
        (∑ i ∈ I, a i) + (∑ j ∈ J, b' j) ≤ (∑ j ∈ J, b j) + (∑ i ∈ I, a' i)) → False) := by
    intro l a' b' hlt hlg hlp has' hbs' ha' hb' hab'
    have hrel i := extend_even (ha i).2 (ha' i).2
    have hrel' j := extend_even (hb j).2 (hb' j).2
    have hl : C l := ⟨a', b', hlg, hlp, has', hbs',
      fun i => ⟨(ha' i).1, (hrel i).1, (hrel i).2⟩,
      fun j => ⟨(hb' j).1, (hrel' j).1, (hrel' j).2⟩, ?_⟩
    · exact (not_lt_of_ge (Nat.find_min' hC hl)) hlt
    · intro I J hs
      have h₁ := hab' I J hs
      have h₂ := hab I J (by omega)
      omega
  obtain ⟨p, q, v, f, hi, hj, hmov, hlab, hv, hf, he, hl, hg, hx⟩ :=
    lift n m (Nat.find hC) e a d b t has hbs ds ts
      (fun i => (ha i).2) (fun j => (hb j).2) hab
      (base (Nat.find hC) n m hn hm hnm a b
        (fun i => (ha i).1) (fun j => (hb j).1) has hbs hkg hkp hmin)
  exact ⟨p, q, v, f, hi, hj, fun x => (hmov x).1, fun x => (hmov x).2.1,
    fun x => (hmov x).2.2.1, fun x => (hmov x).2.2.2, fun x => (hlab x).1,
    fun x => (hlab x).2, fun i => (ncard_label v i).trans (hv i),
    fun j => (ncard_label f j).trans (hf j), fun x => he (v x, f x),
    fun u hu hc => (hl u hc).1 hu, fun u hu hc => (hl u hc).2 hu, hg, hx⟩

end OMA.R_arxiv_2008_00573_R3_H2_R1_H2_R1
