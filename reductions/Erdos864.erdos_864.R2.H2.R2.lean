import OMAReductions.R_Erdos864_erdos_864_R2

-- Reduction Erdos864.erdos_864.R2.H2.R2 of step Erdos864.erdos_864.R2.H2
-- Credit: @MonMothma1ABY

/-!
Distance sets at an even exceptional sum.

The reflection observation is also in the Erdos Problem a Day report on 864.
See https://www.erdosproblemaday.com/report/864 and the paired weights,
off-center bounds and difference estimates in
https://erdosproblems.ai/wiki/research/erdos_864/established_bounds .
The proofs below use integer weights, arbitrary finite shift sets and
a finite error budget for removing points and putting them back.

Measure positive distances X,Y to the left and right of the midpoint.
Every repeated difference is a reflected pair. Thus both sides have
unique positive differences, the same difference on two sides has the
same endpoints, and no such difference is a cross sum. In particular
their intersection B is Sidon and avoids x+y+z=w.

H1 concerns one dispersed Sidon set with this avoidance property.
It suffices even when a small proportion of points lack partners.
H2 concerns pairs with both a substantial intersection and a substantial
number of unmatched points. The extra hypotheses record consequences
of the window estimates. All cutoffs are allowed to depend on k.

In both statements overlap B m counts ordered pairs of distinct shifts
in [0,m) whose difference occurs in B. All estimates are eventual in
cardinality. The constants are not intended as bounds at small sizes.
-/

namespace OMA.R_Erdos864_erdos_864_R2_H2_R2

open scoped Classical
open Finset Filter

def H1 : Prop :=
  let pairs (A : Finset ℕ) (i j : ℕ) :=
    (A ×ˢ A).filter (fun p => p.1+i=p.2+j)
  let isolated (B : Finset ℕ) : Prop :=
    (∀ x ∈ B, ∀ y ∈ B, ∀ z ∈ B, ∀ w ∈ B, x<y → x+w=y+z → x=z) ∧
    (∀ x ∈ B, ∀ y ∈ B, ∀ z ∈ B, x+y+z ∉ B)
  let dispersed (B : Finset ℕ) (k L : ℕ) : Prop :=
    ∀ a d : ℕ, 3*d ≤ 2*L → B.card < 12*k*(B \ Icc a (a+d)).card
  let residues (X : Finset ℕ) (q : ℕ) := (X.image (fun a => a%q)).card
  let fullSingle (X : Finset ℕ) (k : ℕ) : Prop :=
    ∀ q : ℕ, 0<q → 1000*k^2*q ≤ X.card → 2*q < 3*residues X q
  let seen (B : Finset ℕ) (i j : ℕ) : ℕ :=
    if i≠j ∧ (pairs B i j).Nonempty then 1 else 0
  let overlap (B : Finset ℕ) (m : ℕ) := ∑ i ∈ range m, ∑ j ∈ range m, seen B i j
  let denseLengths (X : Finset ℕ) (k : ℕ) : Prop :=
    ∀ m : ℕ, 12*k*(X.card+1) ≤ m → 25000*k^2*m ≤ X.card^2 →
      2*m^2 < 3*overlap X m
  ∀ k : ℕ, 0<k → ∃ b₀ : ℕ, ∀ (L : ℕ) (B : Finset ℕ), B ⊆ Icc 1 L →
    b₀ ≤ B.card → isolated B → dispersed B k L → fullSingle B k → denseLengths B k →
    6*k*B.card^2 ≤ (4*k+1)*L

def H2 : Prop :=
  ∀ k : ℕ, 0<k → ∃ u₀ : ℕ, ∀ (L J : ℕ) (X Y : Finset ℕ),
  let u := X.card+Y.card
  let N := L+J
  let B := X ∩ Y
  let Q := 100000*k^2
  let m := 6*k*(u+1)
  let edge (x y : ℕ) := (x ∈ X ∧ y ∈ X) ∨ (x ∈ Y ∧ y ∈ Y)
  let width (Z : Finset ℕ) :=
    ((Z ×ˢ range m).image (fun p => p.1+p.2)).card
  let support (V W : Finset ℕ) (q : ℕ) :=
    ((V.image (fun x => (L-x)%q)) ∪ (W.image (fun y => (L+y)%q))).card
  let seen (i j : ℕ) : ℕ :=
    if i≠j ∧ ((B ×ˢ B).filter (fun p => p.1+i=p.2+j)).Nonempty then 1 else 0
  X ⊆ Icc 1 L → Y ⊆ Icc 1 J →
  ((∀ x y z w : ℕ, x<y → edge x y → edge z w → x+w=y+z → x=z) ∧
    (∀ x y : ℕ, edge x y → ∀ z ∈ X, ∀ w ∈ Y, x+z+w ≠ y)) →
  u₀ ≤ u → 2*u < 9*B.card → u < 48*k*(u-2*B.card) →
  ((∀ a d : ℕ, 6*d ≤ N → u < 24*k*(B \ Icc a (a+d)).card) ∧
    (∀ a b d e : ℕ, 3*(d+e) ≤ 2*N →
      u < 24*k*((X \ Icc a (a+d)).card+(Y \ Icc b (b+e)).card))) →
  (∀ q : ℕ, 0<q → 1000*(2*k)^2*q+1 ≤ u →
    4*q < 3*(support X Y q + support B B q)) →
  (N+6*m < 6*width B ∧ 4*N+12*m < 3*(width X + width Y + 2*width B)) →
  (∀ t : ℕ, 12*k*(u+1) ≤ t → 25000*k^2*t ≤ u^2 →
    t^2 < 3*(∑ i ∈ range t, ∑ j ∈ range t, seen i j)) →
  (∀ a d : ℕ, B ⊆ Icc a (a+d) → (4*Q+1)*B.card^2 ≤ 4*Q*d) →
  6*k*u^2 ≤ (8*k+1)*N

lemma swap_or :
  let rep (A : Finset ℕ) (s : ℕ) := (A ×ˢ A).filter (fun p => p.1 ≤ p.2 ∧ p.1 + p.2 = s)
  let uniqueOff (A : Finset ℕ) (s : ℕ) : Prop :=
    ∀ n : ℕ, 1 < (rep A n).card → n = s
  ∀ {A : Finset ℕ} {s : ℕ} {a : ℕ} {b : ℕ} {c : ℕ} {d : ℕ} (_hu : uniqueOff A s)
      (_ha : a ∈ A) (_hb : b ∈ A) (_hc : c ∈ A) (_hd : d ∈ A) (_he : a+b=c+d), (a=c ∧ b=d) ∨ (a=d ∧ b=c) ∨ a+b=s := by
  intro rep uniqueOff
  -- Equal differences reflect in the exceptional sum.
  have rep_mem {A : Finset ℕ} {a : ℕ} {b : ℕ} (ha : a ∈ A) (hb : b ∈ A) :
      (min a b,max a b) ∈ rep A (a+b) := by
    rcases le_total a b with h|h
    · simp [rep,ha,hb,h]
    · simp [rep,ha,hb,h,add_comm]
  have sort_eq {a : ℕ} {b : ℕ} {c : ℕ} {d : ℕ} (h : (min a b,max a b) = (min c d,max c d)) :
      (a=c ∧ b=d) ∨ (a=d ∧ b=c) := by
    rcases le_total a b with hab|hab <;> rcases le_total c d with hcd|hcd <;>
      simp only [Prod.mk.injEq] at h <;> omega
  have swap_or {A : Finset ℕ} {s : ℕ} {a : ℕ} {b : ℕ} {c : ℕ} {d : ℕ} (hu : uniqueOff A s)
      (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A) (hd : d ∈ A) (he : a+b=c+d) :
      (a=c ∧ b=d) ∨ (a=d ∧ b=c) ∨ a+b=s := by
    by_cases h : (min a b,max a b) = (min c d,max c d)
    · exact (sort_eq h).imp_right Or.inl
    right
    right
    apply hu
    have hh := rep_mem hc hd
    rw [← he] at hh
    exact one_lt_card.mpr ⟨_,rep_mem ha hb,_,hh,h⟩
  exact @swap_or

lemma in_pairs :
  let pairs (A : Finset ℕ) (i j : ℕ) :=
    (A ×ˢ A).filter (fun p => p.1+i=p.2+j)
  ∀ {A : Finset ℕ} {i : ℕ} {j : ℕ} {p : ℕ × ℕ}, p ∈ pairs A i j ↔
      p.1 ∈ A ∧ p.2 ∈ A ∧ p.1+i=p.2+j := by
  intro pairs
  have in_pairs {A : Finset ℕ} {i : ℕ} {j : ℕ} {p : ℕ × ℕ} : p ∈ pairs A i j ↔
      p.1 ∈ A ∧ p.2 ∈ A ∧ p.1+i=p.2+j := by simp [pairs,and_assoc]
  exact @in_pairs

lemma pair_alt :
  let rep (A : Finset ℕ) (s : ℕ) := (A ×ˢ A).filter (fun p => p.1 ≤ p.2 ∧ p.1 + p.2 = s)
  let uniqueOff (A : Finset ℕ) (s : ℕ) : Prop :=
    ∀ n : ℕ, 1 < (rep A n).card → n = s
  let pairs (A : Finset ℕ) (i j : ℕ) :=
    (A ×ˢ A).filter (fun p => p.1+i=p.2+j)
  ∀ {A : Finset ℕ} {s : ℕ} {i : ℕ} {j : ℕ} (_hu : uniqueOff A s) (_hne : i ≠ j)
      {p q : ℕ × ℕ} (_hp : p ∈ pairs A i j) (_hq : q ∈ pairs A i j) (_h : p ≠ q), p.1+q.2=s ∧ p.2+q.1=s := by
  intro rep uniqueOff pairs
  have in_pairs : ∀ {A : Finset ℕ} {i : ℕ} {j : ℕ} {p : ℕ × ℕ}, p ∈ pairs A i j ↔
      p.1 ∈ A ∧ p.2 ∈ A ∧ p.1+i=p.2+j := @in_pairs
  have swap_or : ∀ {A : Finset ℕ} {s : ℕ} {a : ℕ} {b : ℕ} {c : ℕ} {d : ℕ} (_hu : uniqueOff A s)
      (_ha : a ∈ A) (_hb : b ∈ A) (_hc : c ∈ A) (_hd : d ∈ A) (_he : a+b=c+d), (a=c ∧ b=d) ∨ (a=d ∧ b=c) ∨ a+b=s := @swap_or
  have reflection {A : Finset ℕ} {s : ℕ} {a : ℕ} {b : ℕ} {c : ℕ} {d : ℕ} {i : ℕ} {j : ℕ} (hu : uniqueOff A s) (hne : i ≠ j)
      (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A) (hd : d ∈ A)
      (h : a+i=b+j) (k : c+i=d+j) :
      (a=c ∧ b=d) ∨ (a+d=s ∧ b+c=s) := by
    rcases swap_or hu ha hd hc hb (by omega) with e|e|e <;> omega
  have pair_alt {A : Finset ℕ} {s : ℕ} {i : ℕ} {j : ℕ} (hu : uniqueOff A s) (hne : i ≠ j)
      {p q : ℕ × ℕ} (hp : p ∈ pairs A i j) (hq : q ∈ pairs A i j) (h : p ≠ q) :
      p.1+q.2=s ∧ p.2+q.1=s := by
    obtain ⟨ha,hb,e⟩ := in_pairs.mp hp
    obtain ⟨hc,hd,f⟩ := in_pairs.mp hq
    exact (reflection hu hne ha hb hc hd e f).resolve_left (fun t => h (Prod.ext t.1 t.2))
  exact @pair_alt

lemma pair_cap :
  let rep (A : Finset ℕ) (s : ℕ) := (A ×ˢ A).filter (fun p => p.1 ≤ p.2 ∧ p.1 + p.2 = s)
  let uniqueOff (A : Finset ℕ) (s : ℕ) : Prop :=
    ∀ n : ℕ, 1 < (rep A n).card → n = s
  let pairs (A : Finset ℕ) (i j : ℕ) :=
    (A ×ˢ A).filter (fun p => p.1+i=p.2+j)
  ∀ {A : Finset ℕ} {s : ℕ} {i : ℕ} {j : ℕ} (_hu : uniqueOff A s) (_hne : i ≠ j), (pairs A i j).card ≤ 2 := by
  intro rep uniqueOff pairs
  have pair_alt : ∀ {A : Finset ℕ} {s : ℕ} {i : ℕ} {j : ℕ} (_hu : uniqueOff A s) (_hne : i ≠ j)
      {p q : ℕ × ℕ} (_hp : p ∈ pairs A i j) (_hq : q ∈ pairs A i j) (_h : p ≠ q), p.1+q.2=s ∧ p.2+q.1=s := @pair_alt
  have pair_cap {A : Finset ℕ} {s : ℕ} {i : ℕ} {j : ℕ} (hu : uniqueOff A s) (hne : i ≠ j) : (pairs A i j).card ≤ 2 := by
    by_cases h : (pairs A i j).Nonempty
    · obtain ⟨p,hp⟩ := h
      have hsub : pairs A i j ⊆ {p,(s-p.2,s-p.1)} := by
        intro q hq
        by_cases ht : p=q
        · exact mem_insert.mpr (Or.inl ht.symm)
        have he := pair_alt hu hne hp hq ht
        exact mem_insert.mpr (Or.inr (mem_singleton.mpr (Prod.ext (by simp; omega) (by simp; omega))))
      exact (card_le_card hsub).trans ((card_insert_le _ _).trans (by simp))
    simp [not_nonempty_iff_eq_empty.mp h]
  exact @pair_cap

lemma weight_le :
  let reflected (A : Finset ℕ) (s : ℕ) := A.filter (fun a => ∃ b ∈ A, a+b=s)
  let weight (A : Finset ℕ) (s a : ℕ) : ℕ := if a ∈ reflected A s then 12 else 17
  ∀ (A : Finset ℕ) (s a : ℕ), weight A s a ≤ 17 := by
  intro reflected weight
  have weight_le (A : Finset ℕ) (s a : ℕ) : weight A s a ≤ 17 := by
    unfold weight
    split <;> decide
  exact @weight_le

lemma mass_eq :
  let reflected (A : Finset ℕ) (s : ℕ) := A.filter (fun a => ∃ b ∈ A, a+b=s)
  let weight (A : Finset ℕ) (s a : ℕ) : ℕ := if a ∈ reflected A s then 12 else 17
  let mass (A : Finset ℕ) (s : ℕ) := ∑ a ∈ A, weight A s a
  ∀ (A : Finset ℕ) (s : ℕ), mass A s + 5*(reflected A s).card = 17*A.card := by
  intro reflected weight mass
  have mass_eq (A : Finset ℕ) (s : ℕ) :
      mass A s + 5*(reflected A s).card = 17*A.card := by
    have he : A.filter (fun a => a ∈ reflected A s) = reflected A s := by
      ext a
      simp [reflected]
    have h : (∑ a ∈ A, if a ∈ reflected A s then (5:ℕ) else 0) =
        5*(reflected A s).card := by
      rw [← sum_filter,he,sum_const,smul_eq_mul,mul_comm]
    unfold mass
    rw [← h,← sum_add_distrib]
    refine (sum_congr rfl (g := fun _ => 17) ?_).trans ?_
    · intro a _
      unfold weight
      split <;> decide
    · rw [sum_const,smul_eq_mul,mul_comm]
  exact @mass_eq

lemma inside :
  ∀ {A : Finset ℕ} {N : ℕ} {a : ℕ} {i : ℕ} {m : ℕ} (_hA : A ⊆ Icc 1 N) (_ha : a ∈ A) (_hi : i ∈ range m), a+i ∈ range (N+m) := by
  have inside {A : Finset ℕ} {N : ℕ} {a : ℕ} {i : ℕ} {m : ℕ} (hA : A ⊆ Icc 1 N) (ha : a ∈ A) (hi : i ∈ range m) :
      a+i ∈ range (N+m) := by
    exact mem_range.mpr (Nat.add_lt_add_of_le_of_lt (mem_Icc.mp (hA ha)).2 (mem_range.mp hi))
  exact @inside

lemma window_bound :
  let rep (A : Finset ℕ) (s : ℕ) := (A ×ˢ A).filter (fun p => p.1 ≤ p.2 ∧ p.1 + p.2 = s)
  let uniqueOff (A : Finset ℕ) (s : ℕ) : Prop :=
    ∀ n : ℕ, 1 < (rep A n).card → n = s
  let reflected (A : Finset ℕ) (s : ℕ) := A.filter (fun a => ∃ b ∈ A, a+b=s)
  let weight (A : Finset ℕ) (s a : ℕ) : ℕ := if a ∈ reflected A s then 12 else 17
  let mass (A : Finset ℕ) (s : ℕ) := ∑ a ∈ A, weight A s a
  ∀ {A : Finset ℕ} {s : ℕ} {N : ℕ} {m : ℕ} (_hA : A ⊆ Icc 1 N) (_hu : uniqueOff A s) (_hm : 0 < m), m*(mass A s)^2 ≤ (N+m)*289*(m+A.card) := by
  intro rep uniqueOff reflected weight mass
  let pairs (A : Finset ℕ) (i j : ℕ) :=
    (A ×ˢ A).filter (fun p => p.1+i=p.2+j)
  let cost (A : Finset ℕ) (s i j : ℕ) :=
    ∑ p ∈ pairs A i j, weight A s p.1 * weight A s p.2
  let slice (A : Finset ℕ) (s i t : ℕ) :=
    ∑ a ∈ A, if a+i=t then weight A s a else 0
  let window (A : Finset ℕ) (s m t : ℕ) :=
    ∑ i ∈ range m, slice A s i t
  have inside : ∀ {A : Finset ℕ} {N : ℕ} {a : ℕ} {i : ℕ} {m : ℕ} (_hA : A ⊆ Icc 1 N) (_ha : a ∈ A) (_hi : i ∈ range m), a+i ∈ range (N+m) := @inside
  have in_pairs : ∀ {A : Finset ℕ} {i : ℕ} {j : ℕ} {p : ℕ × ℕ}, p ∈ pairs A i j ↔
      p.1 ∈ A ∧ p.2 ∈ A ∧ p.1+i=p.2+j := @in_pairs
  have weight_le : ∀ (A : Finset ℕ) (s a : ℕ), weight A s a ≤ 17 := @weight_le
  have pair_cap : ∀ {A : Finset ℕ} {s : ℕ} {i : ℕ} {j : ℕ} (_hu : uniqueOff A s) (_hne : i ≠ j), (pairs A i j).card ≤ 2 := @pair_cap
  have pair_alt : ∀ {A : Finset ℕ} {s : ℕ} {i : ℕ} {j : ℕ} (_hu : uniqueOff A s) (_hne : i ≠ j)
      {p q : ℕ × ℕ} (_hp : p ∈ pairs A i j) (_hq : q ∈ pairs A i j) (_h : p ≠ q), p.1+q.2=s ∧ p.2+q.1=s := @pair_alt
  -- The product cost on a double occurrence is at most twice 12 squared.
  have pair_weight {A : Finset ℕ} {s : ℕ} {i : ℕ} {j : ℕ} (hu : uniqueOff A s) (hne : i ≠ j)
      (hcard : 1 < (pairs A i j).card) {p : ℕ × ℕ} (hp : p ∈ pairs A i j) :
      weight A s p.1 * weight A s p.2 = 144 := by
    obtain ⟨q,hq,t,ht,hqt⟩ := one_lt_card.mp hcard
    have hex : ∃ w ∈ pairs A i j, p ≠ w := by
      by_cases h : p=q
      · exact ⟨t,ht,h.symm ▸ hqt⟩
      exact ⟨q,hq,h⟩
    obtain ⟨w,hw,hne'⟩ := hex
    obtain ⟨h₁,h₂⟩ := pair_alt hu hne hp hw hne'
    have hx := in_pairs.mp hp
    have hy := in_pairs.mp hw
    have hr : p.1 ∈ reflected A s := mem_filter.mpr ⟨hx.1,w.2,hy.2.1,h₁⟩
    have hr' : p.2 ∈ reflected A s := mem_filter.mpr ⟨hx.2.1,w.1,hy.1,h₂⟩
    simp only [weight,if_pos hr,if_pos hr']
  have cost_off {A : Finset ℕ} {s : ℕ} {i : ℕ} {j : ℕ} (hu : uniqueOff A s) (hne : i ≠ j) : cost A s i j ≤ 289 := by
    unfold cost
    by_cases hcard : 1 < (pairs A i j).card
    · have h := sum_le_card_nsmul (pairs A i j) (fun p => weight A s p.1 * weight A s p.2) 144
        (fun p hp => (pair_weight hu hne hcard hp).le)
      rw [smul_eq_mul] at h
      have hn := pair_cap hu hne
      omega
    · have h := sum_le_card_nsmul (pairs A i j) (fun p => weight A s p.1 * weight A s p.2) (17*17)
        (fun p _ => Nat.mul_le_mul (weight_le A s p.1) (weight_le A s p.2))
      rw [smul_eq_mul] at h
      omega
  have cost_diag (A : Finset ℕ) (s i : ℕ) : cost A s i i ≤ 289*A.card := by
    have hh : pairs A i i ⊆ A.image (fun a => (a,a)) := by
      rintro ⟨a,b⟩ hp
      obtain ⟨ha,_,he⟩ := in_pairs.mp hp
      exact mem_image.mpr ⟨a,ha,Prod.ext rfl (Nat.add_right_cancel he)⟩
    have h := sum_le_card_nsmul (pairs A i i) (fun p => weight A s p.1 * weight A s p.2) (17*17)
        (fun p _ => Nat.mul_le_mul (weight_le A s p.1) (weight_le A s p.2))
    have hcard := (card_le_card hh).trans card_image_le
    rw [smul_eq_mul] at h
    unfold cost
    omega
  have cost_row {A : Finset ℕ} {s : ℕ} (hu : uniqueOff A s) (m i : ℕ) (hi : i ∈ range m) :
      ∑ j ∈ range m, cost A s i j ≤ 289*(m+A.card) := by
    have he : ∀ j ∈ range m, cost A s i j ≤ 289 + if i=j then 289*A.card else 0 := by
      intro j _
      by_cases h : i=j
      · subst j
        rw [if_pos rfl]
        exact (cost_diag A s i).trans (Nat.le_add_left _ _)
      · rw [if_neg h,add_zero]
        exact cost_off hu h
    refine (sum_le_sum he).trans ?_
    rw [sum_add_distrib,sum_const,card_range,smul_eq_mul,sum_ite_eq,if_pos hi]
    exact le_of_eq (by ring)
  -- First and second moments for the weighted sliding window.
  have window_sum {A : Finset ℕ} {N : ℕ} (hA : A ⊆ Icc 1 N) (s m : ℕ) :
      ∑ t ∈ range (N+m), window A s m t = m * mass A s := by
    unfold window
    rw [sum_comm]
    refine (sum_congr rfl (g := fun _ => mass A s) ?_).trans ?_
    · intro i hi
      unfold slice
      rw [sum_comm]
      exact sum_congr rfl (fun a ha => by rw [sum_ite_eq,if_pos (inside hA ha hi)])
    · rw [sum_const,card_range,smul_eq_mul]
  have slice_dot {A : Finset ℕ} {N : ℕ} {i : ℕ} {m : ℕ} (hA : A ⊆ Icc 1 N) (hi : i ∈ range m) (s j : ℕ) :
      ∑ t ∈ range (N+m), slice A s i t * slice A s j t = cost A s i j := by
    unfold cost pairs
    rw [sum_filter,sum_product]
    simp only [slice,sum_mul_sum]
    rw [sum_comm]
    refine sum_congr rfl (fun a ha => ?_)
    rw [sum_comm]
    refine sum_congr rfl (fun b _ => ?_)
    simp only [ite_mul,zero_mul]
    rw [sum_ite_eq,if_pos (inside hA ha hi),mul_ite,mul_zero]
    exact if_congr eq_comm rfl rfl
  have window_sq {A : Finset ℕ} {s : ℕ} {N : ℕ} (hA : A ⊆ Icc 1 N) (hu : uniqueOff A s) (m : ℕ) :
      ∑ t ∈ range (N+m), window A s m t ^ 2 ≤ m*(289*(m+A.card)) := by
    simp only [window,sq,sum_mul_sum]
    rw [sum_comm]
    refine (sum_le_sum (g := fun _ => 289*(m+A.card)) ?_).trans ?_
    · intro i hi
      rw [sum_comm]
      refine le_trans ?_ (cost_row hu m i hi)
      exact le_of_eq (sum_congr rfl (fun j _ => slice_dot hA hi s j))
    · rw [sum_const,card_range,smul_eq_mul]
  have window_bound {A : Finset ℕ} {s : ℕ} {N : ℕ} {m : ℕ} (hA : A ⊆ Icc 1 N) (hu : uniqueOff A s) (hm : 0 < m) :
      m*(mass A s)^2 ≤ (N+m)*289*(m+A.card) := by
    have h := sum_mul_sq_le_sq_mul_sq (range (N+m)) (fun _ => (1:ℕ)) (window A s m)
    simp only [one_mul,one_pow,sum_const,card_range,smul_eq_mul,mul_one,window_sum hA] at h
    apply Nat.le_of_mul_le_mul_left _ hm
    calc
      _ = (m*mass A s)^2 := by ring
      _ ≤ (N+m)*(m*(289*(m+A.card))) :=
        h.trans (Nat.mul_le_mul_left _ (window_sq hA hu m))
      _ = _ := by ring
  exact @window_bound

lemma scaled :
  let rep (A : Finset ℕ) (s : ℕ) := (A ×ˢ A).filter (fun p => p.1 ≤ p.2 ∧ p.1 + p.2 = s)
  let uniqueOff (A : Finset ℕ) (s : ℕ) : Prop :=
    ∀ n : ℕ, 1 < (rep A n).card → n = s
  let reflected (A : Finset ℕ) (s : ℕ) := A.filter (fun a => ∃ b ∈ A, a+b=s)
  let weight (A : Finset ℕ) (s a : ℕ) : ℕ := if a ∈ reflected A s then 12 else 17
  let mass (A : Finset ℕ) (s : ℕ) := ∑ a ∈ A, weight A s a
  ∀ {A : Finset ℕ} {s : ℕ} {N : ℕ} (_hA : A ⊆ Icc 1 N) (_hu : uniqueOff A s) {k : ℕ} (_hk : 0<k), k*(mass A s)^2 ≤ 289*(k+1)*(N+k*A.card) := by
  intro rep uniqueOff reflected weight mass
  have window_bound : ∀ {A : Finset ℕ} {s : ℕ} {N : ℕ} {m : ℕ} (_hA : A ⊆ Icc 1 N) (_hu : uniqueOff A s) (_hm : 0 < m), m*(mass A s)^2 ≤ (N+m)*289*(m+A.card) := @window_bound
  have scaled {A : Finset ℕ} {s : ℕ} {N : ℕ} (hA : A ⊆ Icc 1 N) (hu : uniqueOff A s) {k : ℕ} (hk : 0<k) :
      k*(mass A s)^2 ≤ 289*(k+1)*(N+k*A.card) := by
    by_cases h : A.card=0
    · have he := card_eq_zero.mp h
      simp [he,mass]
    have ha := Nat.pos_of_ne_zero h
    have hw := window_bound hA hu (Nat.mul_pos hk ha)
    apply Nat.le_of_mul_le_mul_left _ ha
    calc
      _ = k*A.card*mass A s^2 := by ring
      _ ≤ _ := hw
      _ = _ := by ring
  exact @scaled

-- Work next with an arbitrary finite set of shifts.
lemma in_plus :
  let plus (A T : Finset ℕ) := (A ×ˢ T).image (fun p => p.1 + p.2)
  ∀ {A : Finset ℕ} {a : ℕ} {i : ℕ} {T : Finset ℕ} (_ha : a ∈ A) (_hi : i ∈ T), a+i ∈ plus A T := by
  intro plus
  have in_plus {A : Finset ℕ} {a : ℕ} {i : ℕ} {T : Finset ℕ} (ha : a ∈ A) (hi : i ∈ T) : a+i ∈ plus A T :=
    mem_image.mpr ⟨(a,i),mem_product.mpr ⟨ha,hi⟩,rfl⟩
  exact @in_plus

lemma charge_le :
  let pairs (A : Finset ℕ) (i j : ℕ) :=
    (A ×ˢ A).filter (fun p => p.1+i=p.2+j)
  let rate (Q : Finset ℕ) (x : ℕ) : ℕ := if x ∈ Q then 1 else 2
  let charge (A Q : Finset ℕ) (i j : ℕ) := ∑ p ∈ pairs A i j, rate Q (p.1+i)
  ∀ (A Q : Finset ℕ) (i j : ℕ), charge A Q i j ≤ (pairs A i j).card*2 := by
  intro pairs rate charge
  have charge_le (A Q : Finset ℕ) (i j : ℕ) :
      charge A Q i j ≤ (pairs A i j).card*2 := by
    rw [← smul_eq_mul]
    apply sum_le_card_nsmul
    intro p _
    unfold rate
    split <;> decide
  exact @charge_le

lemma freq_sum :
  let plus (A T : Finset ℕ) := (A ×ˢ T).image (fun p => p.1 + p.2)
  let hits (A : Finset ℕ) (i t : ℕ) := ∑ a ∈ A, if a+i=t then (1:ℕ) else 0
  let freq (A T : Finset ℕ) (t : ℕ) := ∑ i ∈ T, hits A i t
  ∀ (A T : Finset ℕ), ∑ t ∈ plus A T, freq A T t = T.card*A.card := by
  intro plus hits freq
  have in_plus : ∀ {A : Finset ℕ} {a : ℕ} {i : ℕ} {T : Finset ℕ} (_ha : a ∈ A) (_hi : i ∈ T), a+i ∈ plus A T := @in_plus
  have freq_sum (A T : Finset ℕ) :
      ∑ t ∈ plus A T, freq A T t = T.card*A.card := by
    unfold freq
    rw [sum_comm]
    refine (sum_congr rfl (g := fun _ => A.card) ?_).trans ?_
    · intro i hi
      unfold hits
      rw [sum_comm]
      refine (sum_congr rfl (g := fun _ => 1) ?_).trans ?_
      · intro a ha
        rw [sum_ite_eq,if_pos (in_plus ha hi)]
      rw [sum_const,smul_eq_mul,mul_one]
    · rw [sum_const,smul_eq_mul]
  exact @freq_sum

lemma hits_dot :
  let pairs (A : Finset ℕ) (i j : ℕ) :=
    (A ×ˢ A).filter (fun p => p.1+i=p.2+j)
  let plus (A T : Finset ℕ) := (A ×ˢ T).image (fun p => p.1 + p.2)
  let rate (Q : Finset ℕ) (x : ℕ) : ℕ := if x ∈ Q then 1 else 2
  let charge (A Q : Finset ℕ) (i j : ℕ) := ∑ p ∈ pairs A i j, rate Q (p.1+i)
  let hits (A : Finset ℕ) (i t : ℕ) := ∑ a ∈ A, if a+i=t then (1:ℕ) else 0
  ∀ {i : ℕ} {T : Finset ℕ} (A Q : Finset ℕ) (_hi : i ∈ T) (j : ℕ), ∑ t ∈ plus A T, rate Q t * (hits A i t * hits A j t) = charge A Q i j := by
  intro pairs plus rate charge hits
  have in_plus : ∀ {A : Finset ℕ} {a : ℕ} {i : ℕ} {T : Finset ℕ} (_ha : a ∈ A) (_hi : i ∈ T), a+i ∈ plus A T := @in_plus
  have hits_dot {i : ℕ} {T : Finset ℕ} (A Q : Finset ℕ) (hi : i ∈ T) (j : ℕ) :
      ∑ t ∈ plus A T, rate Q t * (hits A i t * hits A j t) = charge A Q i j := by
    unfold charge pairs
    rw [sum_filter,sum_product]
    simp only [hits,sum_mul_sum]
    simp only [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl (fun a ha => ?_)
    rw [sum_comm]
    refine sum_congr rfl (fun b _ => ?_)
    simp only [ite_mul,zero_mul,one_mul]
    simp only [mul_ite,mul_zero,mul_one]
    rw [sum_ite_eq,if_pos (in_plus ha hi)]
    exact if_congr eq_comm rfl rfl
  exact @hits_dot

lemma expansion :
  let rep (A : Finset ℕ) (s : ℕ) := (A ×ˢ A).filter (fun p => p.1 ≤ p.2 ∧ p.1 + p.2 = s)
  let uniqueOff (A : Finset ℕ) (s : ℕ) : Prop :=
    ∀ n : ℕ, 1 < (rep A n).card → n = s
  let reflected (A : Finset ℕ) (s : ℕ) := A.filter (fun a => ∃ b ∈ A, a+b=s)
  let plus (A T : Finset ℕ) := (A ×ˢ T).image (fun p => p.1 + p.2)
  ∀ {A : Finset ℕ} {s : ℕ} (_hu : uniqueOff A s) (T : Finset ℕ), T.card*A.card^2 ≤ ((plus A T).card+(plus (reflected A s) T).card)*(T.card+A.card) := by
  intro rep uniqueOff reflected plus
  let pairs (A : Finset ℕ) (i j : ℕ) :=
    (A ×ˢ A).filter (fun p => p.1+i=p.2+j)
  let rate (Q : Finset ℕ) (x : ℕ) : ℕ := if x ∈ Q then 1 else 2
  let charge (A Q : Finset ℕ) (i j : ℕ) := ∑ p ∈ pairs A i j, rate Q (p.1+i)
  let hits (A : Finset ℕ) (i t : ℕ) := ∑ a ∈ A, if a+i=t then (1:ℕ) else 0
  let freq (A T : Finset ℕ) (t : ℕ) := ∑ i ∈ T, hits A i t
  have freq_sum : ∀ (A T : Finset ℕ), ∑ t ∈ plus A T, freq A T t = T.card*A.card := @freq_sum
  have hits_dot : ∀ {i : ℕ} {T : Finset ℕ} (A Q : Finset ℕ) (_hi : i ∈ T) (j : ℕ), ∑ t ∈ plus A T, rate Q t * (hits A i t * hits A j t) = charge A Q i j := @hits_dot
  have in_pairs : ∀ {A : Finset ℕ} {i : ℕ} {j : ℕ} {p : ℕ × ℕ}, p ∈ pairs A i j ↔
      p.1 ∈ A ∧ p.2 ∈ A ∧ p.1+i=p.2+j := @in_pairs
  have charge_le : ∀ (A Q : Finset ℕ) (i j : ℕ), charge A Q i j ≤ (pairs A i j).card*2 := @charge_le
  have pair_alt : ∀ {A : Finset ℕ} {s : ℕ} {i : ℕ} {j : ℕ} (_hu : uniqueOff A s) (_hne : i ≠ j)
      {p q : ℕ × ℕ} (_hp : p ∈ pairs A i j) (_hq : q ∈ pairs A i j) (_h : p ≠ q), p.1+q.2=s ∧ p.2+q.1=s := @pair_alt
  have pair_cap : ∀ {A : Finset ℕ} {s : ℕ} {i : ℕ} {j : ℕ} (_hu : uniqueOff A s) (_hne : i ≠ j), (pairs A i j).card ≤ 2 := @pair_cap
  have in_plus : ∀ {A : Finset ℕ} {a : ℕ} {i : ℕ} {T : Finset ℕ} (_ha : a ∈ A) (_hi : i ∈ T), a+i ∈ plus A T := @in_plus
  have reflected_sub {A : Finset ℕ} {s : ℕ} {T : Finset ℕ} : plus (reflected A s) T ⊆ plus A T := by
    intro x hx
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
    exact in_plus (mem_filter.mp (mem_product.mp hp).1).1 (mem_product.mp hp).2
  have charge_off {A : Finset ℕ} {s : ℕ} {i : ℕ} {j : ℕ} {T : Finset ℕ} (hu : uniqueOff A s) (hi : i ∈ T) (hne : i ≠ j) :
      charge A (plus (reflected A s) T) i j ≤ 2 := by
    by_cases hcard : 1 < (pairs A i j).card
    · have he : ∀ p ∈ pairs A i j, rate (plus (reflected A s) T) (p.1+i) ≤ 1 := by
        intro p hp
        obtain ⟨q,hq,t,ht,hqt⟩ := one_lt_card.mp hcard
        have hex : ∃ w ∈ pairs A i j, p ≠ w := by
          by_cases h : p=q
          · exact ⟨t,ht,h.symm ▸ hqt⟩
          exact ⟨q,hq,h⟩
        obtain ⟨w,hw,hne'⟩ := hex
        have hr : p.1 ∈ reflected A s := mem_filter.mpr
          ⟨(in_pairs.mp hp).1,w.2,(in_pairs.mp hw).2.1,(pair_alt hu hne hp hw hne').1⟩
        unfold rate
        rw [if_pos (in_plus hr hi)]
      have h := sum_le_card_nsmul _ _ _ he
      rw [smul_eq_mul,mul_one] at h
      exact h.trans (pair_cap hu hne)
    exact (charge_le _ _ _ _).trans (by omega)
  have charge_diag (A Q : Finset ℕ) (i : ℕ) : charge A Q i i ≤ A.card*2 := by
    have hh : pairs A i i ⊆ A.image (fun a => (a,a)) := by
      rintro ⟨a,b⟩ hp
      obtain ⟨ha,_,he⟩ := in_pairs.mp hp
      exact mem_image.mpr ⟨a,ha,Prod.ext rfl (Nat.add_right_cancel he)⟩
    exact (charge_le _ _ _ _).trans (Nat.mul_le_mul_right _ ((card_le_card hh).trans card_image_le))
  have charge_row {A : Finset ℕ} {s : ℕ} {i : ℕ} {T : Finset ℕ} (hu : uniqueOff A s) (hi : i ∈ T) :
      ∑ j ∈ T, charge A (plus (reflected A s) T) i j ≤ 2*(T.card+A.card) := by
    have he : ∀ j ∈ T, charge A (plus (reflected A s) T) i j ≤
        2 + if i=j then A.card*2 else 0 := by
      intro j _
      by_cases h : i=j
      · subst j
        rw [if_pos rfl]
        exact (charge_diag _ _ _).trans (Nat.le_add_left _ _)
      · rw [if_neg h,add_zero]
        exact charge_off hu hi h
    refine (sum_le_sum he).trans ?_
    rw [sum_add_distrib,sum_const,smul_eq_mul,sum_ite_eq,if_pos hi]
    exact le_of_eq (by ring)
  have freq_sq {A : Finset ℕ} {s : ℕ} (hu : uniqueOff A s) (T : Finset ℕ) :
      ∑ t ∈ plus A T, rate (plus (reflected A s) T) t * freq A T t ^ 2 ≤
        T.card*(2*(T.card+A.card)) := by
    simp only [freq,sq,sum_mul_sum]
    simp only [mul_sum]
    rw [sum_comm]
    refine (sum_le_sum (g := fun _ => 2*(T.card+A.card)) ?_).trans ?_
    · intro i hi
      rw [sum_comm]
      refine le_trans ?_ (charge_row hu hi)
      exact le_of_eq (sum_congr rfl (fun j _ => hits_dot A _ hi j))
    · rw [sum_const,smul_eq_mul]
  have add_inside {P Q : Finset ℕ} (h : Q ⊆ P) (f g : ℕ → ℕ) :
      (∑ t ∈ P, g t) + (∑ t ∈ Q, f t) =
        ∑ t ∈ P, (g t + if t ∈ Q then f t else 0) := by
    have he : P.filter (fun t => t ∈ Q) = Q := by
      ext x
      simp only [mem_filter,and_iff_right_of_imp (show x ∈ Q → x ∈ P from fun hx => h hx)]
    rw [sum_add_distrib,← sum_filter,he]
  -- Duplicate the slots in the reflected sumset before applying Cauchy.
  have twice_cs {P Q : Finset ℕ} (h : Q ⊆ P) (f : ℕ → ℕ) :
      (2*∑ t ∈ P, f t)^2 ≤ (P.card+Q.card)*(2*∑ t ∈ P, rate Q t * f t^2) := by
    have hcs := sum_mul_sq_le_sq_mul_sq (P.disjSum Q) (fun _ => (1:ℕ))
      (Sum.elim (fun t => rate Q t * f t) f)
    simp only [one_mul,one_pow,sum_const,card_disjSum,smul_eq_mul,mul_one,sum_disjSum,
      Sum.elim_inl,Sum.elim_inr] at hcs
    have e : (∑ t ∈ P, rate Q t * f t) + (∑ t ∈ Q, f t) = 2 * ∑ t ∈ P, f t := by
      rw [add_inside h,mul_sum]
      refine sum_congr rfl (fun t _ => ?_)
      unfold rate
      split <;> ring
    have e' : (∑ t ∈ P, (rate Q t * f t)^2) + (∑ t ∈ Q, f t^2) =
        2 * ∑ t ∈ P, rate Q t * f t^2 := by
      rw [add_inside h,mul_sum]
      refine sum_congr rfl (fun t _ => ?_)
      unfold rate
      split <;> ring
    rwa [e,e'] at hcs
  have expansion {A : Finset ℕ} {s : ℕ} (hu : uniqueOff A s) (T : Finset ℕ) :
      T.card*A.card^2 ≤ ((plus A T).card+(plus (reflected A s) T).card)*(T.card+A.card) := by
    by_cases ht : T.card=0
    · simp [ht]
    have h := twice_cs (reflected_sub (A:=A) (s:=s) (T:=T)) (freq A T)
    rw [freq_sum] at h
    apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos (show 0<4 by decide) (Nat.pos_of_ne_zero ht))
    calc
      _ = (2*(T.card*A.card))^2 := by ring
      _ ≤ _ := h
      _ ≤ ((plus A T).card+(plus (reflected A s) T).card)*
          (2*(T.card*(2*(T.card+A.card)))) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (freq_sq hu T))
      _ = _ := by ring
  exact @expansion

lemma sharp_case :
  let sizeBound (k M N : ℕ) : Prop := 3*k*M^2 ≤ (4*k+1)*N
  ∀ {N : ℕ} {m : ℕ} (_hle : 3*m^2 ≤ 4*N) (k : ℕ), sizeBound k m N := by
  intro sizeBound
  have sharp_case {N : ℕ} {m : ℕ} (hle : 3*m^2 ≤ 4*N) (k : ℕ) : sizeBound k m N := by
    unfold sizeBound
    nlinarith only [Nat.mul_le_mul_left k hle, Nat.zero_le N]
  exact @sharp_case

lemma sparse :
  let rep (A : Finset ℕ) (s : ℕ) := (A ×ˢ A).filter (fun p => p.1 ≤ p.2 ∧ p.1 + p.2 = s)
  let uniqueOff (A : Finset ℕ) (s : ℕ) : Prop :=
    ∀ n : ℕ, 1 < (rep A n).card → n = s
  let reflected (A : Finset ℕ) (s : ℕ) := A.filter (fun a => ∃ b ∈ A, a+b=s)
  ∀ {A : Finset ℕ} {s : ℕ} {N : ℕ} (_hA : A ⊆ Icc 1 N) (_hu : uniqueOff A s)
      (_hr : 20*(reflected A s).card ≤ 9*A.card) (_hn : 1000000000000 ≤ N), 3*A.card^2 ≤ 4*N := by
  intro rep uniqueOff reflected
  let weight (A : Finset ℕ) (s a : ℕ) : ℕ := if a ∈ reflected A s then 12 else 17
  let mass (A : Finset ℕ) (s : ℕ) := ∑ a ∈ A, weight A s a
  have mass_eq : ∀ (A : Finset ℕ) (s : ℕ), mass A s + 5*(reflected A s).card = 17*A.card := @mass_eq
  have scaled : ∀ {A : Finset ℕ} {s : ℕ} {N : ℕ} (_hA : A ⊆ Icc 1 N) (_hu : uniqueOff A s) {k : ℕ} (_hk : 0<k), k*(mass A s)^2 ≤ 289*(k+1)*(N+k*A.card) := @scaled
  -- The sharp inequality already holds up to a 45 percent reflected fraction.
  have sparse_large {A : Finset ℕ} {s : ℕ} {N : ℕ} (hA : A ⊆ Icc 1 N) (hu : uniqueOff A s)
      (hr : 20*(reflected A s).card ≤ 9*A.card) (hm : 1000000 ≤ A.card) :
      3*A.card^2 ≤ 4*N := by
    have h := scaled hA hu (show 0<1000 by decide)
    have hw := mass_eq A s
    have hlow : 59*A.card ≤ 4*mass A s := by omega
    have he := Nat.pow_le_pow_left hlow 2
    have hh := Nat.mul_le_mul_right A.card hm
    nlinarith only [h,he,hh]
  have sparse {A : Finset ℕ} {s : ℕ} {N : ℕ} (hA : A ⊆ Icc 1 N) (hu : uniqueOff A s)
      (hr : 20*(reflected A s).card ≤ 9*A.card) (hn : 1000000000000 ≤ N) :
      3*A.card^2 ≤ 4*N := by
    by_cases hm : 1000000 ≤ A.card
    · exact sparse_large hA hu hr hm
    have h := Nat.pow_le_pow_left (show A.card ≤ 1000000 by omega) 2
    omega
  exact @sparse

-- Pass to positive distances on the two sides of the midpoint.
lemma lower_iff :
  let lower (A : Finset ℕ) (v : ℕ) := (A.filter (fun a => a<v)).image (fun a => v-a)
  ∀ {A : Finset ℕ} {v : ℕ} {x : ℕ}, x ∈ lower A v ↔ 0<x ∧ ∃ a ∈ A, a+x=v := by
  intro lower
  have lower_iff {A : Finset ℕ} {v : ℕ} {x : ℕ} : x ∈ lower A v ↔ 0<x ∧ ∃ a ∈ A, a+x=v := by
    constructor
    · intro hx
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
      obtain ⟨ha,hh⟩ := mem_filter.mp ha
      exact ⟨by omega,a,ha,by omega⟩
    · rintro ⟨hx,a,ha,he⟩
      exact mem_image.mpr ⟨a,mem_filter.mpr ⟨ha,by omega⟩,by omega⟩
  exact @lower_iff

lemma upper_iff :
  let upper (A : Finset ℕ) (v : ℕ) := (A.filter (fun a => v<a)).image (fun a => a-v)
  ∀ {A : Finset ℕ} {v : ℕ} {x : ℕ}, x ∈ upper A v ↔ 0<x ∧ v+x ∈ A := by
  intro upper
  have upper_iff {A : Finset ℕ} {v : ℕ} {x : ℕ} : x ∈ upper A v ↔ 0<x ∧ v+x ∈ A := by
    constructor
    · intro hx
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
      obtain ⟨ha,hh⟩ := mem_filter.mp ha
      exact ⟨by omega,by rwa [show v+(a-v)=a by omega]⟩
    · rintro ⟨hx,ha⟩
      exact mem_image.mpr ⟨v+x,mem_filter.mpr ⟨ha,by omega⟩,by omega⟩
  exact @upper_iff

lemma lower_bound :
  let lower (A : Finset ℕ) (v : ℕ) := (A.filter (fun a => a<v)).image (fun a => v-a)
  ∀ {A : Finset ℕ} {v : ℕ}, lower A v ⊆ Icc 1 v := by
  intro lower
  have lower_iff : ∀ {A : Finset ℕ} {v : ℕ} {x : ℕ}, x ∈ lower A v ↔ 0<x ∧ ∃ a ∈ A, a+x=v := @lower_iff
  have lower_bound {A : Finset ℕ} {v : ℕ} : lower A v ⊆ Icc 1 v := by
    intro x hx
    obtain ⟨_,a,ha,he⟩ := lower_iff.mp hx
    have hx' := (lower_iff.mp hx).1
    exact mem_Icc.mpr ⟨hx',by omega⟩
  exact @lower_bound

lemma upper_bound :
  let upper (A : Finset ℕ) (v : ℕ) := (A.filter (fun a => v<a)).image (fun a => a-v)
  ∀ {A : Finset ℕ} {N : ℕ} {v : ℕ} (_hA : A ⊆ Icc 1 N), upper A v ⊆ Icc 1 (N-v) := by
  intro upper
  have upper_iff : ∀ {A : Finset ℕ} {v : ℕ} {x : ℕ}, x ∈ upper A v ↔ 0<x ∧ v+x ∈ A := @upper_iff
  have upper_bound {A : Finset ℕ} {N : ℕ} {v : ℕ} (hA : A ⊆ Icc 1 N) : upper A v ⊆ Icc 1 (N-v) := by
    intro x hx
    obtain ⟨hx,ha⟩ := upper_iff.mp hx
    have hh := (mem_Icc.mp (hA ha)).2
    exact mem_Icc.mpr ⟨hx,by omega⟩
  exact @upper_bound

lemma sides_card :
  let lower (A : Finset ℕ) (v : ℕ) := (A.filter (fun a => a<v)).image (fun a => v-a)
  let upper (A : Finset ℕ) (v : ℕ) := (A.filter (fun a => v<a)).image (fun a => a-v)
  ∀ (A : Finset ℕ) (v : ℕ), (lower A v).card + (upper A v).card ≤ A.card := by
  intro lower upper
  have sides_card (A : Finset ℕ) (v : ℕ) :
      (lower A v).card + (upper A v).card ≤ A.card := by
    have hd : Disjoint (A.filter (fun a => a<v)) (A.filter (fun a => v<a)) := by
      exact disjoint_left.mpr fun a ha ha' => lt_asymm (mem_filter.mp ha).2 (mem_filter.mp ha').2
    have h : (A.filter (fun a => a<v)) ∪ (A.filter (fun a => v<a)) ⊆ A :=
      union_subset (filter_subset _ _) (filter_subset _ _)
    refine le_trans (Nat.add_le_add card_image_le card_image_le) ?_
    rw [← card_union_of_disjoint hd]
    exact card_le_card h
  exact @sides_card

lemma self_covered :
  let lower (A : Finset ℕ) (v : ℕ) := (A.filter (fun a => a<v)).image (fun a => v-a)
  let upper (A : Finset ℕ) (v : ℕ) := (A.filter (fun a => v<a)).image (fun a => a-v)
  let covered (A X Y : Finset ℕ) (v : ℕ) : Prop :=
    ∀ a ∈ A, (∃ x ∈ X, a+x=v) ∨ (∃ y ∈ Y, a=v+y) ∨ a=v
  ∀ (A : Finset ℕ) (v : ℕ), covered A (lower A v) (upper A v) v := by
  intro lower upper covered
  have lower_iff : ∀ {A : Finset ℕ} {v : ℕ} {x : ℕ}, x ∈ lower A v ↔ 0<x ∧ ∃ a ∈ A, a+x=v := @lower_iff
  have upper_iff : ∀ {A : Finset ℕ} {v : ℕ} {x : ℕ}, x ∈ upper A v ↔ 0<x ∧ v+x ∈ A := @upper_iff
  have self_covered (A : Finset ℕ) (v : ℕ) : covered A (lower A v) (upper A v) v := by
    intro a ha
    rcases lt_trichotomy a v with h | h | h
    · exact Or.inl ⟨v-a,lower_iff.mpr ⟨by omega,a,ha,by omega⟩,by omega⟩
    · exact Or.inr (Or.inr h)
    · exact Or.inr (Or.inl ⟨a-v,upper_iff.mpr ⟨by omega,by rwa [show v+(a-v)=a by omega]⟩,by omega⟩)
  exact @self_covered

lemma core_covered :
  let reflected (A : Finset ℕ) (s : ℕ) := A.filter (fun a => ∃ b ∈ A, a+b=s)
  let lower (A : Finset ℕ) (v : ℕ) := (A.filter (fun a => a<v)).image (fun a => v-a)
  let upper (A : Finset ℕ) (v : ℕ) := (A.filter (fun a => v<a)).image (fun a => a-v)
  let covered (A X Y : Finset ℕ) (v : ℕ) : Prop :=
    ∀ a ∈ A, (∃ x ∈ X, a+x=v) ∨ (∃ y ∈ Y, a=v+y) ∨ a=v
  ∀ (A : Finset ℕ) (v : ℕ), covered (reflected A (2*v)) (lower A v ∩ upper A v) (lower A v ∩ upper A v) v := by
  intro reflected lower upper covered
  have lower_iff : ∀ {A : Finset ℕ} {v : ℕ} {x : ℕ}, x ∈ lower A v ↔ 0<x ∧ ∃ a ∈ A, a+x=v := @lower_iff
  have upper_iff : ∀ {A : Finset ℕ} {v : ℕ} {x : ℕ}, x ∈ upper A v ↔ 0<x ∧ v+x ∈ A := @upper_iff
  have self_covered : ∀ (A : Finset ℕ) (v : ℕ), covered A (lower A v) (upper A v) v := @self_covered
  have core_covered (A : Finset ℕ) (v : ℕ) :
      covered (reflected A (2*v)) (lower A v ∩ upper A v) (lower A v ∩ upper A v) v := by
    intro a ha
    obtain ⟨ha,b,hb,he⟩ := mem_filter.mp ha
    rcases self_covered A v a ha with ⟨x,hx,e⟩ | ⟨y,hy,e⟩ | e
    · have hx' : x ∈ upper A v := upper_iff.mpr
        ⟨(lower_iff.mp hx).1,by rwa [show v+x=b by omega]⟩
      exact Or.inl ⟨x,mem_inter.mpr ⟨hx,hx'⟩,e⟩
    · have hy' : y ∈ lower A v := lower_iff.mpr ⟨(upper_iff.mp hy).1,b,hb,by omega⟩
      exact Or.inr (Or.inl ⟨y,mem_inter.mpr ⟨hy',hy⟩,e⟩)
    · exact Or.inr (Or.inr e)
  exact @core_covered

lemma covered_card :
  let covered (A X Y : Finset ℕ) (v : ℕ) : Prop :=
    ∀ a ∈ A, (∃ x ∈ X, a+x=v) ∨ (∃ y ∈ Y, a=v+y) ∨ a=v
  ∀ {A : Finset ℕ} {v : ℕ} {X : Finset ℕ} {Y : Finset ℕ} (_h : covered A X Y v), A.card ≤ X.card+Y.card+1 := by
  intro covered
  have covered_card {A : Finset ℕ} {v : ℕ} {X : Finset ℕ} {Y : Finset ℕ} (h : covered A X Y v) : A.card ≤ X.card+Y.card+1 := by
    have hs : A ⊆ (X.image (fun x => v-x)) ∪ (Y.image (fun y => v+y)) ∪ {v} := by
      intro a ha
      simp only [mem_union, mem_singleton,mem_image]
      rcases h a ha with ⟨x,hx,e⟩ | ⟨y,hy,e⟩ | e
      · exact Or.inl (Or.inl ⟨x,hx,by omega⟩)
      · exact Or.inl (Or.inr ⟨y,hy,e.symm⟩)
      · exact Or.inr e
    refine (card_le_card hs).trans ((card_union_le _ _).trans ?_)
    rw [card_singleton]
    exact Nat.add_le_add_right ((card_union_le _ _).trans
      (Nat.add_le_add card_image_le card_image_le)) _
  exact @covered_card

lemma side_packing :
  let rep (A : Finset ℕ) (s : ℕ) := (A ×ˢ A).filter (fun p => p.1 ≤ p.2 ∧ p.1 + p.2 = s)
  let uniqueOff (A : Finset ℕ) (s : ℕ) : Prop :=
    ∀ n : ℕ, 1 < (rep A n).card → n = s
  let lower (A : Finset ℕ) (v : ℕ) := (A.filter (fun a => a<v)).image (fun a => v-a)
  let upper (A : Finset ℕ) (v : ℕ) := (A.filter (fun a => v<a)).image (fun a => a-v)
  let edge (X Y : Finset ℕ) (x y : ℕ) : Prop := (x ∈ X ∧ y ∈ X) ∨ (x ∈ Y ∧ y ∈ Y)
  let packing (X Y : Finset ℕ) : Prop :=
    (∀ x y z w : ℕ, x < y → edge X Y x y → edge X Y z w → x+w=y+z → x=z) ∧
    (∀ x y : ℕ, edge X Y x y → ∀ z ∈ X, ∀ w ∈ Y, x+z+w ≠ y)
  ∀ {A : Finset ℕ} {v : ℕ} (_hu : uniqueOff A (2*v)), packing (lower A v) (upper A v) := by
  intro rep uniqueOff lower upper edge packing
  have swap_or : ∀ {A : Finset ℕ} {s : ℕ} {a : ℕ} {b : ℕ} {c : ℕ} {d : ℕ} (_hu : uniqueOff A s)
      (_ha : a ∈ A) (_hb : b ∈ A) (_hc : c ∈ A) (_hd : d ∈ A) (_he : a+b=c+d), (a=c ∧ b=d) ∨ (a=d ∧ b=c) ∨ a+b=s := @swap_or
  have lower_iff : ∀ {A : Finset ℕ} {v : ℕ} {x : ℕ}, x ∈ lower A v ↔ 0<x ∧ ∃ a ∈ A, a+x=v := @lower_iff
  have upper_iff : ∀ {A : Finset ℕ} {v : ℕ} {x : ℕ}, x ∈ upper A v ↔ 0<x ∧ v+x ∈ A := @upper_iff
  -- Collision rules for the distance sets.
  have side_unique {A : Finset ℕ} {v : ℕ} {x : ℕ} {y : ℕ} {z : ℕ} {w : ℕ} (hu : uniqueOff A (2*v)) (hxy : x<y)
      (h : edge (lower A v) (upper A v) x y)
      (h' : edge (lower A v) (upper A v) z w) (he : x+w=y+z) : x=z := by
    unfold edge at h h'
    simp only [lower_iff,upper_iff] at h h'
    rcases h with ⟨⟨_,a,ha,ea⟩,⟨_,b,hb,eb⟩⟩ | ⟨⟨_,ha⟩,⟨_,hb⟩⟩
    · rcases h' with ⟨⟨_,c,hc,ec⟩,⟨_,d,hd,ed⟩⟩ | ⟨⟨_,hc⟩,⟨_,hd⟩⟩
      · rcases swap_or hu ha hd hb hc (by omega) with e|e|e <;> omega
      · rcases swap_or hu ha hc hb hd (by omega) with e|e|e <;> omega
    · rcases h' with ⟨⟨_,c,hc,ec⟩,⟨_,d,hd,ed⟩⟩ | ⟨⟨_,hc⟩,⟨_,hd⟩⟩
      · rcases swap_or hu ha hc hb hd (by omega) with e|e|e <;> omega
      · rcases swap_or hu ha hd hb hc (by omega) with e|e|e <;> omega
  have side_no_sum {A : Finset ℕ} {v : ℕ} {x : ℕ} {y : ℕ} {z : ℕ} {w : ℕ} (hu : uniqueOff A (2*v)) (h : edge (lower A v) (upper A v) x y)
      (hz : z ∈ lower A v) (hw : w ∈ upper A v) : x+z+w ≠ y := by
    intro e
    obtain ⟨hz,c,hc,ec⟩ := lower_iff.mp hz
    obtain ⟨hw,hd⟩ := upper_iff.mp hw
    unfold edge at h
    simp only [lower_iff,upper_iff] at h
    rcases h with ⟨⟨hx,a,ha,ea⟩,⟨hy,b,hb,eb⟩⟩ | ⟨⟨hx,ha⟩,⟨hy,hb⟩⟩
    · rcases swap_or hu ha hc hb hd (by omega) with t|t|t <;> omega
    · rcases swap_or hu hb hc ha hd (by omega) with t|t|t <;> omega
  have side_packing {A : Finset ℕ} {v : ℕ} (hu : uniqueOff A (2*v)) : packing (lower A v) (upper A v) :=
    ⟨fun _ _ _ _ h h' h'' he => side_unique hu h h' h'' he,
     fun _ _ h _ hz _ hw => side_no_sum hu h hz hw⟩
  exact @side_packing

lemma span_le :
  let plus (A T : Finset ℕ) := (A ×ˢ T).image (fun p => p.1 + p.2)
  let spanCount (X : Finset ℕ) (m : ℕ) := (plus X (range m)).card
  ∀ {A : Finset ℕ} {N : ℕ} (_hA : A ⊆ Icc 1 N) (m : ℕ), spanCount A m ≤ N+m := by
  intro plus spanCount
  have inside : ∀ {A : Finset ℕ} {N : ℕ} {a : ℕ} {i : ℕ} {m : ℕ} (_hA : A ⊆ Icc 1 N) (_ha : a ∈ A) (_hi : i ∈ range m), a+i ∈ range (N+m) := @inside
  have span_le {A : Finset ℕ} {N : ℕ} (hA : A ⊆ Icc 1 N) (m : ℕ) : spanCount A m ≤ N+m := by
    have hs : plus A (range m) ⊆ range (N+m) := by
      intro t ht
      obtain ⟨p,hp,rfl⟩ := mem_image.mp ht
      exact inside hA (mem_product.mp hp).1 (mem_product.mp hp).2
    exact (card_le_card hs).trans (card_range _).le
  exact @span_le

lemma crude :
  let rep (A : Finset ℕ) (s : ℕ) := (A ×ˢ A).filter (fun p => p.1 ≤ p.2 ∧ p.1 + p.2 = s)
  let uniqueOff (A : Finset ℕ) (s : ℕ) : Prop :=
    ∀ n : ℕ, 1 < (rep A n).card → n = s
  ∀ {A : Finset ℕ} {s : ℕ} {N : ℕ} (_hA : A ⊆ Icc 1 N) (_hu : uniqueOff A s), A.card^2 ≤ 9*N := by
  intro rep uniqueOff
  let reflected (A : Finset ℕ) (s : ℕ) := A.filter (fun a => ∃ b ∈ A, a+b=s)
  let weight (A : Finset ℕ) (s a : ℕ) : ℕ := if a ∈ reflected A s then 12 else 17
  let mass (A : Finset ℕ) (s : ℕ) := ∑ a ∈ A, weight A s a
  have mass_eq : ∀ (A : Finset ℕ) (s : ℕ), mass A s + 5*(reflected A s).card = 17*A.card := @mass_eq
  have scaled : ∀ {A : Finset ℕ} {s : ℕ} {N : ℕ} (_hA : A ⊆ Icc 1 N) (_hu : uniqueOff A s) {k : ℕ} (_hk : 0<k), k*(mass A s)^2 ≤ 289*(k+1)*(N+k*A.card) := @scaled
  have crude {A : Finset ℕ} {s : ℕ} {N : ℕ} (hA : A ⊆ Icc 1 N) (hu : uniqueOff A s) : A.card^2 ≤ 9*N := by
    have h := scaled hA hu (show 0<1 by decide)
    have h₁ := mass_eq A s
    have h₂ : (reflected A s).card ≤ A.card := card_filter_le _ _
    have h₃ : A.card ≤ N := (card_le_card hA).trans (by simp)
    have h₄ := Nat.pow_le_pow_left (show 12*A.card ≤ mass A s by omega) 2
    nlinarith only [h,h₃,h₄,Nat.zero_le N]
  exact @crude

lemma large_of_failure :
  let sizeBound (k M N : ℕ) : Prop := 3*k*M^2 ≤ (4*k+1)*N
  let floorSize (k : ℕ) := 1000000*k^2
  ∀ {N : ℕ} {m : ℕ} {k : ℕ} (_hn : (floorSize k)^2 ≤ N)
      (_hf : ¬sizeBound k m N), floorSize k ≤ m := by
  intro sizeBound floorSize
  have sharp_case : ∀ {N : ℕ} {m : ℕ} (_hle : 3*m^2 ≤ 4*N) (k : ℕ), sizeBound k m N := @sharp_case
  have large_of_failure {N : ℕ} {m : ℕ} {k : ℕ} (hn : (floorSize k)^2 ≤ N)
      (hf : ¬sizeBound k m N) : floorSize k ≤ m := by
    by_contra! h
    have h' := Nat.pow_le_pow_left h.le 2
    exact hf (sharp_case (by omega) k)
  exact @large_of_failure

-- Short shifts force both the core and the full set to spread out.
lemma breadth_needed :
  let rep (A : Finset ℕ) (s : ℕ) := (A ×ˢ A).filter (fun p => p.1 ≤ p.2 ∧ p.1 + p.2 = s)
  let uniqueOff (A : Finset ℕ) (s : ℕ) : Prop :=
    ∀ n : ℕ, 1 < (rep A n).card → n = s
  let plus (A T : Finset ℕ) := (A ×ˢ T).image (fun p => p.1 + p.2)
  let sizeBound (k M N : ℕ) : Prop := 3*k*M^2 ≤ (4*k+1)*N
  let lower (A : Finset ℕ) (v : ℕ) := (A.filter (fun a => a<v)).image (fun a => v-a)
  let upper (A : Finset ℕ) (v : ℕ) := (A.filter (fun a => v<a)).image (fun a => a-v)
  let spanCount (X : Finset ℕ) (m : ℕ) := (plus X (range m)).card
  let floorSize (k : ℕ) := 1000000*k^2
  let breadth (X Y : Finset ℕ) (m N : ℕ) : Prop :=
    N + 6*m < 6*spanCount (X ∩ Y) m ∧
    4*N + 12*m < 3*(spanCount X m + spanCount Y m + 2*spanCount (X ∩ Y) m)
  ∀ {A : Finset ℕ} {N : ℕ} {k : ℕ} {v : ℕ} (_hA : A ⊆ Icc 1 N) (_hu : uniqueOff A (2*v))
      (_hk : 0<k) (_hn : (floorSize k)^2 ≤ N) (_hf : ¬sizeBound k A.card N), breadth (lower A v) (upper A v) (6*k*((lower A v).card+(upper A v).card+1)) N := by
  intro rep uniqueOff plus sizeBound lower upper spanCount floorSize breadth
  let reflected (A : Finset ℕ) (s : ℕ) := A.filter (fun a => ∃ b ∈ A, a+b=s)
  let covered (A X Y : Finset ℕ) (v : ℕ) : Prop :=
    ∀ a ∈ A, (∃ x ∈ X, a+x=v) ∨ (∃ y ∈ Y, a=v+y) ∨ a=v
  have sides_card : ∀ (A : Finset ℕ) (v : ℕ), (lower A v).card + (upper A v).card ≤ A.card := @sides_card
  have self_covered : ∀ (A : Finset ℕ) (v : ℕ), covered A (lower A v) (upper A v) v := @self_covered
  have core_covered : ∀ (A : Finset ℕ) (v : ℕ), covered (reflected A (2*v)) (lower A v ∩ upper A v) (lower A v ∩ upper A v) v := @core_covered
  have covered_card : ∀ {A : Finset ℕ} {v : ℕ} {X : Finset ℕ} {Y : Finset ℕ} (_h : covered A X Y v), A.card ≤ X.card+Y.card+1 := @covered_card
  have span_le : ∀ {A : Finset ℕ} {N : ℕ} (_hA : A ⊆ Icc 1 N) (m : ℕ), spanCount A m ≤ N+m := @span_le
  have large_of_failure : ∀ {N : ℕ} {m : ℕ} {k : ℕ} (_hn : (floorSize k)^2 ≤ N)
      (_hf : ¬sizeBound k m N), floorSize k ≤ m := @large_of_failure
  have crude : ∀ {A : Finset ℕ} {s : ℕ} {N : ℕ} (_hA : A ⊆ Icc 1 N) (_hu : uniqueOff A s), A.card^2 ≤ 9*N := @crude
  have in_plus : ∀ {A : Finset ℕ} {a : ℕ} {i : ℕ} {T : Finset ℕ} (_ha : a ∈ A) (_hi : i ∈ T), a+i ∈ plus A T := @in_plus
  have expansion : ∀ {A : Finset ℕ} {s : ℕ} (_hu : uniqueOff A s) (T : Finset ℕ), T.card*A.card^2 ≤ ((plus A T).card+(plus (reflected A s) T).card)*(T.card+A.card) := @expansion
  have expand_arith {N : ℕ} {m : ℕ} {k : ℕ} {M W : ℕ} (hk : 0 < k) (ht : 6*k*M ≤ m)
      (hw : 12*k*W ≤ (16*k+1)*N) (hex : m*M^2 ≤ W*(m+M)) :
      sizeBound k M N := by
    by_cases hm : m=0
    · rw [hm,nonpos_iff_eq_zero] at ht
      have he : M=0 := (mul_eq_zero.mp ht).resolve_left (by positivity)
      simp [sizeBound,he]
    have h₁ : 6*k*M^2 ≤ W*(6*k+1) := by
      apply Nat.le_of_mul_le_mul_left _ (Nat.pos_of_ne_zero hm)
      nlinarith only [Nat.mul_le_mul_left (6*k) hex, Nat.mul_le_mul_left W ht]
    unfold sizeBound
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 24*k by positivity)
    nlinarith only [Nat.mul_le_mul_left (12*k) h₁,Nat.mul_le_mul_right (6*k+1) hw,
      Nat.mul_le_mul_right N (show 1 ≤ 2*k by omega)]
  have expansion_case {A : Finset ℕ} {s : ℕ} {N : ℕ} {T : Finset ℕ} {k : ℕ} (hu : uniqueOff A s) (hk : 0<k)
      (ht : 6*k*A.card ≤ T.card)
      (hw : 12*k*((plus A T).card+(plus (reflected A s) T).card) ≤ (16*k+1)*N) :
      sizeBound k A.card N :=
    expand_arith hk ht hw (expansion hu T)
  have covered_span {A : Finset ℕ} {v : ℕ} {X : Finset ℕ} {Y : Finset ℕ} (h : covered A X Y v) (m : ℕ) :
      spanCount A m ≤ spanCount X m + spanCount Y m + m := by
    have hs : plus A (range m) ⊆
        ((plus X (range m)).image (fun t => v+m-1-t)) ∪
        ((plus Y (range m)).image (fun t => v+t)) ∪ ((range m).image (fun t => v+t)) := by
      intro t ht
      obtain ⟨⟨a,i⟩,hp,rfl⟩ := mem_image.mp ht
      obtain ⟨ha,hi⟩ := mem_product.mp hp
      change a ∈ A at ha
      change i ∈ range m at hi
      have hlt := mem_range.mp hi
      simp only [mem_union,mem_image]
      rcases h a ha with ⟨x,hx,e⟩ | ⟨y,hy,e⟩ | e
      · exact Or.inl (Or.inl ⟨x+(m-1-i),in_plus hx (mem_range.mpr (by omega)),by omega⟩)
      · exact Or.inl (Or.inr ⟨y+i,in_plus hy hi,by omega⟩)
      · exact Or.inr ⟨i,hi,by omega⟩
    refine (card_le_card hs).trans ((card_union_le _ _).trans ?_)
    exact Nat.add_le_add ((card_union_le _ _).trans
      (Nat.add_le_add card_image_le card_image_le)) (card_image_le.trans (card_range m).le)
  have width_small {A : Finset ℕ} {s : ℕ} {N : ℕ} {m : ℕ} {k : ℕ} (hA : A ⊆ Icc 1 N) (hu : uniqueOff A s)
      (hm : floorSize k ≤ A.card) (hp : 0<A.card)
      (he : m ≤ 6*k*(A.card+1)) : 96*k*m ≤ N := by
    have hw : m ≤ 12*k*A.card := by
      nlinarith only [he, Nat.mul_le_mul_left (6*k) (show 1 ≤ A.card by omega)]
    have h : 10368*k^2 ≤ A.card := by unfold floorSize at hm; omega
    nlinarith only [Nat.mul_le_mul_left (864*k) hw, Nat.mul_le_mul_right A.card h, crude hA hu]
  have spread_needed {A : Finset ℕ} {s : ℕ} {N : ℕ} {m : ℕ} {k : ℕ} (hu : uniqueOff A s) (hk : 0<k) (hf : ¬sizeBound k A.card N)
      (hm : 6*k*A.card ≤ m) (hw : 96*k*m ≤ N) :
      4*N+24*m < 3*(spanCount A m + spanCount (reflected A s) m) := by
    by_contra! hn
    apply hf
    apply expansion_case hu hk (T:=range m) (by simpa using hm)
    unfold spanCount at hn
    nlinarith only [Nat.mul_le_mul_left (4*k) hn, hw]
  have breadth_needed {A : Finset ℕ} {N : ℕ} {k : ℕ} {v : ℕ} (hA : A ⊆ Icc 1 N) (hu : uniqueOff A (2*v))
      (hk : 0<k) (hn : (floorSize k)^2 ≤ N) (hf : ¬sizeBound k A.card N) :
      breadth (lower A v) (upper A v) (6*k*((lower A v).card+(upper A v).card+1)) N := by
    let t := 6*k*((lower A v).card+(upper A v).card+1)
    have hm := large_of_failure hn hf
    have hp : 0<A.card := lt_of_lt_of_le (by unfold floorSize; positivity) hm
    have ht : 6*k*A.card ≤ t := Nat.mul_le_mul_left _ (covered_card (self_covered _ _))
    have hc : t ≤ 6*k*(A.card+1) :=
      Nat.mul_le_mul_left _ (Nat.add_le_add_right (sides_card A v) 1)
    have hw := width_small hA hu hm hp hc
    have hs := spread_needed hu hk hf ht hw
    have hp₁ := span_le hA t
    have hp₂ := covered_span (self_covered A v) t
    have hq := covered_span (core_covered A v) t
    change breadth _ _ t N
    unfold breadth
    constructor <;> omega
  exact @breadth_needed

lemma near_end :
  let rep (A : Finset ℕ) (s : ℕ) := (A ×ˢ A).filter (fun p => p.1 ≤ p.2 ∧ p.1 + p.2 = s)
  let uniqueOff (A : Finset ℕ) (s : ℕ) : Prop :=
    ∀ n : ℕ, 1 < (rep A n).card → n = s
  let sizeBound (k M N : ℕ) : Prop := 3*k*M^2 ≤ (4*k+1)*N
  let floorSize (k : ℕ) := 1000000*k^2
  ∀ {A : Finset ℕ} {N : ℕ} {k : ℕ} {v : ℕ} (_hA : A ⊆ Icc 1 N) (_hu : uniqueOff A (2*v))
      (_hk : 0<k) (_hn : (floorSize k)^2 ≤ N)
      (_he : 6*v ≤ N ∨ 6*(N-v) ≤ N), sizeBound k A.card N := by
  intro rep uniqueOff sizeBound floorSize
  let plus (A T : Finset ℕ) := (A ×ˢ T).image (fun p => p.1 + p.2)
  let lower (A : Finset ℕ) (v : ℕ) := (A.filter (fun a => a<v)).image (fun a => v-a)
  let upper (A : Finset ℕ) (v : ℕ) := (A.filter (fun a => v<a)).image (fun a => a-v)
  let spanCount (X : Finset ℕ) (m : ℕ) := (plus X (range m)).card
  let breadth (X Y : Finset ℕ) (m N : ℕ) : Prop :=
    N + 6*m < 6*spanCount (X ∩ Y) m ∧
    4*N + 12*m < 3*(spanCount X m + spanCount Y m + 2*spanCount (X ∩ Y) m)
  have lower_bound : ∀ {A : Finset ℕ} {v : ℕ}, lower A v ⊆ Icc 1 v := @lower_bound
  have upper_bound : ∀ {A : Finset ℕ} {N : ℕ} {v : ℕ} (_hA : A ⊆ Icc 1 N), upper A v ⊆ Icc 1 (N-v) := @upper_bound
  have span_le : ∀ {A : Finset ℕ} {N : ℕ} (_hA : A ⊆ Icc 1 N) (m : ℕ), spanCount A m ≤ N+m := @span_le
  have breadth_needed : ∀ {A : Finset ℕ} {N : ℕ} {k : ℕ} {v : ℕ} (_hA : A ⊆ Icc 1 N) (_hu : uniqueOff A (2*v))
      (_hk : 0<k) (_hn : (floorSize k)^2 ≤ N) (_hf : ¬sizeBound k A.card N), breadth (lower A v) (upper A v) (6*k*((lower A v).card+(upper A v).card+1)) N := @breadth_needed
  have near_end {A : Finset ℕ} {N : ℕ} {k : ℕ} {v : ℕ} (hA : A ⊆ Icc 1 N) (hu : uniqueOff A (2*v))
      (hk : 0<k) (hn : (floorSize k)^2 ≤ N)
      (he : 6*v ≤ N ∨ 6*(N-v) ≤ N) : sizeBound k A.card N := by
    by_contra hf
    have h := (breadth_needed hA hu hk hn hf).1
    let m := 6*k*((lower A v).card+(upper A v).card+1)
    have hx := span_le (show lower A v ∩ upper A v ⊆ Icc 1 v from
      Subset.trans inter_subset_left lower_bound) m
    have hy := span_le (show lower A v ∩ upper A v ⊆ Icc 1 (N-v) from
      Subset.trans inter_subset_right (upper_bound hA)) m
    dsimp [m] at hx hy
    omega
  exact @near_end

lemma span_diam :
  let plus (A T : Finset ℕ) := (A ×ˢ T).image (fun p => p.1 + p.2)
  let spanCount (X : Finset ℕ) (m : ℕ) := (plus X (range m)).card
  ∀ {a : ℕ} {d : ℕ} {X : Finset ℕ} (_h : X ⊆ Icc a (a+d)) (m : ℕ), spanCount X m ≤ d+m := by
  intro plus spanCount
  have span_diam {a : ℕ} {d : ℕ} {X : Finset ℕ} (h : X ⊆ Icc a (a+d)) (m : ℕ) : spanCount X m ≤ d+m := by
    have hs : plus X (range m) ⊆ Ico a (a+d+m) := by
      intro t ht
      obtain ⟨p,hp,rfl⟩ := mem_image.mp ht
      have he := mem_Icc.mp (h (mem_product.mp hp).1)
      have hi := mem_range.mp (mem_product.mp hp).2
      exact mem_Ico.mpr ⟨by omega,by omega⟩
    refine (card_le_card hs).trans ?_
    rw [Nat.card_Ico]
    omega
  exact @span_diam

lemma narrow_core :
  let rep (A : Finset ℕ) (s : ℕ) := (A ×ˢ A).filter (fun p => p.1 ≤ p.2 ∧ p.1 + p.2 = s)
  let uniqueOff (A : Finset ℕ) (s : ℕ) : Prop :=
    ∀ n : ℕ, 1 < (rep A n).card → n = s
  let sizeBound (k M N : ℕ) : Prop := 3*k*M^2 ≤ (4*k+1)*N
  let lower (A : Finset ℕ) (v : ℕ) := (A.filter (fun a => a<v)).image (fun a => v-a)
  let upper (A : Finset ℕ) (v : ℕ) := (A.filter (fun a => v<a)).image (fun a => a-v)
  let floorSize (k : ℕ) := 1000000*k^2
  ∀ {A : Finset ℕ} {N : ℕ} {a : ℕ} {d : ℕ} {k : ℕ} {v : ℕ} (_hA : A ⊆ Icc 1 N) (_hu : uniqueOff A (2*v))
      (_hk : 0<k) (_hn : (floorSize k)^2 ≤ N)
      (_he : lower A v ∩ upper A v ⊆ Icc a (a+d)) (_hd : 6*d ≤ N), sizeBound k A.card N := by
  intro rep uniqueOff sizeBound lower upper floorSize
  let plus (A T : Finset ℕ) := (A ×ˢ T).image (fun p => p.1 + p.2)
  let spanCount (X : Finset ℕ) (m : ℕ) := (plus X (range m)).card
  let breadth (X Y : Finset ℕ) (m N : ℕ) : Prop :=
    N + 6*m < 6*spanCount (X ∩ Y) m ∧
    4*N + 12*m < 3*(spanCount X m + spanCount Y m + 2*spanCount (X ∩ Y) m)
  have breadth_needed : ∀ {A : Finset ℕ} {N : ℕ} {k : ℕ} {v : ℕ} (_hA : A ⊆ Icc 1 N) (_hu : uniqueOff A (2*v))
      (_hk : 0<k) (_hn : (floorSize k)^2 ≤ N) (_hf : ¬sizeBound k A.card N), breadth (lower A v) (upper A v) (6*k*((lower A v).card+(upper A v).card+1)) N := @breadth_needed
  have span_diam : ∀ {a : ℕ} {d : ℕ} {X : Finset ℕ} (_h : X ⊆ Icc a (a+d)) (m : ℕ), spanCount X m ≤ d+m := @span_diam
  have narrow_core {A : Finset ℕ} {N : ℕ} {a : ℕ} {d : ℕ} {k : ℕ} {v : ℕ} (hA : A ⊆ Icc 1 N) (hu : uniqueOff A (2*v))
      (hk : 0<k) (hn : (floorSize k)^2 ≤ N)
      (he : lower A v ∩ upper A v ⊆ Icc a (a+d)) (hd : 6*d ≤ N) :
      sizeBound k A.card N := by
    by_contra hf
    have h := (breadth_needed hA hu hk hn hf).1
    have h' := span_diam he (6*k*((lower A v).card+(upper A v).card+1))
    omega
  exact @narrow_core

lemma dense_needed :
  let rep (A : Finset ℕ) (s : ℕ) := (A ×ˢ A).filter (fun p => p.1 ≤ p.2 ∧ p.1 + p.2 = s)
  let uniqueOff (A : Finset ℕ) (s : ℕ) : Prop :=
    ∀ n : ℕ, 1 < (rep A n).card → n = s
  let sizeBound (k M N : ℕ) : Prop := 3*k*M^2 ≤ (4*k+1)*N
  let lower (A : Finset ℕ) (v : ℕ) := (A.filter (fun a => a<v)).image (fun a => v-a)
  let upper (A : Finset ℕ) (v : ℕ) := (A.filter (fun a => v<a)).image (fun a => a-v)
  let floorSize (k : ℕ) := 1000000*k^2
  ∀ {A : Finset ℕ} {N : ℕ} {k : ℕ} {v : ℕ} (_hA : A ⊆ Icc 1 N) (_hu : uniqueOff A (2*v))
      (_hk : 0<k) (_hn : (floorSize k)^2 ≤ N) (_hf : ¬sizeBound k A.card N), 2*((lower A v).card+(upper A v).card) < 9*(lower A v ∩ upper A v).card := by
  intro rep uniqueOff sizeBound lower upper floorSize
  let reflected (A : Finset ℕ) (s : ℕ) := A.filter (fun a => ∃ b ∈ A, a+b=s)
  let covered (A X Y : Finset ℕ) (v : ℕ) : Prop :=
    ∀ a ∈ A, (∃ x ∈ X, a+x=v) ∨ (∃ y ∈ Y, a=v+y) ∨ a=v
  have sharp_case : ∀ {N : ℕ} {m : ℕ} (_hle : 3*m^2 ≤ 4*N) (k : ℕ), sizeBound k m N := @sharp_case
  have sparse : ∀ {A : Finset ℕ} {s : ℕ} {N : ℕ} (_hA : A ⊆ Icc 1 N) (_hu : uniqueOff A s)
      (_hr : 20*(reflected A s).card ≤ 9*A.card) (_hn : 1000000000000 ≤ N), 3*A.card^2 ≤ 4*N := @sparse
  have sides_card : ∀ (A : Finset ℕ) (v : ℕ), (lower A v).card + (upper A v).card ≤ A.card := @sides_card
  have core_covered : ∀ (A : Finset ℕ) (v : ℕ), covered (reflected A (2*v)) (lower A v ∩ upper A v) (lower A v ∩ upper A v) v := @core_covered
  have covered_card : ∀ {A : Finset ℕ} {v : ℕ} {X : Finset ℕ} {Y : Finset ℕ} (_h : covered A X Y v), A.card ≤ X.card+Y.card+1 := @covered_card
  have large_of_failure : ∀ {N : ℕ} {m : ℕ} {k : ℕ} (_hn : (floorSize k)^2 ≤ N)
      (_hf : ¬sizeBound k m N), floorSize k ≤ m := @large_of_failure
  have dense_needed {A : Finset ℕ} {N : ℕ} {k : ℕ} {v : ℕ} (hA : A ⊆ Icc 1 N) (hu : uniqueOff A (2*v))
      (hk : 0<k) (hn : (floorSize k)^2 ≤ N) (hf : ¬sizeBound k A.card N) :
      2*((lower A v).card+(upper A v).card) < 9*(lower A v ∩ upper A v).card := by
    have hmin : 1000000 ≤ floorSize k := by
      unfold floorSize
      have h : 0 < k^2 := by positivity
      omega
    have hN := le_trans (Nat.pow_le_pow_left hmin 2) hn
    have hM := le_trans hmin (large_of_failure hn hf)
    have hr := covered_card (core_covered A v)
    have hs := sides_card A v
    by_contra! h
    exact hf (sharp_case (sparse hA hu (by omega) hN) k)
  exact @dense_needed

lemma outer_ends :
  let rep (A : Finset ℕ) (s : ℕ) := (A ×ˢ A).filter (fun p => p.1 ≤ p.2 ∧ p.1 + p.2 = s)
  let uniqueOff (A : Finset ℕ) (s : ℕ) : Prop :=
    ∀ n : ℕ, 1 < (rep A n).card → n = s
  let sizeBound (k M N : ℕ) : Prop := 3*k*M^2 ≤ (4*k+1)*N
  let lower (A : Finset ℕ) (v : ℕ) := (A.filter (fun a => a<v)).image (fun a => v-a)
  let upper (A : Finset ℕ) (v : ℕ) := (A.filter (fun a => v<a)).image (fun a => a-v)
  let floorSize (k : ℕ) := 1000000*k^2
  ∀ {A : Finset ℕ} {N : ℕ} {k : ℕ} {v : ℕ} (_hA : A ⊆ Icc 1 N) (_hu : uniqueOff A (2*v))
      (_hk : 0<k) (_hn : (floorSize k)^2 ≤ N) {a b d e : ℕ}
      (_hx : lower A v ⊆ Icc a (a+d)) (_hy : upper A v ⊆ Icc b (b+e))
      (_hlen : 3*(d+e) ≤ 2*N), sizeBound k A.card N := by
  intro rep uniqueOff sizeBound lower upper floorSize
  let plus (A T : Finset ℕ) := (A ×ˢ T).image (fun p => p.1 + p.2)
  let spanCount (X : Finset ℕ) (m : ℕ) := (plus X (range m)).card
  let breadth (X Y : Finset ℕ) (m N : ℕ) : Prop :=
    N + 6*m < 6*spanCount (X ∩ Y) m ∧
    4*N + 12*m < 3*(spanCount X m + spanCount Y m + 2*spanCount (X ∩ Y) m)
  have breadth_needed : ∀ {A : Finset ℕ} {N : ℕ} {k : ℕ} {v : ℕ} (_hA : A ⊆ Icc 1 N) (_hu : uniqueOff A (2*v))
      (_hk : 0<k) (_hn : (floorSize k)^2 ≤ N) (_hf : ¬sizeBound k A.card N), breadth (lower A v) (upper A v) (6*k*((lower A v).card+(upper A v).card+1)) N := @breadth_needed
  have span_diam : ∀ {a : ℕ} {d : ℕ} {X : Finset ℕ} (_h : X ⊆ Icc a (a+d)) (m : ℕ), spanCount X m ≤ d+m := @span_diam
  have outer_ends {A : Finset ℕ} {N : ℕ} {k : ℕ} {v : ℕ} (hA : A ⊆ Icc 1 N) (hu : uniqueOff A (2*v))
      (hk : 0<k) (hn : (floorSize k)^2 ≤ N) {a b d e : ℕ}
      (hx : lower A v ⊆ Icc a (a+d)) (hy : upper A v ⊆ Icc b (b+e))
      (hlen : 3*(d+e) ≤ 2*N) : sizeBound k A.card N := by
    by_contra hf
    have h := (breadth_needed hA hu hk hn hf).2
    let m := 6*k*((lower A v).card+(upper A v).card+1)
    have h₁ := span_diam hx m
    have h₂ := span_diam hy m
    have h₃ := span_diam (show lower A v ∩ upper A v ⊆ Icc a (a+d) from
      Subset.trans inter_subset_left hx) m
    have h₄ := span_diam (show lower A v ∩ upper A v ⊆ Icc b (b+e) from
      Subset.trans inter_subset_right hy) m
    dsimp [m] at h₁ h₂ h₃ h₄
    omega
  exact @outer_ends

-- Convert the finite integer estimate to the required real constant.
lemma real_bound :
  let sizeBound (k M N : ℕ) : Prop := 3*k*M^2 ≤ (4*k+1)*N
  ∀ {k m N : ℕ} {ε : ℝ} (_hε : 0<ε) (_hk : 0<k) (_hεk : 1 ≤ (k:ℝ)*ε)
      (_h : sizeBound k m N), (m:ℝ) ≤ (1+ε)*(2 / Real.sqrt 3)*Real.sqrt (N:ℝ) := by
  intro sizeBound
  have real_bound {k m N : ℕ} {ε : ℝ} (hε : 0<ε) (hk : 0<k) (hεk : 1 ≤ (k:ℝ)*ε)
      (h : sizeBound k m N) :
      (m:ℝ) ≤ (1+ε)*(2 / Real.sqrt 3)*Real.sqrt (N:ℝ) := by
    unfold sizeBound at h
    have h₁ : (3:ℝ)*k*(m:ℝ)^2 ≤ (4*(k:ℝ)+1)*N := by exact_mod_cast h
    have h₂ : 4*(k:ℝ)+1 ≤ 4*(k:ℝ)*(1+ε)^2 := by
      nlinarith only [hεk, show 0 ≤ (k:ℝ)*ε^2 by positivity]
    have h₃ : 3*(m:ℝ)^2 ≤ 4*(1+ε)^2*N := by
      apply le_of_mul_le_mul_left _ (show (0:ℝ) < k by positivity)
      nlinarith only [h₁,mul_le_mul_of_nonneg_right h₂ (show 0 ≤ (N:ℝ) by positivity)]
    have h₄ : ((1+ε)*(2/Real.sqrt 3)*Real.sqrt (N:ℝ))^2 = 4*(1+ε)^2*N / 3 := by
      rw [mul_pow,mul_pow,div_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3),
        Real.sq_sqrt (Nat.cast_nonneg N)]
      ring
    apply le_of_sq_le_sq _ (by positivity)
    rw [h₄]
    linarith only [h₃]
  exact @real_bound

lemma choose_k :
  ∀ {ε : ℝ} (_hε : 0<ε), ∃ k : ℕ, 0<k ∧ 1 ≤ (k:ℝ)*ε := by
  have choose_k {ε : ℝ} (hε : 0<ε) : ∃ k : ℕ, 0<k ∧ 1 ≤ (k:ℝ)*ε := by
    obtain ⟨k,hk⟩ := exists_nat_gt (1/ε)
    have hp : (0:ℝ)<k := lt_trans (by positivity) hk
    exact ⟨k,by exact_mod_cast hp,((div_lt_iff₀ hε).mp hk).le⟩
  exact @choose_k

lemma even_case :
  let rep (A : Finset ℕ) (s : ℕ) := (A ×ˢ A).filter (fun p => p.1 ≤ p.2 ∧ p.1 + p.2 = s)
  let uniqueOff (A : Finset ℕ) (s : ℕ) : Prop :=
    ∀ n : ℕ, 1 < (rep A n).card → n = s
  ∀ {A : Finset ℕ} {N : ℕ} {v : ℕ} (_hA : A ⊆ Icc 1 N) (_hv : 1 < (rep A (2*v)).card)
      (_ho : ∀ n : ℕ, (rep A (2*n+1)).card ≤ 1)
      (_he : ∀ u w : ℕ, 1 < (rep A (2*u)).card → 1 < (rep A (2*w)).card → u=w), v ≤ N ∧ uniqueOff A (2*v) := by
  intro rep uniqueOff
  have even_case {A : Finset ℕ} {N : ℕ} {v : ℕ} (hA : A ⊆ Icc 1 N) (hv : 1 < (rep A (2*v)).card)
      (ho : ∀ n : ℕ, (rep A (2*n+1)).card ≤ 1)
      (he : ∀ u w : ℕ, 1 < (rep A (2*u)).card → 1 < (rep A (2*w)).card → u=w) :
      v ≤ N ∧ uniqueOff A (2*v) := by
    obtain ⟨p,hp,_,_,_⟩ := one_lt_card.mp hv
    obtain ⟨ha,_,hs⟩ := mem_filter.mp hp
    have h₁ := (mem_Icc.mp (hA (mem_product.mp ha).1)).2
    have h₂ := (mem_Icc.mp (hA (mem_product.mp ha).2)).2
    refine ⟨by omega,?_⟩
    intro n hn
    have hpar : n=2*(n/2) ∨ n=2*(n/2)+1 := by omega
    rcases hpar with h|h
    · rw [h] at hn
      rw [h,he _ _ hn hv]
    · rw [h] at hn
      exact False.elim (not_lt.mpr (ho _) hn)
  exact @even_case

lemma inherited :
  let rep (A : Finset ℕ) (s : ℕ) := (A ×ˢ A).filter (fun p => p.1 ≤ p.2 ∧ p.1 + p.2 = s)
  let uniqueOff (A : Finset ℕ) (s : ℕ) : Prop :=
    ∀ n : ℕ, 1 < (rep A n).card → n = s
  ∀ {A : Finset ℕ} {s : ℕ} {T : Finset ℕ} (_hu : uniqueOff A s) (_h : T ⊆ A), uniqueOff T s := by
  intro rep uniqueOff
  have inherited {A : Finset ℕ} {s : ℕ} {T : Finset ℕ} (hu : uniqueOff A s) (h : T ⊆ A) : uniqueOff T s := by
    intro n hn
    apply hu
    refine lt_of_lt_of_le hn (card_le_card ?_)
    intro p hp
    obtain ⟨hp,he⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨mem_product.mpr ⟨h (mem_product.mp hp).1,h (mem_product.mp hp).2⟩,he⟩
  exact @inherited

-- An improved scale accommodates a small number of omitted elements.
lemma restore :
  let sizeBound (k M N : ℕ) : Prop := 3*k*M^2 ≤ (4*k+1)*N
  ∀ {N : ℕ} {k : ℕ} {M r t : ℕ} (_hk : 0<k) (_hr : sizeBound (2*k) r N)
      (_hM : M ≤ r+t) (_ht : 24*k*t ≤ M), sizeBound k M N := by
  intro sizeBound
  have restore {N : ℕ} {k : ℕ} {M r t : ℕ} (hk : 0<k) (hr : sizeBound (2*k) r N)
      (hM : M ≤ r+t) (ht : 24*k*t ≤ M) : sizeBound k M N := by
    have h₁ : M^2 ≤ r^2 + 2*M*t := by
      nlinarith only [Nat.mul_le_mul_left (2*M) hM, sq_nonneg ((M:ℤ)-r)]
    have h₂ : (12*k)*M^2 ≤ 12*k*r^2+M^2 := by
      nlinarith only [Nat.mul_le_mul_left (12*k) h₁,Nat.mul_le_mul_left M ht]
    unfold sizeBound at hr ⊢
    have h₃ : 3*(12*k)*M^2 ≤ 3*M^2+6*(8*k+1)*N := by
      nlinarith only [h₂,hr]
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 12*k-1 by omega)
    have hsub : 12*k-1+1=12*k := by omega
    nlinarith only [Nat.mul_le_mul_left k h₃,
      Nat.mul_le_mul_right N (show 1 ≤ 2*k by omega),
      congrArg (fun z => z*(3*k*M^2)) hsub,congrArg (fun z => z*((4*k+1)*N)) hsub]
  exact @restore

lemma removal_loss :
  let removeSides (A : Finset ℕ) (v : ℕ) (X Y : Finset ℕ) :=
    A.filter (fun a => v-a ∉ X ∧ a-v ∉ Y)
  ∀ {A : Finset ℕ} {v : ℕ} {P Q : Finset ℕ} (_hp : 0 ∉ P) (_hq : 0 ∉ Q), A.card ≤ (removeSides A v P Q).card+(P.card+Q.card) := by
  intro removeSides
  have removal_loss {A : Finset ℕ} {v : ℕ} {P Q : Finset ℕ} (hp : 0 ∉ P) (hq : 0 ∉ Q) :
      A.card ≤ (removeSides A v P Q).card+(P.card+Q.card) := by
    have hs : A ⊆ removeSides A v P Q ∪
        ((P.image (fun t => v-t)) ∪ (Q.image (fun t => v+t))) := by
      intro a ha
      by_cases h : v-a ∈ P
      · have hx : v-a ≠ 0 := fun e => hp (e ▸ h)
        exact mem_union.mpr (Or.inr (mem_union.mpr
          (Or.inl (mem_image.mpr ⟨v-a,h,by omega⟩))))
      by_cases h' : a-v ∈ Q
      · have hy : a-v ≠ 0 := fun e => hq (e ▸ h')
        exact mem_union.mpr (Or.inr (mem_union.mpr
          (Or.inr (mem_image.mpr ⟨a-v,h',by omega⟩))))
      exact mem_union.mpr (Or.inl (mem_filter.mpr ⟨ha,h,h'⟩))
    refine (card_le_card hs).trans ((card_union_le _ _).trans ?_)
    exact Nat.add_le_add_left ((card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)) _
  exact @removal_loss

-- Trim outliers on one side or both. The midpoint is harmless.
lemma robust_needed :
  let rep (A : Finset ℕ) (s : ℕ) := (A ×ˢ A).filter (fun p => p.1 ≤ p.2 ∧ p.1 + p.2 = s)
  let uniqueOff (A : Finset ℕ) (s : ℕ) : Prop :=
    ∀ n : ℕ, 1 < (rep A n).card → n = s
  let sizeBound (k M N : ℕ) : Prop := 3*k*M^2 ≤ (4*k+1)*N
  let lower (A : Finset ℕ) (v : ℕ) := (A.filter (fun a => a<v)).image (fun a => v-a)
  let upper (A : Finset ℕ) (v : ℕ) := (A.filter (fun a => v<a)).image (fun a => a-v)
  let floorSize (k : ℕ) := 1000000*k^2
  let robust (X Y : Finset ℕ) (k N : ℕ) : Prop :=
    (∀ a d : ℕ, 6*d ≤ N →
      X.card+Y.card < 24*k*((X ∩ Y) \ Icc a (a+d)).card) ∧
    (∀ a b d e : ℕ, 3*(d+e) ≤ 2*N →
      X.card+Y.card < 24*k*((X \ Icc a (a+d)).card+(Y \ Icc b (b+e)).card))
  ∀ {A : Finset ℕ} {N : ℕ} {k : ℕ} {v : ℕ} (_hA : A ⊆ Icc 1 N) (_hu : uniqueOff A (2*v))
      (_hk : 0<k) (_hn : (floorSize (2*k))^2 ≤ N) (_hf : ¬sizeBound k A.card N), robust (lower A v) (upper A v) k N := by
  intro rep uniqueOff sizeBound lower upper floorSize robust
  let removeSides (A : Finset ℕ) (v : ℕ) (X Y : Finset ℕ) :=
    A.filter (fun a => v-a ∉ X ∧ a-v ∉ Y)
  have lower_iff : ∀ {A : Finset ℕ} {v : ℕ} {x : ℕ}, x ∈ lower A v ↔ 0<x ∧ ∃ a ∈ A, a+x=v := @lower_iff
  have upper_iff : ∀ {A : Finset ℕ} {v : ℕ} {x : ℕ}, x ∈ upper A v ↔ 0<x ∧ v+x ∈ A := @upper_iff
  have sides_card : ∀ (A : Finset ℕ) (v : ℕ), (lower A v).card + (upper A v).card ≤ A.card := @sides_card
  have narrow_core : ∀ {A : Finset ℕ} {N : ℕ} {a : ℕ} {d : ℕ} {k : ℕ} {v : ℕ} (_hA : A ⊆ Icc 1 N) (_hu : uniqueOff A (2*v))
      (_hk : 0<k) (_hn : (floorSize k)^2 ≤ N)
      (_he : lower A v ∩ upper A v ⊆ Icc a (a+d)) (_hd : 6*d ≤ N), sizeBound k A.card N := @narrow_core
  have outer_ends : ∀ {A : Finset ℕ} {N : ℕ} {k : ℕ} {v : ℕ} (_hA : A ⊆ Icc 1 N) (_hu : uniqueOff A (2*v))
      (_hk : 0<k) (_hn : (floorSize k)^2 ≤ N) {a b d e : ℕ}
      (_hx : lower A v ⊆ Icc a (a+d)) (_hy : upper A v ⊆ Icc b (b+e))
      (_hlen : 3*(d+e) ≤ 2*N), sizeBound k A.card N := @outer_ends
  have inherited : ∀ {A : Finset ℕ} {s : ℕ} {T : Finset ℕ} (_hu : uniqueOff A s) (_h : T ⊆ A), uniqueOff T s := @inherited
  have restore : ∀ {N : ℕ} {k : ℕ} {M r t : ℕ} (_hk : 0<k) (_hr : sizeBound (2*k) r N)
      (_hM : M ≤ r+t) (_ht : 24*k*t ≤ M), sizeBound k M N := @restore
  have removal_loss : ∀ {A : Finset ℕ} {v : ℕ} {P Q : Finset ℕ} (_hp : 0 ∉ P) (_hq : 0 ∉ Q), A.card ≤ (removeSides A v P Q).card+(P.card+Q.card) := @removal_loss
  have removed_lower {A : Finset ℕ} {v : ℕ} {P Q : Finset ℕ} :
      lower (removeSides A v P Q) v ⊆ lower A v \ P := by
    intro x hx
    obtain ⟨hx,a,ha,he⟩ := lower_iff.mp hx
    obtain ⟨ha,hp,_⟩ := mem_filter.mp ha
    exact mem_sdiff.mpr ⟨lower_iff.mpr ⟨hx,a,ha,he⟩,by rwa [show x=v-a by omega]⟩
  have removed_upper {A : Finset ℕ} {v : ℕ} {P Q : Finset ℕ} :
      upper (removeSides A v P Q) v ⊆ upper A v \ Q := by
    intro x hx
    obtain ⟨hx,ha⟩ := upper_iff.mp hx
    obtain ⟨ha,_,hq⟩ := mem_filter.mp ha
    exact mem_sdiff.mpr ⟨upper_iff.mpr ⟨hx,ha⟩,by simpa using hq⟩
  have robust_needed {A : Finset ℕ} {N : ℕ} {k : ℕ} {v : ℕ} (hA : A ⊆ Icc 1 N) (hu : uniqueOff A (2*v))
      (hk : 0<k) (hn : (floorSize (2*k))^2 ≤ N) (hf : ¬sizeBound k A.card N) :
      robust (lower A v) (upper A v) k N := by
    have hL : 0 ∉ lower A v := by simp [lower_iff]
    have hR : 0 ∉ upper A v := by simp [upper_iff]
    have hs := sides_card A v
    constructor
    · intro a d hd
      let P := (lower A v ∩ upper A v) \ Icc a (a+d)
      have hp : 0 ∉ P := fun e => hL (mem_inter.mp (mem_sdiff.mp e).1).1
      let S := removeSides A v P ∅
      have hsub : S ⊆ A := filter_subset _ _
      have hc : lower S v ∩ upper S v ⊆ Icc a (a+d) := by
        intro x hx
        obtain ⟨hx,hy⟩ := mem_inter.mp hx
        obtain ⟨h₁,h₂⟩ := mem_sdiff.mp (removed_lower hx)
        have h₃ := (mem_sdiff.mp (removed_upper hy)).1
        exact Classical.byContradiction (fun hn' => h₂ (mem_sdiff.mpr ⟨mem_inter.mpr ⟨h₁,h₃⟩,hn'⟩))
      have hr := narrow_core (Subset.trans hsub hA) (inherited hu hsub)
        (by positivity : 0<2*k) hn hc hd
      have hM : A.card ≤ S.card+P.card := by
        simpa [S] using (removal_loss (A:=A) (v:=v) hp (notMem_empty 0))
      by_contra! hh
      exact hf (restore hk hr hM (hh.trans hs))
    · intro a b d e hlen
      let P := lower A v \ Icc a (a+d)
      let Q := upper A v \ Icc b (b+e)
      have hp : 0 ∉ P := fun t => hL (mem_sdiff.mp t).1
      have hq : 0 ∉ Q := fun t => hR (mem_sdiff.mp t).1
      let S := removeSides A v P Q
      have hsub : S ⊆ A := filter_subset _ _
      have hx : lower S v ⊆ Icc a (a+d) := by
        intro x hx
        obtain ⟨h₁,h₂⟩ := mem_sdiff.mp (removed_lower hx)
        exact Classical.byContradiction (fun hn' => h₂ (mem_sdiff.mpr ⟨h₁,hn'⟩))
      have hy : upper S v ⊆ Icc b (b+e) := by
        intro y hy
        obtain ⟨h₁,h₂⟩ := mem_sdiff.mp (removed_upper hy)
        exact Classical.byContradiction (fun hn' => h₂ (mem_sdiff.mpr ⟨h₁,hn'⟩))
      have hr := outer_ends (Subset.trans hsub hA) (inherited hu hsub)
        (by positivity : 0<2*k) hn hx hy hlen
      by_contra! hh
      exact hf (restore hk hr (removal_loss hp hq) (hh.trans hs))
  exact @robust_needed

-- Extract a single Sidon set when almost every element has a partner.
lemma isolated_inter :
  let edge (X Y : Finset ℕ) (x y : ℕ) : Prop := (x ∈ X ∧ y ∈ X) ∨ (x ∈ Y ∧ y ∈ Y)
  let packing (X Y : Finset ℕ) : Prop :=
    (∀ x y z w : ℕ, x < y → edge X Y x y → edge X Y z w → x+w=y+z → x=z) ∧
    (∀ x y : ℕ, edge X Y x y → ∀ z ∈ X, ∀ w ∈ Y, x+z+w ≠ y)
  let isolated (B : Finset ℕ) : Prop :=
    (∀ x ∈ B, ∀ y ∈ B, ∀ z ∈ B, ∀ w ∈ B, x<y → x+w=y+z → x=z) ∧
    (∀ x ∈ B, ∀ y ∈ B, ∀ z ∈ B, x+y+z ∉ B)
  ∀ {X : Finset ℕ} {Y : Finset ℕ} (_h : packing X Y), isolated (X ∩ Y) := by
  intro edge packing isolated
  have isolated_inter {X : Finset ℕ} {Y : Finset ℕ} (h : packing X Y) : isolated (X ∩ Y) := by
    constructor
    · intro x hx y hy z hz w hw hxy he
      exact h.1 _ _ _ _ hxy (Or.inl ⟨(mem_inter.mp hx).1,(mem_inter.mp hy).1⟩)
        (Or.inl ⟨(mem_inter.mp hz).1,(mem_inter.mp hw).1⟩) he
    · intro x hx y hy z hz ht
      exact h.2 _ _ (Or.inl ⟨(mem_inter.mp hx).1,(mem_inter.mp ht).1⟩)
        _ (mem_inter.mp hy).1 _ (mem_inter.mp hz).2 rfl
  exact @isolated_inter

lemma disperse_inter :
  let robust (X Y : Finset ℕ) (k N : ℕ) : Prop :=
    (∀ a d : ℕ, 6*d ≤ N →
      X.card+Y.card < 24*k*((X ∩ Y) \ Icc a (a+d)).card) ∧
    (∀ a b d e : ℕ, 3*(d+e) ≤ 2*N →
      X.card+Y.card < 24*k*((X \ Icc a (a+d)).card+(Y \ Icc b (b+e)).card))
  let dispersed (B : Finset ℕ) (k L : ℕ) : Prop :=
    ∀ a d : ℕ, 3*d ≤ 2*L → B.card < 12*k*(B \ Icc a (a+d)).card
  ∀ {N : ℕ} {k : ℕ} {L : ℕ} {X : Finset ℕ} {Y : Finset ℕ} (_hr : robust X Y k N) (_hl : 2*L ≤ N)
      (_he : 48*k*(X.card+Y.card-2*(X ∩ Y).card) ≤ X.card+Y.card), dispersed (X ∩ Y) (4*k) L := by
  intro robust dispersed
  have inter_estimate (X Y I : Finset ℕ) :
      (X \ I).card+(Y \ I).card ≤
        (X.card+Y.card-2*(X ∩ Y).card)+2*((X ∩ Y) \ I).card := by
    have hX : X \ I ⊆ (X \ (X ∩ Y)) ∪ ((X ∩ Y) \ I) := by
      intro x hx
      have t := mem_sdiff.mp hx
      by_cases h : x ∈ X ∩ Y
      · exact mem_union.mpr (Or.inr (mem_sdiff.mpr ⟨h,t.2⟩))
      exact mem_union.mpr (Or.inl (mem_sdiff.mpr ⟨t.1,h⟩))
    have hY : Y \ I ⊆ (Y \ (X ∩ Y)) ∪ ((X ∩ Y) \ I) := by
      intro x hx
      have t := mem_sdiff.mp hx
      by_cases h : x ∈ X ∩ Y
      · exact mem_union.mpr (Or.inr (mem_sdiff.mpr ⟨h,t.2⟩))
      exact mem_union.mpr (Or.inl (mem_sdiff.mpr ⟨t.1,h⟩))
    have h₁ := (card_le_card hX).trans (card_union_le _ _)
    have h₂ := (card_le_card hY).trans (card_union_le _ _)
    rw [card_sdiff_of_subset inter_subset_left] at h₁
    rw [card_sdiff_of_subset inter_subset_right] at h₂
    have h₃ : (X ∩ Y).card ≤ X.card := card_le_card inter_subset_left
    have h₄ : (X ∩ Y).card ≤ Y.card := card_le_card inter_subset_right
    omega
  have disperse_inter {N : ℕ} {k : ℕ} {L : ℕ} {X : Finset ℕ} {Y : Finset ℕ} (hr : robust X Y k N) (hl : 2*L ≤ N)
      (he : 48*k*(X.card+Y.card-2*(X ∩ Y).card) ≤ X.card+Y.card) :
      dispersed (X ∩ Y) (4*k) L := by
    intro a d hd
    have h₁ := hr.2 a a d d (by omega)
    have h₂ := Nat.mul_le_mul_left (24*k) (inter_estimate X Y (Icc a (a+d)))
    have h₃ : (X ∩ Y).card ≤ X.card := card_le_card inter_subset_left
    have h₄ : (X ∩ Y).card ≤ Y.card := card_le_card inter_subset_right
    nlinarith only [h₁,h₂,h₃,h₄,he]
  exact @disperse_inter

lemma core_lift :
  let sizeBound (k M N : ℕ) : Prop := 3*k*M^2 ≤ (4*k+1)*N
  ∀ {N : ℕ} {b : ℕ} {m : ℕ} {k : ℕ} {L : ℕ} (_hk : 0<k) (_hl : 2*L ≤ N)
      (_he : 48*k*(m-2*b) ≤ m)
      (_h : 6*(4*k)*b^2 ≤ (4*(4*k)+1)*L), sizeBound (2*k) m N := by
  intro sizeBound
  have restore : ∀ {N : ℕ} {k : ℕ} {M r t : ℕ} (_hk : 0<k) (_hr : sizeBound (2*k) r N)
      (_hM : M ≤ r+t) (_ht : 24*k*t ≤ M), sizeBound k M N := @restore
  have core_lift {N : ℕ} {b : ℕ} {m : ℕ} {k : ℕ} {L : ℕ} (hk : 0<k) (hl : 2*L ≤ N)
      (he : 48*k*(m-2*b) ≤ m)
      (h : 6*(4*k)*b^2 ≤ (4*(4*k)+1)*L) : sizeBound (2*k) m N := by
    have h₁ : sizeBound (2*(2*k)) (2*b) N := by
      unfold sizeBound
      nlinarith only [h,Nat.mul_le_mul_left (4*(4*k)+1) hl]
    exact restore (by positivity) h₁ (show m ≤ 2*b+(m-2*b) by omega)
      (by rwa [show 24*(2*k)=48*k by ring])
  exact @core_lift

lemma restore_center :
  let sizeBound (k M N : ℕ) : Prop := 3*k*M^2 ≤ (4*k+1)*N
  let lower (A : Finset ℕ) (v : ℕ) := (A.filter (fun a => a<v)).image (fun a => v-a)
  let upper (A : Finset ℕ) (v : ℕ) := (A.filter (fun a => v<a)).image (fun a => a-v)
  let floorSize (k : ℕ) := 1000000*k^2
  ∀ {A : Finset ℕ} {N : ℕ} {k : ℕ} {v : ℕ} (_hk : 0<k) (_hm : floorSize k ≤ A.card)
      (_hs : sizeBound (2*k) ((lower A v).card+(upper A v).card) N), sizeBound k A.card N := by
  intro sizeBound lower upper floorSize
  let covered (A X Y : Finset ℕ) (v : ℕ) : Prop :=
    ∀ a ∈ A, (∃ x ∈ X, a+x=v) ∨ (∃ y ∈ Y, a=v+y) ∨ a=v
  have self_covered : ∀ (A : Finset ℕ) (v : ℕ), covered A (lower A v) (upper A v) v := @self_covered
  have covered_card : ∀ {A : Finset ℕ} {v : ℕ} {X : Finset ℕ} {Y : Finset ℕ} (_h : covered A X Y v), A.card ≤ X.card+Y.card+1 := @covered_card
  have restore : ∀ {N : ℕ} {k : ℕ} {M r t : ℕ} (_hk : 0<k) (_hr : sizeBound (2*k) r N)
      (_hM : M ≤ r+t) (_ht : 24*k*t ≤ M), sizeBound k M N := @restore
  have restore_center {A : Finset ℕ} {N : ℕ} {k : ℕ} {v : ℕ} (hk : 0<k) (hm : floorSize k ≤ A.card)
      (hs : sizeBound (2*k) ((lower A v).card+(upper A v).card) N) :
      sizeBound k A.card N := by
    have he : 24*k*1 ≤ A.card := by
      unfold floorSize at hm
      nlinarith only [hm, Nat.mul_le_mul_left k hk, hk]
    exact restore hk hs (covered_card (self_covered _ _)) he
  exact @restore_center

lemma residue_bound :
  let rep (A : Finset ℕ) (s : ℕ) := (A ×ˢ A).filter (fun p => p.1 ≤ p.2 ∧ p.1 + p.2 = s)
  let uniqueOff (A : Finset ℕ) (s : ℕ) : Prop :=
    ∀ n : ℕ, 1 < (rep A n).card → n = s
  let reflected (A : Finset ℕ) (s : ℕ) := A.filter (fun a => ∃ b ∈ A, a+b=s)
  let residues (X : Finset ℕ) (q : ℕ) := (X.image (fun a => a%q)).card
  ∀ {A : Finset ℕ} {s : ℕ} {N : ℕ} {d : ℕ} {k : ℕ} {q : ℕ} (_hA : A ⊆ Icc 1 N) (_hu : uniqueOff A s) (_hk : 0<k)
      (_hq : 0<q) (_hm : 1000*k^2*q ≤ A.card)
      (_hr : 3*(residues A q + residues (reflected A s) q) ≤ 2*q*d), 6*k*A.card^2 ≤ d*(4*k+1)*N := by
  intro rep uniqueOff reflected residues
  let plus (A T : Finset ℕ) := (A ×ˢ T).image (fun p => p.1 + p.2)
  let lower (A : Finset ℕ) (v : ℕ) := (A.filter (fun a => a<v)).image (fun a => v-a)
  let shifts (q m : ℕ) := (range m).image (fun i => q*i)
  have crude : ∀ {A : Finset ℕ} {s : ℕ} {N : ℕ} (_hA : A ⊆ Icc 1 N) (_hu : uniqueOff A s), A.card^2 ≤ 9*N := @crude
  have expansion : ∀ {A : Finset ℕ} {s : ℕ} (_hu : uniqueOff A s) (T : Finset ℕ), T.card*A.card^2 ≤ ((plus A T).card+(plus (reflected A s) T).card)*(T.card+A.card) := @expansion
  -- Arithmetic progression shifts give lower bounds for modular support.
  have shifts_card {q : ℕ} (hq : 0<q) (m : ℕ) : (shifts q m).card=m := by
    unfold shifts
    rw [card_image_of_injective _ (show Function.Injective (fun i => q*i) from
      fun _ _ e => Nat.mul_left_cancel hq e),card_range]
  have progressions {A : Finset ℕ} {N : ℕ} {q : ℕ} (hA : A ⊆ Icc 1 N) (hq : 0<q) (m : ℕ) :
      (plus A (shifts q m)).card ≤ (N/q+m)*residues A q := by
    let P := range (N/q+m) ×ˢ (A.image (fun a => a%q))
    have hs : plus A (shifts q m) ⊆ P.image (fun p => q*p.1+p.2) := by
      intro t ht
      obtain ⟨⟨a,i⟩,hp,rfl⟩ := mem_image.mp ht
      obtain ⟨ha,hi⟩ := mem_product.mp hp
      change a ∈ A at ha
      change i ∈ shifts q m at hi
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
      refine mem_image.mpr ⟨((a+q*j)/q,(a+q*j)%q),mem_product.mpr ⟨?_,?_⟩,Nat.div_add_mod _ _⟩
      · rw [Nat.add_mul_div_left _ _ hq]
        exact mem_range.mpr (Nat.add_lt_add_of_le_of_lt
          (Nat.div_le_div_right (mem_Icc.mp (hA ha)).2) (mem_range.mp hj))
      · rw [Nat.add_mul_mod_self_left]
        exact mem_image_of_mem _ ha
    refine (card_le_card hs).trans (card_image_le.trans ?_)
    unfold P residues
    rw [card_product,card_range]
  have modular_expansion {A : Finset ℕ} {s : ℕ} {N : ℕ} {k : ℕ} {q : ℕ} (hA : A ⊆ Icc 1 N) (hu : uniqueOff A s) (hq : 0<q) :
      6*k*A.card^2 ≤
        (N/q+6*k*A.card)*(residues A q + residues (reflected A s) q)*(6*k+1) := by
    by_cases h : A.card=0
    · simp [h]
    have hp := Nat.pos_of_ne_zero h
    let t := 6*k*A.card
    have he := expansion hu (shifts q t)
    rw [shifts_card hq] at he
    have hr : reflected A s ⊆ Icc 1 N := Subset.trans (filter_subset _ _) hA
    apply Nat.le_of_mul_le_mul_left _ hp
    calc
      _ = t*A.card^2 := by unfold t; ring
      _ ≤ _ := he
      _ ≤ ((N/q+t)*residues A q + (N/q+t)*residues (reflected A s) q)*(t+A.card) :=
        Nat.mul_le_mul_right _ (Nat.add_le_add (progressions hA hq t) (progressions hr hq t))
      _ = _ := by unfold t; ring
  have mod_small {A : Finset ℕ} {s : ℕ} {N : ℕ} {k : ℕ} {q : ℕ} (hA : A ⊆ Icc 1 N) (hu : uniqueOff A s) (hk : 0<k)
      (hq : 1000*k^2*q ≤ A.card) : 12*k*q*A.card*(6*k+1) ≤ N := by
    have h₁ : 12*k*(6*k+1) ≤ 84*k^2 := by
      nlinarith only [Nat.mul_le_mul_left k hk]
    have h₂ : 9*(12*k*(6*k+1))*q ≤ A.card := by
      nlinarith only [hq, Nat.mul_le_mul_right q h₁, Nat.zero_le (k^2*q)]
    nlinarith only [Nat.mul_le_mul_right A.card h₂,crude hA hu]
  have residue_bound {A : Finset ℕ} {s : ℕ} {N : ℕ} {d : ℕ} {k : ℕ} {q : ℕ} (hA : A ⊆ Icc 1 N) (hu : uniqueOff A s) (hk : 0<k)
      (hq : 0<q) (hm : 1000*k^2*q ≤ A.card)
      (hr : 3*(residues A q + residues (reflected A s) q) ≤ 2*q*d) :
      6*k*A.card^2 ≤ d*(4*k+1)*N := by
    have he := modular_expansion hA hu hq (k:=k)
    have hs := mod_small hA hu hk hm
    have hf : 2*q*(N/q+6*k*A.card)*(6*k+1) ≤ 3*(4*k+1)*N := by
      nlinarith only [hs,Nat.mul_le_mul_right (2*(6*k+1)) (Nat.mul_div_le N q)]
    nlinarith only [Nat.mul_le_mul_right ((N/q+6*k*A.card)*(6*k+1)) hr,
      Nat.mul_le_mul_left d hf,he]
  exact @residue_bound

lemma single_off :
  let rep (A : Finset ℕ) (s : ℕ) := (A ×ˢ A).filter (fun p => p.1 ≤ p.2 ∧ p.1 + p.2 = s)
  let uniqueOff (A : Finset ℕ) (s : ℕ) : Prop :=
    ∀ n : ℕ, 1 < (rep A n).card → n = s
  ∀ {X : Finset ℕ} (_hs : ∀ x ∈ X, ∀ y ∈ X, ∀ z ∈ X, ∀ w ∈ X, x<y → x+w=y+z → x=z), uniqueOff X 0 := by
  intro rep uniqueOff
  have single_off {X : Finset ℕ} (hs : ∀ x ∈ X, ∀ y ∈ X, ∀ z ∈ X, ∀ w ∈ X, x<y → x+w=y+z → x=z) : uniqueOff X 0 := by
    intro n hn
    obtain ⟨⟨a,b⟩,hp,⟨c,d⟩,ht,hne⟩ := one_lt_card.mp hn
    simp only [rep,mem_filter,mem_product] at hp ht
    simp only [Ne,Prod.mk.injEq] at hne
    rcases lt_trichotomy a c with h|h|h
    · have he := hs _ hp.1.1 _ ht.1.1 _ ht.1.2 _ hp.1.2 h (by omega)
      omega
    · omega
    · have he := hs _ ht.1.1 _ hp.1.1 _ hp.1.2 _ ht.1.2 h (by omega)
      omega
  exact @single_off

lemma single_residue :
  let isolated (B : Finset ℕ) : Prop :=
    (∀ x ∈ B, ∀ y ∈ B, ∀ z ∈ B, ∀ w ∈ B, x<y → x+w=y+z → x=z) ∧
    (∀ x ∈ B, ∀ y ∈ B, ∀ z ∈ B, x+y+z ∉ B)
  let residues (X : Finset ℕ) (q : ℕ) := (X.image (fun a => a%q)).card
  ∀ {k : ℕ} {L : ℕ} {X : Finset ℕ} {q : ℕ} (_hx : X ⊆ Icc 1 L) (_hs : isolated X)
      (_hk : 0<k) (_hq : 0<q) (_hm : 1000*k^2*q ≤ X.card) (_hr : 3*residues X q ≤ 2*q), 6*k*X.card^2 ≤ (4*k+1)*L := by
  intro isolated residues
  let rep (A : Finset ℕ) (s : ℕ) := (A ×ˢ A).filter (fun p => p.1 ≤ p.2 ∧ p.1 + p.2 = s)
  let uniqueOff (A : Finset ℕ) (s : ℕ) : Prop :=
    ∀ n : ℕ, 1 < (rep A n).card → n = s
  let reflected (A : Finset ℕ) (s : ℕ) := A.filter (fun a => ∃ b ∈ A, a+b=s)
  have residue_bound : ∀ {A : Finset ℕ} {s : ℕ} {N : ℕ} {d : ℕ} {k : ℕ} {q : ℕ} (_hA : A ⊆ Icc 1 N) (_hu : uniqueOff A s) (_hk : 0<k)
      (_hq : 0<q) (_hm : 1000*k^2*q ≤ A.card)
      (_hr : 3*(residues A q + residues (reflected A s) q) ≤ 2*q*d), 6*k*A.card^2 ≤ d*(4*k+1)*N := @residue_bound
  have single_off : ∀ {X : Finset ℕ} (_hs : ∀ x ∈ X, ∀ y ∈ X, ∀ z ∈ X, ∀ w ∈ X, x<y → x+w=y+z → x=z), uniqueOff X 0 := @single_off
  have no_zero {L : ℕ} {X : Finset ℕ} (hx : X ⊆ Icc 1 L) : reflected X 0 = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro x h
    obtain ⟨hh,y,_,e⟩ := mem_filter.mp h
    have ht := (mem_Icc.mp (hx hh)).1
    omega
  have single_residue {k : ℕ} {L : ℕ} {X : Finset ℕ} {q : ℕ} (hx : X ⊆ Icc 1 L) (hs : isolated X)
      (hk : 0<k) (hq : 0<q) (hm : 1000*k^2*q ≤ X.card) (hr : 3*residues X q ≤ 2*q) :
      6*k*X.card^2 ≤ (4*k+1)*L := by
    have he := residue_bound (d:=1) hx (single_off hs.1) hk hq hm
      (by simpa [no_zero hx,residues] using hr)
    simpa using he
  exact @single_residue

lemma mod_needed :
  let rep (A : Finset ℕ) (s : ℕ) := (A ×ˢ A).filter (fun p => p.1 ≤ p.2 ∧ p.1 + p.2 = s)
  let uniqueOff (A : Finset ℕ) (s : ℕ) : Prop :=
    ∀ n : ℕ, 1 < (rep A n).card → n = s
  let sizeBound (k M N : ℕ) : Prop := 3*k*M^2 ≤ (4*k+1)*N
  let lower (A : Finset ℕ) (v : ℕ) := (A.filter (fun a => a<v)).image (fun a => v-a)
  let upper (A : Finset ℕ) (v : ℕ) := (A.filter (fun a => v<a)).image (fun a => a-v)
  let floorSize (k : ℕ) := 1000000*k^2
  let sideRes (X Y : Finset ℕ) (v q : ℕ) :=
    ((X.image (fun x => (v-x)%q)) ∪ (Y.image (fun y => (v+y)%q))).card
  let fullMixed (X Y : Finset ℕ) (k v : ℕ) : Prop :=
    ∀ q : ℕ, 0<q → 1000*(2*k)^2*q+1 ≤ X.card+Y.card →
      4*q < 3*(sideRes X Y v q + sideRes (X ∩ Y) (X ∩ Y) v q)
  ∀ {A : Finset ℕ} {N : ℕ} {k : ℕ} {v : ℕ} (_hA : A ⊆ Icc 1 N) (_hu : uniqueOff A (2*v))
      (_hk : 0<k) (_hn : (floorSize k)^2 ≤ N) (_hf : ¬sizeBound k A.card N), fullMixed (lower A v) (upper A v) k v := by
  intro rep uniqueOff sizeBound lower upper floorSize sideRes fullMixed
  let reflected (A : Finset ℕ) (s : ℕ) := A.filter (fun a => ∃ b ∈ A, a+b=s)
  let covered (A X Y : Finset ℕ) (v : ℕ) : Prop :=
    ∀ a ∈ A, (∃ x ∈ X, a+x=v) ∨ (∃ y ∈ Y, a=v+y) ∨ a=v
  let residues (X : Finset ℕ) (q : ℕ) := (X.image (fun a => a%q)).card
  have sides_card : ∀ (A : Finset ℕ) (v : ℕ), (lower A v).card + (upper A v).card ≤ A.card := @sides_card
  have self_covered : ∀ (A : Finset ℕ) (v : ℕ), covered A (lower A v) (upper A v) v := @self_covered
  have core_covered : ∀ (A : Finset ℕ) (v : ℕ), covered (reflected A (2*v)) (lower A v ∩ upper A v) (lower A v ∩ upper A v) v := @core_covered
  have large_of_failure : ∀ {N : ℕ} {m : ℕ} {k : ℕ} (_hn : (floorSize k)^2 ≤ N)
      (_hf : ¬sizeBound k m N), floorSize k ≤ m := @large_of_failure
  have inherited : ∀ {A : Finset ℕ} {s : ℕ} {T : Finset ℕ} (_hu : uniqueOff A s) (_h : T ⊆ A), uniqueOff T s := @inherited
  have restore : ∀ {N : ℕ} {k : ℕ} {M r t : ℕ} (_hk : 0<k) (_hr : sizeBound (2*k) r N)
      (_hM : M ≤ r+t) (_ht : 24*k*t ≤ M), sizeBound k M N := @restore
  have residue_bound : ∀ {A : Finset ℕ} {s : ℕ} {N : ℕ} {d : ℕ} {k : ℕ} {q : ℕ} (_hA : A ⊆ Icc 1 N) (_hu : uniqueOff A s) (_hk : 0<k)
      (_hq : 0<q) (_hm : 1000*k^2*q ≤ A.card)
      (_hr : 3*(residues A q + residues (reflected A s) q) ≤ 2*q*d), 6*k*A.card^2 ≤ d*(4*k+1)*N := @residue_bound
  have trace_bound {A : Finset ℕ} {T : Finset ℕ} {v : ℕ} {X : Finset ℕ} {Y : Finset ℕ} (h : covered A X Y v) (hT : T ⊆ A) (hv : v ∉ T) (q : ℕ) :
      residues T q ≤ sideRes X Y v q := by
    apply card_le_card
    intro t ht
    obtain ⟨a,ha,rfl⟩ := mem_image.mp ht
    rcases h a (hT ha) with ⟨x,hx,e⟩ | ⟨y,hy,e⟩ | e
    · exact mem_union.mpr (Or.inl (mem_image.mpr ⟨x,hx,by rw [show v-x=a by omega]⟩))
    · exact mem_union.mpr (Or.inr (mem_image.mpr ⟨y,hy,by rw [e]⟩))
    · exact False.elim (hv (e ▸ ha))
  have reflected_mono {A : Finset ℕ} {s : ℕ} {T : Finset ℕ} (h : T ⊆ A) : reflected T s ⊆ reflected A s := by
    intro t ht
    obtain ⟨ht,u,hu,e⟩ := mem_filter.mp ht
    exact mem_filter.mpr ⟨h ht,u,h hu,e⟩
  have mod_needed {A : Finset ℕ} {N : ℕ} {k : ℕ} {v : ℕ} (hA : A ⊆ Icc 1 N) (hu : uniqueOff A (2*v))
      (hk : 0<k) (hn : (floorSize k)^2 ≤ N) (hf : ¬sizeBound k A.card N) :
      fullMixed (lower A v) (upper A v) k v := by
    intro q hq hm
    by_contra! hr
    let S := A.erase v
    have hs : S ⊆ A := erase_subset _ _
    have hz : v ∉ S := notMem_erase _ _
    have he : A.card ≤ S.card+1 := by
      unfold S
      rw [card_erase_eq_ite]
      split <;> omega
    have h₁ := trace_bound (self_covered A v) hs hz q
    have h₂ := trace_bound (core_covered A v) (reflected_mono hs)
      (fun ht => hz (mem_filter.mp ht).1) q
    have hc := sides_card A v
    have hw : 1000*(2*k)^2*q ≤ S.card := by omega
    have h₃ := residue_bound (d:=2) (Subset.trans hs hA) (inherited hu hs)
      (show 0<2*k by positivity) hq hw (by omega)
    have hb : sizeBound (2*k) S.card N := by
      unfold sizeBound
      nlinarith only [h₃]
    have hp := large_of_failure hn hf
    have ht : 24*k*1 ≤ A.card := by
      unfold floorSize at hp
      nlinarith only [hp, Nat.mul_le_mul_left k hk, hk]
    exact hf (restore hk hb he ht)
  exact @mod_needed

lemma dot_card :
  let pairs (A : Finset ℕ) (i j : ℕ) :=
    (A ×ˢ A).filter (fun p => p.1+i=p.2+j)
  let plus (A T : Finset ℕ) := (A ×ˢ T).image (fun p => p.1 + p.2)
  let hits (A : Finset ℕ) (i t : ℕ) := ∑ a ∈ A, if a+i=t then (1:ℕ) else 0
  ∀ {i : ℕ} {T : Finset ℕ} (S : Finset ℕ) (_hi : i ∈ T) (j : ℕ), ∑ t ∈ plus S T, hits S i t * hits S j t = (pairs S i j).card := by
  intro pairs plus hits
  let rate (Q : Finset ℕ) (x : ℕ) : ℕ := if x ∈ Q then 1 else 2
  let charge (A Q : Finset ℕ) (i j : ℕ) := ∑ p ∈ pairs A i j, rate Q (p.1+i)
  have hits_dot : ∀ {i : ℕ} {T : Finset ℕ} (A Q : Finset ℕ) (_hi : i ∈ T) (j : ℕ), ∑ t ∈ plus A T, rate Q t * (hits A i t * hits A j t) = charge A Q i j := @hits_dot
  have dot_card {i : ℕ} {T : Finset ℕ} (S : Finset ℕ) (hi : i ∈ T) (j : ℕ) :
      ∑ t ∈ plus S T, hits S i t * hits S j t = (pairs S i j).card := by
    have h := hits_dot S ∅ hi j
    simp only [charge,rate,notMem_empty,if_false,← mul_sum,sum_const,smul_eq_mul] at h
    omega
  exact @dot_card

lemma overlap_window :
  let rep (A : Finset ℕ) (s : ℕ) := (A ×ˢ A).filter (fun p => p.1 ≤ p.2 ∧ p.1 + p.2 = s)
  let uniqueOff (A : Finset ℕ) (s : ℕ) : Prop :=
    ∀ n : ℕ, 1 < (rep A n).card → n = s
  let reflected (A : Finset ℕ) (s : ℕ) := A.filter (fun a => ∃ b ∈ A, a+b=s)
  let pairs (A : Finset ℕ) (i j : ℕ) :=
    (A ×ˢ A).filter (fun p => p.1+i=p.2+j)
  let covered (A X Y : Finset ℕ) (v : ℕ) : Prop :=
    ∀ a ∈ A, (∃ x ∈ X, a+x=v) ∨ (∃ y ∈ Y, a=v+y) ∨ a=v
  let seen (B : Finset ℕ) (i j : ℕ) : ℕ :=
    if i≠j ∧ (pairs B i j).Nonempty then 1 else 0
  let overlap (B : Finset ℕ) (m : ℕ) := ∑ i ∈ range m, ∑ j ∈ range m, seen B i j
  let outside (S : Finset ℕ) (v m : ℕ) : Prop := ∀ a ∈ S, a+m<v ∨ v<a
  ∀ {A : Finset ℕ} {N : ℕ} {m : ℕ} {v : ℕ} {S : Finset ℕ} {B : Finset ℕ} (_hA : A ⊆ Icc 1 N) (_hu : uniqueOff A (2*v)) (_hs : S ⊆ A)
      (_hc : covered (reflected A (2*v)) B B v) (_ht : outside S v m)
      (_hl : 3*overlap B m ≤ m^2) (_hm : 0 < m), 3*m*S.card^2 ≤ 4*(N+m)*(m+S.card) := by
  intro rep uniqueOff reflected pairs covered seen overlap outside
  let plus (A T : Finset ℕ) := (A ×ˢ T).image (fun p => p.1 + p.2)
  let hits (A : Finset ℕ) (i t : ℕ) := ∑ a ∈ A, if a+i=t then (1:ℕ) else 0
  let freq (A T : Finset ℕ) (t : ℕ) := ∑ i ∈ T, hits A i t
  let spanCount (X : Finset ℕ) (m : ℕ) := (plus X (range m)).card
  have freq_sum : ∀ (A T : Finset ℕ), ∑ t ∈ plus A T, freq A T t = T.card*A.card := @freq_sum
  have span_le : ∀ {A : Finset ℕ} {N : ℕ} (_hA : A ⊆ Icc 1 N) (m : ℕ), spanCount A m ≤ N+m := @span_le
  have dot_card : ∀ {i : ℕ} {T : Finset ℕ} (S : Finset ℕ) (_hi : i ∈ T) (j : ℕ), ∑ t ∈ plus S T, hits S i t * hits S j t = (pairs S i j).card := @dot_card
  have in_pairs : ∀ {A : Finset ℕ} {i : ℕ} {j : ℕ} {p : ℕ × ℕ}, p ∈ pairs A i j ↔
      p.1 ∈ A ∧ p.2 ∈ A ∧ p.1+i=p.2+j := @in_pairs
  have pair_cap : ∀ {A : Finset ℕ} {s : ℕ} {i : ℕ} {j : ℕ} (_hu : uniqueOff A s) (_hne : i ≠ j), (pairs A i j).card ≤ 2 := @pair_cap
  have inherited : ∀ {A : Finset ℕ} {s : ℕ} {T : Finset ℕ} (_hu : uniqueOff A s) (_h : T ⊆ A), uniqueOff T s := @inherited
  have pair_alt : ∀ {A : Finset ℕ} {s : ℕ} {i : ℕ} {j : ℕ} (_hu : uniqueOff A s) (_hne : i ≠ j)
      {p q : ℕ × ℕ} (_hp : p ∈ pairs A i j) (_hq : q ∈ pairs A i j) (_h : p ≠ q), p.1+q.2=s ∧ p.2+q.1=s := @pair_alt
  -- After cutting a central strip, repeated short differences must occur in B.
  have repeated_visible {A : Finset ℕ} {i : ℕ} {j : ℕ} {m : ℕ} {v : ℕ} {S : Finset ℕ} {B : Finset ℕ} (hu : uniqueOff A (2*v)) (hs : S ⊆ A)
      (hc : covered (reflected A (2*v)) B B v) (ht : outside S v m)
      (hi : i ∈ range m) (hj : j ∈ range m) (hne : i≠j)
      (hp : 1 < (pairs S i j).card) : (pairs B i j).Nonempty := by
    obtain ⟨p,hp,q,hq,hpn⟩ := one_lt_card.mp hp
    obtain ⟨ha,hb,e⟩ := in_pairs.mp hp
    obtain ⟨ha',hb',e'⟩ := in_pairs.mp hq
    obtain ⟨h₁,h₂⟩ := pair_alt (inherited hu hs) hne hp hq hpn
    have hpa : p.1 ∈ reflected A (2*v) := mem_filter.mpr ⟨hs ha,q.2,hs hb',h₁⟩
    have hpb : p.2 ∈ reflected A (2*v) := mem_filter.mpr ⟨hs hb,q.1,hs ha',h₂⟩
    have hi' := mem_range.mp hi
    have hj' := mem_range.mp hj
    have ha₁ := ht _ ha
    have hb₁ := ht _ hb
    rcases hc _ hpa with ⟨x,hx,hx'⟩ | ⟨x,hx,hx'⟩ | h
    · rcases hc _ hpb with ⟨y,hy,hy'⟩ | ⟨y,hy,hy'⟩ | h
      · exact ⟨(y,x),in_pairs.mpr ⟨hy,hx,by dsimp; omega⟩⟩
      · omega
      · omega
    · rcases hc _ hpb with ⟨y,hy,hy'⟩ | ⟨y,hy,hy'⟩ | h
      · omega
      · exact ⟨(x,y),in_pairs.mpr ⟨hx,hy,by dsimp; omega⟩⟩
      · omega
    · omega
  have seen_row {A : Finset ℕ} {i : ℕ} {m : ℕ} {v : ℕ} {S : Finset ℕ} {B : Finset ℕ} (hu : uniqueOff A (2*v)) (hs : S ⊆ A)
      (hc : covered (reflected A (2*v)) B B v) (ht : outside S v m) (hi : i ∈ range m) :
      ∑ j ∈ range m, (pairs S i j).card ≤
        m+S.card + ∑ j ∈ range m, seen B i j := by
    have he : ∀ j ∈ range m, (pairs S i j).card ≤
        (1 + if i=j then S.card else 0) + seen B i j := by
      intro j hj
      by_cases h : i=j
      · subst j
        have hh : pairs S i i ⊆ S.image (fun a => (a,a)) := by
          rintro ⟨a,b⟩ hp
          obtain ⟨ha,_,e⟩ := in_pairs.mp hp
          exact mem_image.mpr ⟨a,ha,Prod.ext rfl (Nat.add_right_cancel e)⟩
        have hcard := (card_le_card hh).trans card_image_le
        rw [if_pos rfl]
        omega
      by_cases hcard : 1 < (pairs S i j).card
      · have hh := repeated_visible hu hs hc ht hi hj h hcard
        unfold seen
        rw [if_neg h,if_pos (And.intro h hh)]
        exact pair_cap (inherited hu hs) h
      omega
    refine (sum_le_sum he).trans ?_
    rw [sum_add_distrib,sum_add_distrib,sum_const,card_range,smul_eq_mul,mul_one,
      sum_ite_eq,if_pos hi]
  have seen_energy {A : Finset ℕ} {m : ℕ} {v : ℕ} {S : Finset ℕ} {B : Finset ℕ} (hu : uniqueOff A (2*v)) (hs : S ⊆ A)
      (hc : covered (reflected A (2*v)) B B v) (ht : outside S v m) :
      ∑ t ∈ plus S (range m), freq S (range m) t ^ 2 ≤
        m*(m+S.card)+overlap B m := by
    simp only [freq,sq,sum_mul_sum]
    rw [sum_comm]
    refine (sum_le_sum (g:=fun i => m+S.card+∑ j ∈ range m, seen B i j) ?_).trans ?_
    · intro i hi
      rw [sum_comm]
      refine le_trans ?_ (seen_row hu hs hc ht hi)
      exact le_of_eq (sum_congr rfl (fun j _ => dot_card S hi j))
    · rw [sum_add_distrib,sum_const,card_range,smul_eq_mul]
  have overlap_window {A : Finset ℕ} {N : ℕ} {m : ℕ} {v : ℕ} {S : Finset ℕ} {B : Finset ℕ} (hA : A ⊆ Icc 1 N) (hu : uniqueOff A (2*v)) (hs : S ⊆ A)
      (hc : covered (reflected A (2*v)) B B v) (ht : outside S v m)
      (hl : 3*overlap B m ≤ m^2) (hm : 0 < m) :
      3*m*S.card^2 ≤ 4*(N+m)*(m+S.card) := by
    have h := sum_mul_sq_le_sq_mul_sq (plus S (range m)) (fun _ => (1:ℕ)) (freq S (range m))
    simp only [one_mul,one_pow,sum_const,smul_eq_mul,mul_one,freq_sum,card_range] at h
    have hw := h.trans (Nat.mul_le_mul (span_le (Subset.trans hs hA) m)
      (seen_energy hu hs hc ht))
    apply Nat.le_of_mul_le_mul_left _ hm
    nlinarith only [hw, Nat.mul_le_mul_left (N+m) hl, Nat.zero_le ((N+m)*m*S.card)]
  exact @overlap_window

set_option maxHeartbeats 1000000 in
lemma crowding_needed :
  let rep (A : Finset ℕ) (s : ℕ) := (A ×ˢ A).filter (fun p => p.1 ≤ p.2 ∧ p.1 + p.2 = s)
  let uniqueOff (A : Finset ℕ) (s : ℕ) : Prop :=
    ∀ n : ℕ, 1 < (rep A n).card → n = s
  let pairs (A : Finset ℕ) (i j : ℕ) :=
    (A ×ˢ A).filter (fun p => p.1+i=p.2+j)
  let sizeBound (k M N : ℕ) : Prop := 3*k*M^2 ≤ (4*k+1)*N
  let lower (A : Finset ℕ) (v : ℕ) := (A.filter (fun a => a<v)).image (fun a => v-a)
  let upper (A : Finset ℕ) (v : ℕ) := (A.filter (fun a => v<a)).image (fun a => a-v)
  let seen (B : Finset ℕ) (i j : ℕ) : ℕ :=
    if i≠j ∧ (pairs B i j).Nonempty then 1 else 0
  let overlap (B : Finset ℕ) (m : ℕ) := ∑ i ∈ range m, ∑ j ∈ range m, seen B i j
  let crowded (B : Finset ℕ) (k u : ℕ) : Prop :=
    ∀ m : ℕ, 12*k*(u+1) ≤ m → 25000*k^2*m ≤ u^2 → m^2 < 3*overlap B m
  ∀ {A : Finset ℕ} {N : ℕ} {k : ℕ} {v : ℕ} (_hA : A ⊆ Icc 1 N) (_hu : uniqueOff A (2*v))
      (_hk : 0<k) (_hf : ¬sizeBound k A.card N), crowded (lower A v ∩ upper A v) k ((lower A v).card+(upper A v).card) := by
  intro rep uniqueOff pairs sizeBound lower upper seen overlap crowded
  let reflected (A : Finset ℕ) (s : ℕ) := A.filter (fun a => ∃ b ∈ A, a+b=s)
  let covered (A X Y : Finset ℕ) (v : ℕ) : Prop :=
    ∀ a ∈ A, (∃ x ∈ X, a+x=v) ∨ (∃ y ∈ Y, a=v+y) ∨ a=v
  let edge (X Y : Finset ℕ) (x y : ℕ) : Prop := (x ∈ X ∧ y ∈ X) ∨ (x ∈ Y ∧ y ∈ Y)
  let packing (X Y : Finset ℕ) : Prop :=
    (∀ x y z w : ℕ, x < y → edge X Y x y → edge X Y z w → x+w=y+z → x=z) ∧
    (∀ x y : ℕ, edge X Y x y → ∀ z ∈ X, ∀ w ∈ Y, x+z+w ≠ y)
  let removeSides (A : Finset ℕ) (v : ℕ) (X Y : Finset ℕ) :=
    A.filter (fun a => v-a ∉ X ∧ a-v ∉ Y)
  let outside (S : Finset ℕ) (v m : ℕ) : Prop := ∀ a ∈ S, a+m<v ∨ v<a
  have sides_card : ∀ (A : Finset ℕ) (v : ℕ), (lower A v).card + (upper A v).card ≤ A.card := @sides_card
  have self_covered : ∀ (A : Finset ℕ) (v : ℕ), covered A (lower A v) (upper A v) v := @self_covered
  have core_covered : ∀ (A : Finset ℕ) (v : ℕ), covered (reflected A (2*v)) (lower A v ∩ upper A v) (lower A v ∩ upper A v) v := @core_covered
  have covered_card : ∀ {A : Finset ℕ} {v : ℕ} {X : Finset ℕ} {Y : Finset ℕ} (_h : covered A X Y v), A.card ≤ X.card+Y.card+1 := @covered_card
  have crude : ∀ {A : Finset ℕ} {s : ℕ} {N : ℕ} (_hA : A ⊆ Icc 1 N) (_hu : uniqueOff A s), A.card^2 ≤ 9*N := @crude
  have restore : ∀ {N : ℕ} {k : ℕ} {M r t : ℕ} (_hk : 0<k) (_hr : sizeBound (2*k) r N)
      (_hM : M ≤ r+t) (_ht : 24*k*t ≤ M), sizeBound k M N := @restore
  have overlap_window : ∀ {A : Finset ℕ} {N : ℕ} {m : ℕ} {v : ℕ} {S : Finset ℕ} {B : Finset ℕ} (_hA : A ⊆ Icc 1 N) (_hu : uniqueOff A (2*v)) (_hs : S ⊆ A)
      (_hc : covered (reflected A (2*v)) B B v) (_ht : outside S v m)
      (_hl : 3*overlap B m ≤ m^2) (_hm : 0 < m), 3*m*S.card^2 ≤ 4*(N+m)*(m+S.card) := @overlap_window
  have lower_iff : ∀ {A : Finset ℕ} {v : ℕ} {x : ℕ}, x ∈ lower A v ↔ 0<x ∧ ∃ a ∈ A, a+x=v := @lower_iff
  have removal_loss : ∀ {A : Finset ℕ} {v : ℕ} {P Q : Finset ℕ} (_hp : 0 ∉ P) (_hq : 0 ∉ Q), A.card ≤ (removeSides A v P Q).card+(P.card+Q.card) := @removal_loss
  have side_packing : ∀ {A : Finset ℕ} {v : ℕ} (_hu : uniqueOff A (2*v)), packing (lower A v) (upper A v) := @side_packing
  have single_off : ∀ {X : Finset ℕ} (_hs : ∀ x ∈ X, ∀ y ∈ X, ∀ z ∈ X, ∀ w ∈ X, x<y → x+w=y+z → x=z), uniqueOff X 0 := @single_off
  have overlap_arith {N : ℕ} {m : ℕ} {k : ℕ} {x : ℕ} (hk : 0<k) (hm : 0 < m) (he : 6*k*x ≤ m)
      (ht : 24*k*m ≤ N) (hw : 3*m*x^2 ≤ 4*(N+m)*(m+x)) :
      sizeBound k x N := by
    have h : 4*(6*k+1)*m ≤ 2*N := by
      nlinarith only [ht, Nat.mul_le_mul_right m hk, Nat.zero_le m]
    unfold sizeBound
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 6*m by positivity)
    nlinarith only [Nat.mul_le_mul_left (6*k) hw,Nat.mul_le_mul_left (4*(N+m)) he,
      Nat.mul_le_mul_left m h]
  have left_strip {A : Finset ℕ} {v : ℕ} (h : uniqueOff A (2*v)) (m : ℕ) :
      (lower A v ∩ Icc 1 m).card^2 ≤ 9*m := by
    refine crude inter_subset_right (single_off ?_)
    intro x hx y hy z hz w hw hxy he
    exact (side_packing h).1 _ _ _ _ hxy (Or.inl ⟨(mem_inter.mp hx).1,(mem_inter.mp hy).1⟩)
      (Or.inl ⟨(mem_inter.mp hz).1,(mem_inter.mp hw).1⟩) he
  -- Only the lower side of the strip and the midpoint need to be removed.
  have strip_cut {A : Finset ℕ} {v : ℕ} (hu : uniqueOff A (2*v)) (m : ℕ) :
      ∃ S ⊆ A, outside S v m ∧ ∃ r : ℕ, A.card ≤ S.card+r+1 ∧ r^2 ≤ 9*m := by
    let P := lower A v ∩ Icc 1 m
    let Z := removeSides A v P ∅
    have h₀ : 0 ∉ P := by simp [P]
    have hZ : Z ⊆ A := filter_subset _ _
    have h₁ : A.card ≤ Z.card+P.card := by
      simpa [Z] using (removal_loss (A:=A) (v:=v) h₀ (notMem_empty 0))
    have h₂ : Z.card ≤ (Z.erase v).card+1 := by
      rw [card_erase_eq_ite]
      split <;> omega
    refine ⟨Z.erase v,Subset.trans (erase_subset _ _) hZ,?_,P.card,by omega,left_strip hu m⟩
    intro a ha
    obtain ⟨hne,h⟩ := mem_erase.mp ha
    obtain ⟨ha,hp,_⟩ := mem_filter.mp h
    by_contra! he
    apply hp
    exact mem_inter.mpr ⟨lower_iff.mpr ⟨by omega,a,ha,by omega⟩,mem_Icc.mpr ⟨by omega,by omega⟩⟩
  have strip_budget {m : ℕ} {k : ℕ} {x : ℕ} {r : ℕ} (hm : 0 < m) (hr : r^2 ≤ 9*m)
      (hs : 25000*k^2*m ≤ x^2) : 24*k*(r+1) ≤ x := by
    have h : (r+1)^2 ≤ 20*m := by
      nlinarith only [hr,hm,sq_nonneg ((r:ℤ)-1)]
    have h' : (24*k*(r+1))^2 ≤ x^2 := by
      nlinarith only [Nat.mul_le_mul_left (576*k^2) h,hs,Nat.zero_le (k^2*m)]
    by_contra! he
    have h₁ := Nat.pow_le_pow_left (show x+1 ≤ 24*k*(r+1) by omega) 2
    nlinarith only [h₁,h',Nat.zero_le x]
  have crowding_needed {A : Finset ℕ} {N : ℕ} {k : ℕ} {v : ℕ} (hA : A ⊆ Icc 1 N) (hu : uniqueOff A (2*v))
      (hk : 0<k) (hf : ¬sizeBound k A.card N) :
      crowded (lower A v ∩ upper A v) k ((lower A v).card+(upper A v).card) := by
    intro m hlow hhigh
    by_contra! he
    have hm : 0 < m := lt_of_lt_of_le (Nat.mul_pos (Nat.mul_pos (by decide : 0<12) hk) (Nat.succ_pos _)) hlow
    obtain ⟨S,hs,ht,r,hr,hr'⟩ := strip_cut hu m
    have ht₁ := (strip_budget hm hr' hhigh).trans (sides_card A v)
    have ht₂ : 6*(2*k)*S.card ≤ m := by
      rw [show 6*(2*k)=12*k by ring]
      exact (Nat.mul_le_mul_left _ ((card_le_card hs).trans
        (covered_card (self_covered A v)))).trans hlow
    have ht₃ : 24*(2*k)*m ≤ N := by
      have hh := (hhigh.trans (Nat.pow_le_pow_left (sides_card A v) 2)).trans (crude hA hu)
      have h : k ≤ k^2 := by nlinarith only [Nat.mul_le_mul_left k hk]
      nlinarith only [Nat.mul_le_mul_right m h,hh,Nat.zero_le (k*m)]
    have hw := overlap_window hA hu hs (core_covered A v) ht he hm
    exact hf (restore hk (overlap_arith (by positivity) hm ht₂ ht₃ hw) (by omega) ht₁)
  exact @crowding_needed

lemma single_span :
  let pairs (A : Finset ℕ) (i j : ℕ) :=
    (A ×ˢ A).filter (fun p => p.1+i=p.2+j)
  let plus (A T : Finset ℕ) := (A ×ˢ T).image (fun p => p.1 + p.2)
  let spanCount (X : Finset ℕ) (m : ℕ) := (plus X (range m)).card
  let isolated (B : Finset ℕ) : Prop :=
    (∀ x ∈ B, ∀ y ∈ B, ∀ z ∈ B, ∀ w ∈ B, x<y → x+w=y+z → x=z) ∧
    (∀ x ∈ B, ∀ y ∈ B, ∀ z ∈ B, x+y+z ∉ B)
  let seen (B : Finset ℕ) (i j : ℕ) : ℕ :=
    if i≠j ∧ (pairs B i j).Nonempty then 1 else 0
  let overlap (B : Finset ℕ) (m : ℕ) := ∑ i ∈ range m, ∑ j ∈ range m, seen B i j
  ∀ {L : ℕ} {J : ℕ} {X : Finset ℕ} (_hx : X ⊆ Icc 1 J) (_hi : isolated X) (m : ℕ)
      (_hwid : spanCount X m ≤ L+m), (m*X.card)^2 ≤ (L+m)*(m*X.card+overlap X m) := by
  intro pairs plus spanCount isolated seen overlap
  let rep (A : Finset ℕ) (s : ℕ) := (A ×ˢ A).filter (fun p => p.1 ≤ p.2 ∧ p.1 + p.2 = s)
  let uniqueOff (A : Finset ℕ) (s : ℕ) : Prop :=
    ∀ n : ℕ, 1 < (rep A n).card → n = s
  let hits (A : Finset ℕ) (i t : ℕ) := ∑ a ∈ A, if a+i=t then (1:ℕ) else 0
  let freq (A T : Finset ℕ) (t : ℕ) := ∑ i ∈ T, hits A i t
  have freq_sum : ∀ (A T : Finset ℕ), ∑ t ∈ plus A T, freq A T t = T.card*A.card := @freq_sum
  have dot_card : ∀ {i : ℕ} {T : Finset ℕ} (S : Finset ℕ) (_hi : i ∈ T) (j : ℕ), ∑ t ∈ plus S T, hits S i t * hits S j t = (pairs S i j).card := @dot_card
  have in_pairs : ∀ {A : Finset ℕ} {i : ℕ} {j : ℕ} {p : ℕ × ℕ}, p ∈ pairs A i j ↔
      p.1 ∈ A ∧ p.2 ∈ A ∧ p.1+i=p.2+j := @in_pairs
  have pair_alt : ∀ {A : Finset ℕ} {s : ℕ} {i : ℕ} {j : ℕ} (_hu : uniqueOff A s) (_hne : i ≠ j)
      {p q : ℕ × ℕ} (_hp : p ∈ pairs A i j) (_hq : q ∈ pairs A i j) (_h : p ≠ q), p.1+q.2=s ∧ p.2+q.1=s := @pair_alt
  have single_off : ∀ {X : Finset ℕ} (_hs : ∀ x ∈ X, ∀ y ∈ X, ∀ z ∈ X, ∀ w ∈ X, x<y → x+w=y+z → x=z), uniqueOff X 0 := @single_off
  -- For a single Sidon set use the stronger two-thirds overlap threshold.
  have single_row {i : ℕ} {m : ℕ} {L : ℕ} {X : Finset ℕ} (hx : X ⊆ Icc 1 L) (hi : isolated X) (h : i ∈ range m) :
      ∑ j ∈ range m, (pairs X i j).card ≤ X.card + ∑ j ∈ range m, seen X i j := by
    have he : ∀ j ∈ range m, (pairs X i j).card ≤ (if i=j then X.card else 0) + seen X i j := by
      intro j _
      by_cases hne : i=j
      · subst j
        have hh : pairs X i i ⊆ X.image (fun a => (a,a)) := by
          rintro ⟨a,b⟩ hp
          obtain ⟨ha,_,e⟩ := in_pairs.mp hp
          exact mem_image.mpr ⟨a,ha,Prod.ext rfl (Nat.add_right_cancel e)⟩
        have hcard := (card_le_card hh).trans card_image_le
        rw [if_pos rfl]
        omega
      by_cases hp : (pairs X i j).Nonempty
      · unfold seen
        rw [if_neg hne,if_pos ⟨hne,hp⟩,zero_add]
        by_contra! hh
        obtain ⟨p,hp,q,hq,hpq⟩ := one_lt_card.mp hh
        have hz := (pair_alt (single_off hi.1) hne hp hq hpq).1
        have h₀ := (mem_Icc.mp (hx (in_pairs.mp hp).1)).1
        omega
      · rw [not_nonempty_iff_eq_empty.mp hp,card_empty]
        exact Nat.zero_le _
    refine (sum_le_sum he).trans ?_
    rw [sum_add_distrib,sum_ite_eq,if_pos h]
  have single_span {L : ℕ} {J : ℕ} {X : Finset ℕ} (hx : X ⊆ Icc 1 J) (hi : isolated X) (m : ℕ)
      (hwid : spanCount X m ≤ L+m) :
      (m*X.card)^2 ≤ (L+m)*(m*X.card+overlap X m) := by
    have hw : ∑ t ∈ plus X (range m), freq X (range m) t ^ 2 ≤ m*X.card+overlap X m := by
      simp only [freq,sq,sum_mul_sum]
      rw [sum_comm]
      refine (sum_le_sum (g:=fun i => X.card+∑ j ∈ range m, seen X i j) ?_).trans ?_
      · intro i h
        rw [sum_comm]
        refine le_trans ?_ (single_row hx hi h)
        exact le_of_eq (sum_congr rfl (fun j _ => dot_card X h j))
      · rw [sum_add_distrib,sum_const,card_range,smul_eq_mul]
    have h := sum_mul_sq_le_sq_mul_sq (plus X (range m)) (fun _ => (1:ℕ)) (freq X (range m))
    simp only [one_mul,one_pow,sum_const,smul_eq_mul,mul_one,freq_sum,card_range] at h
    exact h.trans (Nat.mul_le_mul hwid hw)
  exact @single_span

set_option maxHeartbeats 1000000 in
lemma single_lengths :
  let pairs (A : Finset ℕ) (i j : ℕ) :=
    (A ×ˢ A).filter (fun p => p.1+i=p.2+j)
  let isolated (B : Finset ℕ) : Prop :=
    (∀ x ∈ B, ∀ y ∈ B, ∀ z ∈ B, ∀ w ∈ B, x<y → x+w=y+z → x=z) ∧
    (∀ x ∈ B, ∀ y ∈ B, ∀ z ∈ B, x+y+z ∉ B)
  let seen (B : Finset ℕ) (i j : ℕ) : ℕ :=
    if i≠j ∧ (pairs B i j).Nonempty then 1 else 0
  let overlap (B : Finset ℕ) (m : ℕ) := ∑ i ∈ range m, ∑ j ∈ range m, seen B i j
  let denseLengths (X : Finset ℕ) (k : ℕ) : Prop :=
    ∀ m : ℕ, 12*k*(X.card+1) ≤ m → 25000*k^2*m ≤ X.card^2 →
      2*m^2 < 3*overlap X m
  ∀ {k : ℕ} {L : ℕ} {X : Finset ℕ} (_hx : X ⊆ Icc 1 L) (_hi : isolated X) (_hk : 0<k)
      (_hf : ¬6*k*X.card^2 ≤ (4*k+1)*L), denseLengths X k := by
  intro pairs isolated seen overlap denseLengths
  let rep (A : Finset ℕ) (s : ℕ) := (A ×ˢ A).filter (fun p => p.1 ≤ p.2 ∧ p.1 + p.2 = s)
  let uniqueOff (A : Finset ℕ) (s : ℕ) : Prop :=
    ∀ n : ℕ, 1 < (rep A n).card → n = s
  let plus (A T : Finset ℕ) := (A ×ˢ T).image (fun p => p.1 + p.2)
  let spanCount (X : Finset ℕ) (m : ℕ) := (plus X (range m)).card
  have crude : ∀ {A : Finset ℕ} {s : ℕ} {N : ℕ} (_hA : A ⊆ Icc 1 N) (_hu : uniqueOff A s), A.card^2 ≤ 9*N := @crude
  have single_off : ∀ {X : Finset ℕ} (_hs : ∀ x ∈ X, ∀ y ∈ X, ∀ z ∈ X, ∀ w ∈ X, x<y → x+w=y+z → x=z), uniqueOff X 0 := @single_off
  have span_le : ∀ {A : Finset ℕ} {N : ℕ} (_hA : A ⊆ Icc 1 N) (m : ℕ), spanCount A m ≤ N+m := @span_le
  have single_span : ∀ {L : ℕ} {J : ℕ} {X : Finset ℕ} (_hx : X ⊆ Icc 1 J) (_hi : isolated X) (m : ℕ)
      (_hwid : spanCount X m ≤ L+m), (m*X.card)^2 ≤ (L+m)*(m*X.card+overlap X m) := @single_span
  have single_energy {L : ℕ} {X : Finset ℕ} (hx : X ⊆ Icc 1 L) (hi : isolated X) (m : ℕ) :
      (m*X.card)^2 ≤ (L+m)*(m*X.card+overlap X m) :=
    single_span hx hi m (span_le hx m)
  have single_energy_arith {b : ℕ} {m : ℕ} {k : ℕ} {L : ℕ} (hk : 0<k) (hm : 0 < m)
      (hb : 12*k*(b+1) ≤ m) (hn : 24*k*m ≤ L)
      (he : 3*(m*b)^2 ≤ (L+m)*(3*m*b+2*m^2)) :
      6*k*b^2 ≤ (4*k+1)*L := by
    have h₁ : 12*k*b ≤ m := by nlinarith only [hb,hk]
    have h₂ : (24*k+3)*m ≤ 3*L := by
      nlinarith only [hn,Nat.mul_le_mul_right m hk,Nat.zero_le m]
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 6*m^2 by positivity)
    nlinarith only [Nat.mul_le_mul_left (12*k) he,Nat.mul_le_mul_left (3*(L+m)*m) h₁,
      Nat.mul_le_mul_left (m^2) h₂]
  have single_lengths {k : ℕ} {L : ℕ} {X : Finset ℕ} (hx : X ⊆ Icc 1 L) (hi : isolated X) (hk : 0<k)
      (hf : ¬6*k*X.card^2 ≤ (4*k+1)*L) : denseLengths X k := by
    intro m hlow hhigh
    have hm : 0 < m := lt_of_lt_of_le (Nat.mul_pos (Nat.mul_pos (by decide : 0<12) hk) (Nat.succ_pos _)) hlow
    have h₁ := hhigh.trans (crude hx (single_off hi.1))
    have h₂ : k ≤ k^2 := by nlinarith only [Nat.mul_le_mul_left k hk]
    have hn : 24*k*m ≤ L := by
      nlinarith only [h₁,Nat.mul_le_mul_right m h₂,Nat.zero_le (k*m)]
    by_contra! ho
    apply hf
    refine single_energy_arith hk hm hlow hn ?_
    nlinarith only [single_energy hx hi m, Nat.mul_le_mul_left (L+m) ho]
  exact @single_lengths

lemma uncovered_energy :
  let rep (A : Finset ℕ) (s : ℕ) := (A ×ˢ A).filter (fun p => p.1 ≤ p.2 ∧ p.1 + p.2 = s)
  let uniqueOff (A : Finset ℕ) (s : ℕ) : Prop :=
    ∀ n : ℕ, 1 < (rep A n).card → n = s
  let reflected (A : Finset ℕ) (s : ℕ) := A.filter (fun a => ∃ b ∈ A, a+b=s)
  let pairs (A : Finset ℕ) (i j : ℕ) :=
    (A ×ˢ A).filter (fun p => p.1+i=p.2+j)
  let lower (A : Finset ℕ) (v : ℕ) := (A.filter (fun a => a<v)).image (fun a => v-a)
  let upper (A : Finset ℕ) (v : ℕ) := (A.filter (fun a => v<a)).image (fun a => a-v)
  let seen (B : Finset ℕ) (i j : ℕ) : ℕ :=
    if i≠j ∧ (pairs B i j).Nonempty then 1 else 0
  let overlap (B : Finset ℕ) (m : ℕ) := ∑ i ∈ range m, ∑ j ∈ range m, seen B i j
  let unmatched (A : Finset ℕ) (s : ℕ) := A \ reflected A s
  ∀ {A : Finset ℕ} {N : ℕ} {v : ℕ} (_hA : A ⊆ Icc 1 N) (_hu : uniqueOff A (2*v)) (m : ℕ), (m*(unmatched A (2*v)).card)^2 + (N+m)*overlap (lower A v ∩ upper A v) m ≤
        (N+m)*(m*(m+(unmatched A (2*v)).card)) := by
  intro rep uniqueOff reflected pairs lower upper seen overlap unmatched
  let plus (A T : Finset ℕ) := (A ×ˢ T).image (fun p => p.1 + p.2)
  let hits (A : Finset ℕ) (i t : ℕ) := ∑ a ∈ A, if a+i=t then (1:ℕ) else 0
  let freq (A T : Finset ℕ) (t : ℕ) := ∑ i ∈ T, hits A i t
  let spanCount (X : Finset ℕ) (m : ℕ) := (plus X (range m)).card
  let shifts (q m : ℕ) := (range m).image (fun i => q*i)
  have in_pairs : ∀ {A : Finset ℕ} {i : ℕ} {j : ℕ} {p : ℕ × ℕ}, p ∈ pairs A i j ↔
      p.1 ∈ A ∧ p.2 ∈ A ∧ p.1+i=p.2+j := @in_pairs
  have freq_sum : ∀ (A T : Finset ℕ), ∑ t ∈ plus A T, freq A T t = T.card*A.card := @freq_sum
  have span_le : ∀ {A : Finset ℕ} {N : ℕ} (_hA : A ⊆ Icc 1 N) (m : ℕ), spanCount A m ≤ N+m := @span_le
  have dot_card : ∀ {i : ℕ} {T : Finset ℕ} (S : Finset ℕ) (_hi : i ∈ T) (j : ℕ), ∑ t ∈ plus S T, hits S i t * hits S j t = (pairs S i j).card := @dot_card
  have lower_iff : ∀ {A : Finset ℕ} {v : ℕ} {x : ℕ}, x ∈ lower A v ↔ 0<x ∧ ∃ a ∈ A, a+x=v := @lower_iff
  have upper_iff : ∀ {A : Finset ℕ} {v : ℕ} {x : ℕ}, x ∈ upper A v ↔ 0<x ∧ v+x ∈ A := @upper_iff
  have pair_alt : ∀ {A : Finset ℕ} {s : ℕ} {i : ℕ} {j : ℕ} (_hu : uniqueOff A s) (_hne : i ≠ j)
      {p q : ℕ × ℕ} (_hp : p ∈ pairs A i j) (_hq : q ∈ pairs A i j) (_h : p ≠ q), p.1+q.2=s ∧ p.2+q.1=s := @pair_alt
  -- Unmatched points and common distances compete for the same shifts.
  have no_reuse {A : Finset ℕ} {i : ℕ} {j : ℕ} {v : ℕ} (hu : uniqueOff A (2*v)) (hne : i≠j)
      {p q : ℕ × ℕ} (hp : p ∈ pairs (unmatched A (2*v)) i j) (hq : q ∈ pairs A i j) :
      p=q := by
    obtain ⟨ha,hb,e⟩ := in_pairs.mp hp
    obtain ⟨ha,hn⟩ := mem_sdiff.mp ha
    have h : p ∈ pairs A i j := in_pairs.mpr ⟨ha,(mem_sdiff.mp hb).1,e⟩
    by_contra he
    exact hn (mem_filter.mpr ⟨ha,q.2,(in_pairs.mp hq).2.1,(pair_alt hu hne h hq he).1⟩)
  have shared_upper {A : Finset ℕ} {v : ℕ} {x : ℕ} (hx : x ∈ lower A v ∩ upper A v) :
      v+x ∈ reflected A (2*v) := by
    obtain ⟨h₁,h₂⟩ := mem_inter.mp hx
    obtain ⟨_,a,ha,he⟩ := lower_iff.mp h₁
    exact mem_filter.mpr ⟨(upper_iff.mp h₂).2,a,ha,by omega⟩
  have no_double_cost {A : Finset ℕ} {i : ℕ} {j : ℕ} {v : ℕ} (hu : uniqueOff A (2*v)) (hne : i≠j) :
      (pairs (unmatched A (2*v)) i j).card + seen (lower A v ∩ upper A v) i j ≤ 1 := by
    by_cases h : (pairs (unmatched A (2*v)) i j).Nonempty
    · obtain ⟨p,hp⟩ := h
      have hc : (pairs (unmatched A (2*v)) i j).card ≤ 1 := by
        by_contra! ht
        obtain ⟨a,ha,b,hb,hab⟩ := one_lt_card.mp ht
        obtain ⟨hx,hy,he⟩ := in_pairs.mp hb
        exact hab (no_reuse hu hne ha (in_pairs.mpr
          ⟨(mem_sdiff.mp hx).1,(mem_sdiff.mp hy).1,he⟩))
      have hd : ¬ (pairs (lower A v ∩ upper A v) i j).Nonempty := by
        rintro ⟨⟨x,y⟩,ht⟩
        obtain ⟨hx,hy,he⟩ := in_pairs.mp ht
        change x+i=y+j at he
        have hq : (v+x,v+y) ∈ pairs A i j := in_pairs.mpr
          ⟨(mem_filter.mp (shared_upper hx)).1,(mem_filter.mp (shared_upper hy)).1,by dsimp; omega⟩
        have heq := no_reuse hu hne hp hq
        rw [heq] at hp
        exact (mem_sdiff.mp (in_pairs.mp hp).1).2 (shared_upper hx)
      simpa [seen,hd] using hc
    · unfold seen
      rw [not_nonempty_iff_eq_empty.mp h,card_empty,zero_add]
      split <;> decide
  have uncovered_energy {A : Finset ℕ} {N : ℕ} {v : ℕ} (hA : A ⊆ Icc 1 N) (hu : uniqueOff A (2*v)) (m : ℕ) :
      (m*(unmatched A (2*v)).card)^2 + (N+m)*overlap (lower A v ∩ upper A v) m ≤
        (N+m)*(m*(m+(unmatched A (2*v)).card)) := by
    let S := unmatched A (2*v)
    let C := lower A v ∩ upper A v
    have hS : S ⊆ Icc 1 N := Subset.trans sdiff_subset hA
    have hrows : ∀ i ∈ range m, (∑ j ∈ range m, (pairs S i j).card) +
        (∑ j ∈ range m, seen C i j) ≤ m+S.card := by
      intro i hi
      rw [← sum_add_distrib]
      have hr : ∀ j ∈ range m, (pairs S i j).card + seen C i j ≤
          1 + if i=j then S.card else 0 := by
        intro j _
        by_cases h : i=j
        · subst j
          have hh : pairs S i i ⊆ S.image (fun a => (a,a)) := by
            rintro ⟨a,b⟩ hp
            obtain ⟨ha,_,e⟩ := in_pairs.mp hp
            exact mem_image.mpr ⟨a,ha,Prod.ext rfl (Nat.add_right_cancel e)⟩
          have hcard := (card_le_card hh).trans card_image_le
          simp [seen]
          omega
        rw [if_neg h,add_zero]
        exact no_double_cost hu h
      refine (sum_le_sum hr).trans ?_
      rw [sum_add_distrib,sum_const,card_range,smul_eq_mul,mul_one,sum_ite_eq,if_pos hi]
    have he : (∑ t ∈ plus S (range m), freq S (range m) t ^ 2) + overlap C m ≤
        m*(m+S.card) := by
      simp only [freq,sq,sum_mul_sum]
      unfold overlap
      rw [sum_comm,← sum_add_distrib]
      refine (sum_le_sum (g:=fun _ => m+S.card) ?_).trans ?_
      · intro i hi
        rw [sum_comm]
        exact le_trans (Nat.add_le_add_right
          (le_of_eq (sum_congr rfl (fun j _ => dot_card S hi j))) _) (hrows i hi)
      · rw [sum_const,card_range,smul_eq_mul]
    have h := sum_mul_sq_le_sq_mul_sq (plus S (range m)) (fun _ => (1:ℕ)) (freq S (range m))
    simp only [one_mul,one_pow,sum_const,smul_eq_mul,mul_one,freq_sum,card_range] at h
    have h' := h.trans (Nat.mul_le_mul_right _ (span_le hS m))
    apply le_trans (Nat.add_le_add_right h' _)
    rw [← mul_add]
    exact Nat.mul_le_mul_left _ he
  exact @uncovered_energy

lemma deficit_data :
  let cushion (k : ℕ) := 100000*k^2
  ∀ {N : ℕ} {b : ℕ} {k : ℕ} {u M D : ℕ} (_hk : 0<k)
      (_hu : (100*cushion k)^2 ≤ u) (_hM : u ≤ M) (_hM' : M ≤ u+1)
      (_hN : N ≤ M^2) (_hb : b ≤ M) (_hD : D ≤ M) (_hc : u ≤ 2*b+D+1)
      (_hd : 2*u < 9*b) (_he : u < 48*k*(u-2*b)), 0 < 4*cushion k*M ∧
      N+4*cushion k*M ≤ cushion k*D^2 ∧
      2*cushion k*(b+D) ≤ 4*cushion k*M ∧
      4*cushion k*(4*cushion k*M) ≤ b^2 := by
  intro cushion
  have deficit_data {N : ℕ} {b : ℕ} {k : ℕ} {u M D : ℕ} (hk : 0<k)
      (hu : (100*cushion k)^2 ≤ u) (hM : u ≤ M) (hM' : M ≤ u+1)
      (hN : N ≤ M^2) (hb : b ≤ M) (hD : D ≤ M) (hc : u ≤ 2*b+D+1)
      (hd : 2*u < 9*b) (he : u < 48*k*(u-2*b)) :
      0 < 4*cushion k*M ∧
      N+4*cushion k*M ≤ cushion k*D^2 ∧
      2*cushion k*(b+D) ≤ 4*cushion k*M ∧
      4*cushion k*(4*cushion k*M) ≤ b^2 := by
    let Q := cushion k
    have hq : 0<Q := by unfold Q cushion; positivity
    have h₀ : 96*k ≤ Q := by
      unfold Q cushion
      nlinarith only [Nat.mul_le_mul_left k hk,hk]
    have h₁ : Q ≤ u := by
      change (100*Q)^2 ≤ u at hu
      nlinarith only [hu,Nat.mul_le_mul_left Q hq,hq]
    have hp : 0<M := by omega
    have h₂ : u ≤ 96*k*D := by
      have hlt : u < 48*k*(D+1) :=
        lt_of_lt_of_le he (Nat.mul_le_mul_left _ (by omega))
      nlinarith only [hlt,h₀,h₁]
    have h₃ : M^2 ≤ 4*u^2 := by
      nlinarith only [Nat.pow_le_pow_left (show M ≤ 2*u by omega) 2]
    have h₄ : 4*Q*(4*Q*M) ≤ b^2 := by
      change (100*Q)^2 ≤ u at hu
      nlinarith only [Nat.mul_le_mul_right M hu,
        Nat.mul_le_mul_left u (show M ≤ 2*u by omega),
        Nat.pow_le_pow_left hd.le 2, Nat.zero_le (u^2)]
    have h₅ : 4*Q*M ≤ M^2 := by
      have h : 1 ≤ 4*Q := by omega
      have h' := Nat.mul_le_mul_right (4*Q*M) h
      have h'' := Nat.pow_le_pow_left hb 2
      nlinarith only [h',h₄,h'']
    refine ⟨Nat.mul_pos (Nat.mul_pos (by decide) hq) hp,?_,?_,h₄⟩
    · change N+4*Q*M ≤ Q*D^2
      have h : 8*u^2 ≤ Q*D^2 := by
        unfold Q cushion
        nlinarith only [Nat.pow_le_pow_left h₂ 2,Nat.zero_le (k^2*D^2)]
      omega
    · nlinarith only [Nat.mul_le_mul_left (2*cushion k) hb,Nat.mul_le_mul_left (2*cushion k) hD]
  exact @deficit_data

lemma slack_needed :
  let rep (A : Finset ℕ) (s : ℕ) := (A ×ˢ A).filter (fun p => p.1 ≤ p.2 ∧ p.1 + p.2 = s)
  let uniqueOff (A : Finset ℕ) (s : ℕ) : Prop :=
    ∀ n : ℕ, 1 < (rep A n).card → n = s
  let sizeBound (k M N : ℕ) : Prop := 3*k*M^2 ≤ (4*k+1)*N
  let lower (A : Finset ℕ) (v : ℕ) := (A.filter (fun a => a<v)).image (fun a => v-a)
  let upper (A : Finset ℕ) (v : ℕ) := (A.filter (fun a => v<a)).image (fun a => a-v)
  let cushion (k : ℕ) := 100000*k^2
  let unfilled (B : Finset ℕ) (k : ℕ) : Prop :=
    ∀ a d : ℕ, B ⊆ Icc a (a+d) →
      (4*cushion k+1)*B.card^2 ≤ 4*cushion k*d
  ∀ {A : Finset ℕ} {N : ℕ} {k : ℕ} {v : ℕ} (_hA : A ⊆ Icc 1 N) (_hu : uniqueOff A (2*v))
      (_hk : 0<k) (_hf : ¬sizeBound k A.card N)
      (_hl : (100*cushion k)^2 ≤ (lower A v).card+(upper A v).card)
      (_hd : 2*((lower A v).card+(upper A v).card) < 9*(lower A v ∩ upper A v).card)
      (_he : (lower A v).card+(upper A v).card <
        48*k*((lower A v).card+(upper A v).card-2*(lower A v ∩ upper A v).card)), unfilled (lower A v ∩ upper A v) k := by
  intro rep uniqueOff sizeBound lower upper cushion unfilled
  let reflected (A : Finset ℕ) (s : ℕ) := A.filter (fun a => ∃ b ∈ A, a+b=s)
  let pairs (A : Finset ℕ) (i j : ℕ) :=
    (A ×ˢ A).filter (fun p => p.1+i=p.2+j)
  let plus (A T : Finset ℕ) := (A ×ˢ T).image (fun p => p.1 + p.2)
  let covered (A X Y : Finset ℕ) (v : ℕ) : Prop :=
    ∀ a ∈ A, (∃ x ∈ X, a+x=v) ∨ (∃ y ∈ Y, a=v+y) ∨ a=v
  let spanCount (X : Finset ℕ) (m : ℕ) := (plus X (range m)).card
  let edge (X Y : Finset ℕ) (x y : ℕ) : Prop := (x ∈ X ∧ y ∈ X) ∨ (x ∈ Y ∧ y ∈ Y)
  let packing (X Y : Finset ℕ) : Prop :=
    (∀ x y z w : ℕ, x < y → edge X Y x y → edge X Y z w → x+w=y+z → x=z) ∧
    (∀ x y : ℕ, edge X Y x y → ∀ z ∈ X, ∀ w ∈ Y, x+z+w ≠ y)
  let isolated (B : Finset ℕ) : Prop :=
    (∀ x ∈ B, ∀ y ∈ B, ∀ z ∈ B, ∀ w ∈ B, x<y → x+w=y+z → x=z) ∧
    (∀ x ∈ B, ∀ y ∈ B, ∀ z ∈ B, x+y+z ∉ B)
  let seen (B : Finset ℕ) (i j : ℕ) : ℕ :=
    if i≠j ∧ (pairs B i j).Nonempty then 1 else 0
  let overlap (B : Finset ℕ) (m : ℕ) := ∑ i ∈ range m, ∑ j ∈ range m, seen B i j
  let unmatched (A : Finset ℕ) (s : ℕ) := A \ reflected A s
  have sharp_case : ∀ {N : ℕ} {m : ℕ} (_hle : 3*m^2 ≤ 4*N) (k : ℕ), sizeBound k m N := @sharp_case
  have lower_bound : ∀ {A : Finset ℕ} {v : ℕ}, lower A v ⊆ Icc 1 v := @lower_bound
  have sides_card : ∀ (A : Finset ℕ) (v : ℕ), (lower A v).card + (upper A v).card ≤ A.card := @sides_card
  have self_covered : ∀ (A : Finset ℕ) (v : ℕ), covered A (lower A v) (upper A v) v := @self_covered
  have core_covered : ∀ (A : Finset ℕ) (v : ℕ), covered (reflected A (2*v)) (lower A v ∩ upper A v) (lower A v ∩ upper A v) v := @core_covered
  have covered_card : ∀ {A : Finset ℕ} {v : ℕ} {X : Finset ℕ} {Y : Finset ℕ} (_h : covered A X Y v), A.card ≤ X.card+Y.card+1 := @covered_card
  have side_packing : ∀ {A : Finset ℕ} {v : ℕ} (_hu : uniqueOff A (2*v)), packing (lower A v) (upper A v) := @side_packing
  have span_diam : ∀ {a : ℕ} {d : ℕ} {X : Finset ℕ} (_h : X ⊆ Icc a (a+d)) (m : ℕ), spanCount X m ≤ d+m := @span_diam
  have isolated_inter : ∀ {X : Finset ℕ} {Y : Finset ℕ} (_h : packing X Y), isolated (X ∩ Y) := @isolated_inter
  have single_span : ∀ {L : ℕ} {J : ℕ} {X : Finset ℕ} (_hx : X ⊆ Icc 1 J) (_hi : isolated X) (m : ℕ)
      (_hwid : spanCount X m ≤ L+m), (m*X.card)^2 ≤ (L+m)*(m*X.card+overlap X m) := @single_span
  have uncovered_energy : ∀ {A : Finset ℕ} {N : ℕ} {v : ℕ} (_hA : A ⊆ Icc 1 N) (_hu : uniqueOff A (2*v)) (m : ℕ), (m*(unmatched A (2*v)).card)^2 + (N+m)*overlap (lower A v ∩ upper A v) m ≤
        (N+m)*(m*(m+(unmatched A (2*v)).card)) := @uncovered_energy
  have deficit_data : ∀ {N : ℕ} {b : ℕ} {k : ℕ} {u M D : ℕ} (_hk : 0<k)
      (_hu : (100*cushion k)^2 ≤ u) (_hM : u ≤ M) (_hM' : M ≤ u+1)
      (_hN : N ≤ M^2) (_hb : b ≤ M) (_hD : D ≤ M) (_hc : u ≤ 2*b+D+1)
      (_hd : 2*u < 9*b) (_he : u < 48*k*(u-2*b)), 0 < 4*cushion k*M ∧
      N+4*cushion k*M ≤ cushion k*D^2 ∧
      2*cushion k*(b+D) ≤ 4*cushion k*M ∧
      4*cushion k*(4*cushion k*M) ≤ b^2 := @deficit_data
  -- Quantify the deficit in the common Sidon set when many points are unmatched.
  have deficit_arith {N : ℕ} {b : ℕ} {m : ℕ} {L : ℕ} {Q D O : ℕ} (hq : 0<Q) (hm : 0 < m)
      (hD : N+m ≤ Q*D^2) (hb : 2*Q*(b+D) ≤ m) (hl : 4*Q*m ≤ b^2)
      (hs : (m*b)^2 ≤ (L+m)*(m*b+O))
      (ht : (m*D)^2+(N+m)*O ≤ (N+m)*(m*(m+D))) :
      (4*Q+1)*b^2 ≤ 4*Q*L := by
    have h₁ : Q*O + m^2 ≤ Q*m*(m+D) := by
      apply Nat.le_of_mul_le_mul_left _ (show 0 < N+m by positivity)
      nlinarith only [Nat.mul_le_mul_left Q ht,Nat.mul_le_mul_left (m^2) hD]
    have h₂ : 2*Q*(m*b+O)+m^2 ≤ 2*Q*m^2 := by
      nlinarith only [h₁,Nat.mul_le_mul_left m hb]
    have h₃ : 2*Q*b^2+(L+m) ≤ 2*Q*(L+m) := by
      apply Nat.le_of_mul_le_mul_left _ (show 0 < m^2 by positivity)
      nlinarith only [Nat.mul_le_mul_left (2*Q) hs,Nat.mul_le_mul_left (L+m) h₂]
    have h₄ : b^2 ≤ L+m := by
      apply Nat.le_of_mul_le_mul_left _ (show 0<2*Q by positivity)
      omega
    nlinarith only [h₃,h₄,hl]
  have slack_needed {A : Finset ℕ} {N : ℕ} {k : ℕ} {v : ℕ} (hA : A ⊆ Icc 1 N) (hu : uniqueOff A (2*v))
      (hk : 0<k) (hf : ¬sizeBound k A.card N)
      (hl : (100*cushion k)^2 ≤ (lower A v).card+(upper A v).card)
      (hd : 2*((lower A v).card+(upper A v).card) < 9*(lower A v ∩ upper A v).card)
      (he : (lower A v).card+(upper A v).card <
        48*k*((lower A v).card+(upper A v).card-2*(lower A v ∩ upper A v).card)) :
      unfilled (lower A v ∩ upper A v) k := by
    have hS := sides_card A v
    have hN : N ≤ A.card^2 := by
      by_contra! h
      exact hf (sharp_case (by omega) k)
    have hD : (unmatched A (2*v)).card ≤ A.card := card_le_card sdiff_subset
    have hb : (lower A v ∩ upper A v).card ≤ A.card :=
      le_trans (card_le_card inter_subset_left) (by omega)
    have hc : (lower A v).card+(upper A v).card ≤
        2*(lower A v ∩ upper A v).card+(unmatched A (2*v)).card+1 := by
      have hR := covered_card (core_covered A v)
      have h₁ : (reflected A (2*v)).card ≤ A.card := card_filter_le _ _
      have h₂ : (unmatched A (2*v)).card = A.card-(reflected A (2*v)).card :=
        card_sdiff_of_subset (filter_subset _ _)
      omega
    obtain ⟨hm,h₁,h₂,h₃⟩ := deficit_data hk hl hS (covered_card (self_covered _ _))
      hN hb hD hc hd he
    intro a d h
    have hi := isolated_inter (side_packing hu)
    have ht : lower A v ∩ upper A v ⊆ Icc 1 v := Subset.trans inter_subset_left lower_bound
    have hq : 0 < cushion k := by unfold cushion; positivity
    exact deficit_arith hq hm h₁ h₂ h₃ (single_span ht hi _ (span_diam h _))
      (uncovered_energy hA hu _)
  exact @slack_needed

-- Apply one of the two integer estimates and absorb the optional midpoint.
lemma bridge :
  let rep (A : Finset ℕ) (s : ℕ) := (A ×ˢ A).filter (fun p => p.1 ≤ p.2 ∧ p.1 + p.2 = s)
  let uniqueOff (A : Finset ℕ) (s : ℕ) : Prop :=
    ∀ n : ℕ, 1 < (rep A n).card → n = s
  let pairs (A : Finset ℕ) (i j : ℕ) :=
    (A ×ˢ A).filter (fun p => p.1+i=p.2+j)
  let plus (A T : Finset ℕ) := (A ×ˢ T).image (fun p => p.1 + p.2)
  let sizeBound (k M N : ℕ) : Prop := 3*k*M^2 ≤ (4*k+1)*N
  let spanCount (X : Finset ℕ) (m : ℕ) := (plus X (range m)).card
  let edge (X Y : Finset ℕ) (x y : ℕ) : Prop := (x ∈ X ∧ y ∈ X) ∨ (x ∈ Y ∧ y ∈ Y)
  let packing (X Y : Finset ℕ) : Prop :=
    (∀ x y z w : ℕ, x < y → edge X Y x y → edge X Y z w → x+w=y+z → x=z) ∧
    (∀ x y : ℕ, edge X Y x y → ∀ z ∈ X, ∀ w ∈ Y, x+z+w ≠ y)
  let breadth (X Y : Finset ℕ) (m N : ℕ) : Prop :=
    N + 6*m < 6*spanCount (X ∩ Y) m ∧
    4*N + 12*m < 3*(spanCount X m + spanCount Y m + 2*spanCount (X ∩ Y) m)
  let robust (X Y : Finset ℕ) (k N : ℕ) : Prop :=
    (∀ a d : ℕ, 6*d ≤ N →
      X.card+Y.card < 24*k*((X ∩ Y) \ Icc a (a+d)).card) ∧
    (∀ a b d e : ℕ, 3*(d+e) ≤ 2*N →
      X.card+Y.card < 24*k*((X \ Icc a (a+d)).card+(Y \ Icc b (b+e)).card))
  let isolated (B : Finset ℕ) : Prop :=
    (∀ x ∈ B, ∀ y ∈ B, ∀ z ∈ B, ∀ w ∈ B, x<y → x+w=y+z → x=z) ∧
    (∀ x ∈ B, ∀ y ∈ B, ∀ z ∈ B, x+y+z ∉ B)
  let dispersed (B : Finset ℕ) (k L : ℕ) : Prop :=
    ∀ a d : ℕ, 3*d ≤ 2*L → B.card < 12*k*(B \ Icc a (a+d)).card
  let residues (X : Finset ℕ) (q : ℕ) := (X.image (fun a => a%q)).card
  let sideRes (X Y : Finset ℕ) (v q : ℕ) :=
    ((X.image (fun x => (v-x)%q)) ∪ (Y.image (fun y => (v+y)%q))).card
  let fullMixed (X Y : Finset ℕ) (k v : ℕ) : Prop :=
    ∀ q : ℕ, 0<q → 1000*(2*k)^2*q+1 ≤ X.card+Y.card →
      4*q < 3*(sideRes X Y v q + sideRes (X ∩ Y) (X ∩ Y) v q)
  let fullSingle (X : Finset ℕ) (k : ℕ) : Prop :=
    ∀ q : ℕ, 0<q → 1000*k^2*q ≤ X.card → 2*q < 3*residues X q
  let seen (B : Finset ℕ) (i j : ℕ) : ℕ :=
    if i≠j ∧ (pairs B i j).Nonempty then 1 else 0
  let overlap (B : Finset ℕ) (m : ℕ) := ∑ i ∈ range m, ∑ j ∈ range m, seen B i j
  let crowded (B : Finset ℕ) (k u : ℕ) : Prop :=
    ∀ m : ℕ, 12*k*(u+1) ≤ m → 25000*k^2*m ≤ u^2 → m^2 < 3*overlap B m
  let denseLengths (X : Finset ℕ) (k : ℕ) : Prop :=
    ∀ m : ℕ, 12*k*(X.card+1) ≤ m → 25000*k^2*m ≤ X.card^2 →
      2*m^2 < 3*overlap X m
  let cushion (k : ℕ) := 100000*k^2
  let unfilled (B : Finset ℕ) (k : ℕ) : Prop :=
    ∀ a d : ℕ, B ⊆ Icc a (a+d) →
      (4*cushion k+1)*B.card^2 ≤ 4*cushion k*d
  let SingleEstimate : Prop :=
    ∀ k : ℕ, 0<k → ∃ b₀ : ℕ, ∀ (L : ℕ) (B : Finset ℕ), B ⊆ Icc 1 L →
      b₀ ≤ B.card → isolated B → dispersed B k L → fullSingle B k → denseLengths B k →
      6*k*B.card^2 ≤ (4*k+1)*L
  let MixedEstimate : Prop :=
    ∀ k : ℕ, 0<k → ∃ u₀ : ℕ, ∀ (L J : ℕ) (X Y : Finset ℕ),
      X ⊆ Icc 1 L → Y ⊆ Icc 1 J → packing X Y →
      u₀ ≤ X.card+Y.card →
      2*(X.card+Y.card) < 9*(X ∩ Y).card →
      X.card+Y.card < 48*k*(X.card+Y.card-2*(X ∩ Y).card) →
      robust X Y k (L+J) → fullMixed X Y k L →
      breadth X Y (6*k*(X.card+Y.card+1)) (L+J) →
      crowded (X ∩ Y) k (X.card+Y.card) → unfilled (X ∩ Y) k →
      6*k*(X.card+Y.card)^2 ≤ (8*k+1)*(L+J)
  ∀ {k : ℕ} (_h₁ : SingleEstimate) (_h₂ : MixedEstimate) (_hk : 0<k), ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ (S : Finset ℕ) (c : ℕ),
        S ⊆ Icc 1 n → c ≤ n → uniqueOff S (2*c) → sizeBound k S.card n := by
  intro rep uniqueOff pairs plus sizeBound spanCount edge packing breadth robust isolated dispersed residues sideRes fullMixed fullSingle seen overlap crowded denseLengths cushion unfilled SingleEstimate MixedEstimate
  let lower (A : Finset ℕ) (v : ℕ) := (A.filter (fun a => a<v)).image (fun a => v-a)
  let upper (A : Finset ℕ) (v : ℕ) := (A.filter (fun a => v<a)).image (fun a => a-v)
  let covered (A X Y : Finset ℕ) (v : ℕ) : Prop :=
    ∀ a ∈ A, (∃ x ∈ X, a+x=v) ∨ (∃ y ∈ Y, a=v+y) ∨ a=v
  let floorSize (k : ℕ) := 1000000*k^2
  have sharp_case : ∀ {N : ℕ} {m : ℕ} (_hle : 3*m^2 ≤ 4*N) (k : ℕ), sizeBound k m N := @sharp_case
  have lower_bound : ∀ {A : Finset ℕ} {v : ℕ}, lower A v ⊆ Icc 1 v := @lower_bound
  have upper_bound : ∀ {A : Finset ℕ} {N : ℕ} {v : ℕ} (_hA : A ⊆ Icc 1 N), upper A v ⊆ Icc 1 (N-v) := @upper_bound
  have self_covered : ∀ (A : Finset ℕ) (v : ℕ), covered A (lower A v) (upper A v) v := @self_covered
  have covered_card : ∀ {A : Finset ℕ} {v : ℕ} {X : Finset ℕ} {Y : Finset ℕ} (_h : covered A X Y v), A.card ≤ X.card+Y.card+1 := @covered_card
  have side_packing : ∀ {A : Finset ℕ} {v : ℕ} (_hu : uniqueOff A (2*v)), packing (lower A v) (upper A v) := @side_packing
  have breadth_needed : ∀ {A : Finset ℕ} {N : ℕ} {k : ℕ} {v : ℕ} (_hA : A ⊆ Icc 1 N) (_hu : uniqueOff A (2*v))
      (_hk : 0<k) (_hn : (floorSize k)^2 ≤ N) (_hf : ¬sizeBound k A.card N), breadth (lower A v) (upper A v) (6*k*((lower A v).card+(upper A v).card+1)) N := @breadth_needed
  have dense_needed : ∀ {A : Finset ℕ} {N : ℕ} {k : ℕ} {v : ℕ} (_hA : A ⊆ Icc 1 N) (_hu : uniqueOff A (2*v))
      (_hk : 0<k) (_hn : (floorSize k)^2 ≤ N) (_hf : ¬sizeBound k A.card N), 2*((lower A v).card+(upper A v).card) < 9*(lower A v ∩ upper A v).card := @dense_needed
  have robust_needed : ∀ {A : Finset ℕ} {N : ℕ} {k : ℕ} {v : ℕ} (_hA : A ⊆ Icc 1 N) (_hu : uniqueOff A (2*v))
      (_hk : 0<k) (_hn : (floorSize (2*k))^2 ≤ N) (_hf : ¬sizeBound k A.card N), robust (lower A v) (upper A v) k N := @robust_needed
  have isolated_inter : ∀ {X : Finset ℕ} {Y : Finset ℕ} (_h : packing X Y), isolated (X ∩ Y) := @isolated_inter
  have disperse_inter : ∀ {N : ℕ} {k : ℕ} {L : ℕ} {X : Finset ℕ} {Y : Finset ℕ} (_hr : robust X Y k N) (_hl : 2*L ≤ N)
      (_he : 48*k*(X.card+Y.card-2*(X ∩ Y).card) ≤ X.card+Y.card), dispersed (X ∩ Y) (4*k) L := @disperse_inter
  have core_lift : ∀ {N : ℕ} {b : ℕ} {m : ℕ} {k : ℕ} {L : ℕ} (_hk : 0<k) (_hl : 2*L ≤ N)
      (_he : 48*k*(m-2*b) ≤ m)
      (_h : 6*(4*k)*b^2 ≤ (4*(4*k)+1)*L), sizeBound (2*k) m N := @core_lift
  have restore_center : ∀ {A : Finset ℕ} {N : ℕ} {k : ℕ} {v : ℕ} (_hk : 0<k) (_hm : floorSize k ≤ A.card)
      (_hs : sizeBound (2*k) ((lower A v).card+(upper A v).card) N), sizeBound k A.card N := @restore_center
  have single_residue : ∀ {k : ℕ} {L : ℕ} {X : Finset ℕ} {q : ℕ} (_hx : X ⊆ Icc 1 L) (_hs : isolated X)
      (_hk : 0<k) (_hq : 0<q) (_hm : 1000*k^2*q ≤ X.card) (_hr : 3*residues X q ≤ 2*q), 6*k*X.card^2 ≤ (4*k+1)*L := @single_residue
  have mod_needed : ∀ {A : Finset ℕ} {N : ℕ} {k : ℕ} {v : ℕ} (_hA : A ⊆ Icc 1 N) (_hu : uniqueOff A (2*v))
      (_hk : 0<k) (_hn : (floorSize k)^2 ≤ N) (_hf : ¬sizeBound k A.card N), fullMixed (lower A v) (upper A v) k v := @mod_needed
  have crowding_needed : ∀ {A : Finset ℕ} {N : ℕ} {k : ℕ} {v : ℕ} (_hA : A ⊆ Icc 1 N) (_hu : uniqueOff A (2*v))
      (_hk : 0<k) (_hf : ¬sizeBound k A.card N), crowded (lower A v ∩ upper A v) k ((lower A v).card+(upper A v).card) := @crowding_needed
  have single_lengths : ∀ {k : ℕ} {L : ℕ} {X : Finset ℕ} (_hx : X ⊆ Icc 1 L) (_hi : isolated X) (_hk : 0<k)
      (_hf : ¬6*k*X.card^2 ≤ (4*k+1)*L), denseLengths X k := @single_lengths
  have slack_needed : ∀ {A : Finset ℕ} {N : ℕ} {k : ℕ} {v : ℕ} (_hA : A ⊆ Icc 1 N) (_hu : uniqueOff A (2*v))
      (_hk : 0<k) (_hf : ¬sizeBound k A.card N)
      (_hl : (100*cushion k)^2 ≤ (lower A v).card+(upper A v).card)
      (_hd : 2*((lower A v).card+(upper A v).card) < 9*(lower A v ∩ upper A v).card)
      (_he : (lower A v).card+(upper A v).card <
        48*k*((lower A v).card+(upper A v).card-2*(lower A v ∩ upper A v).card)), unfilled (lower A v ∩ upper A v) k := @slack_needed
  have inter_interval {L : ℕ} {J : ℕ} {X : Finset ℕ} {Y : Finset ℕ} (hx : X ⊆ Icc 1 L) (hy : Y ⊆ Icc 1 J) :
      X ∩ Y ⊆ Icc 1 (min L J) := by
    intro t ht
    obtain ⟨hx',hy'⟩ := mem_inter.mp ht
    have ha := mem_Icc.mp (hx hx')
    have hb := mem_Icc.mp (hy hy')
    exact mem_Icc.mpr ⟨ha.1,le_min ha.2 hb.2⟩
  have bridge {k : ℕ} (h₁ : SingleEstimate) (h₂ : MixedEstimate) (hk : 0<k) :
      ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ (S : Finset ℕ) (c : ℕ),
        S ⊆ Icc 1 n → c ≤ n → uniqueOff S (2*c) → sizeBound k S.card n := by
    obtain ⟨b₀,hb⟩ := h₁ (4*k) (by positivity)
    obtain ⟨u₀,hu⟩ := h₂ k hk
    refine ⟨(floorSize (2*k)+5*b₀+u₀+(100*cushion k)^2+1)^2,?_⟩
    intro n hn S c hS hc he
    by_contra hf
    have hm : floorSize (2*k)+5*b₀+u₀+(100*cushion k)^2+1 ≤ S.card := by
      by_contra! h
      have ht := le_trans (Nat.pow_le_pow_left h.le 2) hn
      exact hf (sharp_case (by omega) k)
    have hmin : floorSize k ≤ floorSize (2*k) := by
      unfold floorSize
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
    have hn' : (floorSize (2*k))^2 ≤ n := le_trans (Nat.pow_le_pow_left (by omega) 2) hn
    have hn'' := le_trans (Nat.pow_le_pow_left hmin 2) hn'
    have hsub : c+(n-c) = n := by omega
    have hl : 2*min c (n-c) ≤ n := by omega
    have HD := dense_needed hS he hk hn'' hf
    have HR := robust_needed hS he hk hn' hf
    have HW := breadth_needed hS he hk hn'' hf
    have HP := side_packing he
    have HU := covered_card (self_covered S c)
    apply hf
    refine restore_center (v:=c) hk (by omega) ?_
    by_cases ht : 48*k*((lower S c).card+(upper S c).card-2*(lower S c ∩ upper S c).card) ≤
        (lower S c).card+(upper S c).card
    · refine core_lift hk hl ht ?_
      have hi := isolated_inter HP
      have hI := inter_interval (lower_bound (A:=S) (v:=c)) (upper_bound (v:=c) hS)
      by_cases hm' : fullSingle (lower S c ∩ upper S c) (4*k)
      · by_contra hf'
        exact hf' (hb _ _ hI (by omega) hi (disperse_inter HR hl ht) hm'
          (single_lengths hI hi (by positivity) hf'))
      · unfold fullSingle at hm'
        push Not at hm'
        obtain ⟨q,hq,hqm,hqr⟩ := hm'
        exact single_residue hI hi (by positivity) hq hqm hqr
    · have h := hu c (n-c) (lower S c) (upper S c) lower_bound (upper_bound hS) HP
        (by omega) HD (lt_of_not_ge ht) (by rwa [hsub]) (mod_needed hS he hk hn'' hf)
        (by rwa [hsub]) (crowding_needed hS he hk hf)
        (slack_needed hS he hk hf (by omega) HD (lt_of_not_ge ht))
      rw [hsub] at h
      unfold sizeBound
      convert h using 1 <;> ring
  exact @bridge

theorem main : H1 → H2 → OMA.R_Erdos864_erdos_864_R2.H2 := by
  intro hh₁ hh₂ ε hε
  obtain ⟨k,hk,he⟩ := choose_k hε
  obtain ⟨n₀,hn⟩ := bridge hh₁ hh₂ hk
  filter_upwards [eventually_ge_atTop n₀] with N hN
  intro A hA hex ho hu _
  obtain ⟨v,hv⟩ := hex
  obtain ⟨hv',h⟩ := even_case (v:=v) hA hv ho hu
  exact real_bound hε hk he (hn N hN A v hA hv' h)

end OMA.R_Erdos864_erdos_864_R2_H2_R2
