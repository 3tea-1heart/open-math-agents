import OMAReductions.R_infinitely_many_unique_sums_in_an_infinite_b2_two_set_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_infinitely_many_unique_sums_in_an_infinite_b2_two_set_R1_H3_R1_H2

open OMA.S_infinitely_many_unique_sums_in_an_infinite_b2_two_set Finset

noncomputable section
open scoped Classical

private lemma r_odd_eq_card_pairs (A : Set ℕ) (M n : ℕ) (hn : n % 2 = 1) (hM : n < M) :
    r A n =
      ((((Finset.range M).filter (fun a => a ∈ A ∧ a % 2 = 1)) ×ˢ
        ((Finset.range (M + 1)).filter (fun b => b ∈ A ∧ b % 2 = 0))).filter
        (fun p => p.1 + p.2 = n)).card := by
  rw [← Set.ncard_coe_finset]
  unfold r
  refine Set.ncard_congr
    (fun p _ => if p.1 % 2 = 1 then (p.1, p.2) else (p.2, p.1)) ?_ ?_ ?_
  · rintro ⟨u, v⟩ ⟨hu, hv, _, hsum⟩
    change u ∈ A at hu
    change v ∈ A at hv
    change u + v = n at hsum
    simp only [mem_coe, mem_filter, mem_product, mem_range]
    by_cases hodd : u % 2 = 1
    · rw [if_pos hodd]
      exact ⟨⟨⟨by omega, hu, hodd⟩, ⟨by omega, hv, by omega⟩⟩, hsum⟩
    · rw [if_neg hodd]
      exact ⟨⟨⟨by omega, hv, by omega⟩, ⟨by omega, hu, by omega⟩⟩, by omega⟩
  · rintro ⟨u₁, v₁⟩ ⟨u₂, v₂⟩ ⟨_, _, hle₁, hs₁⟩ ⟨_, _, hle₂, hs₂⟩ heq
    change u₁ ≤ v₁ at hle₁
    change u₁ + v₁ = n at hs₁
    change u₂ ≤ v₂ at hle₂
    change u₂ + v₂ = n at hs₂
    by_cases h₁ : u₁ % 2 = 1 <;> by_cases h₂ : u₂ % 2 = 1
    · rw [if_pos h₁, if_pos h₂] at heq
      exact heq
    · rw [if_pos h₁, if_neg h₂] at heq
      have h1 : u₁ = v₂ := congrArg Prod.fst heq
      have h2 : v₁ = u₂ := congrArg Prod.snd heq
      omega
    · rw [if_neg h₁, if_pos h₂] at heq
      have h1 : v₁ = u₂ := congrArg Prod.fst heq
      have h2 : u₁ = v₂ := congrArg Prod.snd heq
      omega
    · rw [if_neg h₁, if_neg h₂] at heq
      have h1 : v₁ = v₂ := congrArg Prod.fst heq
      have h2 : u₁ = u₂ := congrArg Prod.snd heq
      exact Prod.ext h2 h1
  · rintro ⟨a', b⟩ hmem
    simp only [mem_coe, mem_filter, mem_product, mem_range] at hmem
    rcases hmem with ⟨⟨⟨_, ha', ha'o⟩, ⟨_, hb, hbe⟩⟩, hsum⟩
    by_cases hle : a' ≤ b
    · refine ⟨(a', b), ⟨ha', hb, hle, hsum⟩, ?_⟩
      simp [ha'o]
    · refine ⟨(b, a'), ⟨hb, ha', by omega, by omega⟩, ?_⟩
      have hbn : ¬ (b % 2 = 1) := by omega
      simp [hbn]

private lemma sum_pairs_eq_card_triples (Sodd Seven : Finset ℕ) (M : ℕ)
    (hSodd : ∀ a ∈ Sodd, a < M) :
    (∑ a ∈ Sodd, ((Sodd ×ˢ Seven).filter (fun p => p.1 + p.2 = M - a)).card) =
      (((Sodd ×ˢ Sodd) ×ˢ Seven).filter (fun t => t.1.1 + t.1.2 + t.2 = M)).card := by
  rw [← Finset.card_sigma]
  refine Finset.card_bij (fun x _ => ((x.1, x.2.1), x.2.2)) ?_ ?_ ?_
  · rintro ⟨a, ⟨a', b⟩⟩ hx
    simp only [mem_sigma, mem_filter, mem_product] at hx ⊢
    rcases hx with ⟨ha, ⟨ha', hb⟩, hsum⟩
    have hlt := hSodd a ha
    exact ⟨⟨⟨ha, ha'⟩, hb⟩, by omega⟩
  · rintro ⟨a₁, ⟨a'₁, b₁⟩⟩ _ ⟨a₂, ⟨a'₂, b₂⟩⟩ _ heq
    have h1 : a₁ = a₂ := congrArg (fun t => t.1.1) heq
    have h2 : a'₁ = a'₂ := congrArg (fun t => t.1.2) heq
    have h3 : b₁ = b₂ := congrArg (fun t => t.2) heq
    subst h1; subst h2; subst h3; rfl
  · rintro ⟨⟨a, a'⟩, b⟩ ht
    simp only [mem_filter, mem_product] at ht
    rcases ht with ⟨⟨⟨ha, ha'⟩, hb⟩, hsum⟩
    refine ⟨⟨a, (a', b)⟩, ?_, rfl⟩
    simp only [mem_sigma, mem_filter, mem_product]
    exact ⟨ha, ⟨ha', hb⟩, by omega⟩

private lemma card_triples_mod_two (Sodd Seven : Finset ℕ) (M : ℕ) :
    (((Sodd ×ˢ Sodd) ×ˢ Seven).filter (fun t => t.1.1 + t.1.2 + t.2 = M)).card % 2 =
      ((Sodd ×ˢ Seven).filter (fun p => 2 * p.1 + p.2 = M)).card % 2 := by
  set T := ((Sodd ×ˢ Sodd) ×ˢ Seven).filter (fun t => t.1.1 + t.1.2 + t.2 = M)
  set Tlt := T.filter (fun t => t.1.1 < t.1.2)
  set Tgt := T.filter (fun t => t.1.2 < t.1.1)
  set Teq := T.filter (fun t => t.1.1 = t.1.2)
  have hlt_gt : Tlt.card = Tgt.card := by
    refine Finset.card_bij (fun t _ => ((t.1.2, t.1.1), t.2)) ?_ ?_ ?_
    · rintro ⟨⟨a, a'⟩, b⟩ ht
      simp only [Tlt, Tgt, T, mem_filter, mem_product] at ht ⊢
      rcases ht with ⟨⟨⟨⟨ha, ha'⟩, hb⟩, hsum⟩, hlt⟩
      exact ⟨⟨⟨⟨ha', ha⟩, hb⟩, by omega⟩, hlt⟩
    · rintro ⟨⟨a₁, a'₁⟩, b₁⟩ _ ⟨⟨a₂, a'₂⟩, b₂⟩ _ heq
      have h1 : a'₁ = a'₂ := congrArg (fun t => t.1.1) heq
      have h2 : a₁ = a₂ := congrArg (fun t => t.1.2) heq
      have h3 : b₁ = b₂ := congrArg (fun t => t.2) heq
      subst h1; subst h2; subst h3; rfl
    · rintro ⟨⟨a, a'⟩, b⟩ ht
      simp only [Tgt, T, mem_filter, mem_product] at ht
      rcases ht with ⟨⟨⟨⟨ha, ha'⟩, hb⟩, hsum⟩, hgt⟩
      refine ⟨((a', a), b), ?_, rfl⟩
      simp only [Tlt, T, mem_filter, mem_product]
      exact ⟨⟨⟨⟨ha', ha⟩, hb⟩, by omega⟩, hgt⟩
  have heq_diag : Teq.card = ((Sodd ×ˢ Seven).filter (fun p => 2 * p.1 + p.2 = M)).card := by
    refine Finset.card_bij (fun t _ => (t.1.1, t.2)) ?_ ?_ ?_
    · rintro ⟨⟨a, a'⟩, b⟩ ht
      simp only [Teq, T, mem_filter, mem_product] at ht ⊢
      rcases ht with ⟨⟨⟨⟨ha, _⟩, hb⟩, hsum⟩, haa'⟩
      exact ⟨⟨ha, hb⟩, by omega⟩
    · rintro ⟨⟨a₁, a'₁⟩, b₁⟩ h₁ ⟨⟨a₂, a'₂⟩, b₂⟩ h₂ heq
      simp only [Teq, mem_filter] at h₁ h₂
      have h1 : a₁ = a₂ := congrArg Prod.fst heq
      have h2 : b₁ = b₂ := congrArg Prod.snd heq
      have h3 : a'₁ = a'₂ := by omega
      subst h1; subst h2; subst h3; rfl
    · rintro ⟨a, b⟩ hp
      simp only [mem_filter, mem_product] at hp
      rcases hp with ⟨⟨ha, hb⟩, hsum⟩
      refine ⟨((a, a), b), ?_, rfl⟩
      simp only [Teq, T, mem_filter, mem_product]
      exact ⟨⟨⟨⟨ha, ha⟩, hb⟩, by omega⟩, by simp⟩
  have hunion : T = (Tlt ∪ Tgt) ∪ Teq := by
    ext ⟨⟨a, a'⟩, b⟩
    simp only [Tlt, Tgt, Teq, mem_union, mem_filter]
    constructor
    · intro ht
      rcases lt_trichotomy a a' with h | h | h
      · exact Or.inl (Or.inl ⟨ht, h⟩)
      · exact Or.inr ⟨ht, h⟩
      · exact Or.inl (Or.inr ⟨ht, h⟩)
    · rintro ((⟨ht, _⟩ | ⟨ht, _⟩) | ⟨ht, _⟩) <;> exact ht
  have hd1 : Disjoint Tlt Tgt := by
    rw [Finset.disjoint_left]
    intro t h1 h2
    simp only [Tlt, Tgt, mem_filter] at h1 h2
    omega
  have hd2 : Disjoint (Tlt ∪ Tgt) Teq := by
    rw [Finset.disjoint_left]
    intro t h1 h2
    simp only [Tlt, Tgt, Teq, mem_union, mem_filter] at h1 h2
    rcases h1 with ⟨_, h⟩ | ⟨_, h⟩ <;> omega
  have hcard : T.card = Tlt.card + Tgt.card + Teq.card := by
    rw [hunion, Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1]
  omega

private lemma step_down (A : Set ℕ) (hcap : ∀ n : ℕ, r A n ≤ 2)
    (c D y L : ℕ) (hc : c ∈ A) (hce : c % 2 = 0)
    (heven : ∀ d ∈ A, d ≤ 2 * y + c → d % 4 = c % 4 → c ≤ d ∧ d ≤ c + 2 * D)
    (hodd : ∀ a ∈ A, a % 2 = 1 → a < 2 * y + c → a + L + 2 * ((4 * D + 1) * D) < 2 * y + c)
    (hno : ∀ p : ℕ, L < p → p ≤ 2 * y + c → p % 2 = 1 → r A p ≠ 1)
    (x : ℕ) (hx : x ∈ A) (hxo : x % 2 = 1) (hxy : x ≤ y)
    (hdist : y - x ≤ (4 * D + 1) * D) :
    ∃ x' ∈ A, x' % 2 = 1 ∧ x' < x ∧ x - x' ≤ D := by
  set M := 2 * x + c
  set Sodd := (Finset.range M).filter (fun a => a ∈ A ∧ a % 2 = 1)
  set Seven := (Finset.range (M + 1)).filter (fun b => b ∈ A ∧ b % 2 = 0)
  have hSodd_lt : ∀ a ∈ Sodd, a < M := by
    intro a ha
    exact mem_range.mp (mem_filter.mp ha).1
  have hterm_even : ∀ a ∈ Sodd,
      ((Sodd ×ˢ Seven).filter (fun p => p.1 + p.2 = M - a)).card % 2 = 0 := by
    intro a ha
    have ha_mem := mem_filter.mp ha
    have ha_lt : a < M := mem_range.mp ha_mem.1
    have ha_A : a ∈ A := ha_mem.2.1
    have ha_odd : a % 2 = 1 := ha_mem.2.2
    have hM_le : M ≤ 2 * y + c := by omega
    have ha_lt_top : a < 2 * y + c := by omega
    have hbound := hodd a ha_A ha_odd ha_lt_top
    have hMa_odd : (M - a) % 2 = 1 := by omega
    have hMa_lt : M - a < M := by omega
    have hMa_gt_L : L < M - a := by omega
    have hMa_le : M - a ≤ 2 * y + c := by omega
    have hr_eq := r_odd_eq_card_pairs A M (M - a) hMa_odd hMa_lt
    have hr_ne := hno (M - a) hMa_gt_L hMa_le hMa_odd
    have hr_le := hcap (M - a)
    rw [← hr_eq]
    omega
  have hsum_even :
      (∑ a ∈ Sodd, ((Sodd ×ˢ Seven).filter (fun p => p.1 + p.2 = M - a)).card) % 2 = 0 := by
    have hdvd : 2 ∣ ∑ a ∈ Sodd, ((Sodd ×ˢ Seven).filter (fun p => p.1 + p.2 = M - a)).card :=
      Finset.dvd_sum fun a ha => Nat.dvd_of_mod_eq_zero (hterm_even a ha)
    exact Nat.mod_eq_zero_of_dvd hdvd
  set Diag := (Sodd ×ˢ Seven).filter (fun p => 2 * p.1 + p.2 = M)
  rw [sum_pairs_eq_card_triples Sodd Seven M hSodd_lt, card_triples_mod_two] at hsum_even
  change Diag.card % 2 = 0 at hsum_even
  have hxc_mem : (x, c) ∈ Diag := by
    simp only [Diag, Sodd, Seven, mem_filter, mem_product, mem_range]
    exact ⟨⟨⟨by omega, hx, hxo⟩, ⟨by omega, hc, hce⟩⟩, rfl⟩
  have hcard_pos : 0 < Diag.card := Finset.card_pos.mpr ⟨(x, c), hxc_mem⟩
  have hcard_gt_one : 1 < Diag.card := by omega
  obtain ⟨⟨x', d⟩, hp_mem, hp_ne⟩ := Finset.exists_mem_ne hcard_gt_one (x, c)
  simp only [Diag, Sodd, Seven, mem_filter, mem_product, mem_range] at hp_mem
  rcases hp_mem with ⟨⟨⟨_, hx'A, hx'o⟩, ⟨hd_lt, hdA, hde⟩⟩, hsum⟩
  have hd_le : d ≤ 2 * y + c := by omega
  have hd_mod : d % 4 = c % 4 := by omega
  have ⟨hcd_le, hd_ub⟩ := heven d hdA hd_le hd_mod
  have hd_ne : d ≠ c := by
    intro hdc
    apply hp_ne
    ext
    · dsimp; omega
    · exact hdc
  exact ⟨x', hx'A, hx'o, by omega, by omega⟩

private lemma chain_bounds {f : ℕ → ℕ} {D y k : ℕ}
    (h0 : f 0 = y) (hstep : ∀ i < k, f (i + 1) < f i ∧ f i - f (i + 1) ≤ D) :
    ∀ i ≤ k, f i ≤ y ∧ y - f i ≤ i * D := by
  intro i hi
  induction i with
  | zero =>
    rw [h0]
    exact ⟨le_rfl, by simp⟩
  | succ i ih =>
    have ⟨hle, hdist⟩ := ih (by omega)
    have ⟨hlt, hdiff⟩ := hstep i (by omega)
    have hmul : (i + 1) * D = i * D + D := by ring
    omega

private lemma chain_strict_anti {f : ℕ → ℕ} {k : ℕ}
    (hstep : ∀ i < k, f (i + 1) < f i) :
    ∀ i j, i < j → j ≤ k → f j < f i := by
  intro i j hij hj
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases h : i = j
    · subst h
      exact hstep i (by omega)
    · exact lt_trans (hstep j (by omega)) (ih (by omega) (by omega))

private lemma build_chain (A : Set ℕ) (hcap : ∀ n : ℕ, r A n ≤ 2)
    (c D y L : ℕ) (hc : c ∈ A) (hce : c % 2 = 0) (hy : y ∈ A) (hyo : y % 2 = 1)
    (heven : ∀ d ∈ A, d ≤ 2 * y + c → d % 4 = c % 4 → c ≤ d ∧ d ≤ c + 2 * D)
    (hodd : ∀ a ∈ A, a % 2 = 1 → a < 2 * y + c → a + L + 2 * ((4 * D + 1) * D) < 2 * y + c)
    (hno : ∀ p : ℕ, L < p → p ≤ 2 * y + c → p % 2 = 1 → r A p ≠ 1)
    (k : ℕ) (hk : k ≤ 4 * D) :
    ∃ f : ℕ → ℕ, f 0 = y ∧
      (∀ i ≤ k, f i ∈ A ∧ f i % 2 = 1) ∧
      (∀ i < k, f (i + 1) < f i ∧ f i - f (i + 1) ≤ D) := by
  induction k with
  | zero =>
    refine ⟨fun _ => y, rfl, ?_, ?_⟩
    · intro i hi
      exact ⟨hy, hyo⟩
    · intro i hi
      omega
  | succ k ih =>
    obtain ⟨f, h0, hmem, hstep⟩ := ih (by omega)
    have ⟨hfle, hfdist⟩ := chain_bounds h0 hstep k le_rfl
    have hdist_ok : y - f k ≤ (4 * D + 1) * D := by
      have : k * D ≤ (4 * D + 1) * D := Nat.mul_le_mul_right D (by omega)
      omega
    obtain ⟨x', hx'A, hx'o, hx'lt, hx'diff⟩ :=
      step_down A hcap c D y L hc hce heven hodd hno
        (f k) (hmem k le_rfl).1 (hmem k le_rfl).2 hfle hdist_ok
    refine ⟨fun i => if i = k + 1 then x' else f i, ?_, ?_, ?_⟩
    · simp [h0]
    · intro i hi
      by_cases h : i = k + 1
      · simp [h, hx'A, hx'o]
      · simp [h]
        exact hmem i (by omega)
    · intro i hi
      by_cases h : i = k
      · subst h
        simp [hx'lt, hx'diff]
      · have h1 : i + 1 ≠ k + 1 := by omega
        have h2 : i ≠ k + 1 := by omega
        dsimp only
        rw [if_neg h1, if_neg h2]
        exact hstep i (by omega)

private lemma two_mul_card_le_pairs (S : Finset ℕ) :
    2 * ((S ×ˢ S).filter (fun p => p.1 ≤ p.2)).card = S.card * (S.card + 1) := by
  set Plt := (S ×ˢ S).filter (fun p => p.1 < p.2)
  set Pgt := (S ×ˢ S).filter (fun p => p.2 < p.1)
  set Peq := (S ×ˢ S).filter (fun p => p.1 = p.2)
  set Ple := (S ×ˢ S).filter (fun p => p.1 ≤ p.2)
  have hlt_gt : Plt.card = Pgt.card := by
    refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
    · rintro ⟨a, b⟩ hp
      simp only [Plt, Pgt, mem_filter, mem_product] at hp ⊢
      exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩
    · rintro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ heq
      exact Prod.ext (congrArg Prod.snd heq) (congrArg Prod.fst heq)
    · rintro ⟨a, b⟩ hp
      simp only [Pgt, mem_filter, mem_product] at hp
      refine ⟨(b, a), ?_, rfl⟩
      simp only [Plt, mem_filter, mem_product]
      exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩
  have heq_card : Peq.card = S.card := by
    refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
    · rintro ⟨a, b⟩ hp
      simp only [Peq, mem_filter, mem_product] at hp
      exact hp.1.1
    · rintro ⟨a₁, b₁⟩ h₁ ⟨a₂, b₂⟩ h₂ heq
      simp only [Peq, mem_filter] at h₁ h₂
      dsimp at heq
      exact Prod.ext heq (by omega)
    · intro a ha
      refine ⟨(a, a), ?_, rfl⟩
      simp [Peq, ha]
  have hple_union : Ple = Plt ∪ Peq := by
    ext ⟨a, b⟩
    simp only [Ple, Plt, Peq, mem_union, mem_filter]
    constructor
    · rintro ⟨hm, hle⟩
      rcases lt_or_eq_of_le hle with h | h
      · exact Or.inl ⟨hm, h⟩
      · exact Or.inr ⟨hm, h⟩
    · rintro (⟨hm, h⟩ | ⟨hm, h⟩) <;> exact ⟨hm, by omega⟩
  have hple_disj : Disjoint Plt Peq := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    simp only [Plt, Peq, mem_filter] at h1 h2
    omega
  have hall_union : S ×ˢ S = (Plt ∪ Pgt) ∪ Peq := by
    ext ⟨a, b⟩
    simp only [Plt, Pgt, Peq, mem_union, mem_filter]
    constructor
    · intro hm
      rcases lt_trichotomy a b with h | h | h
      · exact Or.inl (Or.inl ⟨hm, h⟩)
      · exact Or.inr ⟨hm, h⟩
      · exact Or.inl (Or.inr ⟨hm, h⟩)
    · rintro ((⟨hm, _⟩ | ⟨hm, _⟩) | ⟨hm, _⟩) <;> exact hm
  have hd1 : Disjoint Plt Pgt := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    simp only [Plt, Pgt, mem_filter] at h1 h2
    omega
  have hd2 : Disjoint (Plt ∪ Pgt) Peq := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    simp only [Plt, Pgt, Peq, mem_union, mem_filter] at h1 h2
    rcases h1 with ⟨_, h⟩ | ⟨_, h⟩ <;> omega
  have h1 : Ple.card = Plt.card + Peq.card := by
    rw [hple_union, Finset.card_union_of_disjoint hple_disj]
  have h2 : (S ×ˢ S).card = Plt.card + Pgt.card + Peq.card := by
    rw [hall_union, Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1]
  have h3 : (S ×ˢ S).card = S.card * S.card := Finset.card_product S S
  nlinarith

private theorem solution_aux :
    OMA.R_infinitely_many_unique_sums_in_an_infinite_b2_two_set_R1_H3_R1.H2 := by
  intro A hcap c D y L hc hce hy hyo heven hodd
  by_contra hnone
  push Not at hnone
  by_cases hD : D = 0
  · subst hD
    obtain ⟨x', _, _, hx'lt, hx'diff⟩ :=
      step_down A hcap c 0 y L hc hce heven hodd hnone y hy hyo le_rfl (by simp)
    omega
  · obtain ⟨f, h0, hmem, hstep⟩ :=
      build_chain A hcap c D y L hc hce hy hyo heven hodd hnone (4 * D) le_rfl
    have hanti := chain_strict_anti (fun i hi => (hstep i hi).1)
    have ⟨hlast_le, hlast_dist⟩ := chain_bounds h0 hstep (4 * D) le_rfl
    set S := (Finset.range (4 * D + 1)).image f
    have hS_card : S.card = 4 * D + 1 := by
      rw [Finset.card_image_of_injOn]
      · exact Finset.card_range _
      · intro i hi j hj hij
        simp only [mem_coe, mem_range] at hi hj
        rcases lt_trichotomy i j with h | h | h
        · exact absurd hij (ne_of_gt (hanti i j h (by omega)))
        · exact h
        · exact absurd hij (ne_of_lt (hanti j i h (by omega)))
    set P := (S ×ˢ S).filter (fun p => p.1 ≤ p.2)
    have hP_two : 2 * P.card = (4 * D + 1) * (4 * D + 2) := by
      have h := two_mul_card_le_pairs S
      rw [hS_card] at h
      exact h
    have hS_prop : ∀ u ∈ S, u ∈ A ∧ u % 2 = 1 ∧ f (4 * D) ≤ u ∧ u ≤ y := by
      intro u hu
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hu
      have hi_le : i ≤ 4 * D := Nat.lt_succ_iff.mp (mem_range.mp hi)
      have hmin : f (4 * D) ≤ f i := by
        rcases lt_or_eq_of_le hi_le with h | rfl
        · exact le_of_lt (hanti i (4 * D) h le_rfl)
        · exact le_rfl
      exact ⟨(hmem i hi_le).1, (hmem i hi_le).2, hmin, (chain_bounds h0 hstep i hi_le).1⟩
    have hmaps : ∀ p ∈ P, (p.1 + p.2) / 2 ∈ Finset.Icc (f (4 * D)) y := by
      intro p hp
      have hp' := mem_filter.mp hp
      have hp1 := hS_prop p.1 (mem_product.mp hp'.1).1
      have hp2 := hS_prop p.2 (mem_product.mp hp'.1).2
      exact mem_Icc.mpr ⟨by omega, by omega⟩
    have hfiber : ∀ t ∈ Finset.Icc (f (4 * D)) y,
        (P.filter (fun p => (p.1 + p.2) / 2 = t)).card ≤ 2 := by
      intro t _
      have hsub : (↑(P.filter (fun p => (p.1 + p.2) / 2 = t)) : Set (ℕ × ℕ)) ⊆
          {p : ℕ × ℕ | p.1 ∈ A ∧ p.2 ∈ A ∧ p.1 ≤ p.2 ∧ p.1 + p.2 = 2 * t} := by
        intro p hp
        simp only [P, mem_coe, mem_filter, mem_product] at hp
        rcases hp with ⟨⟨⟨hp1, hp2⟩, hle⟩, hdiv⟩
        have h1 := hS_prop p.1 hp1
        have h2 := hS_prop p.2 hp2
        exact ⟨h1.1, h2.1, hle, by omega⟩
      have hfin : {p : ℕ × ℕ | p.1 ∈ A ∧ p.2 ∈ A ∧ p.1 ≤ p.2 ∧ p.1 + p.2 = 2 * t}.Finite := by
        refine ((Finset.Icc 0 (2 * t) ×ˢ Finset.Icc 0 (2 * t)).finite_toSet).subset ?_
        rintro ⟨u, v⟩ ⟨_, _, _, hsum⟩
        simp only [mem_coe, mem_product, mem_Icc]
        omega
      have hle_r : (P.filter (fun p => (p.1 + p.2) / 2 = t)).card ≤ r A (2 * t) := by
        rw [← Set.ncard_coe_finset]
        exact Set.ncard_le_ncard hsub hfin
      exact hle_r.trans (hcap (2 * t))
    have hP_le : P.card ≤ 2 * (Finset.Icc (f (4 * D)) y).card := by
      rw [Finset.card_eq_sum_card_fiberwise hmaps]
      calc ∑ t ∈ Finset.Icc (f (4 * D)) y, (P.filter (fun p => (p.1 + p.2) / 2 = t)).card
          ≤ ∑ _t ∈ Finset.Icc (f (4 * D)) y, 2 := Finset.sum_le_sum hfiber
        _ = (Finset.Icc (f (4 * D)) y).card * 2 := by simp
        _ = 2 * (Finset.Icc (f (4 * D)) y).card := Nat.mul_comm _ _
    have hIcc_card : (Finset.Icc (f (4 * D)) y).card = y + 1 - f (4 * D) := Nat.card_Icc _ _
    rw [hIcc_card] at hP_le
    have hsub : y + 1 - f (4 * D) ≤ 4 * D * D + 1 := by omega
    have hP_ub : P.card ≤ 2 * (4 * D * D + 1) := hP_le.trans (Nat.mul_le_mul_left 2 hsub)
    have hDpos : 1 ≤ D := Nat.pos_of_ne_zero hD
    nlinarith

end

end OMA.P_infinitely_many_unique_sums_in_an_infinite_b2_two_set_R1_H3_R1_H2

theorem OMA.solution : OMA.R_infinitely_many_unique_sums_in_an_infinite_b2_two_set_R1_H3_R1.H2 :=
  OMA.P_infinitely_many_unique_sums_in_an_infinite_b2_two_set_R1_H3_R1_H2.solution_aux
