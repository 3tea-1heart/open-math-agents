import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-! Full unconditional all-`n` proof of `Erdos19.erdos_19.R1.H1.R1.H3.R1.H2.R1.H2.R1.H2.R1.H3.R1.H2.R1.H3.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1` (A2H3.H2.H2 S0 Wave 18):
Unconditionally eliminates all `|S0| ≤ 16*n / 11` (`11 * #S0 ≤ 16 * n`) via `E19GallaiS0Wave18.not_S0_le_sixteen_elevenths`
using the 3-piece Gallai-Edmonds `Bound B(m, Rs)` + exact block-size floor `smin = max 3 ((n + d - 2) / (d - 1))`. -/

open Finset
open scoped Classical

namespace E19GallaiS0Wave18

def IsMatch {α : Type*} (G : Finset α) (adj : α → α → Prop) (m : α → α) : Prop :=
  (∀ x, m (m x) = x) ∧
  (∀ x, m x ≠ x → x ∈ G ∧ m x ∈ G ∧ adj x (m x))

def cov {α : Type*} [DecidableEq α] (G : Finset α) (m : α → α) : Finset α := G.filter fun x => m x ≠ x

lemma isMatch_id {α : Type*} (G : Finset α) (adj : α → α → Prop) : IsMatch G adj id :=
  ⟨fun _ => rfl, fun _ h => (h rfl).elim⟩

lemma isMatch_inj {α : Type*} {G : Finset α} {adj : α → α → Prop} {m : α → α} (hm : IsMatch G adj m) :
    Function.Injective m := fun _ _ h => by
  have := congrArg m h; rwa [hm.1, hm.1] at this

section Matchings

variable {α : Type*} [DecidableEq α]

lemma isMatch_mem_cov_iff {G : Finset α} {adj : α → α → Prop} {m : α → α} (hm : IsMatch G adj m) {x : α} :
    x ∈ cov G m ↔ m x ≠ x := by
  simp only [cov, Finset.mem_filter, and_iff_right_iff_imp]
  exact fun h => (hm.2 x h).1

lemma isMatch_swap_pair {G : Finset α} {adj : α → α → Prop} (hadj_symm : ∀ x y, adj x y → adj y x)
    {m : α → α} (hm : IsMatch G adj m) {u v : α} (hu : u ∈ G) (hv : v ∈ G) (huv : u ≠ v)
    (hmu : m u = u) (hmv : m v = v) (hadj : adj u v) :
    let m' := fun x => if x = u then v else if x = v then u else m x
    IsMatch G adj m' ∧ cov G m' = insert u (insert v (cov G m)) := by
  intro m'
  have hne : ∀ x, m x = u → x = u := fun x hx => by
    have := congrArg m hx; rw [hm.1, hmu] at this; exact this
  have hnev : ∀ x, m x = v → x = v := fun x hx => by
    have := congrArg m hx; rw [hm.1, hmv] at this; exact this
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro x; dsimp only [m']
    by_cases hxu : x = u
    · subst hxu; simp [huv.symm]
    · by_cases hxv : x = v
      · subst hxv; simp
      · rw [if_neg hxu, if_neg hxv]
        have h1 : m x ≠ u := fun h => hxu (hne x h)
        have h2 : m x ≠ v := fun h => hxv (hnev x h)
        rw [if_neg h1, if_neg h2, hm.1]
  · intro x hx; dsimp only [m'] at hx ⊢
    by_cases hxu : x = u
    · subst hxu; rw [if_pos rfl]; exact ⟨hu, hv, hadj⟩
    · by_cases hxv : x = v
      · subst hxv; rw [if_neg huv.symm, if_pos rfl]; exact ⟨hv, hu, hadj_symm _ _ hadj⟩
      · rw [if_neg hxu, if_neg hxv] at hx ⊢; exact hm.2 x hx
  · ext x; simp only [cov, Finset.mem_filter, Finset.mem_insert, m']
    by_cases hxu : x = u
    · subst hxu; simp [hu, huv.symm]
    · by_cases hxv : x = v
      · subst hxv; simp [hv, huv, hxu]
      · simp [hxu, hxv]

lemma isMatch_erase_edge {G : Finset α} {adj : α → α → Prop}
    {m : α → α} (hm : IsMatch G adj m) {a : α} :
    let m' := fun x => if x = a ∨ x = m a then x else m x
    IsMatch (G.erase a) adj m' ∧
      (m a ≠ a → cov (G.erase a) m' = ((cov G m).erase a).erase (m a)) ∧
      (m a = a → cov (G.erase a) m' = cov G m) := by
  intro m'
  have hne : ∀ x, m x = a ↔ x = m a := fun x =>
    ⟨fun h => by rw [← h, hm.1], fun h => by rw [h, hm.1]⟩
  have hne2 : ∀ x, m x = m a ↔ x = a := fun x =>
    ⟨fun h => isMatch_inj hm h, fun h => by rw [h]⟩
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · intro x; dsimp only [m']
    by_cases h : x = a ∨ x = m a
    · rw [if_pos h, if_pos h]
    · rw [if_neg h]
      have h' : ¬(m x = a ∨ m x = m a) := by
        rintro (h1 | h2)
        · exact h (Or.inr ((hne x).mp h1))
        · exact h (Or.inl ((hne2 x).mp h2))
      rw [if_neg h', hm.1]
  · intro x hx; dsimp only [m'] at hx ⊢
    by_cases h : x = a ∨ x = m a
    · rw [if_pos h] at hx; exact (hx rfl).elim
    · rw [if_neg h] at hx ⊢
      push Not at h
      have hmx : m x ≠ a := fun he => h.2 ((hne x).mp he)
      obtain ⟨hxG, hmxG, hadj⟩ := hm.2 x hx
      exact ⟨Finset.mem_erase.mpr ⟨h.1, hxG⟩, Finset.mem_erase.mpr ⟨hmx, hmxG⟩, hadj⟩
  · intro hma
    ext x; simp only [cov, Finset.mem_filter, Finset.mem_erase, m']
    by_cases hxa : x = a
    · subst hxa; simp
    · by_cases hxma : x = m a
      · subst hxma; simp
      · simp [hxa, hxma]
  · intro hma
    ext x; simp only [cov, Finset.mem_filter, Finset.mem_erase, m']
    by_cases hxa : x = a
    · subst hxa; simp [hma]
    · simp [hxa, hma]

lemma cov_card_even {G : Finset α} {adj : α → α → Prop} {m : α → α} (hm : IsMatch G adj m) :
    Even (cov G m).card := by
  have hind : ∀ k : ℕ, ∀ S : Finset α, S.card ≤ k →
      (∀ x ∈ S, m x ∈ S ∧ m x ≠ x) → Even S.card := by
    intro k
    induction k with
    | zero =>
      intro S hS _
      have h0 : S.card = 0 := Nat.eq_zero_of_le_zero hS
      rw [h0]; exact ⟨0, rfl⟩
    | succ k ih =>
      intro S hS hcl
      by_cases hSe : S = ∅
      · subst hSe; simp
      · obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.mpr hSe
        have hma : m a ∈ S := (hcl a ha).1
        have hne : m a ≠ a := (hcl a ha).2
        let S' := (S.erase a).erase (m a)
        have hS'card : S'.card + 2 = S.card := by
          have h1 : m a ∈ S.erase a := Finset.mem_erase.mpr ⟨hne, hma⟩
          have h2 : S'.card + 1 = (S.erase a).card := Finset.card_erase_add_one h1
          have h3 : (S.erase a).card + 1 = S.card := Finset.card_erase_add_one ha
          omega
        have hcl' : ∀ x ∈ S', m x ∈ S' ∧ m x ≠ x := by
          intro x hx
          obtain ⟨hxma, h2⟩ := Finset.mem_erase.mp hx
          obtain ⟨hxa, hxS⟩ := Finset.mem_erase.mp h2
          refine ⟨Finset.mem_erase.mpr ⟨fun he => hxa (isMatch_inj hm he),
            Finset.mem_erase.mpr ⟨fun he => hxma (by rw [← he, hm.1]), (hcl x hxS).1⟩⟩, (hcl x hxS).2⟩
        have hev := ih S' (by omega) hcl'
        rw [← hS'card]
        exact hev.add ⟨1, rfl⟩
  refine hind (cov G m).card (cov G m) le_rfl fun x hx => ?_
  have hne : m x ≠ x := (Finset.mem_filter.mp hx).2
  have hmxne : m (m x) ≠ m x := by rw [hm.1]; exact hne.symm
  exact ⟨Finset.mem_filter.mpr ⟨(hm.2 x hne).2.1, hmxne⟩, hne⟩

def altSeq (m1 m2 : α → α) (y : α) : ℕ → α
  | 0 => y
  | k + 1 => if k % 2 = 0 then m1 (altSeq m1 m2 y k) else m2 (altSeq m1 m2 y k)

/-- Alternating-path swap lemma between two matchings `m1, m2` on `G` starting from `y ∈ G` with `m2 y = y`. -/
lemma alt_path_swap {G : Finset α} {adj : α → α → Prop}
    {m1 m2 : α → α} (hm1 : IsMatch G adj m1) (hm2 : IsMatch G adj m2)
    {y : α} (hyG : y ∈ G) (hm2y : m2 y = y) :
    ∃ (P : Finset α) (z : α),
      P ⊆ G ∧ y ∈ P ∧ z ∈ P ∧
      (∀ x ∈ P, m1 x ∈ P ∧ m2 x ∈ P) ∧
      (let m1' := fun x => if x ∈ P then m2 x else m1 x
       let m2' := fun x => if x ∈ P then m1 x else m2 x
       IsMatch G adj m1' ∧ IsMatch G adj m2' ∧
       ((m1 z = z ∧ (∀ x ∈ P, m1 x = x → x = z) ∧ (cov G m1').card = (cov G m1).card ∧ m1' y = y ∧
         (cov G m2').card = (cov G m2).card ∧ m2' z = z ∧
         (∀ w ∈ G, w ∉ P → m1' w = m1 w ∧ m2' w = m2 w)) ∨
        (m2 z = z ∧ z ≠ y ∧ (cov G m2').card = (cov G m2).card + 2 ∧
         (cov G m1').card + 2 = (cov G m1).card))) := by
  classical
  let s := altSeq m1 m2 y
  have hs_step_even : ∀ k, k % 2 = 0 → s (k + 1) = m1 (s k) := fun k hk => by
    simp only [s, altSeq, if_pos hk]
  have hs_step_odd : ∀ k, k % 2 = 1 → s (k + 1) = m2 (s k) := fun k hk => by
    have hne : k % 2 ≠ 0 := by omega
    simp only [s, altSeq, if_neg hne]
  have hs_mem : ∀ k, s k ∈ G := by
    intro k
    induction k with
    | zero => exact hyG
    | succ k ih =>
      by_cases hk : k % 2 = 0
      · rw [hs_step_even k hk]
        by_cases h : m1 (s k) = s k
        · rw [h]; exact ih
        · exact (hm1.2 (s k) h).2.1
      · have hk1 : k % 2 = 1 := by omega
        rw [hs_step_odd k hk1]
        by_cases h : m2 (s k) = s k
        · rw [h]; exact ih
        · exact (hm2.2 (s k) h).2.1
  have hs_inj : ∀ t, (∀ k < t, s (k + 1) ≠ s k) →
      ∀ i ≤ t, ∀ j ≤ t, i < j → s i ≠ s j := by
    intro t hne
    have hbyj : ∀ j ≤ t, ∀ i < j, s i ≠ s j := by
      intro j
      induction j using Nat.strong_induction_on with
      | _ j ih =>
        intro hjt i hij heq
        by_cases hi0 : i = 0
        · subst hi0
          have hj1 : 1 ≤ j := by omega
          by_cases hjp : (j - 1) % 2 = 0
          · have hsj : s j = m1 (s (j - 1)) := by
              have h1 : j = (j - 1) + 1 := by omega
              rw [h1]; exact hs_step_even (j - 1) hjp
            have h0 : s 0 = y := rfl
            rw [h0, hsj] at heq
            have hjm : s (j - 1) = m1 y := by
              have := congrArg m1 heq; rw [hm1.1] at this; exact this.symm
            have hs1 : s 1 = m1 y := hs_step_even 0 (by omega)
            rw [← hs1] at hjm
            by_cases hj1eq : j - 1 = 0
            · have : j = 1 := by omega
              subst this; exact hne 0 (by omega) heq.symm
            · have hjgt : 1 < j - 1 := by omega
              exact ih (j - 1) (by omega) (by omega) 1 hjgt hjm.symm
          · have hjp1 : (j - 1) % 2 = 1 := by omega
            have hsj : s j = m2 (s (j - 1)) := by
              have h1 : j = (j - 1) + 1 := by omega
              rw [h1]; exact hs_step_odd (j - 1) hjp1
            have h0 : s 0 = y := rfl
            rw [h0, hsj] at heq
            have hjm : s (j - 1) = y := by
              have := congrArg m2 heq; rw [hm2.1, hm2y] at this; exact this.symm
            have hjm_eq : s j = s (j - 1) := by rw [hsj, ← heq, hjm]
            exact hne (j - 1) (by omega) (by
              have h1 : (j - 1) + 1 = j := by omega
              rwa [h1])
        · have hi1 : 1 ≤ i := by omega
          have hj1 : 1 ≤ j := by omega
          by_cases hip : (i - 1) % 2 = 0 <;> by_cases hjp : (j - 1) % 2 = 0
          · have hsi : s i = m1 (s (i - 1)) := by
              have h1 : i = (i - 1) + 1 := by omega
              rw [h1]; exact hs_step_even (i - 1) hip
            have hsj : s j = m1 (s (j - 1)) := by
              have h1 : j = (j - 1) + 1 := by omega
              rw [h1]; exact hs_step_even (j - 1) hjp
            rw [hsi, hsj] at heq
            exact ih (j - 1) (by omega) (by omega) (i - 1) (by omega) (isMatch_inj hm1 heq)
          · have hjp1 : (j - 1) % 2 = 1 := by omega
            have hsi1 : s (i + 1) = m2 (s i) := hs_step_odd i (by omega)
            have hsj : s j = m2 (s (j - 1)) := by
              have h1 : j = (j - 1) + 1 := by omega
              rw [h1]; exact hs_step_odd (j - 1) hjp1
            have hnext : s (i + 1) = s (j - 1) := by rw [hsi1, heq, hsj, hm2.1]
            by_cases hlt : i + 1 < j - 1
            · exact ih (j - 1) (by omega) (by omega) (i + 1) hlt hnext
            · have : j = i + 1 := by omega
              subst this; exact hne i (by omega) heq.symm
          · have hip1 : (i - 1) % 2 = 1 := by omega
            have hsi1 : s (i + 1) = m1 (s i) := hs_step_even i (by omega)
            have hsj : s j = m1 (s (j - 1)) := by
              have h1 : j = (j - 1) + 1 := by omega
              rw [h1]; exact hs_step_even (j - 1) hjp
            have hnext : s (i + 1) = s (j - 1) := by rw [hsi1, heq, hsj, hm1.1]
            by_cases hlt : i + 1 < j - 1
            · exact ih (j - 1) (by omega) (by omega) (i + 1) hlt hnext
            · have : j = i + 1 := by omega
              subst this; exact hne i (by omega) heq.symm
          · have hip1 : (i - 1) % 2 = 1 := by omega
            have hjp1 : (j - 1) % 2 = 1 := by omega
            have hsi : s i = m2 (s (i - 1)) := by
              have h1 : i = (i - 1) + 1 := by omega
              rw [h1]; exact hs_step_odd (i - 1) hip1
            have hsj : s j = m2 (s (j - 1)) := by
              have h1 : j = (j - 1) + 1 := by omega
              rw [h1]; exact hs_step_odd (j - 1) hjp1
            rw [hsi, hsj] at heq
            exact ih (j - 1) (by omega) (by omega) (i - 1) (by omega) (isMatch_inj hm2 heq)
    exact fun i _ j hj hij => hbyj j hj i hij
  have hex_stop : ∃ t, s (t + 1) = s t := by
    by_contra hall; push Not at hall
    have hinj : Set.InjOn s (Finset.range (G.card + 1) : Set ℕ) := by
      intro i hi j hj heq
      have hi' : i ≤ G.card := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hj' : j ≤ G.card := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact hs_inj G.card (fun k _ => hall k) i hi' j hj' hlt heq
      · exact hs_inj G.card (fun k _ => hall k) j hj' i hi' hgt heq.symm
    have hcard : ((Finset.range (G.card + 1)).image s).card = G.card + 1 := by
      rw [Finset.card_image_of_injOn hinj, Finset.card_range]
    have hsub : (Finset.range (G.card + 1)).image s ⊆ G := by
      intro x hx; obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hx; exact hs_mem k
    have := Finset.card_le_card hsub; omega
  let t := Nat.find hex_stop
  have ht_eq : s (t + 1) = s t := Nat.find_spec hex_stop
  have ht_min : ∀ k < t, s (k + 1) ≠ s k := fun k hk => Nat.find_min hex_stop hk
  let P := (Finset.range (t + 1)).image s
  have hPsub : P ⊆ G := fun x hx => by obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hx; exact hs_mem k
  have hyP : y ∈ P := Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), rfl⟩
  have hzP : s t ∈ P := Finset.mem_image.mpr ⟨t, Finset.mem_range.mpr (by omega), rfl⟩
  have hPcl : ∀ x ∈ P, m1 x ∈ P ∧ m2 x ∈ P := by
    intro x hx
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx
    have hkt : k ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    constructor
    · by_cases hkp : k % 2 = 0
      · by_cases hkeq : k = t
        · rw [hkeq]
          have : m1 (s t) = s t := by rw [← hs_step_even t (hkeq ▸ hkp), ht_eq]
          rw [this]; exact hzP
        · rw [← hs_step_even k hkp]
          exact Finset.mem_image.mpr ⟨k + 1, Finset.mem_range.mpr (by omega), rfl⟩
      · have hkm : (k - 1) % 2 = 0 := by omega
        have h1 : s k = m1 (s (k - 1)) := by
          have hk1 : k = (k - 1) + 1 := by omega
          rw [hk1]; exact hs_step_even (k - 1) hkm
        rw [h1, hm1.1]
        exact Finset.mem_image.mpr ⟨k - 1, Finset.mem_range.mpr (by omega), rfl⟩
    · by_cases hk0 : k = 0
      · rw [hk0]; change m2 y ∈ P; rw [hm2y]; exact hyP
      · by_cases hkp : k % 2 = 1
        · by_cases hkeq : k = t
          · rw [hkeq]
            have : m2 (s t) = s t := by rw [← hs_step_odd t (hkeq ▸ hkp), ht_eq]
            rw [this]; exact hzP
          · rw [← hs_step_odd k hkp]
            exact Finset.mem_image.mpr ⟨k + 1, Finset.mem_range.mpr (by omega), rfl⟩
        · have hkm : (k - 1) % 2 = 1 := by omega
          have h1 : s k = m2 (s (k - 1)) := by
            have hk1 : k = (k - 1) + 1 := by omega
            rw [hk1]; exact hs_step_odd (k - 1) hkm
          rw [h1, hm2.1]
          exact Finset.mem_image.mpr ⟨k - 1, Finset.mem_range.mpr (by omega), rfl⟩
  let m1' := fun x => if x ∈ P then m2 x else m1 x
  let m2' := fun x => if x ∈ P then m1 x else m2 x
  have hcl_out : ∀ x, x ∉ P → m1 x ∉ P ∧ m2 x ∉ P := fun x hx =>
    ⟨fun h => hx (by have := (hPcl _ h).1; rwa [hm1.1] at this),
     fun h => hx (by have := (hPcl _ h).2; rwa [hm2.1] at this)⟩
  have hm1' : IsMatch G adj m1' := by
    refine ⟨fun x => ?_, fun x hx => ?_⟩
    · dsimp only [m1']
      by_cases hxP : x ∈ P
      · rw [if_pos hxP, if_pos (hPcl x hxP).2, hm2.1]
      · rw [if_neg hxP, if_neg (hcl_out x hxP).1, hm1.1]
    · dsimp only [m1'] at hx ⊢
      by_cases hxP : x ∈ P
      · rw [if_pos hxP] at hx ⊢; exact hm2.2 x hx
      · rw [if_neg hxP] at hx ⊢; exact hm1.2 x hx
  have hm2' : IsMatch G adj m2' := by
    refine ⟨fun x => ?_, fun x hx => ?_⟩
    · dsimp only [m2']
      by_cases hxP : x ∈ P
      · rw [if_pos hxP, if_pos (hPcl x hxP).1, hm1.1]
      · rw [if_neg hxP, if_neg (hcl_out x hxP).2, hm2.1]
    · dsimp only [m2'] at hx ⊢
      by_cases hxP : x ∈ P
      · rw [if_pos hxP] at hx ⊢; exact hm1.2 x hx
      · rw [if_neg hxP] at hx ⊢; exact hm2.2 x hx
  have hinjP : Set.InjOn s (Finset.range (t + 1) : Set ℕ) := by
    intro i hi j hj heq
    have hi' : i ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hj' : j ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hs_inj t ht_min i hi' j hj' hlt heq
    · exact hs_inj t ht_min j hj' i hi' hgt heq.symm
  have hPcard : P.card = t + 1 := by
    rw [Finset.card_image_of_injOn hinjP, Finset.card_range]
  have hm1_on_P : ∀ k ≤ t, m1 (s k) = s k ↔ (k = t ∧ t % 2 = 0) := by
    intro k hkt
    constructor
    · intro heq
      by_cases hkp : k % 2 = 0
      · by_cases hkeq : k = t
        · exact ⟨hkeq, hkeq ▸ hkp⟩
        · exfalso; exact ht_min k (by omega) (by rw [hs_step_even k hkp, heq])
      · exfalso
        have hkm : (k - 1) % 2 = 0 := by omega
        have hk1 : s k = m1 (s (k - 1)) := by
          have : k = (k - 1) + 1 := by omega
          rw [this]; exact hs_step_even (k - 1) hkm
        have hprev : s (k - 1) = s k := by
          have := congrArg m1 hk1; rw [hm1.1, heq] at this; exact this.symm
        exact ht_min (k - 1) (by omega) (by
          have : (k - 1) + 1 = k := by omega
          rw [this]; exact hprev.symm)
    · rintro ⟨hkt, hte⟩; rw [hkt, ← hs_step_even t hte, ht_eq]
  have hm2_on_P : ∀ k ≤ t, m2 (s k) = s k ↔ (k = 0 ∨ (k = t ∧ t % 2 = 1)) := by
    intro k hkt
    constructor
    · intro heq
      by_cases hk0 : k = 0
      · exact Or.inl hk0
      · right
        by_cases hkp : k % 2 = 1
        · by_cases hkeq : k = t
          · exact ⟨hkeq, hkeq ▸ hkp⟩
          · exfalso; exact ht_min k (by omega) (by rw [hs_step_odd k hkp, heq])
        · exfalso
          have hkm : (k - 1) % 2 = 1 := by omega
          have hk1 : s k = m2 (s (k - 1)) := by
            have : k = (k - 1) + 1 := by omega
            rw [this]; exact hs_step_odd (k - 1) hkm
          have hprev : s (k - 1) = s k := by
            have := congrArg m2 hk1; rw [hm2.1, heq] at this; exact this.symm
          exact ht_min (k - 1) (by omega) (by
            have : (k - 1) + 1 = k := by omega
            rw [this]; exact hprev.symm)
    · rintro (rfl | ⟨hkt, hto⟩)
      · exact hm2y
      · rw [hkt, ← hs_step_odd t hto, ht_eq]
  have hcov_split : ∀ m : α → α, (cov G m).card = (P.filter fun x => m x ≠ x).card + ((G \ P).filter fun x => m x ≠ x).card := by
    intro m
    have hdisj : Disjoint (P.filter fun x => m x ≠ x) ((G \ P).filter fun x => m x ≠ x) :=
      Finset.disjoint_filter_filter Finset.disjoint_sdiff
    rw [← Finset.card_union_of_disjoint hdisj]
    congr 1; ext x; simp only [cov, Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff]
    constructor
    · rintro ⟨hxG, hne⟩
      by_cases hxP : x ∈ P
      · exact Or.inl ⟨hxP, hne⟩
      · exact Or.inr ⟨⟨hxG, hxP⟩, hne⟩
    · rintro (⟨hxP, hne⟩ | ⟨⟨hxG, _⟩, hne⟩)
      · exact ⟨hPsub hxP, hne⟩
      · exact ⟨hxG, hne⟩
  have hout_m1' : ((G \ P).filter fun x => m1' x ≠ x) = ((G \ P).filter fun x => m1 x ≠ x) := by
    ext x; simp only [Finset.mem_filter, Finset.mem_sdiff, m1']
    constructor <;> rintro ⟨⟨hxG, hxNP⟩, hne⟩ <;> simp [hxG, hxNP] at hne ⊢ <;> exact hne
  have hout_m2' : ((G \ P).filter fun x => m2' x ≠ x) = ((G \ P).filter fun x => m2 x ≠ x) := by
    ext x; simp only [Finset.mem_filter, Finset.mem_sdiff, m2']
    constructor <;> rintro ⟨⟨hxG, hxNP⟩, hne⟩ <;> simp [hxG, hxNP] at hne ⊢ <;> exact hne
  have hin_m1' : (P.filter fun x => m1' x ≠ x) = (P.filter fun x => m2 x ≠ x) := by
    ext x; simp only [Finset.mem_filter, m1']
    constructor <;> rintro ⟨hxP, hne⟩ <;> simp [hxP] at hne ⊢ <;> exact hne
  have hin_m2' : (P.filter fun x => m2' x ≠ x) = (P.filter fun x => m1 x ≠ x) := by
    ext x; simp only [Finset.mem_filter, m2']
    constructor <;> rintro ⟨hxP, hne⟩ <;> simp [hxP] at hne ⊢ <;> exact hne
  refine ⟨P, s t, hPsub, hyP, hzP, hPcl, hm1', hm2', ?_⟩
  by_cases hte : t % 2 = 0
  · left
    have hm1z : m1 (s t) = s t := (hm1_on_P t le_rfl).mpr ⟨rfl, hte⟩
    have hm1P_eq : P.filter (fun x => m1 x ≠ x) = P.erase (s t) := by
      ext x; simp only [Finset.mem_filter, Finset.mem_erase]
      constructor
      · rintro ⟨hxP, hne⟩
        refine ⟨fun he => hne (he ▸ hm1z), hxP⟩
      · rintro ⟨hxne, hxP⟩
        refine ⟨hxP, fun he => ?_⟩
        obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hxP
        have ⟨hkt, _⟩ := (hm1_on_P k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))).mp he
        exact hxne (by rw [hkt])
    have hm2P_eq : P.filter (fun x => m2 x ≠ x) = P.erase y := by
      ext x; simp only [Finset.mem_filter, Finset.mem_erase]
      constructor
      · rintro ⟨hxP, hne⟩
        refine ⟨fun he => hne (he ▸ hm2y), hxP⟩
      · rintro ⟨hxne, hxP⟩
        refine ⟨hxP, fun he => ?_⟩
        obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hxP
        rcases (hm2_on_P k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))).mp he with rfl | ⟨_, hto⟩
        · exact hxne rfl
        · omega
    have hc1 : (P.filter fun x => m1 x ≠ x).card = t := by
      rw [hm1P_eq, Finset.card_erase_of_mem hzP, hPcard]; omega
    have hc2 : (P.filter fun x => m2 x ≠ x).card = t := by
      rw [hm2P_eq, Finset.card_erase_of_mem hyP, hPcard]; omega
    refine ⟨hm1z, ?_, ?_, ?_, ?_, ?_, fun w _ hwNP => ⟨by simp [hwNP], by simp [hwNP]⟩⟩
    · intro x hxP hmx
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hxP
      have ⟨hkt, _⟩ := (hm1_on_P k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))).mp hmx
      rw [hkt]
    · rw [hcov_split m1', hcov_split m1, hin_m1', hout_m1', hc1, hc2]
    · dsimp only [m1']; rw [if_pos hyP]; exact hm2y
    · rw [hcov_split m2', hcov_split m2, hin_m2', hout_m2', hc1, hc2]
    · dsimp only [m2']; rw [if_pos hzP]; exact hm1z
  · right
    have hto : t % 2 = 1 := by omega
    have hm2z : m2 (s t) = s t := (hm2_on_P t le_rfl).mpr (Or.inr ⟨rfl, hto⟩)
    have hzy : s t ≠ y := (hs_inj t ht_min 0 (by omega) t le_rfl (by omega)).symm
    have hm1P_eq : P.filter (fun x => m1 x ≠ x) = P := by
      ext x; simp only [Finset.mem_filter, and_iff_left_iff_imp]
      intro hxP he
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hxP
      have ⟨_, hte⟩ := (hm1_on_P k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))).mp he
      omega
    have hm2P_eq : P.filter (fun x => m2 x ≠ x) = (P.erase y).erase (s t) := by
      ext x; simp only [Finset.mem_filter, Finset.mem_erase]
      constructor
      · rintro ⟨hxP, hne⟩
        exact ⟨fun he => hne (he ▸ hm2z), fun he => hne (he ▸ hm2y), hxP⟩
      · rintro ⟨hxz, hxy, hxP⟩
        refine ⟨hxP, fun he => ?_⟩
        obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hxP
        rcases (hm2_on_P k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))).mp he with rfl | ⟨rfl, _⟩
        · exact hxy rfl
        · exact hxz rfl
    have hc1 : (P.filter fun x => m1 x ≠ x).card = t + 1 := by rw [hm1P_eq, hPcard]
    have hc2 : (P.filter fun x => m2 x ≠ x).card = t - 1 := by
      have hz' : s t ∈ P.erase y := Finset.mem_erase.mpr ⟨hzy, hzP⟩
      rw [hm2P_eq, Finset.card_erase_of_mem hz', Finset.card_erase_of_mem hyP, hPcard]; omega
    have ht1 : 1 ≤ t := by omega
    refine ⟨hm2z, hzy, ?_, ?_⟩
    · rw [hcov_split m2', hcov_split m2, hin_m2', hout_m2', hc1, hc2]; omega
    · rw [hcov_split m1', hcov_split m1, hin_m1', hout_m1', hc1, hc2]; omega

/-- Maximum covered-vertex count (`2 * ν(G)`) of a matching on `(G, adj)`. -/
noncomputable def maxCov (G : Finset α) (adj : α → α → Prop) : ℕ :=
  sSup {k : ℕ | ∃ m, IsMatch G adj m ∧ (cov G m).card = k}

lemma maxCov_le_card (G : Finset α) (adj : α → α → Prop) : maxCov G adj ≤ G.card := by
  apply csSup_le
  · exact ⟨0, id, isMatch_id G adj, by simp [cov]⟩
  · rintro k ⟨m, _, rfl⟩; exact Finset.card_filter_le _ _

lemma le_maxCov {G : Finset α} {adj : α → α → Prop} {m : α → α} (hm : IsMatch G adj m) :
    (cov G m).card ≤ maxCov G adj := by
  apply le_csSup
  · exact ⟨G.card, fun k ⟨_, _, hk⟩ => hk ▸ Finset.card_filter_le _ _⟩
  · exact ⟨m, hm, rfl⟩

lemma exists_maxMatch (G : Finset α) (adj : α → α → Prop) :
    ∃ m, IsMatch G adj m ∧ (cov G m).card = maxCov G adj := by
  have hne : {k : ℕ | ∃ m, IsMatch G adj m ∧ (cov G m).card = k}.Nonempty :=
    ⟨0, id, isMatch_id G adj, by simp [cov]⟩
  have hbdd : BddAbove {k : ℕ | ∃ m, IsMatch G adj m ∧ (cov G m).card = k} :=
    ⟨G.card, fun k ⟨_, _, hk⟩ => hk ▸ Finset.card_filter_le _ _⟩
  exact Nat.sSup_mem hne hbdd

/-- The Gallai-Edmonds sets `D(G)`, `A(G)`, `C(G)`. -/
noncomputable def geD (G : Finset α) (adj : α → α → Prop) : Finset α :=
  G.filter fun v => ∃ m, IsMatch G adj m ∧ (cov G m).card = maxCov G adj ∧ m v = v

noncomputable def geA (G : Finset α) (adj : α → α → Prop) : Finset α :=
  (G \ geD G adj).filter fun a => ∃ y ∈ geD G adj, adj a y

noncomputable def geC (G : Finset α) (adj : α → α → Prop) : Finset α :=
  (G \ geD G adj) \ geA G adj

lemma maxCov_erase_of_not_mem_geD {G : Finset α} {adj : α → α → Prop}
    {a : α} (haG : a ∈ G) (haND : a ∉ geD G adj) :
    maxCov (G.erase a) adj + 2 = maxCov G adj := by
  obtain ⟨m, hm, hmcard⟩ := exists_maxMatch G adj
  have hma : m a ≠ a := fun h => haND (Finset.mem_filter.mpr ⟨haG, m, hm, hmcard, h⟩)
  obtain ⟨hm', hcov', _⟩ := isMatch_erase_edge hm (a := a)
  have hle1 : maxCov G adj - 2 ≤ maxCov (G.erase a) adj := by
    have h1 := le_maxCov hm'
    rw [hcov' hma] at h1
    have hma_in : m a ∈ (cov G m).erase a :=
      Finset.mem_erase.mpr ⟨hma, (isMatch_mem_cov_iff hm).mpr (by rw [hm.1]; exact hma.symm)⟩
    have ha_in : a ∈ cov G m := (isMatch_mem_cov_iff hm).mpr hma
    have h2 := Finset.card_erase_add_one hma_in
    have h3 := Finset.card_erase_add_one ha_in
    omega
  have hle2 : maxCov (G.erase a) adj + 2 ≤ maxCov G adj := by
    obtain ⟨m0, hm0, hm0card⟩ := exists_maxMatch (G.erase a) adj
    have hm0G : IsMatch G adj m0 :=
      ⟨hm0.1, fun x hx => let ⟨h1, h2, h3⟩ := hm0.2 x hx; ⟨Finset.mem_of_mem_erase h1, Finset.mem_of_mem_erase h2, h3⟩⟩
    have hm0a : m0 a = a := by
      by_contra hne
      exact (Finset.mem_erase.mp (hm0.2 a hne).1).1 rfl
    have hcov_eq : cov G m0 = cov (G.erase a) m0 := by
      ext x; simp only [cov, Finset.mem_filter, Finset.mem_erase]
      constructor
      · rintro ⟨hxG, hne⟩
        exact ⟨⟨fun he => hne (he ▸ hm0a), hxG⟩, hne⟩
      · rintro ⟨⟨_, hxG⟩, hne⟩; exact ⟨hxG, hne⟩
    have hlt : (cov G m0).card < maxCov G adj := by
      have hle := le_maxCov hm0G
      rcases lt_or_eq_of_le hle with h | heq
      · exact h
      · exfalso; exact haND (Finset.mem_filter.mpr ⟨haG, m0, hm0G, heq, hm0a⟩)
    have hev1 := cov_card_even hm0G
    have hev2 := cov_card_even hm
    rw [hcov_eq, hm0card] at hlt hev1
    rw [hmcard] at hev2
    rcases hev1 with ⟨r1, hr1⟩; rcases hev2 with ⟨r2, hr2⟩; omega
  have hge2 : 2 ≤ maxCov G adj := by
    have ha_in : a ∈ cov G m := (isMatch_mem_cov_iff hm).mpr hma
    have hma_in : m a ∈ (cov G m).erase a :=
      Finset.mem_erase.mpr ⟨hma, (isMatch_mem_cov_iff hm).mpr (by rw [hm.1]; exact hma.symm)⟩
    have h2 := Finset.card_erase_add_one hma_in
    have h3 := Finset.card_erase_add_one ha_in
    omega
  omega

/-- **Lovász's 1975 Stability Lemma**: deleting any vertex `a ∈ A(G)` preserves `D(G)`! -/
lemma lovasz_stability {G : Finset α} {adj : α → α → Prop}
    (hadj_symm : ∀ x y, adj x y → adj y x)
    {a : α} (haA : a ∈ geA G adj) :
    geD (G.erase a) adj = geD G adj ∧
    geA (G.erase a) adj = (geA G adj).erase a ∧
    geC (G.erase a) adj = geC G adj ∧
    maxCov (G.erase a) adj + 2 = maxCov G adj := by
  obtain ⟨haG_ND, y, hyD, hay⟩ := Finset.mem_filter.mp haA
  obtain ⟨haG, haND⟩ := Finset.mem_sdiff.mp haG_ND
  have hmc : maxCov (G.erase a) adj + 2 = maxCov G adj := maxCov_erase_of_not_mem_geD haG haND
  have hDeq : geD (G.erase a) adj = geD G adj := by
    ext x
    constructor
    · intro hx
      obtain ⟨hxG', m1, hm1, hm1c, hm1x⟩ := Finset.mem_filter.mp hx
      obtain ⟨hxa, hxG⟩ := Finset.mem_erase.mp hxG'
      by_contra hxND
      have hm1G : IsMatch G adj m1 :=
        ⟨hm1.1, fun u hu => let ⟨h1, h2, h3⟩ := hm1.2 u hu; ⟨Finset.mem_of_mem_erase h1, Finset.mem_of_mem_erase h2, h3⟩⟩
      have hm1a : m1 a = a := by
        by_contra hne; exact (Finset.mem_erase.mp (hm1.2 a hne).1).1 rfl
      have hcov1 : cov G m1 = cov (G.erase a) m1 := by
        ext u; simp only [cov, Finset.mem_filter, Finset.mem_erase]
        constructor
        · rintro ⟨huG, hne⟩; exact ⟨⟨fun he => hne (he ▸ hm1a), huG⟩, hne⟩
        · rintro ⟨⟨_, huG⟩, hne⟩; exact ⟨huG, hne⟩
      have hm1G_card : (cov G m1).card + 2 = maxCov G adj := by rw [hcov1, hm1c]; exact hmc
      obtain ⟨hyG, m2, hm2, hm2c, hm2y⟩ := Finset.mem_filter.mp hyD
      obtain ⟨P, z, hPG, hyP, hzP, _, hm1', hm2', hres⟩ := alt_path_swap hm1G hm2 hyG hm2y
      rcases hres with ⟨hm1z, _, hm1'c, hm1'y, hm2'c, hm2'z, hout⟩ | ⟨_, _, hm2'c, _⟩
      · by_cases hzx : z = x
        · subst hzx
          exact hxND (Finset.mem_filter.mpr ⟨hxG, _, hm2', hm2'c.trans hm2c, hm2'z⟩)
        · by_cases hza : z = a
          · subst hza
            exact haND (Finset.mem_filter.mpr ⟨haG, _, hm2', hm2'c.trans hm2c, hm2'z⟩)
          · have haNP : a ∉ P := by
              intro haP
              have hm2a : m2 a ≠ a := fun h => haND (Finset.mem_filter.mpr ⟨haG, m2, hm2, hm2c, h⟩)
              -- If a ∈ P, then m1' a = m2 a ≠ a, yet m1 a = a so a must be the unique m1-fixed point z of P!
              --Wait: let's prove `∀ u ∈ P, m1 u = u → u = z` directly from `hm2'z`!
              -- Even simpler: if a ∈ P, m2' a = m1 a = a, contradicting a ∉ D(G) since m2' is a max matching!
              have hm2'a : (if a ∈ P then m1 a else m2 a) = a := by rw [if_pos haP, hm1a]
              exact haND (Finset.mem_filter.mpr ⟨haG, _, hm2', hm2'c.trans hm2c, hm2'a⟩)
            have hxNP : x ∉ P := by
              intro hxP
              have hm2'x : (if x ∈ P then m1 x else m2 x) = x := by rw [if_pos hxP, hm1x]
              exact hxND (Finset.mem_filter.mpr ⟨hxG, _, hm2', hm2'c.trans hm2c, hm2'x⟩)
            have hm1'a : (if a ∈ P then m2 a else m1 a) = a := by rw [if_neg haNP, hm1a]
            have hm1'x : (if x ∈ P then m2 x else m1 x) = x := by rw [if_neg hxNP, hm1x]
            have hya : a ≠ y := fun h => haND (h ▸ hyD)
            obtain ⟨hm1'', hcov''⟩ := isMatch_swap_pair hadj_symm hm1' haG hyG hya hm1'a hm1'y hay
            have haNC : a ∉ cov G (fun u => if u ∈ P then m2 u else m1 u) := by
              rw [isMatch_mem_cov_iff hm1']; push Not; exact hm1'a
            have hyNC : y ∉ cov G (fun u => if u ∈ P then m2 u else m1 u) := by
              rw [isMatch_mem_cov_iff hm1']; push Not; exact hm1'y
            have hcard'' : (cov G (fun u => if u = a then y else if u = y then a else
                if u ∈ P then m2 u else m1 u)).card = maxCov G adj := by
              rw [hcov'', Finset.card_insert_of_notMem (by simp [hya, haNC]),
                  Finset.card_insert_of_notMem hyNC, hm1'c]
              exact hm1G_card
            have hxy : x ≠ y := fun h => hxND (h ▸ hyD)
            have hm1''x : (if x = a then y else if x = y then a else
                if x ∈ P then m2 x else m1 x) = x := by
              rw [if_neg hxa, if_neg hxy]; exact hm1'x
            exact hxND (Finset.mem_filter.mpr ⟨hxG, _, hm1'', hcard'', hm1''x⟩)
      · have hle := le_maxCov hm2'
        omega
    · intro hx
      obtain ⟨hxG, m, hm, hmc, hmx⟩ := Finset.mem_filter.mp hx
      have hxa : x ≠ a := fun h => haND (h ▸ hx)
      have hma : m a ≠ a := fun h => haND (Finset.mem_filter.mpr ⟨haG, m, hm, hmc, h⟩)
      obtain ⟨hm', hcov', _⟩ := isMatch_erase_edge hm (a := a)
      have hm'c : (cov (G.erase a) (fun x => if x = a ∨ x = m a then x else m x)).card = maxCov (G.erase a) adj := by
        rw [hcov' hma]
        have ha_in : a ∈ cov G m := (isMatch_mem_cov_iff hm).mpr hma
        have hma_in : m a ∈ (cov G m).erase a :=
          Finset.mem_erase.mpr ⟨hma, (isMatch_mem_cov_iff hm).mpr (by rw [hm.1]; exact hma.symm)⟩
        have h2 := Finset.card_erase_add_one hma_in
        have h3 := Finset.card_erase_add_one ha_in
        omega
      have hm'x : (if x = a ∨ x = m a then x else m x) = x := by
        by_cases h : x = a ∨ x = m a
        · rw [if_pos h]
        · rw [if_neg h, hmx]
      exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hxa, hxG⟩, _, hm', hm'c, hm'x⟩
  have hAeq : geA (G.erase a) adj = (geA G adj).erase a := by
    ext x; simp only [geA, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_erase, hDeq]
    tauto
  have hCeq : geC (G.erase a) adj = geC G adj := by
    ext x; simp only [geC, Finset.mem_sdiff, Finset.mem_erase, hDeq, hAeq]
    constructor
    · rintro ⟨⟨⟨hxa, hxG⟩, hxND⟩, hxNA⟩
      exact ⟨⟨hxG, hxND⟩, fun h => hxNA ⟨hxa, h⟩⟩
    · rintro ⟨⟨hxG, hxND⟩, hxNA⟩
      refine ⟨⟨⟨fun he => hxNA (he ▸ haA), hxG⟩, hxND⟩, fun ⟨_, h⟩ => hxNA h⟩
  exact ⟨hDeq, hAeq, hCeq, hmc⟩

end Matchings

section GallaiEdmonds

variable {α : Type*} [DecidableEq α]

noncomputable def reachAdj (G : Finset α) (adj : α → α → Prop) (S : Finset α) : ℕ → Finset α
  | 0 => S
  | k + 1 =>
    let R := reachAdj G adj S k
    R ∪ G.filter fun u => ∃ v ∈ R, adj u v

lemma reachAdj_mono (G : Finset α) (adj : α → α → Prop) (S : Finset α) {i j : ℕ} (h : i ≤ j) :
    reachAdj G adj S i ⊆ reachAdj G adj S j := by
  induction h with
  | refl => exact Subset.rfl
  | step _ ih => exact ih.trans Finset.subset_union_left

lemma reachAdj_subset {G S : Finset α} {adj : α → α → Prop} (hSG : S ⊆ G) :
    ∀ k, reachAdj G adj S k ⊆ G
  | 0 => hSG
  | k + 1 => Finset.union_subset (reachAdj_subset hSG k) (Finset.filter_subset _ _)

lemma reachAdj_step_mem {G S : Finset α} {adj : α → α → Prop} {k : ℕ} {u v : α}
    (hu : u ∈ G) (hv : v ∈ reachAdj G adj S k) (huv : adj u v) :
    u ∈ reachAdj G adj S (k + 1) :=
  Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hu, v, hv, huv⟩)

lemma reachAdj_fixpoint {G S : Finset α} {adj : α → α → Prop} (hSG : S ⊆ G) :
    reachAdj G adj S (G.card + 1) = reachAdj G adj S G.card := by
  have hex : ∃ k ≤ G.card, reachAdj G adj S (k + 1) = reachAdj G adj S k := by
    by_contra hall; push Not at hall
    have hlt : ∀ k ≤ G.card + 1, k ≤ (reachAdj G adj S k).card := by
      intro k
      induction k with
      | zero => intro _; exact Nat.zero_le _
      | succ k ih =>
        intro hk
        have hsub : reachAdj G adj S k ⊆ reachAdj G adj S (k + 1) := Finset.subset_union_left
        have hne : reachAdj G adj S k ≠ reachAdj G adj S (k + 1) := (hall k (by omega)).symm
        have hss : reachAdj G adj S k ⊂ reachAdj G adj S (k + 1) := Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩
        have hcard := Finset.card_lt_card hss
        have hih := ih (by omega); omega
    have h1 := hlt (G.card + 1) le_rfl
    have h2 := Finset.card_le_card (reachAdj_subset (adj := adj) hSG (G.card + 1))
    omega
  obtain ⟨k, hk, hfix⟩ := hex
  have hconst : ∀ t, reachAdj G adj S (k + t) = reachAdj G adj S k := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih =>
      have h1 : reachAdj G adj S (k + (t + 1)) =
          reachAdj G adj S (k + t) ∪ G.filter fun u => ∃ v ∈ reachAdj G adj S (k + t), adj u v := rfl
      rw [h1, ih]; exact hfix
  have h1 : G.card + 1 = k + (G.card + 1 - k) := by omega
  have h2 : G.card = k + (G.card - k) := by omega
  rw [h1, h2, hconst, hconst]

noncomputable def compOf (G : Finset α) (adj : α → α → Prop) (r : α) : Finset α :=
  reachAdj G adj {r} G.card

noncomputable def comps (G : Finset α) (adj : α → α → Prop) : Finset (Finset α) :=
  G.image (compOf G adj)

lemma mem_compOf_self {G : Finset α} {adj : α → α → Prop} {r : α} :
    r ∈ compOf G adj r :=
  reachAdj_mono G adj {r} (Nat.zero_le _) (Finset.mem_singleton_self r)

lemma compOf_subset {G : Finset α} {adj : α → α → Prop} {r : α} (hr : r ∈ G) :
    compOf G adj r ⊆ G :=
  reachAdj_subset (Finset.singleton_subset_iff.mpr hr) G.card

lemma compOf_closed {G : Finset α} {adj : α → α → Prop} {r : α} (hr : r ∈ G)
    {u v : α} (hu : u ∈ compOf G adj r) (hv : v ∈ G) (hvu : adj v u) :
    v ∈ compOf G adj r := by
  have h1 : v ∈ reachAdj G adj {r} (G.card + 1) := reachAdj_step_mem hv hu hvu
  rwa [reachAdj_fixpoint (Finset.singleton_subset_iff.mpr hr)] at h1

lemma reachAdj_trans {G : Finset α} {adj : α → α → Prop}
    {r u v : α} (hu : u ∈ reachAdj G adj {r} k) (hv : v ∈ reachAdj G adj {u} j) :
    v ∈ reachAdj G adj {r} (k + j) := by
  induction j generalizing v with
  | zero =>
    have hvu : v = u := Finset.mem_singleton.mp hv
    subst hvu; simpa using hu
  | succ j ih =>
    rcases Finset.mem_union.mp hv with h1 | h2
    · exact reachAdj_mono G adj {r} (by omega) (ih h1)
    · obtain ⟨hvG, w, hw, hvw⟩ := Finset.mem_filter.mp h2
      have hw' : w ∈ reachAdj G adj {r} (k + j) := ih hw
      have : k + (j + 1) = (k + j) + 1 := by omega
      rw [this]; exact reachAdj_step_mem hvG hw' hvw

lemma reachAdj_symm {G : Finset α} {adj : α → α → Prop}
    (hadj_symm : ∀ x y, adj x y → adj y x)
    {r u : α} (hr : r ∈ G) (hu : u ∈ reachAdj G adj {r} k) :
    r ∈ reachAdj G adj {u} k := by
  induction k generalizing u with
  | zero =>
    have h : u = r := Finset.mem_singleton.mp hu
    subst h; exact Finset.mem_singleton_self _
  | succ k ih =>
    rcases Finset.mem_union.mp hu with h1 | h2
    · exact reachAdj_mono G adj {u} (by omega) (ih h1)
    · obtain ⟨huG, w, hw, huw⟩ := Finset.mem_filter.mp h2
      have h1 : w ∈ reachAdj G adj {u} 1 :=
        reachAdj_step_mem (reachAdj_subset (Finset.singleton_subset_iff.mpr hr) k hw)
          (Finset.mem_singleton_self u) (hadj_symm u w huw)
      have h2 := ih hw
      have h3 := reachAdj_trans h1 h2
      have heq : 1 + k = k + 1 := by omega
      rwa [heq] at h3

lemma compOf_eq_of_mem {G : Finset α} {adj : α → α → Prop}
    (hadj_symm : ∀ x y, adj x y → adj y x)
    {r u : α} (hr : r ∈ G) (hu : u ∈ compOf G adj r) :
    compOf G adj u = compOf G adj r := by
  have huG : u ∈ G := compOf_subset hr hu
  have hfix : ∀ a ∈ G, ∀ t, reachAdj G adj {a} (G.card + t) = compOf G adj a := by
    intro a ha t
    induction t with
    | zero => rfl
    | succ t ih =>
      have h1 : reachAdj G adj {a} (G.card + (t + 1)) =
          reachAdj G adj {a} (G.card + t) ∪ G.filter fun x => ∃ y ∈ reachAdj G adj {a} (G.card + t), adj x y := rfl
      rw [h1, ih]; exact reachAdj_fixpoint (Finset.singleton_subset_iff.mpr ha)
  ext x
  constructor
  · intro hx
    have h1 := reachAdj_trans hu hx
    rwa [hfix r hr G.card] at h1
  · intro hx
    have hr_in : r ∈ compOf G adj u := reachAdj_symm hadj_symm hr hu
    have h1 := reachAdj_trans hr_in hx
    rwa [hfix u huG G.card] at h1

lemma comps_partition {G : Finset α} {adj : α → α → Prop}
    (hadj_symm : ∀ x y, adj x y → adj y x) :
    (∀ K ∈ comps G adj, K ⊆ G ∧ K.Nonempty ∧ ∀ x ∈ K, ∀ y ∈ G \ K, ¬ adj x y) ∧
    (∀ K1 ∈ comps G adj, ∀ K2 ∈ comps G adj, K1 ≠ K2 → Disjoint K1 K2) ∧
    (comps G adj).biUnion id = G ∧
    ∑ K ∈ comps G adj, K.card = G.card := by
  have h1 : ∀ K ∈ comps G adj, K ⊆ G ∧ K.Nonempty ∧ ∀ x ∈ K, ∀ y ∈ G \ K, ¬ adj x y := by
    intro K hK
    obtain ⟨r, hrG, rfl⟩ := Finset.mem_image.mp hK
    refine ⟨compOf_subset hrG, ⟨r, mem_compOf_self⟩, fun x hx y hy hxy => ?_⟩
    obtain ⟨hyG, hyNK⟩ := Finset.mem_sdiff.mp hy
    exact hyNK (compOf_closed hrG hx hyG (hadj_symm x y hxy))
  have h2 : ∀ K1 ∈ comps G adj, ∀ K2 ∈ comps G adj, K1 ≠ K2 → Disjoint K1 K2 := by
    intro K1 hK1 K2 hK2 hne
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    obtain ⟨r1, hr1, rfl⟩ := Finset.mem_image.mp hK1
    obtain ⟨r2, hr2, rfl⟩ := Finset.mem_image.mp hK2
    exact hne ((compOf_eq_of_mem hadj_symm hr1 hx1).symm.trans (compOf_eq_of_mem hadj_symm hr2 hx2))
  have h3 : (comps G adj).biUnion id = G := by
    ext x; simp only [Finset.mem_biUnion, id_eq]
    constructor
    · rintro ⟨K, hK, hxK⟩; exact (h1 K hK).1 hxK
    · intro hxG; exact ⟨compOf G adj x, Finset.mem_image.mpr ⟨x, hxG, rfl⟩, mem_compOf_self⟩
  have h4 : ∑ K ∈ comps G adj, K.card = G.card := by
    conv_rhs => rw [← h3]
    rw [Finset.card_biUnion (t := id) (fun K1 hK1 K2 hK2 hne => h2 K1 hK1 K2 hK2 hne)]
    rfl
  exact ⟨h1, h2, h3, h4⟩

/-- Matching on a disjoint union `G = G1 ∪ G2` with no cross edges splits cleanly. -/
lemma maxCov_union_sep {G G1 G2 : Finset α} {adj : α → α → Prop}
    (hsub1 : G1 ⊆ G) (hsub2 : G2 ⊆ G) (hdisj : Disjoint G1 G2) (hun : G1 ∪ G2 = G)
    (hsep : ∀ x ∈ G1, ∀ y ∈ G2, ¬ adj x y) :
    maxCov G adj = maxCov G1 adj + maxCov G2 adj ∧
    (∀ m, IsMatch G adj m → (cov G m).card = maxCov G adj →
      (∃ m1, IsMatch G1 adj m1 ∧ (cov G1 m1).card = maxCov G1 adj ∧ ∀ x ∈ G1, m1 x = m x) ∧
      (∃ m2, IsMatch G2 adj m2 ∧ (cov G2 m2).card = maxCov G2 adj ∧ ∀ x ∈ G2, m2 x = m x)) := by
  have hcl : ∀ m, IsMatch G adj m → ∀ x ∈ G1, m x ≠ x → m x ∈ G1 := by
    intro m hm x hx1 hne
    have hmxG : m x ∈ G := (hm.2 x hne).2.1
    rw [← hun] at hmxG
    rcases Finset.mem_union.mp hmxG with h | h2
    · exact h
    · exfalso; exact hsep x hx1 (m x) h2 (hm.2 x hne).2.2
  have hcl2 : ∀ m, IsMatch G adj m → ∀ x ∈ G2, m x ≠ x → m x ∈ G2 := by
    intro m hm x hx2 hne
    have hmxG : m x ∈ G := (hm.2 x hne).2.1
    rw [← hun] at hmxG
    rcases Finset.mem_union.mp hmxG with h1 | h
    · exfalso
      have hm_back : m (m x) = x := hm.1 x
      have hmxne : m (m x) ≠ m x := by rw [hm_back]; exact hne.symm
      exact hsep (m x) h1 x hx2 (by have h := (hm.2 (m x) hmxne).2.2; rwa [hm_back] at h)
    · exact h
  have hrestrict : ∀ m, IsMatch G adj m →
      let m1 := fun x => if x ∈ G1 then m x else x
      let m2 := fun x => if x ∈ G2 then m x else x
      IsMatch G1 adj m1 ∧ IsMatch G2 adj m2 ∧
      (cov G m).card = (cov G1 m1).card + (cov G2 m2).card := by
    intro m hm
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
    · intro x; dsimp only
      by_cases hx : x ∈ G1
      · rw [if_pos hx]
        by_cases hne : m x = x
        · rw [hne, if_pos hx, hne]
        · rw [if_pos (hcl m hm x hx hne), hm.1]
      · rw [if_neg hx, if_neg hx]
    · intro x hx; dsimp only at hx ⊢
      by_cases hx1 : x ∈ G1
      · rw [if_pos hx1] at hx ⊢; exact ⟨hx1, hcl m hm x hx1 hx, (hm.2 x hx).2.2⟩
      · rw [if_neg hx1] at hx; exact (hx rfl).elim
    · intro x; dsimp only
      by_cases hx : x ∈ G2
      · rw [if_pos hx]
        by_cases hne : m x = x
        · rw [hne, if_pos hx, hne]
        · rw [if_pos (hcl2 m hm x hx hne), hm.1]
      · rw [if_neg hx, if_neg hx]
    · intro x hx; dsimp only at hx ⊢
      by_cases hx2 : x ∈ G2
      · rw [if_pos hx2] at hx ⊢; exact ⟨hx2, hcl2 m hm x hx2 hx, (hm.2 x hx).2.2⟩
      · rw [if_neg hx2] at hx; exact (hx rfl).elim
    · have hc1 : cov G1 (fun x => if x ∈ G1 then m x else x) = G1.filter fun x => m x ≠ x := by
        ext x; simp only [cov, Finset.mem_filter]; constructor <;> rintro ⟨hx, h⟩ <;> simp [hx] at h ⊢ <;> exact h
      have hc2 : cov G2 (fun x => if x ∈ G2 then m x else x) = G2.filter fun x => m x ≠ x := by
        ext x; simp only [cov, Finset.mem_filter]; constructor <;> rintro ⟨hx, h⟩ <;> simp [hx] at h ⊢ <;> exact h
      rw [hc1, hc2, ← Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj)]
      congr 1; ext x; simp only [cov, Finset.mem_union, Finset.mem_filter, ← hun]
      tauto
  have hle1 : maxCov G adj ≤ maxCov G1 adj + maxCov G2 adj := by
    obtain ⟨m, hm, hmc⟩ := exists_maxMatch G adj
    obtain ⟨hm1, hm2, hadd⟩ := hrestrict m hm
    rw [← hmc, hadd]; exact Nat.add_le_add (le_maxCov hm1) (le_maxCov hm2)
  have hle2 : maxCov G1 adj + maxCov G2 adj ≤ maxCov G adj := by
    obtain ⟨m1, hm1, hm1c⟩ := exists_maxMatch G1 adj
    obtain ⟨m2, hm2, hm2c⟩ := exists_maxMatch G2 adj
    let m := fun x => if x ∈ G1 then m1 x else if x ∈ G2 then m2 x else x
    have hm : IsMatch G adj m := by
      refine ⟨fun x => ?_, fun x hx => ?_⟩
      · dsimp only [m]
        by_cases hx1 : x ∈ G1
        · rw [if_pos hx1]
          by_cases hne : m1 x = x
          · rw [hne, if_pos hx1, hne]
          · rw [if_pos (hm1.2 x hne).2.1, hm1.1]
        · rw [if_neg hx1]
          by_cases hx2 : x ∈ G2
          · rw [if_pos hx2]
            by_cases hne : m2 x = x
            · rw [hne, if_neg hx1, if_pos hx2, hne]
            · have hm2G2 : m2 x ∈ G2 := (hm2.2 x hne).2.1
              have hm2N1 : m2 x ∉ G1 := fun h => Finset.disjoint_left.mp hdisj h hm2G2
              rw [if_neg hm2N1, if_pos hm2G2, hm2.1]
          · rw [if_neg hx2, if_neg hx1, if_neg hx2]
      · dsimp only [m] at hx ⊢
        by_cases hx1 : x ∈ G1
        · rw [if_pos hx1] at hx ⊢
          obtain ⟨h1, h2, h3⟩ := hm1.2 x hx; exact ⟨hsub1 h1, hsub1 h2, h3⟩
        · rw [if_neg hx1] at hx ⊢
          by_cases hx2 : x ∈ G2
          · rw [if_pos hx2] at hx ⊢
            obtain ⟨h1, h2, h3⟩ := hm2.2 x hx; exact ⟨hsub2 h1, hsub2 h2, h3⟩
          · rw [if_neg hx2] at hx; exact (hx rfl).elim
    have hcov_eq : (cov G m).card = (cov G1 m1).card + (cov G2 m2).card := by
      have h1 : cov G m = cov G1 m1 ∪ cov G2 m2 := by
        ext x; simp only [cov, Finset.mem_filter, Finset.mem_union, ← hun, m]
        constructor
        · rintro ⟨hx1 | hx2, hne⟩
          · rw [if_pos hx1] at hne; exact Or.inl ⟨hx1, hne⟩
          · have hxN1 : x ∉ G1 := fun h => Finset.disjoint_left.mp hdisj h hx2
            rw [if_neg hxN1, if_pos hx2] at hne; exact Or.inr ⟨hx2, hne⟩
        · rintro (⟨hx1, hne⟩ | ⟨hx2, hne⟩)
          · exact ⟨Or.inl hx1, by rw [if_pos hx1]; exact hne⟩
          · have hxN1 : x ∉ G1 := fun h => Finset.disjoint_left.mp hdisj h hx2
            exact ⟨Or.inr hx2, by rw [if_neg hxN1, if_pos hx2]; exact hne⟩
      rw [h1]; exact Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj)
    have := le_maxCov hm; omega
  have heq : maxCov G adj = maxCov G1 adj + maxCov G2 adj := by omega
  refine ⟨heq, fun m hm hmc => ?_⟩
  obtain ⟨hm1, hm2, hadd⟩ := hrestrict m hm
  have h1 := le_maxCov hm1
  have h2 := le_maxCov hm2
  refine ⟨⟨_, hm1, by omega, fun x hx => by simp [hx]⟩, ⟨_, hm2, by omega, fun x hx => by simp [hx]⟩⟩

/-- In a connected graph `K` where EVERY vertex lies in `D(K)`, every max matching misses EXACTLY 1 vertex
(`maxCov K adj + 1 = K.card`, so `K.card` is odd!). -/
lemma factor_critical_of_all_geD {K : Finset α} {adj : α → α → Prop}
    (hadj_symm : ∀ x y, adj x y → adj y x)
    (hKne : K.Nonempty) (hKconn : ∀ u ∈ K, ∀ v ∈ K, v ∈ compOf K adj u)
    (hallD : ∀ v ∈ K, v ∈ geD K adj) :
    maxCov K adj + 1 = K.card := by
  obtain ⟨r, hrK⟩ := hKne
  have hle1 : maxCov K adj + 1 ≤ K.card := by
    obtain ⟨_, m, hm, hmc, hmr⟩ := Finset.mem_filter.mp (hallD r hrK)
    have hrNC : r ∉ cov K m := by rw [isMatch_mem_cov_iff hm]; push Not; exact hmr
    have hsub : cov K m ⊆ K.erase r := fun x hx =>
      Finset.mem_erase.mpr ⟨fun he => hrNC (he ▸ hx), (Finset.mem_filter.mp hx).1⟩
    have := Finset.card_le_card hsub
    have := Finset.card_erase_add_one hrK
    omega
  by_contra hne
  have hlt : maxCov K adj + 2 ≤ K.card := by omega
  -- If maxCov + 2 <= K.card, every max matching misses >= 2 distinct vertices u, v in K.
  -- Choose (d, m, u, v) minimizing the BFS distance d with v ∈ reachAdj K adj {u} d!
  have hex_pair : ∃ d : ℕ, ∃ m u v, IsMatch K adj m ∧ (cov K m).card = maxCov K adj ∧
      u ∈ K ∧ v ∈ K ∧ u ≠ v ∧ m u = u ∧ m v = v ∧ v ∈ reachAdj K adj {u} d := by
    obtain ⟨m, hm, hmc⟩ := exists_maxMatch K adj
    have hunc : 2 ≤ (K \ cov K m).card := by
      have hsub : cov K m ⊆ K := Finset.filter_subset _ _
      have := Finset.card_sdiff_add_card_eq_card hsub
      omega
    obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp (by omega : 1 < (K \ cov K m).card)
    obtain ⟨huK, huNC⟩ := Finset.mem_sdiff.mp hu
    obtain ⟨hvK, hvNC⟩ := Finset.mem_sdiff.mp hv
    have hmu : m u = u := by by_contra h; exact huNC ((isMatch_mem_cov_iff hm).mpr h)
    have hmv : m v = v := by by_contra h; exact hvNC ((isMatch_mem_cov_iff hm).mpr h)
    exact ⟨K.card, m, u, v, hm, hmc, huK, hvK, huv, hmu, hmv, hKconn u huK v hvK⟩
  let d := Nat.find hex_pair
  obtain ⟨m, u, v, hm, hmc, huK, hvK, huv, hmu, hmv, hv_reach⟩ := Nat.find_spec hex_pair
  have hd_min : ∀ d' < d, ¬ ∃ m' u' v', IsMatch K adj m' ∧ (cov K m').card = maxCov K adj ∧
      u' ∈ K ∧ v' ∈ K ∧ u' ≠ v' ∧ m' u' = u' ∧ m' v' = v' ∧ v' ∈ reachAdj K adj {u'} d' :=
    fun d' hd' => Nat.find_min hex_pair hd'
  have hv_reach' : v ∈ reachAdj K adj {u} d := hv_reach
  have hd_pos : 1 ≤ d := by
    by_contra hd0
    have h0 : d = 0 := by omega
    rw [h0] at hv_reach'
    exact huv (Finset.mem_singleton.mp hv_reach').symm
  have hd_eq : d = (d - 1) + 1 := by omega
  rw [hd_eq] at hv_reach'
  rcases Finset.mem_union.mp hv_reach' with hprev | hstep
  · exact hd_min (d - 1) (by omega) ⟨m, u, v, hm, hmc, huK, hvK, huv, hmu, hmv, hprev⟩
  · obtain ⟨_, w, hw_reach, hvw⟩ := Finset.mem_filter.mp hstep
    have hwK : w ∈ K := reachAdj_subset (Finset.singleton_subset_iff.mpr huK) (d - 1) hw_reach
    by_cases hwu : w = u
    · subst hwu
      obtain ⟨hm', hcov'⟩ := isMatch_swap_pair hadj_symm hm huK hvK huv hmu hmv (hadj_symm v w hvw)
      have huNC : w ∉ cov K m := by rw [isMatch_mem_cov_iff hm]; push Not; exact hmu
      have hvNC : v ∉ cov K m := by rw [isMatch_mem_cov_iff hm]; push Not; exact hmv
      have hle := le_maxCov hm'
      rw [hcov', Finset.card_insert_of_notMem (by simp [huv, huNC]),
          Finset.card_insert_of_notMem hvNC, hmc] at hle
      omega
    · by_cases hwv : w = v
      · subst hwv
        exact hd_min (d - 1) (by omega) ⟨m, u, w, hm, hmc, huK, hvK, huv, hmu, hmv, hw_reach⟩
      · have hmw : m w ≠ w := by
          intro hmw0
          exact hd_min (d - 1) (by omega) ⟨m, u, w, hm, hmc, huK, hwK, Ne.symm hwu, hmu, hmw0, hw_reach⟩
        obtain ⟨_, m2, hm2, hm2c, hm2w⟩ := Finset.mem_filter.mp (hallD w hwK)
        obtain ⟨P, z, hPK, hwP, hzP, _, hm1', hm2', hres⟩ := alt_path_swap hm hm2 hwK hm2w
        rcases hres with ⟨hmz, hm1_uniq, hm1'c, hm1'w, _, _, _⟩ | ⟨_, _, hm2'c, _⟩
        · have hv_reach_w : v ∈ reachAdj K adj {w} 1 :=
            reachAdj_step_mem hvK (Finset.mem_singleton_self w) hvw
          by_cases huP : u ∈ P
          · by_cases hvP : v ∈ P
            · exact huv ((hm1_uniq u huP hmu).trans (hm1_uniq v hvP hmv).symm)
            · have hd2 : 2 ≤ d := by
                by_contra hlt2
                have h0 : d - 1 = 0 := by omega
                rw [h0] at hw_reach; exact hwu (Finset.mem_singleton.mp hw_reach)
              have hm1'v : (if v ∈ P then m2 v else m v) = v := by rw [if_neg hvP, hmv]
              exact hd_min 1 (by omega) ⟨_, w, v, hm1', hm1'c.trans hmc, hwK, hvK, hwv, hm1'w, hm1'v, hv_reach_w⟩
          · have hm1'u : (if u ∈ P then m2 u else m u) = u := by rw [if_neg huP, hmu]
            exact hd_min (d - 1) (by omega) ⟨_, u, w, hm1', hm1'c.trans hmc, huK, hwK, Ne.symm hwu, hm1'u, hm1'w, hw_reach⟩
        · have hle := le_maxCov hm2'; omega

/-- **Gallai-Edmonds Structure Theorem** (proved via Lovász's 1975 Stability Lemma):
For any finite graph `(G, adj)` (with symmetric `adj`), letting `D = geD G adj`, `A = geA G adj`, `C = geC G adj`:
(1) `D, A, C` partition `G` and there are NO edges between `D` and `C`.
(2) Every component `K ∈ comps D adj` has odd cardinality (`maxCov K adj + 1 = K.card`, `Odd K.card`).
(3) `C` has even cardinality (`maxCov C adj = C.card`).
(4) `maxCov G adj + (comps D adj).card = D.card + C.card + 2 * A.card`
    (equivalently, `G.card - maxCov G adj = (comps D adj).card - A.card`).
(5) Tightness: in EVERY maximum matching `m` of `G`:
    - `∀ x ∈ C, m x ∈ C ∧ m x ≠ x`,
    - `∀ K ∈ comps D adj, ∀ z ∈ K, m z = z → ∀ x ∈ K, m x ∈ K`. -/
theorem gallai_edmonds {G : Finset α} {adj : α → α → Prop}
    (hadj_symm : ∀ x y, adj x y → adj y x) :
    let D := geD G adj
    let A := geA G adj
    let C := geC G adj
    (D ⊆ G ∧ A ⊆ G ∧ C ⊆ G ∧ Disjoint D A ∧ Disjoint D C ∧ Disjoint A C ∧ D ∪ A ∪ C = G) ∧
    (∀ x ∈ D, ∀ y ∈ C, ¬ adj x y) ∧
    (∀ K ∈ comps D adj, maxCov K adj + 1 = K.card ∧ Odd K.card) ∧
    (maxCov C adj = C.card ∧ Even C.card) ∧
    (maxCov G adj + (comps D adj).card = D.card + C.card + 2 * A.card) ∧
    (∀ m, IsMatch G adj m → (cov G m).card = maxCov G adj →
      (∀ x ∈ C, m x ∈ C ∧ m x ≠ x) ∧
      (∀ K ∈ comps D adj, ∀ z ∈ K, m z = z → ∀ x ∈ K, m x ∈ K)) := by
  have hbase : ∀ H : Finset α, geA H adj = ∅ →
      (∀ K ∈ comps (geD H adj) adj, maxCov K adj + 1 = K.card ∧ Odd K.card) ∧
      (maxCov (geC H adj) adj = (geC H adj).card ∧ Even (geC H adj).card) ∧
      (maxCov H adj + (comps (geD H adj) adj).card = (geD H adj).card + (geC H adj).card) := by
    intro H hA0
    let D := geD H adj
    let C := geC H adj
    have hDH : D ⊆ H := Finset.filter_subset _ _
    have hCH : C ⊆ H := Finset.sdiff_subset.trans Finset.sdiff_subset
    have hDC_disj : Disjoint D C := by
      rw [Finset.disjoint_left]; intro x hxD hxC
      exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hxC).1).2 hxD
    have hDC_un : D ∪ C = H := by
      ext x; simp only [Finset.mem_union, D, C, geC, hA0, Finset.sdiff_empty, Finset.mem_sdiff]
      constructor
      · rintro (h | ⟨h, _⟩); exact hDH h; exact h
      · intro hx; by_cases h : x ∈ geD H adj; exact Or.inl h; exact Or.inr ⟨hx, h⟩
    have hDC_sep : ∀ x ∈ D, ∀ y ∈ C, ¬ adj x y := by
      intro x hxD y hyC hxy
      have hyH : y ∈ H := hCH hyC
      have hyND : y ∉ D := fun h => Finset.disjoint_left.mp hDC_disj h hyC
      have hyA : y ∈ geA H adj :=
        Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hyH, hyND⟩, x, hxD, hadj_symm x y hxy⟩
      rw [hA0] at hyA; exact Finset.notMem_empty y hyA
    obtain ⟨hsplit, hrest⟩ := maxCov_union_sep hDH hCH hDC_disj hDC_un hDC_sep
    have hC_perf : maxCov C adj = C.card ∧ Even C.card := by
      have hle := maxCov_le_card C adj
      obtain ⟨mC, hmC, hmCc⟩ := exists_maxMatch C adj
      have hallC : ∀ v ∈ C, mC v ≠ v := by
        intro v hvC hmv
        obtain ⟨mD, hmD, hmDc⟩ := exists_maxMatch D adj
        let mH := fun x => if x ∈ D then mD x else if x ∈ C then mC x else x
        have hmH : IsMatch H adj mH := by
          refine ⟨fun x => ?_, fun x hx => ?_⟩
          · dsimp only [mH]
            by_cases hxD : x ∈ D
            · rw [if_pos hxD]
              by_cases hne : mD x = x
              · rw [hne, if_pos hxD, hne]
              · rw [if_pos (hmD.2 x hne).2.1, hmD.1]
            · rw [if_neg hxD]
              by_cases hxC : x ∈ C
              · rw [if_pos hxC]
                by_cases hne : mC x = x
                · rw [hne, if_neg hxD, if_pos hxC, hne]
                · have h1 : mC x ∈ C := (hmC.2 x hne).2.1
                  have h2 : mC x ∉ D := fun h => Finset.disjoint_left.mp hDC_disj h h1
                  rw [if_neg h2, if_pos h1, hmC.1]
              · rw [if_neg hxC, if_neg hxD, if_neg hxC]
          · dsimp only [mH] at hx ⊢
            by_cases hxD : x ∈ D
            · rw [if_pos hxD] at hx ⊢
              obtain ⟨h1, h2, h3⟩ := hmD.2 x hx; exact ⟨hDH h1, hDH h2, h3⟩
            · rw [if_neg hxD] at hx ⊢
              by_cases hxC : x ∈ C
              · rw [if_pos hxC] at hx ⊢
                obtain ⟨h1, h2, h3⟩ := hmC.2 x hx; exact ⟨hCH h1, hCH h2, h3⟩
              · rw [if_neg hxC] at hx; exact (hx rfl).elim
        have hcovH : (cov H mH).card = maxCov H adj := by
          have h1 : cov H mH = cov D mD ∪ cov C mC := by
            ext x; simp only [cov, Finset.mem_filter, Finset.mem_union, ← hDC_un, mH]
            constructor
            · rintro ⟨hxD | hxC, hne⟩
              · rw [if_pos hxD] at hne; exact Or.inl ⟨hxD, hne⟩
              · have hxND : x ∉ D := fun h => Finset.disjoint_left.mp hDC_disj h hxC
                rw [if_neg hxND, if_pos hxC] at hne; exact Or.inr ⟨hxC, hne⟩
            · rintro (⟨hxD, hne⟩ | ⟨hxC, hne⟩)
              · exact ⟨Or.inl hxD, by rw [if_pos hxD]; exact hne⟩
              · have hxND : x ∉ D := fun h => Finset.disjoint_left.mp hDC_disj h hxC
                exact ⟨Or.inr hxC, by rw [if_neg hxND, if_pos hxC]; exact hne⟩
          have hdisj_cov : Disjoint (cov D mD) (cov C mC) := Finset.disjoint_filter_filter hDC_disj
          rw [h1, Finset.card_union_of_disjoint hdisj_cov, hmDc, hmCc, hsplit]
        have hvND : v ∉ D := fun h => Finset.disjoint_left.mp hDC_disj h hvC
        have hmHv : mH v = v := by simp [mH, hvND, hvC, hmv]
        exact hvND (Finset.mem_filter.mpr ⟨hCH hvC, mH, hmH, hcovH, hmHv⟩)
      have hcov_eq : cov C mC = C := by
        ext x; simp only [cov, Finset.mem_filter, and_iff_left_iff_imp]; exact hallC x
      have heq : maxCov C adj = C.card := by rw [← hmCc, hcov_eq]
      exact ⟨heq, by rw [← heq, ← hmCc]; exact cov_card_even hmC⟩
    have hD_allD : ∀ v ∈ D, v ∈ geD D adj := by
      intro v hvD
      obtain ⟨_, mH, hmH, hmHc, hmHv⟩ := Finset.mem_filter.mp hvD
      obtain ⟨⟨mD, hmD, hmDc, hmDeq⟩, _⟩ := hrest mH hmH hmHc
      exact Finset.mem_filter.mpr ⟨hvD, mD, hmD, hmDc, by rw [hmDeq v hvD, hmHv]⟩
    obtain ⟨hcp1, hcp2, hcp3, hcp4⟩ := comps_partition (G := D) hadj_symm
    have hK_fc : ∀ K ∈ comps D adj, maxCov K adj + 1 = K.card ∧ Odd K.card := by
      intro K hK
      obtain ⟨hKD, hKne, hKsep⟩ := hcp1 K hK
      have hKdisj : Disjoint K (D \ K) := Finset.disjoint_sdiff
      have hKun : K ∪ (D \ K) = D := Finset.union_sdiff_of_subset hKD
      obtain ⟨_, hKrest⟩ := maxCov_union_sep hKD Finset.sdiff_subset hKdisj hKun hKsep
      have hallK : ∀ v ∈ K, v ∈ geD K adj := by
        intro v hvK
        obtain ⟨_, mD, hmD, hmDc, hmDv⟩ := Finset.mem_filter.mp (hD_allD v (hKD hvK))
        obtain ⟨⟨mK, hmK, hmKc, hmKeq⟩, _⟩ := hKrest mD hmD hmDc
        exact Finset.mem_filter.mpr ⟨hvK, mK, hmK, hmKc, by rw [hmKeq v hvK, hmDv]⟩
      have hKconn : ∀ u ∈ K, ∀ v ∈ K, v ∈ compOf K adj u := by
        obtain ⟨r, hrD, rfl⟩ := Finset.mem_image.mp hK
        intro u hu v hv
        have heq_u : compOf D adj u = compOf D adj r := compOf_eq_of_mem hadj_symm hrD hu
        have hv_in : v ∈ compOf D adj u := by rw [heq_u]; exact hv
        have hstep : ∀ k, reachAdj D adj {u} k ⊆ reachAdj (compOf D adj r) adj {u} k := by
          intro k
          induction k with
          | zero => exact Subset.rfl
          | succ k ih =>
            intro x hx
            rcases Finset.mem_union.mp hx with h1 | h2
            · exact Finset.mem_union_left _ (ih h1)
            · obtain ⟨hxD, w, hw, hxw⟩ := Finset.mem_filter.mp h2
              have hwK : w ∈ compOf D adj r :=
                reachAdj_subset (Finset.singleton_subset_iff.mpr hu) k (ih hw)
              have hxK : x ∈ compOf D adj r := compOf_closed hrD hwK hxD hxw
              exact reachAdj_step_mem hxK (ih hw) hxw
        have h1 : v ∈ reachAdj (compOf D adj r) adj {u} D.card := hstep D.card hv_in
        have hfix : ∀ t, reachAdj (compOf D adj r) adj {u} ((compOf D adj r).card + t) =
            compOf (compOf D adj r) adj u := by
          intro t
          induction t with
          | zero => rfl
          | succ t ih =>
            have h0 : reachAdj (compOf D adj r) adj {u} ((compOf D adj r).card + (t + 1)) =
                reachAdj (compOf D adj r) adj {u} ((compOf D adj r).card + t) ∪
                (compOf D adj r).filter fun x => ∃ y ∈ reachAdj (compOf D adj r) adj {u} ((compOf D adj r).card + t), adj x y := rfl
            rw [h0, ih]; exact reachAdj_fixpoint (Finset.singleton_subset_iff.mpr hu)
        have hle_c : (compOf D adj r).card ≤ D.card := Finset.card_le_card (compOf_subset hrD)
        have h2 : D.card = (compOf D adj r).card + (D.card - (compOf D adj r).card) := by omega
        rw [h2, hfix] at h1; exact h1
      have hfc := factor_critical_of_all_geD hadj_symm hKne hKconn hallK
      obtain ⟨mK, hmK, hmKc⟩ := exists_maxMatch K adj
      obtain ⟨t, ht⟩ := cov_card_even hmK
      exact ⟨hfc, ⟨t, by omega⟩⟩
    -- Sum maxCov over components of D:
    have hD_sum : ∀ S : Finset (Finset α), S ⊆ comps D adj →
        maxCov (S.biUnion id) adj = ∑ K ∈ S, maxCov K adj := by
      intro S
      induction S using Finset.induction with
      | empty =>
        intro _; simp only [Finset.biUnion_empty, Finset.sum_empty]
        exact Nat.eq_zero_of_le_zero (maxCov_le_card ∅ adj)
      | @insert K S hKNS ih =>
        intro hsub
        have hK_in : K ∈ comps D adj := hsub (Finset.mem_insert_self K S)
        have hS_sub : S ⊆ comps D adj := fun X hX => hsub (Finset.mem_insert_of_mem hX)
        have hun : K ∪ S.biUnion id = (insert K S).biUnion id := by simp
        have hdisj : Disjoint K (S.biUnion id) := by
          rw [Finset.disjoint_biUnion_right]
          intro X hX; exact hcp2 K hK_in X (hS_sub hX) (fun h => hKNS (h ▸ hX))
        have hsep : ∀ x ∈ K, ∀ y ∈ S.biUnion id, ¬ adj x y := by
          intro x hx y hy
          obtain ⟨X, hXS, hyX⟩ := Finset.mem_biUnion.mp hy
          have hyNK : y ∉ K := fun h => Finset.disjoint_left.mp hdisj h hy
          exact (hcp1 K hK_in).2.2 x hx y (Finset.mem_sdiff.mpr ⟨(hcp1 X (hS_sub hXS)).1 hyX, hyNK⟩)
        obtain ⟨hm_eq, _⟩ := maxCov_union_sep (hun ▸ Finset.subset_union_left)
          (hun ▸ Finset.subset_union_right) hdisj hun hsep
        rw [hm_eq, ih hS_sub, Finset.sum_insert hKNS]
    have hmaxD : maxCov D adj + (comps D adj).card = D.card := by
      have h1 := hD_sum (comps D adj) Subset.rfl
      rw [hcp3] at h1
      have h2 : ∑ K ∈ comps D adj, (maxCov K adj + 1) = ∑ K ∈ comps D adj, K.card :=
        Finset.sum_congr rfl fun K hK => (hK_fc K hK).1
      rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one, hcp4, ← h1] at h2
      exact h2
    exact ⟨hK_fc, hC_perf, by dsimp only [D, C] at hsplit hC_perf hmaxD ⊢; omega⟩
  -- Induction on (geA G adj).card using Lovász Stability Lemma!
  have hind : ∀ k : ℕ, ∀ H : Finset α, (geA H adj).card = k →
      (∀ K ∈ comps (geD H adj) adj, maxCov K adj + 1 = K.card ∧ Odd K.card) ∧
      (maxCov (geC H adj) adj = (geC H adj).card ∧ Even (geC H adj).card) ∧
      (maxCov H adj + (comps (geD H adj) adj).card = (geD H adj).card + (geC H adj).card + 2 * (geA H adj).card) := by
    intro k
    induction k with
    | zero =>
      intro H hk
      have hA0 : geA H adj = ∅ := Finset.card_eq_zero.mp hk
      obtain ⟨h1, h2, h3⟩ := hbase H hA0
      exact ⟨h1, h2, by rw [hk]; omega⟩
    | succ k ih =>
      intro H hk
      obtain ⟨a, haA⟩ := Finset.card_pos.mp (by omega : 0 < (geA H adj).card)
      obtain ⟨hDeq, hAeq, hCeq, hmc⟩ := lovasz_stability hadj_symm haA
      have hAcard : (geA (H.erase a) adj).card = k := by
        rw [hAeq]; have := Finset.card_erase_add_one haA; omega
      obtain ⟨h1, h2, h3⟩ := ih (H.erase a) hAcard
      rw [hDeq] at h1 h3
      rw [hCeq] at h2 h3
      rw [hAcard] at h3
      exact ⟨h1, h2, by omega⟩
  obtain ⟨hK_fc, hC_perf, hmc_eq⟩ := hind (geA G adj).card G rfl
  let D := geD G adj; let A := geA G adj; let C := geC G adj
  have hDG : D ⊆ G := Finset.filter_subset _ _
  have hAG : A ⊆ G := (Finset.filter_subset _ _).trans Finset.sdiff_subset
  have hCG : C ⊆ G := Finset.sdiff_subset.trans Finset.sdiff_subset
  have hDA : Disjoint D A := by
    rw [Finset.disjoint_left]; intro x hxD hxA
    exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hxA).1).2 hxD
  have hDC : Disjoint D C := by
    rw [Finset.disjoint_left]; intro x hxD hxC
    exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hxC).1).2 hxD
  have hAC : Disjoint A C := by
    rw [Finset.disjoint_left]; intro x hxA hxC
    exact (Finset.mem_sdiff.mp hxC).2 hxA
  have hun : D ∪ A ∪ C = G := by
    ext x; simp only [Finset.mem_union, C, geC, Finset.mem_sdiff]
    constructor
    · rintro ((h | h) | ⟨⟨h, _⟩, _⟩); exact hDG h; exact hAG h; exact h
    · intro hxG
      by_cases hxD : x ∈ D; exact Or.inl (Or.inl hxD)
      by_cases hxA : x ∈ A; exact Or.inl (Or.inr hxA)
      exact Or.inr ⟨⟨hxG, hxD⟩, hxA⟩
  have hDC_sep : ∀ x ∈ D, ∀ y ∈ C, ¬ adj x y := by
    intro x hxD y hyC hxy
    have hyG : y ∈ G := hCG hyC
    have hyND : y ∉ D := fun h => Finset.disjoint_left.mp hDC h hyC
    have hyNA : y ∉ A := fun h => Finset.disjoint_left.mp hAC h hyC
    exact hyNA (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hyG, hyND⟩, x, hxD, hadj_symm x y hxy⟩)
  -- Prove tightness (5) for any maximum matching m of G!
  refine ⟨⟨hDG, hAG, hCG, hDA, hDC, hAC, hun⟩, hDC_sep, hK_fc, hC_perf, hmc_eq, ?_⟩
  intro m hm hmc
  obtain ⟨hcp1, hcp2, hcp3, hcp4⟩ := comps_partition (G := D) hadj_symm
  -- Partition cov G m into A, C, and each K ∈ comps D adj!
  let toA (S : Finset α) := S.filter fun x => m x ∈ A ∧ m x ≠ x
  let inSelf (S : Finset α) := S.filter fun x => m x ∈ S ∧ m x ≠ x
  have htoA_inj : (toA (D ∪ C)).card ≤ A.card := by
    have hsub : (toA (D ∪ C)).image m ⊆ A := by
      intro y hy; obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
      exact (Finset.mem_filter.mp hx).2.1
    rw [← Finset.card_image_of_injective (toA (D ∪ C)) (isMatch_inj hm)]
    exact Finset.card_le_card hsub
  have htoA_split : (toA (D ∪ C)).card = (toA D).card + (toA C).card := by
    have h1 : toA (D ∪ C) = toA D ∪ toA C := by
      ext x; simp only [toA, Finset.mem_filter, Finset.mem_union]; tauto
    rw [h1, Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hDC)]
  -- For any x ∈ K ∈ comps D adj with m x ≠ x, either m x ∈ K or m x ∈ A!
  have hK_cov_bound : ∀ K ∈ comps D adj,
      (K.filter fun x => m x ≠ x).card ≤ (inSelf K).card + (toA K).card ∧
      (inSelf K).card + 1 ≤ K.card := by
    intro K hK
    refine ⟨?_, ?_⟩
    · have hsub : (K.filter fun x => m x ≠ x) ⊆ inSelf K ∪ toA K := by
        intro x hx
        obtain ⟨hxK, hne⟩ := Finset.mem_filter.mp hx
        have hmxG : m x ∈ G := (hm.2 x hne).2.1
        rw [← hun] at hmxG
        rcases Finset.mem_union.mp hmxG with hDA' | hC'
        · rcases Finset.mem_union.mp hDA' with hD' | hA'
          · by_cases hmxK : m x ∈ K
            · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hxK, hmxK, hne⟩)
            · exfalso
              exact (hcp1 K hK).2.2 x hxK (m x) (Finset.mem_sdiff.mpr ⟨hD', hmxK⟩) (hm.2 x hne).2.2
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hxK, hA', hne⟩)
        · exfalso; exact hDC_sep x ((hcp1 K hK).1 hxK) (m x) hC' (hm.2 x hne).2.2
      exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    · -- inSelf K is an involution-closed subset of K without fixed points -> EVEN card, and Odd K.card!
      have hmK : IsMatch K adj (fun x => if x ∈ inSelf K then m x else x) := by
        refine ⟨fun x => ?_, fun x hx => ?_⟩
        · dsimp only
          by_cases h : x ∈ inSelf K
          · rw [if_pos h]
            obtain ⟨hxK, hmxK, hne⟩ := Finset.mem_filter.mp h
            have hmx_in : m x ∈ inSelf K :=
              Finset.mem_filter.mpr ⟨hmxK, by rw [hm.1]; exact hxK, by rw [hm.1]; exact hne.symm⟩
            rw [if_pos hmx_in, hm.1]
          · rw [if_neg h, if_neg h]
        · dsimp only at hx ⊢
          by_cases h : x ∈ inSelf K
          · rw [if_pos h] at hx ⊢
            obtain ⟨hxK, hmxK, hne⟩ := Finset.mem_filter.mp h
            exact ⟨hxK, hmxK, (hm.2 x hne).2.2⟩
          · rw [if_neg h] at hx; exact (hx rfl).elim
      have hcov_eq : cov K (fun x => if x ∈ inSelf K then m x else x) = inSelf K := by
        ext x; simp only [cov, Finset.mem_filter]
        constructor
        · rintro ⟨_, hne⟩
          by_contra hxN; rw [if_neg hxN] at hne; exact hne rfl
        · intro hx
          obtain ⟨hxK, _, hne⟩ := Finset.mem_filter.mp hx
          exact ⟨hxK, by rw [if_pos hx]; exact hne⟩
      have hev := cov_card_even hmK; rw [hcov_eq] at hev
      have hodd := (hK_fc K hK).2
      have hle := Finset.card_le_card (Finset.filter_subset _ K : inSelf K ⊆ K)
      rcases hev with ⟨r, hr⟩; rcases hodd with ⟨s, hs⟩
      dsimp only [inSelf] at hle hr ⊢; omega
  have hcov_parts : (cov G m).card =
      (A.filter fun x => m x ≠ x).card + (C.filter fun x => m x ≠ x).card +
      ∑ K ∈ comps D adj, (K.filter fun x => m x ≠ x).card := by
    have hD_eq : (D.filter fun x => m x ≠ x).card = ∑ K ∈ comps D adj, (K.filter fun x => m x ≠ x).card := by
      have h1 : (D.filter fun x => m x ≠ x) = (comps D adj).biUnion fun K => K.filter fun x => m x ≠ x := by
        ext x; simp only [Finset.mem_filter, Finset.mem_biUnion]
        constructor
        · rintro ⟨hxD, hne⟩
          have hxU : x ∈ (comps D adj).biUnion id := hcp3.symm ▸ hxD
          obtain ⟨K, hK, hxK⟩ := Finset.mem_biUnion.mp hxU
          exact ⟨K, hK, hxK, hne⟩
        · rintro ⟨K, hK, hxK, hne⟩
          exact ⟨(hcp1 K hK).1 hxK, hne⟩
      rw [h1, Finset.card_biUnion]
      intro K1 hK1 K2 hK2 hne
      exact Finset.disjoint_filter_filter (hcp2 K1 hK1 K2 hK2 hne)
    rw [← hD_eq]
    have h1 : cov G m = (A.filter fun x => m x ≠ x) ∪ (C.filter fun x => m x ≠ x) ∪ (D.filter fun x => m x ≠ x) := by
      ext x; simp only [cov, Finset.mem_filter, Finset.mem_union, ← hun]; tauto
    rw [h1, Finset.card_union_of_disjoint, Finset.card_union_of_disjoint]
    · exact Finset.disjoint_filter_filter hAC
    · rw [Finset.disjoint_union_left]
      exact ⟨Finset.disjoint_filter_filter hDA.symm, Finset.disjoint_filter_filter hDC.symm⟩
  have htoA_D : ∑ K ∈ comps D adj, (toA K).card = (toA D).card := by
    have h1 : toA D = (comps D adj).biUnion toA := by
      ext x; simp only [toA, Finset.mem_filter, Finset.mem_biUnion]
      constructor
      · rintro ⟨hxD, h⟩
        have hxU : x ∈ (comps D adj).biUnion id := hcp3.symm ▸ hxD
        obtain ⟨K, hK, hxK⟩ := Finset.mem_biUnion.mp hxU
        exact ⟨K, hK, hxK, h⟩
      · rintro ⟨K, hK, hxK, h⟩
        exact ⟨(hcp1 K hK).1 hxK, h⟩
    rw [h1, Finset.card_biUnion]
    intro K1 hK1 K2 hK2 hne
    exact Finset.disjoint_filter_filter (hcp2 K1 hK1 K2 hK2 hne)
  have hsum_le : ∑ K ∈ comps D adj, (K.filter fun x => m x ≠ x).card ≤
      (∑ K ∈ comps D adj, (inSelf K).card) + (toA D).card := by
    rw [← htoA_D, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun K hK => (hK_cov_bound K hK).1
  have hinSelf_sum : (∑ K ∈ comps D adj, (inSelf K).card) + (comps D adj).card ≤ D.card := by
    have h1 : ∑ K ∈ comps D adj, ((inSelf K).card + 1) ≤ ∑ K ∈ comps D adj, K.card :=
      Finset.sum_le_sum fun K hK => (hK_cov_bound K hK).2
    rwa [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one, hcp4] at h1
  have hA_le : (A.filter fun x => m x ≠ x).card ≤ A.card := Finset.card_filter_le _ _
  have hC_le : (C.filter fun x => m x ≠ x).card ≤ C.card := Finset.card_filter_le _ _
  have hmc_eq' : (cov G m).card + (comps D adj).card = D.card + C.card + 2 * A.card := by
    rw [hmc]; exact hmc_eq
  -- Exact tightness!
  have htoA_C_zero : (toA C).card = 0 := by omega
  have hC_full : (C.filter fun x => m x ≠ x).card = C.card := by omega
  have hinSelf_eq : ∑ K ∈ comps D adj, (inSelf K).card + (comps D adj).card = D.card := by omega
  constructor
  · intro x hxC
    have hC_eq : C.filter (fun u => m u ≠ u) = C :=
      Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by omega)
    have hxC' : x ∈ C := hxC
    have hx_in : x ∈ C.filter (fun u => m u ≠ u) := hC_eq.symm ▸ hxC'
    have hx_ne : m x ≠ x := (Finset.mem_filter.mp hx_in).2
    have hmxG : m x ∈ G := (hm.2 x hx_ne).2.1
    rw [← hun] at hmxG
    rcases Finset.mem_union.mp hmxG with hDA' | hC'
    · rcases Finset.mem_union.mp hDA' with hD' | hA'
      · exfalso; exact hDC_sep (m x) hD' x hxC (hadj_symm x (m x) (hm.2 x hx_ne).2.2)
      · exfalso
        have : x ∈ toA C := Finset.mem_filter.mpr ⟨hxC, hA', hx_ne⟩
        have := Finset.card_pos.mpr ⟨x, this⟩; omega
    · exact ⟨hC', hx_ne⟩
  · intro K hK z hzK hmz x hxK
    have hK_tight : (inSelf K).card + 1 = K.card := by
      by_contra hne
      have hlt : (inSelf K).card + 1 < K.card := lt_of_le_of_ne (hK_cov_bound K hK).2 hne
      have hstrict : ∑ X ∈ comps D adj, ((inSelf X).card + 1) < ∑ X ∈ comps D adj, X.card :=
        Finset.sum_lt_sum (fun X hX => (hK_cov_bound X hX).2) ⟨K, hK, hlt⟩
      rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one, hcp4] at hstrict
      omega
    have hzN : z ∉ inSelf K := fun h => (Finset.mem_filter.mp h).2.2 hmz
    have hsub : inSelf K ⊆ K.erase z := fun u hu =>
      Finset.mem_erase.mpr ⟨fun he => hzN (he ▸ hu), (Finset.mem_filter.mp hu).1⟩
    have hcard_er : (K.erase z).card = (inSelf K).card := by
      have := Finset.card_erase_add_one hzK; omega
    have heq : inSelf K = K.erase z := Finset.eq_of_subset_of_card_le hsub (by omega)
    by_cases hxz : x = z
    · rw [hxz, hmz]; exact hzK
    · have hx_in : x ∈ inSelf K := by rw [heq]; exact Finset.mem_erase.mpr ⟨hxz, hxK⟩
      exact (Finset.mem_filter.mp hx_in).2.1

/-- Every connected component `compOf G adj r` of `(G, adj)` has exactly 1 connected component inside itself. -/
lemma comps_compOf_card_one {G : Finset α} {adj : α → α → Prop}
    (hadj_symm : ∀ x y, adj x y → adj y x) {r : α} (hrG : r ∈ G) :
    (comps (compOf G adj r) adj).card = 1 := by
  have hcomp_eq : ∀ u ∈ compOf G adj r, compOf (compOf G adj r) adj u = compOf G adj r := by
    intro u hu
    have heq_u : compOf G adj u = compOf G adj r := compOf_eq_of_mem hadj_symm hrG hu
    have hstep : ∀ s, reachAdj G adj {u} s ⊆ reachAdj (compOf G adj r) adj {u} s := by
      intro s
      induction s with
      | zero => exact Subset.rfl
      | succ s ih =>
        intro x hx
        rcases Finset.mem_union.mp hx with h1 | h2
        · exact Finset.mem_union_left _ (ih h1)
        · obtain ⟨hxG, w, hw, hxw⟩ := Finset.mem_filter.mp h2
          have hwK : w ∈ compOf G adj r :=
            reachAdj_subset (Finset.singleton_subset_iff.mpr hu) s (ih hw)
          exact reachAdj_step_mem (compOf_closed hrG hwK hxG hxw) (ih hw) hxw
    have hle_c : (compOf G adj r).card ≤ G.card := Finset.card_le_card (compOf_subset hrG)
    have hfix : ∀ t, reachAdj (compOf G adj r) adj {u} ((compOf G adj r).card + t) =
        compOf (compOf G adj r) adj u := by
      intro t
      induction t with
      | zero => rfl
      | succ t ih =>
        have h0 : reachAdj (compOf G adj r) adj {u} ((compOf G adj r).card + (t + 1)) =
            reachAdj (compOf G adj r) adj {u} ((compOf G adj r).card + t) ∪
            (compOf G adj r).filter fun x => ∃ y ∈ reachAdj (compOf G adj r) adj {u} ((compOf G adj r).card + t), adj x y := rfl
        rw [h0, ih]; exact reachAdj_fixpoint (Finset.singleton_subset_iff.mpr hu)
    apply Finset.Subset.antisymm (compOf_subset hu)
    intro x hx
    have hx' : x ∈ compOf G adj u := by rw [heq_u]; exact hx
    have h1 := hstep G.card hx'
    have h2 : G.card = (compOf G adj r).card + (G.card - (compOf G adj r).card) := by omega
    rwa [h2, hfix] at h1
  have himg : comps (compOf G adj r) adj = {compOf G adj r} := by
    ext X; simp only [comps, Finset.mem_image, Finset.mem_singleton]
    constructor
    · rintro ⟨u, hu, rfl⟩; exact hcomp_eq u hu
    · rintro rfl; exact ⟨r, mem_compOf_self, hcomp_eq r mem_compOf_self⟩
  rw [himg, Finset.card_singleton]

lemma exists_adj_neighbor_of_comps_card_one {K : Finset α} {adj : α → α → Prop}
    (hadj_symm : ∀ x y, adj x y → adj y x)
    (h1 : (comps K adj).card = 1) (h2 : 2 ≤ K.card) {u : α} (huK : u ∈ K) :
    ∃ v ∈ K, adj u v := by
  by_contra hno; push Not at hno
  have hstep : ∀ s, reachAdj K adj {u} s = {u} := by
    intro s
    induction s with
    | zero => rfl
    | succ s ih =>
      have h0 : reachAdj K adj {u} (s + 1) =
          reachAdj K adj {u} s ∪ K.filter fun x => ∃ y ∈ reachAdj K adj {u} s, adj x y := rfl
      rw [h0, ih]
      ext x; simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_filter]
      constructor
      · rintro (rfl | ⟨hxK, y, rfl, hxu⟩); rfl; exact (hno x hxK (hadj_symm x y hxu)).elim
      · intro h; exact Or.inl h
  have hcomp_u : compOf K adj u = {u} := hstep K.card
  obtain ⟨v, hv⟩ := Finset.card_pos.mp (by have := Finset.card_erase_add_one huK; omega : 0 < (K.erase u).card)
  obtain ⟨hvu, hvK⟩ := Finset.mem_erase.mp hv
  have hm1 : compOf K adj u ∈ comps K adj := Finset.mem_image_of_mem _ huK
  have hm2 : compOf K adj v ∈ comps K adj := Finset.mem_image_of_mem _ hvK
  have hne : compOf K adj u ≠ compOf K adj v := fun he => by
    have hv_in : v ∈ compOf K adj u := he.symm ▸ mem_compOf_self
    rw [hcomp_u] at hv_in; exact hvu (Finset.mem_singleton.mp hv_in)
  have hge2 := Finset.one_lt_card.mpr ⟨_, hm1, _, hm2, hne⟩
  omega

end GallaiEdmonds

section GallaiTheorem

/-- `Colorable adj G t` means `G` can be partitioned into `t` cliques of `(G, adj)`
(i.e. a proper `t`-coloring of the complement graph `¬ adj`). -/
def Colorable {α : Type*} (adj : α → α → Prop) (G : Finset α) (t : ℕ) : Prop :=
  ∃ c : α → ℕ, (∀ x ∈ G, c x < t) ∧ ∀ x ∈ G, ∀ y ∈ G, x ≠ y → ¬ adj x y → c x ≠ c y

lemma colorable_mono {α : Type*} {adj : α → α → Prop} {G H : Finset α} {t : ℕ}
    (hGH : G ⊆ H) (hc : Colorable adj H t) : Colorable adj G t := by
  obtain ⟨c, hlt, hc⟩ := hc
  exact ⟨c, fun x hx => hlt x (hGH hx), fun x hx y hy => hc x (hGH hx) y (hGH hy)⟩

lemma colorable_of_le {α : Type*} {adj : α → α → Prop} {G : Finset α} {t1 t2 : ℕ}
    (hle : t1 ≤ t2) (hc : Colorable adj G t1) : Colorable adj G t2 := by
  obtain ⟨c, hlt, hc⟩ := hc
  exact ⟨c, fun x hx => lt_of_lt_of_le (hlt x hx) hle, hc⟩

lemma colorable_union {α : Type*} [DecidableEq α] {adj : α → α → Prop} {G1 G2 : Finset α} {t1 t2 : ℕ}
    (h1 : Colorable adj G1 t1) (h2 : Colorable adj G2 t2) :
    Colorable adj (G1 ∪ G2) (t1 + t2) := by
  obtain ⟨c1, hlt1, hc1⟩ := h1
  obtain ⟨c2, hlt2, hc2⟩ := h2
  refine ⟨fun x => if x ∈ G1 then c1 x else t1 + c2 x, ?_, ?_⟩
  · intro x hx; dsimp only
    by_cases hx1 : x ∈ G1
    · rw [if_pos hx1]; have := hlt1 x hx1; omega
    · rw [if_neg hx1]; have := hlt2 x ((Finset.mem_union.mp hx).resolve_left hx1); omega
  · intro x hx y hy hxy hna heq; dsimp only at heq
    by_cases hx1 : x ∈ G1 <;> by_cases hy1 : y ∈ G1
    · rw [if_pos hx1, if_pos hy1] at heq; exact hc1 x hx1 y hy1 hxy hna heq
    · rw [if_pos hx1, if_neg hy1] at heq; have := hlt1 x hx1; omega
    · rw [if_neg hx1, if_pos hy1] at heq; have := hlt1 y hy1; omega
    · rw [if_neg hx1, if_neg hy1] at heq
      have hx2 : x ∈ G2 := (Finset.mem_union.mp hx).resolve_left hx1
      have hy2 : y ∈ G2 := (Finset.mem_union.mp hy).resolve_left hy1
      exact hc2 x hx2 y hy2 hxy hna (by omega)

lemma colorable_card_classes {α : Type*} [DecidableEq α] {adj : α → α → Prop} {G : Finset α}
    {c : α → ℕ} (hc : ∀ x ∈ G, ∀ y ∈ G, x ≠ y → ¬ adj x y → c x ≠ c y) :
    Colorable adj G (G.image c).card := by
  let S := G.image c
  let e : S ≃ Fin S.card := Fintype.equivFinOfCardEq (Fintype.card_coe S)
  refine ⟨fun x => if h : c x ∈ S then (e ⟨c x, h⟩).1 else 0, ?_, ?_⟩
  · intro x hx; dsimp only
    have hxS : c x ∈ S := Finset.mem_image_of_mem c hx
    rw [dif_pos hxS]; exact (e ⟨c x, hxS⟩).2
  · intro x hx y hy hxy hna heq; dsimp only at heq
    have hxS : c x ∈ S := Finset.mem_image_of_mem c hx
    have hyS : c y ∈ S := Finset.mem_image_of_mem c hy
    rw [dif_pos hxS, dif_pos hyS] at heq
    exact hc x hx y hy hxy hna (congrArg Subtype.val (e.injective (Fin.ext heq)))

/-- Build a coloring from a matching `m` on `U` using `U.card - (cov U m).card / 2` colors,
with at most `U.card - (cov U m).card` singleton color classes! -/
lemma match_coloring_with_singletons {α : Type*} [DecidableEq α] {adj : α → α → Prop}
    {U : Finset α} {m : α → α} (hmU : IsMatch U adj m) :
    ∃ f : α → ℕ,
      (∀ x ∈ U, f x < U.card - (cov U m).card / 2) ∧
      (∀ x ∈ U, ∀ y ∈ U, x ≠ y → ¬ adj x y → f x ≠ f y) ∧
      ((Finset.range (U.card - (cov U m).card / 2)).filter fun j =>
        (U.filter fun x => f x = j).card = 1).card ≤ U.card - (cov U m).card := by
  have hind : ∀ n_step : ℕ, ∀ X : Finset α, X.card ≤ n_step → (∀ x ∈ X, m x ∈ X) →
      ∃ f : α → ℕ,
        (∀ x ∈ X, f x < X.card - (X.filter fun x => m x ≠ x).card / 2) ∧
        (∀ x ∈ X, ∀ y ∈ X, x ≠ y → ¬ adj x y → f x ≠ f y) ∧
        ((Finset.range (X.card - (X.filter fun x => m x ≠ x).card / 2)).filter fun j =>
          (X.filter fun x => f x = j).card = 1).card ≤ X.card - (X.filter fun x => m x ≠ x).card := by
    intro n_step
    induction n_step with
    | zero =>
      intro X hX _
      have h0 : X = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hX)
      subst h0
      exact ⟨fun _ => 0, fun _ h => (Finset.notMem_empty _ h).elim,
        fun _ h => (Finset.notMem_empty _ h).elim, by simp⟩
    | succ n_step ih =>
      intro X hX hclX
      by_cases hXe : X = ∅
      · subst hXe
        exact ⟨fun _ => 0, fun _ h => (Finset.notMem_empty _ h).elim,
          fun _ h => (Finset.notMem_empty _ h).elim, by simp⟩
      · obtain ⟨a, haX⟩ := Finset.nonempty_iff_ne_empty.mpr hXe
        by_cases hma : m a = a
        · let X' := X.erase a
          have hcl' : ∀ x ∈ X', m x ∈ X' := fun x hx =>
            Finset.mem_erase.mpr ⟨fun he => (Finset.mem_erase.mp hx).1 (by
              have := congrArg m he; rwa [hmU.1, hma] at this),
              hclX x (Finset.mem_of_mem_erase hx)⟩
          have hcov_eq : X'.filter (fun x => m x ≠ x) = X.filter (fun x => m x ≠ x) := by
            ext x; simp only [X', Finset.mem_filter, Finset.mem_erase]
            exact ⟨fun ⟨⟨_, hx⟩, h⟩ => ⟨hx, h⟩, fun ⟨hx, h⟩ => ⟨⟨fun he => h (he ▸ hma), hx⟩, h⟩⟩
          have hcard' : X'.card + 1 = X.card := Finset.card_erase_add_one haX
          obtain ⟨f', hlt', hf', hs'⟩ := ih X' (by omega) hcl'
          have hcov_le : (X.filter fun x => m x ≠ x).card ≤ X'.card := by
            rw [← hcov_eq]; exact Finset.card_filter_le _ _
          let t' := X'.card - (X'.filter fun x => m x ≠ x).card / 2
          have ht_eq : X.card - (X.filter fun x => m x ≠ x).card / 2 = t' + 1 := by
            dsimp only [t']; rw [hcov_eq]; omega
          let f : α → ℕ := fun x => if x = a then t' else f' x
          refine ⟨f, ?_, ?_, ?_⟩
          · intro x hx; dsimp only [f]
            by_cases hxa : x = a
            · rw [if_pos hxa]; omega
            · rw [if_neg hxa]; have := hlt' x (Finset.mem_erase.mpr ⟨hxa, hx⟩); dsimp only [t'] at ht_eq; omega
          · intro x hx y hy hxy hna heq; dsimp only [f] at heq
            by_cases hxa : x = a <;> by_cases hya : y = a
            · exact hxy (hxa.trans hya.symm)
            · rw [if_pos hxa, if_neg hya] at heq
              have := hlt' y (Finset.mem_erase.mpr ⟨hya, hy⟩); dsimp only [t'] at heq; omega
            · rw [if_neg hxa, if_pos hya] at heq
              have := hlt' x (Finset.mem_erase.mpr ⟨hxa, hx⟩); dsimp only [t'] at heq; omega
            · rw [if_neg hxa, if_neg hya] at heq
              exact hf' x (Finset.mem_erase.mpr ⟨hxa, hx⟩) y (Finset.mem_erase.mpr ⟨hya, hy⟩) hxy hna heq
          · have hsub : ((Finset.range (X.card - (X.filter fun x => m x ≠ x).card / 2)).filter fun j =>
                (X.filter fun x => f x = j).card = 1) ⊆
                insert t' ((Finset.range t').filter fun j => (X'.filter fun x => f' x = j).card = 1) := by
              intro j hj
              obtain ⟨hjR, hj1⟩ := Finset.mem_filter.mp hj
              have hjlt_all : j < t' + 1 := by rw [← ht_eq]; exact Finset.mem_range.mp hjR
              by_cases hjt : j = t'
              · rw [hjt]; exact Finset.mem_insert_self _ _
              · refine Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩)
                have hfeq : X'.filter (fun x => f' x = j) = X.filter (fun x => f x = j) := by
                  ext x; simp only [X', Finset.mem_filter, Finset.mem_erase, f]
                  constructor
                  · rintro ⟨⟨hxa, hxX⟩, hfx⟩; exact ⟨hxX, by rw [if_neg hxa]; exact hfx⟩
                  · rintro ⟨hxX, hfx⟩
                    have hxa : x ≠ a := fun h => by subst h; rw [if_pos rfl] at hfx; exact hjt hfx.symm
                    rw [if_neg hxa] at hfx; exact ⟨⟨hxa, hxX⟩, hfx⟩
                rw [hfeq]; exact hj1
            have hle1 := Finset.card_le_card hsub
            have hle2 := Finset.card_insert_le t' ((Finset.range t').filter fun j => (X'.filter fun x => f' x = j).card = 1)
            dsimp only [t'] at hle1 hle2
            rw [hcov_eq] at hle1 hle2 hs'
            omega
        · let X' := (X.erase a).erase (m a)
          have hmaX : m a ∈ X := hclX a haX
          have hcl' : ∀ x ∈ X', m x ∈ X' := by
            intro x hx
            obtain ⟨hxma, h2⟩ := Finset.mem_erase.mp hx
            obtain ⟨hxa, hxX⟩ := Finset.mem_erase.mp h2
            exact Finset.mem_erase.mpr ⟨fun he => hxa (isMatch_inj hmU he),
              Finset.mem_erase.mpr ⟨fun he => hxma (by rw [← he, hmU.1]), hclX x hxX⟩⟩
          have hcard' : X'.card + 2 = X.card := by
            have h1 : m a ∈ X.erase a := Finset.mem_erase.mpr ⟨hma, hmaX⟩
            have h2 : X'.card + 1 = (X.erase a).card := Finset.card_erase_add_one h1
            have h3 : (X.erase a).card + 1 = X.card := Finset.card_erase_add_one haX
            omega
          have hcov_eq : (X'.filter fun x => m x ≠ x).card + 2 = (X.filter fun x => m x ≠ x).card := by
            have h1 : X'.filter (fun x => m x ≠ x) = ((X.filter fun x => m x ≠ x).erase a).erase (m a) := by
              ext x; simp only [X', Finset.mem_filter, Finset.mem_erase]; tauto
            have ha_in : a ∈ X.filter fun x => m x ≠ x := Finset.mem_filter.mpr ⟨haX, hma⟩
            have hma_in : m a ∈ (X.filter fun x => m x ≠ x).erase a :=
              Finset.mem_erase.mpr ⟨hma, Finset.mem_filter.mpr ⟨hmaX, by rw [hmU.1]; exact Ne.symm hma⟩⟩
            have h2 := Finset.card_erase_add_one hma_in
            have h3 := Finset.card_erase_add_one ha_in
            rw [h1]; omega
          obtain ⟨f', hlt', hf', hs'⟩ := ih X' (by omega) hcl'
          have hcov_le : (X'.filter fun x => m x ≠ x).card ≤ X'.card := Finset.card_filter_le _ _
          let t' := X'.card - (X'.filter fun x => m x ≠ x).card / 2
          have ht_eq : X.card - (X.filter fun x => m x ≠ x).card / 2 = t' + 1 := by
            dsimp only [t']; omega
          let f : α → ℕ := fun x => if x = a ∨ x = m a then t' else f' x
          refine ⟨f, ?_, ?_, ?_⟩
          · intro x hx; dsimp only [f]
            by_cases hxp : x = a ∨ x = m a
            · rw [if_pos hxp]; omega
            · rw [if_neg hxp]; push Not at hxp
              have := hlt' x (Finset.mem_erase.mpr ⟨hxp.2, Finset.mem_erase.mpr ⟨hxp.1, hx⟩⟩)
              dsimp only [t'] at ht_eq; omega
          · intro x hx y hy hxy hna heq; dsimp only [f] at heq
            by_cases hxp : x = a ∨ x = m a <;> by_cases hyp : y = a ∨ y = m a
            · rcases hxp with rfl | rfl <;> rcases hyp with rfl | rfl
              · exact hxy rfl
              · exact hna (hmU.2 x hma).2.2
              · have hne : m (m y) ≠ m y := by rw [hmU.1]; exact Ne.symm hma
                have hadj := (hmU.2 (m y) hne).2.2; rw [hmU.1] at hadj; exact hna hadj
              · exact hxy rfl
            · rw [if_pos hxp, if_neg hyp] at heq; push Not at hyp
              have := hlt' y (Finset.mem_erase.mpr ⟨hyp.2, Finset.mem_erase.mpr ⟨hyp.1, hy⟩⟩)
              dsimp only [t'] at heq; omega
            · rw [if_neg hxp, if_pos hyp] at heq; push Not at hxp
              have := hlt' x (Finset.mem_erase.mpr ⟨hxp.2, Finset.mem_erase.mpr ⟨hxp.1, hx⟩⟩)
              dsimp only [t'] at heq; omega
            · rw [if_neg hxp, if_neg hyp] at heq; push Not at hxp hyp
              exact hf' x (Finset.mem_erase.mpr ⟨hxp.2, Finset.mem_erase.mpr ⟨hxp.1, hx⟩⟩)
                y (Finset.mem_erase.mpr ⟨hyp.2, Finset.mem_erase.mpr ⟨hyp.1, hy⟩⟩) hxy hna heq
          · have ht'_ge2 : 2 ≤ (X.filter fun x => f x = t').card := by
              have ha_in : a ∈ X.filter fun x => f x = t' := Finset.mem_filter.mpr ⟨haX, by simp [f]⟩
              have hma_in : m a ∈ X.filter fun x => f x = t' := Finset.mem_filter.mpr ⟨hmaX, by simp [f]⟩
              exact Finset.one_lt_card.mpr ⟨a, ha_in, m a, hma_in, Ne.symm hma⟩
            have hsub : ((Finset.range (X.card - (X.filter fun x => m x ≠ x).card / 2)).filter fun j =>
                (X.filter fun x => f x = j).card = 1) ⊆
                (Finset.range t').filter fun j => (X'.filter fun x => f' x = j).card = 1 := by
              intro j hj
              obtain ⟨hjR, hj1⟩ := Finset.mem_filter.mp hj
              have hjlt_all : j < t' + 1 := by rw [← ht_eq]; exact Finset.mem_range.mp hjR
              have hjt : j ≠ t' := fun h => by rw [h] at hj1; omega
              refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
              have hfeq : X'.filter (fun x => f' x = j) = X.filter (fun x => f x = j) := by
                ext x; simp only [X', Finset.mem_filter, Finset.mem_erase, f]
                constructor
                · rintro ⟨⟨hxma, hxa, hxX⟩, hfx⟩
                  have hnot : ¬(x = a ∨ x = m a) := by tauto
                  exact ⟨hxX, by rw [if_neg hnot]; exact hfx⟩
                · rintro ⟨hxX, hfx⟩
                  have hnot : ¬(x = a ∨ x = m a) := fun h => by rw [if_pos h] at hfx; exact hjt hfx.symm
                  rw [if_neg hnot] at hfx; push Not at hnot
                  exact ⟨⟨hnot.2, hnot.1, hxX⟩, hfx⟩
              rw [hfeq]; exact hj1
            have hle1 := Finset.card_le_card hsub
            dsimp only [t'] at hle1
            omega
  exact hind U.card U le_rfl (fun x hx => by by_cases h : m x = x; rw [h]; exact hx; exact (hmU.2 x h).2.1)

lemma colorable_of_match {α : Type*} [DecidableEq α] {adj : α → α → Prop} {G : Finset α} {m : α → α}
    (hm : IsMatch G adj m) :
    Colorable adj G (G.card - (cov G m).card / 2) := by
  obtain ⟨f, hlt, hf, _⟩ := match_coloring_with_singletons hm
  exact ⟨f, hlt, hf⟩

/-- **Gallai's 1963 Theorem**: If `G` is `k`-color-critical (`¬ Colorable adj G (k - 1)`,
`∀ v ∈ G, Colorable adj (G.erase v) (k - 1)`) and `G.card ≤ 2 * k - 2`, then `(G, adj)` is DISCONNECTED
(`2 ≤ (comps G adj).card`)! -/
theorem gallai_disconnected_complement {α : Type*} [DecidableEq α] {G : Finset α} {adj : α → α → Prop}
    (hadj_symm : ∀ x y, adj x y → adj y x)
    {k : ℕ} (hk : 1 ≤ k) (hcard : G.card ≤ 2 * k - 2)
    (hbad : ¬ Colorable adj G (k - 1))
    (hcrit : ∀ v ∈ G, Colorable adj (G.erase v) (k - 1)) :
    2 ≤ (comps G adj).card := by
  have hGne : G.Nonempty := by
    by_contra h
    have h0 : G = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
    subst h0; exact hbad ⟨fun _ => 0, fun _ hx => (Finset.notMem_empty _ hx).elim,
      fun _ hx => (Finset.notMem_empty _ hx).elim⟩
  have hcol_k : Colorable adj G k := by
    obtain ⟨v0, hv0⟩ := hGne
    have h1 := hcrit v0 hv0
    have h2 : Colorable adj ({v0} : Finset α) 1 :=
      ⟨fun _ => 0, fun _ _ => Nat.zero_lt_one,
        fun x hx y hy hxy _ => (hxy ((Finset.mem_singleton.mp hx).trans (Finset.mem_singleton.mp hy).symm)).elim⟩
    have hun : G.erase v0 ∪ {v0} = G := by
      ext x; simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_singleton]
      by_cases h : x = v0 <;> simp [h, hv0]
    have h3 := colorable_union h1 h2
    rw [hun] at h3
    exact colorable_of_le (by omega) h3
  let sCard (c : α → ℕ) : ℕ :=
    ((Finset.range k).filter fun j => (G.filter fun x => c x = j).card = 1).card
  have hex_s : ∃ s : ℕ, ∃ c : α → ℕ,
      (∀ x ∈ G, c x < k) ∧ (∀ x ∈ G, ∀ y ∈ G, x ≠ y → ¬ adj x y → c x ≠ c y) ∧ sCard c = s := by
    obtain ⟨c, hlt, hc⟩ := hcol_k; exact ⟨sCard c, c, hlt, hc, rfl⟩
  let sMin := Nat.find hex_s
  obtain ⟨c, hclt, hc, hs_eq⟩ := Nat.find_spec hex_s
  have hs_min : ∀ c' : α → ℕ, (∀ x ∈ G, c' x < k) →
      (∀ x ∈ G, ∀ y ∈ G, x ≠ y → ¬ adj x y → c' x ≠ c' y) → sMin ≤ sCard c' :=
    fun c' h1 h2 => Nat.find_min' hex_s ⟨c', h1, h2, rfl⟩
  let Cl (j : ℕ) : Finset α := G.filter fun x => c x = j
  have hCl_pos : ∀ j < k, 1 ≤ (Cl j).card := by
    intro j hjk
    by_contra h0
    have hnot : j ∉ G.image c := by
      intro hj; obtain ⟨x, hxG, hcx⟩ := Finset.mem_image.mp hj
      have hpos : 0 < (Cl j).card := Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨hxG, hcx⟩⟩; omega
    have hsub : G.image c ⊆ (Finset.range k).erase j := fun i hi => by
      obtain ⟨x, hxG, rfl⟩ := Finset.mem_image.mp hi
      exact Finset.mem_erase.mpr ⟨fun h => hnot (h ▸ hi), Finset.mem_range.mpr (hclt x hxG)⟩
    have hle : (G.image c).card ≤ k - 1 := by
      have h1 := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem (Finset.mem_range.mpr hjk), Finset.card_range] at h1
      exact h1
    exact hbad (colorable_of_le hle (colorable_card_classes hc))
  let J1 := (Finset.range k).filter fun j => (Cl j).card = 1
  let J2 := (Finset.range k).filter fun j => (Cl j).card = 2
  let J3 := (Finset.range k).filter fun j => 3 ≤ (Cl j).card
  let S := G.filter fun x => (Cl (c x)).card = 1
  let T := G.filter fun x => (Cl (c x)).card = 2
  let R := G.filter fun x => 3 ≤ (Cl (c x)).card
  have hJ_card : J1.card + J2.card + J3.card = k := by
    have hdisj12 : Disjoint J1 J2 := by rw [Finset.disjoint_left]; intro j h1 h2; simp [J1, J2] at h1 h2; omega
    have hdisj13 : Disjoint J1 J3 := by rw [Finset.disjoint_left]; intro j h1 h3; simp [J1, J3] at h1 h3; omega
    have hdisj23 : Disjoint J2 J3 := by rw [Finset.disjoint_left]; intro j h2 h3; simp [J2, J3] at h2 h3; omega
    have hun : J1 ∪ J2 ∪ J3 = Finset.range k := by
      ext j; simp only [J1, J2, J3, Finset.mem_union, Finset.mem_filter, Finset.mem_range]
      constructor
      · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
      · intro hjk
        have hpos := hCl_pos j hjk
        by_cases h1 : (Cl j).card = 1; · exact Or.inl (Or.inl ⟨hjk, h1⟩)
        by_cases h2 : (Cl j).card = 2; · exact Or.inl (Or.inr ⟨hjk, h2⟩)
        exact Or.inr ⟨hjk, by omega⟩
    have := congrArg Finset.card hun
    rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hdisj13, hdisj23⟩),
        Finset.card_union_of_disjoint hdisj12, Finset.card_range] at this
    exact this
  have hCl_disj : ∀ j1 j2, j1 ≠ j2 → Disjoint (Cl j1) (Cl j2) := fun j1 j2 hne => by
    rw [Finset.disjoint_left]; intro x h1 h2
    exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  have hS_card : S.card = J1.card := by
    have h1 : S = J1.biUnion Cl := by
      ext x; simp only [S, J1, Cl, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_range]
      constructor
      · rintro ⟨hxG, h1⟩; exact ⟨c x, ⟨hclt x hxG, h1⟩, hxG, rfl⟩
      · rintro ⟨j, ⟨_, hj⟩, hxG, rfl⟩; exact ⟨hxG, hj⟩
    rw [h1, Finset.card_biUnion (fun j1 _ j2 _ hne => hCl_disj j1 j2 hne)]
    calc ∑ j ∈ J1, (Cl j).card = ∑ _j ∈ J1, 1 := Finset.sum_congr rfl fun j hj => (Finset.mem_filter.mp hj).2
      _ = J1.card := by simp
  have hT_card : T.card = 2 * J2.card := by
    have h1 : T = J2.biUnion Cl := by
      ext x; simp only [T, J2, Cl, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_range]
      constructor
      · rintro ⟨hxG, h2⟩; exact ⟨c x, ⟨hclt x hxG, h2⟩, hxG, rfl⟩
      · rintro ⟨j, ⟨_, hj⟩, hxG, rfl⟩; exact ⟨hxG, hj⟩
    rw [h1, Finset.card_biUnion (fun j1 _ j2 _ hne => hCl_disj j1 j2 hne)]
    calc ∑ j ∈ J2, (Cl j).card = ∑ _j ∈ J2, 2 := Finset.sum_congr rfl fun j hj => (Finset.mem_filter.mp hj).2
      _ = 2 * J2.card := by simp [mul_comm]
  have hR_ge : 3 * J3.card ≤ R.card := by
    have h1 : R = J3.biUnion Cl := by
      ext x; simp only [R, J3, Cl, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_range]
      constructor
      · rintro ⟨hxG, h3⟩; exact ⟨c x, ⟨hclt x hxG, h3⟩, hxG, rfl⟩
      · rintro ⟨j, ⟨_, hj⟩, hxG, rfl⟩; exact ⟨hxG, hj⟩
    rw [h1, Finset.card_biUnion (fun j1 _ j2 _ hne => hCl_disj j1 j2 hne)]
    calc 3 * J3.card = ∑ _j ∈ J3, 3 := by simp [mul_comm]
      _ ≤ ∑ j ∈ J3, (Cl j).card := Finset.sum_le_sum fun j hj => (Finset.mem_filter.mp hj).2
  have hST_disj : Disjoint S T := by rw [Finset.disjoint_left]; intro x h1 h2; simp [S, T] at h1 h2; omega
  have hSR_disj : Disjoint S R := by rw [Finset.disjoint_left]; intro x h1 h3; simp [S, R] at h1 h3; omega
  have hTR_disj : Disjoint T R := by rw [Finset.disjoint_left]; intro x h2 h3; simp [T, R] at h2 h3; omega
  have hSTR_un : S ∪ T ∪ R = G := by
    ext x; simp only [S, T, R, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
    · intro hxG
      have hpos := hCl_pos (c x) (hclt x hxG)
      by_cases h1 : (Cl (c x)).card = 1; · exact Or.inl (Or.inl ⟨hxG, h1⟩)
      by_cases h2 : (Cl (c x)).card = 2; · exact Or.inl (Or.inr ⟨hxG, h2⟩)
      exact Or.inr ⟨hxG, by omega⟩
  have hG_sum : S.card + T.card + R.card = G.card := by
    rw [← hSTR_un, Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hSR_disj, hTR_disj⟩),
        Finset.card_union_of_disjoint hST_disj]
  have hS_ge2 : 2 ≤ S.card := by omega
  let H0 := S ∪ T
  have hH0_card : H0.card = S.card + T.card := Finset.card_union_of_disjoint hST_disj
  have hH0R_disj : Disjoint H0 R := Finset.disjoint_union_left.mpr ⟨hSR_disj, hTR_disj⟩
  have hH0R_un : H0 ∪ R = G := hSTR_un
  have hR_col : Colorable adj R J3.card := by
    have hsub : R.image c ⊆ J3 := by
      intro j hj; obtain ⟨x, hxR, rfl⟩ := Finset.mem_image.mp hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hclt x (Finset.mem_filter.mp hxR).1), (Finset.mem_filter.mp hxR).2⟩
    exact colorable_of_le (Finset.card_le_card hsub)
      (colorable_card_classes fun x hx y hy => hc x (Finset.mem_filter.mp hx).1 y (Finset.mem_filter.mp hy).1)
  have hT_partner : ∀ x ∈ T, ∃ y ∈ T, y ≠ x ∧ c y = c x ∧ adj x y := by
    intro x hxT
    obtain ⟨hxG, hc2⟩ := Finset.mem_filter.mp hxT
    have hxC : x ∈ Cl (c x) := Finset.mem_filter.mpr ⟨hxG, rfl⟩
    have her : ((Cl (c x)).erase x).card = 1 := by
      have := Finset.card_erase_add_one hxC; omega
    obtain ⟨y, hy⟩ := Finset.card_pos.mp (by omega : 0 < ((Cl (c x)).erase x).card)
    obtain ⟨hyx, hyC⟩ := Finset.mem_erase.mp hy
    obtain ⟨hyG, hcy⟩ := Finset.mem_filter.mp hyC
    have hyT : y ∈ T := Finset.mem_filter.mpr ⟨hyG, by rw [hcy]; exact hc2⟩
    have hadj : adj x y := by
      by_contra hna; exact hc x hxG y hyG hyx.symm hna hcy.symm
    exact ⟨y, hyT, hyx, hcy, hadj⟩
  have hT_uniq : ∀ x ∈ T, ∀ y ∈ T, ∀ z ∈ T, y ≠ x → c y = c x → z ≠ x → c z = c x → y = z := by
    intro x hxT y hyT z hzT hyx hcy hzx hcz
    obtain ⟨hxG, hc2⟩ := Finset.mem_filter.mp hxT
    have hxC : x ∈ Cl (c x) := Finset.mem_filter.mpr ⟨hxG, rfl⟩
    have hy_in : y ∈ (Cl (c x)).erase x := Finset.mem_erase.mpr ⟨hyx, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hyT).1, hcy⟩⟩
    have hz_in : z ∈ (Cl (c x)).erase x := Finset.mem_erase.mpr ⟨hzx, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hzT).1, hcz⟩⟩
    have hcard_er : ((Cl (c x)).erase x).card + 1 = (Cl (c x)).card := Finset.card_erase_add_one hxC
    exact Finset.card_le_one.mp (by omega : ((Cl (c x)).erase x).card ≤ 1) y hy_in z hz_in
  let m0 : α → α := fun x => if h : x ∈ T then (hT_partner x h).choose else x
  have hm0 : IsMatch H0 adj m0 ∧ cov H0 m0 = T := by
    have hm0_spec : ∀ x (hx : x ∈ T), m0 x ∈ T ∧ m0 x ≠ x ∧ c (m0 x) = c x ∧ adj x (m0 x) := by
      intro x hx; dsimp only [m0]; rw [dif_pos hx]; exact (hT_partner x hx).choose_spec
    refine ⟨⟨fun x => ?_, fun x hx => ?_⟩, ?_⟩
    · by_cases hxT : x ∈ T
      · obtain ⟨hyT, hyx, hcy, _⟩ := hm0_spec x hxT
        obtain ⟨hzT, hzy, hcz, _⟩ := hm0_spec (m0 x) hyT
        exact hT_uniq (m0 x) hyT (m0 (m0 x)) hzT x hxT hzy hcz hyx.symm hcy.symm
      · simp [m0, hxT]
    · by_cases hxT : x ∈ T
      · obtain ⟨hyT, _, _, hadj⟩ := hm0_spec x hxT
        exact ⟨Finset.mem_union_right _ hxT, Finset.mem_union_right _ hyT, hadj⟩
      · simp [m0, hxT] at hx
    · ext x; simp only [cov, Finset.mem_filter, H0, Finset.mem_union]
      constructor
      · rintro ⟨_, hne⟩
        by_contra hxNT; simp [m0, hxNT] at hne
      · intro hxT; exact ⟨Or.inr hxT, (hm0_spec x hxT).2.1⟩
  have hm0_max : (cov H0 m0).card = maxCov H0 adj := by
    apply le_antisymm (le_maxCov hm0.1)
    obtain ⟨m1, hm1, hm1c⟩ := exists_maxMatch H0 adj
    rw [← hm1c]
    by_contra hlt
    have hev0 := cov_card_even hm0.1
    have hev1 := cov_card_even hm1
    have hge2 : (cov H0 m0).card + 2 ≤ (cov H0 m1).card := by
      rcases hev0 with ⟨r0, hr0⟩; rcases hev1 with ⟨r1, hr1⟩; omega
    have hcol_G := colorable_union (colorable_of_match hm1) hR_col
    rw [hH0R_un] at hcol_G
    have hcov_le : (cov H0 m1).card ≤ H0.card := Finset.card_filter_le _ _
    rw [hm0.2] at hge2
    exact hbad (colorable_of_le (by omega) hcol_G)
  obtain ⟨⟨hDH0, hAH0, hCH0, hDA, hDC, hAC, hDAC_un⟩, hDC_sep, hK_fc, hC_perf, hmc_eq, htight⟩ :=
    gallai_edmonds (G := H0) hadj_symm
  let D := geD H0 adj; let A := geA H0 adj; let C := geC H0 adj
  obtain ⟨hcp1, hcp2, hcp3, hcp4⟩ := comps_partition (G := D) hadj_symm
  -- Key Step 1: NO adj-edges between D and R!
  have hDR_sep : ∀ z ∈ D, ∀ w ∈ R, ¬ adj z w := by
    intro z hzD w hwR hzw
    obtain ⟨hzH0, mz, hmz, hmzc, hmzz⟩ := Finset.mem_filter.mp hzD
    have hmz_cov_eq : (cov H0 mz).card = T.card := by rw [hmzc, ← hm0_max, hm0.2]
    have hmz' : IsMatch (H0.erase z) adj mz :=
      ⟨hmz.1, fun x hx => by
        obtain ⟨h1, h2, h3⟩ := hmz.2 x hx
        have hxz : x ≠ z := fun h => hx (h ▸ hmzz)
        have hmxz : mz x ≠ z := fun h => hxz (by have := congrArg mz h; rwa [hmz.1, hmzz] at this)
        exact ⟨Finset.mem_erase.mpr ⟨hxz, h1⟩, Finset.mem_erase.mpr ⟨hmxz, h2⟩, h3⟩⟩
    have hcov_er : cov (H0.erase z) mz = cov H0 mz := by
      ext x; simp only [cov, Finset.mem_filter, Finset.mem_erase]
      exact ⟨fun ⟨⟨_, h1⟩, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨⟨fun he => h2 (he ▸ hmzz), h1⟩, h2⟩⟩
    obtain ⟨fH, hfH_lt, hfH, hsH⟩ := match_coloring_with_singletons hmz'
    have hH0_er_card : (H0.erase z).card + 1 = H0.card := Finset.card_erase_add_one hzH0
    let tH := (H0.erase z).card - (cov (H0.erase z) mz).card / 2
    have htH_eq : tH + J3.card + 1 = k := by
      dsimp only [tH]; rw [hcov_er, hmz_cov_eq]; omega
    let eJ3 : J3 ≃ Fin J3.card := Fintype.equivFinOfCardEq (Fintype.card_coe J3)
    let c' : α → ℕ := fun x =>
      if x ∈ H0.erase z then fH x
      else if hxR : x ∈ R.erase w then
        tH + (eJ3 ⟨c x, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hclt x (Finset.mem_filter.mp (Finset.mem_of_mem_erase hxR)).1),
          (Finset.mem_filter.mp (Finset.mem_of_mem_erase hxR)).2⟩⟩).1
      else tH + J3.card
    have hc'_lt : ∀ x ∈ G, c' x < k := by
      intro x _; dsimp only [c']
      by_cases hxH : x ∈ H0.erase z
      · rw [if_pos hxH]; have := hfH_lt x hxH; dsimp only [tH] at htH_eq; omega
      · rw [if_neg hxH]
        by_cases hxR : x ∈ R.erase w
        · rw [dif_pos hxR]; exact Nat.add_lt_of_lt_sub' (by
            have := (eJ3 ⟨c x, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hclt x (Finset.mem_filter.mp (Finset.mem_of_mem_erase hxR)).1),
              (Finset.mem_filter.mp (Finset.mem_of_mem_erase hxR)).2⟩⟩).2; omega)
        · rw [dif_neg hxR]; omega
    have hc'_prop : ∀ x ∈ G, ∀ y ∈ G, x ≠ y → ¬ adj x y → c' x ≠ c' y := by
      intro x hxG y hyG hxy hna heq; dsimp only [c'] at heq
      by_cases hxH : x ∈ H0.erase z <;> by_cases hyH : y ∈ H0.erase z
      · rw [if_pos hxH, if_pos hyH] at heq; exact hfH x hxH y hyH hxy hna heq
      · rw [if_pos hxH, if_neg hyH] at heq
        have hlt_x := hfH_lt x hxH; dsimp only [tH] at heq
        by_cases hyR : y ∈ R.erase w
        · rw [dif_pos hyR] at heq; omega
        · rw [dif_neg hyR] at heq; omega
      · rw [if_neg hxH, if_pos hyH] at heq
        have hlt_y := hfH_lt y hyH; dsimp only [tH] at heq
        by_cases hxR : x ∈ R.erase w
        · rw [dif_pos hxR] at heq; omega
        · rw [dif_neg hxR] at heq; omega
      · rw [if_neg hxH, if_neg hyH] at heq
        by_cases hxR : x ∈ R.erase w <;> by_cases hyR : y ∈ R.erase w
        · rw [dif_pos hxR, dif_pos hyR] at heq
          have hcx3 : c x ∈ J3 := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hclt x (Finset.mem_filter.mp (Finset.mem_of_mem_erase hxR)).1),
            (Finset.mem_filter.mp (Finset.mem_of_mem_erase hxR)).2⟩
          have hcy3 : c y ∈ J3 := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hclt y (Finset.mem_filter.mp (Finset.mem_of_mem_erase hyR)).1),
            (Finset.mem_filter.mp (Finset.mem_of_mem_erase hyR)).2⟩
          have hval : (eJ3 ⟨c x, hcx3⟩).1 = (eJ3 ⟨c y, hcy3⟩).1 := by omega
          exact hc x hxG y hyG hxy hna (congrArg Subtype.val (eJ3.injective (Fin.ext hval)))
        · rw [dif_pos hxR, dif_neg hyR] at heq
          have hcx3 : c x ∈ J3 := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hclt x (Finset.mem_filter.mp (Finset.mem_of_mem_erase hxR)).1),
            (Finset.mem_filter.mp (Finset.mem_of_mem_erase hxR)).2⟩
          have := (eJ3 ⟨c x, hcx3⟩).2; omega
        · rw [dif_neg hxR, dif_pos hyR] at heq
          have hcy3 : c y ∈ J3 := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hclt y (Finset.mem_filter.mp (Finset.mem_of_mem_erase hyR)).1),
            (Finset.mem_filter.mp (Finset.mem_of_mem_erase hyR)).2⟩
          have := (eJ3 ⟨c y, hcy3⟩).2; omega
        · have hxz_or_w : x = z ∨ x = w := by
            rw [← hH0R_un] at hxG
            rcases Finset.mem_union.mp hxG with hx0 | hx1
            · left; by_contra hne; exact hxH (Finset.mem_erase.mpr ⟨hne, hx0⟩)
            · right; by_contra hne; exact hxR (Finset.mem_erase.mpr ⟨hne, hx1⟩)
          have hyz_or_w : y = z ∨ y = w := by
            rw [← hH0R_un] at hyG
            rcases Finset.mem_union.mp hyG with hy0 | hy1
            · left; by_contra hne; exact hyH (Finset.mem_erase.mpr ⟨hne, hy0⟩)
            · right; by_contra hne; exact hyR (Finset.mem_erase.mpr ⟨hne, hy1⟩)
          rcases hxz_or_w with hxz | hxw <;> rcases hyz_or_w with hyz | hyw
          · exact hxy (hxz.trans hyz.symm)
          · rw [hxz, hyw] at hna; exact hna hzw
          · rw [hxw, hyz] at hna; exact hna (hadj_symm z w hzw)
          · exact hxy (hxw.trans hyw.symm)
    have hs_c' : sCard c' ≤ S.card - 1 := by
      have hsub : ((Finset.range k).filter fun j => (G.filter fun x => c' x = j).card = 1) ⊆
          (Finset.range tH).filter fun j => ((H0.erase z).filter fun x => fH x = j).card = 1 := by
        intro j hj
        obtain ⟨hjR, hj1⟩ := Finset.mem_filter.mp hj
        have hjk : j < k := Finset.mem_range.mp hjR
        by_cases hjlt : j < tH
        · refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hjlt, ?_⟩
          have hfeq : (H0.erase z).filter (fun x => fH x = j) = G.filter (fun x => c' x = j) := by
            ext x; simp only [Finset.mem_filter, c']
            constructor
            · rintro ⟨hxH, hfx⟩
              exact ⟨hH0R_un ▸ Finset.mem_union_left _ (Finset.mem_of_mem_erase hxH), by rw [if_pos hxH]; exact hfx⟩
            · rintro ⟨_, hcx⟩
              have hxH : x ∈ H0.erase z := by
                by_contra hnot; rw [if_neg hnot] at hcx
                by_cases hxR : x ∈ R.erase w
                · rw [dif_pos hxR] at hcx; omega
                · rw [dif_neg hxR] at hcx; omega
              rw [if_pos hxH] at hcx; exact ⟨hxH, hcx⟩
          rw [hfeq]; exact hj1
        · exfalso
          by_cases hjmid : j < tH + J3.card
          · let idx : Fin J3.card := ⟨j - tH, by omega⟩
            let j3 : ℕ := (eJ3.symm idx).1
            have hj3_mem : j3 ∈ J3 := (eJ3.symm idx).2
            have hj3_ge3 : 3 ≤ (Cl j3).card := (Finset.mem_filter.mp hj3_mem).2
            have hsub_cl : (Cl j3).erase w ⊆ G.filter fun x => c' x = j := by
              intro x hx
              obtain ⟨hxw, hxC⟩ := Finset.mem_erase.mp hx
              obtain ⟨hxG, hcx⟩ := Finset.mem_filter.mp hxC
              have hxR : x ∈ R.erase w := Finset.mem_erase.mpr ⟨hxw, Finset.mem_filter.mpr ⟨hxG, by rw [hcx]; exact hj3_ge3⟩⟩
              have hxNH : x ∉ H0.erase z := fun h => Finset.disjoint_left.mp hH0R_disj (Finset.mem_of_mem_erase h) (Finset.mem_of_mem_erase hxR)
              refine Finset.mem_filter.mpr ⟨hxG, ?_⟩
              dsimp only [c']; rw [if_neg hxNH, dif_pos hxR]
              have heq_sub : (⟨c x, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hclt x (Finset.mem_filter.mp (Finset.mem_of_mem_erase hxR)).1),
                  (Finset.mem_filter.mp (Finset.mem_of_mem_erase hxR)).2⟩⟩ : J3) = eJ3.symm idx := Subtype.ext hcx
              have hval : (eJ3 ⟨c x, _⟩).1 = idx.1 := congrArg Fin.val (by rw [heq_sub, Equiv.apply_symm_apply])
              rw [hval]; dsimp only [idx]; omega
            have hge2 : 2 ≤ ((Cl j3).erase w).card := by
              by_cases hwC : w ∈ Cl j3
              · have := Finset.card_erase_add_one hwC; omega
              · rw [Finset.erase_eq_of_notMem hwC]; omega
            have := Finset.card_le_card hsub_cl; omega
          · have hzw_ne : z ≠ w := fun h => Finset.disjoint_left.mp hH0R_disj hzH0 (h ▸ hwR)
            have hjtop : j = tH + J3.card := by omega
            have hz_in : z ∈ G.filter fun x => c' x = j := by
              refine Finset.mem_filter.mpr ⟨hH0R_un ▸ Finset.mem_union_left _ hzH0, ?_⟩
              have hzNH : z ∉ H0.erase z := Finset.notMem_erase z H0
              have hzNR : z ∉ R.erase w := fun h => Finset.disjoint_left.mp hH0R_disj hzH0 (Finset.mem_of_mem_erase h)
              dsimp only [c']; rw [if_neg hzNH, dif_neg hzNR, hjtop]
            have hw_in : w ∈ G.filter fun x => c' x = j := by
              refine Finset.mem_filter.mpr ⟨hH0R_un ▸ Finset.mem_union_right _ hwR, ?_⟩
              have hwNH : w ∉ H0.erase z := fun h => Finset.disjoint_left.mp hH0R_disj (Finset.mem_of_mem_erase h) hwR
              have hwNR : w ∉ R.erase w := Finset.notMem_erase w R
              dsimp only [c']; rw [if_neg hwNH, dif_neg hwNR, hjtop]
            have := Finset.one_lt_card.mpr ⟨z, hz_in, w, hw_in, hzw_ne⟩; omega
      have h1 := Finset.card_le_card hsub
      have hsH' : ((Finset.range tH).filter fun j => ((H0.erase z).filter fun x => fH x = j).card = 1).card ≤
          (H0.erase z).card - T.card := by
        dsimp only [tH]; rw [← hmz_cov_eq, ← hcov_er]; exact hsH
      dsimp only [sCard]
      omega
    have hmin_le := hs_min c' hc'_lt hc'_prop
    have hsMin_eq : sMin = S.card := by
      dsimp only [sMin]; rw [← hs_eq, hS_card]
    omega
  -- Key Step 2: Chromatic lower bound on every K ∈ comps D adj!
  have hK_chi : ∀ K ∈ comps D adj, ∀ t, Colorable adj K t → K.card / 2 + 1 ≤ t := by
    intro K hK t hcolK
    obtain ⟨hKD, ⟨z, hzK⟩, _⟩ := hcp1 K hK
    have hzD : z ∈ D := hKD hzK
    obtain ⟨hzH0, mz, hmz, hmzc, hmzz⟩ := Finset.mem_filter.mp hzD
    have hmz_cov_eq : (cov H0 mz).card = T.card := by rw [hmzc, ← hm0_max, hm0.2]
    have hmzK : ∀ x ∈ K, mz x ∈ K := (htight mz hmz hmzc).2 K hK z hzK hmzz
    have hmz_out : IsMatch (H0 \ K) adj (fun x => if x ∈ H0 \ K then mz x else x) := by
      have hout_cl : ∀ x ∈ H0 \ K, mz x ∈ H0 \ K := by
        intro x hx
        obtain ⟨hxH0, hxNK⟩ := Finset.mem_sdiff.mp hx
        refine Finset.mem_sdiff.mpr ⟨?_, fun hmxK => hxNK (by rw [← hmz.1 x]; exact hmzK (mz x) hmxK)⟩
        by_cases h : mz x = x
        · rw [h]; exact hxH0
        · exact (hmz.2 x h).2.1
      refine ⟨fun x => ?_, fun x hx => ?_⟩
      · dsimp only
        by_cases h : x ∈ H0 \ K
        · rw [if_pos h, if_pos (hout_cl x h), hmz.1]
        · rw [if_neg h, if_neg h]
      · dsimp only at hx ⊢
        by_cases h : x ∈ H0 \ K
        · rw [if_pos h] at hx ⊢; exact ⟨h, hout_cl x h, (hmz.2 x hx).2.2⟩
        · rw [if_neg h] at hx; exact (hx rfl).elim
    have hcov_split : (cov H0 mz).card = (K.filter fun x => mz x ≠ x).card +
        (cov (H0 \ K) (fun x => if x ∈ H0 \ K then mz x else x)).card := by
      have h1 : cov (H0 \ K) (fun x => if x ∈ H0 \ K then mz x else x) = (H0 \ K).filter fun x => mz x ≠ x := by
        ext x; simp only [cov, Finset.mem_filter]
        exact ⟨fun ⟨hx, h⟩ => ⟨hx, by rwa [if_pos hx] at h⟩, fun ⟨hx, h⟩ => ⟨hx, by rwa [if_pos hx]⟩⟩
      rw [h1, ← Finset.card_union_of_disjoint (Finset.disjoint_filter_filter Finset.disjoint_sdiff)]
      congr 1; ext x; simp only [cov, Finset.mem_filter, Finset.mem_union, Finset.mem_sdiff]
      have hKH0 : K ⊆ H0 := hKD.trans hDH0
      constructor
      · rintro ⟨hxH0, hne⟩
        by_cases hxK : x ∈ K; exact Or.inl ⟨hxK, hne⟩; exact Or.inr ⟨⟨hxH0, hxK⟩, hne⟩
      · rintro (⟨hxK, hne⟩ | ⟨⟨hxH0, _⟩, hne⟩); exact ⟨hKH0 hxK, hne⟩; exact ⟨hxH0, hne⟩
    have hK_cov_le : (K.filter fun x => mz x ≠ x).card ≤ K.card - 1 := by
      have hsub : K.filter (fun x => mz x ≠ x) ⊆ K.erase z := fun x hx =>
        Finset.mem_erase.mpr ⟨fun he => (Finset.mem_filter.mp hx).2 (he ▸ hmzz), (Finset.mem_filter.mp hx).1⟩
      have := Finset.card_le_card hsub; have := Finset.card_erase_add_one hzK; omega
    have hcol_all := colorable_union hcolK (colorable_union (colorable_of_match hmz_out) hR_col)
    have hun_all : K ∪ ((H0 \ K) ∪ R) = G := by
      rw [← Finset.union_assoc, Finset.union_sdiff_of_subset (hKD.trans hDH0), hH0R_un]
    rw [hun_all] at hcol_all
    by_contra hlt
    have hKH0_card : (H0 \ K).card + K.card = H0.card := Finset.card_sdiff_add_card_eq_card (hKD.trans hDH0)
    have hoddK := (hK_fc K hK).2
    have hcov_out_le : (cov (H0 \ K) (fun x => if x ∈ H0 \ K then mz x else x)).card ≤ (H0 \ K).card :=
      Finset.card_filter_le _ _
    have hcov_out_ev := cov_card_even hmz_out
    rcases hoddK with ⟨s, hs⟩; rcases hcov_out_ev with ⟨r0, hr0⟩
    exact hbad (colorable_of_le (by omega) hcol_all)
  -- Key Step 3: Chromatic lower bound on `C ∪ R`!
  have hCR_chi : ∀ t, Colorable adj (C ∪ R) t → C.card / 2 + J3.card ≤ t := by
    intro t hcolCR
    have hm0C : ∀ x ∈ C, m0 x ∈ C ∧ m0 x ≠ x := (htight m0 hm0.1 hm0_max).1
    have hm0_out : IsMatch (H0 \ C) adj (fun x => if x ∈ H0 \ C then m0 x else x) := by
      have hout_cl : ∀ x ∈ H0 \ C, m0 x ∈ H0 \ C := by
        intro x hx
        obtain ⟨hxH0, hxNC⟩ := Finset.mem_sdiff.mp hx
        refine Finset.mem_sdiff.mpr ⟨?_, fun hmxC => hxNC (by rw [← hm0.1.1 x]; exact (hm0C (m0 x) hmxC).1)⟩
        by_cases h : m0 x = x
        · rw [h]; exact hxH0
        · exact (hm0.1.2 x h).2.1
      refine ⟨fun x => ?_, fun x hx => ?_⟩
      · dsimp only
        by_cases h : x ∈ H0 \ C
        · rw [if_pos h, if_pos (hout_cl x h), hm0.1.1]
        · rw [if_neg h, if_neg h]
      · dsimp only at hx ⊢
        by_cases h : x ∈ H0 \ C
        · rw [if_pos h] at hx ⊢; exact ⟨h, hout_cl x h, (hm0.1.2 x hx).2.2⟩
        · rw [if_neg h] at hx; exact (hx rfl).elim
    have hcov_split : (cov H0 m0).card = C.card + (cov (H0 \ C) (fun x => if x ∈ H0 \ C then m0 x else x)).card := by
      have h1 : cov (H0 \ C) (fun x => if x ∈ H0 \ C then m0 x else x) = (H0 \ C).filter fun x => m0 x ≠ x := by
        ext x; simp only [cov, Finset.mem_filter]
        exact ⟨fun ⟨hx, h⟩ => ⟨hx, by rwa [if_pos hx] at h⟩, fun ⟨hx, h⟩ => ⟨hx, by rwa [if_pos hx]⟩⟩
      have h2 : (C.filter fun x => m0 x ≠ x).card = C.card := by
        congr 1; ext x; simp only [Finset.mem_filter, and_iff_left_iff_imp]; exact fun hx => (hm0C x hx).2
      rw [h1, ← h2, ← Finset.card_union_of_disjoint (Finset.disjoint_filter_filter Finset.disjoint_sdiff)]
      congr 1; ext x; simp only [cov, Finset.mem_filter, Finset.mem_union, Finset.mem_sdiff]
      constructor
      · rintro ⟨hxH0, hne⟩
        by_cases hxC : x ∈ C; exact Or.inl ⟨hxC, hne⟩; exact Or.inr ⟨⟨hxH0, hxC⟩, hne⟩
      · rintro (⟨hxC, hne⟩ | ⟨⟨hxH0, _⟩, hne⟩); exact ⟨hCH0 hxC, hne⟩; exact ⟨hxH0, hne⟩
    have hcol_all := colorable_union hcolCR (colorable_of_match hm0_out)
    have hun_all : (C ∪ R) ∪ (H0 \ C) = G := by
      ext x; simp only [Finset.mem_union, Finset.mem_sdiff, ← hH0R_un]
      by_cases hxC : x ∈ C
      · simp [hxC, hCH0 hxC]
      · simp [hxC]; tauto
    rw [hun_all] at hcol_all
    by_contra hlt
    have hCH0_card : (H0 \ C).card + C.card = H0.card := Finset.card_sdiff_add_card_eq_card hCH0
    have hevC := hC_perf.2
    have hcov_out_le : (cov (H0 \ C) (fun x => if x ∈ H0 \ C then m0 x else x)).card ≤ (H0 \ C).card :=
      Finset.card_filter_le _ _
    rcases hevC with ⟨rC, hrC⟩
    rw [hm0.2] at hcov_split
    exact hbad (colorable_of_le (by omega) hcol_all)
  -- Key Step 4: Join chromatic lower bound on `G \ A` gives `∀ t, Colorable adj (G \ A) t → k ≤ t`!
  have hGA_chi : ∀ t, Colorable adj (G \ A) t → k ≤ t := by
    intro t ⟨f, hflt, hf⟩
    have hK_sub : ∀ K ∈ comps D adj, K ⊆ G \ A := fun K hK x hx =>
      Finset.mem_sdiff.mpr ⟨hH0R_un ▸ Finset.mem_union_left _ (hDH0 ((hcp1 K hK).1 hx)),
        fun hxA => Finset.disjoint_left.mp hDA ((hcp1 K hK).1 hx) hxA⟩
    have hCR_sub : C ∪ R ⊆ G \ A := fun x hx => by
      rcases Finset.mem_union.mp hx with hxC | hxR
      · exact Finset.mem_sdiff.mpr ⟨hH0R_un ▸ Finset.mem_union_left _ (hCH0 hxC),
          fun hxA => Finset.disjoint_left.mp hAC hxA hxC⟩
      · exact Finset.mem_sdiff.mpr ⟨hH0R_un ▸ Finset.mem_union_right _ hxR,
          fun hxA => Finset.disjoint_left.mp hH0R_disj (hAH0 hxA) hxR⟩
    have himg_K_disj : ∀ K1 ∈ comps D adj, ∀ K2 ∈ comps D adj, K1 ≠ K2 → Disjoint (K1.image f) (K2.image f) := by
      intro K1 hK1 K2 hK2 hne
      rw [Finset.disjoint_left]
      intro col hc1 hc2
      obtain ⟨x, hx1, rfl⟩ := Finset.mem_image.mp hc1
      obtain ⟨y, hy2, hfy⟩ := Finset.mem_image.mp hc2
      have hxy : x ≠ y := fun h => Finset.disjoint_left.mp (hcp2 K1 hK1 K2 hK2 hne) hx1 (h ▸ hy2)
      have hna : ¬ adj x y :=
        (hcp1 K1 hK1).2.2 x hx1 y (Finset.mem_sdiff.mpr ⟨(hcp1 K2 hK2).1 hy2,
          fun hy1 => Finset.disjoint_left.mp (hcp2 K1 hK1 K2 hK2 hne) hy1 hy2⟩)
      exact hf x (hK_sub K1 hK1 hx1) y (hK_sub K2 hK2 hy2) hxy hna hfy.symm
    have himg_K_CR_disj : ∀ K ∈ comps D adj, Disjoint (K.image f) ((C ∪ R).image f) := by
      intro K hK
      rw [Finset.disjoint_left]
      intro col hc1 hc2
      obtain ⟨x, hxK, rfl⟩ := Finset.mem_image.mp hc1
      obtain ⟨y, hyCR, hfy⟩ := Finset.mem_image.mp hc2
      have hxD : x ∈ D := (hcp1 K hK).1 hxK
      rcases Finset.mem_union.mp hyCR with hyC | hyR
      · have hxy : x ≠ y := fun h => Finset.disjoint_left.mp hDC hxD (h ▸ hyC)
        exact hf x (hK_sub K hK hxK) y (hCR_sub hyCR) hxy (hDC_sep x hxD y hyC) hfy.symm
      · have hxy : x ≠ y := fun h => Finset.disjoint_left.mp hH0R_disj (hDH0 hxD) (h ▸ hyR)
        exact hf x (hK_sub K hK hxK) y (hCR_sub hyCR) hxy (hDR_sep x hxD y hyR) hfy.symm
    have hdisj_union : Disjoint ((comps D adj).biUnion fun K => K.image f) ((C ∪ R).image f) := by
      rw [Finset.disjoint_biUnion_left]; exact himg_K_CR_disj
    have hall_sub : ((comps D adj).biUnion fun K => K.image f) ∪ (C ∪ R).image f ⊆ Finset.range t := by
      intro col hcol
      rcases Finset.mem_union.mp hcol with h1 | h2
      · obtain ⟨K, hK, hcolK⟩ := Finset.mem_biUnion.mp h1
        obtain ⟨x, hxK, rfl⟩ := Finset.mem_image.mp hcolK
        exact Finset.mem_range.mpr (hflt x (hK_sub K hK hxK))
      · obtain ⟨x, hxCR, rfl⟩ := Finset.mem_image.mp h2
        exact Finset.mem_range.mpr (hflt x (hCR_sub hxCR))
    have hcard_le : (∑ K ∈ comps D adj, (K.image f).card) + ((C ∪ R).image f).card ≤ t := by
      rw [← Finset.card_biUnion himg_K_disj, ← Finset.card_union_of_disjoint hdisj_union]
      exact (Finset.card_le_card hall_sub).trans (by simp)
    have hK_ge : ∀ K ∈ comps D adj, K.card / 2 + 1 ≤ (K.image f).card := fun K hK =>
      hK_chi K hK _ (colorable_card_classes fun x hx y hy => hf x (hK_sub K hK hx) y (hK_sub K hK hy))
    have hCR_ge : C.card / 2 + J3.card ≤ ((C ∪ R).image f).card :=
      hCR_chi _ (colorable_card_classes fun x hx y hy => hf x (hCR_sub hx) y (hCR_sub hy))
    have hsum_K : 2 * (∑ K ∈ comps D adj, (K.card / 2 + 1)) = D.card + (comps D adj).card := by
      rw [Finset.mul_sum]
      have hterm : ∀ K ∈ comps D adj, 2 * (K.card / 2 + 1) = K.card + 1 := fun K hK => by
        obtain ⟨s, hs⟩ := (hK_fc K hK).2; omega
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, hcp4, Finset.sum_const, smul_eq_mul, mul_one]
    have hDAC_card : D.card + A.card + C.card = H0.card := by
      rw [← hDAC_un, Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hDC, hAC⟩),
          Finset.card_union_of_disjoint hDA]
    have hsum_le := Finset.sum_le_sum hK_ge
    have hevC := hC_perf.2; rcases hevC with ⟨rC, hrC⟩
    have hmc_T : T.card + (comps D adj).card = D.card + C.card + 2 * A.card := by
      rw [← hm0.2, hm0_max]; exact hmc_eq
    omega
  -- Key Step 5: A MUST be empty!
  have hA_empty : A = ∅ := by
    by_contra hAne
    obtain ⟨a, haA⟩ := Finset.nonempty_iff_ne_empty.mpr hAne
    have haG : a ∈ G := hH0R_un ▸ Finset.mem_union_left _ (hAH0 haA)
    have hsub : G \ A ⊆ G.erase a := fun x hx =>
      Finset.mem_erase.mpr ⟨fun he => (Finset.mem_sdiff.mp hx).2 (he ▸ haA), (Finset.mem_sdiff.mp hx).1⟩
    have hle := hGA_chi (k - 1) (colorable_mono hsub (hcrit a haG))
    omega
  have hDAC_card : D.card + A.card + C.card = H0.card := by
    rw [← hDAC_un, Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hDC, hAC⟩),
        Finset.card_union_of_disjoint hDA]
  have hmc_T : T.card + (comps D adj).card = D.card + C.card + 2 * A.card := by
    rw [← hm0.2, hm0_max]; exact hmc_eq
  have hcomps_ge2 : 2 ≤ (comps D adj).card := by rw [hA_empty, Finset.card_empty] at hDAC_card hmc_T; omega
  have hD_sep_G : ∀ x ∈ D, ∀ y ∈ G \ D, ¬ adj x y := by
    intro x hxD y hy
    obtain ⟨hyG, hyND⟩ := Finset.mem_sdiff.mp hy
    rw [← hH0R_un] at hyG
    rcases Finset.mem_union.mp hyG with hyH0 | hyR
    · have hDC_un : D ∪ C = H0 := by
        have h1 : D ∪ A ∪ C = H0 := hDAC_un
        rw [hA_empty, Finset.union_empty] at h1
        exact h1
      rw [← hDC_un] at hyH0
      exact hDC_sep x hxD y ((Finset.mem_union.mp hyH0).resolve_left hyND)
    · exact hDR_sep x hxD y hyR
  have hsub_comps : comps D adj ⊆ comps G adj := by
    intro K hK
    obtain ⟨r, hrD, rfl⟩ := Finset.mem_image.mp hK
    have hrG : r ∈ G := hH0R_un ▸ Finset.mem_union_left _ (hDH0 hrD)
    have heq : compOf G adj r = compOf D adj r := by
      have hreach_eq : ∀ s, reachAdj G adj {r} s ⊆ D := by
        intro s
        induction s with
        | zero => exact Finset.singleton_subset_iff.mpr hrD
        | succ s ih =>
          intro u hu
          rcases Finset.mem_union.mp hu with h1 | h2
          · exact ih h1
          · obtain ⟨huG, v, hv, huv⟩ := Finset.mem_filter.mp h2
            by_contra huND
            exact hD_sep_G v (ih hv) u (Finset.mem_sdiff.mpr ⟨huG, huND⟩) (hadj_symm u v huv)
      have hstep_DG : ∀ s, reachAdj D adj {r} s ⊆ reachAdj G adj {r} s := by
        intro s
        induction s with
        | zero => exact Subset.rfl
        | succ s ih =>
          intro u hu
          rcases Finset.mem_union.mp hu with h1 | h2
          · exact Finset.mem_union_left _ (ih h1)
          · obtain ⟨huD, v, hv, huv⟩ := Finset.mem_filter.mp h2
            exact reachAdj_step_mem (hH0R_un ▸ Finset.mem_union_left _ (hDH0 huD)) (ih hv) huv
      have hstep_GD : ∀ s, reachAdj G adj {r} s ⊆ reachAdj D adj {r} s := by
        intro s
        induction s with
        | zero => exact Subset.rfl
        | succ s ih =>
          intro u hu
          rcases Finset.mem_union.mp hu with h1 | h2
          · exact Finset.mem_union_left _ (ih h1)
          · obtain ⟨huG, v, hv, huv⟩ := Finset.mem_filter.mp h2
            have huD : u ∈ D := hreach_eq (s + 1) (reachAdj_step_mem huG hv huv)
            exact reachAdj_step_mem huD (ih hv) huv
      have hDG_card : D.card ≤ G.card := Finset.card_le_card (hDH0.trans (hH0R_un ▸ Finset.subset_union_left))
      have hfixD : ∀ t, reachAdj D adj {r} (D.card + t) = compOf D adj r := by
        intro t
        induction t with
        | zero => rfl
        | succ t ih =>
          have h0 : reachAdj D adj {r} (D.card + (t + 1)) =
              reachAdj D adj {r} (D.card + t) ∪ D.filter fun u => ∃ v ∈ reachAdj D adj {r} (D.card + t), adj u v := rfl
          rw [h0, ih]; exact reachAdj_fixpoint (Finset.singleton_subset_iff.mpr hrD)
      have hGeq : G.card = D.card + (G.card - D.card) := by omega
      apply Finset.Subset.antisymm
      · intro u hu; have := hstep_GD G.card hu; rwa [hGeq, hfixD] at this
      · intro u hu; exact reachAdj_mono G adj {r} hDG_card (hstep_DG D.card hu)
    rw [← heq]; exact Finset.mem_image_of_mem (compOf G adj) hrG
  exact hcomps_ge2.trans (Finset.card_le_card hsub_comps)

end GallaiTheorem

section LinearSpaceS0

/-- Linear-space ordered-pair budget: `∑_{a ∈ S0} |a| * (|a| - 1) ≤ n * (n - 1)`. -/
lemma linear_space_pair_sum {n : ℕ} {S0 : Finset (Finset (Fin n))}
    (hlin : ∀ a ∈ S0, ∀ b ∈ S0, a ≠ b → (a ∩ b).card ≤ 1) :
    ∑ a ∈ S0, a.card * (a.card - 1) ≤ n * (n - 1) := by
  have hdisj : ∀ a ∈ S0, ∀ b ∈ S0, a ≠ b → Disjoint a.offDiag b.offDiag := by
    intro a ha b hb hab
    rw [Finset.disjoint_left]
    intro p hpa hpb
    obtain ⟨hp1a, hp2a, hpne⟩ := Finset.mem_offDiag.mp hpa
    obtain ⟨hp1b, hp2b, _⟩ := Finset.mem_offDiag.mp hpb
    have h2 : 2 ≤ (a ∩ b).card :=
      Finset.one_lt_card.mpr ⟨p.1, Finset.mem_inter.mpr ⟨hp1a, hp1b⟩, p.2, Finset.mem_inter.mpr ⟨hp2a, hp2b⟩, hpne⟩
    have := hlin a ha b hb hab; omega
  have hsub : S0.biUnion Finset.offDiag ⊆ (Finset.univ : Finset (Fin n)).offDiag := by
    intro p hp; obtain ⟨_, _, hpa⟩ := Finset.mem_biUnion.mp hp
    exact Finset.mem_offDiag.mpr ⟨Finset.mem_univ _, Finset.mem_univ _, (Finset.mem_offDiag.mp hpa).2.2⟩
  have hcard1 : (S0.biUnion Finset.offDiag).card = ∑ a ∈ S0, a.card * (a.card - 1) := by
    rw [Finset.card_biUnion (fun a ha b hb hab => hdisj a ha b hb hab)]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.offDiag_card, Nat.mul_sub_left_distrib, mul_one]
  have hcard2 : ((Finset.univ : Finset (Fin n)).offDiag).card = n * (n - 1) := by
    rw [Finset.offDiag_card, Finset.card_univ, Fintype.card_fin, Nat.mul_sub_left_distrib, mul_one]
  rw [← hcard1, ← hcard2]; exact Finset.card_le_card hsub

/-- Linear-space point-degree budget: blocks through `x` partition disjoint subsets outside `{x}`. -/
lemma linear_space_pt_deg_sum {n : ℕ} {S0 : Finset (Finset (Fin n))}
    (hlin : ∀ a ∈ S0, ∀ b ∈ S0, a ≠ b → (a ∩ b).card ≤ 1)
    (hge3 : ∀ a ∈ S0, 3 ≤ a.card) (x : Fin n) :
    ∑ a ∈ S0.filter (x ∈ ·), (a.card - 1) ≤ n - 1 ∧
    2 * (S0.filter (x ∈ ·)).card ≤ n - 1 := by
  let Fx := S0.filter (x ∈ ·)
  have hdisj : ∀ a ∈ Fx, ∀ b ∈ Fx, a ≠ b → Disjoint (a.erase x) (b.erase x) := by
    intro a ha b hb hab
    rw [Finset.disjoint_left]
    intro y hya hyb
    obtain ⟨hyx, hya'⟩ := Finset.mem_erase.mp hya
    obtain ⟨_, hyb'⟩ := Finset.mem_erase.mp hyb
    have h2 : 2 ≤ (a ∩ b).card :=
      Finset.one_lt_card.mpr ⟨x, Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp ha).2, (Finset.mem_filter.mp hb).2⟩,
        y, Finset.mem_inter.mpr ⟨hya', hyb'⟩, hyx.symm⟩
    have := hlin a (Finset.mem_filter.mp ha).1 b (Finset.mem_filter.mp hb).1 hab; omega
  have hsub : Fx.biUnion (fun a => a.erase x) ⊆ (Finset.univ : Finset (Fin n)).erase x := by
    intro y hy; obtain ⟨_, _, hya⟩ := Finset.mem_biUnion.mp hy
    exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hya).1, Finset.mem_univ y⟩
  have h1 : (Fx.biUnion fun a => a.erase x).card = ∑ a ∈ Fx, (a.card - 1) := by
    rw [Finset.card_biUnion (fun a ha b hb hab => hdisj a ha b hb hab)]
    refine Finset.sum_congr rfl fun a ha => ?_
    exact Finset.card_erase_of_mem (Finset.mem_filter.mp ha).2
  have h2 : ((Finset.univ : Finset (Fin n)).erase x).card = n - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ, Fintype.card_fin]
  have hsum : ∑ a ∈ Fx, (a.card - 1) ≤ n - 1 := by rw [← h1, ← h2]; exact Finset.card_le_card hsub
  have hge2 : 2 * Fx.card ≤ ∑ a ∈ Fx, (a.card - 1) := by
    calc 2 * Fx.card = ∑ _a ∈ Fx, 2 := by simp [mul_comm]
      _ ≤ ∑ a ∈ Fx, (a.card - 1) := Finset.sum_le_sum fun a ha => by
        have := hge3 a (Finset.mem_filter.mp ha).1; omega
  exact ⟨hsum, hge2.trans hsum⟩

/-- Exact degree identity in a linear space: `dg S0 u = ∑ x ∈ u, (d_{S0}(x) - 1)`. -/
lemma linear_space_block_deg_eq_pt_sum {n : ℕ} {S0 : Finset (Finset (Fin n))}
    (hlin : ∀ a ∈ S0, ∀ b ∈ S0, a ≠ b → (a ∩ b).card ≤ 1)
    {u : Finset (Fin n)} (hu : u ∈ S0) :
    ((S0.erase u).filter fun a => (u ∩ a).Nonempty).card =
      ∑ x ∈ u, ((S0.filter (x ∈ ·)).card - 1) := by
  have hdisj : ∀ x ∈ u, ∀ y ∈ u, x ≠ y →
      Disjoint ((S0.erase u).filter (x ∈ ·)) ((S0.erase u).filter (y ∈ ·)) := by
    intro x hxu y hyu hxy
    rw [Finset.disjoint_left]; intro a hax hay
    obtain ⟨hau, hxa⟩ := Finset.mem_filter.mp hax
    obtain ⟨_, hya⟩ := Finset.mem_filter.mp hay
    obtain ⟨hane, haS0⟩ := Finset.mem_erase.mp hau
    have h2 : 2 ≤ (u ∩ a).card :=
      Finset.one_lt_card.mpr ⟨x, Finset.mem_inter.mpr ⟨hxu, hxa⟩, y, Finset.mem_inter.mpr ⟨hyu, hya⟩, hxy⟩
    have := hlin u hu a haS0 hane.symm; omega
  have hun : (S0.erase u).filter (fun a => (u ∩ a).Nonempty) = u.biUnion fun x => (S0.erase u).filter (x ∈ ·) := by
    ext a; simp only [Finset.mem_filter, Finset.mem_biUnion]
    constructor
    · rintro ⟨hau, x, hx⟩
      obtain ⟨hxu, hxa⟩ := Finset.mem_inter.mp hx
      exact ⟨x, hxu, hau, hxa⟩
    · rintro ⟨x, hxu, hau, hxa⟩
      exact ⟨hau, x, Finset.mem_inter.mpr ⟨hxu, hxa⟩⟩
  rw [hun, Finset.card_biUnion (fun x hx y hy hxy => hdisj x hx y hy hxy)]
  refine Finset.sum_congr rfl fun x hxu => ?_
  have heq : (S0.erase u).filter (x ∈ ·) = (S0.filter (x ∈ ·)).erase u := by
    ext a; simp only [Finset.mem_filter, Finset.mem_erase]; tauto
  rw [heq, Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hu, hxu⟩)]

/-- Linear-space degree bound by block size: `dg S0 u ≤ u.card * ((n - u.card) / 2)`. -/
lemma linear_space_block_deg_le_half {n : ℕ} {S0 : Finset (Finset (Fin n))}
    (hlin : ∀ a ∈ S0, ∀ b ∈ S0, a ≠ b → (a ∩ b).card ≤ 1)
    (hge3 : ∀ a ∈ S0, 3 ≤ a.card) {u : Finset (Fin n)} (hu : u ∈ S0) :
    ((S0.erase u).filter fun a => (u ∩ a).Nonempty).card ≤ u.card * ((n - u.card) / 2) := by
  rw [linear_space_block_deg_eq_pt_sum hlin hu]
  calc ∑ x ∈ u, ((S0.filter (x ∈ ·)).card - 1)
      ≤ ∑ _x ∈ u, ((n - u.card) / 2) := by
        refine Finset.sum_le_sum fun x hxu => ?_
        let Fx := (S0.erase u).filter (x ∈ ·)
        have hFx_card : Fx.card = (S0.filter (x ∈ ·)).card - 1 := by
          have heq : Fx = (S0.filter (x ∈ ·)).erase u := by
            ext a; simp only [Fx, Finset.mem_filter, Finset.mem_erase]; tauto
          rw [heq, Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hu, hxu⟩)]
        rw [← hFx_card]
        have hdisj : ∀ a ∈ Fx, ∀ b ∈ Fx, a ≠ b → Disjoint (a.erase x) (b.erase x) := by
          intro a ha b hb hab
          rw [Finset.disjoint_left]; intro y hya hyb
          obtain ⟨hyx, hya'⟩ := Finset.mem_erase.mp hya
          obtain ⟨_, hyb'⟩ := Finset.mem_erase.mp hyb
          have h2 : 2 ≤ (a ∩ b).card :=
            Finset.one_lt_card.mpr ⟨x, Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp ha).2, (Finset.mem_filter.mp hb).2⟩,
              y, Finset.mem_inter.mpr ⟨hya', hyb'⟩, hyx.symm⟩
          have := hlin a (Finset.mem_of_mem_erase (Finset.mem_filter.mp ha).1)
            b (Finset.mem_of_mem_erase (Finset.mem_filter.mp hb).1) hab; omega
        have hsub : Fx.biUnion (fun a => a.erase x) ⊆ (Finset.univ : Finset (Fin n)) \ u := by
          intro y hy
          obtain ⟨a, haFx, hya⟩ := Finset.mem_biUnion.mp hy
          obtain ⟨hyx, hya'⟩ := Finset.mem_erase.mp hya
          obtain ⟨hau, hxa⟩ := Finset.mem_filter.mp haFx
          obtain ⟨hane, haS0⟩ := Finset.mem_erase.mp hau
          refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, fun hyu => ?_⟩
          have h2 : 2 ≤ (u ∩ a).card :=
            Finset.one_lt_card.mpr ⟨x, Finset.mem_inter.mpr ⟨hxu, hxa⟩, y, Finset.mem_inter.mpr ⟨hyu, hya'⟩, hyx.symm⟩
          have := hlin u hu a haS0 hane.symm; omega
        have h1 : 2 * Fx.card ≤ (Fx.biUnion fun a => a.erase x).card := by
          rw [Finset.card_biUnion (fun a ha b hb hab => hdisj a ha b hb hab)]
          calc 2 * Fx.card = ∑ _a ∈ Fx, 2 := by simp [mul_comm]
            _ ≤ ∑ a ∈ Fx, (a.erase x).card := Finset.sum_le_sum fun a ha => by
              have h3 := hge3 a (Finset.mem_of_mem_erase (Finset.mem_filter.mp ha).1)
              rw [Finset.card_erase_of_mem (Finset.mem_filter.mp ha).2]; omega
        have h2 : ((Finset.univ : Finset (Fin n)) \ u).card = n - u.card := by
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ u), Finset.card_univ, Fintype.card_fin]
        have := Finset.card_le_card hsub; omega
    _ = u.card * ((n - u.card) / 2) := by simp

/-- If `p ∉ u` and `u` meets EVERY block of `T` (all passing through `p`) in a linear space, then `T.card ≤ u.card`. -/
lemma linear_space_nonmem_deg_le {n : ℕ} {S0 T : Finset (Finset (Fin n))}
    (hlin : ∀ a ∈ S0, ∀ b ∈ S0, a ≠ b → (a ∩ b).card ≤ 1)
    (hTS0 : T ⊆ S0) {u : Finset (Fin n)} (_huS0 : u ∈ S0) {p : Fin n} (hpu : p ∉ u)
    (hpT : ∀ a ∈ T, p ∈ a) (hmeet : ∀ a ∈ T, (u ∩ a).Nonempty) :
    T.card ≤ u.card := by
  let f : Finset (Fin n) → Fin n := fun a => if h : (u ∩ a).Nonempty then h.choose else p
  have hf_sub : T.image f ⊆ u := by
    intro y hy; obtain ⟨a, haT, rfl⟩ := Finset.mem_image.mp hy
    dsimp only [f]; rw [dif_pos (hmeet a haT)]
    exact (Finset.mem_inter.mp (hmeet a haT).choose_spec).1
  have hf_inj : Set.InjOn f (T : Set (Finset (Fin n))) := by
    intro a ha b hb heq
    have ha' : a ∈ T := ha; have hb' : b ∈ T := hb
    dsimp only [f] at heq
    rw [dif_pos (hmeet a ha'), dif_pos (hmeet b hb')] at heq
    by_contra hab
    let y := (hmeet a ha').choose
    have hyu : y ∈ u := (Finset.mem_inter.mp (hmeet a ha').choose_spec).1
    have hya : y ∈ a := (Finset.mem_inter.mp (hmeet a ha').choose_spec).2
    have hyb : y ∈ b := by
      have h2 := (Finset.mem_inter.mp (hmeet b hb').choose_spec).2
      rwa [← heq] at h2
    have hpy : p ≠ y := fun h => hpu (h ▸ hyu)
    have h2 : 2 ≤ (a ∩ b).card :=
      Finset.one_lt_card.mpr ⟨p, Finset.mem_inter.mpr ⟨hpT a ha', hpT b hb'⟩, y, Finset.mem_inter.mpr ⟨hya, hyb⟩, hpy⟩
    have := hlin a (hTS0 ha') b (hTS0 hb') hab; omega
  rw [← Finset.card_image_of_injOn hf_inj]
  exact Finset.card_le_card hf_sub



/-- **General Gallai 3-Piece Component-Stratified Decomposition**:
If `S0` is `(n+1)`-color-critical with `S0.card = n + k` (`2 ≤ k ≤ n`), then in the complement graph `H`
(`adj a b ↔ a ≠ b ∧ Disjoint a b`), letting `m` be the number of non-singleton components of `H`:
1. `1 ≤ m ≤ (k - 1) / 2`.
2. Every non-singleton component has size `≥ 5`.
3. `U_sg ⊆ S0` (singleton components) has `n - (k - 2 + m) ≤ U_sg.card` and every `u ∈ U_sg` meets every other block of `S0`.
4. `R_sm ⊆ S0` (all non-singleton components except one of maximal excess) is disjoint from `U_sg`, has `5 * (m - 1) ≤ R_sm.card`,
   and every `r ∈ R_sm` misses at most `(k + 3 - 2 * m) / 2` blocks of `S0`.
5. Every `r ∈ S0` misses at most `k + 1 - 2 * m` blocks of `S0`. -/
theorem comps_three_piece_of_crit_card {n k : ℕ} (hn1 : 1 ≤ n) (hk2 : 2 ≤ k) (_hkn : k ≤ n)
    {S0 : Finset (Finset (Fin n))}
    (hcardk : S0.card = n + k)
    (hcrit : ∀ a ∈ S0, ∃ c : Finset (Fin n) → Fin n,
      ∀ x ∈ S0.erase a, ∀ y ∈ S0.erase a, x ≠ y → (x ∩ y).Nonempty → c x ≠ c y)
    (hbad : ¬ ∃ c : Finset (Fin n) → Fin n,
      ∀ x ∈ S0, ∀ y ∈ S0, x ≠ y → (x ∩ y).Nonempty → c x ≠ c y) :
    ∃ (m : ℕ) (U_sg R_sm : Finset (Finset (Fin n))),
      1 ≤ m ∧ m ≤ (k - 1) / 2 ∧
      U_sg ⊆ S0 ∧ R_sm ⊆ S0 ∧ Disjoint U_sg R_sm ∧
      n - (k - 2 + m) ≤ U_sg.card ∧
      5 * (m - 1) ≤ R_sm.card ∧
      (∀ u ∈ U_sg, ∀ a ∈ S0, a ≠ u → (u ∩ a).Nonempty) ∧
      (∀ r ∈ R_sm, ((S0.erase r).filter fun a => ¬ (r ∩ a).Nonempty).card ≤ (k + 3 - 2 * m) / 2) ∧
      (∀ r ∈ S0, ((S0.erase r).filter fun a => ¬ (r ∩ a).Nonempty).card ≤ k + 1 - 2 * m) := by
  let adj : Finset (Fin n) → Finset (Fin n) → Prop := fun a b => a ≠ b ∧ Disjoint a b
  have hadj_symm : ∀ x y, adj x y → adj y x := fun x y ⟨hne, hd⟩ => ⟨hne.symm, hd.symm⟩
  have hcol_iff : ∀ T : Finset (Finset (Fin n)),
      Colorable adj T n ↔
      ∃ c : Finset (Fin n) → Fin n, ∀ x ∈ T, ∀ y ∈ T, x ≠ y → (x ∩ y).Nonempty → c x ≠ c y := by
    intro T; constructor
    · rintro ⟨c, hlt, hc⟩
      refine ⟨fun x => if h : x ∈ T then ⟨c x, hlt x h⟩ else ⟨0, by omega⟩, fun x hx y hy hxy hmt heq => ?_⟩
      dsimp only at heq; rw [dif_pos hx, dif_pos hy] at heq
      have hna : ¬ adj x y := fun ⟨_, hd⟩ => hmt.ne_empty (Finset.disjoint_iff_inter_eq_empty.mp hd)
      exact hc x hx y hy hxy hna (congrArg Fin.val heq)
    · rintro ⟨c, hc⟩
      refine ⟨fun x => (c x).1, fun x _ => (c x).2, fun x hx y hy hxy hna heq => ?_⟩
      have hmt : (x ∩ y).Nonempty := by
        by_contra h
        exact hna ⟨hxy, Finset.disjoint_iff_inter_eq_empty.mpr (Finset.not_nonempty_iff_eq_empty.mp h)⟩
      exact hc x hx y hy hxy hmt (Fin.ext heq)
  have hS0_bad : ¬ Colorable adj S0 n := fun h => hbad ((hcol_iff S0).mp h)
  have hS0_crit : ∀ a ∈ S0, Colorable adj (S0.erase a) n := fun a ha => (hcol_iff _).mpr (hcrit a ha)
  obtain ⟨hcp1, hcp2, hcp3, hcp4⟩ := comps_partition (G := S0) hadj_symm
  have hex_chi : ∀ T : Finset (Finset (Fin n)), ∃ t, Colorable adj T t := fun T => by
    let e : T ≃ Fin T.card := Fintype.equivFinOfCardEq (Fintype.card_coe T)
    exact ⟨T.card, fun x => if h : x ∈ T then (e ⟨x, h⟩).1 else 0,
      fun x hx => by dsimp only; rw [dif_pos hx]; exact (e ⟨x, hx⟩).2,
      fun x hx y hy hxy _ heq => by
        dsimp only at heq; rw [dif_pos hx, dif_pos hy] at heq
        exact hxy (congrArg Subtype.val (e.injective (Fin.ext heq)))⟩
  let chi (T : Finset (Finset (Fin n))) : ℕ := Nat.find (hex_chi T)
  have hchi_col : ∀ T, Colorable adj T (chi T) := fun T => Nat.find_spec (hex_chi T)
  have hchi_min : ∀ T t, Colorable adj T t → chi T ≤ t := fun T _ ht => Nat.find_min' (hex_chi T) ht
  have hchi_pos : ∀ T, T.Nonempty → 1 ≤ chi T := by
    intro T ⟨x, hx⟩
    by_contra h0
    have hz : chi T = 0 := by omega
    obtain ⟨c, hlt, _⟩ := hchi_col T
    have := hlt x hx; omega
  have hchi_le_card : ∀ T, chi T ≤ T.card := by
    intro T; apply hchi_min
    let e : T ≃ Fin T.card := Fintype.equivFinOfCardEq (Fintype.card_coe T)
    exact ⟨fun x => if h : x ∈ T then (e ⟨x, h⟩).1 else 0,
      fun x hx => by dsimp only; rw [dif_pos hx]; exact (e ⟨x, hx⟩).2,
      fun x hx y hy hxy _ heq => by
        dsimp only at heq; rw [dif_pos hx, dif_pos hy] at heq
        exact hxy (congrArg Subtype.val (e.injective (Fin.ext heq)))⟩
  have hF_col : ∀ F : Finset (Finset (Finset (Fin n))),
      Colorable adj (F.biUnion id) (∑ K ∈ F, chi K) := by
    intro F
    induction F using Finset.induction with
    | empty =>
      simp only [Finset.biUnion_empty, Finset.sum_empty]
      exact ⟨fun _ => 0, fun _ h => (Finset.notMem_empty _ h).elim, fun _ h => (Finset.notMem_empty _ h).elim⟩
    | @insert K F hKNF ih =>
      rw [Finset.biUnion_insert, Finset.sum_insert hKNF]
      exact colorable_union (hchi_col K) ih
  have hsum_chi_ge : n + 1 ≤ ∑ K ∈ comps S0 adj, chi K := by
    by_contra hlt
    have h1 := hF_col (comps S0 adj)
    rw [hcp3] at h1
    exact hS0_bad (colorable_of_le (by omega) h1)
  have hjoin_er : ∀ K ∈ comps S0 adj, ∀ v ∈ K,
      (∑ X ∈ (comps S0 adj).erase K, chi X) + chi (K.erase v) ≤ n := by
    intro K hK v hvK
    have hvS0 : v ∈ S0 := (hcp1 K hK).1 hvK
    obtain ⟨f, hflt, hf⟩ := hS0_crit v hvS0
    have hX_sub : ∀ X ∈ (comps S0 adj).erase K, X ⊆ S0.erase v := fun X hX x hx => by
      obtain ⟨hXK, hXc⟩ := Finset.mem_erase.mp hX
      exact Finset.mem_erase.mpr ⟨fun he => Finset.disjoint_left.mp (hcp2 X hXc K hK hXK) hx (he ▸ hvK), (hcp1 X hXc).1 hx⟩
    have hKer_sub : K.erase v ⊆ S0.erase v := Finset.erase_subset_erase v (hcp1 K hK).1
    have hdisj_XX : ∀ X1 ∈ (comps S0 adj).erase K, ∀ X2 ∈ (comps S0 adj).erase K, X1 ≠ X2 →
        Disjoint (X1.image f) (X2.image f) := by
      intro X1 hX1 X2 hX2 hne
      rw [Finset.disjoint_left]; intro col hc1 hc2
      obtain ⟨x, hx1, rfl⟩ := Finset.mem_image.mp hc1
      obtain ⟨y, hy2, hfy⟩ := Finset.mem_image.mp hc2
      have hX1c := (Finset.mem_erase.mp hX1).2
      have hX2c := (Finset.mem_erase.mp hX2).2
      have hxy : x ≠ y := fun h => Finset.disjoint_left.mp (hcp2 X1 hX1c X2 hX2c hne) hx1 (h ▸ hy2)
      have hna : ¬ adj x y := (hcp1 X1 hX1c).2.2 x hx1 y
        (Finset.mem_sdiff.mpr ⟨(hcp1 X2 hX2c).1 hy2, fun h => Finset.disjoint_left.mp (hcp2 X1 hX1c X2 hX2c hne) h hy2⟩)
      exact hf x (hX_sub X1 hX1 hx1) y (hX_sub X2 hX2 hy2) hxy hna hfy.symm
    have hdisj_XK : ∀ X ∈ (comps S0 adj).erase K, Disjoint (X.image f) ((K.erase v).image f) := by
      intro X hX
      rw [Finset.disjoint_left]; intro col hc1 hc2
      obtain ⟨x, hx1, rfl⟩ := Finset.mem_image.mp hc1
      obtain ⟨y, hy2, hfy⟩ := Finset.mem_image.mp hc2
      obtain ⟨hXK, hXc⟩ := Finset.mem_erase.mp hX
      have hyK : y ∈ K := Finset.mem_of_mem_erase hy2
      have hxy : x ≠ y := fun h => Finset.disjoint_left.mp (hcp2 X hXc K hK hXK) hx1 (h ▸ hyK)
      have hna : ¬ adj x y := (hcp1 X hXc).2.2 x hx1 y
        (Finset.mem_sdiff.mpr ⟨(hcp1 K hK).1 hyK, fun h => Finset.disjoint_left.mp (hcp2 X hXc K hK hXK) h hyK⟩)
      exact hf x (hX_sub X hX hx1) y (hKer_sub hy2) hxy hna hfy.symm
    have hdisj_un : Disjoint (((comps S0 adj).erase K).biUnion fun X => X.image f) ((K.erase v).image f) := by
      rw [Finset.disjoint_biUnion_left]; exact hdisj_XK
    have hsub_rng : (((comps S0 adj).erase K).biUnion fun X => X.image f) ∪ (K.erase v).image f ⊆ Finset.range n := by
      intro col hcol
      rcases Finset.mem_union.mp hcol with h1 | h2
      · obtain ⟨X, hX, hcX⟩ := Finset.mem_biUnion.mp h1
        obtain ⟨x, hxX, rfl⟩ := Finset.mem_image.mp hcX
        exact Finset.mem_range.mpr (hflt x (hX_sub X hX hxX))
      · obtain ⟨x, hxK, rfl⟩ := Finset.mem_image.mp h2
        exact Finset.mem_range.mpr (hflt x (hKer_sub hxK))
    have hcard_le : (∑ X ∈ (comps S0 adj).erase K, (X.image f).card) + ((K.erase v).image f).card ≤ n := by
      rw [← Finset.card_biUnion hdisj_XX, ← Finset.card_union_of_disjoint hdisj_un]
      exact (Finset.card_le_card hsub_rng).trans (by simp)
    have hX_ge : ∀ X ∈ (comps S0 adj).erase K, chi X ≤ (X.image f).card := fun X hX =>
      hchi_min X _ (colorable_card_classes fun x hx y hy => hf x (hX_sub X hX hx) y (hX_sub X hX hy))
    have hK_ge : chi (K.erase v) ≤ ((K.erase v).image f).card :=
      hchi_min (K.erase v) _ (colorable_card_classes fun x hx y hy => hf x (hKer_sub hx) y (hKer_sub hy))
    have := Finset.sum_le_sum hX_ge; omega
  have hchi_er_add : ∀ K ∈ comps S0 adj, ∀ v ∈ K, chi K ≤ chi (K.erase v) + 1 := by
    intro K hK v hvK
    have h1 := hchi_col (K.erase v)
    have h2 : Colorable adj ({v} : Finset (Finset (Fin n))) 1 :=
      ⟨fun _ => 0, fun _ _ => Nat.zero_lt_one,
        fun x hx y hy hxy _ => (hxy ((Finset.mem_singleton.mp hx).trans (Finset.mem_singleton.mp hy).symm)).elim⟩
    have hun : K.erase v ∪ {v} = K := by
      ext x; simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_singleton]
      by_cases h : x = v <;> simp [h, hvK]
    have h3 := colorable_union h1 h2; rw [hun] at h3
    exact hchi_min K _ h3
  have hsum_chi_eq : ∑ K ∈ comps S0 adj, chi K = n + 1 := by
    have hS0ne : S0.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨v0, hv0⟩ := hS0ne
    let K0 := compOf S0 adj v0
    have hK0 : K0 ∈ comps S0 adj := Finset.mem_image_of_mem _ hv0
    have hv0K : v0 ∈ K0 := mem_compOf_self
    have h1 := hjoin_er K0 hK0 v0 hv0K
    have h2 := hchi_er_add K0 hK0 v0 hv0K
    have h3 := Finset.add_sum_erase (comps S0 adj) chi hK0
    omega
  have hK_crit : ∀ K ∈ comps S0 adj, ∀ v ∈ K, Colorable adj (K.erase v) (chi K - 1) := by
    intro K hK v hvK
    have h1 := hjoin_er K hK v hvK
    have h2 := Finset.add_sum_erase (comps S0 adj) chi hK
    exact colorable_of_le (by omega) (hchi_col (K.erase v))
  have hK_conn1 : ∀ K ∈ comps S0 adj, (comps K adj).card = 1 := by
    intro K hK
    obtain ⟨r, hrS0, rfl⟩ := Finset.mem_image.mp hK
    exact comps_compOf_card_one hadj_symm hrS0
  have hNT_bounds : ∀ K ∈ comps S0 adj, 2 ≤ K.card →
      2 ≤ K.card - chi K ∧ K.card ≤ 2 * (K.card - chi K) + 1 ∧ 5 ≤ K.card := by
    intro K hK hK2
    have hK_pos : 1 ≤ chi K := hchi_pos K (hcp1 K hK).2.1
    have hK_bad : ¬ Colorable adj K (chi K - 1) := fun h => by
      have := hchi_min K (chi K - 1) h; omega
    have hgallai : 2 * chi K - 1 ≤ K.card := by
      by_contra hlt
      have h2 := gallai_disconnected_complement hadj_symm hK_pos (by omega) hK_bad (hK_crit K hK)
      have h1 := hK_conn1 K hK
      omega
    have hle_chi := hchi_le_card K
    have hex_ge2 : 2 ≤ K.card - chi K := by
      by_contra hlt
      by_cases hex0 : K.card - chi K = 0
      · have hchi_eq : chi K = K.card := by omega
        obtain ⟨u, huK⟩ := (hcp1 K hK).2.1
        obtain ⟨v, hvK, huv⟩ := exists_adj_neighbor_of_comps_card_one hadj_symm (hK_conn1 K hK) hK2 huK
        have hcol_er : Colorable adj ((K.erase u).erase v) (K.card - 2) := by
          have h1 := hchi_le_card ((K.erase u).erase v)
          have h2 := Finset.card_erase_add_one (Finset.mem_erase.mpr ⟨huv.1.symm, hvK⟩ : v ∈ K.erase u)
          have h3 := Finset.card_erase_add_one huK
          exact colorable_of_le (by omega) (hchi_col _)
        have hcol_uv : Colorable adj ({u, v} : Finset (Finset (Fin n))) 1 := by
          refine ⟨fun _ => 0, fun _ _ => Nat.zero_lt_one, fun x hx y hy hxy hna _ => ?_⟩
          rcases Finset.mem_insert.mp hx with rfl | hx'
          · have hy' : y = v := Finset.mem_singleton.mp ((Finset.mem_insert.mp hy).resolve_left hxy.symm)
            subst hy'; exact hna huv
          · have hx'' : x = v := Finset.mem_singleton.mp hx'; subst hx''
            have hy' : y = u := (Finset.mem_insert.mp hy).resolve_right (fun h => hxy (Finset.mem_singleton.mp h).symm)
            subst hy'; exact hna (hadj_symm _ _ huv)
        have hun : (K.erase u).erase v ∪ {u, v} = K := by
          ext x; simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
          by_cases h1 : x = u <;> by_cases h2 : x = v <;> simp [h1, h2, huK, hvK]
        have hcol := colorable_union hcol_er hcol_uv; rw [hun] at hcol
        exact hK_bad (colorable_of_le (by omega) hcol)
      · have hex1 : K.card - chi K = 1 := by omega
        by_cases hK2eq : K.card = 2
        · obtain ⟨v, hvK⟩ := (hcp1 K hK).2.1
          have hne_er : (K.erase v).Nonempty := Finset.card_pos.mp (by have := Finset.card_erase_add_one hvK; omega)
          have hpos_er := hchi_pos (K.erase v) hne_er
          have hle_er := hchi_min (K.erase v) (chi K - 1) (hK_crit K hK v hvK)
          omega
        · have hK3 : K.card = 3 := by omega
          have hchi2 : chi K = 2 := by omega
          obtain ⟨a, haK⟩ := (hcp1 K hK).2.1
          obtain ⟨b, hb⟩ := Finset.card_pos.mp (by have := Finset.card_erase_add_one haK; omega : 0 < (K.erase a).card)
          obtain ⟨hba, hbK⟩ := Finset.mem_erase.mp hb
          obtain ⟨c, hc⟩ := Finset.card_pos.mp (by
            have h1 := Finset.card_erase_add_one hb; have h2 := Finset.card_erase_add_one haK; omega : 0 < ((K.erase a).erase b).card)
          obtain ⟨hcb, h2⟩ := Finset.mem_erase.mp hc
          obtain ⟨hca, hcK⟩ := Finset.mem_erase.mp h2
          have hKeq : K = {a, b, c} := by
            have hsub : ({a, b, c} : Finset _) ⊆ K := by
              intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx
              · exact haK
              · rcases Finset.mem_insert.mp hx with rfl | hx
                · exact hbK
                · rw [Finset.mem_singleton.mp hx]; exact hcK
            have hcard3 : ({a, b, c} : Finset _).card = 3 := by
              rw [Finset.card_insert_of_notMem (by simp [hba.symm, hca.symm]),
                  Finset.card_insert_of_notMem (by simp [hcb.symm]), Finset.card_singleton]
            exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
          have hnot_all : ¬(adj a b ∧ adj a c ∧ adj b c) := by
            rintro ⟨hab, hac, hbc⟩
            have hcol1 : Colorable adj K 1 := by
              refine ⟨fun _ => 0, fun _ _ => Nat.zero_lt_one, fun x hx y hy hxy hna _ => ?_⟩
              rw [hKeq] at hx hy
              simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
              rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
              · exact hxy rfl
              · exact hna hab
              · exact hna hac
              · exact hna (hadj_symm _ _ hab)
              · exact hxy rfl
              · exact hna hbc
              · exact hna (hadj_symm _ _ hac)
              · exact hna (hadj_symm _ _ hbc)
              · exact hxy rfl
            exact hK_bad (by rw [hchi2]; exact hcol1)
          have hkill_pair : ∀ x ∈ K, ∀ y ∈ K, ∀ z ∈ K, x ≠ y → x ≠ z → y ≠ z → ¬ adj x y → False := by
            intro x hx y hy z hz hxy hxz hyz hna
            obtain ⟨f, hflt, hf⟩ := hK_crit K hK z hz
            have hfx : f x < 1 := by have := hflt x (Finset.mem_erase.mpr ⟨hxz, hx⟩); omega
            have hfy : f y < 1 := by have := hflt y (Finset.mem_erase.mpr ⟨hyz, hy⟩); omega
            exact hf x (Finset.mem_erase.mpr ⟨hxz, hx⟩) y (Finset.mem_erase.mpr ⟨hyz, hy⟩) hxy hna (by omega)
          by_cases hab : adj a b
          · by_cases hac : adj a c
            · by_cases hbc : adj b c
              · exact hnot_all ⟨hab, hac, hbc⟩
              · exact hkill_pair b hbK c hcK a haK hcb.symm hba hca hbc
            · exact hkill_pair a haK c hcK b hbK hca.symm hba.symm hcb hac
          · exact hkill_pair a haK b hbK c hcK hba.symm hca.symm hcb.symm hab
    have hchi_ge3 : 3 ≤ chi K := by
      by_contra hlt
      by_cases hc1 : chi K = 1
      · obtain ⟨v, hvK⟩ := (hcp1 K hK).2.1
        have hne_er : (K.erase v).Nonempty := Finset.card_pos.mp (by have := Finset.card_erase_add_one hvK; omega)
        have hpos_er := hchi_pos (K.erase v) hne_er
        have hle_er := hchi_min (K.erase v) (chi K - 1) (hK_crit K hK v hvK)
        omega
      · have hc2 : chi K = 2 := by omega
        have hK4 : 4 ≤ K.card := by omega
        apply hK_bad
        rw [hc2]
        refine ⟨fun _ => 0, fun _ _ => Nat.zero_lt_one, fun x hx y hy hxy hna _ => ?_⟩
        have hpos2 : 0 < ((K.erase x).erase y).card := by
          have h1 := Finset.card_erase_add_one (Finset.mem_erase.mpr ⟨hxy.symm, hy⟩ : y ∈ K.erase x)
          have h2 := Finset.card_erase_add_one hx
          omega
        obtain ⟨z, hz⟩ := Finset.card_pos.mp hpos2
        obtain ⟨hzy, hz1⟩ := Finset.mem_erase.mp hz
        obtain ⟨hzx, hzK⟩ := Finset.mem_erase.mp hz1
        obtain ⟨f, hflt, hf⟩ := hK_crit K hK z hzK
        have hfx : f x < 1 := by have := hflt x (Finset.mem_erase.mpr ⟨hzx.symm, hx⟩); omega
        have hfy : f y < 1 := by have := hflt y (Finset.mem_erase.mpr ⟨hzy.symm, hy⟩); omega
        exact hf x (Finset.mem_erase.mpr ⟨hzx.symm, hx⟩) y (Finset.mem_erase.mpr ⟨hzy.symm, hy⟩) hxy hna (by omega)
    exact ⟨hex_ge2, by omega, by omega⟩
  let NT := (comps S0 adj).filter fun K => 2 ≤ K.card
  let SG := (comps S0 adj).filter fun K => K.card = 1
  have hdisj_NT_SG : Disjoint NT SG := by
    rw [Finset.disjoint_left]; intro K h1 h2; simp [NT, SG] at h1 h2; omega
  have hun_NT_SG : NT ∪ SG = comps S0 adj := by
    ext K; simp only [NT, SG, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro hK
      have hpos : 1 ≤ K.card := Finset.card_pos.mpr (hcp1 K hK).2.1
      by_cases h1 : K.card = 1; exact Or.inr ⟨hK, h1⟩; exact Or.inl ⟨hK, by omega⟩
  have hsum_exc : ∑ K ∈ comps S0 adj, (K.card - chi K) = k - 1 := by
    have h1 : (∑ K ∈ comps S0 adj, (K.card - chi K)) + ∑ K ∈ comps S0 adj, chi K =
        ∑ K ∈ comps S0 adj, K.card := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun K _ => Nat.sub_add_cancel (hchi_le_card K)
    rw [hsum_chi_eq, hcp4, hcardk] at h1; omega
  have hSG_exc0 : ∑ K ∈ SG, (K.card - chi K) = 0 := by
    refine Finset.sum_eq_zero fun K hK => ?_
    obtain ⟨hKc, hK1⟩ := Finset.mem_filter.mp hK
    have h1 := hchi_pos K (hcp1 K hKc).2.1
    have h2 := hchi_le_card K
    omega
  have hNT_exc_eq : ∑ K ∈ NT, (K.card - chi K) = k - 1 := by
    rw [← hsum_exc, ← hun_NT_SG, Finset.sum_union hdisj_NT_SG, hSG_exc0, add_zero]
  have hNT_ne : NT.Nonempty := by
    by_contra h
    have h0 : NT = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
    rw [h0, Finset.sum_empty] at hNT_exc_eq; omega
  have hNT_card_ge1 : 1 ≤ NT.card := Finset.card_pos.mpr hNT_ne
  have hNT_card_le : NT.card ≤ (k - 1) / 2 := by
    have h1 : 2 * NT.card ≤ ∑ K ∈ NT, (K.card - chi K) := by
      calc 2 * NT.card = ∑ _K ∈ NT, 2 := by simp [mul_comm]
        _ ≤ ∑ K ∈ NT, (K.card - chi K) := Finset.sum_le_sum fun K hK =>
          (hNT_bounds K (Finset.mem_filter.mp hK).1 (Finset.mem_filter.mp hK).2).1
    omega
  have hNT_sum_le : ∑ K ∈ NT, K.card ≤ 2 * (k - 1) + NT.card := by
    have h1 : ∑ K ∈ NT, K.card ≤ ∑ K ∈ NT, (2 * (K.card - chi K) + 1) :=
      Finset.sum_le_sum fun K hK => (hNT_bounds K (Finset.mem_filter.mp hK).1 (Finset.mem_filter.mp hK).2).2.1
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, smul_eq_mul, mul_one, hNT_exc_eq] at h1
    exact h1
  have hsum_SG : ∑ K ∈ SG, K.card = SG.card := by
    calc ∑ K ∈ SG, K.card = ∑ _K ∈ SG, 1 := Finset.sum_congr rfl fun K hK => (Finset.mem_filter.mp hK).2
      _ = SG.card := by simp
  have hSG_ge : n - (k - 2 + NT.card) ≤ SG.card := by
    have htot : (∑ K ∈ NT, K.card) + ∑ K ∈ SG, K.card = n + k := by
      rw [← Finset.sum_union hdisj_NT_SG, hun_NT_SG, hcp4, hcardk]
    omega
  -- Pick K_max ∈ NT maximizing (K.card - chi K)
  obtain ⟨Kmax, hKmax_in, hKmax_max⟩ := Finset.exists_max_image NT (fun K => K.card - chi K) hNT_ne
  let U_sg : Finset (Finset (Fin n)) := SG.biUnion id
  let R_sm : Finset (Finset (Fin n)) := (NT.erase Kmax).biUnion id
  have hUsg_sub : U_sg ⊆ S0 := by
    intro u hu; obtain ⟨K, hK, huK⟩ := Finset.mem_biUnion.mp hu
    exact (hcp1 K (Finset.mem_filter.mp hK).1).1 huK
  have hRsm_sub : R_sm ⊆ S0 := by
    intro r hr; obtain ⟨K, hK, hrK⟩ := Finset.mem_biUnion.mp hr
    exact (hcp1 K (Finset.mem_filter.mp (Finset.mem_of_mem_erase hK)).1).1 hrK
  have hdisj_UR : Disjoint U_sg R_sm := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    obtain ⟨K1, hK1, hxK1⟩ := Finset.mem_biUnion.mp hx1
    obtain ⟨K2, hK2, hxK2⟩ := Finset.mem_biUnion.mp hx2
    have hK2NT : K2 ∈ NT := Finset.mem_of_mem_erase hK2
    have hne : K1 ≠ K2 := fun he => Finset.disjoint_left.mp hdisj_NT_SG hK2NT (he ▸ hK1)
    exact Finset.disjoint_left.mp (hcp2 K1 (Finset.mem_filter.mp hK1).1 K2 (Finset.mem_filter.mp hK2NT).1 hne) hxK1 hxK2
  have hUsg_card : U_sg.card = SG.card := by
    have hpw : (SG : Set (Finset (Finset (Fin n)))).PairwiseDisjoint id := fun K1 h1 K2 h2 hne =>
      hcp2 K1 (Finset.mem_filter.mp h1).1 K2 (Finset.mem_filter.mp h2).1 hne
    rw [Finset.card_biUnion hpw]; exact hsum_SG
  have hRsm_card : 5 * (NT.card - 1) ≤ R_sm.card := by
    have hpw : ((NT.erase Kmax : Finset _) : Set (Finset (Finset (Fin n)))).PairwiseDisjoint id :=
      fun K1 h1 K2 h2 hne =>
        hcp2 K1 (Finset.mem_filter.mp (Finset.mem_of_mem_erase h1)).1
          K2 (Finset.mem_filter.mp (Finset.mem_of_mem_erase h2)).1 hne
    rw [Finset.card_biUnion hpw]
    calc 5 * (NT.card - 1) = (NT.erase Kmax).card * 5 := by
          rw [Finset.card_erase_of_mem hKmax_in, mul_comm]
      _ = ∑ _K ∈ NT.erase Kmax, 5 := by simp
      _ ≤ ∑ K ∈ NT.erase Kmax, K.card := Finset.sum_le_sum fun K hK => by
          have hKNT := Finset.mem_of_mem_erase hK
          exact (hNT_bounds K (Finset.mem_filter.mp hKNT).1 (Finset.mem_filter.mp hKNT).2).2.2
  have hmiss_in_comp : ∀ K ∈ comps S0 adj, ∀ r ∈ K,
      ((S0.erase r).filter fun a => ¬ (r ∩ a).Nonempty).card ≤ K.card - chi K := by
    intro K hK r hrK
    have hsub : (S0.erase r).filter (fun a => ¬ (r ∩ a).Nonempty) ⊆
        (K.erase r).filter (fun a => ¬ (r ∩ a).Nonempty) := by
      intro a ha
      obtain ⟨har, hnm⟩ := Finset.mem_filter.mp ha
      obtain ⟨hane, haS0⟩ := Finset.mem_erase.mp har
      refine Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hane, ?_⟩, hnm⟩
      by_contra haNK
      have hna := (hcp1 K hK).2.2 r hrK a (Finset.mem_sdiff.mpr ⟨haS0, haNK⟩)
      exact hna ⟨hane.symm, Finset.disjoint_iff_inter_eq_empty.mpr (Finset.not_nonempty_iff_eq_empty.mp hnm)⟩
    let H := (K.erase r).filter fun a => (r ∩ a).Nonempty
    have hH_ge : chi K - 1 ≤ H.card := by
      by_contra hlt
      obtain ⟨f, hflt, hf⟩ := hK_crit K hK r hrK
      have himg_lt : (H.image f).card < chi K - 1 := (Finset.card_image_le).trans_lt (by omega)
      have hfree_pos : 0 < ((Finset.range (chi K - 1)) \ H.image f).card := by
        have hsubr : H.image f ⊆ Finset.range (chi K - 1) := by
          intro c hc; obtain ⟨a, haH, rfl⟩ := Finset.mem_image.mp hc
          exact Finset.mem_range.mpr (hflt a (Finset.mem_filter.mp haH).1)
        rw [Finset.card_sdiff_of_subset hsubr, Finset.card_range]; omega
      obtain ⟨cr, hcr⟩ := Finset.card_pos.mp hfree_pos
      have hcr_lt : cr < chi K - 1 := Finset.mem_range.mp (Finset.mem_sdiff.mp hcr).1
      have hcr_not : cr ∉ H.image f := (Finset.mem_sdiff.mp hcr).2
      have hcol : Colorable adj K (chi K - 1) := by
        refine ⟨fun x => if x = r then cr else f x, fun x hx => ?_, fun x hx y hy hxy hna heq => ?_⟩
        · dsimp only
          by_cases hxr : x = r
          · rw [if_pos hxr]; exact hcr_lt
          · rw [if_neg hxr]; exact hflt x (Finset.mem_erase.mpr ⟨hxr, hx⟩)
        · dsimp only at heq
          have hmt : (x ∩ y).Nonempty := by
            by_contra hm
            exact hna ⟨hxy, Finset.disjoint_iff_inter_eq_empty.mpr (Finset.not_nonempty_iff_eq_empty.mp hm)⟩
          by_cases hxr : x = r <;> by_cases hyr : y = r
          · exact hxy (hxr.trans hyr.symm)
          · rw [if_pos hxr, if_neg hyr] at heq; subst hxr
            exact hcr_not (Finset.mem_image.mpr ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hyr, hy⟩, hmt⟩, heq.symm⟩)
          · rw [if_neg hxr, if_pos hyr] at heq; subst hyr
            exact hcr_not (Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hxr, hx⟩, by rw [Finset.inter_comm]; exact hmt⟩, heq⟩)
          · rw [if_neg hxr, if_neg hyr] at heq
            exact hf x (Finset.mem_erase.mpr ⟨hxr, hx⟩) y (Finset.mem_erase.mpr ⟨hyr, hy⟩) hxy hna heq
      have hle_min := hchi_min K (chi K - 1) hcol
      have hpos := hchi_pos K (hcp1 K hK).2.1
      omega
    have hdisj_MH : Disjoint ((K.erase r).filter fun a => ¬ (r ∩ a).Nonempty) H := by
      rw [Finset.disjoint_left]; intro a h1 h2; exact (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
    have hun_MH : ((K.erase r).filter fun a => ¬ (r ∩ a).Nonempty) ∪ H = K.erase r := by
      ext a; simp only [H, Finset.mem_union, Finset.mem_filter]; tauto
    have hpart_MH : ((K.erase r).filter fun a => ¬ (r ∩ a).Nonempty).card + H.card = K.card - 1 := by
      rw [← Finset.card_union_of_disjoint hdisj_MH, hun_MH, Finset.card_erase_of_mem hrK]
    have hle_sub := Finset.card_le_card hsub
    have hpos := hchi_pos K (hcp1 K hK).2.1
    have hchi_le := hchi_le_card K
    omega
  have hUsg_univ : ∀ u ∈ U_sg, ∀ a ∈ S0, a ≠ u → (u ∩ a).Nonempty := by
    intro u hu a haS0 hau
    obtain ⟨K, hK, huK⟩ := Finset.mem_biUnion.mp hu
    obtain ⟨hKc, hK1⟩ := Finset.mem_filter.mp hK
    have hm0 := hmiss_in_comp K hKc u huK
    have hpos := hchi_pos K (hcp1 K hKc).2.1
    rw [hK1] at hm0
    by_contra hnm
    have hpos : 0 < ((S0.erase u).filter fun b => ¬ (u ∩ b).Nonempty).card :=
      Finset.card_pos.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hau, haS0⟩, hnm⟩⟩
    omega
  have hRsm_miss : ∀ r ∈ R_sm,
      ((S0.erase r).filter fun a => ¬ (r ∩ a).Nonempty).card ≤ (k + 3 - 2 * NT.card) / 2 := by
    intro r hr
    obtain ⟨K, hK_er, hrK⟩ := Finset.mem_biUnion.mp hr
    obtain ⟨hK_ne_max, hK_NT⟩ := Finset.mem_erase.mp hK_er
    have hKc := (Finset.mem_filter.mp hK_NT).1
    have hK2 := (Finset.mem_filter.mp hK_NT).2
    have hK_le_max : K.card - chi K ≤ Kmax.card - chi Kmax := hKmax_max K hK_NT
    have hsum1 := Finset.add_sum_erase NT (fun X => X.card - chi X) hKmax_in
    have hsum2 := Finset.add_sum_erase (NT.erase Kmax) (fun X => X.card - chi X) hK_er
    have hrest_ge : 2 * (NT.card - 2) ≤ ∑ X ∈ (NT.erase Kmax).erase K, (X.card - chi X) := by
      have hcard_r : ((NT.erase Kmax).erase K).card = NT.card - 2 := by
        rw [Finset.card_erase_of_mem hK_er, Finset.card_erase_of_mem hKmax_in]; omega
      calc 2 * (NT.card - 2) = ∑ _X ∈ (NT.erase Kmax).erase K, 2 := by rw [Finset.sum_const, smul_eq_mul, hcard_r, mul_comm]
        _ ≤ ∑ X ∈ (NT.erase Kmax).erase K, (X.card - chi X) := Finset.sum_le_sum fun X hX => by
          have hXNT : X ∈ NT := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hX)
          exact (hNT_bounds X (Finset.mem_filter.mp hXNT).1 (Finset.mem_filter.mp hXNT).2).1
    have h2e : 2 * (K.card - chi K) ≤ k + 3 - 2 * NT.card := by omega
    have hm := hmiss_in_comp K hKc r hrK
    omega
  have hall_miss : ∀ r ∈ S0,
      ((S0.erase r).filter fun a => ¬ (r ∩ a).Nonempty).card ≤ k + 1 - 2 * NT.card := by
    intro r hrS0
    let K := compOf S0 adj r
    have hKc : K ∈ comps S0 adj := Finset.mem_image_of_mem _ hrS0
    have hrK : r ∈ K := mem_compOf_self
    have hm := hmiss_in_comp K hKc r hrK
    by_cases hK2 : 2 ≤ K.card
    · have hK_NT : K ∈ NT := Finset.mem_filter.mpr ⟨hKc, hK2⟩
      have hsum1 := Finset.add_sum_erase NT (fun X => X.card - chi X) hK_NT
      have hrest_ge : 2 * (NT.card - 1) ≤ ∑ X ∈ NT.erase K, (X.card - chi X) := by
        have hcard_r : (NT.erase K).card = NT.card - 1 := Finset.card_erase_of_mem hK_NT
        calc 2 * (NT.card - 1) = ∑ _X ∈ NT.erase K, 2 := by rw [Finset.sum_const, smul_eq_mul, hcard_r, mul_comm]
          _ ≤ ∑ X ∈ NT.erase K, (X.card - chi X) := Finset.sum_le_sum fun X hX => by
            have hXNT : X ∈ NT := Finset.mem_of_mem_erase hX
            exact (hNT_bounds X (Finset.mem_filter.mp hXNT).1 (Finset.mem_filter.mp hXNT).2).1
      omega
    · have hpos := hchi_pos K (hcp1 K hKc).2.1
      have hcard1 : K.card = 1 := by have := Finset.card_pos.mpr (hcp1 K hKc).2.1; omega
      omega
  exact ⟨NT.card, U_sg, R_sm, hNT_card_ge1, hNT_card_le, hUsg_sub, hRsm_sub, hdisj_UR,
    by omega, hRsm_card, hUsg_univ, hRsm_miss, hall_miss⟩


-- ============================================================================
-- Wave 18: 3-Piece Bound B(m, Rs) + Floor smin + Bound A => ALL 11 * #S0 ≤ 16 * n (16n/11)
-- ============================================================================

private lemma bernstein_pos2 {x y c0 c1 c2 : ℤ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : 0 < x + y)
    (h0 : 0 < c0) (h1 : 0 < c1) (h2 : 0 < c2) :
    0 < c0 * y ^ 2 + c1 * x * y + c2 * x ^ 2 := by
  by_cases hx0 : x = 0
  · subst hx0
    have hy0 : 0 < y := by omega
    have : 0 < c0 * y ^ 2 := by positivity
    linarith
  · have hxpos : 0 < x := by omega
    have hA : 0 ≤ c0 * y ^ 2 := by positivity
    have hB : 0 ≤ c1 * x * y := by positivity
    have hC : 0 < c2 * x ^ 2 := by positivity
    linarith

private lemma bernstein_pos3 {x y c0 c1 c2 c3 : ℤ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : 0 < x + y)
    (h0 : 0 < c0) (h1 : 0 < c1) (h2 : 0 < c2) (h3 : 0 < c3) :
    0 < c0 * y ^ 3 + c1 * x * y ^ 2 + c2 * x ^ 2 * y + c3 * x ^ 3 := by
  by_cases hx0 : x = 0
  · subst hx0
    have hy0 : 0 < y := by omega
    have : 0 < c0 * y ^ 3 := by positivity
    linarith
  · have hxpos : 0 < x := by omega
    have hA : 0 ≤ c0 * y ^ 3 := by positivity
    have hB : 0 ≤ c1 * x * y ^ 2 := by positivity
    have hC : 0 ≤ c2 * x ^ 2 * y := by positivity
    have hD : 0 < c3 * x ^ 3 := by positivity
    linarith

private lemma abel_three_piece {a0 b0 c0 a1 b1 c1 w1 w2 w3 : ℕ}
    (hw12 : w2 ≤ w1) (hw23 : w3 ≤ w2)
    (ha : a0 ≤ a1) (hab : a0 + b0 ≤ a1 + b1) (hsum : a0 + b0 + c0 = a1 + b1 + c1) :
    a0 * w1 + b0 * w2 + c0 * w3 ≤ a1 * w1 + b1 * w2 + c1 * w3 := by
  zify
  have hw12z : (w2 : ℤ) ≤ w1 := Int.ofNat_le.mpr hw12
  have hw23z : (w3 : ℤ) ≤ w2 := Int.ofNat_le.mpr hw23
  have haz : (a0 : ℤ) ≤ a1 := Int.ofNat_le.mpr ha
  have habz : (a0 : ℤ) + b0 ≤ a1 + b1 := by exact_mod_cast hab
  have hsumz : (a0 : ℤ) + b0 + c0 = a1 + b1 + c1 := by exact_mod_cast hsum
  have hid : ((a1 : ℤ) * w1 + b1 * w2 + c1 * w3) - (a0 * w1 + b0 * w2 + c0 * w3) =
      ((a1 : ℤ) - a0) * ((w1 : ℤ) - w2) + (((a1 : ℤ) + b1) - (a0 + b0)) * ((w2 : ℤ) - w3) := by
    have hc : (c1 : ℤ) - c0 = -(((a1 : ℤ) + b1) - (a0 + b0)) := by omega
    linear_combination (w3 : ℤ) * hc
  have h1 : 0 ≤ ((a1 : ℤ) - a0) * ((w1 : ℤ) - w2) := mul_nonneg (by omega) (by omega)
  have h2 : 0 ≤ (((a1 : ℤ) + b1) - (a0 + b0)) * ((w2 : ℤ) - w3) := mul_nonneg (by omega) (by omega)
  linarith

private lemma w18_A16_pos {d n : ℤ} (hd : 10 ≤ d)
    (hL : 7*d ≤ n) (hR : n ≤ (d - 1)^2) :
    0 < (2 * n - 43 - 2 * d) * (d * (d - 1) * ((d - 1) * (d - 1))) + (75 + 2 * d) * (n * (n - (d - 1))) - 2 * n * (n - 1) * ((d - 1) * (d - 1)) := by
  set u : ℤ := d - 10
  have hu : 0 ≤ u := by omega
  have hdeq : d = u + 10 := by omega
  set x : ℤ := n - (7*d)
  set y : ℤ := ((d - 1)^2) - n
  have hx : 0 ≤ x := by omega
  have hy : 0 ≤ y := by omega
  have hxy : 0 < x + y := by
    have h1 : x + y = 1 * u ^ 2 + 11 * u + 11 := by dsimp only [x, y]; rw [hdeq]; ring
    rw [h1]; positivity
  have hid : (x + y) ^ 2 * ((2 * n - 43 - 2 * d) * (d * (d - 1) * ((d - 1) * (d - 1))) + (75 + 2 * d) * (n * (n - (d - 1))) - 2 * n * (n - 1) * ((d - 1) * (d - 1))) =
      (12 * u ^ 5 + 423 * u ^ 4 + 5379 * u ^ 3 + 30467 * u ^ 2 + 88222 * u + 184520) * y ^ 2 + (2 * u ^ 6 + 92 * u ^ 5 + 1644 * u ^ 4 + 14777 * u ^ 3 + 74384 * u ^ 2 + 231994 * u + 418617) * x * y + (2 * u ^ 5 + 120 * u ^ 4 + 2578 * u ^ 3 + 25866 * u ^ 2 + 123444 * u + 225990) * x ^ 2 := by
    dsimp only [x, y]; rw [hdeq]; ring
  have hc0 : (0 : ℤ) < 12 * u ^ 5 + 423 * u ^ 4 + 5379 * u ^ 3 + 30467 * u ^ 2 + 88222 * u + 184520 := by positivity
  have hc1 : (0 : ℤ) < 2 * u ^ 6 + 92 * u ^ 5 + 1644 * u ^ 4 + 14777 * u ^ 3 + 74384 * u ^ 2 + 231994 * u + 418617 := by positivity
  have hc2 : (0 : ℤ) < 2 * u ^ 5 + 120 * u ^ 4 + 2578 * u ^ 3 + 25866 * u ^ 2 + 123444 * u + 225990 := by positivity
  have hpos : 0 < (x + y) ^ 2 * ((2 * n - 43 - 2 * d) * (d * (d - 1) * ((d - 1) * (d - 1))) + (75 + 2 * d) * (n * (n - (d - 1))) - 2 * n * (n - 1) * ((d - 1) * (d - 1))) := by
    rw [hid]; exact bernstein_pos2 hx hy hxy hc0 hc1 hc2
  have hfac : (0 : ℤ) < (x + y) ^ 2 := by positivity
  by_contra hle; push Not at hle
  exact absurd hpos (not_lt.mpr (mul_nonpos_of_nonneg_of_nonpos hfac.le hle))
private lemma w18_A511_hi_rem_pos {d n : ℤ} (hd : 13 ≤ d)
    (hL : 11*d ≤ n) (hR : n ≤ (d - 1)^2) :
    0 < 25 * ((7 * n + 55 - 22 * d) * (d * (d - 1) * ((d - 1) * (d - 1))) + (25 * n - 55 + 22 * d) * (n * (n - (d - 1))) - 22 * n * (n - 1) * ((d - 1) * (d - 1))) - n * (25 * n - 11 * ((d - 1) * (d - 1))) ^ 2 := by
  set u : ℤ := d - 13
  have hu : 0 ≤ u := by omega
  have hdeq : d = u + 13 := by omega
  set x : ℤ := n - (11*d)
  set y : ℤ := ((d - 1)^2) - n
  have hx : 0 ≤ x := by omega
  have hy : 0 ≤ y := by omega
  have hxy : 0 < x + y := by
    have h1 : x + y = 1 * u ^ 2 + 13 * u + 1 := by dsimp only [x, y]; rw [hdeq]; ring
    rw [h1]; positivity
  have hid : (x + y) ^ 2 * (25 * ((7 * n + 55 - 22 * d) * (d * (d - 1) * ((d - 1) * (d - 1))) + (25 * n - 55 + 22 * d) * (n * (n - (d - 1))) - 22 * n * (n - 1) * ((d - 1) * (d - 1))) - n * (25 * n - 11 * ((d - 1) * (d - 1))) ^ 2) =
      (44 * u ^ 5 + 5434 * u ^ 4 + 191147 * u ^ 3 + 2837736 * u ^ 2 + 18328398 * u + 39778167) * y ^ 2 + (54 * u ^ 6 + 3557 * u ^ 5 + 98199 * u ^ 4 + 1442312 * u ^ 3 + 11739021 * u ^ 2 + 49250091 * u + 80495028) * x * y + (54 * u ^ 6 + 3438 * u ^ 5 + 89090 * u ^ 4 + 1193490 * u ^ 3 + 8604360 * u ^ 2 + 30876768 * u + 40715136) * x ^ 2 := by
    dsimp only [x, y]; rw [hdeq]; ring
  have hc0 : (0 : ℤ) < 44 * u ^ 5 + 5434 * u ^ 4 + 191147 * u ^ 3 + 2837736 * u ^ 2 + 18328398 * u + 39778167 := by positivity
  have hc1 : (0 : ℤ) < 54 * u ^ 6 + 3557 * u ^ 5 + 98199 * u ^ 4 + 1442312 * u ^ 3 + 11739021 * u ^ 2 + 49250091 * u + 80495028 := by positivity
  have hc2 : (0 : ℤ) < 54 * u ^ 6 + 3438 * u ^ 5 + 89090 * u ^ 4 + 1193490 * u ^ 3 + 8604360 * u ^ 2 + 30876768 * u + 40715136 := by positivity
  have hpos : 0 < (x + y) ^ 2 * (25 * ((7 * n + 55 - 22 * d) * (d * (d - 1) * ((d - 1) * (d - 1))) + (25 * n - 55 + 22 * d) * (n * (n - (d - 1))) - 22 * n * (n - 1) * ((d - 1) * (d - 1))) - n * (25 * n - 11 * ((d - 1) * (d - 1))) ^ 2) := by
    rw [hid]; exact bernstein_pos2 hx hy hxy hc0 hc1 hc2
  have hfac : (0 : ℤ) < (x + y) ^ 2 := by positivity
  by_contra hle; push Not at hle
  exact absurd hpos (not_lt.mpr (mul_nonpos_of_nonneg_of_nonpos hfac.le hle))
private lemma w18_A511_mid_rem_pos {d n : ℤ} (hd : 27 ≤ d)
    (hL : 7*d ≤ n) (hR : n ≤ 11*d) :
    0 < ((7 * n + 55 - 22 * d) * (d * (d - 1) * ((d - 1) * (d - 1))) + (25 * n - 55 + 22 * d) * (n * (n - (d - 1))) - 22 * n * (n - 1) * ((d - 1) * (d - 1))) - 25 * (n - 7 * d) ^ 3 := by
  set u : ℤ := d - 27
  have hu : 0 ≤ u := by omega
  have hdeq : d = u + 27 := by omega
  set x : ℤ := n - (7*d)
  set y : ℤ := (11*d) - n
  have hx : 0 ≤ x := by omega
  have hy : 0 ≤ y := by omega
  have hxy : 0 < x + y := by
    have h1 : x + y = 4 * u + 108 := by dsimp only [x, y]; rw [hdeq]; ring
    rw [h1]; positivity
  have hid : (x + y) ^ 2 * (((7 * n + 55 - 22 * d) * (d * (d - 1) * ((d - 1) * (d - 1))) + (25 * n - 55 + 22 * d) * (n * (n - (d - 1))) - 22 * n * (n - 1) * ((d - 1) * (d - 1))) - 25 * (n - 7 * d) ^ 3) =
      (27 * u ^ 5 + 2541 * u ^ 4 + 88098 * u ^ 3 + 1333835 * u ^ 2 + 7669955 * u + 5784912) * y ^ 2 + (82 * u ^ 5 + 7546 * u ^ 4 + 255268 * u ^ 3 + 3803398 * u ^ 2 + 23332534 * u + 48097908) * x * y + (55 * u ^ 5 + 4653 * u ^ 4 + 138210 * u ^ 3 + 1662619 * u ^ 2 + 7709459 * u + 32888484) * x ^ 2 := by
    dsimp only [x, y]; rw [hdeq]; ring
  have hc0 : (0 : ℤ) < 27 * u ^ 5 + 2541 * u ^ 4 + 88098 * u ^ 3 + 1333835 * u ^ 2 + 7669955 * u + 5784912 := by positivity
  have hc1 : (0 : ℤ) < 82 * u ^ 5 + 7546 * u ^ 4 + 255268 * u ^ 3 + 3803398 * u ^ 2 + 23332534 * u + 48097908 := by positivity
  have hc2 : (0 : ℤ) < 55 * u ^ 5 + 4653 * u ^ 4 + 138210 * u ^ 3 + 1662619 * u ^ 2 + 7709459 * u + 32888484 := by positivity
  have hpos : 0 < (x + y) ^ 2 * (((7 * n + 55 - 22 * d) * (d * (d - 1) * ((d - 1) * (d - 1))) + (25 * n - 55 + 22 * d) * (n * (n - (d - 1))) - 22 * n * (n - 1) * ((d - 1) * (d - 1))) - 25 * (n - 7 * d) ^ 3) := by
    rw [hid]; exact bernstein_pos2 hx hy hxy hc0 hc1 hc2
  have hfac : (0 : ℤ) < (x + y) ^ 2 := by positivity
  by_contra hle; push Not at hle
  exact absurd hpos (not_lt.mpr (mul_nonpos_of_nonneg_of_nonpos hfac.le hle))
private lemma w18_BU0_pos {d n : ℤ} (hd : 24 ≤ d)
    (hL : 14*d + 7 ≤ 7 * n) (hR : 7 * n ≤ 22*d - 77) :
    0 < (n + 16 - d) * (7 * n + 55 - 11 * d) * (7 * n + 44 - 11 * d) + 726 * d - 121 * n * (n - 1) := by
  set u : ℤ := d - 24
  have hu : 0 ≤ u := by omega
  have hdeq : d = u + 24 := by omega
  set x : ℤ := 7 * n - (14*d + 7)
  set y : ℤ := (22*d - 77) - 7 * n
  have hx : 0 ≤ x := by omega
  have hy : 0 ≤ y := by omega
  have hxy : 0 < x + y := by
    have h1 : x + y = 8 * u + 108 := by dsimp only [x, y]; rw [hdeq]; ring
    rw [h1]; positivity
  have hid : 343 * (x + y) ^ 3 * ((n + 16 - d) * (7 * n + 55 - 11 * d) * (7 * n + 44 - 11 * d) + 726 * d - 121 * n * (n - 1)) =
      (3087 * u ^ 3 + 225008 * u ^ 2 + 8693335 * u + 140147742) * y ^ 3 + (29253 * u ^ 3 + 2437652 * u ^ 2 + 77005509 * u + 835886394) * x * y ^ 2 + (90013 * u ^ 3 + 6952792 * u ^ 2 + 179958933 * u + 1552365738) * x ^ 2 * y + (88935 * u ^ 3 + 5756212 * u ^ 2 + 125363623 * u + 918352974) * x ^ 3 := by
    dsimp only [x, y]; rw [hdeq]; ring
  have hc0 : (0 : ℤ) < 3087 * u ^ 3 + 225008 * u ^ 2 + 8693335 * u + 140147742 := by positivity
  have hc1 : (0 : ℤ) < 29253 * u ^ 3 + 2437652 * u ^ 2 + 77005509 * u + 835886394 := by positivity
  have hc2 : (0 : ℤ) < 90013 * u ^ 3 + 6952792 * u ^ 2 + 179958933 * u + 1552365738 := by positivity
  have hc3 : (0 : ℤ) < 88935 * u ^ 3 + 5756212 * u ^ 2 + 125363623 * u + 918352974 := by positivity
  have hpos : 0 < 343 * (x + y) ^ 3 * ((n + 16 - d) * (7 * n + 55 - 11 * d) * (7 * n + 44 - 11 * d) + 726 * d - 121 * n * (n - 1)) := by
    rw [hid]; exact bernstein_pos3 hx hy hxy hc0 hc1 hc2 hc3
  have hfac : (0 : ℤ) < 343 * (x + y) ^ 3 := by positivity
  by_contra hle; push Not at hle
  exact absurd hpos (not_lt.mpr (mul_nonpos_of_nonneg_of_nonpos hfac.le hle))
private lemma w18_B3_pos {d n : ℤ} (hd : 24 ≤ d)
    (hL : 2*d + 1 ≤ n) (hR : n ≤ 7*d - 1) :
    0 < (7 * n - 44) * (d * (d - 1)) + 6 * (25 * n + 44) - 22 * n * (n - 1) := by
  set u : ℤ := d - 24
  have hu : 0 ≤ u := by omega
  have hdeq : d = u + 24 := by omega
  set x : ℤ := n - (2*d + 1)
  set y : ℤ := (7*d - 1) - n
  have hx : 0 ≤ x := by omega
  have hy : 0 ≤ y := by omega
  have hxy : 0 < x + y := by
    have h1 : x + y = 5 * u + 118 := by dsimp only [x, y]; rw [hdeq]; ring
    rw [h1]; positivity
  have hid : (x + y) ^ 2 * ((7 * n - 44) * (d * (d - 1)) + 6 * (25 * n + 44) - 22 * n * (n - 1)) =
      (14 * u ^ 3 + 869 * u ^ 2 + 17813 * u + 120918) * y ^ 2 + (63 * u ^ 3 + 3769 * u ^ 2 + 73464 * u + 463676) * x * y + (49 * u ^ 3 + 2350 * u ^ 2 + 29691 * u + 36430) * x ^ 2 := by
    dsimp only [x, y]; rw [hdeq]; ring
  have hc0 : (0 : ℤ) < 14 * u ^ 3 + 869 * u ^ 2 + 17813 * u + 120918 := by positivity
  have hc1 : (0 : ℤ) < 63 * u ^ 3 + 3769 * u ^ 2 + 73464 * u + 463676 := by positivity
  have hc2 : (0 : ℤ) < 49 * u ^ 3 + 2350 * u ^ 2 + 29691 * u + 36430 := by positivity
  have hpos : 0 < (x + y) ^ 2 * ((7 * n - 44) * (d * (d - 1)) + 6 * (25 * n + 44) - 22 * n * (n - 1)) := by
    rw [hid]; exact bernstein_pos2 hx hy hxy hc0 hc1 hc2
  have hfac : (0 : ℤ) < (x + y) ^ 2 := by positivity
  by_contra hle; push Not at hle
  exact absurd hpos (not_lt.mpr (mul_nonpos_of_nonneg_of_nonpos hfac.le hle))
private lemma w18_T1_lo_pos {d n : ℤ} (hd : 24 ≤ d)
    (hL : 4*d + 2 ≤ 2 * n) (hR : 2 * n ≤ 5*d) :
    0 < -484*d^3 + 264*d^2*n + 968*d^2 - 264*d*n + 2420*d - 484*n^2 + 3124*n - 2904 := by
  set u : ℤ := d - 24
  have hu : 0 ≤ u := by omega
  have hdeq : d = u + 24 := by omega
  set x : ℤ := 2 * n - (4*d + 2)
  set y : ℤ := (5*d) - 2 * n
  have hx : 0 ≤ x := by omega
  have hy : 0 ≤ y := by omega
  have hxy : 0 < x + y := by
    have h1 : x + y = 1 * u + 22 := by dsimp only [x, y]; rw [hdeq]; ring
    rw [h1]; positivity
  have hid : 4 * (x + y) ^ 2 * (-484*d^3 + 264*d^2*n + 968*d^2 - 264*d*n + 2420*d - 484*n^2 + 3124*n - 2904) =
      (176 * u ^ 3 + 7744 * u ^ 2 + 93456 * u + 214368) * y ^ 2 + (880 * u ^ 3 + 48048 * u ^ 2 + 850520 * u + 4891216) * x * y + (704 * u ^ 3 + 39820 * u ^ 2 + 735768 * u + 4442592) * x ^ 2 := by
    dsimp only [x, y]; rw [hdeq]; ring
  have hc0 : (0 : ℤ) < 176 * u ^ 3 + 7744 * u ^ 2 + 93456 * u + 214368 := by positivity
  have hc1 : (0 : ℤ) < 880 * u ^ 3 + 48048 * u ^ 2 + 850520 * u + 4891216 := by positivity
  have hc2 : (0 : ℤ) < 704 * u ^ 3 + 39820 * u ^ 2 + 735768 * u + 4442592 := by positivity
  have hpos : 0 < 4 * (x + y) ^ 2 * (-484*d^3 + 264*d^2*n + 968*d^2 - 264*d*n + 2420*d - 484*n^2 + 3124*n - 2904) := by
    rw [hid]; exact bernstein_pos2 hx hy hxy hc0 hc1 hc2
  have hfac : (0 : ℤ) < 4 * (x + y) ^ 2 := by positivity
  by_contra hle; push Not at hle
  exact absurd hpos (not_lt.mpr (mul_nonpos_of_nonneg_of_nonpos hfac.le hle))
private lemma w18_T1_hi_pos {d n : ℤ} (hd : 24 ≤ d)
    (hL : 4*d + 2 ≤ 2 * n) (hR : 2 * n ≤ 5*d) :
    0 < -10648*d^3 + 15488*d^2*n - 42592*d^2 - 5500*d*n^2 + 8712*d*n + 196988*d + 625*n^3 - 9273*n^2 - 16577*n + 259545 := by
  set u : ℤ := d - 24
  have hu : 0 ≤ u := by omega
  have hdeq : d = u + 24 := by omega
  set x : ℤ := 2 * n - (4*d + 2)
  set y : ℤ := (5*d) - 2 * n
  have hx : 0 ≤ x := by omega
  have hy : 0 ≤ y := by omega
  have hxy : 0 < x + y := by
    have h1 : x + y = 1 * u + 22 := by dsimp only [x, y]; rw [hdeq]; ring
    rw [h1]; positivity
  have hid : 8 * (x + y) ^ 3 * (-10648*d^3 + 15488*d^2*n - 42592*d^2 - 5500*d*n^2 + 8712*d*n + 196988*d + 625*n^3 - 9273*n^2 - 16577*n + 259545) =
      (26624 * u ^ 3 + 1426752 * u ^ 2 + 23547456 * u + 113254528) * y ^ 3 + (83824 * u ^ 3 + 4429376 * u ^ 2 + 71093120 * u + 319586944) * x * y ^ 2 + (84276 * u ^ 3 + 4325700 * u ^ 2 + 65502848 * u + 251593040) * x ^ 2 * y + (27701 * u ^ 3 + 1364326 * u ^ 2 + 18864684 * u + 51915624) * x ^ 3 := by
    dsimp only [x, y]; rw [hdeq]; ring
  have hc0 : (0 : ℤ) < 26624 * u ^ 3 + 1426752 * u ^ 2 + 23547456 * u + 113254528 := by positivity
  have hc1 : (0 : ℤ) < 83824 * u ^ 3 + 4429376 * u ^ 2 + 71093120 * u + 319586944 := by positivity
  have hc2 : (0 : ℤ) < 84276 * u ^ 3 + 4325700 * u ^ 2 + 65502848 * u + 251593040 := by positivity
  have hc3 : (0 : ℤ) < 27701 * u ^ 3 + 1364326 * u ^ 2 + 18864684 * u + 51915624 := by positivity
  have hpos : 0 < 8 * (x + y) ^ 3 * (-10648*d^3 + 15488*d^2*n - 42592*d^2 - 5500*d*n^2 + 8712*d*n + 196988*d + 625*n^3 - 9273*n^2 - 16577*n + 259545) := by
    rw [hid]; exact bernstein_pos3 hx hy hxy hc0 hc1 hc2 hc3
  have hfac : (0 : ℤ) < 8 * (x + y) ^ 3 := by positivity
  by_contra hle; push Not at hle
  exact absurd hpos (not_lt.mpr (mul_nonpos_of_nonneg_of_nonpos hfac.le hle))
private lemma w18_T2_lo_pos {d n : ℤ} (hd : 24 ≤ d)
    (hL : 5*d ≤ 2 * n) (hR : 2 * n ≤ 10*d) :
    0 < -181984*d^3 + 141504*d^2*n - 23232*d^2 - 26400*d*n^2 - 14784*d*n + 1219680*d + 1760*n^3 - 67584*n^2 + 41184*n + 1463616 := by
  set u : ℤ := d - 24
  have hu : 0 ≤ u := by omega
  have hdeq : d = u + 24 := by omega
  set x : ℤ := 2 * n - (5*d)
  set y : ℤ := (10*d) - 2 * n
  have hx : 0 ≤ x := by omega
  have hy : 0 ≤ y := by omega
  have hxy : 0 < x + y := by
    have h1 : x + y = 5 * u + 120 := by dsimp only [x, y]; rw [hdeq]; ring
    rw [h1]; positivity
  have hid : 8 * (x + y) ^ 3 * (-181984*d^3 + 141504*d^2*n - 23232*d^2 - 26400*d*n^2 - 14784*d*n + 1219680*d + 1760*n^3 - 67584*n^2 + 41184*n + 1463616) =
      (274208 * u ^ 3 + 15882240 * u ^ 2 + 299097216 * u + 1832523264) * y ^ 3 + (1672704 * u ^ 3 + 101798400 * u ^ 2 + 2028457728 * u + 13205693952) * x * y ^ 2 + (1862784 * u ^ 3 + 105050880 * u ^ 2 + 1856942208 * u + 9843558912) * x ^ 2 * y + (684288 * u ^ 3 + 34974720 * u ^ 2 + 507741696 * u + 1511668224) * x ^ 3 := by
    dsimp only [x, y]; rw [hdeq]; ring
  have hc0 : (0 : ℤ) < 274208 * u ^ 3 + 15882240 * u ^ 2 + 299097216 * u + 1832523264 := by positivity
  have hc1 : (0 : ℤ) < 1672704 * u ^ 3 + 101798400 * u ^ 2 + 2028457728 * u + 13205693952 := by positivity
  have hc2 : (0 : ℤ) < 1862784 * u ^ 3 + 105050880 * u ^ 2 + 1856942208 * u + 9843558912 := by positivity
  have hc3 : (0 : ℤ) < 684288 * u ^ 3 + 34974720 * u ^ 2 + 507741696 * u + 1511668224 := by positivity
  have hpos : 0 < 8 * (x + y) ^ 3 * (-181984*d^3 + 141504*d^2*n - 23232*d^2 - 26400*d*n^2 - 14784*d*n + 1219680*d + 1760*n^3 - 67584*n^2 + 41184*n + 1463616) := by
    rw [hid]; exact bernstein_pos3 hx hy hxy hc0 hc1 hc2 hc3
  have hfac : (0 : ℤ) < 8 * (x + y) ^ 3 := by positivity
  by_contra hle; push Not at hle
  exact absurd hpos (not_lt.mpr (mul_nonpos_of_nonneg_of_nonpos hfac.le hle))
private lemma w18_T2_hi_pos {d n : ℤ} (hd : 24 ≤ d)
    (hL : 5*d ≤ 2 * n) (hR : 2 * n ≤ 10*d) :
    0 < -4003648*d^3 + 2590368*d^2*n + 2938848*d^2 - 105600*d*n^2 - 9908448*d*n + 69382368*d - 4480*n^3 - 1993728*n^2 + 13843368*n - 18687240 := by
  set u : ℤ := d - 24
  have hu : 0 ≤ u := by omega
  have hdeq : d = u + 24 := by omega
  set x : ℤ := 2 * n - (5*d)
  set y : ℤ := (10*d) - 2 * n
  have hx : 0 ≤ x := by omega
  have hy : 0 ≤ y := by omega
  have hxy : 0 < x + y := by
    have h1 : x + y = 5 * u + 120 := by dsimp only [x, y]; rw [hdeq]; ring
    rw [h1]; positivity
  have hid : 8 * (x + y) ^ 3 * (-4003648*d^3 + 2590368*d^2*n + 2938848*d^2 - 105600*d*n^2 - 9908448*d*n + 69382368*d - 4480*n^3 - 1993728*n^2 + 13843368*n - 18687240) =
      (13938176 * u ^ 3 + 729204096 * u ^ 2 + 11748554784 * u + 54475602624) * y ^ 3 + (81381888 * u ^ 3 + 4638920448 * u ^ 2 + 84812925312 * u + 488066755392) * x * y ^ 2 + (113989248 * u ^ 3 + 6489422208 * u ^ 2 + 117568359072 * u + 659072296512) * x ^ 2 * y + (45985536 * u ^ 3 + 2539385856 * u ^ 2 + 43536308544 * u + 217739703744) * x ^ 3 := by
    dsimp only [x, y]; rw [hdeq]; ring
  have hc0 : (0 : ℤ) < 13938176 * u ^ 3 + 729204096 * u ^ 2 + 11748554784 * u + 54475602624 := by positivity
  have hc1 : (0 : ℤ) < 81381888 * u ^ 3 + 4638920448 * u ^ 2 + 84812925312 * u + 488066755392 := by positivity
  have hc2 : (0 : ℤ) < 113989248 * u ^ 3 + 6489422208 * u ^ 2 + 117568359072 * u + 659072296512 := by positivity
  have hc3 : (0 : ℤ) < 45985536 * u ^ 3 + 2539385856 * u ^ 2 + 43536308544 * u + 217739703744 := by positivity
  have hpos : 0 < 8 * (x + y) ^ 3 * (-4003648*d^3 + 2590368*d^2*n + 2938848*d^2 - 105600*d*n^2 - 9908448*d*n + 69382368*d - 4480*n^3 - 1993728*n^2 + 13843368*n - 18687240) := by
    rw [hid]; exact bernstein_pos3 hx hy hxy hc0 hc1 hc2 hc3
  have hfac : (0 : ℤ) < 8 * (x + y) ^ 3 := by positivity
  by_contra hle; push Not at hle
  exact absurd hpos (not_lt.mpr (mul_nonpos_of_nonneg_of_nonpos hfac.le hle))
private lemma w18_T3_lo_pos {d n : ℤ} (hd : 24 ≤ d)
    (hL : 5*d ≤ n) (hR : n ≤ 7*d - 1) :
    0 < 42592*d^3 + 42108*d^2*n - 1171280*d^2 + 5214*d*n^2 + 680020*d*n + 3527150*d - 171*n^3 - 315370*n^2 - 1987425*n + 15506150 := by
  set u : ℤ := d - 24
  have hu : 0 ≤ u := by omega
  have hdeq : d = u + 24 := by omega
  set x : ℤ := n - (5*d)
  set y : ℤ := (7*d - 1) - n
  have hx : 0 ≤ x := by omega
  have hy : 0 ≤ y := by omega
  have hxy : 0 < x + y := by
    have h1 : x + y = 2 * u + 47 := by dsimp only [x, y]; rw [hdeq]; ring
    rw [h1]; positivity
  have hid : (x + y) ^ 3 * (42592*d^3 + 42108*d^2*n - 1171280*d^2 + 5214*d*n^2 + 680020*d*n + 3527150*d - 171*n^3 - 315370*n^2 - 1987425*n + 15506150) =
      (362107 * u ^ 3 + 20416274 * u ^ 2 + 347850281 * u + 1609906238) * y ^ 3 + (1249167 * u ^ 3 + 67944951 * u ^ 2 + 1082065977 * u + 4150282155) * x * y ^ 2 + (1422609 * u ^ 3 + 74131916 * u ^ 2 + 1079095480 * u + 2914632650) * x ^ 2 * y + (534181 * u ^ 3 + 26506795 * u ^ 2 + 342613350 * u + 356503000) * x ^ 3 := by
    dsimp only [x, y]; rw [hdeq]; ring
  have hc0 : (0 : ℤ) < 362107 * u ^ 3 + 20416274 * u ^ 2 + 347850281 * u + 1609906238 := by positivity
  have hc1 : (0 : ℤ) < 1249167 * u ^ 3 + 67944951 * u ^ 2 + 1082065977 * u + 4150282155 := by positivity
  have hc2 : (0 : ℤ) < 1422609 * u ^ 3 + 74131916 * u ^ 2 + 1079095480 * u + 2914632650 := by positivity
  have hc3 : (0 : ℤ) < 534181 * u ^ 3 + 26506795 * u ^ 2 + 342613350 * u + 356503000 := by positivity
  have hpos : 0 < (x + y) ^ 3 * (42592*d^3 + 42108*d^2*n - 1171280*d^2 + 5214*d*n^2 + 680020*d*n + 3527150*d - 171*n^3 - 315370*n^2 - 1987425*n + 15506150) := by
    rw [hid]; exact bernstein_pos3 hx hy hxy hc0 hc1 hc2 hc3
  have hfac : (0 : ℤ) < (x + y) ^ 3 := by positivity
  by_contra hle; push Not at hle
  exact absurd hpos (not_lt.mpr (mul_nonpos_of_nonneg_of_nonpos hfac.le hle))
private lemma w18_T3_hi_pos {d n : ℤ} (hd : 24 ≤ d)
    (hL : 5*d ≤ n) (hR : n ≤ 7*d - 1) :
    0 < -649528*d^3 + 269588*d^2*n + 2209460*d^2 - 8316*d*n^2 - 1190640*d*n + 6255700*d - 171*n^3 - 254485*n^2 + 1824075*n - 2162875 := by
  set u : ℤ := d - 24
  have hu : 0 ≤ u := by omega
  have hdeq : d = u + 24 := by omega
  set x : ℤ := n - (5*d)
  set y : ℤ := (7*d - 1) - n
  have hx : 0 ≤ x := by omega
  have hy : 0 ≤ y := by omega
  have hxy : 0 < x + y := by
    have h1 : x + y = 2 * u + 47 := by dsimp only [x, y]; rw [hdeq]; ring
    rw [h1]; positivity
  have hid : (x + y) ^ 3 * (-649528*d^3 + 269588*d^2*n + 2209460*d^2 - 8316*d*n^2 - 1190640*d*n + 6255700*d - 171*n^3 - 254485*n^2 + 1824075*n - 2162875) =
      (469137 * u ^ 3 + 23671999 * u ^ 2 + 340963291 * u + 1031234573) * y ^ 3 + (1754617 * u ^ 3 + 88370246 * u ^ 2 + 1263305497 * u + 3665582940) * x * y ^ 2 + (2058299 * u ^ 3 + 101616351 * u ^ 2 + 1382746740 * u + 3098437700) * x ^ 2 * y + (771451 * u ^ 3 + 36821660 * u ^ 2 + 458138100 * u + 446335600) * x ^ 3 := by
    dsimp only [x, y]; rw [hdeq]; ring
  have hc0 : (0 : ℤ) < 469137 * u ^ 3 + 23671999 * u ^ 2 + 340963291 * u + 1031234573 := by positivity
  have hc1 : (0 : ℤ) < 1754617 * u ^ 3 + 88370246 * u ^ 2 + 1263305497 * u + 3665582940 := by positivity
  have hc2 : (0 : ℤ) < 2058299 * u ^ 3 + 101616351 * u ^ 2 + 1382746740 * u + 3098437700 := by positivity
  have hc3 : (0 : ℤ) < 771451 * u ^ 3 + 36821660 * u ^ 2 + 458138100 * u + 446335600 := by positivity
  have hpos : 0 < (x + y) ^ 3 * (-649528*d^3 + 269588*d^2*n + 2209460*d^2 - 8316*d*n^2 - 1190640*d*n + 6255700*d - 171*n^3 - 254485*n^2 + 1824075*n - 2162875) := by
    rw [hid]; exact bernstein_pos3 hx hy hxy hc0 hc1 hc2 hc3
  have hfac : (0 : ℤ) < (x + y) ^ 3 := by positivity
  by_contra hle; push Not at hle
  exact absurd hpos (not_lt.mpr (mul_nonpos_of_nonneg_of_nonpos hfac.le hle))


private lemma w18_boundA_511_hi_pos {d n : ℤ} (hd : 13 ≤ d) (h11d : 11 * d ≤ n)
    (hsq : n ≤ (d - 1) * (d - 1)) :
    0 < (7 * n + 55 - 22 * d) * (d * (d - 1) * ((d - 1) * (d - 1))) +
        (25 * n - 55 + 22 * d) * (n * (n - (d - 1))) - 22 * n * (n - 1) * ((d - 1) * (d - 1)) := by
  have hsq' : n ≤ (d - 1) ^ 2 := by rw [sq]; exact hsq
  have hrem := w18_A511_hi_rem_pos hd h11d hsq'
  have hn0 : 0 ≤ n := by omega
  have hsq_nn : 0 ≤ n * (25 * n - 11 * ((d - 1) * (d - 1))) ^ 2 := by positivity
  linarith

private lemma w18_boundA_511_mid_pos {d n : ℤ} (hd : 27 ≤ d) (h7d : 7 * d ≤ n) (h11d : n ≤ 11 * d) :
    0 < (7 * n + 55 - 22 * d) * (d * (d - 1) * ((d - 1) * (d - 1))) +
        (25 * n - 55 + 22 * d) * (n * (n - (d - 1))) - 22 * n * (n - 1) * ((d - 1) * (d - 1)) := by
  have hrem := w18_A511_mid_rem_pos hd h7d h11d
  have h0 : 0 ≤ n - 7 * d := by omega
  have hcub : 0 ≤ 25 * (n - 7 * d) ^ 3 := by positivity
  linarith

private lemma w18_boundA_nat_false {d n k u_off : ℕ}
    (hd : 10 ≤ d) (hk16 : 16 ≤ k) (h11k : 11 * k ≤ 5 * n)
    (huo_le : 2 * u_off ≤ 3 * k - 5) (huod : u_off + d ≤ n)
    (hAB_A : n * (n - (d - 1)) ≤ d * (d - 1) * ((d - 1) * (d - 1)))
    (hcapA1 : (n - u_off - d) * (d * (d - 1) * ((d - 1) * (d - 1))) +
        (k + u_off + d) * (n * (n - (d - 1))) ≤ n * (n - 1) * ((d - 1) * (d - 1)))
    (h16 : 0 < (2 * (n : ℤ) - 43 - 2 * d) * ((d : ℤ) * (d - 1) * ((d - 1) * (d - 1))) +
        (75 + 2 * (d : ℤ)) * ((n : ℤ) * (n - (d - 1))) - 2 * (n : ℤ) * (n - 1) * ((d - 1) * (d - 1)))
    (h511 : 0 < (7 * (n : ℤ) + 55 - 22 * d) * ((d : ℤ) * (d - 1) * ((d - 1) * (d - 1))) +
        (25 * (n : ℤ) - 55 + 22 * d) * ((n : ℤ) * (n - (d - 1))) - 22 * (n : ℤ) * (n - 1) * ((d - 1) * (d - 1))) :
    False := by
  have hn1 : 1 ≤ n := by omega
  have hnd : d - 1 ≤ n := by omega
  have hd1 : 1 ≤ d := by omega
  have hk5 : 5 ≤ 3 * k := by omega
  have huo_n : u_off ≤ n := by omega
  have hd_sub : d ≤ n - u_off := by omega
  zify [huo_n, hd_sub, huod, hnd, hd1, hn1, hk5] at hcapA1 hAB_A huo_le hk16 h11k
  let D1z : ℤ := (d - 1) * (d - 1)
  let Aw : ℤ := d * (d - 1) * D1z
  let Bw : ℤ := n * (n - (d - 1))
  have h2cap : (2 * (n : ℤ) - (3 * k - 5) - 2 * d) * Aw + (5 * (k : ℤ) - 5 + 2 * d) * Bw ≤
      2 * (n : ℤ) * (n - 1) * D1z := by
    have hdiff : 0 ≤ ((3 * (k : ℤ) - 5) - 2 * u_off) * (Aw - Bw) :=
      mul_nonneg (by omega) (by dsimp only [Aw, Bw, D1z]; linarith)
    have hid : 2 * (((n : ℤ) - u_off - d) * Aw + (k + u_off + d) * Bw) -
        ((2 * n - (3 * k - 5) - 2 * d) * Aw + (5 * k - 5 + 2 * d) * Bw) =
        ((3 * k - 5) - 2 * u_off) * (Aw - Bw) := by ring
    dsimp only [Aw, Bw, D1z] at hdiff hid ⊢
    linarith
  have hfk_le : (2 * (n : ℤ) - (3 * k - 5) - 2 * d) * Aw + (5 * (k : ℤ) - 5 + 2 * d) * Bw -
      2 * (n : ℤ) * (n - 1) * D1z ≤ 0 := by linarith
  have hcomb : (5 * (n : ℤ) - 176) *
      ((2 * n - (3 * k - 5) - 2 * d) * Aw + (5 * k - 5 + 2 * d) * Bw - 2 * n * (n - 1) * D1z) =
      (5 * n - 11 * k) *
        ((2 * n - 43 - 2 * d) * Aw + (75 + 2 * d) * Bw - 2 * n * (n - 1) * D1z) +
      (k - 16) *
        ((7 * n + 55 - 22 * d) * Aw + (25 * n - 55 + 22 * d) * Bw - 22 * n * (n - 1) * D1z) := by
    ring
  have h5n_gt : (0 : ℤ) < 5 * n - 176 := by omega
  have hpos_rhs : 0 <
      (5 * (n : ℤ) - 11 * k) *
        ((2 * n - 43 - 2 * d) * Aw + (75 + 2 * d) * Bw - 2 * n * (n - 1) * D1z) +
      (k - 16) *
        ((7 * n + 55 - 22 * d) * Aw + (25 * n - 55 + 22 * d) * Bw - 22 * n * (n - 1) * D1z) := by
    by_cases hk16e : (k : ℤ) = 16
    · rw [hk16e]; simp only [sub_self, zero_mul, add_zero]
      have h1 : (0 : ℤ) < 5 * n - 11 * 16 := by omega
      exact mul_pos h1 h16
    · have h1 : 0 ≤ (5 * (n : ℤ) - 11 * k) *
          ((2 * n - 43 - 2 * d) * Aw + (75 + 2 * d) * Bw - 2 * n * (n - 1) * D1z) :=
        mul_nonneg (by omega) h16.le
      have h2 : 0 < ((k : ℤ) - 16) *
          ((7 * n + 55 - 22 * d) * Aw + (25 * n - 55 + 22 * d) * Bw - 22 * n * (n - 1) * D1z) :=
        mul_pos (by omega) h511
      linarith
  have hle_lhs : (5 * (n : ℤ) - 176) *
      ((2 * n - (3 * k - 5) - 2 * d) * Aw + (5 * k - 5 + 2 * d) * Bw - 2 * n * (n - 1) * D1z) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos h5n_gt.le hfk_le
  linarith

private lemma w18_boundBU0_nat_false {d n k m : ℕ}
    (hd : 24 ≤ d) (h2d : 2 * d + 1 ≤ n)
    (hk16 : 16 ≤ k) (h11k : 11 * k ≤ 5 * n) (hm2 : 2 * m ≤ k - 1)
    (hU0 : n < k - 2 + m + d)
    (hcapU0 : (n + k - d) * ((d - (k + 1 - 2 * m)) * (d - (k + 1 - 2 * m) - 1)) + 6 * d ≤
        n * (n - 1)) :
    False := by
  have h7n_le : 7 * n ≤ 22 * d - 77 := by omega
  have hsz_lb : 7 * n + 55 - 11 * d ≤ 11 * (d - (k + 1 - 2 * m)) := by omega
  have hsz1_lb : 7 * n + 44 - 11 * d ≤ 11 * (d - (k + 1 - 2 * m) - 1) := by omega
  have hmul : (7 * n + 55 - 11 * d) * (7 * n + 44 - 11 * d) ≤
      121 * ((d - (k + 1 - 2 * m)) * (d - (k + 1 - 2 * m) - 1)) := by
    calc _ ≤ (11 * (d - (k + 1 - 2 * m))) * (11 * (d - (k + 1 - 2 * m) - 1)) :=
          Nat.mul_le_mul hsz_lb hsz1_lb
      _ = 121 * ((d - (k + 1 - 2 * m)) * (d - (k + 1 - 2 * m) - 1)) := by ring
  have hcap121 : (n + 16 - d) * ((7 * n + 55 - 11 * d) * (7 * n + 44 - 11 * d)) + 726 * d ≤
      121 * (n * (n - 1)) := by
    have h1 := Nat.mul_le_mul (by omega : n + 16 - d ≤ n + k - d) hmul
    have h2 : (n + k - d) * (121 * ((d - (k + 1 - 2 * m)) * (d - (k + 1 - 2 * m) - 1))) =
        121 * ((n + k - d) * ((d - (k + 1 - 2 * m)) * (d - (k + 1 - 2 * m) - 1))) := by ring
    omega
  have h11d_le : 11 * d ≤ 7 * n + 44 := by omega
  have h11d_le2 : 11 * d ≤ 7 * n + 55 := by omega
  have hd_le : d ≤ n + 16 := by omega
  have hn1 : 1 ≤ n := by omega
  zify [hd_le, h11d_le, h11d_le2, hn1] at hcap121
  have hpos := w18_BU0_pos (d := (d : ℤ)) (n := (n : ℤ)) (by omega) (by omega) (by omega)
  linarith

private lemma w18_boundB3_nat_false {d n k m : ℕ}
    (hd : 24 ≤ d) (h2d : 2 * d + 1 ≤ n) (h7d : n ≤ 7 * d - 1)
    (hk16 : 16 ≤ k) (h11k : 11 * k ≤ 5 * n)
    (h22m : 22 * m + 22 * d ≤ 5 * n + 88) (huod : k - 2 + m + d ≤ n)
    (hcapB3 : (n - (k - 2 + m) - d) * (d * (d - 1)) + 6 * (k + (k - 2 + m) + d) ≤ n * (n - 1)) :
    False := by
  have hd1 : 1 ≤ d := by omega
  have hn1 : 1 ≤ n := by omega
  have hk2 : 2 ≤ k := by omega
  have hsub1 : k - 2 + m ≤ n := by omega
  have hd_sub : d ≤ n - (k - 2 + m) := by omega
  zify [hd_sub, hsub1, hk2, hd1, hn1] at hcapB3 h11k h22m
  have hdd12 : (0 : ℤ) ≤ (d : ℤ) * (d - 1) - 12 := by nlinarith
  have hdd6 : (0 : ℤ) ≤ (d : ℤ) * (d - 1) - 6 := by nlinarith
  have hnonneg : 0 ≤ (5 * (n : ℤ) - 11 * k) * (2 * ((d : ℤ) * (d - 1) - 12)) +
      (5 * n + 88 - 22 * d - 22 * m) * ((d : ℤ) * (d - 1) - 6) :=
    add_nonneg (mul_nonneg (by omega) (by linarith)) (mul_nonneg (by omega) hdd6)
  have hid : 22 * (((n : ℤ) - (k - 2 + m) - d) * (d * (d - 1)) + 6 * (k + (k - 2 + m) + d)) -
      ((7 * n - 44) * (d * (d - 1)) + 6 * (25 * n + 44)) =
      (5 * n - 11 * k) * (2 * (d * (d - 1) - 12)) +
      (5 * n + 88 - 22 * d - 22 * m) * (d * (d - 1) - 6) := by ring
  have hpos := w18_B3_pos (d := (d : ℤ)) (n := (n : ℤ)) (by omega) (by omega) (by omega)
  linarith

private lemma w18_Q121_pos {d n m : ℤ}
    (hd : 24 ≤ d) (h2d : 2 * d + 1 ≤ n) (h7d : n ≤ 7 * d - 1)
    (hm1 : 1 ≤ m) (h22m_lo : 5 * n + 88 < 22 * m + 22 * d) (h22m_hi : 22 * m ≤ 5 * n - 11) :
    0 < 44 * (6 * n + 22 - 11 * m - 11 * d) * d * (d - 1) +
        5 * (m - 1) * (22 * d - 5 * n - 33 + 22 * m) * (22 * d - 5 * n - 55 + 22 * m) +
        264 * (10 * n + 33 - 44 * m + 11 * d) - 484 * n * (n - 1) := by
  by_cases hI1 : 2 * n ≤ 5 * d
  · have hlo := w18_T1_lo_pos hd (by omega : 4 * d + 2 ≤ 2 * n) hI1
    have hhi := w18_T1_hi_pos hd (by omega : 4 * d + 2 ≤ 2 * n) hI1
    have hL_id : (5 * n - 33) * (-484*d^3 + 1936*d^2*m + 264*d^2*n - 968*d^2 - 1100*d*m*n - 4356*d*m + 836*d*n + 6776*d + 125*m*n^2 + 1100*m*n - 9801*m - 609*n^2 + 2024*n + 6897) =
        (5 * n - 11 - 22 * m) * (-484*d^3 + 264*d^2*n + 968*d^2 - 264*d*n + 2420*d - 484*n^2 + 3124*n - 2904) + (m - 1) * (-10648*d^3 + 15488*d^2*n - 42592*d^2 - 5500*d*n^2 + 8712*d*n + 196988*d + 625*n^3 - 9273*n^2 - 16577*n + 259545) := by ring
    have hconv : (44 * (6 * n + 22 - 11 * m - 11 * d) * d * (d - 1) +
        5 * (m - 1) * (22 * d - 5 * n - 33 + 22 * m) * (22 * d - 5 * n - 55 + 22 * m) +
        264 * (10 * n + 33 - 44 * m + 11 * d) - 484 * n * (n - 1)) - (-484*d^3 + 1936*d^2*m + 264*d^2*n - 968*d^2 - 1100*d*m*n - 4356*d*m + 836*d*n + 6776*d + 125*m*n^2 + 1100*m*n - 9801*m - 609*n^2 + 2024*n + 6897) =
        220 * (m - 1) ^ 2 * (22 * d + 11 * m - 5 * n - 33) := by ring
    have hfac : 0 ≤ 220 * (m - 1) ^ 2 * (22 * d + 11 * m - 5 * n - 33) := by
      have h1 : 0 ≤ (m - 1) ^ 2 := sq_nonneg _
      have h2 : 0 ≤ 22 * d + 11 * m - 5 * n - 33 := by omega
      positivity
    have hden : (0 : ℤ) < 5 * n - 33 := by omega
    have hL_pos : 0 < -484*d^3 + 1936*d^2*m + 264*d^2*n - 968*d^2 - 1100*d*m*n - 4356*d*m + 836*d*n + 6776*d + 125*m*n^2 + 1100*m*n - 9801*m - 609*n^2 + 2024*n + 6897 := by
      have hprod : 0 < (5 * n - 33) * (-484*d^3 + 1936*d^2*m + 264*d^2*n - 968*d^2 - 1100*d*m*n - 4356*d*m + 836*d*n + 6776*d + 125*m*n^2 + 1100*m*n - 9801*m - 609*n^2 + 2024*n + 6897) := by
        rw [hL_id]
        by_cases hm1e : m = 1
        · rw [hm1e]; simp only [sub_self, zero_mul, add_zero]
          exact mul_pos (by omega) hlo
        · have ha : 0 ≤ (5 * n - 11 - 22 * m) * (-484*d^3 + 264*d^2*n + 968*d^2 - 264*d*n + 2420*d - 484*n^2 + 3124*n - 2904) := mul_nonneg (by omega) hlo.le
          have hb : 0 < (m - 1) * (-10648*d^3 + 15488*d^2*n - 42592*d^2 - 5500*d*n^2 + 8712*d*n + 196988*d + 625*n^3 - 9273*n^2 - 16577*n + 259545) := mul_pos (by omega) hhi
          linarith
      by_contra hle; push Not at hle
      exact absurd hprod (not_lt.mpr (mul_nonpos_of_nonneg_of_nonpos hden.le hle))
    linarith
  · push Not at hI1
    by_cases hI2 : n ≤ 5 * d
    · have hlo := w18_T2_lo_pos hd (by omega : 5 * d ≤ 2 * n) (by omega : 2 * n ≤ 10 * d)
      have hhi := w18_T2_hi_pos hd (by omega : 5 * d ≤ 2 * n) (by omega : 2 * n ≤ 10 * d)
      have hL_id : (5 * n - 33) * (-181984*d^3 - 104544*d^2*m + 141504*d^2*n + 81312*d^2 + 95040*d*m*n - 1289376*d*m - 26400*d*n^2 - 109824*d*n + 2509056*d - 8640*m*n^2 - 158400*m*n + 1542024*m + 1760*n^3 - 58944*n^2 + 199584*n - 78408) =
          (5 * n - 11 - 22 * m) * (-181984*d^3 + 141504*d^2*n - 23232*d^2 - 26400*d*n^2 - 14784*d*n + 1219680*d + 1760*n^3 - 67584*n^2 + 41184*n + 1463616) + (m - 1) * (-4003648*d^3 + 2590368*d^2*n + 2938848*d^2 - 105600*d*n^2 - 9908448*d*n + 69382368*d - 4480*n^3 - 1993728*n^2 + 13843368*n - 18687240) := by ring
      have hconv : 216 * (44 * (6 * n + 22 - 11 * m - 11 * d) * d * (d - 1) +
          5 * (m - 1) * (22 * d - 5 * n - 33 + 22 * m) * (22 * d - 5 * n - 55 + 22 * m) +
          264 * (10 * n + 33 - 44 * m + 11 * d) - 484 * n * (n - 1)) - (-181984*d^3 - 104544*d^2*m + 141504*d^2*n + 81312*d^2 + 95040*d*m*n - 1289376*d*m - 26400*d*n^2 - 109824*d*n + 2509056*d - 8640*m*n^2 - 158400*m*n + 1542024*m + 1760*n^3 - 58944*n^2 + 199584*n - 78408) =
          440 * (2 * d + 6 * m - n) ^ 2 * (44 * d + 33 * m - 4 * n - 165) := by ring
      have hfac : 0 ≤ 440 * (2 * d + 6 * m - n) ^ 2 * (44 * d + 33 * m - 4 * n - 165) := by
        have h1 : 0 ≤ (2 * d + 6 * m - n) ^ 2 := sq_nonneg _
        have h2 : 0 ≤ 44 * d + 33 * m - 4 * n - 165 := by omega
        positivity
      have hden : (0 : ℤ) < 5 * n - 33 := by omega
      have hL_pos : 0 < -181984*d^3 - 104544*d^2*m + 141504*d^2*n + 81312*d^2 + 95040*d*m*n - 1289376*d*m - 26400*d*n^2 - 109824*d*n + 2509056*d - 8640*m*n^2 - 158400*m*n + 1542024*m + 1760*n^3 - 58944*n^2 + 199584*n - 78408 := by
        have hprod : 0 < (5 * n - 33) * (-181984*d^3 - 104544*d^2*m + 141504*d^2*n + 81312*d^2 + 95040*d*m*n - 1289376*d*m - 26400*d*n^2 - 109824*d*n + 2509056*d - 8640*m*n^2 - 158400*m*n + 1542024*m + 1760*n^3 - 58944*n^2 + 199584*n - 78408) := by
          rw [hL_id]
          by_cases hm1e : m = 1
          · rw [hm1e]; simp only [sub_self, zero_mul, add_zero]
            exact mul_pos (by omega) hlo
          · have ha : 0 ≤ (5 * n - 11 - 22 * m) * (-181984*d^3 + 141504*d^2*n - 23232*d^2 - 26400*d*n^2 - 14784*d*n + 1219680*d + 1760*n^3 - 67584*n^2 + 41184*n + 1463616) := mul_nonneg (by omega) hlo.le
            have hb : 0 < (m - 1) * (-4003648*d^3 + 2590368*d^2*n + 2938848*d^2 - 105600*d*n^2 - 9908448*d*n + 69382368*d - 4480*n^3 - 1993728*n^2 + 13843368*n - 18687240) := mul_pos (by omega) hhi
            linarith
        by_contra hle; push Not at hle
        exact absurd hprod (not_lt.mpr (mul_nonpos_of_nonneg_of_nonpos hden.le hle))
      linarith
    · push Not at hI2
      have hlo := w18_T3_lo_pos hd (by omega : 5 * d ≤ n) h7d
      have hhi := w18_T3_hi_pos hd (by omega : 5 * d ≤ n) h7d
      have hL_id : 22 * (22 * d - 99) * (-29524*d^3 - 31460*d^2*m + 19404*d^2*n + 84700*d^2 + 10340*d*m*n + 12100*d*m - 2728*d*n^2 - 51700*d*n + 290400*d - 615*m*n^2 - 38500*m*n + 178475*m + 132*n^3 - 3125*n^2 + 23100*n - 9075) =
          (5 * n - 11 - 22 * m) * (42592*d^3 + 42108*d^2*n - 1171280*d^2 + 5214*d*n^2 + 680020*d*n + 3527150*d - 171*n^3 - 315370*n^2 - 1987425*n + 15506150) + (22 * m - 5 * n - 88 + 22 * d) * (-649528*d^3 + 269588*d^2*n + 2209460*d^2 - 8316*d*n^2 - 1190640*d*n + 6255700*d - 171*n^3 - 254485*n^2 + 1824075*n - 2162875) := by ring
      have hconv : 25 * (44 * (6 * n + 22 - 11 * m - 11 * d) * d * (d - 1) +
          5 * (m - 1) * (22 * d - 5 * n - 33 + 22 * m) * (22 * d - 5 * n - 55 + 22 * m) +
          264 * (10 * n + 33 - 44 * m + 11 * d) - 484 * n * (n - 1)) - (-29524*d^3 - 31460*d^2*m + 19404*d^2*n + 84700*d^2 + 10340*d*m*n + 12100*d*m - 2728*d*n^2 - 51700*d*n + 290400*d - 615*m*n^2 - 38500*m*n + 178475*m + 132*n^3 - 3125*n^2 + 23100*n - 9075) =
          44 * (3 * d + 5 * m - n) ^ 2 * (44 * d + 55 * m - 3 * n - 275) := by ring
      have hfac : 0 ≤ 44 * (3 * d + 5 * m - n) ^ 2 * (44 * d + 55 * m - 3 * n - 275) := by
        have h1 : 0 ≤ (3 * d + 5 * m - n) ^ 2 := sq_nonneg _
        have h2 : 0 ≤ 44 * d + 55 * m - 3 * n - 275 := by omega
        positivity
      have hden : (0 : ℤ) < 22 * (22 * d - 99) := by omega
      have hL_pos : 0 < -29524*d^3 - 31460*d^2*m + 19404*d^2*n + 84700*d^2 + 10340*d*m*n + 12100*d*m - 2728*d*n^2 - 51700*d*n + 290400*d - 615*m*n^2 - 38500*m*n + 178475*m + 132*n^3 - 3125*n^2 + 23100*n - 9075 := by
        have hprod : 0 < 22 * (22 * d - 99) * (-29524*d^3 - 31460*d^2*m + 19404*d^2*n + 84700*d^2 + 10340*d*m*n + 12100*d*m - 2728*d*n^2 - 51700*d*n + 290400*d - 615*m*n^2 - 38500*m*n + 178475*m + 132*n^3 - 3125*n^2 + 23100*n - 9075) := by
          rw [hL_id]
          have ha : 0 ≤ (5 * n - 11 - 22 * m) * (42592*d^3 + 42108*d^2*n - 1171280*d^2 + 5214*d*n^2 + 680020*d*n + 3527150*d - 171*n^3 - 315370*n^2 - 1987425*n + 15506150) := mul_nonneg (by omega) hlo.le
          have hb : 0 < (22 * m - 5 * n - 88 + 22 * d) * (-649528*d^3 + 269588*d^2*n + 2209460*d^2 - 8316*d*n^2 - 1190640*d*n + 6255700*d - 171*n^3 - 254485*n^2 + 1824075*n - 2162875) := mul_pos (by omega) hhi
          linarith
        by_contra hle; push Not at hle
        exact absurd hprod (not_lt.mpr (mul_nonpos_of_nonneg_of_nonpos hden.le hle))
      linarith

private lemma w18_boundBmain_nat_false {d n k m : ℕ}
    (hd : 24 ≤ d) (h2d : 2 * d + 1 ≤ n) (h7d : n ≤ 7 * d - 1)
    (hk16 : 16 ≤ k) (h11k : 11 * k ≤ 5 * n) (hm1 : 1 ≤ m) (hm2 : 2 * m ≤ k - 1)
    (h22m_gt : 5 * n + 88 < 22 * m + 22 * d) (huod : k - 2 + m + d ≤ n)
    (hcap : (n - (k - 2 + m) - d) * (d * (d - 1)) +
        5 * (m - 1) * (max 3 (d - (k + 3 - 2 * m) / 2) * (max 3 (d - (k + 3 - 2 * m) / 2) - 1)) +
        6 * (2 * k + 3 - 4 * m + d) ≤ n * (n - 1)) :
    False := by
  have hms_le : (k + 3 - 2 * m) / 2 ≤ d - 3 := by omega
  have hsz_eq : max 3 (d - (k + 3 - 2 * m) / 2) = d - (k + 3 - 2 * m) / 2 := by omega
  rw [hsz_eq] at hcap
  have hs2_le : 2 * d + 2 * m - k - 3 ≤ 2 * (d - (k + 3 - 2 * m) / 2) := by omega
  have hs2m2_le : 2 * d + 2 * m - k - 5 ≤ 2 * (d - (k + 3 - 2 * m) / 2 - 1) := by omega
  have hmul4 : (2 * d + 2 * m - k - 3) * (2 * d + 2 * m - k - 5) ≤
      4 * ((d - (k + 3 - 2 * m) / 2) * (d - (k + 3 - 2 * m) / 2 - 1)) := by
    calc _ ≤ (2 * (d - (k + 3 - 2 * m) / 2)) * (2 * (d - (k + 3 - 2 * m) / 2 - 1)) :=
          Nat.mul_le_mul hs2_le hs2m2_le
      _ = 4 * ((d - (k + 3 - 2 * m) / 2) * (d - (k + 3 - 2 * m) / 2 - 1)) := by ring
  have hcap4 : 4 * ((n - (k - 2 + m) - d) * (d * (d - 1))) +
      5 * (m - 1) * ((2 * d + 2 * m - k - 3) * (2 * d + 2 * m - k - 5)) +
      24 * (2 * k + 3 - 4 * m + d) ≤ 4 * (n * (n - 1)) := by
    have h1 := Nat.mul_le_mul_left (5 * (m - 1)) hmul4
    have h2 : 5 * (m - 1) * (4 * ((d - (k + 3 - 2 * m) / 2) * (d - (k + 3 - 2 * m) / 2 - 1))) =
        4 * (5 * (m - 1) * ((d - (k + 3 - 2 * m) / 2) * (d - (k + 3 - 2 * m) / 2 - 1))) := by ring
    omega
  have hcap4z : 4 * (((n : ℤ) - ((k : ℤ) - 2 + m) - d) * (d * (d - 1))) +
      5 * ((m : ℤ) - 1) * ((2 * d + 2 * m - k - 3) * (2 * d + 2 * m - k - 5)) +
      24 * (2 * k + 3 - 4 * m + d) ≤ 4 * ((n : ℤ) * (n - 1)) := by
    have hd1 : 1 ≤ d := by omega
    have hn1 : 1 ≤ n := by omega
    have hk2 : 2 ≤ k := by omega
    have hsub1 : k - 2 + m ≤ n := by omega
    have hd_sub : d ≤ n - (k - 2 + m) := by omega
    have h4m : 4 * m ≤ 2 * k + 3 := by omega
    have hdm_k : k ≤ 2 * d + 2 * m := by omega
    have hdm_k3 : 3 ≤ 2 * d + 2 * m - k := by omega
    have hdm_k5 : 5 ≤ 2 * d + 2 * m - k := by omega
    zify [hd_sub, hsub1, hk2, hd1, hn1, hm1, h4m, hdm_k, hdm_k3, hdm_k5] at hcap4
    linarith only [hcap4]
  have h11kz : 11 * (k : ℤ) ≤ 5 * n := by exact_mod_cast h11k
  have hm1z : (1 : ℤ) ≤ m := by exact_mod_cast hm1
  have hm2z : 2 * (m : ℤ) ≤ k - 1 := by omega
  have h22m_gtz : 5 * (n : ℤ) + 88 < 22 * m + 22 * d := by exact_mod_cast h22m_gt
  have hmono_k :
      44 * (6 * (n : ℤ) + 22 - 11 * m - 11 * d) * d * (d - 1) +
      5 * (m - 1) * (22 * d - 5 * n - 33 + 22 * m) * (22 * d - 5 * n - 55 + 22 * m) +
      264 * (10 * n + 33 - 44 * m + 11 * d) ≤
      121 * (4 * ((n - (k - 2 + m) - d) * (d * (d - 1))) +
        5 * (m - 1) * ((2 * d + 2 * m - k - 3) * (2 * d + 2 * m - k - 5)) +
        24 * (2 * k + 3 - 4 * m + d)) := by
    have hdk : (0 : ℤ) ≤ 5 * n - 11 * k := by omega
    have hdd : (0 : ℤ) ≤ 44 * (d : ℤ) * (d - 1) - 528 := by nlinarith
    have hlin_k : 0 ≤ (5 * (n : ℤ) - 11 * k) * (44 * d * (d - 1) - 528) := mul_nonneg hdk hdd
    have hlin_part :
        44 * (6 * (n : ℤ) + 22 - 11 * m - 11 * d) * d * (d - 1) + 264 * (10 * n + 33 - 44 * m + 11 * d) ≤
        121 * (4 * ((n - (k - 2 + m) - d) * (d * (d - 1))) + 24 * (2 * k + 3 - 4 * m + d)) := by
      have hid : 121 * (4 * (((n : ℤ) - (k - 2 + m) - d) * (d * (d - 1))) + 24 * (2 * k + 3 - 4 * m + d)) -
          (44 * (6 * n + 22 - 11 * m - 11 * d) * d * (d - 1) + 264 * (10 * n + 33 - 44 * m + 11 * d)) =
          (5 * n - 11 * k) * (44 * d * (d - 1) - 528) := by ring
      linarith only [hid, hlin_k]
    have hs_part :
        5 * ((m : ℤ) - 1) * (22 * d - 5 * n - 33 + 22 * m) * (22 * d - 5 * n - 55 + 22 * m) ≤
        121 * (5 * ((m : ℤ) - 1) * ((2 * d + 2 * m - k - 3) * (2 * d + 2 * m - k - 5))) := by
      have hs_diff :
          121 * ((2 * (d : ℤ) + 2 * m - k - 3) * (2 * d + 2 * m - k - 5)) -
          (22 * d - 5 * n - 33 + 22 * m) * (22 * d - 5 * n - 55 + 22 * m) =
          (5 * n - 11 * k) * ((22 * d - 11 * k - 33 + 22 * m) + (22 * d - 5 * n - 55 + 22 * m)) := by
        ring
      have hs_nn : 0 ≤ (5 * (n : ℤ) - 11 * k) *
          ((22 * d - 11 * k - 33 + 22 * m) + (22 * d - 5 * n - 55 + 22 * m)) := by
        apply mul_nonneg hdk; omega
      have hmul_nn : 0 ≤ 5 * ((m : ℤ) - 1) *
          (121 * ((2 * d + 2 * m - k - 3) * (2 * d + 2 * m - k - 5)) -
           (22 * d - 5 * n - 33 + 22 * m) * (22 * d - 5 * n - 55 + 22 * m)) := by
        rw [hs_diff]; exact mul_nonneg (by omega) hs_nn
      have hid2 :
          121 * (5 * ((m : ℤ) - 1) * ((2 * d + 2 * m - k - 3) * (2 * d + 2 * m - k - 5))) -
          5 * ((m : ℤ) - 1) * (22 * d - 5 * n - 33 + 22 * m) * (22 * d - 5 * n - 55 + 22 * m) =
          5 * ((m : ℤ) - 1) *
            (121 * ((2 * d + 2 * m - k - 3) * (2 * d + 2 * m - k - 5)) -
             (22 * d - 5 * n - 33 + 22 * m) * (22 * d - 5 * n - 55 + 22 * m)) := by ring
      linarith only [hid2, hmul_nn]
    have hsum := add_le_add hlin_part hs_part
    have hrearrL :
        (44 * (6 * (n : ℤ) + 22 - 11 * m - 11 * d) * d * (d - 1) + 264 * (10 * n + 33 - 44 * m + 11 * d)) +
        5 * (m - 1) * (22 * d - 5 * n - 33 + 22 * m) * (22 * d - 5 * n - 55 + 22 * m) =
        44 * (6 * n + 22 - 11 * m - 11 * d) * d * (d - 1) +
        5 * (m - 1) * (22 * d - 5 * n - 33 + 22 * m) * (22 * d - 5 * n - 55 + 22 * m) +
        264 * (10 * n + 33 - 44 * m + 11 * d) := by ring
    have hrearrR :
        121 * (4 * (((n : ℤ) - (k - 2 + m) - d) * (d * (d - 1))) + 24 * (2 * k + 3 - 4 * m + d)) +
        121 * (5 * (m - 1) * ((2 * d + 2 * m - k - 3) * (2 * d + 2 * m - k - 5))) =
        121 * (4 * ((n - (k - 2 + m) - d) * (d * (d - 1))) +
          5 * (m - 1) * ((2 * d + 2 * m - k - 3) * (2 * d + 2 * m - k - 5)) +
          24 * (2 * k + 3 - 4 * m + d)) := by ring
    rw [hrearrL, hrearrR] at hsum
    exact hsum
  have hQpos := w18_Q121_pos (d := (d : ℤ)) (n := (n : ℤ)) (m := (m : ℤ))
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  linarith only [hcap4z, hmono_k, hQpos]

-- ============================================================================
-- Region 3: Fast short-circuited decide boxes with smin = max 3 ⌈n/(d-1)⌉
-- ============================================================================

private def w18BoundAOk (d n k m : ℕ) : Bool :=
  let D1 := (d - 1) * (d - 1)
  let u_out := n - (k - 2 + m) - d
  n * (n - 1) * D1 < u_out * (d * (d - 1) * D1) + (n + k - u_out) * (n * (n - (d - 1)))

private def w18BoundBOk (d n k m : ℕ) : Bool :=
  let U_sz := n - (k - 2 + m)
  let u_out := U_sz - d
  let rs_out := 5 * (m - 1) - (d - U_sz)
  let rb_out := n + k - d - u_out - rs_out
  let smin := max 3 ((n + d - 2) / (d - 1))
  let sz_s := max smin (d - (k + 3 - 2 * m) / 2)
  let sz_b := max smin (d - (k + 1 - 2 * m))
  n * (n - 1) < u_out * (d * (d - 1)) + rs_out * (sz_s * (sz_s - 1)) +
    rb_out * (sz_b * (sz_b - 1)) + d * (smin * (smin - 1))

private def allRangeAux : ℕ → ℕ → ℕ → (ℕ → Bool) → Bool
  | 0, _, _, _ => false
  | fuel + 1, lo, len, f =>
    match len with
    | 0 => true
    | 1 => f lo
    | m + 2 =>
      let half := (m + 2) / 2
      allRangeAux fuel lo half f && allRangeAux fuel (lo + half) (m + 2 - half) f

private def allRange (lo len : ℕ) (f : ℕ → Bool) : Bool := allRangeAux 10 lo len f

private lemma allRangeAux_spec : ∀ (fuel lo len : ℕ) (f : ℕ → Bool),
    allRangeAux fuel lo len f = true → ∀ i < len, f (lo + i) = true := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ h; simp [allRangeAux] at h
  | succ fuel ih =>
    intro lo len f hok i hi
    match len with
    | 0 => omega
    | 1 =>
      have hi0 : i = 0 := by omega
      subst hi0; simpa [allRangeAux] using hok
    | m + 2 =>
      unfold allRangeAux at hok
      dsimp only at hok
      rw [Bool.and_eq_true] at hok
      by_cases hil : i < (m + 2) / 2
      · exact ih lo ((m + 2) / 2) f hok.1 i hil
      · have h2 := ih (lo + (m + 2) / 2) (m + 2 - (m + 2) / 2) f hok.2 (i - (m + 2) / 2) (by omega)
        rwa [show lo + (m + 2) / 2 + (i - (m + 2) / 2) = lo + i by omega] at h2

private lemma allRange_spec (len lo : ℕ) (f : ℕ → Bool)
    (hok : allRange lo len f = true) : ∀ i < len, f (lo + i) = true :=
  allRangeAux_spec 10 lo len f hok

private def w18Reg3KOk (d n k : ℕ) : Bool :=
  let m_hi := (k - 1) / 2
  w18BoundAOk d n k m_hi ||
  allRange 1 m_hi fun m => w18BoundAOk d n k m || w18BoundBOk d n k m

private def w18Reg3NOk (d n : ℕ) : Bool :=
  let k_hi := (5 * n) / 11
  if k_hi < 16 then true
  else allRange 16 (k_hi + 1 - 16) fun k => w18Reg3KOk d n k

private def w18Reg3Box (d_lo d_cnt : ℕ) : Bool :=
  allRange d_lo d_cnt fun d =>
    let n_lo := max 36 (2 * d + 1)
    let n_hi := min ((d - 1) * (d - 1)) (11 * d - 1)
    if n_hi < n_lo then true
    else allRange n_lo (n_hi + 1 - n_lo) fun n => w18Reg3NOk d n

private def w18MidBox (d_lo d_cnt : ℕ) : Bool :=
  allRange d_lo d_cnt fun d =>
    let n_lo := 7 * d
    let n_hi := 11 * d - 1
    allRange n_lo (n_hi + 1 - n_lo) fun n => w18Reg3NOk d n

private theorem w18Reg3BoxA_true : w18Reg3Box 7 9 = true := by decide
private theorem w18Reg3BoxB_true : w18Reg3Box 16 2 = true := by decide
private theorem w18Reg3BoxC_true : w18Reg3Box 18 1 = true := by decide
private theorem w18Reg3BoxD_true : w18Reg3Box 19 1 = true := by decide
private theorem w18Reg3BoxE_true : w18Reg3Box 20 1 = true := by decide
private theorem w18Reg3BoxF_true : w18Reg3Box 21 1 = true := by decide
private theorem w18Reg3BoxG_true : w18Reg3Box 22 1 = true := by decide
private theorem w18Reg3BoxH_true : w18Reg3Box 23 1 = true := by decide
private theorem w18MidBoxA_true : w18MidBox 24 1 = true := by decide
private theorem w18MidBoxB_true : w18MidBox 25 2 = true := by decide

private lemma w18BoundAOk_mono_m {d n k m1 m2 : ℕ} (hm : m1 ≤ m2)
    (hAB : n * (n - (d - 1)) ≤ d * (d - 1) * ((d - 1) * (d - 1)))
    (hok : w18BoundAOk d n k m2 = true) :
    w18BoundAOk d n k m1 = true := by
  unfold w18BoundAOk at hok ⊢
  dsimp only at hok ⊢
  rw [decide_eq_true_eq] at hok ⊢
  have hu_le : n - (k - 2 + m2) - d ≤ n - (k - 2 + m1) - d := by omega
  have h1 := abel_three_piece (w1 := d * (d - 1) * ((d - 1) * (d - 1)))
    (w2 := n * (n - (d - 1))) (w3 := 0)
    hAB (Nat.zero_le _) hu_le (by omega) (by omega :
      (n - (k - 2 + m2) - d) + (n + k - (n - (k - 2 + m2) - d)) + 0 =
      (n - (k - 2 + m1) - d) + (n + k - (n - (k - 2 + m1) - d)) + 0)
  simp only [mul_zero, add_zero] at h1
  omega

private lemma w18Reg3KOk_false {d n k m : ℕ}
    (hm1 : 1 ≤ m) (hm2 : 2 * m ≤ k - 1)
    (hAB : n * (n - (d - 1)) ≤ d * (d - 1) * ((d - 1) * (d - 1)))
    (hcapA : (n - (k - 2 + m) - d) * (d * (d - 1) * ((d - 1) * (d - 1))) +
        (n + k - (n - (k - 2 + m) - d)) * (n * (n - (d - 1))) ≤ n * (n - 1) * ((d - 1) * (d - 1)))
    (hcapB : ((n - (k - 2 + m)) - d) * (d * (d - 1)) +
        (5 * (m - 1) - (d - (n - (k - 2 + m)))) *
          (max (max 3 ((n + d - 2) / (d - 1))) (d - (k + 3 - 2 * m) / 2) *
            (max (max 3 ((n + d - 2) / (d - 1))) (d - (k + 3 - 2 * m) / 2) - 1)) +
        (n + k - d - ((n - (k - 2 + m)) - d) - (5 * (m - 1) - (d - (n - (k - 2 + m))))) *
          (max (max 3 ((n + d - 2) / (d - 1))) (d - (k + 1 - 2 * m)) *
            (max (max 3 ((n + d - 2) / (d - 1))) (d - (k + 1 - 2 * m)) - 1)) +
        d * (max 3 ((n + d - 2) / (d - 1)) * (max 3 ((n + d - 2) / (d - 1)) - 1)) ≤
        n * (n - 1))
    (hok : w18Reg3KOk d n k = true) : False := by
  unfold w18Reg3KOk at hok
  dsimp only at hok
  rw [Bool.or_eq_true] at hok
  rcases hok with hAhi | hall
  · have hAm := w18BoundAOk_mono_m (by omega : m ≤ (k - 1) / 2) hAB hAhi
    unfold w18BoundAOk at hAm; dsimp only at hAm
    have hlt := of_decide_eq_true hAm
    omega
  · have hm_ok := allRange_spec _ _ _ hall (m - 1) (by omega)
    rw [show 1 + (m - 1) = m by omega, Bool.or_eq_true] at hm_ok
    rcases hm_ok with hA | hB
    · unfold w18BoundAOk at hA; dsimp only at hA
      have hlt := of_decide_eq_true hA
      omega
    · unfold w18BoundBOk at hB; dsimp only at hB
      have hlt := of_decide_eq_true hB
      omega

private lemma w18Reg3Box_false {d_lo d_cnt d n k m : ℕ}
    (hbox : w18Reg3Box d_lo d_cnt = true)
    (hd_lo : d_lo ≤ d) (hd_hi : d < d_lo + d_cnt)
    (_hn36 : 36 ≤ n) (h2d : 2 * d + 1 ≤ n) (hsq : n ≤ (d - 1) * (d - 1)) (h11d : n ≤ 11 * d - 1)
    (hk16 : 16 ≤ k) (h11k : 11 * k ≤ 5 * n) (hm1 : 1 ≤ m) (hm2 : 2 * m ≤ k - 1)
    (hAB : n * (n - (d - 1)) ≤ d * (d - 1) * ((d - 1) * (d - 1)))
    (hcapA : (n - (k - 2 + m) - d) * (d * (d - 1) * ((d - 1) * (d - 1))) +
        (n + k - (n - (k - 2 + m) - d)) * (n * (n - (d - 1))) ≤ n * (n - 1) * ((d - 1) * (d - 1)))
    (hcapB : ((n - (k - 2 + m)) - d) * (d * (d - 1)) +
        (5 * (m - 1) - (d - (n - (k - 2 + m)))) *
          (max (max 3 ((n + d - 2) / (d - 1))) (d - (k + 3 - 2 * m) / 2) *
            (max (max 3 ((n + d - 2) / (d - 1))) (d - (k + 3 - 2 * m) / 2) - 1)) +
        (n + k - d - ((n - (k - 2 + m)) - d) - (5 * (m - 1) - (d - (n - (k - 2 + m))))) *
          (max (max 3 ((n + d - 2) / (d - 1))) (d - (k + 1 - 2 * m)) *
            (max (max 3 ((n + d - 2) / (d - 1))) (d - (k + 1 - 2 * m)) - 1)) +
        d * (max 3 ((n + d - 2) / (d - 1)) * (max 3 ((n + d - 2) / (d - 1)) - 1)) ≤
        n * (n - 1)) : False := by
  unfold w18Reg3Box at hbox
  have h1 := allRange_spec _ _ _ hbox (d - d_lo) (by omega)
  dsimp only at h1
  rw [show d_lo + (d - d_lo) = d by omega] at h1
  have hnlo_le : max 36 (2 * d + 1) ≤ n := by omega
  have hnhi_ge : n ≤ min ((d - 1) * (d - 1)) (11 * d - 1) := by omega
  rw [if_neg (by omega : ¬ min ((d - 1) * (d - 1)) (11 * d - 1) < max 36 (2 * d + 1))] at h1
  have h2 := allRange_spec _ _ _ h1 (n - max 36 (2 * d + 1)) (by omega)
  rw [show max 36 (2 * d + 1) + (n - max 36 (2 * d + 1)) = n by omega] at h2
  unfold w18Reg3NOk at h2
  dsimp only at h2
  rw [if_neg (by omega : ¬ (5 * n) / 11 < 16)] at h2
  have h3 := allRange_spec _ _ _ h2 (k - 16) (by omega)
  rw [show 16 + (k - 16) = k by omega] at h3
  exact w18Reg3KOk_false hm1 hm2 hAB hcapA hcapB h3

private lemma w18MidBox_false {d_lo d_cnt d n k m : ℕ}
    (hbox : w18MidBox d_lo d_cnt = true)
    (hd_lo : d_lo ≤ d) (hd_hi : d < d_lo + d_cnt)
    (h7d : 7 * d ≤ n) (h11d : n ≤ 11 * d - 1)
    (hk16 : 16 ≤ k) (h11k : 11 * k ≤ 5 * n) (hm1 : 1 ≤ m) (hm2 : 2 * m ≤ k - 1)
    (hAB : n * (n - (d - 1)) ≤ d * (d - 1) * ((d - 1) * (d - 1)))
    (hcapA : (n - (k - 2 + m) - d) * (d * (d - 1) * ((d - 1) * (d - 1))) +
        (n + k - (n - (k - 2 + m) - d)) * (n * (n - (d - 1))) ≤ n * (n - 1) * ((d - 1) * (d - 1)))
    (hcapB : ((n - (k - 2 + m)) - d) * (d * (d - 1)) +
        (5 * (m - 1) - (d - (n - (k - 2 + m)))) *
          (max (max 3 ((n + d - 2) / (d - 1))) (d - (k + 3 - 2 * m) / 2) *
            (max (max 3 ((n + d - 2) / (d - 1))) (d - (k + 3 - 2 * m) / 2) - 1)) +
        (n + k - d - ((n - (k - 2 + m)) - d) - (5 * (m - 1) - (d - (n - (k - 2 + m))))) *
          (max (max 3 ((n + d - 2) / (d - 1))) (d - (k + 1 - 2 * m)) *
            (max (max 3 ((n + d - 2) / (d - 1))) (d - (k + 1 - 2 * m)) - 1)) +
        d * (max 3 ((n + d - 2) / (d - 1)) * (max 3 ((n + d - 2) / (d - 1)) - 1)) ≤
        n * (n - 1)) : False := by
  unfold w18MidBox at hbox
  have h1 := allRange_spec _ _ _ hbox (d - d_lo) (by omega)
  dsimp only at h1
  rw [show d_lo + (d - d_lo) = d by omega] at h1
  have h2 := allRange_spec _ _ _ h1 (n - 7 * d) (by omega)
  rw [show 7 * d + (n - 7 * d) = n by omega] at h2
  unfold w18Reg3NOk at h2
  dsimp only at h2
  rw [if_neg (by omega : ¬ (5 * n) / 11 < 16)] at h2
  have h3 := allRange_spec _ _ _ h2 (k - 16) (by omega)
  rw [show 16 + (k - 16) = k by omega] at h3
  exact w18Reg3KOk_false hm1 hm2 hAB hcapA hcapB h3

private lemma w18_weaken_capB {d n k m : ℕ}
    (hcapB_smin : ((n - (k - 2 + m)) - d) * (d * (d - 1)) +
        (5 * (m - 1) - (d - (n - (k - 2 + m)))) *
          (max (max 3 ((n + d - 2) / (d - 1))) (d - (k + 3 - 2 * m) / 2) *
            (max (max 3 ((n + d - 2) / (d - 1))) (d - (k + 3 - 2 * m) / 2) - 1)) +
        (n + k - d - ((n - (k - 2 + m)) - d) - (5 * (m - 1) - (d - (n - (k - 2 + m))))) *
          (max (max 3 ((n + d - 2) / (d - 1))) (d - (k + 1 - 2 * m)) *
            (max (max 3 ((n + d - 2) / (d - 1))) (d - (k + 1 - 2 * m)) - 1)) +
        d * (max 3 ((n + d - 2) / (d - 1)) * (max 3 ((n + d - 2) / (d - 1)) - 1)) ≤
        n * (n - 1)) :
    ((n - (k - 2 + m)) - d) * (d * (d - 1)) +
        (5 * (m - 1) - (d - (n - (k - 2 + m)))) *
          (max 3 (d - (k + 3 - 2 * m) / 2) * (max 3 (d - (k + 3 - 2 * m) / 2) - 1)) +
        (n + k - d - ((n - (k - 2 + m)) - d) - (5 * (m - 1) - (d - (n - (k - 2 + m))))) *
          (max 3 (d - (k + 1 - 2 * m)) * (max 3 (d - (k + 1 - 2 * m)) - 1)) + 6 * d ≤
        n * (n - 1) := by
  let smin := max 3 ((n + d - 2) / (d - 1))
  have hs3 : 3 ≤ smin := le_max_left _ _
  have h1 : max 3 (d - (k + 3 - 2 * m) / 2) ≤ max smin (d - (k + 3 - 2 * m) / 2) :=
    max_le_max_right _ hs3
  have h2 : max 3 (d - (k + 1 - 2 * m)) ≤ max smin (d - (k + 1 - 2 * m)) :=
    max_le_max_right _ hs3
  have hm1 := Nat.mul_le_mul_left (5 * (m - 1) - (d - (n - (k - 2 + m))))
    (Nat.mul_le_mul h1 (Nat.sub_le_sub_right h1 1))
  have hm2 := Nat.mul_le_mul_left (n + k - d - ((n - (k - 2 + m)) - d) - (5 * (m - 1) - (d - (n - (k - 2 + m)))))
    (Nat.mul_le_mul h2 (Nat.sub_le_sub_right h2 1))
  have hm3 : 6 * d ≤ d * (smin * (smin - 1)) := by
    have h6 : 6 ≤ smin * (smin - 1) := Nat.mul_le_mul hs3 (by omega : 2 ≤ smin - 1)
    calc 6 * d = d * 6 := by ring
      _ ≤ d * (smin * (smin - 1)) := Nat.mul_le_mul_left d h6
  dsimp only [smin] at hm1 hm2 hm3
  omega

private lemma w18_region2_nat_false {d n k m : ℕ}
    (hd24 : 24 ≤ d) (h2d : 2 * d + 1 ≤ n) (h7d : n < 7 * d)
    (hk16 : 16 ≤ k) (h11k : 11 * k ≤ 5 * n) (hm1 : 1 ≤ m) (hm2 : 2 * m ≤ k - 1)
    (hcapB : ((n - (k - 2 + m)) - d) * (d * (d - 1)) +
        (5 * (m - 1) - (d - (n - (k - 2 + m)))) *
          (max 3 (d - (k + 3 - 2 * m) / 2) * (max 3 (d - (k + 3 - 2 * m) / 2) - 1)) +
        (n + k - d - ((n - (k - 2 + m)) - d) - (5 * (m - 1) - (d - (n - (k - 2 + m))))) *
          (max 3 (d - (k + 1 - 2 * m)) * (max 3 (d - (k + 1 - 2 * m)) - 1)) + 6 * d ≤
        n * (n - 1)) : False := by
  let U_sz := n - (k - 2 + m)
  let rs_sz := 5 * (m - 1)
  let sz_s := max 3 (d - (k + 3 - 2 * m) / 2)
  let sz_b := max 3 (d - (k + 1 - 2 * m))
  change (U_sz - d) * (d * (d - 1)) + (rs_sz - (d - U_sz)) * (sz_s * (sz_s - 1)) +
      (n + k - d - (U_sz - d) - (rs_sz - (d - U_sz))) * (sz_b * (sz_b - 1)) + 6 * d ≤ n * (n - 1) at hcapB
  by_cases huod : k - 2 + m + d ≤ n
  · have hRs : rs_sz - (d - U_sz) = 5 * (m - 1) := by dsimp only [U_sz, rs_sz]; omega
    have hRb : n + k - d - (U_sz - d) - (rs_sz - (d - U_sz)) = 2 * k + 3 - 4 * m := by
      dsimp only [U_sz, rs_sz]; omega
    have hszb3 : 6 ≤ sz_b * (sz_b - 1) := by
      have : 3 ≤ sz_b := by dsimp only [sz_b]; omega
      exact Nat.mul_le_mul this (by omega : 2 ≤ sz_b - 1)
    by_cases h22m : 22 * m + 22 * d ≤ 5 * n + 88
    · have hszs3 : 6 ≤ sz_s * (sz_s - 1) := by
        have : 3 ≤ sz_s := by dsimp only [sz_s]; omega
        exact Nat.mul_le_mul this (by omega : 2 ≤ sz_s - 1)
      have h1 := Nat.mul_le_mul_left (rs_sz - (d - U_sz)) hszs3
      have h2 := Nat.mul_le_mul_left (n + k - d - (U_sz - d) - (rs_sz - (d - U_sz))) hszb3
      have hcapB3 : (n - (k - 2 + m) - d) * (d * (d - 1)) + 6 * (k + (k - 2 + m) + d) ≤ n * (n - 1) := by
        have hU : U_sz - d = n - (k - 2 + m) - d := rfl
        rw [hRb, hRs, hU] at hcapB
        rw [hRs] at h1
        rw [hRb] at h2
        omega
      exact w18_boundB3_nat_false hd24 h2d (by omega) hk16 h11k h22m huod hcapB3
    · push Not at h22m
      have h2 := Nat.mul_le_mul_left (n + k - d - (U_sz - d) - (rs_sz - (d - U_sz))) hszb3
      have hcapBm : (n - (k - 2 + m) - d) * (d * (d - 1)) +
          5 * (m - 1) * (max 3 (d - (k + 3 - 2 * m) / 2) * (max 3 (d - (k + 3 - 2 * m) / 2) - 1)) +
          6 * (2 * k + 3 - 4 * m + d) ≤ n * (n - 1) := by
        have hU : U_sz - d = n - (k - 2 + m) - d := rfl
        rw [hRb, hRs, hU] at hcapB
        rw [hRb] at h2
        dsimp only [sz_s] at hcapB
        omega
      exact w18_boundBmain_nat_false hd24 h2d (by omega) hk16 h11k hm1 hm2 h22m huod hcapBm
  · push Not at huod
    have hmb_lt : k + 1 - 2 * m ≤ d - 3 := by omega
    have hszb_eq : sz_b = d - (k + 1 - 2 * m) := by dsimp only [sz_b]; omega
    have hsz_le : sz_b * (sz_b - 1) ≤ sz_s * (sz_s - 1) := by
      have : sz_b ≤ sz_s := by dsimp only [sz_b, sz_s]; omega
      exact Nat.mul_le_mul this (Nat.sub_le_sub_right this 1)
    have hU0 : U_sz - d = 0 := by dsimp only [U_sz]; omega
    have hRs_le : rs_sz - (d - U_sz) ≤ n + k - d := by dsimp only [U_sz, rs_sz]; omega
    have h1 := Nat.mul_le_mul_left (rs_sz - (d - U_sz)) hsz_le
    rw [hU0, zero_mul, zero_add, Nat.sub_zero] at hcapB
    have hsum_b : (rs_sz - (d - U_sz)) * (sz_b * (sz_b - 1)) +
        (n + k - d - (rs_sz - (d - U_sz))) * (sz_b * (sz_b - 1)) =
        (n + k - d) * (sz_b * (sz_b - 1)) := by
      rw [← Nat.add_mul, Nat.add_sub_of_le hRs_le]
    have hcapU0 : (n + k - d) * ((d - (k + 1 - 2 * m)) * (d - (k + 1 - 2 * m) - 1)) + 6 * d ≤
        n * (n - 1) := by
      rw [← hszb_eq]; omega
    exact w18_boundBU0_nat_false hd24 h2d hk16 h11k hm2 huod hcapU0

private lemma w18_dispatch_nat_false {d n k m : ℕ}
    (hd7 : 7 ≤ d) (hn36 : 36 ≤ n) (h2d : 2 * d + 1 ≤ n) (hreg1 : n ≤ (d - 1) * (d - 1))
    (hk16 : 16 ≤ k) (h11k : 11 * k ≤ 5 * n) (hm1 : 1 ≤ m) (hm2 : 2 * m ≤ k - 1)
    (hAB_A : n * (n - (d - 1)) ≤ d * (d - 1) * ((d - 1) * (d - 1)))
    (hcapA_gen : (n - (k - 2 + m) - d) * (d * (d - 1) * ((d - 1) * (d - 1))) +
        (n + k - (n - (k - 2 + m) - d)) * (n * (n - (d - 1))) ≤ n * (n - 1) * ((d - 1) * (d - 1)))
    (hcapB_gen : ((n - (k - 2 + m)) - d) * (d * (d - 1)) +
        (5 * (m - 1) - (d - (n - (k - 2 + m)))) *
          (max (max 3 ((n + d - 2) / (d - 1))) (d - (k + 3 - 2 * m) / 2) *
            (max (max 3 ((n + d - 2) / (d - 1))) (d - (k + 3 - 2 * m) / 2) - 1)) +
        (n + k - d - ((n - (k - 2 + m)) - d) - (5 * (m - 1) - (d - (n - (k - 2 + m))))) *
          (max (max 3 ((n + d - 2) / (d - 1))) (d - (k + 1 - 2 * m)) *
            (max (max 3 ((n + d - 2) / (d - 1))) (d - (k + 1 - 2 * m)) - 1)) +
        d * (max 3 ((n + d - 2) / (d - 1)) * (max 3 ((n + d - 2) / (d - 1)) - 1)) ≤
        n * (n - 1)) : False := by
  by_cases h11d : 11 * d ≤ n
  · have hd13 : 13 ≤ d := by
      by_contra hlt; push Not at hlt
      by_cases hd12 : d = 12
      · rw [hd12] at hreg1 h11d; omega
      · have h1 : (d - 1) * (d - 1) ≤ 10 * (d - 1) := Nat.mul_le_mul_right (d - 1) (by omega)
        omega
    have huod : (k - 2 + m) + d ≤ n := by omega
    have hcapA1 : (n - (k - 2 + m) - d) * (d * (d - 1) * ((d - 1) * (d - 1))) +
        (k + (k - 2 + m) + d) * (n * (n - (d - 1))) ≤ n * (n - 1) * ((d - 1) * (d - 1)) := by
      have h2 : n + k - (n - (k - 2 + m) - d) = k + (k - 2 + m) + d := by omega
      rw [h2] at hcapA_gen; exact hcapA_gen
    have hsqz : (n : ℤ) ≤ ((d : ℤ) - 1) * ((d : ℤ) - 1) := by
      have hd1 : 1 ≤ d := by omega
      zify [hd1] at hreg1; exact hreg1
    have hsqz2 : (n : ℤ) ≤ ((d : ℤ) - 1) ^ 2 := by rw [sq]; exact hsqz
    have h16 := w18_A16_pos (d := (d : ℤ)) (n := (n : ℤ)) (by omega) (by omega) hsqz2
    have h511 := w18_boundA_511_hi_pos (d := (d : ℤ)) (n := (n : ℤ)) (by omega) (by omega) hsqz
    exact w18_boundA_nat_false (by omega) hk16 h11k (by omega) huod hAB_A hcapA1 h16 h511
  · push Not at h11d
    by_cases hd24 : 24 ≤ d
    · by_cases h7d : 7 * d ≤ n
      · by_cases hd27 : 27 ≤ d
        · have huod : (k - 2 + m) + d ≤ n := by omega
          have hcapA1 : (n - (k - 2 + m) - d) * (d * (d - 1) * ((d - 1) * (d - 1))) +
              (k + (k - 2 + m) + d) * (n * (n - (d - 1))) ≤ n * (n - 1) * ((d - 1) * (d - 1)) := by
            have h2 : n + k - (n - (k - 2 + m) - d) = k + (k - 2 + m) + d := by omega
            rw [h2] at hcapA_gen; exact hcapA_gen
          have hsqz : (n : ℤ) ≤ ((d : ℤ) - 1) * ((d : ℤ) - 1) := by
            have hd1 : 1 ≤ d := by omega
            zify [hd1] at hreg1; exact hreg1
          have hsqz2 : (n : ℤ) ≤ ((d : ℤ) - 1) ^ 2 := by rw [sq]; exact hsqz
          have h16 := w18_A16_pos (d := (d : ℤ)) (n := (n : ℤ)) (by omega) (by omega) hsqz2
          have h511 := w18_boundA_511_mid_pos (d := (d : ℤ)) (n := (n : ℤ)) (by omega) (by omega) (by omega)
          exact w18_boundA_nat_false (by omega) hk16 h11k (by omega) huod hAB_A hcapA1 h16 h511
        · by_cases hd25 : d < 25
          · exact w18MidBox_false w18MidBoxA_true hd24 hd25 h7d (by omega) hk16 h11k hm1 hm2 hAB_A hcapA_gen hcapB_gen
          · exact w18MidBox_false w18MidBoxB_true (by omega) (by omega) h7d (by omega) hk16 h11k hm1 hm2 hAB_A hcapA_gen hcapB_gen
      · push Not at h7d
        exact w18_region2_nat_false hd24 h2d h7d hk16 h11k hm1 hm2 (w18_weaken_capB hcapB_gen)
    · push Not at hd24
      by_cases h16 : d < 16
      · exact w18Reg3Box_false w18Reg3BoxA_true hd7 h16 hn36 h2d hreg1 (by omega) hk16 h11k hm1 hm2 hAB_A hcapA_gen hcapB_gen
      · by_cases h18 : d < 18
        · exact w18Reg3Box_false w18Reg3BoxB_true (by omega) h18 hn36 h2d hreg1 (by omega) hk16 h11k hm1 hm2 hAB_A hcapA_gen hcapB_gen
        · by_cases h19 : d < 19
          · exact w18Reg3Box_false w18Reg3BoxC_true (by omega) h19 hn36 h2d hreg1 (by omega) hk16 h11k hm1 hm2 hAB_A hcapA_gen hcapB_gen
          · by_cases h20 : d < 20
            · exact w18Reg3Box_false w18Reg3BoxD_true (by omega) h20 hn36 h2d hreg1 (by omega) hk16 h11k hm1 hm2 hAB_A hcapA_gen hcapB_gen
            · by_cases h21 : d < 21
              · exact w18Reg3Box_false w18Reg3BoxE_true (by omega) h21 hn36 h2d hreg1 (by omega) hk16 h11k hm1 hm2 hAB_A hcapA_gen hcapB_gen
              · by_cases h22 : d < 22
                · exact w18Reg3Box_false w18Reg3BoxF_true (by omega) h22 hn36 h2d hreg1 (by omega) hk16 h11k hm1 hm2 hAB_A hcapA_gen hcapB_gen
                · by_cases h23 : d < 23
                  · exact w18Reg3Box_false w18Reg3BoxG_true (by omega) h23 hn36 h2d hreg1 (by omega) hk16 h11k hm1 hm2 hAB_A hcapA_gen hcapB_gen
                  · exact w18Reg3Box_false w18Reg3BoxH_true (by omega) (by omega) hn36 h2d hreg1 (by omega) hk16 h11k hm1 hm2 hAB_A hcapA_gen hcapB_gen

-- ============================================================================
-- Main Wave 18 Theorem: ALL 11 * #S0 ≤ 16 * n (|S0| ≤ 16n/11) closed unconditionally
-- ============================================================================

private lemma mul_sub_D1 {a d : ℕ} (ha : 1 ≤ a) (_hd : 1 ≤ d) :
    (a * (d - 1)) * (a * (d - 1) - (d - 1)) = a * (a - 1) * ((d - 1) * (d - 1)) := by
  have h1 : a * (d - 1) - (d - 1) = (a - 1) * (d - 1) := by
    have : (a - 1) * (d - 1) + (d - 1) = a * (d - 1) := by
      calc (a - 1) * (d - 1) + (d - 1) = (a - 1 + 1) * (d - 1) := by ring
        _ = a * (d - 1) := by rw [Nat.sub_add_cancel ha]
    omega
  rw [h1]; ring

private lemma crit_deg_and_reg1 {n k : ℕ} (hn15 : 15 ≤ n) (hk2 : 2 ≤ k)
    {L S0 : Finset (Finset (Fin n))}
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hS0L3 : S0 ⊆ L.filter fun a => 3 ≤ a.card)
    (hcardk : S0.card = n + k)
    (hS0dg : ∀ a ∈ S0, n ≤ ((S0.erase a).filter fun b => (a ∩ b).Nonempty).card) :
    ∃ p : Fin n,
      let d := (S0.filter (p ∈ ·)).card
      (∀ x : Fin n, (S0.filter (x ∈ ·)).card ≤ d) ∧
      2 * d + 1 ≤ n ∧
      n ≤ (d - 1) * (d - 1) ∧
      (∀ a ∈ S0, n ≤ a.card * (d - 1)) := by
  have hS0L : S0 ⊆ L := fun a ha => (Finset.mem_filter.mp (hS0L3 ha)).1
  have hlinS0 : ∀ a ∈ S0, ∀ b ∈ S0, a ≠ b → (a ∩ b).card ≤ 1 :=
    fun a ha b hb hne => hlin a (hS0L ha) b (hS0L hb) hne
  have hS0_3 : ∀ a ∈ S0, 3 ≤ a.card := fun a ha => (Finset.mem_filter.mp (hS0L3 ha)).2
  have hne_u : (Finset.univ : Finset (Fin n)).Nonempty := by
    rw [Finset.univ_nonempty_iff]; exact ⟨⟨0, by omega⟩⟩
  obtain ⟨p, _, hpmax⟩ := Finset.exists_max_image Finset.univ (fun x : Fin n => (S0.filter (x ∈ ·)).card) hne_u
  refine ⟨p, ?_, ?_, ?_, ?_⟩
  · exact fun x => hpmax x (Finset.mem_univ x)
  · have hsum := linear_space_pt_deg_sum hlinS0 hS0_3 p
    have h2 : 2 * (S0.filter (p ∈ ·)).card ≤ ∑ a ∈ S0.filter (p ∈ ·), (a.card - 1) := by
      calc 2 * (S0.filter (p ∈ ·)).card = (S0.filter (p ∈ ·)).card * 2 := by ring
        _ = ∑ _a ∈ S0.filter (p ∈ ·), 2 := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ ∑ a ∈ S0.filter (p ∈ ·), (a.card - 1) := Finset.sum_le_sum fun a ha => by
            have := hS0_3 a (Finset.mem_filter.mp ha).1; omega
    omega
  · by_contra hgt; push Not at hgt
    set d := (S0.filter (p ∈ ·)).card
    have hmul : ∀ a ∈ S0, n ≤ a.card * (d - 1) := fun a ha => by
      have hdg := hS0dg a ha
      rw [linear_space_block_deg_eq_pt_sum hlinS0 ha] at hdg
      have hle : ∑ x ∈ a, ((S0.filter (x ∈ ·)).card - 1) ≤ ∑ _x ∈ a, (d - 1) :=
        Finset.sum_le_sum fun x _ => Nat.sub_le_sub_right (hpmax x (Finset.mem_univ x)) 1
      rw [Finset.sum_const, smul_eq_mul] at hle
      omega
    have hge_d : ∀ a ∈ S0, d ≤ a.card := fun a ha => by
      have hm := hmul a ha
      by_contra hlt; push Not at hlt
      have : a.card * (d - 1) ≤ (d - 1) * (d - 1) := Nat.mul_le_mul_right (d - 1) (by omega)
      omega
    have hpair := linear_space_pair_sum hlinS0
    have hlb : (n + k) * n ≤ ∑ a ∈ S0, a.card * (a.card - 1) := by
      calc (n + k) * n = S0.card * n := by rw [hcardk]
        _ = ∑ _a ∈ S0, n := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ ∑ a ∈ S0, a.card * (a.card - 1) := Finset.sum_le_sum fun a ha => by
            have hm := hmul a ha; have hd' := hge_d a ha
            exact le_trans hm (Nat.mul_le_mul_left a.card (by omega))
    have hlt : n * (n - 1) < (n + k) * n := by
      calc n * (n - 1) < n * (n + k) := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
        _ = (n + k) * n := by ring
    omega
  · intro a ha
    have hdg := hS0dg a ha
    rw [linear_space_block_deg_eq_pt_sum hlinS0 ha] at hdg
    have hle : ∑ x ∈ a, ((S0.filter (x ∈ ·)).card - 1) ≤ ∑ _x ∈ a, ((S0.filter (p ∈ ·)).card - 1) :=
      Finset.sum_le_sum fun x _ => Nat.sub_le_sub_right (hpmax x (Finset.mem_univ x)) 1
    rw [Finset.sum_const, smul_eq_mul] at hle
    omega

private lemma w18_three_piece_counts {n k d U_sz rs_sz u_in u_out r_in r_out b_in b_out : ℕ}
    (hU : u_in + u_out = U_sz) (hRs : r_in + r_out = rs_sz) (hRb : b_in + b_out = n + k - U_sz - rs_sz)
    (hin : u_in + r_in + b_in = d) (hURs : U_sz + rs_sz ≤ n + k) :
    U_sz - d ≤ u_out ∧
    (U_sz - d) + (rs_sz - (d - U_sz)) ≤ u_out + r_out ∧
    (U_sz - d) + (rs_sz - (d - U_sz)) +
      (n + k - d - (U_sz - d) - (rs_sz - (d - U_sz))) = u_out + r_out + b_out := by
  omega

private lemma w18_capA_bound {n k d m : ℕ} {S0 U : Finset (Finset (Fin n))} {p : Fin n}
    (hcardk : S0.card = n + k) (hd7 : 7 ≤ d) (hUS0 : U ⊆ S0)
    (hUout_ge : n - (k - 2 + m) - d ≤ (U.filter (p ∉ ·)).card)
    (hS0_3 : ∀ a ∈ S0, 3 ≤ a.card)
    (hmul : ∀ a ∈ S0, n ≤ a.card * (d - 1))
    (hpair_all : ∑ a ∈ S0, a.card * (a.card - 1) ≤ n * (n - 1))
    (hUout_ge_d : ∀ u ∈ U.filter (p ∉ ·), d ≤ u.card)
    (hAB_A : n * (n - (d - 1)) ≤ d * (d - 1) * ((d - 1) * (d - 1))) :
    (n - (k - 2 + m) - d) * (d * (d - 1) * ((d - 1) * (d - 1))) +
      (n + k - (n - (k - 2 + m) - d)) * (n * (n - (d - 1))) ≤
      n * (n - 1) * ((d - 1) * (d - 1)) := by
  let U_sz := n - (k - 2 + m)
  let U_out := U.filter (p ∉ ·)
  let D1 := (d - 1) * (d - 1)
  have hsub : U_out ⊆ S0 := (Finset.filter_subset _ _).trans hUS0
  have hS0_split : ∑ a ∈ S0, a.card * (a.card - 1) * D1 =
      (∑ a ∈ U_out, a.card * (a.card - 1) * D1) + (∑ a ∈ S0 \ U_out, a.card * (a.card - 1) * D1) := by
    rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hsub]
  have hsum_all : ∑ a ∈ S0, a.card * (a.card - 1) * D1 ≤ n * (n - 1) * D1 := by
    rw [← Finset.sum_mul]; exact Nat.mul_le_mul_right D1 hpair_all
  have hsum_Uout : U_out.card * (d * (d - 1) * D1) ≤ ∑ a ∈ U_out, a.card * (a.card - 1) * D1 := by
    calc _ = ∑ _a ∈ U_out, d * (d - 1) * D1 := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum fun a ha => by
          have hd' := hUout_ge_d a ha
          exact Nat.mul_le_mul_right D1 (Nat.mul_le_mul hd' (Nat.sub_le_sub_right hd' 1))
  have hS_other_card : (S0 \ U_out).card = n + k - U_out.card := by
    have h1 := Finset.card_sdiff_add_card_eq_card hsub; omega
  have hsum_other : (S0 \ U_out).card * (n * (n - (d - 1))) ≤ ∑ a ∈ S0 \ U_out, a.card * (a.card - 1) * D1 := by
    calc _ = ∑ _a ∈ S0 \ U_out, n * (n - (d - 1)) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum fun a ha => by
          have haS0 : a ∈ S0 := (Finset.mem_sdiff.mp ha).1
          have hm := hmul a haS0
          have ha1 : 1 ≤ a.card := by have := hS0_3 a haS0; omega
          have h1 : n * (n - (d - 1)) ≤ (a.card * (d - 1)) * (a.card * (d - 1) - (d - 1)) :=
            Nat.mul_le_mul hm (Nat.sub_le_sub_right hm (d - 1))
          rwa [mul_sub_D1 ha1 (by omega)] at h1
  have hUout_ge' : U_sz - d ≤ U_out.card := hUout_ge
  have hUout_le : U_out.card ≤ n + k := by have := Finset.card_le_card hsub; omega
  have hmono := abel_three_piece (w1 := d * (d - 1) * D1) (w2 := n * (n - (d - 1))) (w3 := 0)
    hAB_A (Nat.zero_le _) hUout_ge' (by omega)
    (by omega : (U_sz - d) + (n + k - (U_sz - d)) + 0 = U_out.card + (S0 \ U_out).card + 0)
  simp only [mul_zero, add_zero] at hmono
  calc _ ≤ U_out.card * (d * (d - 1) * D1) + (S0 \ U_out).card * (n * (n - (d - 1))) := hmono
    _ ≤ (∑ a ∈ U_out, a.card * (a.card - 1) * D1) + (∑ a ∈ S0 \ U_out, a.card * (a.card - 1) * D1) :=
      Nat.add_le_add hsum_Uout hsum_other
    _ = ∑ a ∈ S0, a.card * (a.card - 1) * D1 := hS0_split.symm
    _ ≤ n * (n - 1) * D1 := hsum_all

private lemma w18_pair_and_dispatch_false {n k d m : ℕ} {S0 U Rs : Finset (Finset (Fin n))}
    {p : Fin n}
    (hd_def : d = (S0.filter (p ∈ ·)).card)
    (hcardk : S0.card = n + k)
    (hk16 : 16 ≤ k) (h11k : 11 * k ≤ 5 * n) (hn36 : 36 ≤ n) (hd7 : 7 ≤ d)
    (h2d : 2 * d + 1 ≤ n) (hreg1 : n ≤ (d - 1) * (d - 1))
    (hm1 : 1 ≤ m) (hm2 : 2 * m ≤ k - 1)
    (hS0_3 : ∀ a ∈ S0, 3 ≤ a.card)
    (hmul : ∀ a ∈ S0, n ≤ a.card * (d - 1))
    (hS0_min : ∀ a ∈ S0, max 3 ((n + d - 2) / (d - 1)) ≤ a.card)
    (hpair_all : ∑ a ∈ S0, a.card * (a.card - 1) ≤ n * (n - 1))
    (hUS0 : U ⊆ S0) (hRsS0 : Rs ⊆ S0) (hdisj_URs : Disjoint U Rs)
    (hUcard : U.card = n - (k - 2 + m)) (hRscard : Rs.card = 5 * (m - 1))
    (hUout_ge_d : ∀ u ∈ U.filter (p ∉ ·), d ≤ u.card)
    (hRsout_ge : ∀ r ∈ Rs.filter (p ∉ ·), max (max 3 ((n + d - 2) / (d - 1))) (d - (k + 3 - 2 * m) / 2) ≤ r.card)
    (hRbout_ge : ∀ r ∈ (S0 \ (U ∪ Rs)).filter (p ∉ ·), max (max 3 ((n + d - 2) / (d - 1))) (d - (k + 1 - 2 * m)) ≤ r.card) :
    False := by
  let U_sz := n - (k - 2 + m)
  let rs_sz := 5 * (m - 1)
  let Rb := S0 \ (U ∪ Rs)
  have hURs_sub : U ∪ Rs ⊆ S0 := Finset.union_subset hUS0 hRsS0
  have hURs_card : (U ∪ Rs).card = U_sz + rs_sz := by
    rw [Finset.card_union_of_disjoint hdisj_URs, hUcard, hRscard]
  have hRb_card : Rb.card = n + k - U_sz - rs_sz := by
    have h1 := Finset.card_sdiff_add_card_eq_card hURs_sub
    dsimp only [Rb] at *; omega
  let U_in := U.filter (p ∈ ·)
  let U_out := U.filter (p ∉ ·)
  let Rs_in := Rs.filter (p ∈ ·)
  let Rs_out := Rs.filter (p ∉ ·)
  let Rb_in := Rb.filter (p ∈ ·)
  let Rb_out := Rb.filter (p ∉ ·)
  have hU_part : U_in.card + U_out.card = U_sz := by
    have hd1 : Disjoint U_in U_out := by
      rw [Finset.disjoint_left]; intro a h1 h2; exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
    have hu1 : U_in ∪ U_out = U := by ext a; simp only [U_in, U_out, Finset.mem_union, Finset.mem_filter]; tauto
    rw [← Finset.card_union_of_disjoint hd1, hu1, hUcard]
  have hRs_part : Rs_in.card + Rs_out.card = rs_sz := by
    have hd1 : Disjoint Rs_in Rs_out := by
      rw [Finset.disjoint_left]; intro a h1 h2; exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
    have hu1 : Rs_in ∪ Rs_out = Rs := by ext a; simp only [Rs_in, Rs_out, Finset.mem_union, Finset.mem_filter]; tauto
    rw [← Finset.card_union_of_disjoint hd1, hu1, hRscard]
  have hRb_part : Rb_in.card + Rb_out.card = n + k - U_sz - rs_sz := by
    have hd1 : Disjoint Rb_in Rb_out := by
      rw [Finset.disjoint_left]; intro a h1 h2; exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
    have hu1 : Rb_in ∪ Rb_out = Rb := by ext a; simp only [Rb_in, Rb_out, Finset.mem_union, Finset.mem_filter]; tauto
    rw [← Finset.card_union_of_disjoint hd1, hu1, hRb_card]
  have hin_sum : U_in.card + Rs_in.card + Rb_in.card = d := by
    have hd1 : Disjoint U_in Rs_in := Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) hdisj_URs
    have hd2 : Disjoint (U_in ∪ Rs_in) Rb_in := by
      rw [Finset.disjoint_left]; intro a h1 h2
      have hrb := (Finset.mem_sdiff.mp (Finset.mem_filter.mp h2).1).2
      rcases Finset.mem_union.mp h1 with h1 | h1
      · exact hrb (Finset.mem_union_left _ (Finset.mem_filter.mp h1).1)
      · exact hrb (Finset.mem_union_right _ (Finset.mem_filter.mp h1).1)
    have hun : (U_in ∪ Rs_in) ∪ Rb_in = S0.filter (p ∈ ·) := by
      ext a; simp only [U_in, Rs_in, Rb_in, Rb, Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff]
      constructor
      · rintro ((⟨hu, hp⟩ | ⟨hr, hp⟩) | ⟨⟨ha, _⟩, hp⟩)
        · exact ⟨hUS0 hu, hp⟩
        · exact ⟨hRsS0 hr, hp⟩
        · exact ⟨ha, hp⟩
      · rintro ⟨ha, hp⟩
        by_cases hu : a ∈ U
        · exact Or.inl (Or.inl ⟨hu, hp⟩)
        · by_cases hr : a ∈ Rs
          · exact Or.inl (Or.inr ⟨hr, hp⟩)
          · exact Or.inr ⟨⟨ha, fun h => h.elim hu hr⟩, hp⟩
    rw [← Finset.card_union_of_disjoint hd1, ← Finset.card_union_of_disjoint hd2, hun, ← hd_def]
  let smin := max 3 ((n + d - 2) / (d - 1))
  let sz_s := max smin (d - (k + 3 - 2 * m) / 2)
  let sz_b := max smin (d - (k + 1 - 2 * m))
  let D1 := (d - 1) * (d - 1)
  have hsmin_le_d : smin ≤ d := by
    dsimp only [smin]
    have hdiv : (n + d - 2) / (d - 1) ≤ d := by
      rw [Nat.div_le_iff_le_mul_add_pred (by omega : 0 < d - 1), Nat.mul_comm]
      have h1 : (d - 1) * (d - 1) ≤ d * (d - 1) := Nat.mul_le_mul_right (d - 1) (by omega)
      omega
    omega
  have hAB_A : n * (n - (d - 1)) ≤ d * (d - 1) * D1 := by
    have h1 : n - (d - 1) ≤ d * (d - 1) := by
      have : (d - 1) * (d - 1) ≤ d * (d - 1) := Nat.mul_le_mul_right (d - 1) (by omega)
      omega
    calc n * (n - (d - 1)) ≤ D1 * (d * (d - 1)) := Nat.mul_le_mul hreg1 h1
      _ = d * (d - 1) * D1 := by ring
  have hcapA_gen := w18_capA_bound hcardk hd7 hUS0 (by omega : n - (k - 2 + m) - d ≤ U_out.card)
    hS0_3 hmul hpair_all hUout_ge_d hAB_A
  have hS0_part : ∑ a ∈ S0, a.card * (a.card - 1) =
      (∑ a ∈ U_out, a.card * (a.card - 1)) +
      (∑ a ∈ Rs_out, a.card * (a.card - 1)) +
      (∑ a ∈ Rb_out, a.card * (a.card - 1)) +
      (∑ a ∈ S0.filter (p ∈ ·), a.card * (a.card - 1)) := by
    have hd1 : Disjoint U_out Rs_out :=
      Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) hdisj_URs
    have hd2 : Disjoint (U_out ∪ Rs_out) Rb_out := by
      rw [Finset.disjoint_left]; intro a h1 h2
      have hrb := (Finset.mem_sdiff.mp (Finset.mem_filter.mp h2).1).2
      rcases Finset.mem_union.mp h1 with h1 | h1
      · exact hrb (Finset.mem_union_left _ (Finset.mem_filter.mp h1).1)
      · exact hrb (Finset.mem_union_right _ (Finset.mem_filter.mp h1).1)
    have hd3 : Disjoint ((U_out ∪ Rs_out) ∪ Rb_out) (S0.filter (p ∈ ·)) := by
      rw [Finset.disjoint_left]; intro a h1 h2
      have hp := (Finset.mem_filter.mp h2).2
      rcases Finset.mem_union.mp h1 with h1 | h1
      · rcases Finset.mem_union.mp h1 with h1 | h1
        · exact (Finset.mem_filter.mp h1).2 hp
        · exact (Finset.mem_filter.mp h1).2 hp
      · exact (Finset.mem_filter.mp h1).2 hp
    have hun : ((U_out ∪ Rs_out) ∪ Rb_out) ∪ S0.filter (p ∈ ·) = S0 := by
      ext a; simp only [U_out, Rs_out, Rb_out, Rb, Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff]
      constructor
      · rintro (((⟨hu, _⟩ | ⟨hr, _⟩) | ⟨⟨ha, _⟩, _⟩) | ⟨ha, _⟩)
        · exact hUS0 hu
        · exact hRsS0 hr
        · exact ha
        · exact ha
      · intro ha
        by_cases hp : p ∈ a
        · exact Or.inr ⟨ha, hp⟩
        · by_cases hu : a ∈ U
          · exact Or.inl (Or.inl (Or.inl ⟨hu, hp⟩))
          · by_cases hr : a ∈ Rs
            · exact Or.inl (Or.inl (Or.inr ⟨hr, hp⟩))
            · exact Or.inl (Or.inr ⟨⟨ha, fun h => h.elim hu hr⟩, hp⟩)
    conv_lhs => rw [← hun]
    rw [Finset.sum_union hd3, Finset.sum_union hd2, Finset.sum_union hd1]
  have hsum_Uout : U_out.card * (d * (d - 1)) ≤ ∑ a ∈ U_out, a.card * (a.card - 1) := by
    calc _ = ∑ _a ∈ U_out, d * (d - 1) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum fun a ha => by
          have hd' := hUout_ge_d a ha; exact Nat.mul_le_mul hd' (Nat.sub_le_sub_right hd' 1)
  have hsum_Rsout : Rs_out.card * (sz_s * (sz_s - 1)) ≤ ∑ a ∈ Rs_out, a.card * (a.card - 1) := by
    calc _ = ∑ _a ∈ Rs_out, sz_s * (sz_s - 1) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum fun a ha => by
          have hs' := hRsout_ge a ha; exact Nat.mul_le_mul hs' (Nat.sub_le_sub_right hs' 1)
  have hsum_Rbout : Rb_out.card * (sz_b * (sz_b - 1)) ≤ ∑ a ∈ Rb_out, a.card * (a.card - 1) := by
    calc _ = ∑ _a ∈ Rb_out, sz_b * (sz_b - 1) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum fun a ha => by
          have hb' := hRbout_ge a ha; exact Nat.mul_le_mul hb' (Nat.sub_le_sub_right hb' 1)
  have hsum_Pin : d * (smin * (smin - 1)) ≤ ∑ a ∈ S0.filter (p ∈ ·), a.card * (a.card - 1) := by
    calc d * (smin * (smin - 1)) = (S0.filter (p ∈ ·)).card * (smin * (smin - 1)) := by rw [← hd_def]
      _ = ∑ _a ∈ S0.filter (p ∈ ·), smin * (smin - 1) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum fun a ha => by
          have hm := hS0_min a (Finset.mem_filter.mp ha).1
          exact Nat.mul_le_mul hm (Nat.sub_le_sub_right hm 1)
  have hsz_ord1 : sz_s * (sz_s - 1) ≤ d * (d - 1) := by
    have : sz_s ≤ d := by dsimp only [sz_s]; omega
    exact Nat.mul_le_mul this (Nat.sub_le_sub_right this 1)
  have hsz_ord2 : sz_b * (sz_b - 1) ≤ sz_s * (sz_s - 1) := by
    have : sz_b ≤ sz_s := by dsimp only [sz_b, sz_s]; omega
    exact Nat.mul_le_mul this (Nat.sub_le_sub_right this 1)
  have hURs_le_nk : U_sz + rs_sz ≤ n + k := by dsimp only [U_sz, rs_sz]; omega
  have hcounts := w18_three_piece_counts hU_part hRs_part hRb_part hin_sum hURs_le_nk
  have hmono := abel_three_piece hsz_ord1 hsz_ord2 hcounts.1 hcounts.2.1 hcounts.2.2
  have hcapB_gen : (U_sz - d) * (d * (d - 1)) +
      (rs_sz - (d - U_sz)) * (sz_s * (sz_s - 1)) +
      (n + k - d - (U_sz - d) - (rs_sz - (d - U_sz))) * (sz_b * (sz_b - 1)) +
      d * (smin * (smin - 1)) ≤ n * (n - 1) := by
    calc _ ≤ U_out.card * (d * (d - 1)) + Rs_out.card * (sz_s * (sz_s - 1)) +
              Rb_out.card * (sz_b * (sz_b - 1)) + d * (smin * (smin - 1)) := Nat.add_le_add_right hmono _
      _ ≤ (∑ a ∈ U_out, a.card * (a.card - 1)) + (∑ a ∈ Rs_out, a.card * (a.card - 1)) +
          (∑ a ∈ Rb_out, a.card * (a.card - 1)) + (∑ a ∈ S0.filter (p ∈ ·), a.card * (a.card - 1)) :=
        Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hsum_Uout hsum_Rsout) hsum_Rbout) hsum_Pin
      _ = ∑ a ∈ S0, a.card * (a.card - 1) := hS0_part.symm
      _ ≤ n * (n - 1) := hpair_all
  exact w18_dispatch_nat_false hd7 hn36 h2d hreg1 hk16 h11k hm1 hm2 hAB_A hcapA_gen hcapB_gen

theorem not_S0_le_sixteen_elevenths {n : ℕ} {L S0 : Finset (Finset (Fin n))}
    (hn15 : 15 ≤ n)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hS0L3 : S0 ⊆ L.filter fun a => 3 ≤ a.card)
    (hS0ge : n + 16 ≤ S0.card)
    (hS0le : 11 * S0.card ≤ 16 * n)
    (hS0dg : ∀ a ∈ S0, n ≤ ((S0.erase a).filter fun b => (a ∩ b).Nonempty).card)
    (hcrit : ∀ a ∈ S0, ∃ c : Finset (Fin n) → Fin n,
      ∀ x ∈ S0.erase a, ∀ y ∈ S0.erase a, x ≠ y → (x ∩ y).Nonempty → c x ≠ c y)
    (hbad : ¬ ∃ c : Finset (Fin n) → Fin n,
      ∀ x ∈ S0, ∀ y ∈ S0, x ≠ y → (x ∩ y).Nonempty → c x ≠ c y) :
    False := by
  have hS0L : S0 ⊆ L := fun a ha => (Finset.mem_filter.mp (hS0L3 ha)).1
  have hlinS0 : ∀ a ∈ S0, ∀ b ∈ S0, a ≠ b → (a ∩ b).card ≤ 1 := fun a ha b hb =>
    hlin a (hS0L ha) b (hS0L hb)
  have hS0_3 : ∀ a ∈ S0, 3 ≤ a.card := fun a ha => (Finset.mem_filter.mp (hS0L3 ha)).2
  set k := S0.card - n with hk_def
  have hcardk : S0.card = n + k := by omega
  have hk16 : 16 ≤ k := by omega
  have h11k : 11 * k ≤ 5 * n := by omega
  have hn36 : 36 ≤ n := by omega
  obtain ⟨p, _hmax, h2d, hreg1, hmul⟩ := crit_deg_and_reg1 hn15 (by omega : 2 ≤ k) hlin hS0L3 hcardk hS0dg
  set d := (S0.filter (p ∈ ·)).card with hd_def
  have hd7 : 7 ≤ d := by
    by_contra hlt; push Not at hlt
    have h1 : d - 1 ≤ 5 := by omega
    have h2 : (d - 1) * (d - 1) ≤ 5 * 5 := Nat.mul_le_mul h1 h1
    omega
  have hS0_min : ∀ a ∈ S0, max 3 ((n + d - 2) / (d - 1)) ≤ a.card := fun a ha => by
    have h3 := hS0_3 a ha
    have hm := hmul a ha
    have hdiv : (n + d - 2) / (d - 1) ≤ a.card := by
      rw [Nat.div_le_iff_le_mul_add_pred (by omega : 0 < d - 1), Nat.mul_comm]
      omega
    omega
  obtain ⟨m, U_sg, R_sm, hm1, hm2, hUsg_S0, hRsm_S0, hdisj_UR, hUsg_ge, hRsm_ge, hUsg_univ, hRsm_miss, hall_miss⟩ :=
    comps_three_piece_of_crit_card (by omega) (by omega) (by omega) hcardk hcrit hbad
  obtain ⟨U, hUsub, hUcard⟩ := Finset.exists_subset_card_eq (by omega : n - (k - 2 + m) ≤ U_sg.card)
  obtain ⟨Rs, hRssub, hRscard⟩ := Finset.exists_subset_card_eq (by omega : 5 * (m - 1) ≤ R_sm.card)
  have hUS0 : U ⊆ S0 := hUsub.trans hUsg_S0
  have hRsS0 : Rs ⊆ S0 := hRssub.trans hRsm_S0
  have hdisj_URs : Disjoint U Rs := Disjoint.mono hUsub hRssub hdisj_UR
  have hUout_ge_d : ∀ u ∈ U.filter (p ∉ ·), d ≤ u.card := fun u hu => by
    obtain ⟨huU, hpnu⟩ := Finset.mem_filter.mp hu
    have h1 := linear_space_nonmem_deg_le hlinS0 (Finset.filter_subset _ _) (hUS0 huU) hpnu
      (fun a ha => (Finset.mem_filter.mp ha).2)
      (fun a ha => hUsg_univ u (hUsub huU) a (Finset.mem_filter.mp ha).1
        (fun he => hpnu (he ▸ (Finset.mem_filter.mp ha).2)))
    rw [← hd_def] at h1; exact h1
  have hmiss_card : ∀ (r : Finset (Fin n)) (hrS0 : r ∈ S0) (hpnr : p ∉ r) (M_lim : ℕ),
      ((S0.erase r).filter fun a => ¬ (r ∩ a).Nonempty).card ≤ M_lim →
      max (max 3 ((n + d - 2) / (d - 1))) (d - M_lim) ≤ r.card := fun r hrS0 hpnr M_lim hmiss_r => by
    have hmin := hS0_min r hrS0
    let M := (S0.filter (p ∈ ·)).filter fun a => (r ∩ a).Nonempty
    let N := (S0.filter (p ∈ ·)).filter fun a => ¬ (r ∩ a).Nonempty
    have hMN : M.card + N.card = d := by
      have hdisj : Disjoint M N := by
        rw [Finset.disjoint_left]; intro a h1 h2
        exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
      have hun : M ∪ N = S0.filter (p ∈ ·) := by
        ext a; simp only [M, N, Finset.mem_union, Finset.mem_filter]; tauto
      rw [← Finset.card_union_of_disjoint hdisj, hun, ← hd_def]
    have hN_sub : N ⊆ (S0.erase r).filter fun a => ¬ (r ∩ a).Nonempty := by
      intro a ha
      rw [Finset.mem_filter] at ha ⊢
      have har : a ≠ r := fun he => hpnr (he ▸ (Finset.mem_filter.mp ha.1).2)
      exact ⟨Finset.mem_erase.mpr ⟨har, (Finset.mem_filter.mp ha.1).1⟩, ha.2⟩
    have hNle : N.card ≤ M_lim := le_trans (Finset.card_le_card hN_sub) hmiss_r
    have hMle : M.card ≤ r.card := linear_space_nonmem_deg_le hlinS0
      (fun a ha => (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).1)
      hrS0 hpnr
      (fun a ha => (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).2)
      (fun a ha => (Finset.mem_filter.mp ha).2)
    omega
  have hRsout_ge : ∀ r ∈ Rs.filter (p ∉ ·), max (max 3 ((n + d - 2) / (d - 1))) (d - (k + 3 - 2 * m) / 2) ≤ r.card := fun r hr => by
    obtain ⟨hrRs, hpnr⟩ := Finset.mem_filter.mp hr
    exact hmiss_card r (hRsS0 hrRs) hpnr _ (hRsm_miss r (hRssub hrRs))
  have hRbout_ge : ∀ r ∈ (S0 \ (U ∪ Rs)).filter (p ∉ ·), max (max 3 ((n + d - 2) / (d - 1))) (d - (k + 1 - 2 * m)) ≤ r.card := fun r hr => by
    obtain ⟨hrRb, hpnr⟩ := Finset.mem_filter.mp hr
    have hrS0 : r ∈ S0 := (Finset.mem_sdiff.mp hrRb).1
    exact hmiss_card r hrS0 hpnr _ (hall_miss r hrS0)
  exact w18_pair_and_dispatch_false hd_def hcardk hk16 h11k hn36 hd7 h2d hreg1 hm1 (by omega)
    hS0_3 hmul hS0_min (linear_space_pair_sum hlinS0) hUS0 hRsS0 hdisj_URs hUcard hRscard hUout_ge_d hRsout_ge hRbout_ge

end LinearSpaceS0

end E19GallaiS0Wave18

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n L hn15 hlin
  rintro ⟨S0, hS0L3, hS0_ge16, h1116, hS0_deg, hcrit, hbad⟩
  dsimp only at hS0_ge16 h1116 hS0_deg hcrit hbad
  exfalso
  exact E19GallaiS0Wave18.not_S0_le_sixteen_elevenths hn15 hlin hS0L3 hS0_ge16 h1116 (by convert hS0_deg) hcrit hbad
