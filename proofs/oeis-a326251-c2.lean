import OMAStatements.S_oeis_a326251_c2
import Mathlib

/-!
The vertices are added from the largest to the smallest. When the vertex `v` is added, an end point `b > v` is blocked if an
arc to `b` would conflict with an arc that is already there, and it stays blocked for all smaller vertices. If `p` end points
are free, then each choice of a nonempty set of them leaves `i` free, with `2 ^ (p - i)` choices for each `i` from `1` to `p`,
and the end point `v` is free for the next vertex. For crossings the free end points that stay are those from the largest
chosen one on, for nestings those up to the smallest chosen one. So both counts obey the recursion `W`.
-/

open Finset

namespace OMA.S_oeis_a326251_c2

/-! ### Choosing a set and keeping the elements on one side of it -/

/-- `h p F` is the sum of `F` over the choices of a subset of `p` elements in a row, where `F` gets the number of elements
that are kept. -/
private def h : ℕ → (ℕ → ℕ) → ℕ
  | 0, F => F 0
  | p + 1, F => h p (fun i => F (i + 1)) + 2 ^ p * F 1

private lemma sum_above (A : Finset ℕ) : ∀ F : ℕ → ℕ,
    ∑ S ∈ A.powerset, F (A.filter fun b => ∀ s ∈ S, s ≤ b).card = h A.card F := by
  induction A using Finset.induction_on_max with
  | empty => intro F; simp [h]
  | insert m A hm ih =>
    intro F
    have hmA : m ∉ A := fun hh => (hm m hh).ne rfl
    rw [sum_powerset_insert hmA, card_insert_of_notMem hmA, h, ← ih]
    congr 1
    · refine sum_congr rfl fun S hS => ?_
      have hS := mem_powerset.mp hS
      rw [filter_insert, if_pos (fun s hs => (hm s (hS hs)).le), card_insert_of_notMem]
      exact fun hh => hmA (mem_filter.mp hh).1
    · rw [← card_powerset, ← smul_eq_mul, ← sum_const]
      refine sum_congr rfl fun S hS => ?_
      congr 1
      rw [card_eq_one]
      refine ⟨m, ?_⟩
      ext b
      simp only [mem_filter, mem_insert, mem_singleton]
      constructor
      · rintro ⟨h1 | h1, h2⟩
        · exact h1
        · exact absurd (h2 m (Or.inl rfl)) (not_le.mpr (hm b h1))
      · rintro rfl
        refine ⟨Or.inl rfl, ?_⟩
        rintro s (rfl | hs)
        · exact le_rfl
        · exact (hm s (mem_powerset.mp hS hs)).le

private lemma sum_below (A : Finset ℕ) : ∀ F : ℕ → ℕ,
    ∑ S ∈ A.powerset, F (A.filter fun b => ∀ s ∈ S, b ≤ s).card = h A.card F := by
  induction A using Finset.induction_on_min with
  | empty => intro F; simp [h]
  | insert m A hm ih =>
    intro F
    have hmA : m ∉ A := fun hh => (hm m hh).ne rfl
    rw [sum_powerset_insert hmA, card_insert_of_notMem hmA, h, ← ih]
    congr 1
    · refine sum_congr rfl fun S hS => ?_
      have hS := mem_powerset.mp hS
      rw [filter_insert, if_pos (fun s hs => (hm s (hS hs)).le), card_insert_of_notMem]
      exact fun hh => hmA (mem_filter.mp hh).1
    · rw [← card_powerset, ← smul_eq_mul, ← sum_const]
      refine sum_congr rfl fun S hS => ?_
      congr 1
      rw [card_eq_one]
      refine ⟨m, ?_⟩
      ext b
      simp only [mem_filter, mem_insert, mem_singleton]
      constructor
      · rintro ⟨h1 | h1, h2⟩
        · exact h1
        · exact absurd (h2 m (Or.inl rfl)) (not_le.mpr (hm b h1))
      · rintro rfl
        refine ⟨Or.inl rfl, ?_⟩
        rintro s (rfl | hs)
        · exact le_rfl
        · exact (hm s (mem_powerset.mp hS hs)).le

/-- The number of ways to add the arcs that start at the vertices `v - 1, ..., 0` when `p` larger end points are free. -/
private def W : ℕ → ℕ → ℕ
  | 0, _ => 1
  | v + 1, p => 2 ^ (v + 1) * h p (fun i => W v (i + 1))

/-- A subset of a union of a free part `B` and a part `A`. -/
private lemma sum_split (B A : Finset ℕ) (hd : Disjoint B A) (F : Finset ℕ → ℕ) :
    ∑ S ∈ (B ∪ A).powerset, F (S ∩ A) = 2 ^ B.card * ∑ S ∈ A.powerset, F S := by
  rw [← card_powerset, ← smul_eq_mul, ← sum_const, ← sum_product']
  refine sum_nbij' (fun S => (S ∩ B, S ∩ A)) (fun p => p.1 ∪ p.2) ?_ ?_ ?_ ?_ ?_
  · intro S _
    simp
  · intro p hp
    simp only [mem_product, mem_powerset] at hp ⊢
    exact union_subset_union hp.1 hp.2
  · intro S hS
    rw [mem_powerset] at hS
    rw [← inter_union_distrib_left]
    exact inter_eq_left.mpr hS
  · intro p hp
    simp only [mem_product, mem_powerset] at hp
    refine Prod.ext ?_ ?_
    all_goals
      ext x
      simp only [mem_inter, mem_union]
      have h1 := @hp.1 x
      have h2 := @hp.2 x
      have h3 : x ∈ B → x ∉ A := fun h => disjoint_left.mp hd h
      tauto
  · intro S _
    rfl

/-! ### Adding the smallest vertex -/

section

variable (K : ℕ → ℕ × ℕ → Prop)

private def Good (E : Finset (ℕ × ℕ)) : Prop := ∀ e ∈ E, ∀ f ∈ E, e.1 < f.1 → ¬ K e.2 f

open Classical in
private noncomputable def goods (N v : ℕ) : Finset (Finset (ℕ × ℕ)) :=
  (Ico v N ×ˢ range N).powerset.filter (Good K)

open Classical in
private noncomputable def free (N v : ℕ) (E : Finset (ℕ × ℕ)) : Finset ℕ :=
  (Ico v N).filter fun b => ∀ f ∈ E, ¬ K b f

variable {K}
variable (h1 : ∀ b f, K b f → f.1 < b) (h2 : ∀ v s b, s ≤ v → v < b → ¬ K b (v, s))

private def row (v : ℕ) (S : Finset ℕ) : Finset (ℕ × ℕ) := S.map ⟨fun b => (v, b), fun _ _ h => (Prod.ext_iff.mp h).2⟩

private lemma mem_row {v : ℕ} {S : Finset ℕ} {e : ℕ × ℕ} : e ∈ row v S ↔ e.1 = v ∧ e.2 ∈ S := by
  obtain ⟨a, b⟩ := e
  rw [row, mem_map]
  constructor
  · rintro ⟨x, hx, hh⟩
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp hh
    exact ⟨rfl, hx⟩
  · rintro ⟨rfl, hx⟩; exact ⟨b, hx, rfl⟩

include h1 in
private lemma mem_choice {N v : ℕ} (hv : v < N) {E : Finset (ℕ × ℕ)} (hE : E ⊆ Ico (v + 1) N ×ˢ range N) {b : ℕ} :
    b ∈ range (v + 1) ∪ free K N (v + 1) E ↔ b < N ∧ ∀ f ∈ E, ¬ K b f := by
  classical
  simp only [free, mem_union, mem_range, mem_filter, mem_Ico]
  constructor
  · rintro (h | ⟨h, h'⟩)
    · refine ⟨by omega, fun f hf hK => ?_⟩
      have := h1 b f hK
      have := mem_Ico.mp (mem_product.mp (hE hf)).1
      omega
    · exact ⟨h.2, h'⟩
  · rintro ⟨h, h'⟩
    by_cases hb : b < v + 1
    · exact Or.inl hb
    · exact Or.inr ⟨⟨by omega, h⟩, h'⟩

include h1 h2 in
open Classical in
private lemma free_step {N v : ℕ} (hv : v < N) {E : Finset (ℕ × ℕ)} (hE : E ⊆ Ico (v + 1) N ×ˢ range N) {S : Finset ℕ}
    (hS : S ⊆ range (v + 1) ∪ free K N (v + 1) E) :
    (free K N v (E ∪ row v S)).card =
      ((free K N (v + 1) E).filter fun b => ∀ s ∈ S ∩ free K N (v + 1) E, ¬ K b (v, s)).card + 1 := by
  refine (congrArg card ?_).trans (card_insert_of_notMem (a := v) ?_)
  · ext b
    simp only [free, mem_insert, mem_filter, mem_Ico, mem_union, mem_row, mem_inter]
    constructor
    · rintro ⟨⟨h3, h4⟩, h5⟩
      by_cases hb : b = v
      · exact Or.inl hb
      · exact Or.inr ⟨⟨⟨by omega, h4⟩, fun f hf => h5 f (Or.inl hf)⟩, fun s hs => h5 (v, s) (Or.inr ⟨rfl, hs.1⟩)⟩
    · rintro (rfl | ⟨⟨⟨h3, h4⟩, h5⟩, h6⟩)
      · refine ⟨⟨le_rfl, hv⟩, fun f hf hK => ?_⟩
        have h7 := h1 b f hK
        rcases hf with hf | hf
        · have := mem_Ico.mp (mem_product.mp (hE hf)).1
          omega
        · omega
      · refine ⟨⟨by omega, h4⟩, ?_⟩
        rintro ⟨c, s⟩ (hf | ⟨hf, hs⟩)
        · exact h5 _ hf
        · have hf : c = v := hf
          have hs : s ∈ S := hs
          subst hf
          by_cases hsv : s ≤ c
          · exact h2 c s b hsv (by omega)
          · intro hK
            have hsf := (mem_choice h1 hv hE).mp (hS hs)
            exact h6 s ⟨hs, ⟨⟨by omega, hsf.1⟩, hsf.2⟩⟩ hK
  · intro h
    simp only [mem_filter] at h
    have := (mem_Ico.mp (mem_filter.mp h.1).1).1
    omega

include h1 h2 in
open Classical in
private lemma step (hs : ∀ v (A : Finset ℕ), (∀ b ∈ A, v < b) → ∀ F : ℕ → ℕ,
      ∑ T ∈ A.powerset, F (A.filter fun b => ∀ s ∈ T, ¬ K b (v, s)).card = h A.card F) {N v : ℕ} (hv : v < N) :
    ∑ E ∈ goods K N v, W v (free K N v E).card = ∑ E ∈ goods K N (v + 1), W (v + 1) (free K N (v + 1) E).card := by
  have key : ∀ E ∈ goods K N (v + 1), W (v + 1) (free K N (v + 1) E).card =
      ∑ S ∈ (range (v + 1) ∪ free K N (v + 1) E).powerset, W v (free K N v (E ∪ row v S)).card := by
    intro E hE
    have hE' := mem_powerset.mp (mem_filter.mp hE).1
    have hA : ∀ b ∈ free K N (v + 1) E, v < b := fun b hb => (mem_Ico.mp (mem_filter.mp hb).1).1
    rw [sum_congr rfl fun S hS => congrArg (W v) (free_step h1 h2 hv hE' (mem_powerset.mp hS))]
    have h3 := sum_split (range (v + 1)) (free K N (v + 1) E) ?_
      fun S => W v (((free K N (v + 1) E).filter fun b => ∀ s ∈ S, ¬ K b (v, s)).card + 1)
    · rw [hs v _ hA fun i => W v (i + 1), card_range] at h3
      rw [W, ← h3]
      refine sum_congr rfl fun S _ => ?_
      congr!
    · rw [disjoint_left]
      intro b hb hb'
      have := hA b hb'
      have := mem_range.mp hb
      omega
  rw [sum_congr rfl key, sum_sigma']
  symm
  refine sum_nbij' (fun p => p.1 ∪ row v p.2) (fun E => ⟨E.filter fun e => v < e.1, (E.filter fun e => e.1 = v).image Prod.snd⟩)
    ?_ ?_ ?_ ?_ ?_
  · rintro ⟨E, S⟩ hp
    simp only [mem_sigma, mem_powerset] at hp
    obtain ⟨hE, hS⟩ := hp
    have hE' := mem_powerset.mp (mem_filter.mp hE).1
    have hg := (mem_filter.mp hE).2
    have hS' : ∀ s ∈ S, s < N ∧ ∀ f ∈ E, ¬ K s f := fun s hs => (mem_choice h1 hv hE').mp (hS hs)
    refine mem_filter.mpr ⟨mem_powerset.mpr fun e he => ?_, ?_⟩
    · rcases mem_union.mp he with he | he
      · have := mem_product.mp (hE' he)
        have h3 := mem_Ico.mp this.1
        exact mem_product.mpr ⟨mem_Ico.mpr ⟨by omega, h3.2⟩, this.2⟩
      · obtain ⟨h3, h4⟩ := mem_row.mp he
        exact mem_product.mpr ⟨mem_Ico.mpr ⟨by omega, by omega⟩, mem_range.mpr (hS' _ h4).1⟩
    · intro e he f hf hlt
      rcases mem_union.mp hf with hf | hf
      · rcases mem_union.mp he with he | he
        · exact hg e he f hf hlt
        · exact (hS' _ (mem_row.mp he).2).2 f hf
      · exfalso
        have h3 := (mem_row.mp hf).1
        rcases mem_union.mp he with he | he
        · have := mem_Ico.mp (mem_product.mp (hE' he)).1
          omega
        · have := (mem_row.mp he).1
          omega
  · intro E hE
    have hE' := mem_powerset.mp (mem_filter.mp hE).1
    have hg := (mem_filter.mp hE).2
    have h0 : (E.filter fun e => v < e.1) ⊆ Ico (v + 1) N ×ˢ range N := by
      intro e he
      obtain ⟨he, h3⟩ := mem_filter.mp he
      have := mem_product.mp (hE' he)
      have h4 := mem_Ico.mp this.1
      exact mem_product.mpr ⟨mem_Ico.mpr ⟨by omega, h4.2⟩, this.2⟩
    refine mem_sigma.mpr ⟨mem_filter.mpr ⟨mem_powerset.mpr h0, ?_⟩, mem_powerset.mpr ?_⟩
    · intro e he f hf hlt
      exact hg e (mem_filter.mp he).1 f (mem_filter.mp hf).1 hlt
    · intro b hb
      obtain ⟨e, he, rfl⟩ := mem_image.mp hb
      obtain ⟨he, h3⟩ := mem_filter.mp he
      refine (mem_choice h1 hv h0).mpr ⟨mem_range.mp (mem_product.mp (hE' he)).2, fun f hf => ?_⟩
      obtain ⟨hf, h4⟩ := mem_filter.mp hf
      exact hg e he f hf (by omega)
  · rintro ⟨E, S⟩ hp
    simp only [mem_sigma, mem_powerset] at hp
    have hE' := mem_powerset.mp (mem_filter.mp hp.1).1
    have hlt : ∀ e ∈ E, v < e.1 := fun e he => (mem_Ico.mp (mem_product.mp (hE' he)).1).1
    have e1 : ((E ∪ row v S).filter fun e => v < e.1) = E := by
      ext e
      simp only [mem_filter, mem_union, mem_row]
      constructor
      · rintro ⟨h3 | h3, h4⟩
        · exact h3
        · omega
      · exact fun h3 => ⟨Or.inl h3, hlt e h3⟩
    have e2 : ((E ∪ row v S).filter fun e => e.1 = v).image Prod.snd = S := by
      ext b
      simp only [mem_image, mem_filter, mem_union, mem_row]
      constructor
      · rintro ⟨e, ⟨h3 | h3, h4⟩, rfl⟩
        · have := hlt e h3
          omega
        · exact h3.2
      · exact fun h3 => ⟨(v, b), ⟨Or.inr ⟨rfl, h3⟩, rfl⟩, rfl⟩
    simp only [e1, e2]
  · intro E hE
    have hE' := mem_powerset.mp (mem_filter.mp hE).1
    ext e
    simp only [mem_union, mem_filter, mem_row, mem_image]
    constructor
    · rintro (h3 | ⟨h3, ⟨f, ⟨h4, h5⟩, h6⟩⟩)
      · exact h3.1
      · rwa [show e = f from Prod.ext (h3.trans h5.symm) h6.symm]
    · intro he
      have h3 := (mem_Ico.mp (mem_product.mp (hE' he)).1).1
      by_cases h4 : e.1 = v
      · exact Or.inr ⟨h4, e, ⟨he, h4⟩, rfl⟩
      · exact Or.inl ⟨he, by omega⟩
  · intro p _
    rfl

include h1 h2 in
open Classical in
private lemma count (hs : ∀ v (A : Finset ℕ), (∀ b ∈ A, v < b) → ∀ F : ℕ → ℕ,
      ∑ T ∈ A.powerset, F (A.filter fun b => ∀ s ∈ T, ¬ K b (v, s)).card = h A.card F) (N : ℕ) :
    (goods K N 0).card = W N 0 := by
  have key : ∀ v ≤ N, ∑ E ∈ goods K N v, W v (free K N v E).card = W N 0 := by
    intro v hv
    induction hv using Nat.decreasingInduction with
    | of_succ v hv ih => rw [step h1 h2 hs hv, ih]
    | self =>
      have h3 : goods K N N = {∅} := by
        ext E
        simp only [goods, Ico_self, empty_product, powerset_empty, mem_filter, mem_singleton]
        exact ⟨fun h => h.1, fun h => ⟨h, by subst h; intro e he; simp at he⟩⟩
      rw [h3, sum_singleton]
      simp [free]
  rw [← key 0 (Nat.zero_le _)]
  simp [W]

end

/-! ### Digraphs -/

private lemma transfer {n : ℕ} (K : ℕ → ℕ × ℕ → Prop) (R : Arc n → Arc n → Prop)
    (hR : ∀ e f, R e f ↔ ((e.1 < f.1 ∧ K e.2 (f.1, f.2)) ∨ (f.1 < e.1 ∧ K f.2 (e.1, e.2)))) :
    Nat.card {g : Digraph n // ∀ e ∈ g, ∀ f ∈ g, ¬ R e f} = (goods K n 0).card := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  let ι : Arc n ↪ ℕ × ℕ := Fin.valEmbedding.prodMap Fin.valEmbedding
  have hι : ∀ e : Arc n, ι e = ((e.1 : ℕ), (e.2 : ℕ)) := fun _ => rfl
  refine card_nbij' (fun g => g.map ι) (fun E => univ.filter fun e => ι e ∈ E) ?_ ?_ ?_ ?_
  · intro g hg
    have hg := (mem_filter.mp (mem_coe.mp hg)).2
    refine mem_filter.mpr ⟨mem_powerset.mpr fun x hx => ?_, ?_⟩
    · obtain ⟨e, _, rfl⟩ := mem_map.mp hx
      exact mem_product.mpr ⟨mem_Ico.mpr ⟨Nat.zero_le _, e.1.2⟩, mem_range.mpr e.2.2⟩
    · intro x hx y hy hlt hK
      obtain ⟨e, he, rfl⟩ := mem_map.mp hx
      obtain ⟨f, hf, rfl⟩ := mem_map.mp hy
      exact hg e he f hf ((hR e f).mpr (Or.inl ⟨hlt, hK⟩))
  · intro E hE
    have hE := (mem_filter.mp (mem_coe.mp hE)).2
    refine mem_filter.mpr ⟨mem_univ _, fun e he f hf h => ?_⟩
    have he := (mem_filter.mp he).2
    have hf := (mem_filter.mp hf).2
    rcases (hR e f).mp h with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · exact hE _ he _ hf h3 h4
    · exact hE _ hf _ he h3 h4
  · intro g _
    ext e
    simp
  · intro E hE
    have hE := mem_powerset.mp (mem_filter.mp (mem_coe.mp hE)).1
    ext x
    simp only [mem_map, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨e, he, rfl⟩; exact he
    · intro hx
      have h3 := mem_product.mp (hE hx)
      exact ⟨(⟨x.1, (mem_Ico.mp h3.1).2⟩, ⟨x.2, mem_range.mp h3.2⟩), hx, rfl⟩

private lemma noncrossing_eq (n : ℕ) : noncrossing n = W n 0 := by
  rw [noncrossing, transfer (fun b f => f.1 < b ∧ b < f.2)]
  · refine count (fun b f hK => hK.1) (fun v s b h3 h4 hK => ?_) (fun v A hA F => ?_) n
    · have := hK.2
      simp only at this
      omega
    · rw [← sum_above]
      refine sum_congr rfl fun T _ => ?_
      refine congrArg F (congrArg card ?_)
      ext b
      simp only [mem_filter]
      refine and_congr_right fun hb => forall₂_congr fun s _ => ?_
      have := hA b hb
      omega
  · intro e f
    simp only [Crosses, Fin.lt_def]

private lemma nonnesting_eq (n : ℕ) : nonnesting n = W n 0 := by
  rw [nonnesting, transfer (fun b f => f.1 < f.2 ∧ f.2 < b)]
  · refine count (fun b f hK => hK.1.trans hK.2) (fun v s b h3 h4 hK => ?_) (fun v A hA F => ?_) n
    · have := hK.1
      simp only at this
      omega
    · rw [← sum_below]
      refine sum_congr rfl fun T hT => ?_
      refine congrArg F (congrArg card ?_)
      ext b
      simp only [mem_filter]
      refine and_congr_right fun _ => forall₂_congr fun s hs => ?_
      have := hA s (mem_powerset.mp hT hs)
      omega
  · intro e f
    simp only [Nests, Fin.lt_def]

end OMA.S_oeis_a326251_c2

open OMA.S_oeis_a326251_c2 in
theorem OMA.solution : type_of% @OMA.S_oeis_a326251_c2.main := by
  refine ⟨fun n => (noncrossing_eq n).trans (nonnesting_eq n).symm, ?_⟩
  rw [show noncrossing = fun n => W n 0 from funext noncrossing_eq]
  decide +kernel
