import OMAReductions.R_ReconstructionConjecture_reconstruction_conjecture_R2_H2_R2_H2_R1_H1_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_ReconstructionConjecture_reconstruction_conjecture_R2_H2_R2_H2_R1_H1_R1_H3_R1_H1

open SimpleGraph Finset
open scoped Classical

section Helpers
variable {V : Type} [Fintype V]

private def mkJ (G : SimpleGraph V) (u : V) (t : Equiv.Perm V) : SimpleGraph V :=
  SimpleGraph.fromRel (fun x y => (x ≠ u ∧ y ≠ u ∧ G.Adj x y) ∨ (x = u ∧ G.Adj u (t y)))

omit [Fintype V] in
private lemma mkJ_adj_off (G : SimpleGraph V) (u : V) (t : Equiv.Perm V)
    {x y : V} (hx : x ≠ u) (hy : y ≠ u) :
    (mkJ G u t).Adj x y ↔ G.Adj x y := by
  simp only [mkJ, fromRel_adj, hx, hy]
  have sy := G.adj_comm x y
  have hne := fun h : G.Adj x y => h.ne
  tauto

omit [Fintype V] in
private lemma mkJ_adj_u (G : SimpleGraph V) (u : V) (t : Equiv.Perm V)
    {y : V} (hy : y ≠ u) :
    (mkJ G u t).Adj u y ↔ G.Adj u (t y) := by
  simp [mkJ, fromRel_adj, hy, hy.symm]

omit [Fintype V] in
private lemma compl_iso_nonempty {X Y : Type} {A : SimpleGraph X} {B : SimpleGraph Y}
    (f : A ≃g B) : Nonempty (Aᶜ ≃g Bᶜ) := by
  refine ⟨⟨f.toEquiv, ?_⟩⟩
  intro a b
  change (f a ≠ f b ∧ ¬ B.Adj (f a) (f b)) ↔ (a ≠ b ∧ ¬ A.Adj a b)
  exact and_congr (not_congr f.injective.eq_iff) (not_congr f.map_rel_iff)

omit [Fintype V] in
private lemma induce_compl_eq (A : SimpleGraph V) (S : Set V) :
    (Aᶜ).induce S = (A.induce S)ᶜ := by
  ext a b
  change ((a : V) ≠ (b : V) ∧ ¬ A.Adj a b) ↔ (a ≠ b ∧ ¬ A.Adj a b)
  exact and_congr (not_congr Subtype.val_injective.eq_iff) Iff.rfl

private noncomputable def triAt {X : Type} [Fintype X] (K : SimpleGraph X) (w : X) : ℕ :=
  ∑ a : X, ∑ b : X, if K.Adj w a ∧ K.Adj a b ∧ K.Adj w b then 1 else 0

private noncomputable def triTotal {X : Type} [Fintype X] (K : SimpleGraph X) : ℕ :=
  ∑ w : X, triAt K w

private lemma iso_triTotal {X Y : Type} [Fintype X] [Fintype Y]
    {A : SimpleGraph X} {B : SimpleGraph Y} (f : A ≃g B) :
    triTotal A = triTotal B := by
  unfold triTotal triAt
  rw [← Equiv.sum_comp f.toEquiv]
  refine sum_congr rfl fun w _ => ?_
  rw [← Equiv.sum_comp f.toEquiv]
  refine sum_congr rfl fun a _ => ?_
  rw [← Equiv.sum_comp f.toEquiv]
  refine sum_congr rfl fun b _ => ?_
  change (if A.Adj w a ∧ A.Adj a b ∧ A.Adj w b then 1 else 0) =
    (if B.Adj (f w) (f a) ∧ B.Adj (f a) (f b) ∧ B.Adj (f w) (f b) then 1 else 0)
  have h1 : B.Adj (f w) (f a) ↔ A.Adj w a := f.map_rel_iff
  have h2 : B.Adj (f a) (f b) ↔ A.Adj a b := f.map_rel_iff
  have h3 : B.Adj (f w) (f b) ↔ A.Adj w b := f.map_rel_iff
  by_cases hp : A.Adj w a ∧ A.Adj a b ∧ A.Adj w b
  · have hq : B.Adj (f w) (f a) ∧ B.Adj (f a) (f b) ∧ B.Adj (f w) (f b) :=
      ⟨h1.mpr hp.1, h2.mpr hp.2.1, h3.mpr hp.2.2⟩
    rw [if_pos hp, if_pos hq]
  · have hq : ¬ (B.Adj (f w) (f a) ∧ B.Adj (f a) (f b) ∧ B.Adj (f w) (f b)) :=
      fun h => hp ⟨h1.mp h.1, h2.mp h.2.1, h3.mp h.2.2⟩
    rw [if_neg hp, if_neg hq]

private lemma card_tri_decomp (K : SimpleGraph V) (w : V) :
    triTotal (K.induce {w}ᶜ) + 3 * triAt K w = triTotal K := by
  have hs : ∀ g : V → ℕ, ∑ x ∈ univ.erase w, g x = ∑ x : ({w}ᶜ : Set V), g x := fun g =>
    sum_subtype (univ.erase w) (fun x => by simp) g
  have hcard : triTotal (K.induce {w}ᶜ) =
      ∑ x ∈ univ.erase w, ∑ a ∈ univ.erase w, ∑ b ∈ univ.erase w,
        if K.Adj x a ∧ K.Adj a b ∧ K.Adj x b then 1 else 0 := by
    unfold triTotal triAt
    rw [hs]
    refine sum_congr rfl fun x _ => ?_
    rw [hs]
    refine sum_congr rfl fun a _ => ?_
    rw [hs]
    rfl
  have s1 := (sum_erase_add univ (fun x => triAt K x) (mem_univ w)).symm
  change triTotal K = (∑ x ∈ univ.erase w, triAt K x) + triAt K w at s1
  have s2 : ∀ x ∈ univ.erase w,
      triAt K x = (∑ a ∈ univ.erase w, ∑ b : V, if K.Adj x a ∧ K.Adj a b ∧ K.Adj x b then 1 else 0) +
        (∑ b : V, if K.Adj x w ∧ K.Adj w b ∧ K.Adj x b then 1 else 0) := by
    intro x _
    unfold triAt
    exact (sum_erase_add univ _ (mem_univ w)).symm
  have s2_sum : (∑ x ∈ univ.erase w, triAt K x) =
      (∑ x ∈ univ.erase w, ∑ a ∈ univ.erase w, ∑ b : V,
        if K.Adj x a ∧ K.Adj a b ∧ K.Adj x b then 1 else 0) +
      (∑ x ∈ univ.erase w, ∑ b : V,
        if K.Adj x w ∧ K.Adj w b ∧ K.Adj x b then 1 else 0) := by
    rw [← sum_add_distrib]
    exact sum_congr rfl s2
  have s3 : ∀ x ∈ univ.erase w, ∀ a ∈ univ.erase w,
      (∑ b : V, if K.Adj x a ∧ K.Adj a b ∧ K.Adj x b then 1 else 0) =
      (∑ b ∈ univ.erase w, if K.Adj x a ∧ K.Adj a b ∧ K.Adj x b then 1 else 0) +
      (if K.Adj x a ∧ K.Adj a w ∧ K.Adj x w then 1 else 0) := by
    intro x _ a _
    exact (sum_erase_add univ _ (mem_univ w)).symm
  have s3_sum : (∑ x ∈ univ.erase w, ∑ a ∈ univ.erase w, ∑ b : V,
        if K.Adj x a ∧ K.Adj a b ∧ K.Adj x b then 1 else 0) =
      (∑ x ∈ univ.erase w, ∑ a ∈ univ.erase w, ∑ b ∈ univ.erase w,
        if K.Adj x a ∧ K.Adj a b ∧ K.Adj x b then 1 else 0) +
      (∑ x ∈ univ.erase w, ∑ a ∈ univ.erase w,
        if K.Adj x a ∧ K.Adj a w ∧ K.Adj x w then 1 else 0) := by
    calc
      _ = ∑ x ∈ univ.erase w, ((∑ a ∈ univ.erase w, ∑ b ∈ univ.erase w,
            if K.Adj x a ∧ K.Adj a b ∧ K.Adj x b then 1 else 0) +
          (∑ a ∈ univ.erase w, if K.Adj x a ∧ K.Adj a w ∧ K.Adj x w then 1 else 0)) := by
        refine sum_congr rfl fun x hx => ?_
        rw [← sum_add_distrib]
        exact sum_congr rfl (s3 x hx)
      _ = _ := sum_add_distrib
  have t_mid : (∑ x ∈ univ.erase w, ∑ b : V,
        if K.Adj x w ∧ K.Adj w b ∧ K.Adj x b then 1 else 0) = triAt K w := by
    have e0 := (sum_erase_add univ (fun x => ∑ b : V,
      if K.Adj x w ∧ K.Adj w b ∧ K.Adj x b then 1 else 0) (mem_univ w)).symm
    simp only [K.irrefl, false_and, if_false, sum_const_zero, add_zero] at e0
    rw [← e0]
    unfold triAt
    refine sum_congr rfl fun x _ => sum_congr rfl fun b _ => ?_
    rw [K.adj_comm x w, K.adj_comm x b]
    have hcomm : (K.Adj w x ∧ K.Adj w b ∧ K.Adj b x) ↔ (K.Adj w x ∧ K.Adj x b ∧ K.Adj w b) := by
      rw [K.adj_comm b x]; tauto
    by_cases h : K.Adj w x ∧ K.Adj x b ∧ K.Adj w b
    · have h' := hcomm.mpr h
      have h'' : K.Adj w x ∧ K.Adj b x ∧ K.Adj w b := by rw [K.adj_comm b x]; exact h
      rw [if_pos h', if_pos h'']
    · have h' : ¬ (K.Adj w x ∧ K.Adj w b ∧ K.Adj b x) := fun hc => h (hcomm.mp hc)
      have h'' : ¬ (K.Adj w x ∧ K.Adj b x ∧ K.Adj w b) := by rw [K.adj_comm b x]; exact h
      rw [if_neg h', if_neg h'']
  have t_last : (∑ x ∈ univ.erase w, ∑ a ∈ univ.erase w,
        if K.Adj x a ∧ K.Adj a w ∧ K.Adj x w then 1 else 0) = triAt K w := by
    have step1 : ∀ x : V,
        (∑ a ∈ univ.erase w, if K.Adj x a ∧ K.Adj a w ∧ K.Adj x w then 1 else 0) =
        ∑ a : V, if K.Adj x a ∧ K.Adj a w ∧ K.Adj x w then 1 else 0 := by
      intro x
      have e := sum_erase_add univ (fun a => if K.Adj x a ∧ K.Adj a w ∧ K.Adj x w then 1 else 0) (mem_univ w)
      simp only [K.irrefl, false_and, and_false, if_false, add_zero] at e
      exact e
    simp_rw [step1]
    have e0 := (sum_erase_add univ (fun x => ∑ a : V,
      if K.Adj x a ∧ K.Adj a w ∧ K.Adj x w then 1 else 0) (mem_univ w)).symm
    simp only [K.irrefl, and_false, if_false, sum_const_zero, add_zero] at e0
    rw [← e0]
    unfold triAt
    refine sum_congr rfl fun x _ => sum_congr rfl fun a _ => ?_
    have hcomm : (K.Adj x a ∧ K.Adj a w ∧ K.Adj x w) ↔ (K.Adj w x ∧ K.Adj x a ∧ K.Adj w a) := by
      rw [K.adj_comm x w, K.adj_comm a w]; tauto
    by_cases h : K.Adj w x ∧ K.Adj x a ∧ K.Adj w a
    · have h' := hcomm.mpr h
      rw [if_pos h', if_pos h]
    · have h' : ¬ (K.Adj x a ∧ K.Adj a w ∧ K.Adj x w) := fun hc => h (hcomm.mp hc)
      rw [if_neg h', if_neg h]
  omega

private theorem vertex_tri_eq (hn : 6 ≤ Fintype.card V) (A B : SimpleGraph V) (σ : Equiv.Perm V)
    (hσ : ∀ w : V, Nonempty (A.induce {w}ᶜ ≃g B.induce {σ w}ᶜ)) (w : V) :
    triAt A w = triAt B (σ w) := by
  have hcard : ∀ x : V, triTotal (A.induce {x}ᶜ) = triTotal (B.induce {σ x}ᶜ) := by
    intro x; obtain ⟨f⟩ := hσ x; exact iso_triTotal f
  have sumA : (∑ x : V, (triTotal (A.induce {x}ᶜ) + 3 * triAt A x)) =
      Fintype.card V * triTotal A := by
    rw [sum_congr rfl (fun x _ => card_tri_decomp A x)]
    simp
  have sumB : (∑ x : V, (triTotal (B.induce {σ x}ᶜ) + 3 * triAt B (σ x))) =
      Fintype.card V * triTotal B := by
    rw [sum_congr rfl (fun x _ => card_tri_decomp B (σ x))]
    simp
  rw [sum_add_distrib, ← mul_sum] at sumA sumB
  have htrA : (∑ x : V, triAt A x) = triTotal A := rfl
  have htrB : (∑ x : V, triAt B (σ x)) = triTotal B :=
    Equiv.sum_comp σ (fun y => triAt B y)
  rw [htrA] at sumA
  rw [htrB, sum_congr rfl (fun x _ => (hcard x).symm)] at sumB
  obtain ⟨m, hm⟩ : ∃ m, Fintype.card V = m + 6 := ⟨_, (Nat.sub_add_cancel hn).symm⟩
  rw [hm] at sumA sumB
  have htot : triTotal A = triTotal B := by
    have e : (m + 3) * triTotal A = (m + 3) * triTotal B := by nlinarith
    exact Nat.eq_of_mul_eq_mul_left (by omega) e
  have dA := card_tri_decomp A w
  have dB := card_tri_decomp B (σ w)
  have hw := hcard w
  omega

private theorem iso_deg {X Y : Type} [Fintype X] [Fintype Y]
    {A : SimpleGraph X} {B : SimpleGraph Y} (f : A ≃g B) (x : X) :
    B.degree (f x) = A.degree x := by
  rw [← card_neighborSet_eq_degree, ← card_neighborSet_eq_degree]
  symm
  refine Fintype.card_congr (Equiv.subtypeEquiv f.toEquiv fun a => ?_)
  exact f.map_rel_iff.symm

private theorem iso_dprod {X Y : Type} [Fintype X] [Fintype Y]
    {A : SimpleGraph X} {B : SimpleGraph Y} (f : A ≃g B) :
    (∑ x : X, ∑ y : X, if A.Adj x y then A.degree x * A.degree y else 0) =
      (∑ x : Y, ∑ y : Y, if B.Adj x y then B.degree x * B.degree y else 0) := by
  rw [← Equiv.sum_comp f.toEquiv]
  refine sum_congr rfl fun x _ => ?_
  rw [← Equiv.sum_comp f.toEquiv]
  refine sum_congr rfl fun y _ => ?_
  change (if A.Adj x y then A.degree x * A.degree y else 0) =
    (if B.Adj (f x) (f y) then B.degree (f x) * B.degree (f y) else 0)
  rw [iso_deg f x, iso_deg f y]
  by_cases h : A.Adj x y
  · have h' : B.Adj (f x) (f y) := f.map_rel_iff.mpr h
    simp only [h, h', if_true]
  · have h' : ¬ B.Adj (f x) (f y) := fun hb => h (f.map_rel_iff.mp hb)
    simp only [h, h', if_false]

private lemma deg_eq_sum_boole (K : SimpleGraph V) (x : V) :
    K.degree x = ∑ z : V, if K.Adj x z then 1 else 0 := by
  rw [sum_boole, Nat.cast_id, ← card_neighborFinset_eq_degree, neighborFinset_eq_filter]

private lemma mkJ_deg_rel (G : SimpleGraph V) (u : V) (t : Equiv.Perm V)
    {x : V} (hxu : x ≠ u) :
    (mkJ G u t).degree x + (if G.Adj u x then 1 else 0) =
      G.degree x + (if G.Adj u (t x) then 1 else 0) := by
  have hG := deg_eq_sum_boole G x
  have hJ := deg_eq_sum_boole (mkJ G u t) x
  have eG := (sum_erase_add univ (fun z => if G.Adj x z then 1 else 0) (mem_univ u)).symm
  have eJ := (sum_erase_add univ (fun z => if (mkJ G u t).Adj x z then 1 else 0) (mem_univ u)).symm
  have hoff : (∑ z ∈ univ.erase u, if (mkJ G u t).Adj x z then 1 else 0) =
      ∑ z ∈ univ.erase u, if G.Adj x z then 1 else 0 := by
    refine sum_congr rfl fun z hz => ?_
    have hzu : z ≠ u := (mem_erase.mp hz).1
    rw [mkJ_adj_off G u t hxu hzu]
  have hux_G : (if G.Adj x u then 1 else 0) = (if G.Adj u x then 1 else 0) := by
    rw [G.adj_comm]
  have hux_J : (if (mkJ G u t).Adj x u then 1 else 0) = (if G.Adj u (t x) then 1 else 0) := by
    rw [(mkJ G u t).adj_comm, mkJ_adj_u G u t hxu]
  omega

private lemma mkJ_deg_u (G : SimpleGraph V) (u : V) (t : Equiv.Perm V) (tu : t u = u) :
    (mkJ G u t).degree u = G.degree u := by
  rw [deg_eq_sum_boole (mkJ G u t) u, deg_eq_sum_boole G u]
  have h1 : (∑ z : V, if (mkJ G u t).Adj u z then 1 else 0) =
      ∑ z : V, if G.Adj u (t z) then 1 else 0 := by
    refine sum_congr rfl fun z _ => ?_
    by_cases hzu : z = u
    · rw [hzu, tu]; simp
    · rw [mkJ_adj_u G u t hzu]
  rw [h1]
  exact Equiv.sum_comp t (fun z => if G.Adj u z then 1 else 0)

private lemma mkJ_deg_L (G : SimpleGraph V) (u : V) (t : Equiv.Perm V)
    (x : V) (hx : G.Adj u x ∧ ¬ G.Adj u (t x)) :
    (mkJ G u t).degree x + 1 = G.degree x := by
  have h := mkJ_deg_rel G u t hx.1.ne.symm
  simp only [hx.1, hx.2, if_true, if_false] at h
  omega

private lemma mkJ_deg_R (G : SimpleGraph V) (u : V) (t : Equiv.Perm V) (tu : t u = u)
    (y : V) (hy : ¬ G.Adj u y ∧ G.Adj u (t y)) :
    (mkJ G u t).degree y = G.degree y + 1 := by
  have hyu : y ≠ u := fun e => G.irrefl (tu ▸ (e ▸ hy.2))
  have h := mkJ_deg_rel G u t hyu
  simp only [hy.1, hy.2, if_true, if_false] at h
  omega

private lemma mkJ_deg_unchanged (G : SimpleGraph V) (u : V) (t : Equiv.Perm V) (tu : t u = u)
    (z : V) (hnl : ¬ (G.Adj u z ∧ ¬ G.Adj u (t z))) (hnr : ¬ (¬ G.Adj u z ∧ G.Adj u (t z))) :
    (mkJ G u t).degree z = G.degree z := by
  by_cases hzu : z = u
  · rw [hzu]; exact mkJ_deg_u G u t tu
  · have h := mkJ_deg_rel G u t hzu
    by_cases hpz : G.Adj u z
    · have hpt : G.Adj u (t z) := Classical.byContradiction fun hn => hnl ⟨hpz, hn⟩
      simp only [hpz, hpt, if_true] at h
      omega
    · have hpt : ¬ G.Adj u (t z) := fun ht' => hnr ⟨hpz, ht'⟩
      simp only [hpz, hpt, if_false] at h
      omega

private lemma lr_deg_balance (G : SimpleGraph V) (u : V) (t : Equiv.Perm V) (tu : t u = u)
    (σ : Equiv.Perm V) (σu : σ u = u)
    (hprof : ∀ w : V, ∀ k : ℕ,
      (univ.filter (fun z => G.Adj w z ∧ G.degree z = k)).card =
      (univ.filter (fun z => (mkJ G u t).Adj (σ w) z ∧ (mkJ G u t).degree z = k)).card)
    (k : ℕ) :
    (univ.filter (fun x => (G.Adj u x ∧ ¬ G.Adj u (t x)) ∧ G.degree x = k)).card =
      (univ.filter (fun y => (¬ G.Adj u y ∧ G.Adj u (t y)) ∧ (mkJ G u t).degree y = k)).card := by
  have hu := hprof u k
  rw [σu] at hu
  have splitG := card_filter_add_card_filter_not
    (s := univ.filter (fun z => G.Adj u z ∧ G.degree z = k)) (fun z => G.Adj u (t z))
  have splitJ := card_filter_add_card_filter_not
    (s := univ.filter (fun z => (mkJ G u t).Adj u z ∧ (mkJ G u t).degree z = k)) (fun z => G.Adj u z)
  simp only [filter_filter] at splitG splitJ
  have hsame :
      univ.filter (fun z => (G.Adj u z ∧ G.degree z = k) ∧ G.Adj u (t z)) =
      univ.filter (fun z => ((mkJ G u t).Adj u z ∧ (mkJ G u t).degree z = k) ∧ G.Adj u z) := by
    ext z
    simp only [mem_filter, mem_univ, true_and]
    by_cases hzu : z = u
    · subst z; simp
    · rw [mkJ_adj_u G u t hzu]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩
        have hd := mkJ_deg_unchanged G u t tu z (fun h => h.2 h3) (fun h => h.1 h1)
        exact ⟨⟨h3, hd.trans h2⟩, h1⟩
      · rintro ⟨⟨h3, h2⟩, h1⟩
        have hd := mkJ_deg_unchanged G u t tu z (fun h => h.2 h3) (fun h => h.1 h1)
        exact ⟨⟨h1, hd.symm.trans h2⟩, h3⟩
  have hL_set :
      univ.filter (fun z => (G.Adj u z ∧ G.degree z = k) ∧ ¬ G.Adj u (t z)) =
      univ.filter (fun x => (G.Adj u x ∧ ¬ G.Adj u (t x)) ∧ G.degree x = k) := by
    ext x; simp [and_assoc, and_comm]
  have hR_set :
      univ.filter (fun z => ((mkJ G u t).Adj u z ∧ (mkJ G u t).degree z = k) ∧ ¬ G.Adj u z) =
      univ.filter (fun y => (¬ G.Adj u y ∧ G.Adj u (t y)) ∧ (mkJ G u t).degree y = k) := by
    ext y
    simp only [mem_filter, mem_univ, true_and]
    by_cases hyu : y = u
    · subst y; simp [tu]
    · rw [mkJ_adj_u G u t hyu]
      tauto
  rw [hsame, hL_set] at splitG
  rw [hR_set] at splitJ
  omega

private lemma swap_decreases_inline (P : V → Prop) (t : Equiv.Perm V) (x y : V)
    (px : P x) (tx : ¬ P (t x)) (py : ¬ P y) (ty : P (t y)) :
    (univ.filter (fun w => P w ∧ ¬ P (t (Equiv.swap x y w)))).card <
      (univ.filter (fun w => P w ∧ ¬ P (t w))).card := by
  apply card_lt_card
  constructor
  · intro w hw
    obtain ⟨p, h⟩ := (mem_filter.mp hw).2
    have nx : w ≠ x := by rintro rfl; exact h (by simpa only [Equiv.swap_apply_left] using ty)
    have ny : w ≠ y := fun e => py (e ▸ p)
    rw [Equiv.swap_apply_of_ne_of_ne nx ny] at h
    exact mem_filter.mpr ⟨mem_univ _, p, h⟩
  · intro sub
    have bad := sub (mem_filter.mpr ⟨mem_univ x, px, tx⟩)
    exact (mem_filter.mp bad).2.2 (by simpa only [Equiv.swap_apply_left] using ty)

private lemma lr_no_twin (G : SimpleGraph V) (u v : V) (t : Equiv.Perm V)
    (tu : t u = u) (tv : t v = v)
    (best : ∀ e : Equiv.Perm V, e u = u →
      (∀ i j, i ≠ u → j ≠ u → (G.Adj (e i) (e j) ↔ G.Adj i j)) →
      (univ.filter (fun x => G.Adj u x ∧ ¬ G.Adj u (t x))).card ≤
        (univ.filter (fun x => G.Adj u x ∧ ¬ G.Adj u (t (e x)))).card)
    (hside : ∀ x, (G.Adj u x ∧ ¬ G.Adj u (t x)) ∨ (¬ G.Adj u x ∧ G.Adj u (t x)) → ¬ G.Adj v x)
    (x y : V) (hx : G.Adj u x ∧ ¬ G.Adj u (t x)) (hy : ¬ G.Adj u y ∧ G.Adj u (t y)) :
    ∃ z : V, z ≠ u ∧ z ≠ v ∧ z ≠ x ∧ z ≠ y ∧ ¬ (G.Adj x z ↔ G.Adj y z) := by
  by_contra! htw
  have hxu : x ≠ u := hx.1.ne.symm
  have hxv : x ≠ v := by rintro rfl; exact hx.2 (tv.symm ▸ hx.1)
  have hyu : y ≠ u := fun e => G.irrefl (tu ▸ (e ▸ hy.2))
  have hyv : y ≠ v := by rintro rfl; exact hy.1 (tv ▸ hy.2)
  have hqx : ¬ G.Adj v x := hside x (Or.inl hx)
  have hqy : ¬ G.Adj v y := hside y (Or.inr hy)
  let e := Equiv.swap x y
  have eu : e u = u := Equiv.swap_apply_of_ne_of_ne hxu.symm hyu.symm
  have fix_x (z : V) (hzu : z ≠ u) : G.Adj y (e z) ↔ G.Adj x z := by
    by_cases hzx : z = x
    · subst z; rw [Equiv.swap_apply_left]; exact iff_of_false G.irrefl G.irrefl
    by_cases hzy : z = y
    · subst z; rw [Equiv.swap_apply_right]; exact G.adj_comm y x
    rw [Equiv.swap_apply_of_ne_of_ne hzx hzy]
    by_cases hzv : z = v
    · subst z
      exact iff_of_false (fun h => hqy h.symm) (fun h => hqx h.symm)
    · exact (htw z hzu hzv hzx hzy).symm
  have fix_y (z : V) (hzu : z ≠ u) : G.Adj x (e z) ↔ G.Adj y z := by
    by_cases hzx : z = x
    · subst z; rw [Equiv.swap_apply_left]; exact G.adj_comm x y
    by_cases hzy : z = y
    · subst z; rw [Equiv.swap_apply_right]; exact iff_of_false G.irrefl G.irrefl
    rw [Equiv.swap_apply_of_ne_of_ne hzx hzy]
    by_cases hzv : z = v
    · subst z
      exact iff_of_false (fun h => hqx h.symm) (fun h => hqy h.symm)
    · exact htw z hzu hzv hzx hzy
  have he : ∀ i j, i ≠ u → j ≠ u → (G.Adj (e i) (e j) ↔ G.Adj i j) := by
    intro i j hiu hju
    by_cases hix : i = x
    · subst i; rw [show e x = y from Equiv.swap_apply_left x y]; exact fix_x j hju
    by_cases hiy : i = y
    · subst i; rw [show e y = x from Equiv.swap_apply_right x y]; exact fix_y j hju
    rw [show e i = i from Equiv.swap_apply_of_ne_of_ne hix hiy]
    by_cases hjx : j = x
    · subst j
      rw [show e x = y from Equiv.swap_apply_left x y, G.adj_comm i y, G.adj_comm i x]
      have hei : e i = i := Equiv.swap_apply_of_ne_of_ne hix hiy
      simpa only [hei] using fix_x i hiu
    by_cases hjy : j = y
    · subst j
      rw [show e y = x from Equiv.swap_apply_right x y, G.adj_comm i x, G.adj_comm i y]
      have hei : e i = i := Equiv.swap_apply_of_ne_of_ne hix hiy
      simpa only [hei] using fix_y i hiu
    rw [show e j = j from Equiv.swap_apply_of_ne_of_ne hjx hjy]
  exact (not_lt_of_ge (best e eu he)) (swap_decreases_inline (G.Adj u) t x y hx.1 hx.2 hy.1 hy.2)

end Helpers

end OMA.P_ReconstructionConjecture_reconstruction_conjecture_R2_H2_R2_H2_R1_H1_R1_H3_R1_H1

theorem OMA.solution :
    OMA.R_ReconstructionConjecture_reconstruction_conjecture_R2_H2_R2_H2_R1_H1_R1_H3_R1.H1 := by
  open OMA.P_ReconstructionConjecture_reconstruction_conjecture_R2_H2_R2_H2_R1_H1_R1_H3_R1_H1 in
  open SimpleGraph Finset in
  classical
  intro V _ G u v t hn tu tv _P _Q _L _R best hside _J σ σu hσ hprof
  have hJ : _J = mkJ G u t := rfl
  have hσ_c : ∀ w : V, Nonempty (Gᶜ.induce {w}ᶜ ≃g (mkJ G u t)ᶜ.induce {σ w}ᶜ) := by
    intro w
    obtain ⟨f⟩ := hσ w
    rw [induce_compl_eq, induce_compl_eq]
    exact compl_iso_nonempty f
  have hprof' : ∀ w : V, ∀ k : ℕ,
      (univ.filter (fun z => G.Adj w z ∧ G.degree z = k)).card =
      (univ.filter (fun z => (mkJ G u t).Adj (σ w) z ∧ (mkJ G u t).degree z = k)).card := by
    intro w k
    convert hprof w k <;> exact hJ.symm
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro w
    have h := vertex_tri_eq hn G (mkJ G u t) σ hσ w
    unfold triAt at h
    convert h <;> exact hJ
  · intro w
    have h := vertex_tri_eq hn Gᶜ (mkJ G u t)ᶜ σ hσ_c w
    unfold triAt at h
    convert h <;> exact hJ
  · intro x hx; convert mkJ_deg_L G u t x hx
  · intro y hy; convert mkJ_deg_R G u t tu y hy
  · intro z h1 h2; convert mkJ_deg_unchanged G u t tu z h1 h2
  · intro k; convert lr_deg_balance G u t tu σ σu hprof' k
  · exact lr_no_twin G u v t tu tv best hside
