import OMAReductions.R_CernyConjecture_cerny_conjecture_R3_H2_R2_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_CernyConjecture_cerny_conjecture_R3_H2_R2_H2_R1_H2_R1_H1

open Finset

section
variable {Q : Type} [Fintype Q] [DecidableEq Q]

def act (u : List (Q → Q)) (x : Q) : Q :=
  u.foldl (fun y f => f y) x

omit [Fintype Q] [DecidableEq Q] in
lemma act_nil (x : Q) : act ([] : List (Q → Q)) x = x := rfl

omit [Fintype Q] [DecidableEq Q] in
lemma act_cons (f : Q → Q) (u : List (Q → Q)) (x : Q) :
    act (f :: u) x = act u (f x) := rfl

omit [Fintype Q] [DecidableEq Q] in
lemma act_append (u v : List (Q → Q)) (x : Q) :
    act (u ++ v) x = act v (act u x) := by
  simp [act, List.foldl_append]

def valid (L : Finset (Q → Q)) (u : List (Q → Q)) : Prop :=
  ∀ f ∈ u, f ∈ L

omit [Fintype Q] [DecidableEq Q] in
lemma valid_nil (L : Finset (Q → Q)) : valid L [] := by
  intro _ h; simp at h

omit [Fintype Q] [DecidableEq Q] in
lemma valid_cons {L : Finset (Q → Q)} {f : Q → Q} {u : List (Q → Q)} :
    valid L (f :: u) ↔ f ∈ L ∧ valid L u := by
  simp [valid]

def pre (f : Q → Q) (S : Finset Q) : Finset Q :=
  univ.filter (fun x => f x ∈ S)

lemma pre_id (S : Finset Q) : pre (act []) S = S := by
  apply Finset.ext
  intro x
  rw [pre, Finset.mem_filter]
  simp [act_nil]

lemma pre_cons (f : Q → Q) (u : List (Q → Q)) (S : Finset Q) :
    pre (act (f :: u)) S = pre f (pre (act u) S) := by
  apply Finset.ext
  intro x
  rw [pre, pre, pre, Finset.mem_filter, Finset.mem_filter, Finset.mem_filter]
  simp [act_cons]

lemma image_pre_subset (f : Q → Q) (S : Finset Q) :
    (pre f S).image f ⊆ S := by
  intro y hy
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
  exact (mem_filter.mp hx).2

lemma g_pre_word {g : Finset Q → ℕ} (mono : Monotone g)
    {L : Finset (Q → Q)} (hA : ∀ f ∈ L, ∀ S, g S ≤ g (S.image f) + 1)
    {u : List (Q → Q)} (hu : valid L u) (S : Finset Q) :
    g (pre (act u) S) ≤ g S + u.length := by
  induction u generalizing S with
  | nil => simp [pre_id]
  | cons f u ih =>
    obtain ⟨hf, hu'⟩ := valid_cons.mp hu
    rw [pre_cons, List.length_cons]
    have h1 := (hA f hf (pre f (pre (act u) S))).trans
      (Nat.add_le_add_right (mono (image_pre_subset f _)) 1)
    have h2 := ih hu' S
    omega

lemma pre_card_eq_sum (f : Q → Q) (T : Finset Q) :
    (pre f T).card = ∑ y ∈ T, (univ.filter (fun x => f x = y)).card := by
  have heq : pre f T = T.biUnion (fun y => univ.filter (fun x => f x = y)) := by
    ext x
    simp [pre]
  rw [heq, card_biUnion]
  intro y₁ _ y₂ _ hne
  exact disjoint_filter.mpr (fun _ _ h1 h2 => hne (h1.symm.trans h2))

lemma weighted_pre_sum {L : Finset (Q → Q)} {w : (Q → Q) → ℕ}
    (hdeg : ∀ y : Q, ∑ f ∈ L, w f * (univ.filter (fun x => f x = y)).card = ∑ f ∈ L, w f)
    (T : Finset Q) :
    ∑ f ∈ L, w f * (pre f T).card = T.card * ∑ f ∈ L, w f := by
  calc
    ∑ f ∈ L, w f * (pre f T).card
        = ∑ f ∈ L, ∑ y ∈ T, w f * (univ.filter (fun x => f x = y)).card := by
          apply sum_congr rfl
          intro f _
          rw [pre_card_eq_sum, mul_sum]
    _ = ∑ y ∈ T, ∑ f ∈ L, w f * (univ.filter (fun x => f x = y)).card := sum_comm
    _ = ∑ _y ∈ T, ∑ f ∈ L, w f := sum_congr rfl (fun y _ => hdeg y)
    _ = T.card * ∑ f ∈ L, w f := by rw [sum_const, smul_eq_mul]

lemma pre_eq_of_le {L : Finset (Q → Q)} {w : (Q → Q) → ℕ}
    (hw : ∀ f ∈ L, 0 < w f)
    (hdeg : ∀ y : Q, ∑ f ∈ L, w f * (univ.filter (fun x => f x = y)).card = ∑ f ∈ L, w f)
    (T : Finset Q) (hle : ∀ f ∈ L, (pre f T).card ≤ T.card) :
    ∀ f ∈ L, (pre f T).card = T.card := by
  intro f₀ hf₀
  by_contra hne
  have hlt : (pre f₀ T).card < T.card := lt_of_le_of_ne (hle f₀ hf₀) hne
  have hmul_lt : w f₀ * (pre f₀ T).card < w f₀ * T.card :=
    Nat.mul_lt_mul_of_pos_left hlt (hw f₀ hf₀)
  have hsum_lt : ∑ f ∈ L, w f * (pre f T).card < ∑ f ∈ L, w f * T.card :=
    sum_lt_sum (fun f hf => Nat.mul_le_mul_left (w f) (hle f hf)) ⟨f₀, hf₀, hmul_lt⟩
  have hrhs : ∑ f ∈ L, w f * T.card = T.card * ∑ f ∈ L, w f := by
    calc
      ∑ f ∈ L, w f * T.card = ∑ f ∈ L, T.card * w f :=
        sum_congr rfl (fun f _ => mul_comm _ _)
      _ = T.card * ∑ f ∈ L, w f := by rw [← mul_sum]
  rw [weighted_pre_sum hdeg T, hrhs] at hsum_lt
  exact lt_irrefl _ hsum_lt

def centered (S : Finset Q) (x : Q) : ℚ :=
  (if x ∈ S then (Fintype.card Q : ℚ) else 0) - (S.card : ℚ)

lemma sum_centered_comp (S : Finset Q) (F : Q → Q) :
    ∑ x : Q, centered S (F x) =
      (Fintype.card Q : ℚ) * ((pre F S).card : ℚ) - (Fintype.card Q : ℚ) * (S.card : ℚ) := by
  simp only [centered, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul]
  congr 1
  rw [← sum_filter]
  simp [pre, mul_comm]

lemma expand_once {L : Finset (Q → Q)} {w : (Q → Q) → ℕ}
    (hn : 7 ≤ Fintype.card Q)
    (hw : ∀ f ∈ L, 0 < w f)
    (hsync : ∃ u : List (Q → Q), valid L u ∧ (univ.image (act u)).card ≤ 1)
    (hdeg : ∀ y : Q, ∑ f ∈ L, w f * (univ.filter (fun x => f x = y)).card = ∑ f ∈ L, w f)
    {S : Finset Q} (hS0 : 0 < S.card) (hSn : S.card < Fintype.card Q) :
    ∃ v : List (Q → Q), valid L v ∧ v.length ≤ Fintype.card Q - 1 ∧
      S.card < (pre (act v) S).card := by
  classical
  let n := Fintype.card Q
  by_contra! hall
  have eq_len : ∀ k ≤ n - 1, ∀ v, valid L v → v.length = k → (pre (act v) S).card = S.card := by
    intro k
    induction k with
    | zero =>
      intro _ v _ hv
      rw [List.length_eq_zero_iff.mp hv, pre_id]
    | succ k ih =>
      intro hk v hv hlen
      cases v with
      | nil => simp at hlen
      | cons f v' =>
        obtain ⟨hf, hv'⟩ := valid_cons.mp hv
        have hlen' : v'.length = k := Nat.succ.inj hlen
        have hT : (pre (act v') S).card = S.card := ih (by omega) v' hv' hlen'
        have hle_all : ∀ f' ∈ L, (pre f' (pre (act v') S)).card ≤ (pre (act v') S).card := by
          intro f' hf'
          rw [← pre_cons, hT]
          exact hall (f' :: v') (valid_cons.mpr ⟨hf', hv'⟩) (by simp [hlen']; omega)
        rw [pre_cons, pre_eq_of_le hw hdeg _ hle_all f hf, hT]
  have eq_le (v : List (Q → Q)) (hv : valid L v) (hl : v.length ≤ n - 1) :
      (pre (act v) S).card = S.card :=
    eq_len v.length hl v hv rfl
  let Z : (Q → ℚ) →ₗ[ℚ] ℚ := ∑ x : Q, LinearMap.proj x
  have memZ (y : Q → ℚ) : y ∈ LinearMap.ker Z ↔ ∑ x : Q, y x = 0 := by
    simp [LinearMap.mem_ker, Z]
  let V (k : ℕ) : Submodule ℚ (Q → ℚ) :=
    Submodule.span ℚ {y | ∃ v, valid L v ∧ v.length ≤ k ∧ y = centered S ∘ act v}
  have gen (v : List (Q → Q)) (hv : valid L v) {k : ℕ} (hk : v.length ≤ k) :
      centered S ∘ act v ∈ V k :=
    Submodule.subset_span ⟨v, hv, hk, rfl⟩
  have monoV {j k : ℕ} (hjk : j ≤ k) : V j ≤ V k := by
    apply Submodule.span_mono
    rintro _ ⟨v, hv, hl, rfl⟩
    exact ⟨v, hv, hl.trans hjk, rfl⟩
  have subZ : V (n - 1) ≤ LinearMap.ker Z := by
    apply Submodule.span_le.mpr
    rintro _ ⟨v, hv, hl, rfl⟩
    rw [SetLike.mem_coe, memZ]
    change ∑ x : Q, centered S (act v x) = 0
    rw [sum_centered_comp, eq_le v hv hl, sub_self]
  have hZne : LinearMap.ker Z ≠ ⊤ := by
    intro htop
    have h1 : (fun _ : Q => (1 : ℚ)) ∈ LinearMap.ker Z := htop ▸ Submodule.mem_top
    rw [memZ] at h1
    simp only [sum_const, card_univ, nsmul_eq_mul, mul_one, Nat.cast_eq_zero] at h1
    omega
  have hdimZ : Module.finrank ℚ (LinearMap.ker Z) < n := by
    have hlt := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr hZne)
    rwa [finrank_top, Module.finrank_pi] at hlt
  have hV0_ne : V 0 ≠ ⊥ := by
    obtain ⟨x₀, hx₀⟩ := card_pos.mp hS0
    have hnz : centered S ≠ 0 := by
      intro h0
      have hx := congrFun h0 x₀
      simp only [centered, if_pos hx₀, Pi.zero_apply, sub_eq_zero] at hx
      have hne : S.card ≠ n := hSn.ne
      exact hne (Nat.cast_injective hx.symm)
    intro hb
    have heq0 : centered S ∘ act [] = centered S := by funext x; rfl
    have hm : centered S ∈ V 0 := heq0 ▸ gen [] (valid_nil L) (Nat.zero_le _)
    rw [hb, Submodule.mem_bot] at hm
    exact hnz hm
  have hex_stop : ∃ j ≤ n - 2, V (j + 1) ≤ V j := by
    by_contra! hgrow
    have hdim (k : ℕ) (hk : k ≤ n - 1) : k + 1 ≤ Module.finrank ℚ (V k) := by
      induction k with
      | zero => simp [hV0_ne]
      | succ k ih =>
        have hs : V k < V (k + 1) := lt_of_le_not_ge (monoV (Nat.le_succ k)) (hgrow k (by omega))
        have hlt := Submodule.finrank_lt_finrank_of_lt hs
        have hprev := ih (by omega)
        omega
    have htop_dim := (hdim (n - 1) le_rfl).trans (Submodule.finrank_mono subZ)
    omega
  obtain ⟨j, hj, hstop⟩ := hex_stop
  have hclosed {f : Q → Q} (hf : f ∈ L) :
      V j ≤ (V j).comap (LinearMap.funLeft ℚ ℚ f) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨v, hv, hl, rfl⟩
    exact hstop (gen (f :: v) (valid_cons.mpr ⟨hf, hv⟩) (by simp; omega))
  have hall_in (v : List (Q → Q)) (hv : valid L v) : centered S ∘ act v ∈ V j := by
    induction v with
    | nil => exact gen [] hv (Nat.zero_le _)
    | cons f v ih =>
      obtain ⟨hf, hv'⟩ := valid_cons.mp hv
      exact hclosed hf (ih hv')
  obtain ⟨u, hu_val, hu_one⟩ := hsync
  have hu_ker : centered S ∘ act u ∈ LinearMap.ker Z :=
    subZ (monoV (by omega : j ≤ n - 1) (hall_in u hu_val))
  rw [memZ] at hu_ker
  change ∑ x : Q, centered S (act u x) = 0 at hu_ker
  rw [sum_centered_comp] at hu_ker
  have hn_ne : (n : ℚ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hcard_eq : (pre (act u) S).card = S.card := by
    have hsub : ((pre (act u) S).card : ℚ) - (S.card : ℚ) = 0 := by
      apply (mul_eq_zero.mp (by ring_nf at hu_ker ⊢; linarith)).resolve_left hn_ne
    exact_mod_cast sub_eq_zero.mp hsub
  obtain ⟨x₀, _⟩ := card_pos.mp hS0
  have hconst (x : Q) : act u x = act u x₀ :=
    card_le_one.mp hu_one _ (mem_image_of_mem _ (mem_univ x)) _ (mem_image_of_mem _ (mem_univ x₀))
  by_cases hmem : act u x₀ ∈ S
  · have hpre_univ : pre (act u) S = univ := by
      ext x; simp [pre, hconst x, hmem]
    rw [hpre_univ, card_univ] at hcard_eq
    exact hSn.ne hcard_eq.symm
  · have hpre_emp : pre (act u) S = ∅ := by
      ext x; simp [pre, hconst x, hmem]
    rw [hpre_emp, card_empty] at hcard_eq
    exact hS0.ne hcard_eq

end

end OMA.P_CernyConjecture_cerny_conjecture_R3_H2_R2_H2_R1_H2_R1_H1

open OMA.P_CernyConjecture_cerny_conjecture_R3_H2_R2_H2_R1_H2_R1_H1
open Finset

theorem OMA.solution : OMA.R_CernyConjecture_cerny_conjecture_R3_H2_R2_H2_R1_H2_R1.H1 := by
  classical
  intro Q inst dec hn g zero mono
  dsimp only
  intro L w hLw hsync hdeg
  let n := Fintype.card Q
  have hA : ∀ f ∈ L, ∀ S, g S ≤ g (S.image f) + 1 := fun f hf => (hLw f hf).1
  have hw : ∀ f ∈ L, 0 < w f := fun f hf => (hLw f hf).2
  obtain ⟨u, hu_val, hu_one⟩ := hsync
  have hsingular : ∃ f ∈ L, ¬ Function.Injective f := by
    by_contra! hinj
    have hu_inj : Function.Injective (act u) := by
      clear hu_one
      induction u with
      | nil => exact Function.injective_id
      | cons f u ih =>
        obtain ⟨hf, hu'⟩ := valid_cons.mp hu_val
        exact (ih hu').comp (hinj f hf)
    have hcard := card_image_of_injective univ hu_inj
    rw [card_univ] at hcard
    change (univ.image (act u)).card ≤ 1 at hu_one
    rw [hcard] at hu_one
    omega
  obtain ⟨f₀, hf₀, hnot_inj⟩ := hsingular
  unfold Function.Injective at hnot_inj
  push Not at hnot_inj
  obtain ⟨a, b, hab, hne⟩ := hnot_inj
  let S₀ : Finset Q := {a, b}
  have hS₀_card : S₀.card = 2 := card_pair hne
  have hgS₀ : g S₀ ≤ 1 := by
    have h1 := hA f₀ hf₀ S₀
    have him : (S₀.image f₀).card ≤ 1 := by
      simp [S₀, hab]
    rw [(zero _).mpr him] at h1
    omega
  have climb : ∀ k : ℕ, ∀ S : Finset Q, 0 < S.card → n - S.card ≤ k →
      g univ ≤ g S + k * (n - 1) := by
    intro k
    induction k with
    | zero =>
      intro S _ hk
      have hge : n ≤ S.card := by omega
      have heq : S = univ := eq_of_subset_of_card_le (subset_univ S) (by simpa [n] using hge)
      subst heq
      simp
    | succ k ih =>
      intro S hS0 hk
      by_cases hfull : n ≤ S.card
      · have heq : S = univ := eq_of_subset_of_card_le (subset_univ S) (by simpa [n] using hfull)
        subst heq
        omega
      · obtain ⟨v, hv, hlen, hgrow⟩ := expand_once hn hw ⟨u, hu_val, hu_one⟩ hdeg hS0 (lt_of_not_ge hfull)
        have hg' := g_pre_word mono hA hv S
        have hrec := ih (pre (act v) S) (hS0.trans hgrow) (by omega)
        rw [Nat.succ_mul]
        omega
  have hfinal := climb (n - 2) S₀ (by omega) (by omega)
  have harith : 1 + (n - 2) * (n - 1) ≤ (n - 1) ^ 2 := by
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hn
    change 7 ≤ n at hn
    have hnm : n = 7 + m := hm
    rw [hnm]
    simp only [show 7 + m - 2 = m + 5 by omega, show 7 + m - 1 = m + 6 by omega]
    nlinarith
  change g univ ≤ (n - 1) ^ 2
  omega
